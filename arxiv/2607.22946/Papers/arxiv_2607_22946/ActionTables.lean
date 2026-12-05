module

public import PaperLib.GroupTheory.GroupAction.PartialMonoidAction
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Computable Action Tables, Isomorphism Classes, and Transport for Finite Partial Monoid Actions

Bridges general functorial partial monoid actions (`PartialMonoidAction M X`) with computable
`Option`-valued action tables `M → Fin n → Option (Fin n)`, conjugation equivalence under
`Equiv.Perm (Fin n)`, Boolean predicates for totality, simplicity, and indecomposability,
and exact transport along arbitrary bijections `X ≃ Fin n`.

## Main declarations

- **Isomorphism setoid & transport**: `isoSetoid`, `transportAction`, `transportActionEquiv`,
  `transportActionBijection`, `quotientIsoSetoidEquiv`, `natCard_partialMonoidAction_eq_of_equiv`,
  `natCard_quotient_isoSetoid_eq_of_equiv`.
- **Computable action tables**: `compOpt`, `IsActionTable`, `ofActionTable`, `toActionTable`,
  `actionEquivTable`, `equivOfEq`, `conjRow`, `conjTable`, `equivOfConjTable`,
  `nonempty_equiv_ofActionTable_iff`.
- **Boolean action properties**: `isTotalRow`, `isTotalTable`, `isTotal_ofActionTable_iff`,
  `isSimpleTable1`, `isSimpleTable2`, `isSimpleTable3`, `isIndecTable1`, `isIndecTable2`,
  `isIndecTable3`, and exact equivalence theorems to `PartialMonoidAction.IsSimple` and
  `PartialMonoidAction.IsIndecomposable`.

## Source correspondence

- `arXiv:2607.22946v1`, Section 2 (lines 132–143): action tables (`ofActionTable`, `toActionTable`,
  `actionEquivTable`), table isomorphism (`conjTable`, `nonempty_equiv_ofActionTable_iff`),
  and total / simple / indecomposable table predicates.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Isomorphism Setoid and Transport Along Bijections -/

section Transport

/-- Isomorphism equivalence relation (`Nonempty (PartialMonoidAction.Equiv α β)`) on partial
monoid actions of `M` on `X`. -/
def isoSetoid (M X : Type*) [Monoid M] : Setoid (PartialMonoidAction M X) where
  r α β := Nonempty (PartialMonoidAction.Equiv α β)
  iseqv :=
    ⟨fun α ↦ ⟨PartialMonoidAction.Equiv.refl α⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =] theorem isoSetoid_iff {M X : Type*} [Monoid M] (α β : PartialMonoidAction M X) :
    (isoSetoid M X).r α β ↔ Nonempty (PartialMonoidAction.Equiv α β) := Iff.rfl

variable {M X Y : Type*} [Monoid M]

/-- Transport a partial monoid action `α` on `X` along a bijection `e : X ≃ Y`. -/
def transportAction (e : X ≃ Y) (α : PartialMonoidAction M X) : PartialMonoidAction M Y where
  act m y := (α.act m (e.symm y)).map e
  act_one := funext fun y ↦ by simp
  act_mul m n := funext fun y ↦ by
    change (α.act (m * n) (e.symm y)).map e =
      ((α.act n (e.symm y)).map e).bind (fun z ↦ (α.act m (e.symm z)).map e)
    ext z
    simp only [Part.mem_map_iff, α.mem_act_mul_iff, Part.mem_bind_iff]
    constructor
    · rintro ⟨w, ⟨x, hx, hw⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, w, (e.symm_apply_apply x).symm ▸ hw, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, w, hw, rfl⟩
      rw [e.symm_apply_apply] at hw
      exact ⟨w, ⟨x, hx, hw⟩, rfl⟩

@[simp] theorem act_transportAction (e : X ≃ Y) (α : PartialMonoidAction M X) (m : M) (y : Y) :
    (transportAction e α).act m y = (α.act m (e.symm y)).map e := rfl

/-- Canonical equivalence `(X, α) ≃ (Y, transportAction e α)` induced by `e : X ≃ Y`. -/
def transportActionEquiv (e : X ≃ Y) (α : PartialMonoidAction M X) :
    PartialMonoidAction.Equiv α (transportAction e α) where
  toEquiv := e
  map_act' m x := by simp

/-- Transport along `e : X ≃ Y` defines a bijection between partial monoid actions on `X` and
on `Y`. -/
def transportActionBijection (e : X ≃ Y) :
    PartialMonoidAction M X ≃ PartialMonoidAction M Y where
  toFun := transportAction e
  invFun := transportAction e.symm
  left_inv α := PartialMonoidAction.ext_mem fun m x z ↦ by simp [Part.mem_map_iff]
  right_inv β := PartialMonoidAction.ext_mem fun m y z ↦ by simp [Part.mem_map_iff]

/-- Equivalence between isomorphism classes of partial monoid actions on `X` and on `Y` given
`e : X ≃ Y`. -/
def quotientIsoSetoidEquiv (e : X ≃ Y) :
    Quotient (isoSetoid M X) ≃ Quotient (isoSetoid M Y) :=
  Quotient.congr (transportActionBijection e) fun α β ↦
    ⟨fun ⟨φ⟩ ↦ ⟨(transportActionEquiv e α).symm.trans (φ.trans (transportActionEquiv e β))⟩,
     fun ⟨ψ⟩ ↦ ⟨(transportActionEquiv e α).trans (ψ.trans (transportActionEquiv e β).symm)⟩⟩

/-- `Nat.card (PartialMonoidAction M X)` is invariant under bijections `e : X ≃ Y`. -/
theorem natCard_partialMonoidAction_eq_of_equiv (e : X ≃ Y) :
    Nat.card (PartialMonoidAction M X) = Nat.card (PartialMonoidAction M Y) :=
  Nat.card_congr (transportActionBijection e)

/-- `Nat.card (Quotient (isoSetoid M X))` is invariant under bijections `e : X ≃ Y`. -/
theorem natCard_quotient_isoSetoid_eq_of_equiv (e : X ≃ Y) :
    Nat.card (Quotient (isoSetoid M X)) = Nat.card (Quotient (isoSetoid M Y)) :=
  Nat.card_congr (quotientIsoSetoidEquiv e)

end Transport

/-! ### Action Tables on `Fin n` -/

section ActionTables

/-- Kleisli composition of partial functions `Fin n → Option (Fin n)`. -/
def compOpt {n : ℕ} (f g : Fin n → Option (Fin n)) (x : Fin n) : Option (Fin n) :=
  (g x).bind f

@[simp, grind =] theorem compOpt_apply {n : ℕ} (f g : Fin n → Option (Fin n)) (x : Fin n) :
    compOpt f g x = (g x).bind f := rfl

@[simp] theorem compOpt_some_right {n : ℕ} (f : Fin n → Option (Fin n)) :
    compOpt f some = f := by
  ext x; simp [compOpt]

@[simp] theorem compOpt_some_left {n : ℕ} (g : Fin n → Option (Fin n)) :
    compOpt some g = g := by
  ext x; simp [compOpt]

@[simp] theorem compOpt_none_right {n : ℕ} (f : Fin n → Option (Fin n)) :
    compOpt f (fun _ ↦ none) = fun _ ↦ none := by
  ext x; simp [compOpt]

@[simp] theorem compOpt_none_left {n : ℕ} (g : Fin n → Option (Fin n)) :
    compOpt (fun _ ↦ none) g = fun _ ↦ none := by
  ext x; cases g x <;> simp [compOpt]

/-- Predicate expressing that `t : M → Fin n → Option (Fin n)` is a valid partial monoid action
table: `1` acts as `some`, and multiplication corresponds to `compOpt`. -/
def IsActionTable (M : Type*) [Monoid M] (n : ℕ) (t : M → Fin n → Option (Fin n)) : Prop :=
  (∀ x : Fin n, t 1 x = some x) ∧
    (∀ (m₁ m₂ : M) (x : Fin n), t (m₁ * m₂) x = compOpt (t m₁) (t m₂) x)

lemma isActionTable_def (M : Type*) [Monoid M] (n : ℕ) (t : M → Fin n → Option (Fin n)) :
    IsActionTable M n t =
      ((∀ x : Fin n, t 1 x = some x) ∧
        (∀ (m₁ m₂ : M) (x : Fin n), t (m₁ * m₂) x = compOpt (t m₁) (t m₂) x)) := rfl

instance instDecidableIsActionTable {M : Type*} [Monoid M] [Fintype M] (n : ℕ)
    (t : M → Fin n → Option (Fin n)) : Decidable (IsActionTable M n t) :=
  inferInstanceAs (Decidable ((∀ x : Fin n, t 1 x = some x) ∧
    (∀ (m₁ m₂ : M) (x : Fin n), t (m₁ * m₂) x = compOpt (t m₁) (t m₂) x)))

private lemma part_ofOption_bind {α β : Type*} (o : Option α) (f : α → Option β) :
    (Part.ofOption o).bind (fun a ↦ Part.ofOption (f a)) = Part.ofOption (o.bind f) := by
  ext z
  simp only [Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def, Option.bind_eq_some_iff]

/-- Construct a `PartialMonoidAction M (Fin n)` from a valid action table `t`. -/
def ofActionTable {M : Type*} [Monoid M] {n : ℕ} (t : M → Fin n → Option (Fin n))
    (ht : IsActionTable M n t) : PartialMonoidAction M (Fin n) where
  act m x := Part.ofOption (t m x)
  act_one := funext fun x ↦ by
    change Part.ofOption (t 1 x) = Part.some x
    rw [ht.1 x]; rfl
  act_mul m₁ m₂ := funext fun x ↦ by
    change Part.ofOption (t (m₁ * m₂) x) =
      (Part.ofOption (t m₂ x)).bind (fun y ↦ Part.ofOption (t m₁ y))
    rw [ht.2 m₁ m₂ x, compOpt_apply, part_ofOption_bind]

@[simp, grind =] theorem act_ofActionTable {M : Type*} [Monoid M] {n : ℕ}
    (t : M → Fin n → Option (Fin n)) (ht : IsActionTable M n t) (m : M) (x : Fin n) :
    (ofActionTable t ht).act m x = Part.ofOption (t m x) := rfl

@[grind =] theorem mem_act_ofActionTable_iff {M : Type*} [Monoid M] {n : ℕ}
    (t : M → Fin n → Option (Fin n)) (ht : IsActionTable M n t) {m : M} {x y : Fin n} :
    y ∈ (ofActionTable t ht).act m x ↔ t m x = some y := by
  rw [act_ofActionTable, Part.mem_ofOption, Option.mem_def]

@[grind =] theorem dom_act_ofActionTable_iff {M : Type*} [Monoid M] {n : ℕ}
    (t : M → Fin n → Option (Fin n)) (ht : IsActionTable M n t) (m : M) (x : Fin n) :
    ((ofActionTable t ht).act m x).Dom ↔ (t m x).isSome = true := by
  rw [act_ofActionTable, Part.ofOption_dom]

/-- Extract the underlying `Option`-valued action table of `α : PartialMonoidAction M (Fin n)`. -/
noncomputable def toActionTable {M : Type*} [Monoid M] {n : ℕ}
    (α : PartialMonoidAction M (Fin n)) (m : M) (x : Fin n) : Option (Fin n) := by
  classical exact (α.act m x).toOption

theorem toActionTable_eq_some_iff {M : Type*} [Monoid M] {n : ℕ}
    (α : PartialMonoidAction M (Fin n)) {m : M} {x y : Fin n} :
    toActionTable α m x = some y ↔ y ∈ α.act m x := by
  classical
  simp only [toActionTable, Part.toOption]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hy ↦ hy ▸ Part.get_mem h, fun hy ↦ Part.mem_unique (Part.get_mem h) hy⟩
  · exact ⟨False.elim, fun hy ↦ absurd (Part.dom_iff_mem.mpr ⟨y, hy⟩) h⟩

theorem toActionTable_isActionTable {M : Type*} [Monoid M] {n : ℕ}
    (α : PartialMonoidAction M (Fin n)) : IsActionTable M n (toActionTable α) := by
  refine ⟨fun x ↦ ?_, fun m₁ m₂ x ↦ ?_⟩
  · exact (toActionTable_eq_some_iff α).mpr (α.mem_act_one_iff.mpr rfl)
  · cases h : compOpt (toActionTable α m₁) (toActionTable α m₂) x with
    | none =>
      by_contra hne
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨y, hy, hz'⟩ := α.mem_act_mul_iff.mp ((toActionTable_eq_some_iff α).mp hz)
      have hy' := (toActionTable_eq_some_iff α).mpr hy
      have hz'' := (toActionTable_eq_some_iff α).mpr hz'
      rw [compOpt_apply, hy', Option.bind_some, hz''] at h
      cases h
    | some z =>
      rw [compOpt_apply] at h
      obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.mp h
      exact (toActionTable_eq_some_iff α).mpr
        (α.mem_act_mul_iff.mpr ⟨y, (toActionTable_eq_some_iff α).mp hy,
          (toActionTable_eq_some_iff α).mp hz⟩)

/-- Canonical bijection between `PartialMonoidAction M (Fin n)` and valid action tables. -/
noncomputable def actionEquivTable (M : Type*) [Monoid M] (n : ℕ) :
    PartialMonoidAction M (Fin n) ≃ { t : M → Fin n → Option (Fin n) // IsActionTable M n t } where
  toFun α := ⟨toActionTable α, toActionTable_isActionTable α⟩
  invFun p := ofActionTable p.1 p.2
  left_inv α := PartialMonoidAction.ext_mem fun m x y ↦ by
    rw [mem_act_ofActionTable_iff, toActionTable_eq_some_iff]
  right_inv p := Subtype.ext <| funext₂ fun m x ↦ by
    cases h : p.1 m x with
    | none =>
      by_contra hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      have hy' := (mem_act_ofActionTable_iff p.1 p.2).mp ((toActionTable_eq_some_iff _).mp hy)
      rw [h] at hy'
      cases hy'
    | some y =>
      exact (toActionTable_eq_some_iff _).mpr ((mem_act_ofActionTable_iff p.1 p.2).mpr h)

/-- Canonical `PartialMonoidAction.Equiv` induced by a definitional equality `α = β`. -/
def equivOfEq {M X : Type*} [Monoid M] {α β : PartialMonoidAction M X} (h : α = β) :
    PartialMonoidAction.Equiv α β :=
  h ▸ PartialMonoidAction.Equiv.refl α

end ActionTables

/-- Conjugate a partial function `r : Fin n → Option (Fin n)` by a permutation `σ`. -/
def conjRow {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n → Option (Fin n)) (y : Fin n) :
    Option (Fin n) :=
  (r (σ.symm y)).map σ

@[simp] theorem conjRow_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n → Option (Fin n))
    (y : Fin n) : conjRow σ r y = (r (σ.symm y)).map σ := rfl

@[simp] theorem conjRow_some {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    conjRow σ (some : Fin n → Option (Fin n)) = some := by
  ext y; simp [conjRow]

@[simp] theorem conjRow_one {n : ℕ} (r : Fin n → Option (Fin n)) : conjRow 1 r = r := by
  funext y
  change (r ((1 : Equiv.Perm (Fin n)).symm y)).map (1 : Equiv.Perm (Fin n)) = r y
  simp [Equiv.Perm.one_def]

theorem conjRow_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Fin n → Option (Fin n)) :
    conjRow (σ * τ) r = conjRow σ (conjRow τ r) := by
  funext y
  simp [conjRow, Option.map_map, Function.comp_def, Equiv.Perm.mul_def]

@[simp] theorem conjRow_symm_conjRow {n : ℕ} (σ : Equiv.Perm (Fin n))
    (r : Fin n → Option (Fin n)) : conjRow σ⁻¹ (conjRow σ r) = r := by
  rw [← conjRow_mul, inv_mul_cancel, conjRow_one]

@[simp] theorem conjRow_conjRow_symm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (r : Fin n → Option (Fin n)) : conjRow σ (conjRow σ⁻¹ r) = r := by
  rw [← conjRow_mul, mul_inv_cancel, conjRow_one]

theorem conjRow_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (r₁ r₂ : Fin n → Option (Fin n)) :
    conjRow σ r₁ = r₂ ↔ r₁ = conjRow σ⁻¹ r₂ :=
  ⟨fun h ↦ h ▸ (conjRow_symm_conjRow σ r₁).symm, fun h ↦ h ▸ conjRow_conjRow_symm σ r₂⟩

theorem conjRow_compOpt {n : ℕ} (σ : Equiv.Perm (Fin n)) (f g : Fin n → Option (Fin n)) :
    conjRow σ (compOpt f g) = compOpt (conjRow σ f) (conjRow σ g) := by
  funext y
  cases h : g (σ.symm y) with
  | none => simp [conjRow, compOpt, h]
  | some x => simp [conjRow, compOpt, h]

/-- Conjugate an action table `t : M → Fin n → Option (Fin n)` by a permutation `σ`. -/
def conjTable {M : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (t : M → Fin n → Option (Fin n)) (m : M) : Fin n → Option (Fin n) :=
  conjRow σ (t m)

@[simp] theorem conjTable_apply {M : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (t : M → Fin n → Option (Fin n)) (m : M) :
    conjTable σ t m = conjRow σ (t m) := rfl

@[simp] theorem conjTable_one {M : Type*} {n : ℕ} (t : M → Fin n → Option (Fin n)) :
    conjTable (1 : Equiv.Perm (Fin n)) t = t := by
  funext m; exact conjRow_one (t m)

theorem conjTable_mul {M : Type*} {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (t : M → Fin n → Option (Fin n)) : conjTable (σ * τ) t = conjTable σ (conjTable τ t) := by
  funext m; exact conjRow_mul σ τ (t m)

theorem isActionTable_conjTable {M : Type*} [Monoid M] {n : ℕ} (σ : Equiv.Perm (Fin n))
    {t : M → Fin n → Option (Fin n)} (ht : IsActionTable M n t) :
    IsActionTable M n (conjTable σ t) := by
  refine ⟨fun y ↦ ?_, fun m₁ m₂ y ↦ ?_⟩
  · simp [conjTable, conjRow, ht.1 (σ.symm y)]
  · change conjRow σ (t (m₁ * m₂)) y = compOpt (conjRow σ (t m₁)) (conjRow σ (t m₂)) y
    have hmul : t (m₁ * m₂) = compOpt (t m₁) (t m₂) := funext (ht.2 m₁ m₂)
    rw [hmul]
    exact congrFun (conjRow_compOpt σ (t m₁) (t m₂)) y

@[simp] theorem isActionTable_conjTable_iff {M : Type*} [Monoid M] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {t : M → Fin n → Option (Fin n)} :
    IsActionTable M n (conjTable σ t) ↔ IsActionTable M n t :=
  ⟨fun h ↦ by
    have h1 := isActionTable_conjTable σ⁻¹ h
    rwa [← conjTable_mul, inv_mul_cancel, conjTable_one] at h1,
   isActionTable_conjTable σ⟩

/-- Build a `PartialMonoidAction.Equiv` from `conjTable σ t₁ = t₂`. -/
def equivOfConjTable {M : Type*} [Monoid M] {n : ℕ} {t₁ t₂ : M → Fin n → Option (Fin n)}
    {ht₁ : IsActionTable M n t₁} {ht₂ : IsActionTable M n t₂}
    (σ : Equiv.Perm (Fin n)) (h : conjTable σ t₁ = t₂) :
    PartialMonoidAction.Equiv (ofActionTable t₁ ht₁) (ofActionTable t₂ ht₂) where
  toEquiv := σ
  map_act' m x := by
    have hmx := congrFun (congrFun h m) (σ x)
    simp only [conjTable, conjRow_apply, Equiv.symm_apply_apply] at hmx
    change (Part.ofOption (t₁ m x)).map σ = Part.ofOption (t₂ m (σ x))
    rw [← hmx]
    ext z
    simp [Part.mem_map_iff, Part.mem_ofOption]

/-- Two `ofActionTable` partial monoid actions on `Fin n` are equivalent iff their action tables
are conjugate under `Equiv.Perm (Fin n)`. -/
theorem nonempty_equiv_ofActionTable_iff {M : Type*} [Monoid M] {n : ℕ}
    {t₁ t₂ : M → Fin n → Option (Fin n)}
    (ht₁ : IsActionTable M n t₁) (ht₂ : IsActionTable M n t₂) :
    Nonempty (PartialMonoidAction.Equiv (ofActionTable t₁ ht₁) (ofActionTable t₂ ht₂)) ↔
      ∃ σ : Equiv.Perm (Fin n), conjTable σ t₁ = t₂ := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv, funext fun m ↦ funext fun y ↦ ?_⟩,
    fun ⟨σ, h⟩ ↦ ⟨equivOfConjTable σ h⟩⟩
  have hact := e.map_act m (e.symm y)
  simp only [act_ofActionTable, PartialMonoidAction.Equiv.apply_symm_apply] at hact
  have hact' : (Part.ofOption (t₁ m (e.toEquiv.symm y))).map e = Part.ofOption (t₂ m y) := hact
  cases h1 : t₁ m (e.toEquiv.symm y) with
  | none =>
    have hmem : ∀ z : Fin n, z ∉ Part.ofOption (t₂ m y) := fun z hz ↦ by
      rw [← hact', h1, Part.mem_map_iff] at hz
      obtain ⟨w, hw, _⟩ := hz
      rw [Part.mem_ofOption] at hw; cases hw
    cases h2 : t₂ m y with
    | none => simp [conjTable, conjRow, h1]
    | some z =>
      exfalso; exact hmem z ((Part.mem_ofOption).mpr (by rw [h2]; rfl))
  | some w =>
    have hw_mem : e w ∈ Part.ofOption (t₂ m y) := by
      rw [← hact', Part.mem_map_iff]
      exact ⟨w, (Part.mem_ofOption).mpr (by rw [h1]; rfl), rfl⟩
    rw [Part.mem_ofOption, Option.mem_def] at hw_mem
    have hw_mem' : t₂ m y = some (e.toEquiv w) := hw_mem
    simp [conjTable, conjRow, h1, hw_mem']

/-! ### Boolean Totality, Simplicity, and Indecomposability Bridges -/

section BooleanBridges

/-- Computable check that a partial map `Fin n → Option (Fin n)` is total. -/
def isTotalRow {n : ℕ} (r : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦ (r x).isSome

@[simp] theorem isTotalRow_eq_true_iff {n : ℕ} (r : Fin n → Option (Fin n)) :
    isTotalRow r = true ↔ ∀ x : Fin n, (r x).isSome = true := by
  simp [isTotalRow, List.all_eq_true]

theorem isTotalRow_conjRow {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n → Option (Fin n)) :
    isTotalRow (conjRow σ r) = isTotalRow r := by
  rw [Bool.eq_iff_iff, isTotalRow_eq_true_iff, isTotalRow_eq_true_iff]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · simpa [conjRow_apply] using h (σ x)
  · simpa [conjRow_apply] using h (σ.symm y)

/-- Computable check that an action table `t : M → Fin n → Option (Fin n)` is total over all
elements of a finite monoid `M`. -/
def isTotalTable (M : Type*) [Fintype M] {n : ℕ} (t : M → Fin n → Option (Fin n)) : Bool :=
  decide (∀ m : M, isTotalRow (t m) = true)

theorem isTotal_ofActionTable_iff {M : Type*} [Monoid M] [Fintype M] {n : ℕ}
    (t : M → Fin n → Option (Fin n)) (ht : IsActionTable M n t) :
    (ofActionTable t ht).IsTotal ↔ isTotalTable M t = true := by
  simp [PartialMonoidAction.isTotal_iff, isTotalTable]

/-- Boolean membership test for `1`-element subsets represented by `b : Bool`. -/
def mask1 (b : Bool) (_ : Fin 1) : Bool := b

/-- Boolean membership test for `2`-element subsets represented by `b : Bool × Bool`. -/
def mask2 (b : Bool × Bool) (x : Fin 2) : Bool :=
  match x with
  | 0 => b.1
  | 1 => b.2

/-- Boolean membership test for `3`-element subsets represented by `b : Bool × Bool × Bool`. -/
def mask3 (b : Bool × Bool × Bool) (x : Fin 3) : Bool :=
  match x with
  | 0 => b.1
  | 1 => b.2.1
  | 2 => b.2.2

/-- Boolean check that a `Fin n → Bool` subset mask is invariant under a single row `r`. -/
def isInvariantMaskRow {n : ℕ} (s : Fin n → Bool) (r : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all fun x ↦ !(s x) || match r x with | none => true | some y => s y

@[simp] theorem isInvariantMaskRow_eq_true_iff {n : ℕ} (s : Fin n → Bool)
    (r : Fin n → Option (Fin n)) :
    isInvariantMaskRow s r = true ↔
      ∀ x : Fin n, s x = true → ∀ y : Fin n, r x = some y → s y = true := by
  simp only [isInvariantMaskRow, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x ↦ ?_⟩
  · have hx' := h x
    simp only [hx, Bool.not_true, Bool.false_or, hy] at hx'
    exact hx'
  · cases hsx : s x
    · simp
    · cases hrx : r x with
      | none => simp
      | some y => simpa using h x hsx y hrx

/-- Boolean check that a `Bool`-masked subset of `Fin 1` is invariant under `t`. -/
def isInvariantMask1 {M : Type*} [Fintype M] (t : M → Fin 1 → Option (Fin 1)) (b : Bool) : Bool :=
  decide (∀ m : M, isInvariantMaskRow (mask1 b) (t m) = true)

/-- Boolean check that a `Bool × Bool`-masked subset of `Fin 2` is invariant under `t`. -/
def isInvariantMask2 {M : Type*} [Fintype M] (t : M → Fin 2 → Option (Fin 2)) (b : Bool × Bool) :
    Bool :=
  decide (∀ m : M, isInvariantMaskRow (mask2 b) (t m) = true)

/-- Boolean check that a `Bool × Bool × Bool`-masked subset of `Fin 3` is invariant under `t`. -/
def isInvariantMask3 {M : Type*} [Fintype M] (t : M → Fin 3 → Option (Fin 3))
    (b : Bool × Bool × Bool) : Bool :=
  decide (∀ m : M, isInvariantMaskRow (mask3 b) (t m) = true)

/-- Boolean simplicity check for action tables on `Fin 1`. -/
def isSimpleTable1 (M : Type*) [Fintype M] (t : M → Fin 1 → Option (Fin 1)) : Bool :=
  decide (∀ b : Bool, isInvariantMask1 t b = true → b = false ∨ b = true)

/-- Boolean simplicity check for action tables on `Fin 2`. -/
def isSimpleTable2 (M : Type*) [Fintype M] (t : M → Fin 2 → Option (Fin 2)) : Bool :=
  decide (∀ b : Bool × Bool, isInvariantMask2 t b = true → b = (false, false) ∨ b = (true, true))

/-- Boolean simplicity check for action tables on `Fin 3`. -/
def isSimpleTable3 (M : Type*) [Fintype M] (t : M → Fin 3 → Option (Fin 3)) : Bool :=
  decide (∀ b : Bool × Bool × Bool,
    isInvariantMask3 t b = true → b = (false, false, false) ∨ b = (true, true, true))

/-- Boolean indecomposability check for action tables on `Fin 1`. -/
def isIndecTable1 (M : Type*) [Fintype M] (t : M → Fin 1 → Option (Fin 1)) : Bool :=
  decide (¬ ∃ b : Bool, b ≠ false ∧ b ≠ true ∧
    isInvariantMask1 t b = true ∧ isInvariantMask1 t (!b) = true)

/-- Boolean indecomposability check for action tables on `Fin 2`. -/
def isIndecTable2 (M : Type*) [Fintype M] (t : M → Fin 2 → Option (Fin 2)) : Bool :=
  decide (¬ ∃ b : Bool × Bool, b ≠ (false, false) ∧ b ≠ (true, true) ∧
    isInvariantMask2 t b = true ∧ isInvariantMask2 t (!b.1, !b.2) = true)

/-- Boolean indecomposability check for action tables on `Fin 3`. -/
def isIndecTable3 (M : Type*) [Fintype M] (t : M → Fin 3 → Option (Fin 3)) : Bool :=
  decide (¬ ∃ b : Bool × Bool × Bool, b ≠ (false, false, false) ∧ b ≠ (true, true, true) ∧
    isInvariantMask3 t b = true ∧ isInvariantMask3 t (!b.1, !b.2.1, !b.2.2) = true)

private theorem isInvariant_ofActionTable_set_iff {M : Type*} [Monoid M] {n : ℕ}
    (t : M → Fin n → Option (Fin n)) (ht : IsActionTable M n t) (s : Fin n → Bool) :
    (ofActionTable t ht).IsInvariant {x | s x = true} ↔
      ∀ m : M, isInvariantMaskRow s (t m) = true := by
  simp [PartialMonoidAction.isInvariant_iff, isInvariantMaskRow_eq_true_iff]

theorem isSimple_ofActionTable1_iff {M : Type*} [Monoid M] [Fintype M]
    (t : M → Fin 1 → Option (Fin 1)) (ht : IsActionTable M 1 t) :
    (ofActionTable t ht).IsSimple ↔ isSimpleTable1 M t = true := by
  simp [PartialMonoidAction.isSimple_of_subsingleton, isSimpleTable1]

theorem isSimple_ofActionTable2_iff {M : Type*} [Monoid M] [Fintype M]
    (t : M → Fin 2 → Option (Fin 2)) (ht : IsActionTable M 2 t) :
    (ofActionTable t ht).IsSimple ↔ isSimpleTable2 M t = true := by
  classical
  simp only [PartialMonoidAction.isSimple_def, isSimpleTable2, decide_eq_true_eq, isInvariantMask2]
  constructor
  · intro h b hb
    have hinv : (ofActionTable t ht).IsInvariant {x | mask2 b x = true} :=
      (isInvariant_ofActionTable_set_iff t ht (mask2 b)).mpr hb
    rcases h _ hinv with hemp | huniv
    · left
      have hx0 : mask2 b 0 = false := by
        by_contra hne
        have hmem : (0 : Fin 2) ∈ ({x | mask2 b x = true} : Set (Fin 2)) := by simpa using hne
        rw [hemp] at hmem; exact hmem
      have hx1 : mask2 b 1 = false := by
        by_contra hne
        have hmem : (1 : Fin 2) ∈ ({x | mask2 b x = true} : Set (Fin 2)) := by simpa using hne
        rw [hemp] at hmem; exact hmem
      rcases b with ⟨_ | _, _ | _⟩ <;> simp [mask2] at hx0 hx1 ⊢
    · right
      have hx0 : mask2 b 0 = true := by
        change (0 : Fin 2) ∈ ({x | mask2 b x = true} : Set (Fin 2))
        rw [huniv]; exact Set.mem_univ 0
      have hx1 : mask2 b 1 = true := by
        change (1 : Fin 2) ∈ ({x | mask2 b x = true} : Set (Fin 2))
        rw [huniv]; exact Set.mem_univ 1
      rcases b with ⟨_ | _, _ | _⟩ <;> simp [mask2] at hx0 hx1 ⊢
  · intro h S hS
    let b : Bool × Bool := (decide ((0 : Fin 2) ∈ S), decide ((1 : Fin 2) ∈ S))
    have hS_eq : S = {x | mask2 b x = true} := by
      ext x; fin_cases x <;> simp [b, mask2]
    have hb : ∀ m : M, isInvariantMaskRow (mask2 b) (t m) = true :=
      (isInvariant_ofActionTable_set_iff t ht (mask2 b)).mp (hS_eq ▸ hS)
    rcases h b hb with h0 | h1
    · left; rw [hS_eq, h0]; ext x; fin_cases x <;> simp [mask2]
    · right; rw [hS_eq, h1]; ext x; fin_cases x <;> simp [mask2]

theorem isSimple_ofActionTable3_iff {M : Type*} [Monoid M] [Fintype M]
    (t : M → Fin 3 → Option (Fin 3)) (ht : IsActionTable M 3 t) :
    (ofActionTable t ht).IsSimple ↔ isSimpleTable3 M t = true := by
  classical
  simp only [PartialMonoidAction.isSimple_def, isSimpleTable3, decide_eq_true_eq, isInvariantMask3]
  constructor
  · intro h b hb
    have hinv : (ofActionTable t ht).IsInvariant {x | mask3 b x = true} :=
      (isInvariant_ofActionTable_set_iff t ht (mask3 b)).mpr hb
    rcases h _ hinv with hemp | huniv
    · left
      have hx0 : mask3 b 0 = false := by
        by_contra hne
        have hmem : (0 : Fin 3) ∈ ({x | mask3 b x = true} : Set (Fin 3)) := by simpa using hne
        rw [hemp] at hmem; exact hmem
      have hx1 : mask3 b 1 = false := by
        by_contra hne
        have hmem : (1 : Fin 3) ∈ ({x | mask3 b x = true} : Set (Fin 3)) := by simpa using hne
        rw [hemp] at hmem; exact hmem
      have hx2 : mask3 b 2 = false := by
        by_contra hne
        have hmem : (2 : Fin 3) ∈ ({x | mask3 b x = true} : Set (Fin 3)) := by simpa using hne
        rw [hemp] at hmem; exact hmem
      rcases b with ⟨_ | _, _ | _, _ | _⟩ <;> simp [mask3] at hx0 hx1 hx2 ⊢
    · right
      have hx0 : mask3 b 0 = true := by
        change (0 : Fin 3) ∈ ({x | mask3 b x = true} : Set (Fin 3))
        rw [huniv]; exact Set.mem_univ 0
      have hx1 : mask3 b 1 = true := by
        change (1 : Fin 3) ∈ ({x | mask3 b x = true} : Set (Fin 3))
        rw [huniv]; exact Set.mem_univ 1
      have hx2 : mask3 b 2 = true := by
        change (2 : Fin 3) ∈ ({x | mask3 b x = true} : Set (Fin 3))
        rw [huniv]; exact Set.mem_univ 2
      rcases b with ⟨_ | _, _ | _, _ | _⟩ <;> simp [mask3] at hx0 hx1 hx2 ⊢
  · intro h S hS
    let b : Bool × Bool × Bool :=
      (decide ((0 : Fin 3) ∈ S), decide ((1 : Fin 3) ∈ S), decide ((2 : Fin 3) ∈ S))
    have hS_eq : S = {x | mask3 b x = true} := by
      ext x; fin_cases x <;> simp [b, mask3]
    have hb : ∀ m : M, isInvariantMaskRow (mask3 b) (t m) = true :=
      (isInvariant_ofActionTable_set_iff t ht (mask3 b)).mp (hS_eq ▸ hS)
    rcases h b hb with h0 | h1
    · left; rw [hS_eq, h0]; ext x; fin_cases x <;> simp [mask3]
    · right; rw [hS_eq, h1]; ext x; fin_cases x <;> simp [mask3]

theorem isIndecomposable_ofActionTable1 {M : Type*} [Monoid M]
    (t : M → Fin 1 → Option (Fin 1)) (ht : IsActionTable M 1 t) :
    (ofActionTable t ht).IsIndecomposable := by
  rw [PartialMonoidAction.isIndecomposable_iff_not_exists_compl]
  rintro ⟨S, ⟨x, hx⟩, ⟨y, hy⟩, -, -⟩
  exact hy (Subsingleton.elim x y ▸ hx)

theorem isIndecomposable_ofActionTable1_iff {M : Type*} [Monoid M] [Fintype M]
    (t : M → Fin 1 → Option (Fin 1)) (ht : IsActionTable M 1 t) :
    (ofActionTable t ht).IsIndecomposable ↔ isIndecTable1 M t = true := by
  simp only [isIndecomposable_ofActionTable1, isIndecTable1, decide_eq_true_eq, true_iff]
  rintro ⟨b, hb0, hb1, -, -⟩
  cases b <;> contradiction

theorem isIndecomposable_ofActionTable2_iff {M : Type*} [Monoid M] [Fintype M]
    (t : M → Fin 2 → Option (Fin 2)) (ht : IsActionTable M 2 t) :
    (ofActionTable t ht).IsIndecomposable ↔ isIndecTable2 M t = true := by
  classical
  rw [PartialMonoidAction.isIndecomposable_iff_not_exists_compl]
  simp only [isIndecTable2, decide_eq_true_eq, isInvariantMask2]
  refine not_congr ⟨fun ⟨S, ⟨x, hx⟩, ⟨y, hy⟩, hS, hSc⟩ ↦ ?_,
    fun ⟨b, hb0, hb1, hS, hSc⟩ ↦ ?_⟩
  · let b : Bool × Bool := (decide ((0 : Fin 2) ∈ S), decide ((1 : Fin 2) ∈ S))
    have hS_eq : S = {z | mask2 b z = true} := by
      ext z; fin_cases z <;> simp [b, mask2]
    have hSc_eq : Sᶜ = {z | mask2 (!b.1, !b.2) z = true} := by
      ext z; fin_cases z <;> simp [b, mask2]
    refine ⟨b, ?_, ?_, (isInvariant_ofActionTable_set_iff t ht _).mp (hS_eq ▸ hS),
      (isInvariant_ofActionTable_set_iff t ht _).mp (hSc_eq ▸ hSc)⟩
    · intro h0; have hmem : x ∈ ({z | mask2 b z = true} : Set (Fin 2)) := hS_eq ▸ hx
      rw [h0] at hmem; fin_cases x <;> simp [mask2] at hmem
    · intro h1; have hmem : y ∈ ({z | mask2 (!b.1, !b.2) z = true} : Set (Fin 2)) := hSc_eq ▸ hy
      rw [h1] at hmem; fin_cases y <;> simp [mask2] at hmem
  · refine ⟨{z | mask2 b z = true}, ?_, ?_,
      (isInvariant_ofActionTable_set_iff t ht _).mpr hS, ?_⟩
    · rcases b with ⟨_ | _, _ | _⟩
      · exact absurd rfl hb0
      · exact ⟨1, by simp [mask2]⟩
      · exact ⟨0, by simp [mask2]⟩
      · exact ⟨0, by simp [mask2]⟩
    · rcases b with ⟨_ | _, _ | _⟩
      · exact ⟨0, by simp [mask2]⟩
      · exact ⟨0, by simp [mask2]⟩
      · exact ⟨1, by simp [mask2]⟩
      · exact absurd rfl hb1
    · have hSc_eq : ({z | mask2 b z = true} : Set (Fin 2))ᶜ =
          {z | mask2 (!b.1, !b.2) z = true} := by
        ext z; fin_cases z <;> simp [mask2]
      rw [hSc_eq]
      exact (isInvariant_ofActionTable_set_iff t ht _).mpr hSc

theorem isIndecomposable_ofActionTable3_iff {M : Type*} [Monoid M] [Fintype M]
    (t : M → Fin 3 → Option (Fin 3)) (ht : IsActionTable M 3 t) :
    (ofActionTable t ht).IsIndecomposable ↔ isIndecTable3 M t = true := by
  classical
  rw [PartialMonoidAction.isIndecomposable_iff_not_exists_compl]
  simp only [isIndecTable3, decide_eq_true_eq, isInvariantMask3]
  refine not_congr ⟨fun ⟨S, ⟨x, hx⟩, ⟨y, hy⟩, hS, hSc⟩ ↦ ?_,
    fun ⟨b, hb0, hb1, hS, hSc⟩ ↦ ?_⟩
  · let b : Bool × Bool × Bool :=
      (decide ((0 : Fin 3) ∈ S), decide ((1 : Fin 3) ∈ S), decide ((2 : Fin 3) ∈ S))
    have hS_eq : S = {z | mask3 b z = true} := by
      ext z; fin_cases z <;> simp [b, mask3]
    have hSc_eq : Sᶜ = {z | mask3 (!b.1, !b.2.1, !b.2.2) z = true} := by
      ext z; fin_cases z <;> simp [b, mask3]
    refine ⟨b, ?_, ?_, (isInvariant_ofActionTable_set_iff t ht _).mp (hS_eq ▸ hS),
      (isInvariant_ofActionTable_set_iff t ht _).mp (hSc_eq ▸ hSc)⟩
    · intro h0; have hmem : x ∈ ({z | mask3 b z = true} : Set (Fin 3)) := hS_eq ▸ hx
      rw [h0] at hmem; fin_cases x <;> simp [mask3] at hmem
    · intro h1; have hmem : y ∈ ({z | mask3 (!b.1, !b.2.1, !b.2.2) z = true} : Set (Fin 3)) :=
        hSc_eq ▸ hy
      rw [h1] at hmem; fin_cases y <;> simp [mask3] at hmem
  · refine ⟨{z | mask3 b z = true}, ?_, ?_,
      (isInvariant_ofActionTable_set_iff t ht _).mpr hS, ?_⟩
    · rcases b with ⟨_ | _, _ | _, _ | _⟩
      · exact absurd rfl hb0
      · exact ⟨2, by simp [mask3]⟩
      · exact ⟨1, by simp [mask3]⟩
      · exact ⟨1, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
    · rcases b with ⟨_ | _, _ | _, _ | _⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨0, by simp [mask3]⟩
      · exact ⟨1, by simp [mask3]⟩
      · exact ⟨1, by simp [mask3]⟩
      · exact ⟨2, by simp [mask3]⟩
      · exact absurd rfl hb1
    · have hSc_eq : ({z | mask3 b z = true} : Set (Fin 3))ᶜ =
          {z | mask3 (!b.1, !b.2.1, !b.2.2) z = true} := by
        ext z; fin_cases z <;> simp [mask3]
      rw [hSc_eq]
      exact (isInvariant_ofActionTable_set_iff t ht _).mpr hSc

end BooleanBridges

end Papers.arxiv_2607_22946

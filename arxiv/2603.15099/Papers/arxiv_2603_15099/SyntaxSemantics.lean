module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Laštovička, "Completeness of Relational
   Algebra via Cylindric Algebra", arXiv:2603.15099 (v1), https://arxiv.org/abs/2603.15099.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import PaperLib.Topology.Spectral.QuantifierAlgebra

/-!
# First-Order Logic, Cylindric Set Algebras, and Relational Algebra

Formalizes Sections 2 and 3 of Jan Laštovička, *Completeness of Relational Algebra via Cylindric
Algebra* (`arXiv:2603.15099v1`): first-order formulas over a finite type `(R, δ, X)`, set-valued
valuation semantics via cylindrifications and diagonals, the `CylindricBooleanAlgebra` structure
on `Set (X → M)`, relational algebra operations (`⋈`, `π`, `σ`, `ρ`), the Imieliński–Lipski
embedding `ε`, and relational expressions over a database scheme.

## Main declarations
- `Formula`: first-order formulas over `(R, δ, X)` with `1`, `r(x₁,…,xₙ)`, `x ≈ y`, `¬`, `∧`, `∨`,
  `∃`.
- `Formula.fv`: finite set of free variables `FV(φ)`.
- `DBStructure`: database structure interpreting each `r : R` as a relation on `Fin (δ r) → M`.
- `cylOp`, `diagSet`, `cylOpSet`: coordinate cylindrifications `C_x`, diagonals `D_{xy}`, and `C_S`.
- `Formula.eval`: set of valuations `‖φ‖_M` satisfying `φ`.
- `relJoin`, `relProj`, `relSelectEq`, `relRename`: relational algebra operators.
- `imliEmbed`, `imliEmbed_union`, `imliEmbed_sdiff`, `imliEmbed_relJoin`, `imliEmbed_relProj`,
  `imliEmbed_relSelectEq`, `imliEmbed_relRename`: Imieliński–Lipski embedding and homomorphism
  laws.
- `DBScheme`, `RelExpr`, `RelExpr.scheme`, `RelExpr.eval`: database schemes and relational
  expressions.
-/

public section

namespace Papers.arxiv_2603_15099

/-! ### Section 2: First-order syntax and free variables -/

/-- First-order formulas over a relational signature `(R, δ)` and variable set `X`. -/
inductive Formula (R : Type*) (δ : R → ℕ) (X : Type*) : Type _ where
  /-- Tautology `1`. -/
  | verum : Formula R δ X
  /-- Relational atom `r(x₁, …, xₙ)`. -/
  | rel (r : R) (args : Fin (δ r) → X) : Formula R δ X
  /-- Equality atom `x₁ ≈ x₂`. -/
  | eq (x₁ x₂ : X) : Formula R δ X
  /-- Negation `¬φ`. -/
  | not (φ : Formula R δ X) : Formula R δ X
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula R δ X) : Formula R δ X
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Formula R δ X) : Formula R δ X
  /-- Existential quantification `(∃x)φ`. -/
  | exists_ (x : X) (φ : Formula R δ X) : Formula R δ X
  deriving DecidableEq

namespace Formula

variable {R : Type*} {δ : R → ℕ} {X : Type*}

/-- Implication abbreviation `(φ ⇒ ψ) := (¬φ ∨ ψ)`. -/
def imp (φ ψ : Formula R δ X) : Formula R δ X := or (not φ) ψ

/-- Equivalence abbreviation `(φ ⇔ ψ) := ((φ ⇒ ψ) ∧ (ψ ⇒ φ))`. -/
def iff (φ ψ : Formula R δ X) : Formula R δ X := and (imp φ ψ) (imp ψ φ)

/-- Universal quantification abbreviation `(∀x)φ := ¬(∃x)¬φ`. -/
def forall_ (x : X) (φ : Formula R δ X) : Formula R δ X := not (exists_ x (not φ))

/-- Block existential quantification `(∃S)φ` along the canonical linear order of `X`. -/
def existsSet [LinearOrder X] (S : Finset X) (φ : Formula R δ X) : Formula R δ X :=
  (S.sort (· ≤ ·)).foldr exists_ φ

/-- Block universal quantification `(∀S)φ` along the canonical linear order of `X`. -/
def forallSet [LinearOrder X] (S : Finset X) (φ : Formula R δ X) : Formula R δ X :=
  (S.sort (· ≤ ·)).foldr forall_ φ

/-- Single-variable substitution abbreviation `φ[x/y] := (∃x)(φ ∧ (x ≈ y))`. -/
def substVar (φ : Formula R δ X) (x y : X) : Formula R δ X :=
  exists_ x (and φ (eq x y))

/-- Simultaneous sequential variable substitution `φ[x₁/y₁, …, xₙ/yₙ]`. -/
def substVars {n : ℕ} (φ : Formula R δ X) (xs ys : Fin n → X) : Formula R δ X :=
  (List.finRange n).foldl (fun acc i ↦ substVar acc (xs i) (ys i)) φ

/-- Definitional expansion of `imp`. -/
theorem imp_def (φ ψ : Formula R δ X) : imp φ ψ = or (not φ) ψ := by rfl

/-- Definitional expansion of `iff`. -/
theorem iff_def (φ ψ : Formula R δ X) : iff φ ψ = and (imp φ ψ) (imp ψ φ) := by rfl

/-- Definitional expansion of `forall_`. -/
theorem forall_def (x : X) (φ : Formula R δ X) : forall_ x φ = not (exists_ x (not φ)) := by rfl

/-- Definitional expansion of `substVar`. -/
theorem substVar_def (φ : Formula R δ X) (x y : X) :
    substVar φ x y = exists_ x (and φ (eq x y)) := by rfl

section FreeVars

variable [DecidableEq X]

/-- The finite set `FV(φ)` of free variables of a formula `φ`. -/
def fv : Formula R δ X → Finset X
  | verum => ∅
  | rel _ args => Finset.univ.image args
  | eq x₁ x₂ => {x₁, x₂}
  | not φ => fv φ
  | and φ ψ => fv φ ∪ fv ψ
  | or φ ψ => fv φ ∪ fv ψ
  | exists_ x φ => (fv φ).erase x

@[simp] theorem fv_verum : fv (verum : Formula R δ X) = ∅ := by rfl
@[simp] theorem fv_rel (r : R) (args : Fin (δ r) → X) :
    fv (rel r args) = Finset.univ.image args := by rfl
@[simp] theorem fv_eq (x₁ x₂ : X) : fv (eq (R := R) (δ := δ) x₁ x₂) = {x₁, x₂} := by rfl
@[simp] theorem fv_not (φ : Formula R δ X) : fv (not φ) = fv φ := by rfl
@[simp] theorem fv_and (φ ψ : Formula R δ X) : fv (and φ ψ) = fv φ ∪ fv ψ := by rfl
@[simp] theorem fv_or (φ ψ : Formula R δ X) : fv (or φ ψ) = fv φ ∪ fv ψ := by rfl
@[simp] theorem fv_exists_ (x : X) (φ : Formula R δ X) : fv (exists_ x φ) = (fv φ).erase x := by
  rfl

@[simp] theorem fv_imp (φ ψ : Formula R δ X) : fv (imp φ ψ) = fv φ ∪ fv ψ := by rfl

@[simp] theorem fv_substVar (φ : Formula R δ X) (x y : X) :
    fv (substVar φ x y) = (fv φ ∪ {x, y}).erase x := by
  simp [substVar]

end FreeVars

/-- Free variables of `(∃S)φ` equal `FV(φ) \ S`. -/
@[simp] theorem fv_existsSet [LinearOrder X] (S : Finset X) (φ : Formula R δ X) :
    fv (existsSet S φ) = fv φ \ S := by
  have hfold : ∀ (L : List X) (ψ : Formula R δ X),
      fv (L.foldr exists_ ψ) = fv ψ \ L.toFinset := by
    intro L
    induction L with
    | nil => intro ψ; simp
    | cons a L ih =>
      intro ψ
      simp [ih, Finset.sdiff_insert, Finset.erase_eq]
  rw [existsSet, hfold, Finset.sort_toFinset]

end Formula

/-! ### Section 2: Valuations, cylindrifications, diagonals, and formula semantics -/

/-- A database structure of signature `(R, δ)` over domain `M`. -/
structure DBStructure (R : Type*) (δ : R → ℕ) (M : Type*) where
  /-- Interpretation `r^M ⊆ M^{δ(r)}` of each relation symbol `r`. -/
  interp : ∀ r : R, Set (Fin (δ r) → M)

/-- Valuations `v : X → M` are functions from variables to the domain. -/
abbrev Valuation (X M : Type*) := X → M

/-- Two valuations agree outside variable `x` (`u =_x v`). -/
def agreeOutside {X M : Type*} (x : X) (u v : Valuation X M) : Prop :=
  ∀ y : X, y ≠ x → u y = v y

/-- Two valuations agree outside a finite set of variables `S` (`u =_S v`). -/
def agreeOutsideSet {X M : Type*} (S : Finset X) (u v : Valuation X M) : Prop :=
  ∀ y : X, y ∉ S → u y = v y

@[simp] theorem agreeOutside_iff {X M : Type*} {x : X} {u v : Valuation X M} :
    agreeOutside x u v ↔ ∀ y : X, y ≠ x → u y = v y := by rfl

@[simp] theorem agreeOutsideSet_iff {X M : Type*} {S : Finset X} {u v : Valuation X M} :
    agreeOutsideSet S u v ↔ ∀ y : X, y ∉ S → u y = v y := by rfl

/-- Single-variable cylindrification operator `C_x` on sets of valuations. -/
def cylOp {X M : Type*} (x : X) (V : Set (Valuation X M)) : Set (Valuation X M) :=
  {v | ∃ u ∈ V, agreeOutside x u v}

/-- Diagonal set `D_{xy} = {v | v(x) = v(y)}`. -/
def diagSet {X M : Type*} (x y : X) : Set (Valuation X M) :=
  {v | v x = v y}

/-- Definitional link to `setCylOp` from `PaperLib.Topology.Spectral.QuantifierAlgebra`. -/
theorem cylOp_eq_setCylOp {X M : Type*} (x : X) (V : Set (Valuation X M)) :
    cylOp x V = setCylOp x V := by
  exact Set.ext fun _ ↦ ⟨fun ⟨u, hu, huv⟩ ↦ ⟨u, hu, fun j hj ↦ (huv j hj).symm⟩,
    fun ⟨u, hu, hvu⟩ ↦ ⟨u, hu, fun j hj ↦ (hvu j hj).symm⟩⟩

/-- Definitional link to `setDiag` from `PaperLib.Topology.Spectral.QuantifierAlgebra`. -/
theorem diagSet_eq_setDiag {X M : Type*} (x y : X) :
    (diagSet x y : Set (Valuation X M)) = setDiag x y := by rfl

/-- Tarski's set-theoretic `CylindricBooleanAlgebra` structure on `Set (Valuation X M)`. -/
@[instance_reducible]
def valCylindricAlgebra (X M : Type*) : CylindricBooleanAlgebra X (Set (Valuation X M)) :=
  setCylindricBooleanAlgebra X M

section CylindrificationLaws

variable {X M : Type*}

@[simp] theorem mem_cylOp {x : X} {V : Set (Valuation X M)} {v : Valuation X M} :
    v ∈ cylOp x V ↔ ∃ u ∈ V, ∀ y : X, y ≠ x → u y = v y := by rfl

@[simp] theorem mem_diagSet {x y : X} {v : Valuation X M} :
    v ∈ diagSet x y ↔ v x = v y := by rfl

/-- Extensiveness: `V ⊆ C_x(V)`. -/
theorem subset_cylOp (x : X) (V : Set (Valuation X M)) : V ⊆ cylOp x V := by
  exact fun v hv ↦ ⟨v, hv, fun _ _ ↦ rfl⟩

/-- Monotonicity of `C_x`. -/
theorem cylOp_mono (x : X) {V W : Set (Valuation X M)} (h : V ⊆ W) : cylOp x V ⊆ cylOp x W := by
  exact fun _ ⟨u, hu, huv⟩ ↦ ⟨u, h hu, huv⟩

/-- `C_x(∅) = ∅`. -/
@[simp] theorem cylOp_empty (x : X) : cylOp x (∅ : Set (Valuation X M)) = ∅ := by
  ext v; simp

/-- `C_x(univ) = univ`. -/
@[simp] theorem cylOp_univ (x : X) : cylOp x (Set.univ : Set (Valuation X M)) = Set.univ := by
  exact Set.eq_univ_of_forall fun v ↦ ⟨v, trivial, fun _ _ ↦ rfl⟩

/-- `C_x(V ∪ W) = C_x(V) ∪ C_x(W)`. -/
@[simp] theorem cylOp_union (x : X) (V W : Set (Valuation X M)) :
    cylOp x (V ∪ W) = cylOp x V ∪ cylOp x W := by
  ext v
  simp only [mem_cylOp, Set.mem_union]
  constructor
  · rintro ⟨u, hu | hu, huv⟩
    · exact Or.inl ⟨u, hu, huv⟩
    · exact Or.inr ⟨u, hu, huv⟩
  · rintro (⟨u, hu, huv⟩ | ⟨u, hu, huv⟩)
    · exact ⟨u, Or.inl hu, huv⟩
    · exact ⟨u, Or.inr hu, huv⟩

/-- Commutation `C_x(C_y(V)) = C_y(C_x(V))`. -/
theorem cylOp_comm (x y : X) (V : Set (Valuation X M)) :
    cylOp x (cylOp y V) = cylOp y (cylOp x V) := by
  simp only [cylOp_eq_setCylOp]
  exact (setCylindricBooleanAlgebra X M).cylOp_comm x y V

/-- Quasi-multiplicativity `C_x(V ∩ C_x(W)) = C_x(V) ∩ C_x(W)`. -/
theorem cylOp_inter_cylOp (x : X) (V W : Set (Valuation X M)) :
    cylOp x (V ∩ cylOp x W) = cylOp x V ∩ cylOp x W := by
  simp only [cylOp_eq_setCylOp]
  exact (setCylindricBooleanAlgebra X M).cylOp_inf_cylOp x V W

/-- Lemma `lem:Cx_overline` (1): `(C_x(V))ᶜ ⊆ Vᶜ`. -/
theorem compl_cylOp_subset (x : X) (V : Set (Valuation X M)) : (cylOp x V)ᶜ ⊆ Vᶜ :=
  Set.compl_subset_compl.mpr (subset_cylOp x V)

/-- Lemma `lem:Cx_overline` (2): `C_x((C_x(V))ᶜ) = (C_x(V))ᶜ`. -/
theorem cylOp_compl_cylOp (x : X) (V : Set (Valuation X M)) :
    cylOp x (cylOp x V)ᶜ = (cylOp x V)ᶜ := by
  refine Set.Subset.antisymm (fun v ⟨v', hv', hv'v⟩ hcv ↦ ?_) (subset_cylOp x _)
  obtain ⟨v'', hv'', hv''v⟩ := hcv
  exact hv' ⟨v'', hv'', fun y hy ↦ (hv''v y hy).trans (hv'v y hy).symm⟩

/-- Lemma `lem:Cx_overline` (3): `(C_x(V))ᶜ ⊆ C_x(Vᶜ)`. -/
theorem compl_cylOp_subset_cylOp_compl (x : X) (V : Set (Valuation X M)) :
    (cylOp x V)ᶜ ⊆ cylOp x Vᶜ := by
  rw [← cylOp_compl_cylOp x V]
  exact cylOp_mono x (compl_cylOp_subset x V)

/-- Diagonal self-identity `D_{xx} = univ`. -/
@[simp] theorem diagSet_self (x : X) : (diagSet x x : Set (Valuation X M)) = Set.univ := by
  exact Set.eq_univ_of_forall fun _ ↦ rfl

/-- Diagonal symmetry `D_{xy} = D_{yx}`. -/
theorem diagSet_comm (x y : X) :
    (diagSet x y : Set (Valuation X M)) = diagSet y x := by
  exact Set.ext fun _ ↦ eq_comm

/-- Diagonal transitivity `D_{xy} ∩ D_{yz} ⊆ D_{xz}`. -/
theorem diagSet_inter_subset {x y z : X} :
    (diagSet x y : Set (Valuation X M)) ∩ diagSet y z ⊆ diagSet x z := by
  exact fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-- Cylindrification outside `x, y` fixes `D_{xy}` when `z ≠ x` and `z ≠ y`. -/
theorem cylOp_diagSet_of_ne {x y z : X} (hzx : z ≠ x) (hzy : z ≠ y) :
    cylOp z (diagSet x y : Set (Valuation X M)) = diagSet x y := by
  ext v
  simp only [mem_cylOp, mem_diagSet]
  refine ⟨fun ⟨u, hu, huv⟩ ↦ (huv x hzx.symm).symm.trans (hu.trans (huv y hzy.symm)),
    fun hv ↦ ⟨v, hv, fun _ _ ↦ rfl⟩⟩

/-- Set cylindrification `C_S(V)` defined along the linear order of `X`. -/
def cylOpSet [LinearOrder X] (S : Finset X) (V : Set (Valuation X M)) : Set (Valuation X M) :=
  (S.sort (· ≤ ·)).foldr cylOp V

/-- Explicit characterization of `cylOpSet S V` via `agreeOutsideSet S`. -/
theorem mem_cylOpSet_iff [LinearOrder X]
    {S : Finset X} {V : Set (Valuation X M)} {v : Valuation X M} :
    v ∈ cylOpSet S V ↔ ∃ u ∈ V, agreeOutsideSet S u v := by
  classical
  have hfold : ∀ (L : List X) (W : Set (Valuation X M)) (w : Valuation X M),
      w ∈ L.foldr cylOp W ↔ ∃ u ∈ W, ∀ y, y ∉ L → u y = w y := by
    intro L
    induction L with
    | nil =>
      intro W w
      simp only [List.foldr_nil, List.not_mem_nil, not_false_eq_true, forall_true_left]
      exact ⟨fun hw ↦ ⟨w, hw, fun _ ↦ rfl⟩, fun ⟨u, hu, huw⟩ ↦ (funext huw) ▸ hu⟩
    | cons a L ih =>
      intro W w
      simp only [List.foldr_cons, mem_cylOp, ih, List.mem_cons]
      constructor
      · rintro ⟨w', ⟨u, hu, huw'⟩, hw'w⟩
        exact ⟨u, hu, fun y hy ↦
          (huw' y fun h ↦ hy (Or.inr h)).trans (hw'w y fun h ↦ hy (Or.inl h))⟩
      · rintro ⟨u, hu, huw⟩
        refine ⟨fun y ↦ if y = a then u y else w y, ⟨u, hu, fun y hyL ↦ ?_⟩, fun y hya ↦ ?_⟩
        · by_cases hya : y = a
          · simp [hya]
          · simp [hya, huw y fun h ↦ h.elim hya hyL]
        · simp [hya]
  rw [cylOpSet, hfold]
  simp only [agreeOutsideSet, Finset.mem_sort]

/-- Extensiveness of `cylOpSet`: `V ⊆ C_S(V)`. -/
theorem subset_cylOpSet [LinearOrder X] (S : Finset X) (V : Set (Valuation X M)) :
    V ⊆ cylOpSet S V :=
  fun v hv ↦ mem_cylOpSet_iff.mpr ⟨v, hv, fun _ _ ↦ rfl⟩

/-- Monotonicity of `cylOpSet`. -/
theorem cylOpSet_mono [LinearOrder X] (S : Finset X)
    {V W : Set (Valuation X M)} (h : V ⊆ W) : cylOpSet S V ⊆ cylOpSet S W :=
  fun _ hv ↦
    let ⟨u, hu, huv⟩ := mem_cylOpSet_iff.mp hv
    mem_cylOpSet_iff.mpr ⟨u, h hu, huv⟩

/-- `cylOpSet S univ = univ`. -/
@[simp] theorem cylOpSet_univ [LinearOrder X] (S : Finset X) :
    cylOpSet S (Set.univ : Set (Valuation X M)) = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ mem_cylOpSet_iff.mpr ⟨v, trivial, fun _ _ ↦ rfl⟩

/-- `cylOpSet S (V ∪ W) = cylOpSet S V ∪ cylOpSet S W`. -/
@[simp] theorem cylOpSet_union [LinearOrder X]
    (S : Finset X) (V W : Set (Valuation X M)) :
    cylOpSet S (V ∪ W) = cylOpSet S V ∪ cylOpSet S W := by
  ext v
  simp only [mem_cylOpSet_iff, Set.mem_union]
  constructor
  · rintro ⟨u, hu | hu, huv⟩
    · exact Or.inl ⟨u, hu, huv⟩
    · exact Or.inr ⟨u, hu, huv⟩
  · rintro (⟨u, hu, huv⟩ | ⟨u, hu, huv⟩)
    · exact ⟨u, Or.inl hu, huv⟩
    · exact ⟨u, Or.inr hu, huv⟩

/-- `cylOpSet` splits over union of variable sets: `C_{S₁ ∪ S₂}(V) = C_{S₁}(C_{S₂}(V))`. -/
theorem cylOpSet_union_vars [LinearOrder X]
    (S₁ S₂ : Finset X) (V : Set (Valuation X M)) :
    cylOpSet (S₁ ∪ S₂) V = cylOpSet S₁ (cylOpSet S₂ V) := by
  ext v
  simp only [mem_cylOpSet_iff, agreeOutsideSet_iff]
  constructor
  · rintro ⟨u, hu, huv⟩
    refine ⟨fun y ↦ if y ∈ S₁ then u y else v y, ⟨u, hu, fun y hy₂ ↦ ?_⟩,
      fun y hy₁ ↦ by simp [hy₁]⟩
    by_cases hy₁ : y ∈ S₁
    · simp [hy₁]
    · simp [hy₁, huv y fun h ↦ (Finset.mem_union.mp h).elim hy₁ hy₂]
  · rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩
    exact ⟨u, hu, fun y hy ↦
      (huw y fun h ↦ hy (Finset.mem_union_right _ h)).trans
        (hwv y fun h ↦ hy (Finset.mem_union_left _ h))⟩

/-- `cylOpSet` commutes with single `cylOp`: `C_S(C_x(V)) = C_x(C_S(V))`. -/
theorem cylOpSet_cylOp_comm [LinearOrder X]
    (S : Finset X) (x : X) (V : Set (Valuation X M)) :
    cylOpSet S (cylOp x V) = cylOp x (cylOpSet S V) := by
  classical
  have hsingle : ∀ (W : Set (Valuation X M)), cylOpSet {x} W = cylOp x W := by
    intro W
    ext v
    simp [mem_cylOpSet_iff]
  rw [← hsingle, ← cylOpSet_union_vars, Finset.union_comm, cylOpSet_union_vars, hsingle]

/-- `cylOpSet` over `insert x S` equals `cylOp x (cylOpSet S V)`. -/
theorem cylOpSet_insert [LinearOrder X]
    (x : X) (S : Finset X) (V : Set (Valuation X M)) :
    cylOpSet (insert x S) V = cylOp x (cylOpSet S V) := by
  have hsingle : ∀ (W : Set (Valuation X M)), cylOpSet {x} W = cylOp x W := by
    intro W
    ext v
    simp [mem_cylOpSet_iff]
  rw [← Finset.singleton_union, cylOpSet_union_vars, hsingle]

/-- `cylOpSet` over `∅` is the identity. -/
@[simp] theorem cylOpSet_empty_vars [LinearOrder X] (V : Set (Valuation X M)) :
    cylOpSet (∅ : Finset X) V = V := by
  simp [cylOpSet]

end CylindrificationLaws

/-! ### Formula valuation semantics `‖φ‖_M` -/

namespace Formula

variable {R : Type*} {δ : R → ℕ} {X M : Type*}

/-- Valuation set `‖φ‖_M ⊆ (X → M)` of a formula `φ` in structure `M`. -/
def eval (st : DBStructure R δ M) : Formula R δ X → Set (Valuation X M)
  | verum => Set.univ
  | rel r args => {v | (fun i ↦ v (args i)) ∈ st.interp r}
  | eq x₁ x₂ => diagSet x₁ x₂
  | not φ => (eval st φ)ᶜ
  | and φ ψ => eval st φ ∩ eval st ψ
  | or φ ψ => eval st φ ∪ eval st ψ
  | exists_ x φ => cylOp x (eval st φ)

@[simp] theorem eval_verum (st : DBStructure R δ M) :
    eval st (verum : Formula R δ X) = Set.univ := by rfl
@[simp] theorem eval_rel (st : DBStructure R δ M) (r : R) (args : Fin (δ r) → X) :
    eval st (rel r args) = {v | (fun i ↦ v (args i)) ∈ st.interp r} := by rfl
@[simp] theorem eval_eq (st : DBStructure R δ M) (x₁ x₂ : X) :
    eval st (eq x₁ x₂) = diagSet x₁ x₂ := by rfl
@[simp] theorem eval_not (st : DBStructure R δ M) (φ : Formula R δ X) :
    eval st (not φ) = (eval st φ)ᶜ := by rfl
@[simp] theorem eval_and (st : DBStructure R δ M) (φ ψ : Formula R δ X) :
    eval st (and φ ψ) = eval st φ ∩ eval st ψ := by rfl
@[simp] theorem eval_or (st : DBStructure R δ M) (φ ψ : Formula R δ X) :
    eval st (or φ ψ) = eval st φ ∪ eval st ψ := by rfl
@[simp] theorem eval_exists_ (st : DBStructure R δ M) (x : X) (φ : Formula R δ X) :
    eval st (exists_ x φ) = cylOp x (eval st φ) := by rfl

@[simp] theorem eval_substVar (st : DBStructure R δ M) (φ : Formula R δ X) (x y : X) :
    eval st (substVar φ x y) = cylOp x (eval st φ ∩ diagSet x y) := by rfl

/-- Valuation of `(∃S)φ` equals `C_S(‖φ‖_M)`. -/
@[simp] theorem eval_existsSet [LinearOrder X] (st : DBStructure R δ M)
    (S : Finset X) (φ : Formula R δ X) :
    eval st (existsSet S φ) = cylOpSet S (eval st φ) := by
  have hfold : ∀ (L : List X) (ψ : Formula R δ X),
      eval st (L.foldr exists_ ψ) = L.foldr cylOp (eval st ψ) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a L ih => intro ψ; simp [ih]
  rw [existsSet, hfold, cylOpSet]

/-- Coincidence lemma: membership in `‖φ‖_M` depends only on `FV(φ)`. -/
theorem eval_mem_congr [DecidableEq X] (st : DBStructure R δ M) (φ : Formula R δ X)
    {u v : Valuation X M} (huv : ∀ y ∈ fv φ, u y = v y) :
    u ∈ eval st φ ↔ v ∈ eval st φ := by
  induction φ generalizing u v with
  | verum => simp
  | rel r args =>
    simp only [eval_rel, Set.mem_ofPred_eq]
    have hargs : (fun i ↦ u (args i)) = (fun i ↦ v (args i)) :=
      funext fun i ↦ huv (args i) (Finset.mem_image_of_mem args (Finset.mem_univ i))
    rw [hargs]
  | eq x₁ x₂ =>
    simp only [eval_eq, mem_diagSet]
    rw [huv x₁ (by simp), huv x₂ (by simp)]
  | not φ ih =>
    simp only [eval_not, Set.mem_compl_iff]
    exact not_congr (ih huv)
  | and φ ψ ih₁ ih₂ =>
    simp only [eval_and, Set.mem_inter_iff]
    exact and_congr
      (ih₁ fun y hy ↦ huv y (Finset.mem_union_left _ hy))
      (ih₂ fun y hy ↦ huv y (Finset.mem_union_right _ hy))
  | or φ ψ ih₁ ih₂ =>
    simp only [eval_or, Set.mem_union]
    exact or_congr
      (ih₁ fun y hy ↦ huv y (Finset.mem_union_left _ hy))
      (ih₂ fun y hy ↦ huv y (Finset.mem_union_right _ hy))
  | exists_ x φ ih =>
    simp only [eval_exists_, mem_cylOp]
    constructor
    · rintro ⟨u', hu', hu'u⟩
      refine ⟨fun y ↦ if y = x then u' y else v y, ?_, fun y hy ↦ by simp [hy]⟩
      refine (ih fun y hy ↦ ?_).mp hu'
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, hu'u y hyx, huv y (Finset.mem_erase.mpr ⟨hyx, hy⟩)]
    · rintro ⟨v', hv', hv'v⟩
      refine ⟨fun y ↦ if y = x then v' y else u y, ?_, fun y hy ↦ by simp [hy]⟩
      refine (ih fun y hy ↦ ?_).mp hv'
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, hv'v y hyx, (huv y (Finset.mem_erase.mpr ⟨hyx, hy⟩)).symm]

/-- If `x ∉ FV(φ)`, then `C_x(‖φ‖_M) = ‖φ‖_M`. -/
theorem cylOp_eval_of_not_mem_fv [DecidableEq X] (st : DBStructure R δ M)
    {φ : Formula R δ X} {x : X} (hx : x ∉ fv φ) :
    cylOp x (eval st φ) = eval st φ := by
  refine Set.Subset.antisymm (fun v ⟨u, hu, huv⟩ ↦ ?_) (subset_cylOp x _)
  exact (eval_mem_congr st φ fun y hy ↦ huv y fun hyx ↦ hx (hyx ▸ hy)).mp hu

/-- If `S ∩ FV(φ) = ∅`, then `C_S(‖φ‖_M) = ‖φ‖_M`. -/
theorem cylOpSet_eval_of_disjoint_fv [LinearOrder X] (st : DBStructure R δ M)
    {φ : Formula R δ X} {S : Finset X} (hS : Disjoint S (fv φ)) :
    cylOpSet S (eval st φ) = eval st φ := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (subset_cylOpSet S _)
  obtain ⟨u, hu, huv⟩ := mem_cylOpSet_iff.mp hv
  exact (eval_mem_congr st φ fun y hy ↦ huv y (Finset.disjoint_right.mp hS hy)).mp hu

end Formula

/-! ### Section 3: Relational algebra and Imieliński–Lipski embedding -/

section RelationalAlgebra

variable {X M : Type*}

/-- Restrict a tuple over `S` to a subscheme `S' ⊆ S`. -/
def tupleRestrict {S S' : Finset X} (h : S' ⊆ S) (t : S → M) : S' → M :=
  fun x ↦ t ⟨x.1, h x.2⟩

/-- Restrict a full valuation `v : X → M` to a scheme `S : Finset X`. -/
def tupleRestrictUniv {S : Finset X} (v : Valuation X M) : S → M :=
  fun x ↦ v x.1

/-- Natural join `T₁ ⋈ T₂` of relations over `S₁` and `S₂`. -/
def relJoin [DecidableEq X] {S₁ S₂ : Finset X}
    (T₁ : Set (S₁ → M)) (T₂ : Set (S₂ → M)) : Set ((S₁ ∪ S₂ : Finset X) → M) :=
  {t | tupleRestrict Finset.subset_union_left t ∈ T₁ ∧
       tupleRestrict Finset.subset_union_right t ∈ T₂}

/-- Projection `π_{S'}(T)` of a relation over `S` onto `S' ⊆ S`. -/
def relProj {S S' : Finset X} (h : S' ⊆ S) (T : Set (S → M)) : Set (S' → M) :=
  {t' | ∃ t ∈ T, tupleRestrict h t = t'}

/-- Equality restriction `σ_{x₁ ≈ x₂}(T)` on a relation over `S` with `x₁, x₂ ∈ S`. -/
def relSelectEq {S : Finset X} (x₁ x₂ : X) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (T : Set (S → M)) : Set (S → M) :=
  {t ∈ T | t ⟨x₁, hx₁⟩ = t ⟨x₂, hx₂⟩}

/-- Tuple renaming `ρ_{y ← x}(t)` from scheme `S` (`x ∈ S, y ∉ S`) to `(S.erase x) ∪ {y}`. -/
def tupleRename [DecidableEq X] {S : Finset X} (x y : X) (hx : x ∈ S) (_hy : y ∉ S)
    (t : S → M) : ((S.erase x) ∪ {y} : Finset X) → M :=
  fun z ↦
    if hzy : z.1 = y then t ⟨x, hx⟩
    else t ⟨z.1, Finset.mem_of_mem_erase
      (Or.resolve_right (Finset.mem_union.mp z.2) (by simpa using hzy))⟩

/-- Relational renaming `ρ_{y ← x}(T)` for `x ∈ S` and `y ∉ S`. -/
def relRename [DecidableEq X] {S : Finset X} (x y : X) (hx : x ∈ S) (hy : y ∉ S)
    (T : Set (S → M)) : Set (((S.erase x) ∪ {y} : Finset X) → M) :=
  {t' | ∃ t ∈ T, tupleRename x y hx hy t = t'}

@[simp] theorem tupleRestrict_apply {S S' : Finset X} (h : S' ⊆ S) (t : S → M) (x : S') :
    tupleRestrict h t x = t ⟨x.1, h x.2⟩ := by rfl

@[simp] theorem tupleRestrictUniv_apply {S : Finset X} (v : Valuation X M) (x : S) :
    tupleRestrictUniv v x = v x.1 := by rfl

@[simp] theorem mem_relJoin [DecidableEq X] {S₁ S₂ : Finset X}
    {T₁ : Set (S₁ → M)} {T₂ : Set (S₂ → M)} {t : (S₁ ∪ S₂ : Finset X) → M} :
    t ∈ relJoin T₁ T₂ ↔
      tupleRestrict Finset.subset_union_left t ∈ T₁ ∧
      tupleRestrict Finset.subset_union_right t ∈ T₂ := by rfl

@[simp] theorem mem_relProj {S S' : Finset X} {h : S' ⊆ S}
    {T : Set (S → M)} {t' : S' → M} :
    t' ∈ relProj h T ↔ ∃ t ∈ T, tupleRestrict h t = t' := by rfl

@[simp] theorem mem_relSelectEq {S : Finset X} {x₁ x₂ : X} {hx₁ : x₁ ∈ S} {hx₂ : x₂ ∈ S}
    {T : Set (S → M)} {t : S → M} :
    t ∈ relSelectEq x₁ x₂ hx₁ hx₂ T ↔ t ∈ T ∧ t ⟨x₁, hx₁⟩ = t ⟨x₂, hx₂⟩ := by rfl

@[simp] theorem tupleRename_apply_eq [DecidableEq X] {S : Finset X} (x y : X)
    (hx : x ∈ S) (hy : y ∉ S) (t : S → M) :
    tupleRename x y hx hy t ⟨y, Finset.mem_union_right _ (Finset.mem_singleton_self y)⟩ =
      t ⟨x, hx⟩ := by
  simp [tupleRename]

theorem tupleRename_apply_of_ne [DecidableEq X] {S : Finset X} (x y : X)
    (hx : x ∈ S) (hy : y ∉ S) (t : S → M) (z : ((S.erase x) ∪ {y} : Finset X))
    (hzy : z.1 ≠ y) :
    tupleRename x y hx hy t z =
      t ⟨z.1, Finset.mem_of_mem_erase
        (Or.resolve_right (Finset.mem_union.mp z.2) (by simpa using hzy))⟩ := by
  simp [tupleRename, hzy]

@[simp] theorem mem_relRename [DecidableEq X] {S : Finset X} {x y : X}
    {hx : x ∈ S} {hy : y ∉ S} {T : Set (S → M)} {t' : ((S.erase x) ∪ {y} : Finset X) → M} :
    t' ∈ relRename x y hx hy T ↔ ∃ t ∈ T, tupleRename x y hx hy t = t' := by rfl

/-- Imieliński–Lipski embedding `ε(T) = {v : X → M | v|_S ∈ T}` for a relation `T` over `S`. -/
def imliEmbed {S : Finset X} (T : Set (S → M)) : Set (Valuation X M) :=
  {v | tupleRestrictUniv v ∈ T}

@[simp] theorem mem_imliEmbed {S : Finset X} {T : Set (S → M)} {v : Valuation X M} :
    v ∈ imliEmbed T ↔ tupleRestrictUniv v ∈ T := by rfl

/-- Theorem `thm:imli` (1): `ε(T₁ ∪ T₂) = ε(T₁) ∪ ε(T₂)`. -/
theorem imliEmbed_union {S : Finset X} (T₁ T₂ : Set (S → M)) :
    imliEmbed (T₁ ∪ T₂) = imliEmbed T₁ ∪ imliEmbed T₂ := by rfl

/-- Theorem `thm:imli` (2): `ε(T₁ \ T₂) = ε(T₁) ∩ (ε(T₂))ᶜ`. -/
theorem imliEmbed_sdiff {S : Finset X} (T₁ T₂ : Set (S → M)) :
    imliEmbed (T₁ \ T₂) = imliEmbed T₁ ∩ (imliEmbed T₂)ᶜ := by rfl

/-- Theorem `thm:imli` (3): `ε(T₁ ⋈ T₂) = ε(T₁) ∩ ε(T₂)`. -/
theorem imliEmbed_relJoin [DecidableEq X] {S₁ S₂ : Finset X}
    (T₁ : Set (S₁ → M)) (T₂ : Set (S₂ → M)) :
    imliEmbed (relJoin T₁ T₂) = imliEmbed T₁ ∩ imliEmbed T₂ := by rfl

/-- Theorem `thm:imli` (4): `ε(π_{S'}(T)) = C_{S \ S'}(ε(T))` for `S' ⊆ S`. -/
theorem imliEmbed_relProj [LinearOrder X] {S S' : Finset X} (h : S' ⊆ S)
    (T : Set (S → M)) :
    imliEmbed (relProj h T) = cylOpSet (S \ S') (imliEmbed T) := by
  ext v
  simp only [mem_imliEmbed, mem_relProj, mem_cylOpSet_iff, agreeOutsideSet_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨t, ht, htv⟩
    refine ⟨fun y ↦ if hy : y ∈ S then t ⟨y, hy⟩ else v y, ?_, fun y hy ↦ ?_⟩
    · have hrestr : tupleRestrictUniv
          (fun y ↦ if hy : y ∈ S then t ⟨y, hy⟩ else v y) = t := by
        ext ⟨y, hyS⟩; simp [hyS]
      rwa [hrestr]
    · by_cases hyS : y ∈ S
      · have hyS' : y ∈ S' := Classical.not_not.mp fun hnS' ↦ hy ⟨hyS, hnS'⟩
        have hval := congrFun htv ⟨y, hyS'⟩
        simpa [hyS] using hval
      · simp [hyS]
  · rintro ⟨u, hu, huv⟩
    refine ⟨tupleRestrictUniv u, hu, ?_⟩
    ext ⟨y, hyS'⟩
    simp only [tupleRestrict_apply, tupleRestrictUniv_apply]
    exact huv y fun hdiff ↦ hdiff.2 hyS'

/-- Theorem `thm:imli` (5): `ε(σ_{x ≈ y}(T)) = ε(T) ∩ D_{xy}` for `x, y ∈ S`. -/
theorem imliEmbed_relSelectEq {S : Finset X} (x y : X) (hx : x ∈ S) (hy : y ∈ S)
    (T : Set (S → M)) :
    imliEmbed (relSelectEq x y hx hy T) = imliEmbed T ∩ diagSet x y := by rfl

/-- Theorem `thm:imli` (6): `ε(ρ_{y ← x}(T)) = C_x(ε(T) ∩ D_{xy})` for `x ∈ S`, `y ∉ S`. -/
theorem imliEmbed_relRename [DecidableEq X] {S : Finset X} (x y : X) (hx : x ∈ S) (hy : y ∉ S)
    (T : Set (S → M)) :
    imliEmbed (relRename x y hx hy T) = cylOp x (imliEmbed T ∩ diagSet x y) := by
  ext v
  simp only [mem_imliEmbed, mem_relRename, mem_cylOp, Set.mem_inter_iff, mem_diagSet]
  constructor
  · rintro ⟨t, ht, htv⟩
    let u : Valuation X M := fun w ↦ if hw : w ∈ S then t ⟨w, hw⟩ else v w
    have hu_restr : tupleRestrictUniv u = t := by
      ext ⟨w, hwS⟩; simp [u, hwS]
    have hvy : v y = t ⟨x, hx⟩ := by
      have hval := congrFun htv ⟨y, Finset.mem_union_right _ (Finset.mem_singleton_self y)⟩
      simpa [tupleRename] using hval.symm
    have huy : u y = t ⟨x, hx⟩ := by simp [u, hy, hvy]
    have hux : u x = t ⟨x, hx⟩ := by simp [u, hx]
    refine ⟨u, ⟨hu_restr.symm ▸ ht, hux.trans huy.symm⟩, fun w hwx ↦ ?_⟩
    by_cases hwS : w ∈ S
    · have hwS' : w ∈ (S.erase x) ∪ {y} :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwx, hwS⟩)
      have hwy : w ≠ y := fun h ↦ hy (h ▸ hwS)
      have hval := congrFun htv ⟨w, hwS'⟩
      simpa [u, hwS, tupleRename, hwy] using hval
    · simp [u, hwS]
  · rintro ⟨u, ⟨huT, huxy⟩, huv⟩
    refine ⟨tupleRestrictUniv u, huT, ?_⟩
    ext ⟨z, hzS'⟩
    simp only [tupleRename, tupleRestrictUniv_apply]
    split_ifs with hzy
    · subst hzy
      have hyx : z ≠ x := fun h ↦ hy (h ▸ hx)
      exact huxy.trans (huv z hyx)
    · have hz_erase : z ∈ S.erase x :=
        Or.resolve_right (Finset.mem_union.mp hzS') (by simpa using hzy)
      exact huv z (Finset.ne_of_mem_erase hz_erase)

end RelationalAlgebra

/-! ### Section 3: Database schemes, relational expressions, and finite-domain databases -/

/-- A database scheme `(R, δ, X, F)` assigns a distinct variable tuple `vars r` to each `r : R`. -/
structure DBScheme (R : Type*) (δ : R → ℕ) (X : Type*) where
  /-- Pairwise distinct variables `x₁, …, xₙ` for each relation symbol `r : R`. -/
  vars : ∀ r : R, Fin (δ r) ↪ X

/-- Relational algebra expressions over a database scheme `sch : DBScheme R δ X`. -/
inductive RelExpr {R : Type*} {δ : R → ℕ} {X : Type*} [DecidableEq X]
    (sch : DBScheme R δ X) : Type _ where
  /-- Nullary tautology relation `DEE` over `∅`. -/
  | dee : RelExpr sch
  /-- Base relation `r` over `range (sch.vars r)`. -/
  | rel (r : R) : RelExpr sch
  /-- Union `E₁ ∪ E₂` over matching schemes. -/
  | union (E₁ E₂ : RelExpr sch) : RelExpr sch
  /-- Difference `E₁ - E₂` over matching schemes. -/
  | diff (E₁ E₂ : RelExpr sch) : RelExpr sch
  /-- Natural join `E₁ ⋈ E₂`. -/
  | join (E₁ E₂ : RelExpr sch) : RelExpr sch
  /-- Projection `π_{S'}(E)` onto `S' ⊆ S(E)`. -/
  | proj (S' : Finset X) (E : RelExpr sch) : RelExpr sch
  /-- Selection `σ_{x₁ ≈ x₂}(E)` with `x₁, x₂ ∈ S(E)`. -/
  | selectEq (x₁ x₂ : X) (E : RelExpr sch) : RelExpr sch
  /-- Renaming `ρ_{y ← x}(E)` with `x ∈ S(E)` and `y ∉ S(E)`. -/
  | rename (x y : X) (E : RelExpr sch) : RelExpr sch

namespace RelExpr

variable {R : Type*} {δ : R → ℕ} {X M : Type*} [DecidableEq X] {sch : DBScheme R δ X}

/-- The relation scheme `S(E) ⊆ X` of a relational expression `E` (exposed because `eval` returns
`Set (scheme E → M)`). -/
@[expose] def scheme : RelExpr sch → Finset X
  | dee => ∅
  | rel r => Finset.univ.image (sch.vars r)
  | union E₁ _ => scheme E₁
  | diff E₁ _ => scheme E₁
  | join E₁ E₂ => scheme E₁ ∪ scheme E₂
  | proj S' _ => S'
  | selectEq _ _ E => scheme E
  | rename x y E => (scheme E).erase x ∪ {y}

@[simp] theorem scheme_dee : scheme (dee : RelExpr sch) = ∅ := rfl
@[simp] theorem scheme_rel (r : R) :
    scheme (rel (sch := sch) r) = Finset.univ.image (sch.vars r) := rfl
@[simp] theorem scheme_union (E₁ E₂ : RelExpr sch) : scheme (union E₁ E₂) = scheme E₁ := rfl
@[simp] theorem scheme_diff (E₁ E₂ : RelExpr sch) : scheme (diff E₁ E₂) = scheme E₁ := rfl
@[simp] theorem scheme_join (E₁ E₂ : RelExpr sch) :
    scheme (join E₁ E₂) = scheme E₁ ∪ scheme E₂ := rfl
@[simp] theorem scheme_proj (S' : Finset X) (E : RelExpr sch) : scheme (proj S' E) = S' := rfl
@[simp] theorem scheme_selectEq (x₁ x₂ : X) (E : RelExpr sch) :
    scheme (selectEq x₁ x₂ E) = scheme E := rfl
@[simp] theorem scheme_rename (x y : X) (E : RelExpr sch) :
    scheme (rename x y E) = (scheme E).erase x ∪ {y} := rfl

/-- Well-formedness of a relational expression with respect to scheme compatibility guards. -/
def IsWellFormed : RelExpr sch → Prop
  | dee => True
  | rel _ => True
  | union E₁ E₂ => IsWellFormed E₁ ∧ IsWellFormed E₂ ∧ scheme E₁ = scheme E₂
  | diff E₁ E₂ => IsWellFormed E₁ ∧ IsWellFormed E₂ ∧ scheme E₁ = scheme E₂
  | join E₁ E₂ => IsWellFormed E₁ ∧ IsWellFormed E₂
  | proj S' E => IsWellFormed E ∧ S' ⊆ scheme E
  | selectEq x₁ x₂ E => IsWellFormed E ∧ x₁ ∈ scheme E ∧ x₂ ∈ scheme E
  | rename x y E => IsWellFormed E ∧ x ∈ scheme E ∧ y ∉ scheme E

@[simp] theorem isWellFormed_dee : IsWellFormed (dee : RelExpr sch) := by trivial
@[simp] theorem isWellFormed_rel (r : R) : IsWellFormed (rel (sch := sch) r) := by trivial
@[simp] theorem isWellFormed_union_iff {E₁ E₂ : RelExpr sch} :
    IsWellFormed (union E₁ E₂) ↔ IsWellFormed E₁ ∧ IsWellFormed E₂ ∧ scheme E₁ = scheme E₂ := by
  rfl
@[simp] theorem isWellFormed_diff_iff {E₁ E₂ : RelExpr sch} :
    IsWellFormed (diff E₁ E₂) ↔ IsWellFormed E₁ ∧ IsWellFormed E₂ ∧ scheme E₁ = scheme E₂ := by
  rfl
@[simp] theorem isWellFormed_join_iff {E₁ E₂ : RelExpr sch} :
    IsWellFormed (join E₁ E₂) ↔ IsWellFormed E₁ ∧ IsWellFormed E₂ := by rfl
@[simp] theorem isWellFormed_proj_iff {S' : Finset X} {E : RelExpr sch} :
    IsWellFormed (proj S' E) ↔ IsWellFormed E ∧ S' ⊆ scheme E := by rfl
@[simp] theorem isWellFormed_selectEq_iff {x₁ x₂ : X} {E : RelExpr sch} :
    IsWellFormed (selectEq x₁ x₂ E) ↔ IsWellFormed E ∧ x₁ ∈ scheme E ∧ x₂ ∈ scheme E := by rfl
@[simp] theorem isWellFormed_rename_iff {x y : X} {E : RelExpr sch} :
    IsWellFormed (rename x y E) ↔ IsWellFormed E ∧ x ∈ scheme E ∧ y ∉ scheme E := by rfl

/-- Semantics `‖E‖_M ⊆ (S(E) → M)` of a relational expression `E` in a database `M`. -/
def eval (st : DBStructure R δ M) : (E : RelExpr sch) → Set (scheme E → M)
  | dee => Set.univ
  | rel r =>
    {t | (fun i ↦ t ⟨sch.vars r i,
      Finset.mem_image_of_mem (sch.vars r) (Finset.mem_univ i)⟩) ∈ st.interp r}
  | union E₁ E₂ =>
    if h : scheme E₁ = scheme E₂ then
      eval st E₁ ∪ (h ▸ eval st E₂)
    else ∅
  | diff E₁ E₂ =>
    if h : scheme E₁ = scheme E₂ then
      eval st E₁ \ (h ▸ eval st E₂)
    else ∅
  | join E₁ E₂ => relJoin (eval st E₁) (eval st E₂)
  | proj S' E =>
    if h : S' ⊆ scheme E then
      relProj h (eval st E)
    else ∅
  | selectEq x₁ x₂ E =>
    if h : x₁ ∈ scheme E ∧ x₂ ∈ scheme E then
      relSelectEq x₁ x₂ h.1 h.2 (eval st E)
    else ∅
  | rename x y E =>
    if h : x ∈ scheme E ∧ y ∉ scheme E then
      relRename x y h.1 h.2 (eval st E)
    else ∅

@[simp] theorem eval_dee (st : DBStructure R δ M) :
    eval st (dee : RelExpr sch) = Set.univ := by rfl

@[simp] theorem eval_rel (st : DBStructure R δ M) (r : R) :
    eval st (rel (sch := sch) r) =
      {t | (fun i ↦ t ⟨sch.vars r i,
        Finset.mem_image_of_mem (sch.vars r) (Finset.mem_univ i)⟩) ∈ st.interp r} := by rfl

theorem eval_union_of_eq (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : scheme E₁ = scheme E₂) :
    eval st (union E₁ E₂) = eval st E₁ ∪ (h ▸ eval st E₂) := by
  simp only [eval, h, ↓reduceDIte]; rfl

theorem eval_union_of_ne (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : scheme E₁ ≠ scheme E₂) :
    eval st (union E₁ E₂) = ∅ := by
  exact dite_eq_right_iff.mpr fun hp ↦ (h hp).elim

theorem eval_diff_of_eq (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : scheme E₁ = scheme E₂) :
    eval st (diff E₁ E₂) = eval st E₁ \ (h ▸ eval st E₂) := by
  simp only [eval, h, ↓reduceDIte]; rfl

theorem eval_diff_of_ne (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : scheme E₁ ≠ scheme E₂) :
    eval st (diff E₁ E₂) = ∅ := by
  exact dite_eq_right_iff.mpr fun hp ↦ (h hp).elim

@[simp] theorem eval_join (st : DBStructure R δ M) (E₁ E₂ : RelExpr sch) :
    eval st (join E₁ E₂) = relJoin (eval st E₁) (eval st E₂) := by rfl

theorem eval_proj_of_subset (st : DBStructure R δ M) {S' : Finset X} {E : RelExpr sch}
    (h : S' ⊆ scheme E) :
    eval st (proj S' E) = relProj h (eval st E) := by
  simp only [eval, h, ↓reduceDIte]; rfl

theorem eval_proj_of_not_subset (st : DBStructure R δ M) {S' : Finset X} {E : RelExpr sch}
    (h : ¬ S' ⊆ scheme E) :
    eval st (proj S' E) = ∅ := by
  exact dite_eq_right_iff.mpr fun hp ↦ (h hp).elim

theorem eval_selectEq_of_mem (st : DBStructure R δ M) {x₁ x₂ : X} {E : RelExpr sch}
    (hx₁ : x₁ ∈ scheme E) (hx₂ : x₂ ∈ scheme E) :
    eval st (selectEq x₁ x₂ E) = relSelectEq x₁ x₂ hx₁ hx₂ (eval st E) := by
  simp only [eval, hx₁, hx₂, and_self, ↓reduceDIte]; rfl

theorem eval_selectEq_of_not_mem (st : DBStructure R δ M) {x₁ x₂ : X} {E : RelExpr sch}
    (h : ¬ (x₁ ∈ scheme E ∧ x₂ ∈ scheme E)) :
    eval st (selectEq x₁ x₂ E) = ∅ := by
  exact dite_eq_right_iff.mpr fun hp ↦ (h hp).elim

theorem eval_rename_of_mem (st : DBStructure R δ M) {x y : X} {E : RelExpr sch}
    (hx : x ∈ scheme E) (hy : y ∉ scheme E) :
    eval st (rename x y E) = relRename x y hx hy (eval st E) := by
  change (if h : x ∈ scheme E ∧ y ∉ scheme E then relRename x y h.1 h.2 (eval st E) else ∅) =
    relRename x y hx hy (eval st E)
  simp only [hx, hy, not_false_eq_true, and_self, ↓reduceDIte]

theorem eval_rename_of_not_mem (st : DBStructure R δ M) {x y : X} {E : RelExpr sch}
    (h : ¬ (x ∈ scheme E ∧ y ∉ scheme E)) :
    eval st (rename x y E) = ∅ := by
  exact dite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-- Imieliński–Lipski embedding of `rel r` equals the valuation set of the scheme atom
`r(x₁,…,xₙ)`. -/
theorem imliEmbed_eval_rel (st : DBStructure R δ M) (r : R) :
    imliEmbed (eval st (rel (sch := sch) r)) = Formula.eval st (Formula.rel r (sch.vars r)) := by
  ext v
  simp only [mem_imliEmbed, eval_rel, Set.mem_ofPred_eq, Formula.eval_rel, tupleRestrictUniv_apply]

end RelExpr

/-! ### Finite-domain databases over an ambient value universe -/

/-- A finite-domain database `M` over an attribute-value universe `U`, consisting of a non-empty
finite domain `M = dom ⊆ U` and relations `interp r ⊆ dom^{δ(r)}`. -/
structure Database (R : Type*) (δ : R → ℕ) (U : Type*) where
  /-- Non-empty finite domain `M` of the database. -/
  dom : Finset U
  /-- Non-emptiness of the domain `M`. -/
  dom_nonempty : dom.Nonempty
  /-- Relation interpretation `r^M` for each `r : R`. -/
  interp : ∀ r : R, Set (Fin (δ r) → U)
  /-- Every tuple in `r^M` takes values in `dom`. -/
  interp_dom : ∀ (r : R) (t : Fin (δ r) → U), t ∈ interp r → ∀ i : Fin (δ r), t i ∈ dom

namespace Database

variable {R : Type*} {δ : R → ℕ} {X U : Type*}

/-- Canonical `DBStructure` on the subtype `db.dom` induced by a `Database`. -/
def toStructure (db : Database R δ U) : DBStructure R δ db.dom where
  interp r := {t | (fun i ↦ (t i).1) ∈ db.interp r}

@[simp] theorem mem_toStructure_interp (db : Database R δ U) (r : R) (t : Fin (δ r) → db.dom) :
    t ∈ (db.toStructure).interp r ↔ (fun i ↦ (t i).1) ∈ db.interp r := by rfl

/-- Non-emptiness instance on `db.dom`. -/
instance instNonemptyDom (db : Database R δ U) : Nonempty db.dom :=
  db.dom_nonempty.to_subtype

/-- Lift a relation over `S` on `db.dom` to a set of ambient tuples `S → U`. -/
def liftRel {S : Finset X} (db : Database R δ U) (T : Set (S → db.dom)) : Set (S → U) :=
  (fun (t : S → db.dom) (x : S) ↦ (t x).1) '' T

@[simp] theorem mem_liftRel {S : Finset X} (db : Database R δ U)
    {T : Set (S → db.dom)} {t : S → U} :
    t ∈ db.liftRel T ↔ ∃ t₀ ∈ T, (fun x ↦ (t₀ x).1) = t := by rfl

/-- Projection `π_S(V)` of a valuation set `V ⊆ (X → M)` onto scheme `S : Finset X`. -/
def valProj (S : Finset X) {M : Type*} (V : Set (Valuation X M)) : Set (S → M) :=
  {t | ∃ v ∈ V, tupleRestrictUniv v = t}

@[simp] theorem mem_valProj {S : Finset X} {M : Type*}
    {V : Set (Valuation X M)} {t : S → M} :
    t ∈ valProj S V ↔ ∃ v ∈ V, tupleRestrictUniv v = t := by rfl

/-- Two databases over `U` differ only in domains if `r^{M₁} = r^{M₂}` for all `r : R`. -/
def DifferOnlyInDomains (M₁ M₂ : Database R δ U) : Prop :=
  ∀ r : R, M₁.interp r = M₂.interp r

@[simp] theorem differOnlyInDomains_iff {M₁ M₂ : Database R δ U} :
    DifferOnlyInDomains M₁ M₂ ↔ ∀ r : R, M₁.interp r = M₂.interp r := by rfl

/-- Active domain `A(M) ⊆ M` consisting of all values occurring in tuples of `r^M`. -/
noncomputable def activeDomain [Fintype R] (db : Database R δ U) : Finset U := by
  classical
  exact db.dom.filter fun u ↦ ∃ (r : R) (t : Fin (δ r) → U), t ∈ db.interp r ∧ ∃ i, t i = u

theorem mem_activeDomain_iff [Fintype R] (db : Database R δ U) {u : U} :
    u ∈ db.activeDomain ↔ ∃ (r : R) (t : Fin (δ r) → U), t ∈ db.interp r ∧ ∃ i, t i = u := by
  classical
  simp only [activeDomain, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨r, t, ht, i, hti⟩ ↦ ⟨hti ▸ db.interp_dom r t ht i, r, t, ht, i, hti⟩⟩

theorem activeDomain_subset_dom [Fintype R] (db : Database R δ U) :
    db.activeDomain ⊆ db.dom := by
  intro u hu
  obtain ⟨r, t, ht, i, rfl⟩ := (mem_activeDomain_iff db).mp hu
  exact db.interp_dom r t ht i

end Database

end Papers.arxiv_2603_15099

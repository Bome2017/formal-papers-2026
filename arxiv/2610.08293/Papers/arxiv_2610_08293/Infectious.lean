module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "On Three-Valued
   Dependence-Like Logics", arXiv:2610.08293 (v1), https://arxiv.org/abs/2610.08293, DOI:
   https://doi.org/10.12775/LLP.2026.016. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08293.Syntax

/-!
# Infectious Logical Matrices and the Ciuni–Ferguson–Szmuc Characterization

Formalizes logical matrices with an infectious truth value and proves the theorem of Ciuni,
Ferguson, and Szmuc (2019) characterizing the consequence relations of the two infectious extensions
$\mathcal{M}_{\mathbf{S}} = \langle V \cup \{i\}, C^i, D \rangle$ and
$\mathcal{M}_{\mathbf{T}} = \langle V \cup \{i\}, C^i, D \cup \{i\} \rangle$ of a logical matrix
$\mathcal{M}_{\mathbf{L}} = \langle V, C, D \rangle$ in terms of $\mathbf{L}$ and variable
inclusion.

## Main declarations

- `Papers.arxiv_2610_08293.IsInfectiousValue`, `Papers.arxiv_2610_08293.HasInfectiousValue`,
  `Papers.arxiv_2610_08293.IsInfectiousLogic`: infectious truth values, matrices, and logics.
- `Papers.arxiv_2610_08293.infectiousStruct`, `Papers.arxiv_2610_08293.infectiousMatrixS`,
  `Papers.arxiv_2610_08293.infectiousMatrixT`: infectious extension of an algebraic structure and
  its two designated-value choices (`D` and `D ∪ {none}`).
- `Papers.arxiv_2610_08293.ciuni_ferguson_szmuc_S`,
  `Papers.arxiv_2610_08293.ciuni_ferguson_szmuc_T`: variable-inclusion characterization of
  consequence in $\mathcal{M}_{\mathbf{S}}$ and $\mathcal{M}_{\mathbf{T}}$.

## Source correspondence

- `Dependence.tex` (`arXiv:2610.08293v1`), Section 2:
  - Definitions 2.2–2.5: logical matrix $\langle V, C, D \rangle$, logic
    $\{\langle \Gamma, \Delta \rangle : \Gamma \models_{\mathbf{L}} \Delta\}$, infectious value
    $i \in V$, and infectious logic.
  - Theorem (Ciuni, Ferguson, and Szmuc 2019): characterization of
    $\Gamma \models_{\mathbf{S}} \Delta$ and $\Gamma \models_{\mathbf{T}} \Delta$ via
    $\Gamma \models_{\mathbf{L}} \Delta'$ with
    $\mathrm{var}(\Delta') \subseteq \mathrm{var}(\Gamma)$ and $\Gamma' \models_{\mathbf{L}} \Delta$
    with $\mathrm{var}(\Gamma') \subseteq \mathrm{var}(\Delta)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

open FirstOrder FirstOrder.Language MatrixLogic

section InfectiousDefinitions

universe u v w

/-- An element `i : A` is an infectious value of an `L`-algebra `A` iff every `n`-ary operation
outputs `i` whenever at least one of its arguments equals `i`. -/
def IsInfectiousValue (L : Language.{u, v}) (A : Type w) [L.Structure A] (i : A) : Prop :=
  ∀ (n : ℕ) (f : L.Functions n) (ts : Fin n → A),
    (∃ j : Fin n, ts j = i) → Structure.funMap f ts = i

/-- Definitional characterization of `IsInfectiousValue`. -/
@[simp, grind =]
theorem isInfectiousValue_iff (L : Language.{u, v}) (A : Type w) [L.Structure A] (i : A) :
    IsInfectiousValue L A i ↔
      ∀ (n : ℕ) (f : L.Functions n) (ts : Fin n → A),
        (∃ j : Fin n, ts j = i) → Structure.funMap f ts = i := Iff.rfl

/-- An `L`-algebra `A` has an infectious value iff there exists `i : A` satisfying
`IsInfectiousValue L A i`. -/
def HasInfectiousValue (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∃ i : A, IsInfectiousValue L A i

/-- Definitional characterization of `HasInfectiousValue`. -/
@[simp, grind =]
theorem hasInfectiousValue_iff (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    HasInfectiousValue L A ↔ ∃ i : A, IsInfectiousValue L A i := Iff.rfl

/-- A set-set consequence relation `R` over `L` and variable type `P` is an infectious logic iff it
is determined by some logical matrix possessing an infectious truth value. -/
def IsInfectiousLogic (L : Language.{u, v}) (P : Type*)
    (R : SetSetRelation L P) : Prop :=
  ∃ (A : Type (max u v)) (_ : L.Structure A) (_ : Nonempty A)
    (M : LogicalMatrix L A), HasInfectiousValue L A ∧ M.setSetRel P = R

end InfectiousDefinitions

section CiuniFergusonSzmuc

universe u v w

variable {L : Language.{u, v}} {V : Type w}

/-- Infectious extension of `Structure.funMap` from `V` to `Option V`, where `none` plays the role
of the newly adjoined infectious truth value $i \notin V$. -/
def infectiousFunMap [IsEmpty (L.Functions 0)] [L.Structure V] :
    ∀ {n : ℕ}, L.Functions n → (Fin n → Option V) → Option V
  | 0, f, _ => False.elim (IsEmpty.false f)
  | _ + 1, f, ts => by
    classical
    exact if h : ∀ j, (ts j).isSome then
      some (Structure.funMap f (fun j ↦ (ts j).get (h j)))
    else
      none

/-- Infectious `L`-structure on `Option V` obtained by adjoining `none` as an infectious element to
an `L`-structure on `V` whose function symbols all have positive finite arity. -/
@[instance_reducible]
def infectiousStruct (L : Language.{u, v}) (V : Type w)
    [IsEmpty (L.Functions 0)] [L.Structure V] : L.Structure (Option V) where
  funMap := infectiousFunMap
  RelMap _ _ := False

/-- Local `L.Structure (Option V)` instance using `infectiousStruct L V`. -/
local instance instInfectiousStruct [IsEmpty (L.Functions 0)] [L.Structure V] :
    L.Structure (Option V) :=
  infectiousStruct L V

/-- `none` is an infectious value of `infectiousStruct L V`. -/
theorem isInfectiousValue_none [IsEmpty (L.Functions 0)] [L.Structure V] :
    IsInfectiousValue L (Option V) none := by
  intro n f ts ⟨j, hj⟩
  cases n with
  | zero => exact False.elim (IsEmpty.false f)
  | succ m =>
    change infectiousFunMap f ts = none
    classical
    simp only [infectiousFunMap, dite_eq_right_iff]
    intro hall
    have hsome := hall j
    rw [hj] at hsome
    cases hsome

/-- `infectiousStruct L V` has an infectious value (`none`). -/
theorem hasInfectiousValue_infectiousStruct [IsEmpty (L.Functions 0)] [L.Structure V] :
    HasInfectiousValue L (Option V) :=
  ⟨none, isInfectiousValue_none⟩

/-- Under `infectiousStruct L V`, a term evaluates to `none` iff at least one variable occurring in
the term is assigned `none`. -/
theorem realize_infectious_eq_none_iff [IsEmpty (L.Functions 0)] [L.Structure V]
    {P : Type*} (v : P → Option V) (t : L.Term P) :
    t.realize (M := Option V) v = none ↔ ∃ p ∈ t.vars, v p = none := by
  induction t with
  | var p =>
    simp only [Term.realize_var, Term.vars_var, Set.mem_singleton_iff, exists_eq_left]
  | @func n f ts ih =>
    cases n with
    | zero => exact False.elim (IsEmpty.false f)
    | succ m =>
      change infectiousFunMap f (fun j ↦ (ts j).realize (M := Option V) v) = none ↔
        ∃ p ∈ (Term.func f ts).vars, v p = none
      classical
      simp only [infectiousFunMap, dite_eq_right_iff, Term.vars_func, Set.mem_iUnion]
      constructor
      · intro h
        by_contra hno
        push Not at hno
        have hall : ∀ j : Fin (m + 1), ((ts j).realize (M := Option V) v).isSome := by
          intro j
          cases hval : (ts j).realize (M := Option V) v with
          | none =>
            obtain ⟨p, hp, hvp⟩ := (ih j).mp hval
            exact False.elim (hno p ⟨j, hp⟩ hvp)
          | some _ => rfl
        exact Option.some_ne_none _ (h hall)
      · rintro ⟨p, ⟨j, hp⟩, hvp⟩ hall
        have hnone : (ts j).realize (M := Option V) v = none := (ih j).mpr ⟨p, hp, hvp⟩
        have hsome := hall j
        rw [hnone] at hsome
        cases hsome

/-- If `v : P → Option V` agrees with `w : P → V` via `some` on all variables of `t`, then
`t` evaluates under `infectiousStruct L V` to `some (t.realize w)`. -/
theorem realize_infectious_eq_some [IsEmpty (L.Functions 0)] [L.Structure V]
    {P : Type*} (v : P → Option V) (w : P → V) (t : L.Term P)
    (hw : ∀ p ∈ t.vars, v p = some (w p)) :
    t.realize (M := Option V) v = some (t.realize w) := by
  induction t with
  | var p =>
    simp only [Term.realize_var]
    exact hw p (by simp only [Term.vars_var, Set.mem_singleton_iff])
  | @func n f ts ih =>
    cases n with
    | zero => exact False.elim (IsEmpty.false f)
    | succ m =>
      change infectiousFunMap f (fun j ↦ (ts j).realize (M := Option V) v) =
        some (Structure.funMap (M := V) f (fun j ↦ (ts j).realize w))
      classical
      have hj_eq : ∀ j : Fin (m + 1),
          (ts j).realize (M := Option V) v = some ((ts j).realize w) := by
        intro j
        refine ih j fun p hp ↦ hw p ?_
        simp only [Term.vars_func, Set.mem_iUnion]
        exact ⟨j, hp⟩
      have hall : ∀ j : Fin (m + 1), ((ts j).realize (M := Option V) v).isSome := by
        intro j
        rw [hj_eq j]
        rfl
      simp only [infectiousFunMap]
      split_ifs
      rw [Option.some.injEq]
      refine congrArg (Structure.funMap (M := V) f) (funext fun j ↦ ?_)
      have hget : (((ts j).realize (M := Option V) v).get (hall j)) = (ts j).realize w := by
        simp only [hj_eq j, Option.get_some]
      exact hget

/-- The first infectious matrix $\mathcal{M}_{\mathbf{S}} = \langle V \cup \{i\}, C^i, D \rangle$
of Ciuni, Ferguson, and Szmuc, where the infectious value `none` is undesignated. -/
def infectiousMatrixS [IsEmpty (L.Functions 0)] [L.Structure V] [Nonempty V]
    (M : LogicalMatrix L V) : LogicalMatrix L (Option V) where
  designated := {x | ∃ d ∈ M.designated, x = some d}

/-- Membership in the designated set of `infectiousMatrixS M`. -/
@[simp, grind =]
theorem mem_infectiousMatrixS_designated_iff [IsEmpty (L.Functions 0)] [L.Structure V] [Nonempty V]
    (M : LogicalMatrix L V) (x : Option V) :
    x ∈ (infectiousMatrixS M).designated ↔ ∃ d ∈ M.designated, x = some d := Iff.rfl

/-- The second infectious matrix
$\mathcal{M}_{\mathbf{T}} = \langle V \cup \{i\}, C^i, D \cup \{i\} \rangle$ of Ciuni, Ferguson,
and Szmuc, where the infectious value `none` is designated. -/
def infectiousMatrixT [IsEmpty (L.Functions 0)] [L.Structure V] [Nonempty V]
    (M : LogicalMatrix L V) : LogicalMatrix L (Option V) where
  designated := insert none {x | ∃ d ∈ M.designated, x = some d}

/-- Membership in the designated set of `infectiousMatrixT M`. -/
@[simp, grind =]
theorem mem_infectiousMatrixT_designated_iff [IsEmpty (L.Functions 0)] [L.Structure V] [Nonempty V]
    (M : LogicalMatrix L V) (x : Option V) :
    x ∈ (infectiousMatrixT M).designated ↔
      x = none ∨ ∃ d ∈ M.designated, x = some d := Iff.rfl

/-- **Theorem (Ciuni, Ferguson, and Szmuc 2019, Part 1)**:
$\Gamma \models_{\mathbf{S}} \Delta$ iff there is $\Delta' \subseteq \Delta$ such that
$\mathrm{var}(\Delta') \subseteq \mathrm{var}(\Gamma)$ and $\Gamma \models_{\mathbf{L}} \Delta'$. -/
theorem ciuni_ferguson_szmuc_S [IsEmpty (L.Functions 0)] [L.Structure V] [Nonempty V]
    (M : LogicalMatrix L V) (P : Type*) (Γ Δ : Set (L.Term P)) :
    (infectiousMatrixS M).setSetRel P Γ Δ ↔
      ∃ Δ' ⊆ Δ, (⋃ φ ∈ Δ', φ.vars) ⊆ (⋃ γ ∈ Γ, γ.vars) ∧ M.setSetRel P Γ Δ' := by
  classical
  rw [LogicalMatrix.setSetRel_iff]
  constructor
  · intro hS
    refine ⟨{δ ∈ Δ | δ.vars ⊆ ⋃ γ ∈ Γ, γ.vars}, fun _ h ↦ h.1, ?_, ?_⟩
    · intro p hp
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hp
      obtain ⟨δ, ⟨_, hsub⟩, hpδ⟩ := hp
      exact hsub hpδ
    · rw [LogicalMatrix.setSetRel_iff]
      intro w hw
      let v : P → Option V := fun p ↦ if p ∈ ⋃ γ ∈ Γ, γ.vars then some (w p) else none
      have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ (infectiousMatrixS M).designated := by
        intro γ hγ
        have hreal : γ.realize v = some (γ.realize w) := by
          refine realize_infectious_eq_some v w γ fun p hp ↦ ?_
          have hpΓ : p ∈ ⋃ γ' ∈ Γ, γ'.vars := Set.mem_biUnion hγ hp
          simp only [v, hpΓ, ↓reduceIte]
        simp only [infectiousMatrixS, Set.mem_ofPred_eq]
        exact ⟨γ.realize w, hw γ hγ, hreal⟩
      obtain ⟨δ, hδΔ, hδdes⟩ := hS v hvΓ
      simp only [infectiousMatrixS, Set.mem_ofPred_eq] at hδdes
      obtain ⟨d, hdD, hδd⟩ := hδdes
      have hδvars : δ.vars ⊆ ⋃ γ ∈ Γ, γ.vars := by
        intro p hpδ
        by_contra hpΓ
        have hnone : δ.realize v = none :=
          (realize_infectious_eq_none_iff v δ).mpr ⟨p, hpδ, by simp only [v, hpΓ, ↓reduceIte]⟩
        rw [hδd] at hnone
        cases hnone
      refine ⟨δ, ⟨hδΔ, hδvars⟩, ?_⟩
      have hreal : δ.realize v = some (δ.realize w) := by
        refine realize_infectious_eq_some v w δ fun p hp ↦ ?_
        have hpΓ := hδvars hp
        simp only [v, hpΓ, ↓reduceIte]
      rw [hreal] at hδd
      cases hδd
      exact hdD
  · rintro ⟨Δ', hΔ'Δ, hvars, hL⟩ v hvΓ
    obtain ⟨w₀⟩ := (inferInstance : Nonempty V)
    let w : P → V := fun p ↦ (v p).getD w₀
    have hv_some_Γ : ∀ γ ∈ Γ, ∀ p ∈ γ.vars, v p = some (w p) := by
      intro γ hγ p hp
      have hγdes := hvΓ γ hγ
      simp only [infectiousMatrixS, Set.mem_ofPred_eq] at hγdes
      obtain ⟨d, _, hγd⟩ := hγdes
      cases hvp : v p with
      | none =>
        have hnone : γ.realize v = none :=
          (realize_infectious_eq_none_iff v γ).mpr ⟨p, hp, hvp⟩
        rw [hγd] at hnone
        cases hnone
      | some a => simp only [w, hvp, Option.getD_some]
    have hwΓ : ∀ γ ∈ Γ, γ.realize w ∈ M.designated := by
      intro γ hγ
      have hγdes := hvΓ γ hγ
      simp only [infectiousMatrixS, Set.mem_ofPred_eq] at hγdes
      obtain ⟨d, hdD, hγd⟩ := hγdes
      have hreal := realize_infectious_eq_some v w γ (hv_some_Γ γ hγ)
      rw [hreal] at hγd
      cases hγd
      exact hdD
    rw [LogicalMatrix.setSetRel_iff] at hL
    obtain ⟨δ, hδΔ', hδD⟩ := hL w hwΓ
    have hreal : δ.realize v = some (δ.realize w) := by
      refine realize_infectious_eq_some v w δ fun p hp ↦ ?_
      have hpΓ : p ∈ ⋃ γ ∈ Γ, γ.vars := hvars (Set.mem_biUnion hδΔ' hp)
      simp only [Set.mem_iUnion, exists_prop] at hpΓ
      obtain ⟨γ, hγ, hpγ⟩ := hpΓ
      exact hv_some_Γ γ hγ p hpγ
    refine ⟨δ, hΔ'Δ hδΔ', ?_⟩
    simp only [infectiousMatrixS, Set.mem_ofPred_eq]
    exact ⟨δ.realize w, hδD, hreal⟩

/-- **Theorem (Ciuni, Ferguson, and Szmuc 2019, Part 2)**:
$\Gamma \models_{\mathbf{T}} \Delta$ iff there is $\Gamma' \subseteq \Gamma$ such that
$\mathrm{var}(\Gamma') \subseteq \mathrm{var}(\Delta)$ and $\Gamma' \models_{\mathbf{L}} \Delta$. -/
theorem ciuni_ferguson_szmuc_T [IsEmpty (L.Functions 0)] [L.Structure V] [Nonempty V]
    (M : LogicalMatrix L V) (P : Type*) (Γ Δ : Set (L.Term P)) :
    (infectiousMatrixT M).setSetRel P Γ Δ ↔
      ∃ Γ' ⊆ Γ, (⋃ γ ∈ Γ', γ.vars) ⊆ (⋃ δ ∈ Δ, δ.vars) ∧ M.setSetRel P Γ' Δ := by
  classical
  rw [LogicalMatrix.setSetRel_iff]
  constructor
  · intro hT
    refine ⟨{γ ∈ Γ | γ.vars ⊆ ⋃ δ ∈ Δ, δ.vars}, fun _ h ↦ h.1, ?_, ?_⟩
    · intro p hp
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hp
      obtain ⟨γ, ⟨_, hsub⟩, hpγ⟩ := hp
      exact hsub hpγ
    · rw [LogicalMatrix.setSetRel_iff]
      intro w hw
      let v : P → Option V := fun p ↦ if p ∈ ⋃ δ ∈ Δ, δ.vars then some (w p) else none
      have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ (infectiousMatrixT M).designated := by
        intro γ hγ
        simp only [infectiousMatrixT, Set.mem_insert_iff, Set.mem_ofPred_eq]
        by_cases hsub : γ.vars ⊆ ⋃ δ ∈ Δ, δ.vars
        · have hreal : γ.realize v = some (γ.realize w) := by
            refine realize_infectious_eq_some v w γ fun p hp ↦ ?_
            have hpΔ := hsub hp
            simp only [v, hpΔ, ↓reduceIte]
          exact Or.inr ⟨γ.realize w, hw γ ⟨hγ, hsub⟩, hreal⟩
        · rw [Set.not_subset] at hsub
          obtain ⟨p, hpγ, hpΔ⟩ := hsub
          have hnone : γ.realize v = none :=
            (realize_infectious_eq_none_iff v γ).mpr ⟨p, hpγ, by simp only [v, hpΔ, ↓reduceIte]⟩
          exact Or.inl hnone
      obtain ⟨δ, hδΔ, hδD⟩ := hT v hvΓ
      simp only [infectiousMatrixT, Set.mem_insert_iff, Set.mem_ofPred_eq] at hδD
      have hreal : δ.realize v = some (δ.realize w) := by
        refine realize_infectious_eq_some v w δ fun p hp ↦ ?_
        have hpΔ : p ∈ ⋃ δ' ∈ Δ, δ'.vars := Set.mem_biUnion hδΔ hp
        simp only [v, hpΔ, ↓reduceIte]
      rw [hreal] at hδD
      rcases hδD with hcontra | ⟨d, hdD, heq⟩
      · cases hcontra
      · cases heq
        exact ⟨δ, hδΔ, hdD⟩
  · rintro ⟨Γ', hΓ'Γ, hvars, hL⟩ v hvΓ
    by_cases hex : ∃ p ∈ ⋃ δ ∈ Δ, δ.vars, v p = none
    · simp only [Set.mem_iUnion, exists_prop] at hex
      obtain ⟨p, ⟨δ, hδΔ, hpδ⟩, hvp⟩ := hex
      have hnone : δ.realize v = none :=
        (realize_infectious_eq_none_iff v δ).mpr ⟨p, hpδ, hvp⟩
      refine ⟨δ, hδΔ, ?_⟩
      simp only [infectiousMatrixT, Set.mem_insert_iff]
      exact Or.inl hnone
    · push Not at hex
      obtain ⟨w₀⟩ := (inferInstance : Nonempty V)
      let w : P → V := fun p ↦ (v p).getD w₀
      have hv_some_Δ : ∀ p ∈ ⋃ δ ∈ Δ, δ.vars, v p = some (w p) := by
        intro p hp
        cases hvp : v p with
        | none => exact False.elim (hex p hp hvp)
        | some a => simp only [w, hvp, Option.getD_some]
      have hwΓ' : ∀ γ ∈ Γ', γ.realize w ∈ M.designated := by
        intro γ hγ
        have hvγ := hvΓ γ (hΓ'Γ hγ)
        simp only [infectiousMatrixT, Set.mem_insert_iff, Set.mem_ofPred_eq] at hvγ
        have hreal : γ.realize v = some (γ.realize w) := by
          refine realize_infectious_eq_some v w γ fun p hp ↦ ?_
          exact hv_some_Δ p (hvars (Set.mem_biUnion hγ hp))
        rw [hreal] at hvγ
        rcases hvγ with hcontra | ⟨d, hdD, heq⟩
        · cases hcontra
        · cases heq
          exact hdD
      rw [LogicalMatrix.setSetRel_iff] at hL
      obtain ⟨δ, hδΔ, hδD⟩ := hL w hwΓ'
      have hreal : δ.realize v = some (δ.realize w) := by
        refine realize_infectious_eq_some v w δ fun p hp ↦ ?_
        exact hv_some_Δ p (Set.mem_biUnion hδΔ hp)
      refine ⟨δ, hδΔ, ?_⟩
      simp only [infectiousMatrixT, Set.mem_insert_iff, Set.mem_ofPred_eq]
      exact Or.inr ⟨δ.realize w, hδD, hreal⟩

end CiuniFergusonSzmuc

end Papers.arxiv_2610_08293

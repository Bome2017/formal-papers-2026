module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SegalGammaSet.SheafLimits
public import PaperLib.AlgebraicTopology.SegalGammaSet.SphericalAlgebra

/-!
# Topological Space and Glued Sheaves on $\mathbb{P}^1_{\mathbf{F}_{1^2}}$

This module constructs the three-point underlying topological space `P1Point` (`P1Space =
TopCat.of P1Point`) of the absolute projective line $\mathbb{P}^1_{\mathbf{F}_{1^2}}$ from
Section 3 of Alain Connes and Caterina Consani, *The Absolute Twistor Line and the Geometry
of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*, together with the general sheaf construction
`p1GluedSheaf` from any cospan of commutative $\mathbf{F}_{1^2}$-algebras.

## Main declarations

- `Papers.arxiv_2609_00299.P1Point`, `Papers.arxiv_2609_00299.instTopologicalSpaceP1Point`,
  `Papers.arxiv_2609_00299.P1Space`, `Papers.arxiv_2609_00299.omegaPlus`,
  `Papers.arxiv_2609_00299.omegaMinus`, `Papers.arxiv_2609_00299.omegaGeneric`: the three-point
  space $\{+, -, \eta\}$, its Zariski opens $\Omega_+ = \{+, \eta\}$, $\Omega_- = \{-, \eta\}$, and
  $\Omega = \{\eta\}$, and topological properties (`T0Space`, `IrreducibleSpace`, `CompactSpace`).
- `Papers.arxiv_2609_00299.opens_p1Space_eq_cases`: complete five-open classification on
  `P1Space`.
- `Papers.arxiv_2609_00299.f12TerminalAlg`, `Papers.arxiv_2609_00299.f12TerminalHom`,
  `Papers.arxiv_2609_00299.p1GluedObj`, `Papers.arxiv_2609_00299.p1GluedMap`,
  `Papers.arxiv_2609_00299.p1GluedPresheaf`, `Papers.arxiv_2609_00299.isSheaf_p1GluedPresheaf`,
  `Papers.arxiv_2609_00299.p1GluedSheaf`: generic gluing of a sheaf of commutative
  $\mathbf{F}_{1^2}$-algebras on `P1Space` from a cospan `A₊ ⟶ A₀ ← A₋`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 3):
- Eq. (7) (`CC.tex:499-513`): `Papers.arxiv_2609_00299.P1Point`,
  `Papers.arxiv_2609_00299.omegaPlus`, `Papers.arxiv_2609_00299.omegaMinus`,
  `Papers.arxiv_2609_00299.omegaGeneric`, `Papers.arxiv_2609_00299.opens_p1Space_eq_cases`.
- Sheaf gluing on `P1Space`:
  `Papers.arxiv_2609_00299.f12TerminalAlg`, `Papers.arxiv_2609_00299.p1GluedPresheaf`,
  `Papers.arxiv_2609_00299.isSheaf_p1GluedPresheaf`, `Papers.arxiv_2609_00299.p1GluedSheaf`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory TopologicalSpace SegalGammaSet

universe u

/-! ### 1. Underlying topological space of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$ -/

/-- The three-point underlying topological space of the absolute projective line
$\mathbb{P}^1_{\mathbf{F}_{1^2}}$, consisting of two closed points `+` and `-` and a unique
generic point `η`. -/
inductive P1Point : Type
  /-- The closed point `+`. -/
  | plus
  /-- The closed point `-`. -/
  | minus
  /-- The generic point `η`. -/
  | eta
  deriving DecidableEq

/-- The Zariski-type topology on `P1Point`, whose open sets are precisely `∅`, `{η}`, `{+, η}`,
`{-, η}`, and `Set.univ` (equivalently, `U = ∅ ∨ P1Point.eta ∈ U`). -/
instance instTopologicalSpaceP1Point : TopologicalSpace P1Point where
  IsOpen U := U = ∅ ∨ P1Point.eta ∈ U
  isOpen_univ := Or.inr trivial
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr ⟨hs, ht⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ t ∈ S, P1Point.eta ∈ t
    · rcases h with ⟨t, htS, hη⟩
      exact Or.inr ⟨t, htS, hη⟩
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t htS hx
      rcases hS t htS with rfl | hη
      · exact hx
      · exact h ⟨t, htS, hη⟩

/-- Openness criterion for subsets of `P1Point`. -/
@[simp, grind =] theorem isOpen_p1Point_iff {U : Set P1Point} :
    IsOpen U ↔ U = ∅ ∨ P1Point.eta ∈ U := by
  rfl

/-- `P1Point` is finite (`Fintype`). -/
instance instFintypeP1Point : Fintype P1Point where
  elems := {P1Point.plus, P1Point.minus, P1Point.eta}
  complete x := by cases x <;> decide

/-- The underlying topological space `TopCat.of P1Point` of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
abbrev P1Space : TopCat := TopCat.of P1Point

/-- The affine open chart $\Omega_+ = \{+, \eta\}$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
@[expose] def omegaPlus : Opens P1Space :=
  ⟨{P1Point.plus, P1Point.eta}, Or.inr (by simp)⟩

/-- The affine open chart $\Omega_- = \{-, \eta\}$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
@[expose] def omegaMinus : Opens P1Space :=
  ⟨{P1Point.minus, P1Point.eta}, Or.inr (by simp)⟩

/-- The generic open overlap $\Omega = \{\eta\}$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
@[expose] def omegaGeneric : Opens P1Space :=
  ⟨{P1Point.eta}, Or.inr rfl⟩

@[simp, grind =] theorem mem_omegaPlus_iff (x : P1Point) :
    x ∈ omegaPlus ↔ x = P1Point.plus ∨ x = P1Point.eta := by
  change x ∈ ({P1Point.plus, P1Point.eta} : Set P1Point) ↔ _
  simp

@[simp, grind =] theorem mem_omegaMinus_iff (x : P1Point) :
    x ∈ omegaMinus ↔ x = P1Point.minus ∨ x = P1Point.eta := by
  change x ∈ ({P1Point.minus, P1Point.eta} : Set P1Point) ↔ _
  simp

@[simp, grind =] theorem mem_omegaGeneric_iff (x : P1Point) :
    x ∈ omegaGeneric ↔ x = P1Point.eta := by
  change x ∈ ({P1Point.eta} : Set P1Point) ↔ _
  simp

/-- The closed point `+` has a closed singleton in `P1Point`. -/
theorem isClosed_singleton_plus : IsClosed ({P1Point.plus} : Set P1Point) := by
  rw [← isOpen_compl_iff, isOpen_p1Point_iff]
  exact Or.inr (by simp)

/-- The closed point `-` has a closed singleton in `P1Point`. -/
theorem isClosed_singleton_minus : IsClosed ({P1Point.minus} : Set P1Point) := by
  rw [← isOpen_compl_iff, isOpen_p1Point_iff]
  exact Or.inr (by simp)

/-- The generic point `η` has an open singleton in `P1Point`. -/
theorem isOpen_singleton_eta : IsOpen ({P1Point.eta} : Set P1Point) :=
  Or.inr rfl

/-- The intersection of the two affine charts is the generic open set:
$\Omega_+ \cap \Omega_- = \Omega$. -/
@[simp, grind =] theorem omegaPlus_inf_omegaMinus :
    omegaPlus ⊓ omegaMinus = omegaGeneric := by
  ext x
  change (x : P1Point) ∈ omegaPlus ∧ (x : P1Point) ∈ omegaMinus ↔ (x : P1Point) ∈ omegaGeneric
  rw [mem_omegaPlus_iff, mem_omegaMinus_iff, mem_omegaGeneric_iff]
  cases x <;> simp

/-- The two affine charts cover $\mathbb{P}^1_{\mathbf{F}_{1^2}}$:
$\Omega_+ \cup \Omega_- = \top$. -/
@[simp, grind =] theorem omegaPlus_sup_omegaMinus :
    omegaPlus ⊔ omegaMinus = (⊤ : Opens P1Space) := by
  ext x
  change (x : P1Point) ∈ omegaPlus ∨ (x : P1Point) ∈ omegaMinus ↔ True
  rw [mem_omegaPlus_iff, mem_omegaMinus_iff]
  cases x <;> simp

/-- The inclusion $\Omega \le \Omega_+$. -/
theorem omegaGeneric_le_omegaPlus : omegaGeneric ≤ omegaPlus := by
  intro x hx
  have hx' : (x : P1Point) ∈ omegaGeneric := hx
  rw [mem_omegaGeneric_iff] at hx'
  exact (mem_omegaPlus_iff x).2 (Or.inr hx')

/-- The inclusion $\Omega \le \Omega_-$. -/
theorem omegaGeneric_le_omegaMinus : omegaGeneric ≤ omegaMinus := by
  intro x hx
  have hx' : (x : P1Point) ∈ omegaGeneric := hx
  rw [mem_omegaGeneric_iff] at hx'
  exact (mem_omegaMinus_iff x).2 (Or.inr hx')

/-- Complete classification of open subsets of `P1Space`. -/
theorem opens_p1Space_eq_cases (U : Opens P1Space) :
    U = ⊥ ∨ U = omegaGeneric ∨ U = omegaPlus ∨ U = omegaMinus ∨ U = ⊤ := by
  rcases U.isOpen with hU | hη
  · left
    ext x
    change (x : P1Point) ∈ (U : Set P1Point) ↔ False
    rw [hU]
    simp
  · have hη' : P1Point.eta ∈ U := hη
    by_cases hp : P1Point.plus ∈ U
    · by_cases hm : P1Point.minus ∈ U
      · right; right; right; right
        ext x
        change (x : P1Point) ∈ U ↔ True
        cases x <;> simp [hp, hm, hη']
      · right; right; left
        ext x
        change (x : P1Point) ∈ U ↔ (x : P1Point) ∈ omegaPlus
        rw [mem_omegaPlus_iff]
        cases x <;> simp [hp, hm, hη']
    · by_cases hm : P1Point.minus ∈ U
      · right; right; right; left
        ext x
        change (x : P1Point) ∈ U ↔ (x : P1Point) ∈ omegaMinus
        rw [mem_omegaMinus_iff]
        cases x <;> simp [hp, hm, hη']
      · right; left
        ext x
        change (x : P1Point) ∈ U ↔ (x : P1Point) ∈ omegaGeneric
        rw [mem_omegaGeneric_iff]
        cases x <;> simp [hp, hm, hη']

/-- `P1Point` is a $T_0$ topological space. -/
instance instT0SpaceP1Point : T0Space P1Point where
  t0 x y hxy := by
    cases x <;> cases y
    · rfl
    · exfalso
      have hmem : P1Point.plus ∈ (omegaPlus : Set P1Point) :=
        (mem_omegaPlus_iff P1Point.plus).2 (Or.inl rfl)
      have hmem' : P1Point.minus ∈ (omegaPlus : Set P1Point) :=
        (hxy.mem_open_iff omegaPlus.isOpen).1 hmem
      have : P1Point.minus ∈ omegaPlus := hmem'
      rw [mem_omegaPlus_iff] at this
      simp at this
    · exfalso
      have hmem : P1Point.eta ∈ (omegaGeneric : Set P1Point) :=
        (mem_omegaGeneric_iff P1Point.eta).2 rfl
      have hmem' : P1Point.plus ∈ (omegaGeneric : Set P1Point) :=
        (hxy.mem_open_iff omegaGeneric.isOpen).2 hmem
      have : P1Point.plus ∈ omegaGeneric := hmem'
      rw [mem_omegaGeneric_iff] at this
      simp at this
    · exfalso
      have hmem : P1Point.minus ∈ (omegaMinus : Set P1Point) :=
        (mem_omegaMinus_iff P1Point.minus).2 (Or.inl rfl)
      have hmem' : P1Point.plus ∈ (omegaMinus : Set P1Point) :=
        (hxy.mem_open_iff omegaMinus.isOpen).1 hmem
      have : P1Point.plus ∈ omegaMinus := hmem'
      rw [mem_omegaMinus_iff] at this
      simp at this
    · rfl
    · exfalso
      have hmem : P1Point.eta ∈ (omegaGeneric : Set P1Point) :=
        (mem_omegaGeneric_iff P1Point.eta).2 rfl
      have hmem' : P1Point.minus ∈ (omegaGeneric : Set P1Point) :=
        (hxy.mem_open_iff omegaGeneric.isOpen).2 hmem
      have : P1Point.minus ∈ omegaGeneric := hmem'
      rw [mem_omegaGeneric_iff] at this
      simp at this
    · exfalso
      have hmem : P1Point.eta ∈ (omegaGeneric : Set P1Point) :=
        (mem_omegaGeneric_iff P1Point.eta).2 rfl
      have hmem' : P1Point.plus ∈ (omegaGeneric : Set P1Point) :=
        (hxy.mem_open_iff omegaGeneric.isOpen).1 hmem
      have : P1Point.plus ∈ omegaGeneric := hmem'
      rw [mem_omegaGeneric_iff] at this
      simp at this
    · exfalso
      have hmem : P1Point.eta ∈ (omegaGeneric : Set P1Point) :=
        (mem_omegaGeneric_iff P1Point.eta).2 rfl
      have hmem' : P1Point.minus ∈ (omegaGeneric : Set P1Point) :=
        (hxy.mem_open_iff omegaGeneric.isOpen).1 hmem
      have : P1Point.minus ∈ omegaGeneric := hmem'
      rw [mem_omegaGeneric_iff] at this
      simp at this
    · rfl

/-- `P1Point` is irreducible: every pair of nonempty open subsets contains the generic point `η`. -/
instance instIrreducibleSpaceP1Point : IrreducibleSpace P1Point where
  isPreirreducible_univ u v hu hv hun hvn := by
    have hηu : P1Point.eta ∈ u := by
      rcases hu with rfl | h
      · exact False.elim (by simp at hun)
      · exact h
    have hηv : P1Point.eta ∈ v := by
      rcases hv with rfl | h
      · exact False.elim (by simp at hvn)
      · exact h
    exact ⟨P1Point.eta, trivial, hηu, hηv⟩
  toNonempty := ⟨P1Point.eta⟩

/-- `P1Point` is compact (being finite). -/
instance instCompactSpaceP1Point : CompactSpace P1Point := Finite.compactSpace

/-! ### 2. Generic sheaf construction on `P1Space` from a cospan of $\mathbf{F}_{1^2}$-algebras -/

/-- Terminal commutative $\mathbb{S}$-algebra over $\mathbf{F}_{1^2}$ (all levels equal to
`PUnit`), providing the sections on the empty open set $\varnothing$. -/
@[expose] def f12TerminalAlg : CommSAlgebraOver spmSAlgebraU.{u} where
  toSAlgebra :=
    { obj := fun _ ↦ PUnit.{u + 1}
      zero := fun _ ↦ PUnit.unit
      subsingleton_zero := inferInstance
      map := fun _ _ ↦ PUnit.unit
      map_zero := fun _ ↦ rfl
      map_id := fun _ _ ↦ rfl
      map_comp := fun _ _ _ ↦ rfl
      one := PUnit.unit
      mul := fun _ _ ↦ PUnit.unit
      mul_zero_left := fun _ ↦ rfl
      mul_zero_right := fun _ ↦ rfl
      mul_naturality := fun _ _ _ _ ↦ rfl
      one_mul := fun _ ↦ rfl
      mul_one := fun _ ↦ rfl
      mul_assoc := fun _ _ _ ↦ rfl }
  isComm := fun _ _ ↦ rfl
  structureHom :=
    { toHom := SModule.homMk (fun _ _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      map_one := rfl
      map_mul := fun _ _ ↦ rfl }

/-- Unique morphism from any commutative $\mathbf{F}_{1^2}$-algebra into `f12TerminalAlg`. -/
def f12TerminalHom (A : CommSAlgebraOver spmSAlgebraU.{u}) : A ⟶ f12TerminalAlg.{u} :=
  CommSAlgebraOver.homMk
    { toHom := SModule.homMk (fun _ _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      map_one := rfl
      map_mul := fun _ _ ↦ rfl }
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

/-- Every morphism into `f12TerminalAlg` equals `f12TerminalHom`. -/
theorem eq_f12TerminalHom {A : CommSAlgebraOver spmSAlgebraU.{u}}
    (φ : A ⟶ f12TerminalAlg.{u}) : φ = f12TerminalHom A :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ rfl

private inductive P1Open : Type
  | bot
  | gen
  | plus
  | minus
  | top
  deriving DecidableEq

private def p1OpenLe : P1Open → P1Open → Bool
  | P1Open.bot, _ => true
  | _, P1Open.top => true
  | P1Open.gen, P1Open.gen => true
  | P1Open.gen, P1Open.plus => true
  | P1Open.gen, P1Open.minus => true
  | P1Open.plus, P1Open.plus => true
  | P1Open.minus, P1Open.minus => true
  | _, _ => false

private def classifyOpen (U : Opens P1Space) : P1Open := by
  classical
  exact if P1Point.eta ∈ U then
    if P1Point.plus ∈ U then
      if P1Point.minus ∈ U then P1Open.top else P1Open.plus
    else
      if P1Point.minus ∈ U then P1Open.minus else P1Open.gen
  else P1Open.bot

@[simp] private lemma classifyOpen_bot : classifyOpen ⊥ = P1Open.bot := by
  unfold classifyOpen
  classical
  simp

@[simp] private lemma classifyOpen_omegaGeneric : classifyOpen omegaGeneric = P1Open.gen := by
  unfold classifyOpen
  classical
  have h1 : P1Point.eta ∈ omegaGeneric := (mem_omegaGeneric_iff _).2 rfl
  have h2 : P1Point.plus ∉ omegaGeneric := by rw [mem_omegaGeneric_iff]; decide
  have h3 : P1Point.minus ∉ omegaGeneric := by rw [mem_omegaGeneric_iff]; decide
  simp [h1, h2, h3]

@[simp] private lemma classifyOpen_omegaPlus : classifyOpen omegaPlus = P1Open.plus := by
  unfold classifyOpen
  classical
  have h1 : P1Point.eta ∈ omegaPlus := (mem_omegaPlus_iff _).2 (Or.inr rfl)
  have h2 : P1Point.plus ∈ omegaPlus := (mem_omegaPlus_iff _).2 (Or.inl rfl)
  have h3 : P1Point.minus ∉ omegaPlus := by rw [mem_omegaPlus_iff]; decide
  simp [h1, h2, h3]

@[simp] private lemma classifyOpen_omegaMinus : classifyOpen omegaMinus = P1Open.minus := by
  unfold classifyOpen
  classical
  have h1 : P1Point.eta ∈ omegaMinus := (mem_omegaMinus_iff _).2 (Or.inr rfl)
  have h2 : P1Point.plus ∉ omegaMinus := by rw [mem_omegaMinus_iff]; decide
  have h3 : P1Point.minus ∈ omegaMinus := (mem_omegaMinus_iff _).2 (Or.inl rfl)
  simp [h1, h2, h3]

@[simp] private lemma classifyOpen_top : classifyOpen ⊤ = P1Open.top := by
  unfold classifyOpen
  classical
  simp

private lemma classifyOpen_mono {V U : Opens P1Space} (hVU : V ≤ U) :
    p1OpenLe (classifyOpen V) (classifyOpen U) = true := by
  unfold classifyOpen
  classical
  have hp : P1Point.plus ∈ V → P1Point.plus ∈ U := fun h ↦ hVU h
  have hm : P1Point.minus ∈ V → P1Point.minus ∈ U := fun h ↦ hVU h
  have hη : P1Point.eta ∈ V → P1Point.eta ∈ U := fun h ↦ hVU h
  split_ifs <;> simp_all [p1OpenLe]

private def p1GluedObjCore {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    P1Open → CommSAlgebraOver spmSAlgebraU.{u}
  | P1Open.bot => f12TerminalAlg.{u}
  | P1Open.gen => AGen
  | P1Open.plus => APlus
  | P1Open.minus => AMinus
  | P1Open.top => CommSAlgebraOver.pullback ρPlus ρMinus

/-- Given a cospan `ρ₊ : A₊ ⟶ A₀` and `ρ₋ : A₋ ⟶ A₀` of commutative
$\mathbf{F}_{1^2}$-algebras, assign sections on each of the five open subsets of `P1Space`. -/
def p1GluedObj {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) (U : Opens P1Space) :
    CommSAlgebraOver spmSAlgebraU.{u} :=
  p1GluedObjCore ρPlus ρMinus (classifyOpen U)

@[simp] theorem p1GluedObj_bot {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    p1GluedObj ρPlus ρMinus ⊥ = f12TerminalAlg.{u} := by
  rw [p1GluedObj, classifyOpen_bot]; rfl

@[simp] theorem p1GluedObj_omegaGeneric {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    p1GluedObj ρPlus ρMinus omegaGeneric = AGen := by
  rw [p1GluedObj, classifyOpen_omegaGeneric]; rfl

@[simp] theorem p1GluedObj_omegaPlus {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    p1GluedObj ρPlus ρMinus omegaPlus = APlus := by
  rw [p1GluedObj, classifyOpen_omegaPlus]; rfl

@[simp] theorem p1GluedObj_omegaMinus {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    p1GluedObj ρPlus ρMinus omegaMinus = AMinus := by
  rw [p1GluedObj, classifyOpen_omegaMinus]; rfl

@[simp] theorem p1GluedObj_top {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    p1GluedObj ρPlus ρMinus ⊤ = CommSAlgebraOver.pullback ρPlus ρMinus := by
  rw [p1GluedObj, classifyOpen_top]; rfl

private def p1GluedMapCore {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen)
    (kU kV : P1Open) (hle : p1OpenLe kV kU = true) :
    p1GluedObjCore ρPlus ρMinus kU ⟶ p1GluedObjCore ρPlus ρMinus kV :=
  match kU, kV, hle with
  | P1Open.bot, P1Open.bot, _ => 𝟙 _
  | P1Open.gen, P1Open.bot, _ => f12TerminalHom _
  | P1Open.gen, P1Open.gen, _ => 𝟙 _
  | P1Open.plus, P1Open.bot, _ => f12TerminalHom _
  | P1Open.plus, P1Open.gen, _ => ρPlus
  | P1Open.plus, P1Open.plus, _ => 𝟙 _
  | P1Open.minus, P1Open.bot, _ => f12TerminalHom _
  | P1Open.minus, P1Open.gen, _ => ρMinus
  | P1Open.minus, P1Open.minus, _ => 𝟙 _
  | P1Open.top, P1Open.bot, _ => f12TerminalHom _
  | P1Open.top, P1Open.gen, _ => CommSAlgebraOver.pullbackFst ρPlus ρMinus ≫ ρPlus
  | P1Open.top, P1Open.plus, _ => CommSAlgebraOver.pullbackFst ρPlus ρMinus
  | P1Open.top, P1Open.minus, _ => CommSAlgebraOver.pullbackSnd ρPlus ρMinus
  | P1Open.top, P1Open.top, _ => 𝟙 _
  | P1Open.bot, P1Open.gen, h | P1Open.bot, P1Open.plus, h | P1Open.bot, P1Open.minus, h |
    P1Open.bot, P1Open.top, h | P1Open.gen, P1Open.plus, h | P1Open.gen, P1Open.minus, h |
    P1Open.gen, P1Open.top, h | P1Open.plus, P1Open.minus, h | P1Open.plus, P1Open.top, h |
    P1Open.minus, P1Open.plus, h | P1Open.minus, P1Open.top, h => False.elim (Bool.noConfusion h)

/-- Restriction morphisms for `p1GluedObj` along inclusions `V ≤ U` in `Opens P1Space`. -/
def p1GluedMap {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen)
    {V U : Opens P1Space} (hVU : V ≤ U) :
    p1GluedObj ρPlus ρMinus U ⟶ p1GluedObj ρPlus ρMinus V :=
  p1GluedMapCore ρPlus ρMinus (classifyOpen U) (classifyOpen V) (classifyOpen_mono hVU)

private lemma p1GluedMapCore_id {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen)
    (k : P1Open) (hle : p1OpenLe k k = true) :
    p1GluedMapCore ρPlus ρMinus k k hle = 𝟙 (p1GluedObjCore ρPlus ρMinus k) := by
  cases k <;> rfl

private theorem p1GluedMap_id {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) (U : Opens P1Space) :
    p1GluedMap ρPlus ρMinus (le_refl U) = 𝟙 (p1GluedObj ρPlus ρMinus U) :=
  p1GluedMapCore_id ρPlus ρMinus (classifyOpen U) (classifyOpen_mono (le_refl U))

private lemma p1GluedMapCore_comp {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen)
    (kU kV kW : P1Open)
    (h1 : p1OpenLe kV kU = true) (h2 : p1OpenLe kW kV = true) (h3 : p1OpenLe kW kU = true) :
    p1GluedMapCore ρPlus ρMinus kU kW h3 =
      p1GluedMapCore ρPlus ρMinus kU kV h1 ≫ p1GluedMapCore ρPlus ρMinus kV kW h2 := by
  cases kU <;> cases kV <;> cases kW
  all_goals
    first
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)
    | (dsimp only [p1GluedMapCore, p1GluedObjCore]
       try simp only [Category.id_comp, Category.comp_id])
  all_goals
    first
    | exact CommSAlgebraOver.pullbackFst_comp_eq_pullbackSnd_comp ρPlus ρMinus
    | exact eq_f12TerminalHom _

private theorem p1GluedMap_comp {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen)
    {W V U : Opens P1Space} (hWV : W ≤ V) (hVU : V ≤ U) :
    p1GluedMap ρPlus ρMinus (hWV.trans hVU) =
      p1GluedMap ρPlus ρMinus hVU ≫ p1GluedMap ρPlus ρMinus hWV :=
  p1GluedMapCore_comp ρPlus ρMinus _ _ _ _ _ _

/-- Presheaf on `P1Space` glued from a cospan `ρ₊ : A₊ ⟶ A₀` and `ρ₋ : A₋ ⟶ A₀`. -/
def p1GluedPresheaf {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    TopCat.Presheaf (CommSAlgebraOver spmSAlgebraU.{u}) P1Space where
  obj U := p1GluedObj ρPlus ρMinus U.unop
  map f := p1GluedMap ρPlus ρMinus (leOfHom f.unop)
  map_id U := p1GluedMap_id ρPlus ρMinus U.unop
  map_comp f g := p1GluedMap_comp ρPlus ρMinus (leOfHom g.unop) (leOfHom f.unop)

@[simp] theorem p1GluedPresheaf_obj_bot {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op ⊥) = f12TerminalAlg.{u} :=
  p1GluedObj_bot ρPlus ρMinus

@[simp] theorem p1GluedPresheaf_obj_omegaGeneric
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op omegaGeneric) = AGen :=
  p1GluedObj_omegaGeneric ρPlus ρMinus

@[simp] theorem p1GluedPresheaf_obj_omegaPlus
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op omegaPlus) = APlus :=
  p1GluedObj_omegaPlus ρPlus ρMinus

@[simp] theorem p1GluedPresheaf_obj_omegaMinus
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op omegaMinus) = AMinus :=
  p1GluedObj_omegaMinus ρPlus ρMinus

@[simp] theorem p1GluedPresheaf_obj_top {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op ⊤) =
      CommSAlgebraOver.pullback ρPlus ρMinus :=
  p1GluedObj_top ρPlus ρMinus

private lemma p1GluedMap_eq_of {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    {ρPlus : APlus ⟶ AGen} {ρMinus : AMinus ⟶ AGen}
    {V U : Opens P1Space} (hVU : V ≤ U) {kU kV : P1Open}
    (hU : classifyOpen U = kU) (hV : classifyOpen V = kV) (hle : p1OpenLe kV kU = true) :
    p1GluedMap ρPlus ρMinus hVU =
      eqToHom (congrArg (p1GluedObjCore ρPlus ρMinus) hU :
        p1GluedObj ρPlus ρMinus U = p1GluedObjCore ρPlus ρMinus kU) ≫
      p1GluedMapCore ρPlus ρMinus kU kV hle ≫
      eqToHom (congrArg (p1GluedObjCore ρPlus ρMinus) hV.symm :
        p1GluedObjCore ρPlus ρMinus kV = p1GluedObj ρPlus ρMinus V) := by
  subst hU hV
  simp only [p1GluedMap, eqToHom_refl, Category.id_comp, Category.comp_id]
  congr 1

@[simp] theorem p1GluedPresheaf_map_plus_generic
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).map (homOfLE omegaGeneric_le_omegaPlus).op =
      eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus) ≫ ρPlus ≫
        eqToHom (p1GluedPresheaf_obj_omegaGeneric ρPlus ρMinus).symm :=
  p1GluedMap_eq_of omegaGeneric_le_omegaPlus classifyOpen_omegaPlus classifyOpen_omegaGeneric rfl

@[simp] theorem p1GluedPresheaf_map_minus_generic
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).map (homOfLE omegaGeneric_le_omegaMinus).op =
      eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus) ≫ ρMinus ≫
        eqToHom (p1GluedPresheaf_obj_omegaGeneric ρPlus ρMinus).symm :=
  p1GluedMap_eq_of omegaGeneric_le_omegaMinus classifyOpen_omegaMinus classifyOpen_omegaGeneric rfl

@[simp] theorem p1GluedPresheaf_map_top_plus
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).map (homOfLE (le_top : omegaPlus ≤ ⊤)).op =
      eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus) ≫
        CommSAlgebraOver.pullbackFst ρPlus ρMinus ≫
        eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus).symm :=
  p1GluedMap_eq_of (le_top : omegaPlus ≤ ⊤) classifyOpen_top classifyOpen_omegaPlus rfl

@[simp] theorem p1GluedPresheaf_map_top_minus
    {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    (p1GluedPresheaf ρPlus ρMinus).map (homOfLE (le_top : omegaMinus ≤ ⊤)).op =
      eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus) ≫
        CommSAlgebraOver.pullbackSnd ρPlus ρMinus ≫
        eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus).symm :=
  p1GluedMap_eq_of (le_top : omegaMinus ≤ ⊤) classifyOpen_top classifyOpen_omegaMinus rfl

private lemma app_eqToHom_cancel {A B : CommSAlgebraOver spmSAlgebraU.{u}} (h : A = B)
    {k : ℕ} (a : A.toSAlgebra.obj k) :
    (eqToHom h.symm).toHom.toHom.app k ((eqToHom h).toHom.toHom.app k a) = a := by
  subst h
  rfl

private lemma app_conj_eqToHom {A B A' B' : CommSAlgebraOver spmSAlgebraU.{u}}
    (hA : A' = A) (hB : B' = B) (f : A ⟶ B) {k : ℕ} (x : A'.toSAlgebra.obj k) :
    (eqToHom hB).toHom.toHom.app k
        ((eqToHom hA ≫ f ≫ eqToHom hB.symm).toHom.toHom.app k x) =
      f.toHom.toHom.app k ((eqToHom hA).toHom.toHom.app k x) := by
  subst hA hB
  rfl

private lemma p1_sheaf_bot_subsingleton {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) (k : ℕ)
    (a b : ((p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op ⊥)).toSAlgebra.obj k) : a = b := by
  have hsub : Subsingleton (f12TerminalAlg.{u}.toSAlgebra.obj k) := ⟨fun ⟨⟩ ⟨⟩ ↦ rfl⟩
  have hsub' :
      Subsingleton (((p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op ⊥)).toSAlgebra.obj k) :=
    (congrArg (fun A : CommSAlgebraOver spmSAlgebraU.{u} ↦ Subsingleton (A.toSAlgebra.obj k))
      (p1GluedPresheaf_obj_bot ρPlus ρMinus)).mpr hsub
  exact hsub'.elim a b

/-- Any glued presheaf `p1GluedPresheaf ρPlus ρMinus` on `P1Space` satisfies the sheaf condition. -/
theorem isSheaf_p1GluedPresheaf {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    TopCat.Presheaf.IsSheaf (p1GluedPresheaf ρPlus ρMinus) := by
  refine CommSAlgebraOver.isSheaf_of_forall_isSheaf_type (p1GluedPresheaf ρPlus ρMinus) fun k ↦ ?_
  intro U S hS x hx
  rw [Opens.mem_grothendieckTopology] at hS
  have hcover_self : ∀ {W : Opens P1Space} (f : W ⟶ U), S f → W = U →
      ∃! t, Presieve.FamilyOfElements.IsAmalgamation x t := by
    intro W f hf hWU
    subst hWU
    have hf_id : f = 𝟙 W := Subsingleton.elim f (𝟙 W)
    subst hf_id
    refine ⟨x (𝟙 W) hf, fun V g hg ↦ ?_, fun t ht ↦ ?_⟩
    · have hcomp := hx g (𝟙 V) hf hg (Subsingleton.elim _ _)
      change ((p1GluedPresheaf ρPlus ρMinus).map g.op).toHom.toHom.app k (x (𝟙 W) hf) =
        ((p1GluedPresheaf ρPlus ρMinus).map (𝟙 V).op).toHom.toHom.app k (x g hg) at hcomp
      rw [op_id, (p1GluedPresheaf ρPlus ρMinus).map_id] at hcomp
      exact hcomp
    · have ht0 := ht (𝟙 W) hf
      change ((p1GluedPresheaf ρPlus ρMinus).map (𝟙 W).op).toHom.toHom.app k t =
        x (𝟙 W) hf at ht0
      rw [op_id, (p1GluedPresheaf ρPlus ρMinus).map_id] at ht0
      exact ht0
  rcases opens_p1Space_eq_cases U with rfl | rfl | rfl | rfl | rfl
  · refine ⟨(eqToHom (p1GluedPresheaf_obj_bot ρPlus ρMinus).symm).toHom.toHom.app k PUnit.unit,
      fun V f hf ↦ ?_, fun t _ ↦ p1_sheaf_bot_subsingleton ρPlus ρMinus k _ _⟩
    have hV : V = ⊥ := le_bot_iff.mp (leOfHom f)
    subst hV
    exact p1_sheaf_bot_subsingleton ρPlus ρMinus k _ _
  · obtain ⟨V, f, hf, hηV⟩ := hS P1Point.eta ((mem_omegaGeneric_iff _).2 rfl)
    have hV : V = omegaGeneric := by
      apply le_antisymm (leOfHom f)
      intro z hz
      have hz' : (z : P1Point) ∈ omegaGeneric := hz
      rw [mem_omegaGeneric_iff] at hz'
      subst hz'
      exact hηV
    exact hcover_self f hf hV
  · obtain ⟨V, f, hf, hpV⟩ := hS P1Point.plus ((mem_omegaPlus_iff _).2 (Or.inl rfl))
    have hηV : P1Point.eta ∈ V := by
      rcases V.isOpen with hV0 | h
      · exfalso
        have : P1Point.plus ∈ (∅ : Set P1Point) := hV0 ▸ hpV
        exact this
      · exact h
    have hV : V = omegaPlus := by
      apply le_antisymm (leOfHom f)
      intro z hz
      have hz' : (z : P1Point) ∈ omegaPlus := hz
      rw [mem_omegaPlus_iff] at hz'
      rcases hz' with rfl | rfl <;> assumption
    exact hcover_self f hf hV
  · obtain ⟨V, f, hf, hmV⟩ := hS P1Point.minus ((mem_omegaMinus_iff _).2 (Or.inl rfl))
    have hηV : P1Point.eta ∈ V := by
      rcases V.isOpen with hV0 | h
      · exfalso
        have : P1Point.minus ∈ (∅ : Set P1Point) := hV0 ▸ hmV
        exact this
      · exact h
    have hV : V = omegaMinus := by
      apply le_antisymm (leOfHom f)
      intro z hz
      have hz' : (z : P1Point) ∈ omegaMinus := hz
      rw [mem_omegaMinus_iff] at hz'
      rcases hz' with rfl | rfl <;> assumption
    exact hcover_self f hf hV
  · obtain ⟨Vp, fp, hfp, hpVp⟩ := hS P1Point.plus trivial
    have hηVp : P1Point.eta ∈ Vp := by
      rcases Vp.isOpen with h0 | h
      · exfalso; exact (h0 ▸ hpVp : P1Point.plus ∈ (∅ : Set P1Point))
      · exact h
    have hle_p : omegaPlus ≤ Vp := by
      intro z hz
      have hz' : (z : P1Point) ∈ omegaPlus := hz
      rw [mem_omegaPlus_iff] at hz'
      rcases hz' with rfl | rfl <;> assumption
    have hS_p : S (homOfLE (le_top : omegaPlus ≤ ⊤)) := by
      have h := S.downward_closed hfp (homOfLE hle_p)
      simpa [Subsingleton.elim (homOfLE hle_p ≫ fp) (homOfLE (le_top : omegaPlus ≤ ⊤))] using h
    obtain ⟨Vm, fm, hfm, hmVm⟩ := hS P1Point.minus trivial
    have hηVm : P1Point.eta ∈ Vm := by
      rcases Vm.isOpen with h0 | h
      · exfalso; exact (h0 ▸ hmVm : P1Point.minus ∈ (∅ : Set P1Point))
      · exact h
    have hle_m : omegaMinus ≤ Vm := by
      intro z hz
      have hz' : (z : P1Point) ∈ omegaMinus := hz
      rw [mem_omegaMinus_iff] at hz'
      rcases hz' with rfl | rfl <;> assumption
    have hS_m : S (homOfLE (le_top : omegaMinus ≤ ⊤)) := by
      have h := S.downward_closed hfm (homOfLE hle_m)
      simpa [Subsingleton.elim (homOfLE hle_m ≫ fm) (homOfLE (le_top : omegaMinus ≤ ⊤))] using h
    let fpTop : omegaPlus ⟶ (⊤ : Opens P1Space) := homOfLE le_top
    let fmTop : omegaMinus ⟶ (⊤ : Opens P1Space) := homOfLE le_top
    let fgp : omegaGeneric ⟶ omegaPlus := homOfLE omegaGeneric_le_omegaPlus
    let fgm : omegaGeneric ⟶ omegaMinus := homOfLE omegaGeneric_le_omegaMinus
    let xp : APlus.toSAlgebra.obj k :=
      (eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus)).toHom.toHom.app k (x fpTop hS_p)
    let xm : AMinus.toSAlgebra.obj k :=
      (eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus)).toHom.toHom.app k (x fmTop hS_m)
    have hagree : ρPlus.toHom.toHom.app k xp = ρMinus.toHom.toHom.app k xm := by
      have hcomp := hx fgp fgm hS_p hS_m (Subsingleton.elim _ _)
      have hcomp' := congrArg
        (fun z ↦ (eqToHom (p1GluedPresheaf_obj_omegaGeneric ρPlus ρMinus)).toHom.toHom.app k z)
        hcomp
      have hl : (eqToHom (p1GluedPresheaf_obj_omegaGeneric ρPlus ρMinus)).toHom.toHom.app k
          (((p1GluedPresheaf ρPlus ρMinus).map fgp.op).toHom.toHom.app k (x fpTop hS_p)) =
          ρPlus.toHom.toHom.app k xp := by
        rw [p1GluedPresheaf_map_plus_generic]
        exact app_conj_eqToHom _ _ ρPlus (x fpTop hS_p)
      have hr : (eqToHom (p1GluedPresheaf_obj_omegaGeneric ρPlus ρMinus)).toHom.toHom.app k
          (((p1GluedPresheaf ρPlus ρMinus).map fgm.op).toHom.toHom.app k (x fmTop hS_m)) =
          ρMinus.toHom.toHom.app k xm := by
        rw [p1GluedPresheaf_map_minus_generic]
        exact app_conj_eqToHom _ _ ρMinus (x fmTop hS_m)
      exact hl.symm.trans (hcomp'.trans hr)
    let pbElem : (CommSAlgebraOver.pullback ρPlus ρMinus).toSAlgebra.obj k := ⟨(xp, xm), hagree⟩
    let t0 : ((p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op ⊤)).toSAlgebra.obj k :=
      (eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus).symm).toHom.toHom.app k pbElem
    have ht0_p : ((p1GluedPresheaf ρPlus ρMinus).map fpTop.op).toHom.toHom.app k t0 =
        x fpTop hS_p := by
      rw [p1GluedPresheaf_map_top_plus]
      have h1 : (eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus)).toHom.toHom.app k
          (((eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus) ≫
            CommSAlgebraOver.pullbackFst ρPlus ρMinus ≫
            eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus).symm)).toHom.toHom.app k t0) =
          xp := by
        rw [app_conj_eqToHom _ _ (CommSAlgebraOver.pullbackFst ρPlus ρMinus) t0]
        change ((eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus)).toHom.toHom.app k t0).1.1 = xp
        dsimp only [t0]
        rw [app_eqToHom_cancel (p1GluedPresheaf_obj_top ρPlus ρMinus).symm pbElem]
      have h2 := congrArg
        (fun z ↦ (eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus).symm).toHom.toHom.app k z) h1
      have h2L := app_eqToHom_cancel (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus)
        (((eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus) ≫
          CommSAlgebraOver.pullbackFst ρPlus ρMinus ≫
          eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus).symm)).toHom.toHom.app k t0)
      exact h2L.symm.trans (h2.trans (app_eqToHom_cancel _ (x fpTop hS_p)))
    have ht0_m : ((p1GluedPresheaf ρPlus ρMinus).map fmTop.op).toHom.toHom.app k t0 =
        x fmTop hS_m := by
      rw [p1GluedPresheaf_map_top_minus]
      have h1 : (eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus)).toHom.toHom.app k
          (((eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus) ≫
            CommSAlgebraOver.pullbackSnd ρPlus ρMinus ≫
            eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus).symm)).toHom.toHom.app k t0) =
          xm := by
        rw [app_conj_eqToHom _ _ (CommSAlgebraOver.pullbackSnd ρPlus ρMinus) t0]
        change ((eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus)).toHom.toHom.app k t0).1.2 = xm
        dsimp only [t0]
        rw [app_eqToHom_cancel (p1GluedPresheaf_obj_top ρPlus ρMinus).symm pbElem]
      have h2 := congrArg
        (fun z ↦ (eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus).symm).toHom.toHom.app k z)
        h1
      have h2L := app_eqToHom_cancel (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus)
        (((eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus) ≫
          CommSAlgebraOver.pullbackSnd ρPlus ρMinus ≫
          eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus).symm)).toHom.toHom.app k t0)
      exact h2L.symm.trans (h2.trans (app_eqToHom_cancel _ (x fmTop hS_m)))
    have huniq : ∀ s₁ s₂ : ((p1GluedPresheaf ρPlus ρMinus).obj (Opposite.op ⊤)).toSAlgebra.obj k,
        ((p1GluedPresheaf ρPlus ρMinus).map fpTop.op).toHom.toHom.app k s₁ =
          ((p1GluedPresheaf ρPlus ρMinus).map fpTop.op).toHom.toHom.app k s₂ →
        ((p1GluedPresheaf ρPlus ρMinus).map fmTop.op).toHom.toHom.app k s₁ =
          ((p1GluedPresheaf ρPlus ρMinus).map fmTop.op).toHom.toHom.app k s₂ →
        s₁ = s₂ := by
      intro s₁ s₂ hsp hsm
      have h1 : (eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus)).toHom.toHom.app k s₁ =
          (eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus)).toHom.toHom.app k s₂ := by
        apply Subtype.ext
        apply Prod.ext
        · have hsp' := congrArg
            (fun z ↦ (eqToHom (p1GluedPresheaf_obj_omegaPlus ρPlus ρMinus)).toHom.toHom.app k z)
            hsp
          rw [p1GluedPresheaf_map_top_plus,
            app_conj_eqToHom _ _ (CommSAlgebraOver.pullbackFst ρPlus ρMinus),
            app_conj_eqToHom _ _ (CommSAlgebraOver.pullbackFst ρPlus ρMinus)] at hsp'
          exact hsp'
        · have hsm' := congrArg
            (fun z ↦ (eqToHom (p1GluedPresheaf_obj_omegaMinus ρPlus ρMinus)).toHom.toHom.app k z)
            hsm
          rw [p1GluedPresheaf_map_top_minus,
            app_conj_eqToHom _ _ (CommSAlgebraOver.pullbackSnd ρPlus ρMinus),
            app_conj_eqToHom _ _ (CommSAlgebraOver.pullbackSnd ρPlus ρMinus)] at hsm'
          exact hsm'
      have h2 := congrArg
        (fun z ↦ (eqToHom (p1GluedPresheaf_obj_top ρPlus ρMinus).symm).toHom.toHom.app k z) h1
      exact (app_eqToHom_cancel _ s₁).symm.trans (h2.trans (app_eqToHom_cancel _ s₂))
    refine ⟨t0, fun V g hg ↦ ?_, fun t ht ↦ huniq t t0
      ((ht fpTop hS_p).trans ht0_p.symm) ((ht fmTop hS_m).trans ht0_m.symm)⟩
    rcases opens_p1Space_eq_cases V with rfl | rfl | rfl | rfl | rfl
    · exact p1_sheaf_bot_subsingleton ρPlus ρMinus k _ _
    · have hg_eq : g = fgp ≫ fpTop := Subsingleton.elim _ _
      subst hg_eq
      change ((p1GluedPresheaf ρPlus ρMinus).map (fgp ≫ fpTop).op).toHom.toHom.app k t0 =
        x (fgp ≫ fpTop) hg
      have hmap : ((p1GluedPresheaf ρPlus ρMinus).map (fgp ≫ fpTop).op).toHom.toHom.app k t0 =
          ((p1GluedPresheaf ρPlus ρMinus).map fgp.op).toHom.toHom.app k
            (((p1GluedPresheaf ρPlus ρMinus).map fpTop.op).toHom.toHom.app k t0) := by
        rw [op_comp, (p1GluedPresheaf ρPlus ρMinus).map_comp]
        rfl
      rw [hmap, ht0_p]
      have hcomp := hx fgp (𝟙 omegaGeneric) hS_p hg (Subsingleton.elim _ _)
      change ((p1GluedPresheaf ρPlus ρMinus).map fgp.op).toHom.toHom.app k (x fpTop hS_p) =
        ((p1GluedPresheaf ρPlus ρMinus).map (𝟙 omegaGeneric).op).toHom.toHom.app k
          (x (fgp ≫ fpTop) hg) at hcomp
      rw [op_id, (p1GluedPresheaf ρPlus ρMinus).map_id] at hcomp
      exact hcomp
    · have hg_eq : g = fpTop := Subsingleton.elim _ _
      subst hg_eq
      exact ht0_p
    · have hg_eq : g = fmTop := Subsingleton.elim _ _
      subst hg_eq
      exact ht0_m
    · have hg_eq : g = 𝟙 (⊤ : Opens P1Space) := Subsingleton.elim _ _
      subst hg_eq
      have hxt_p : ((p1GluedPresheaf ρPlus ρMinus).map fpTop.op).toHom.toHom.app k (x (𝟙 ⊤) hg) =
          x fpTop hS_p := by
        have hcomp := hx fpTop (𝟙 omegaPlus) hg hS_p (Subsingleton.elim _ _)
        change ((p1GluedPresheaf ρPlus ρMinus).map fpTop.op).toHom.toHom.app k (x (𝟙 ⊤) hg) =
          ((p1GluedPresheaf ρPlus ρMinus).map (𝟙 omegaPlus).op).toHom.toHom.app k
            (x fpTop hS_p) at hcomp
        rw [op_id, (p1GluedPresheaf ρPlus ρMinus).map_id] at hcomp
        exact hcomp
      have hxt_m : ((p1GluedPresheaf ρPlus ρMinus).map fmTop.op).toHom.toHom.app k (x (𝟙 ⊤) hg) =
          x fmTop hS_m := by
        have hcomp := hx fmTop (𝟙 omegaMinus) hg hS_m (Subsingleton.elim _ _)
        change ((p1GluedPresheaf ρPlus ρMinus).map fmTop.op).toHom.toHom.app k (x (𝟙 ⊤) hg) =
          ((p1GluedPresheaf ρPlus ρMinus).map (𝟙 omegaMinus).op).toHom.toHom.app k
            (x fmTop hS_m) at hcomp
        rw [op_id, (p1GluedPresheaf ρPlus ρMinus).map_id] at hcomp
        exact hcomp
      have hxt := huniq t0 (x (𝟙 ⊤) hg) (ht0_p.trans hxt_p.symm) (ht0_m.trans hxt_m.symm)
      change ((p1GluedPresheaf ρPlus ρMinus).map (𝟙 ⊤).op).toHom.toHom.app k t0 = x (𝟙 ⊤) hg
      rw [op_id, (p1GluedPresheaf ρPlus ρMinus).map_id]
      exact hxt

/-- The sheaf on `P1Space` glued from a cospan `ρ₊ : A₊ ⟶ A₀` and `ρ₋ : A₋ ⟶ A₀`. -/
def p1GluedSheaf {APlus AMinus AGen : CommSAlgebraOver spmSAlgebraU.{u}}
    (ρPlus : APlus ⟶ AGen) (ρMinus : AMinus ⟶ AGen) :
    TopCat.Sheaf (CommSAlgebraOver spmSAlgebraU.{u}) P1Space :=
  ⟨p1GluedPresheaf ρPlus ρMinus, isSheaf_p1GluedPresheaf ρPlus ρMinus⟩

end Papers.arxiv_2609_00299

end

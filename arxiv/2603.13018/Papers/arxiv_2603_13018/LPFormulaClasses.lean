module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13018.LPFormula

/-!
# Syntactic Classes of Hereditary Harrop Formulae

Locally closed formulae, disjunction-free (`∪`-free) formulae, definite clauses, goal formulae,
neutral formulae (both as `IsDefinite ∧ IsGoal` and as the inductive grammar `Neutral`),
quantifier-free formulae, and atomic formulae over `LPFormula At`.

## Main declarations

- `Papers.«arxiv-2603.13018».LPFormula.IsClosedAt`,
  `Papers.«arxiv-2603.13018».LPFormula.IsClosed`:
  locally nameless closure conditions and invariance under opening, renaming, and substitution.
- `Papers.«arxiv-2603.13018».LPFormula.HasNoOr`:
  disjunction-free (`∪`-free) formulae.
- `Papers.«arxiv-2603.13018».LPFormula.IsDefinite`,
  `Papers.«arxiv-2603.13018».LPFormula.IsGoal`:
  definite program clauses and hereditary Harrop goal formulae from Section 2.
- `Papers.«arxiv-2603.13018».LPFormula.IsNeutral`,
  `Papers.«arxiv-2603.13018».LPFormula.Neutral`:
  neutral formulae as `IsDefinite ∧ IsGoal` and as the grammar `N ::= A | N ⊃ N | N ∩ N | ∀ X N`,
  with equivalences `neutral_iff_hasNoOr`, `neutral_iff_isNeutral`, and
  `neutral_isDefinite_and_isGoal`.
- `Papers.«arxiv-2603.13018».LPFormula.IsQuantifierFree`,
  `Papers.«arxiv-2603.13018».LPFormula.IsAtomic`:
  quantifier-free and atomic formula predicates.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2 &
  Section 4 `def:neutral`, `lem:neutral`).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2603_13018

namespace LPFormula

section SyntacticClasses

variable {At : Type u}

/-- Every bound variable in `φ` has De Bruijn index strictly below `k`. -/
def IsClosedAt (k : ℕ) : LPFormula At → Prop
  | atom _ => True
  | bvar n => n < k
  | imp φ ψ | and φ ψ | or φ ψ => φ.IsClosedAt k ∧ ψ.IsClosedAt k
  | all body => body.IsClosedAt (k + 1)

@[simp, grind =] lemma isClosedAt_atom (k : ℕ) (a : At) : (atom a).IsClosedAt k ↔ True := Iff.rfl
@[simp, grind =] lemma isClosedAt_bvar (k n : ℕ) :
    (bvar n : LPFormula At).IsClosedAt k ↔ n < k := Iff.rfl
@[simp, grind =] lemma isClosedAt_imp (k : ℕ) (φ ψ : LPFormula At) :
    (imp φ ψ).IsClosedAt k ↔ φ.IsClosedAt k ∧ ψ.IsClosedAt k := Iff.rfl
@[simp, grind =] lemma isClosedAt_and (k : ℕ) (φ ψ : LPFormula At) :
    (and φ ψ).IsClosedAt k ↔ φ.IsClosedAt k ∧ ψ.IsClosedAt k := Iff.rfl
@[simp, grind =] lemma isClosedAt_or (k : ℕ) (φ ψ : LPFormula At) :
    (or φ ψ).IsClosedAt k ↔ φ.IsClosedAt k ∧ ψ.IsClosedAt k := Iff.rfl
@[simp, grind =] lemma isClosedAt_all (k : ℕ) (body : LPFormula At) :
    (all body).IsClosedAt k ↔ body.IsClosedAt (k + 1) := Iff.rfl

/-- Locally closed formula (`IsClosedAt 0`): no dangling bound second-order variables. -/
def IsClosed (φ : LPFormula At) : Prop := φ.IsClosedAt 0

theorem isClosed_def (φ : LPFormula At) : φ.IsClosed = φ.IsClosedAt 0 := rfl

@[simp] lemma isClosed_atom (a : At) : (atom a).IsClosed := trivial
@[simp] lemma not_isClosed_bvar (n : ℕ) : ¬ (bvar n : LPFormula At).IsClosed := by
  simp [IsClosed]
@[simp, grind =] lemma isClosed_imp (φ ψ : LPFormula At) :
    (imp φ ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp, grind =] lemma isClosed_and (φ ψ : LPFormula At) :
    (and φ ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
@[simp, grind =] lemma isClosed_or (φ ψ : LPFormula At) :
    (or φ ψ).IsClosed ↔ φ.IsClosed ∧ ψ.IsClosed := Iff.rfl
lemma isClosed_all (body : LPFormula At) :
    (all body).IsClosed ↔ body.IsClosedAt 1 := Iff.rfl

theorem isClosedAt_mono {k m : ℕ} (hkm : k ≤ m) {φ : LPFormula At}
    (h : φ.IsClosedAt k) : φ.IsClosedAt m := by
  induction φ generalizing k m with
  | atom _ => trivial
  | bvar n => exact lt_of_lt_of_le h hkm
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hkm h.1, ih₂ hkm h.2⟩
  | all _ ih => exact ih (Nat.add_le_add_right hkm 1) h

theorem openBVar_isClosedAt {k : ℕ} {u φ : LPFormula At} (hu : u.IsClosed)
    (hφ : φ.IsClosedAt (k + 1)) : (φ.openBVar k u).IsClosedAt k := by
  induction φ generalizing k with
  | atom _ => trivial
  | bvar n =>
    by_cases h : n = k
    · simpa [h] using isClosedAt_mono (Nat.zero_le k) hu
    · simp only [openBVar_bvar, h, ↓reduceIte, isClosedAt_bvar]
      simp only [isClosedAt_bvar] at hφ
      omega
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | all _ ih => exact ih hφ

theorem openAtom_isClosed {a : At} {body : LPFormula At} (h : (all body).IsClosed) :
    (body.openAtom a).IsClosed :=
  openBVar_isClosedAt (isClosed_atom a) h

@[simp]
theorem openBVar_of_isClosedAt {k : ℕ} {u φ : LPFormula At} (h : φ.IsClosedAt k) :
    φ.openBVar k u = φ := by
  induction φ generalizing k with
  | atom _ => rfl
  | bvar n =>
    simp only [isClosedAt_bvar] at h
    simp [Nat.ne_of_lt h]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp [ih₁ h.1, ih₂ h.2]
  | all _ ih =>
    simp [ih h]

@[simp]
theorem openAtom_of_isClosed {a : At} {φ : LPFormula At} (h : φ.IsClosed) :
    φ.openAtom a = φ :=
  openBVar_of_isClosedAt h

@[simp]
theorem isClosedAt_map {At' : Type v} (f : At → At') (k : ℕ) (φ : LPFormula At) :
    (φ.map f).IsClosedAt k ↔ φ.IsClosedAt k := by
  induction φ generalizing k with
  | atom _ | bvar _ => simp
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

@[simp]
theorem isClosed_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).IsClosed ↔ φ.IsClosed :=
  isClosedAt_map f 0 φ

theorem substAtom_openBVar_atom {x a : At} (hne : a ≠ x) {F : LPFormula At} (hF : F.IsClosed)
    (k : ℕ) (φ : LPFormula At) :
    (φ.openBVar k (atom a)).substAtom x F = (φ.substAtom x F).openBVar k (atom a) := by
  induction φ generalizing k with
  | atom b =>
    by_cases hbx : b = x
    · subst hbx
      simp [openBVar_of_isClosedAt (isClosedAt_mono (Nat.zero_le k) hF)]
    · simp [hbx]
  | bvar n =>
    by_cases hnk : n = k
    · simp [hnk, hne]
    · simp [hnk]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

theorem substAtom_openAtom_of_ne {x a : At} (hne : a ≠ x) {F : LPFormula At} (hF : F.IsClosed)
    (φ : LPFormula At) :
    (φ.openAtom a).substAtom x F = (φ.substAtom x F).openAtom a :=
  substAtom_openBVar_atom hne hF 0 φ

theorem substAtom_isClosedAt {x : At} {F : LPFormula At} (hF : F.IsClosed)
    (k : ℕ) {φ : LPFormula At} (hφ : φ.IsClosedAt k) :
    (φ.substAtom x F).IsClosedAt k := by
  induction φ generalizing k with
  | atom a =>
    by_cases h : a = x
    · subst h
      simpa using isClosedAt_mono (Nat.zero_le k) hF
    · simp [h]
  | bvar _ => exact hφ
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact ⟨ih₁ k hφ.1, ih₂ k hφ.2⟩
  | all _ ih => exact ih (k + 1) hφ

theorem substAtom_isClosed {x : At} {F φ : LPFormula At} (hF : F.IsClosed) (hφ : φ.IsClosed) :
    (φ.substAtom x F).IsClosed :=
  substAtom_isClosedAt hF 0 hφ

/-- Disjunction-free formulae (`∪`-free). -/
def HasNoOr : LPFormula At → Prop
  | atom _ | bvar _ => True
  | imp φ ψ | and φ ψ => φ.HasNoOr ∧ ψ.HasNoOr
  | or _ _ => False
  | all body => body.HasNoOr

@[simp, grind =] lemma hasNoOr_atom (a : At) : (atom a).HasNoOr ↔ True := Iff.rfl
@[simp, grind =] lemma hasNoOr_bvar (n : ℕ) : (bvar n : LPFormula At).HasNoOr ↔ True := Iff.rfl
@[simp, grind =] lemma hasNoOr_imp (φ ψ : LPFormula At) :
    (imp φ ψ).HasNoOr ↔ φ.HasNoOr ∧ ψ.HasNoOr := Iff.rfl
@[simp, grind =] lemma hasNoOr_and (φ ψ : LPFormula At) :
    (and φ ψ).HasNoOr ↔ φ.HasNoOr ∧ ψ.HasNoOr := Iff.rfl
@[simp, grind =] lemma hasNoOr_or (φ ψ : LPFormula At) :
    (or φ ψ).HasNoOr ↔ False := Iff.rfl
@[simp, grind =] lemma hasNoOr_all (body : LPFormula At) :
    (all body).HasNoOr ↔ body.HasNoOr := Iff.rfl

mutual

/-- Definite program clauses (`D ::= A | G ⊃ D | D ∩ D | ∀ X D`, Section 2). -/
def IsDefinite : LPFormula At → Prop
  | atom _ | bvar _ => True
  | imp φ ψ => φ.IsGoal ∧ ψ.IsDefinite
  | and φ ψ => φ.IsDefinite ∧ ψ.IsDefinite
  | or _ _ => False
  | all body => body.IsDefinite

/-- Hereditary Harrop goal formulae (`G ::= A | D ⊃ G | G ∩ G | G ∪ G | ∀ X G`, Section 2). -/
def IsGoal : LPFormula At → Prop
  | atom _ | bvar _ => True
  | imp φ ψ => φ.IsDefinite ∧ ψ.IsGoal
  | and φ ψ => φ.IsGoal ∧ ψ.IsGoal
  | or φ ψ => φ.IsGoal ∧ ψ.IsGoal
  | all body => body.IsGoal

end

@[simp, grind =] lemma isDefinite_atom (a : At) : (atom a).IsDefinite ↔ True := Iff.rfl
@[simp, grind =] lemma isDefinite_bvar (n : ℕ) :
    (bvar n : LPFormula At).IsDefinite ↔ True := Iff.rfl
@[simp, grind =] lemma isDefinite_imp (φ ψ : LPFormula At) :
    (imp φ ψ).IsDefinite ↔ φ.IsGoal ∧ ψ.IsDefinite := Iff.rfl
@[simp, grind =] lemma isDefinite_and (φ ψ : LPFormula At) :
    (and φ ψ).IsDefinite ↔ φ.IsDefinite ∧ ψ.IsDefinite := Iff.rfl
@[simp, grind =] lemma isDefinite_or (φ ψ : LPFormula At) :
    (or φ ψ).IsDefinite ↔ False := Iff.rfl
@[simp, grind =] lemma isDefinite_all (body : LPFormula At) :
    (all body).IsDefinite ↔ body.IsDefinite := Iff.rfl

@[simp, grind =] lemma isGoal_atom (a : At) : (atom a).IsGoal ↔ True := Iff.rfl
@[simp, grind =] lemma isGoal_bvar (n : ℕ) : (bvar n : LPFormula At).IsGoal ↔ True := Iff.rfl
@[simp, grind =] lemma isGoal_imp (φ ψ : LPFormula At) :
    (imp φ ψ).IsGoal ↔ φ.IsDefinite ∧ ψ.IsGoal := Iff.rfl
@[simp, grind =] lemma isGoal_and (φ ψ : LPFormula At) :
    (and φ ψ).IsGoal ↔ φ.IsGoal ∧ ψ.IsGoal := Iff.rfl
@[simp, grind =] lemma isGoal_or (φ ψ : LPFormula At) :
    (or φ ψ).IsGoal ↔ φ.IsGoal ∧ ψ.IsGoal := Iff.rfl
@[simp, grind =] lemma isGoal_all (body : LPFormula At) :
    (all body).IsGoal ↔ body.IsGoal := Iff.rfl

/-- Neutral formulae: formulae that are simultaneously definite clauses and goal formulae. -/
def IsNeutral (φ : LPFormula At) : Prop := φ.IsDefinite ∧ φ.IsGoal

theorem isNeutral_def (φ : LPFormula At) : φ.IsNeutral ↔ φ.IsDefinite ∧ φ.IsGoal := Iff.rfl

/-- Every `∪`-free formula is neutral, and conversely every neutral formula is `∪`-free. -/
@[simp, grind =]
theorem isNeutral_iff_hasNoOr (φ : LPFormula At) : φ.IsNeutral ↔ φ.HasNoOr := by
  induction φ with
  | atom _ | bvar _ => simp [IsNeutral]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp only [IsNeutral, isDefinite_imp, isGoal_imp, isDefinite_and, isGoal_and,
      hasNoOr_imp, hasNoOr_and] at ih₁ ih₂ ⊢
    tauto
  | or _ _ => simp [IsNeutral]
  | all _ ih => exact ih

theorem isDefinite_of_isNeutral {φ : LPFormula At} (h : φ.IsNeutral) : φ.IsDefinite := h.1
theorem isGoal_of_isNeutral {φ : LPFormula At} (h : φ.IsNeutral) : φ.IsGoal := h.2

theorem hasNoOr_openBVar {k : ℕ} {u φ : LPFormula At}
    (hu : u.HasNoOr) (hφ : φ.HasNoOr) : (φ.openBVar k u).HasNoOr := by
  induction φ generalizing k with
  | atom _ => trivial
  | bvar n => by_cases h : n = k <;> simp [h, hu]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ => exact hφ.elim
  | all _ ih => exact ih hφ

theorem isNeutral_openAtom {a : At} {φ : LPFormula At} (h : φ.IsNeutral) :
    (φ.openAtom a).IsNeutral := by
  rw [isNeutral_iff_hasNoOr] at h ⊢
  exact hasNoOr_openBVar (by simp) h

theorem hasNoOr_substAtom {x : At} {F φ : LPFormula At}
    (hF : F.HasNoOr) (hφ : φ.HasNoOr) : (φ.substAtom x F).HasNoOr := by
  induction φ with
  | atom a =>
    by_cases hax : a = x
    · subst hax
      simpa using hF
    · simp [hax]
  | bvar _ => trivial
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ => exact hφ.elim
  | all _ ih => exact ih hφ

theorem isNeutral_substAtom {x : At} {F φ : LPFormula At}
    (hF : F.IsNeutral) (hφ : φ.IsNeutral) : (φ.substAtom x F).IsNeutral := by
  rw [isNeutral_iff_hasNoOr] at hF hφ ⊢
  exact hasNoOr_substAtom hF hφ

private theorem isDefinite_and_isGoal_substAtom {x : At} {F : LPFormula At}
    (hF : F.IsNeutral) (φ : LPFormula At) :
    (φ.IsDefinite → (φ.substAtom x F).IsDefinite) ∧
      (φ.IsGoal → (φ.substAtom x F).IsGoal) := by
  induction φ with
  | atom a =>
    by_cases hax : a = x
    · subst hax
      simp [hF.1, hF.2]
    · simp [hax]
  | bvar _ => simp
  | imp _ _ ih₁ ih₂ =>
    exact ⟨fun h ↦ ⟨ih₁.2 h.1, ih₂.1 h.2⟩, fun h ↦ ⟨ih₁.1 h.1, ih₂.2 h.2⟩⟩
  | and _ _ ih₁ ih₂ =>
    exact ⟨fun h ↦ ⟨ih₁.1 h.1, ih₂.1 h.2⟩, fun h ↦ ⟨ih₁.2 h.1, ih₂.2 h.2⟩⟩
  | or _ _ ih₁ ih₂ =>
    exact ⟨fun h ↦ h.elim, fun h ↦ ⟨ih₁.2 h.1, ih₂.2 h.2⟩⟩
  | all _ ih => exact ih

theorem isDefinite_substAtom_of_isNeutral {x : At} {F φ : LPFormula At}
    (hF : F.IsNeutral) (hφ : φ.IsDefinite) : (φ.substAtom x F).IsDefinite :=
  (isDefinite_and_isGoal_substAtom hF φ).1 hφ

theorem isGoal_substAtom_of_isNeutral {x : At} {F φ : LPFormula At}
    (hF : F.IsNeutral) (hφ : φ.IsGoal) : (φ.substAtom x F).IsGoal :=
  (isDefinite_and_isGoal_substAtom hF φ).2 hφ

private theorem isDefinite_and_isGoal_openBVar_atom (k : ℕ) (a : At) (φ : LPFormula At) :
    ((φ.openBVar k (atom a)).IsDefinite ↔ φ.IsDefinite) ∧
      ((φ.openBVar k (atom a)).IsGoal ↔ φ.IsGoal) := by
  induction φ generalizing k with
  | atom _ => simp
  | bvar n => by_cases h : n = k <;> simp [h]
  | imp _ _ ih₁ ih₂ =>
    simp only [openBVar_imp, isDefinite_imp, isGoal_imp]
    exact ⟨⟨fun h ↦ ⟨(ih₁ k).2.mp h.1, (ih₂ k).1.mp h.2⟩,
      fun h ↦ ⟨(ih₁ k).2.mpr h.1, (ih₂ k).1.mpr h.2⟩⟩,
      ⟨fun h ↦ ⟨(ih₁ k).1.mp h.1, (ih₂ k).2.mp h.2⟩,
      fun h ↦ ⟨(ih₁ k).1.mpr h.1, (ih₂ k).2.mpr h.2⟩⟩⟩
  | and _ _ ih₁ ih₂ =>
    simp only [openBVar_and, isDefinite_and, isGoal_and]
    exact ⟨⟨fun h ↦ ⟨(ih₁ k).1.mp h.1, (ih₂ k).1.mp h.2⟩,
      fun h ↦ ⟨(ih₁ k).1.mpr h.1, (ih₂ k).1.mpr h.2⟩⟩,
      ⟨fun h ↦ ⟨(ih₁ k).2.mp h.1, (ih₂ k).2.mp h.2⟩,
      fun h ↦ ⟨(ih₁ k).2.mpr h.1, (ih₂ k).2.mpr h.2⟩⟩⟩
  | or _ _ ih₁ ih₂ =>
    simp only [openBVar_or, isDefinite_or, isGoal_or]
    exact ⟨trivial,
      ⟨fun h ↦ ⟨(ih₁ k).2.mp h.1, (ih₂ k).2.mp h.2⟩,
      fun h ↦ ⟨(ih₁ k).2.mpr h.1, (ih₂ k).2.mpr h.2⟩⟩⟩
  | all _ ih =>
    simp only [openBVar_all, isDefinite_all, isGoal_all]
    exact ih (k + 1)

theorem isDefinite_openAtom_iff (a : At) (φ : LPFormula At) :
    (φ.openAtom a).IsDefinite ↔ φ.IsDefinite :=
  (isDefinite_and_isGoal_openBVar_atom 0 a φ).1

theorem isGoal_openAtom_iff (a : At) (φ : LPFormula At) :
    (φ.openAtom a).IsGoal ↔ φ.IsGoal :=
  (isDefinite_and_isGoal_openBVar_atom 0 a φ).2

private theorem isDefinite_and_isGoal_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    ((φ.map f).IsDefinite ↔ φ.IsDefinite) ∧ ((φ.map f).IsGoal ↔ φ.IsGoal) := by
  induction φ with
  | atom _ | bvar _ => simp
  | imp _ _ ih₁ ih₂ =>
    simp only [map_imp, isDefinite_imp, isGoal_imp]
    exact ⟨and_congr ih₁.2 ih₂.1, and_congr ih₁.1 ih₂.2⟩
  | and _ _ ih₁ ih₂ =>
    simp only [map_and, isDefinite_and, isGoal_and]
    exact ⟨and_congr ih₁.1 ih₂.1, and_congr ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [map_or, isDefinite_or, isGoal_or]
    exact ⟨trivial, and_congr ih₁.2 ih₂.2⟩
  | all _ ih => exact ih

@[simp]
theorem isDefinite_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).IsDefinite ↔ φ.IsDefinite :=
  (isDefinite_and_isGoal_map f φ).1

@[simp]
theorem isGoal_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).IsGoal ↔ φ.IsGoal :=
  (isDefinite_and_isGoal_map f φ).2

@[simp]
theorem hasNoOr_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).HasNoOr ↔ φ.HasNoOr := by
  induction φ with
  | atom _ | bvar _ | or _ _ => simp
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

theorem isNeutral_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).IsNeutral ↔ φ.IsNeutral := by
  simp [IsNeutral]

/-- Neutral formulae inductively generated by `N ::= A | N ⊃ N | N ∩ N | ∀ X N`, where `A`
ranges over atomic formulae `atom a` and `bvar n` (Definition `def:neutral`). -/
inductive Neutral : LPFormula At → Prop where
  /-- Concrete atomic formula. -/
  | atom (a : At) : Neutral (atom a)
  /-- Bound second-order atomic variable. -/
  | bvar (n : ℕ) : Neutral (bvar n)
  /-- Implication between neutral formulae. -/
  | imp {φ ψ : LPFormula At} : Neutral φ → Neutral ψ → Neutral (imp φ ψ)
  /-- Conjunction of neutral formulae. -/
  | and {φ ψ : LPFormula At} : Neutral φ → Neutral ψ → Neutral (and φ ψ)
  /-- Atomic universal quantification of a neutral formula. -/
  | all {body : LPFormula At} : Neutral body → Neutral (all body)

/-- A formula is generated by the neutral grammar `Neutral` iff it is disjunction-free. -/
@[simp, grind =]
theorem neutral_iff_hasNoOr (φ : LPFormula At) : φ.Neutral ↔ φ.HasNoOr := by
  constructor
  · intro h
    induction h with
    | atom _ | bvar _ => trivial
    | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
    | all _ ih => exact ih
  · intro h
    induction φ with
    | atom a => exact .atom a
    | bvar n => exact .bvar n
    | imp _ _ ih₁ ih₂ => exact .imp (ih₁ h.1) (ih₂ h.2)
    | and _ _ ih₁ ih₂ => exact .and (ih₁ h.1) (ih₂ h.2)
    | or _ _ => exact h.elim
    | all _ ih => exact .all (ih h)

/-- A formula is generated by `Neutral` iff it satisfies `IsNeutral` (`IsDefinite ∧ IsGoal`). -/
theorem neutral_iff_isNeutral (φ : LPFormula At) : φ.Neutral ↔ φ.IsNeutral :=
  (neutral_iff_hasNoOr φ).trans (isNeutral_iff_hasNoOr φ).symm

/-- Every neutral formula is both a definite formula and a goal formula (`lem:neutral` (i)). -/
theorem neutral_isDefinite_and_isGoal {φ : LPFormula At} (h : φ.Neutral) :
    φ.IsDefinite ∧ φ.IsGoal := by
  induction h with
  | atom _ | bvar _ => simp
  | imp _ _ ih₁ ih₂ => exact ⟨⟨ih₁.2, ih₂.1⟩, ⟨ih₁.1, ih₂.2⟩⟩
  | and _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩
  | all _ ih => exact ih

/-- Quantifier-free formula (contains no `all` binder). -/
def IsQuantifierFree : LPFormula At → Prop
  | atom _ | bvar _ => True
  | imp φ ψ | and φ ψ | or φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | all _ => False

@[simp, grind =] lemma isQuantifierFree_atom (a : At) :
    (atom a).IsQuantifierFree ↔ True := Iff.rfl
@[simp, grind =] lemma isQuantifierFree_bvar (n : ℕ) :
    (bvar n : LPFormula At).IsQuantifierFree ↔ True := Iff.rfl
@[simp, grind =] lemma isQuantifierFree_imp (φ ψ : LPFormula At) :
    (imp φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp, grind =] lemma isQuantifierFree_and (φ ψ : LPFormula At) :
    (and φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp, grind =] lemma isQuantifierFree_or (φ ψ : LPFormula At) :
    (or φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp, grind =] lemma isQuantifierFree_all (body : LPFormula At) :
    (all body).IsQuantifierFree ↔ False := Iff.rfl

theorem isQuantifierFree_openBVar_atom {k : ℕ} {a : At} {φ : LPFormula At}
    (h : φ.IsQuantifierFree) : (φ.openBVar k (atom a)).IsQuantifierFree := by
  induction φ generalizing k with
  | atom _ => trivial
  | bvar n => by_cases hn : n = k <;> simp [hn]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ => exact h.elim

theorem isQuantifierFree_openAtom {a : At} {φ : LPFormula At} (h : φ.IsQuantifierFree) :
    (φ.openAtom a).IsQuantifierFree :=
  isQuantifierFree_openBVar_atom h

@[simp]
theorem isQuantifierFree_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).IsQuantifierFree ↔ φ.IsQuantifierFree := by
  induction φ with
  | atom _ | bvar _ | all _ => simp
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- An atom or bound variable (atomic syntactic head). -/
def IsAtomic : LPFormula At → Prop
  | atom _ | bvar _ => True
  | _ => False

@[simp, grind =] lemma isAtomic_atom (a : At) : (atom a).IsAtomic ↔ True := Iff.rfl
@[simp, grind =] lemma isAtomic_bvar (n : ℕ) :
    (bvar n : LPFormula At).IsAtomic ↔ True := Iff.rfl
@[simp, grind =] lemma isAtomic_imp (φ ψ : LPFormula At) : (imp φ ψ).IsAtomic ↔ False := Iff.rfl
@[simp, grind =] lemma isAtomic_and (φ ψ : LPFormula At) : (and φ ψ).IsAtomic ↔ False := Iff.rfl
@[simp, grind =] lemma isAtomic_or (φ ψ : LPFormula At) : (or φ ψ).IsAtomic ↔ False := Iff.rfl
@[simp, grind =] lemma isAtomic_all (body : LPFormula At) : (all body).IsAtomic ↔ False := Iff.rfl

@[simp]
theorem isAtomic_map {At' : Type v} (f : At → At') (φ : LPFormula At) :
    (φ.map f).IsAtomic ↔ φ.IsAtomic := by
  cases φ <;> simp

end SyntacticClasses

end LPFormula

end Papers.arxiv_2603_13018

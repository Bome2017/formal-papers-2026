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

public import Papers.arxiv_2603_13018.LPFormulaClasses

/-!
# Operational Semantics for Second-Order Hereditary Harrop Proof Search

Program elaboration `Elaboration P D` (`[P]`), resolved clauses `IsResolvedClause` and
`ResolvedClauses P`, the paper operational proof-search judgment `SearchDerives P G` (`fig:op-sem`,
`def:op-prov`, `def:atomic-quant`), the equivalent focused uniform-proof judgment `OpDerives P G`
and `Focus P D a`, basic inversion rules, and Example 2 (`ex:rules-as-clauses`).

## Main declarations

- `Papers.«arxiv-2603.13018».Elaboration`: program elaboration `[P]` closed under conjunction
  projections, head-conjunction splitting, currying, and atomic instantiation.
- `Papers.«arxiv-2603.13018».IsResolvedClause`,
  `Papers.«arxiv-2603.13018».ResolvedClauses`: atomic-head clauses of `[P]`.
- `Papers.«arxiv-2603.13018».SearchDerives`: operational proof-search judgment matching
  `fig:op-sem`, `def:op-prov`, and `def:atomic-quant`.
- `Papers.«arxiv-2603.13018».OpDerives`, `Papers.«arxiv-2603.13018».Focus`: focused uniform
  proof-search judgment.
- `Papers.«arxiv-2603.13018».searchDerives_iff_opDerives`: equivalence between `SearchDerives`
  and `OpDerives`.
- `Papers.«arxiv-2603.13018».example_atomic_rules_as_clauses`,
  `Papers.«arxiv-2603.13018».example_atomic_rules_as_clauses_search`: Example 2 (`Rules as
  clauses`).

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2,
  `fig:op-sem`, `def:op-prov`, `ex:rules-as-clauses`, `def:atomic-quant`).
-/

public section

universe u v

namespace Papers.arxiv_2603_13018

section Elaboration

variable {At : Type u}

/-- Program elaboration `[P]` of a program `P : Set (LPFormula At)` (`def:op-prov`,
`def:atomic-quant`): the least set containing `P` and closed under conjunction projections,
head-conjunction splitting, currying, and atomic instantiation. -/
inductive Elaboration (P : Set (LPFormula At)) : LPFormula At → Prop where
  /-- Every clause in `P` belongs to `[P]`. -/
  | base {D : LPFormula At} : D ∈ P → Elaboration P D
  /-- Left projection from a conjunction in `[P]`. -/
  | andLeft {D₁ D₂ : LPFormula At} : Elaboration P (.and D₁ D₂) → Elaboration P D₁
  /-- Right projection from a conjunction in `[P]`. -/
  | andRight {D₁ D₂ : LPFormula At} : Elaboration P (.and D₁ D₂) → Elaboration P D₂
  /-- Left projection from a conjunctive head in `[P]`. -/
  | impAndLeft {G D₁ D₂ : LPFormula At} :
      Elaboration P (.imp G (.and D₁ D₂)) → Elaboration P (.imp G D₁)
  /-- Right projection from a conjunctive head in `[P]`. -/
  | impAndRight {G D₁ D₂ : LPFormula At} :
      Elaboration P (.imp G (.and D₁ D₂)) → Elaboration P (.imp G D₂)
  /-- Currying of an implicational head in `[P]`. -/
  | impImp {G G' D : LPFormula At} :
      Elaboration P (.imp G (.imp G' D)) → Elaboration P (.imp (.and G G') D)
  /-- Atomic instantiation of a universal clause in `[P]`. -/
  | all {body : LPFormula At} (a : At) :
      Elaboration P (.all body) → Elaboration P (body.openAtom a)
  /-- Atomic instantiation of a universal head in `[P]`. -/
  | impAll {G body : LPFormula At} (a : At) :
      Elaboration P (.imp G (.all body)) → Elaboration P (.imp G (body.openAtom a))

theorem Elaboration.mono {P Q : Set (LPFormula At)} (hPQ : P ⊆ Q) {D : LPFormula At}
    (hD : Elaboration P D) : Elaboration Q D := by
  induction hD with
  | base h => exact .base (hPQ h)
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | impAndLeft _ ih => exact .impAndLeft ih
  | impAndRight _ ih => exact .impAndRight ih
  | impImp _ ih => exact .impImp ih
  | all a _ ih => exact .all a ih
  | impAll a _ ih => exact .impAll a ih

theorem Elaboration.of_subset_elaboration {P Q : Set (LPFormula At)}
    (hPQ : ∀ D ∈ P, Elaboration Q D) {D : LPFormula At} (hD : Elaboration P D) :
    Elaboration Q D := by
  induction hD with
  | base h => exact hPQ _ h
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | impAndLeft _ ih => exact .impAndLeft ih
  | impAndRight _ ih => exact .impAndRight ih
  | impImp _ ih => exact .impImp ih
  | all a _ ih => exact .all a ih
  | impAll a _ ih => exact .impAll a ih

/-- Atom-renaming compatibility `[P]σ ⊆ [Pσ]` for any map `f : At → At'`. -/
theorem Elaboration.map {At' : Type v} (f : At → At') {P : Set (LPFormula At)}
    {D : LPFormula At} (hD : Elaboration P D) :
    Elaboration (LPFormula.map f '' P) (D.map f) := by
  induction hD with
  | base h => exact .base (Set.mem_image_of_mem _ h)
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | impAndLeft _ ih => exact .impAndLeft ih
  | impAndRight _ ih => exact .impAndRight ih
  | impImp _ ih => exact .impImp ih
  | all a _ ih =>
    rw [LPFormula.map_openAtom]
    exact .all (f a) ih
  | impAll a _ ih =>
    rw [LPFormula.map_imp, LPFormula.map_openAtom]
    exact .impAll (f a) ih

/-- Distributivity of elaboration over program union: `[P ∪ Q] = [P] ∪ [Q]`. -/
theorem Elaboration.union_iff {P Q : Set (LPFormula At)} {D : LPFormula At} :
    Elaboration (P ∪ Q) D ↔ Elaboration P D ∨ Elaboration Q D := by
  constructor
  · intro hD
    induction hD with
    | base h =>
      rcases h with h | h
      · exact Or.inl (.base h)
      · exact Or.inr (.base h)
    | andLeft _ ih => exact ih.imp .andLeft .andLeft
    | andRight _ ih => exact ih.imp .andRight .andRight
    | impAndLeft _ ih => exact ih.imp .impAndLeft .impAndLeft
    | impAndRight _ ih => exact ih.imp .impAndRight .impAndRight
    | impImp _ ih => exact ih.imp .impImp .impImp
    | all a _ ih => exact ih.imp (.all a) (.all a)
    | impAll a _ ih => exact ih.imp (.impAll a) (.impAll a)
  · rintro (h | h)
    · exact h.mono Set.subset_union_left
    · exact h.mono Set.subset_union_right

theorem Elaboration.insert_iff {F : LPFormula At} {P : Set (LPFormula At)}
    {D : LPFormula At} : Elaboration (insert F P) D ↔ Elaboration {F} D ∨ Elaboration P D := by
  rw [← Set.singleton_union]
  exact Elaboration.union_iff

theorem Elaboration.not_empty {D : LPFormula At} : ¬ Elaboration (∅ : Set (LPFormula At)) D := by
  intro h
  induction h with
  | base hm => exact hm
  | andLeft _ ih | andRight _ ih | impAndLeft _ ih | impAndRight _ ih
  | impImp _ ih | all _ _ ih | impAll _ _ ih => exact ih

theorem Elaboration.isQuantifierFree {P : Set (LPFormula At)}
    (hP : ∀ D ∈ P, D.IsQuantifierFree) {D : LPFormula At} (hD : Elaboration P D) :
    D.IsQuantifierFree := by
  induction hD with
  | base h => exact hP _ h
  | andLeft _ ih => exact ((LPFormula.isQuantifierFree_and _ _).mp ih).1
  | andRight _ ih => exact ((LPFormula.isQuantifierFree_and _ _).mp ih).2
  | impAndLeft _ ih | impAndRight _ ih | impImp _ ih =>
    simp only [LPFormula.isQuantifierFree_imp, LPFormula.isQuantifierFree_and] at ih ⊢
    tauto
  | all _ _ ih => exact False.elim ((LPFormula.isQuantifierFree_all _).mp ih)
  | impAll _ _ ih =>
    exact False.elim
      ((LPFormula.isQuantifierFree_all _).mp ((LPFormula.isQuantifierFree_imp _ _).mp ih).2)

theorem Elaboration.atoms_subset {P : Set (LPFormula At)}
    (hP : ∀ E ∈ P, E.IsQuantifierFree) {D : LPFormula At} (hD : Elaboration P D) :
    D.atoms ⊆ LPFormula.atomsSet P := by
  induction hD with
  | base h => exact fun _ ha ↦ ⟨_, h, ha⟩
  | andLeft _ ih => exact fun _ ha ↦ ih (Or.inl ha)
  | andRight _ ih => exact fun _ ha ↦ ih (Or.inr ha)
  | impAndLeft _ ih =>
    rintro _ (ha | ha)
    · exact ih (Or.inl ha)
    · exact ih (Or.inr (Or.inl ha))
  | impAndRight _ ih =>
    rintro _ (ha | ha)
    · exact ih (Or.inl ha)
    · exact ih (Or.inr (Or.inr ha))
  | impImp _ ih =>
    rintro _ ((ha | ha) | ha)
    · exact ih (Or.inl ha)
    · exact ih (Or.inr (Or.inl ha))
    · exact ih (Or.inr (Or.inr ha))
  | all _ hAll _ =>
    exact False.elim ((LPFormula.isQuantifierFree_all _).mp (hAll.isQuantifierFree hP))
  | impAll _ hImpAll _ =>
    exact False.elim ((LPFormula.isQuantifierFree_all _).mp
      ((LPFormula.isQuantifierFree_imp _ _).mp (hImpAll.isQuantifierFree hP)).2)

theorem Elaboration.isClosed {P : Set (LPFormula At)} (hP : ∀ D ∈ P, D.IsClosed)
    {D : LPFormula At} (hD : Elaboration P D) : D.IsClosed := by
  induction hD with
  | base h => exact hP _ h
  | andLeft _ ih => exact ((LPFormula.isClosed_and _ _).mp ih).1
  | andRight _ ih => exact ((LPFormula.isClosed_and _ _).mp ih).2
  | impAndLeft _ ih | impAndRight _ ih | impImp _ ih =>
    simp only [LPFormula.isClosed_imp, LPFormula.isClosed_and] at ih ⊢
    tauto
  | all _ _ ih => exact LPFormula.openAtom_isClosed ih
  | impAll _ _ ih =>
    simp only [LPFormula.isClosed_imp] at ih ⊢
    exact ⟨ih.1, LPFormula.openAtom_isClosed ih.2⟩

theorem Elaboration.isDefinite {P : Set (LPFormula At)} (hP : ∀ D ∈ P, D.IsDefinite)
    {D : LPFormula At} (hD : Elaboration P D) : D.IsDefinite := by
  induction hD with
  | base h => exact hP _ h
  | andLeft _ ih => exact ((LPFormula.isDefinite_and _ _).mp ih).1
  | andRight _ ih => exact ((LPFormula.isDefinite_and _ _).mp ih).2
  | impAndLeft _ ih | impAndRight _ ih | impImp _ ih =>
    simp only [LPFormula.isDefinite_imp, LPFormula.isDefinite_and, LPFormula.isGoal_and] at ih ⊢
    tauto
  | all a _ ih => exact (LPFormula.isDefinite_openAtom_iff a _).mpr ih
  | impAll a _ ih =>
    simp only [LPFormula.isDefinite_imp] at ih ⊢
    exact ⟨ih.1, (LPFormula.isDefinite_openAtom_iff a _).mpr ih.2⟩

theorem Elaboration.hasNoOr {P : Set (LPFormula At)} (hP : ∀ D ∈ P, D.HasNoOr)
    {D : LPFormula At} (hD : Elaboration P D) : D.HasNoOr := by
  induction hD with
  | base h => exact hP _ h
  | andLeft _ ih => exact ((LPFormula.hasNoOr_and _ _).mp ih).1
  | andRight _ ih => exact ((LPFormula.hasNoOr_and _ _).mp ih).2
  | impAndLeft _ ih | impAndRight _ ih | impImp _ ih =>
    simp only [LPFormula.hasNoOr_imp, LPFormula.hasNoOr_and] at ih ⊢
    tauto
  | all _ _ ih =>
    rw [LPFormula.openAtom_def]
    exact LPFormula.hasNoOr_openBVar (by simp) ih
  | impAll _ _ ih =>
    simp only [LPFormula.hasNoOr_imp] at ih ⊢
    refine ⟨ih.1, ?_⟩
    rw [LPFormula.openAtom_def]
    exact LPFormula.hasNoOr_openBVar (by simp) ih.2

theorem Elaboration.isNeutral {P : Set (LPFormula At)} (hP : ∀ D ∈ P, D.IsNeutral)
    {D : LPFormula At} (hD : Elaboration P D) : D.IsNeutral :=
  (LPFormula.isNeutral_iff_hasNoOr D).mpr
    (Elaboration.hasNoOr (fun E hE ↦ (LPFormula.isNeutral_iff_hasNoOr E).mp (hP E hE)) hD)

theorem Elaboration.exists_size_le {P : Set (LPFormula At)} {D : LPFormula At}
    (hD : Elaboration P D) : ∃ F ∈ P, D.size ≤ F.size := by
  induction hD with
  | base h => exact ⟨_, h, le_rfl⟩
  | andLeft _ ih | andRight _ ih =>
    rcases ih with ⟨F, hF, hle⟩
    exact ⟨F, hF, by simp only [LPFormula.size_and] at hle; omega⟩
  | impAndLeft _ ih | impAndRight _ ih | impImp _ ih =>
    rcases ih with ⟨F, hF, hle⟩
    exact ⟨F, hF, by simp only [LPFormula.size_imp, LPFormula.size_and] at hle ⊢; omega⟩
  | all _ _ ih =>
    rcases ih with ⟨F, hF, hle⟩
    exact ⟨F, hF, by simp only [LPFormula.size_openAtom, LPFormula.size_all] at hle ⊢; omega⟩
  | impAll _ _ ih =>
    rcases ih with ⟨F, hF, hle⟩
    exact ⟨F, hF, by
      simp only [LPFormula.size_imp, LPFormula.size_openAtom, LPFormula.size_all] at hle ⊢
      omega⟩

theorem Elaboration.size_le {F D : LPFormula At} (hD : Elaboration {F} D) :
    D.size ≤ F.size := by
  rcases hD.exists_size_le with ⟨E, hE, hle⟩
  rw [Set.mem_singleton_iff] at hE
  rwa [← hE]

/-- A formula is a resolved clause if it has an atomic head: either `atom a` or `imp G (atom a)`
(`def:op-prov`). -/
def IsResolvedClause : LPFormula At → Prop
  | .atom _ | .imp _ (.atom _) => True
  | _ => False

@[simp] lemma isResolvedClause_atom (a : At) : IsResolvedClause (.atom a) ↔ True := by
  simp [IsResolvedClause]
@[simp] lemma isResolvedClause_bvar (n : ℕ) :
    IsResolvedClause (.bvar n : LPFormula At) ↔ False := by
  simp [IsResolvedClause]
@[simp] lemma isResolvedClause_imp_iff (G D : LPFormula At) :
    IsResolvedClause (.imp G D) ↔ ∃ a : At, D = .atom a := by
  cases D <;> simp [IsResolvedClause]
@[simp] lemma isResolvedClause_and (D₁ D₂ : LPFormula At) :
    IsResolvedClause (.and D₁ D₂) ↔ False := by
  simp [IsResolvedClause]
@[simp] lemma isResolvedClause_or (D₁ D₂ : LPFormula At) :
    IsResolvedClause (.or D₁ D₂) ↔ False := by
  simp [IsResolvedClause]
@[simp] lemma isResolvedClause_all (body : LPFormula At) :
    IsResolvedClause (.all body) ↔ False := by
  simp [IsResolvedClause]

lemma isResolvedClause_imp_atom (G : LPFormula At) (a : At) :
    IsResolvedClause (.imp G (.atom a)) := by
  simp [IsResolvedClause]

@[simp]
theorem isResolvedClause_map {At' : Type v} (f : At → At') (D : LPFormula At) :
    IsResolvedClause (D.map f) ↔ IsResolvedClause D := by
  cases D with
  | imp G H => cases H <;> simp [IsResolvedClause]
  | _ => simp [IsResolvedClause]

/-- Resolved clauses of a program `P`: atomic-head formulae in the elaboration `[P]`
(`def:op-prov`). -/
def ResolvedClauses (P : Set (LPFormula At)) : Set (LPFormula At) :=
  { D | Elaboration P D ∧ IsResolvedClause D }

theorem resolvedClauses_def (P : Set (LPFormula At)) :
    ResolvedClauses P = { D | Elaboration P D ∧ IsResolvedClause D } := by
  rw [ResolvedClauses]

@[simp]
theorem mem_resolvedClauses_iff {P : Set (LPFormula At)} {D : LPFormula At} :
    D ∈ ResolvedClauses P ↔ Elaboration P D ∧ IsResolvedClause D := by
  rw [ResolvedClauses]
  rfl

theorem resolvedClauses_mono {P Q : Set (LPFormula At)} (hPQ : P ⊆ Q) :
    ResolvedClauses P ⊆ ResolvedClauses Q := fun _ h ↦ ⟨h.1.mono hPQ, h.2⟩

theorem resolvedClauses_union_iff {P Q : Set (LPFormula At)} {D : LPFormula At} :
    D ∈ ResolvedClauses (P ∪ Q) ↔ D ∈ ResolvedClauses P ∨ D ∈ ResolvedClauses Q := by
  simp only [mem_resolvedClauses_iff, Elaboration.union_iff]
  tauto

theorem resolvedClauses_union (P Q : Set (LPFormula At)) :
    ResolvedClauses (P ∪ Q) = ResolvedClauses P ∪ ResolvedClauses Q := by
  ext D
  exact resolvedClauses_union_iff

theorem resolvedClauses_insert (D : LPFormula At) (P : Set (LPFormula At)) :
    ResolvedClauses (insert D P) = ResolvedClauses {D} ∪ ResolvedClauses P := by
  rw [← Set.singleton_union, resolvedClauses_union]

theorem resolvedClauses_map {At' : Type v} (f : At → At') {P : Set (LPFormula At)}
    {D : LPFormula At} (hD : D ∈ ResolvedClauses P) :
    D.map f ∈ ResolvedClauses (LPFormula.map f '' P) := by
  rw [mem_resolvedClauses_iff] at hD ⊢
  exact ⟨hD.1.map f, (isResolvedClause_map f D).mpr hD.2⟩

private theorem elaboration_singleton_and_elim {D₁ D₂ E : LPFormula At}
    (h : Elaboration ({LPFormula.and D₁ D₂} : Set (LPFormula At)) E) :
    E = .and D₁ D₂ ∨ Elaboration {D₁} E ∨ Elaboration {D₂} E := by
  induction h with
  | base hmem =>
    rw [Set.mem_singleton_iff] at hmem
    exact Or.inl hmem
  | andLeft _ ih =>
    rcases ih with hEq | h₁ | h₂
    · cases hEq
      exact Or.inr (Or.inl (.base (Set.mem_singleton _)))
    · exact Or.inr (Or.inl (.andLeft h₁))
    · exact Or.inr (Or.inr (.andLeft h₂))
  | andRight _ ih =>
    rcases ih with hEq | h₁ | h₂
    · cases hEq
      exact Or.inr (Or.inr (.base (Set.mem_singleton _)))
    · exact Or.inr (Or.inl (.andRight h₁))
    · exact Or.inr (Or.inr (.andRight h₂))
  | impAndLeft _ ih =>
    exact ih.elim (by rintro ⟨⟩) (fun h ↦ Or.inr (h.imp .impAndLeft .impAndLeft))
  | impAndRight _ ih =>
    exact ih.elim (by rintro ⟨⟩) (fun h ↦ Or.inr (h.imp .impAndRight .impAndRight))
  | impImp _ ih =>
    exact ih.elim (by rintro ⟨⟩) (fun h ↦ Or.inr (h.imp .impImp .impImp))
  | all a _ ih =>
    exact ih.elim (by rintro ⟨⟩) (fun h ↦ Or.inr (h.imp (.all a) (.all a)))
  | impAll a _ ih =>
    exact ih.elim (by rintro ⟨⟩) (fun h ↦ Or.inr (h.imp (.impAll a) (.impAll a)))

/-- Conjoining clauses in a program preserves its resolved clauses. -/
theorem resolvedClauses_insert_and (D₁ D₂ : LPFormula At) (P : Set (LPFormula At)) :
    ResolvedClauses (insert (.and D₁ D₂) P) = ResolvedClauses (insert D₁ (insert D₂ P)) := by
  ext E
  simp only [mem_resolvedClauses_iff]
  constructor
  · rintro ⟨hE, hRes⟩
    refine ⟨?_, hRes⟩
    rcases Elaboration.insert_iff.mp hE with hAnd | hP
    · rcases elaboration_singleton_and_elim hAnd with rfl | h₁ | h₂
      · simp at hRes
      · exact h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      · exact h₂.mono (Set.singleton_subset_iff.mpr
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact hP.mono (fun _ hx ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))
  · rintro ⟨hE, hRes⟩
    refine ⟨?_, hRes⟩
    refine Elaboration.of_subset_elaboration ?_ hE
    intro D hD
    rcases Set.mem_insert_iff.mp hD with rfl | hD'
    · exact .andLeft (.base (Set.mem_insert _ _))
    · rcases Set.mem_insert_iff.mp hD' with rfl | hDP
      · exact .andRight (.base (Set.mem_insert _ _))
      · exact .base (Set.mem_insert_of_mem _ hDP)

end Elaboration

section OperationalSemantics

mutual

  /-- Focused uniform-proof operational derivability `P ⊢_O G` of goal `G` from program `P`. -/
  inductive OpDerives {At : Type u} : Set (LPFormula At) → LPFormula At → Prop where
    /-- Focus on a program clause `D ∈ P` to derive an atomic goal `atom a`. -/
    | focus {P : Set (LPFormula At)} {D : LPFormula At} {a : At} :
        D ∈ P → Focus P D a → OpDerives P (.atom a)
    /-- Conjunction introduction (`\textsc{And}`). -/
    | and {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
        OpDerives P G₁ → OpDerives P G₂ → OpDerives P (.and G₁ G₂)
    /-- Left disjunction introduction (`\textsc{Or}`). -/
    | orLeft {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
        OpDerives P G₁ → OpDerives P (.or G₁ G₂)
    /-- Right disjunction introduction (`\textsc{Or}`). -/
    | orRight {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
        OpDerives P G₂ → OpDerives P (.or G₁ G₂)
    /-- Implication introduction (`\textsc{Augment}`). -/
    | imp {P : Set (LPFormula At)} {D G : LPFormula At} :
        OpDerives (insert D P) G → OpDerives P (.imp D G)
    /-- Second-order universal introduction (`\textsc{Generic}`). -/
    | all {P : Set (LPFormula At)} {body : LPFormula At} {a : At} :
        a ∉ LPFormula.atomsSet P → a ∉ body.atoms →
        OpDerives P (body.openAtom a) → OpDerives P (.all body)

  /-- Uniform left-focusing judgment `Focus P D a`: clause `D` yields atom `a` under `P`. -/
  inductive Focus {At : Type u} : Set (LPFormula At) → LPFormula At → At → Prop where
    /-- Atomic match (`\textsc{Fact}`). -/
    | atom {P : Set (LPFormula At)} {a : At} : Focus P (.atom a) a
    /-- Left conjunction projection (`[P]` left). -/
    | andLeft {P : Set (LPFormula At)} {D₁ D₂ : LPFormula At} {a : At} :
        Focus P D₁ a → Focus P (.and D₁ D₂) a
    /-- Right conjunction projection (`[P]` right). -/
    | andRight {P : Set (LPFormula At)} {D₁ D₂ : LPFormula At} {a : At} :
        Focus P D₂ a → Focus P (.and D₁ D₂) a
    /-- Implication elimination / backchaining (`\textsc{Backchain}`). -/
    | imp {P : Set (LPFormula At)} {G D : LPFormula At} {a : At} :
        Focus P D a → OpDerives P G → Focus P (.imp G D) a
    /-- Unrestricted atomic instantiation (`\textsc{Instance}`). -/
    | all {P : Set (LPFormula At)} {body : LPFormula At} {b a : At} :
        Focus P (body.openAtom b) a → Focus P (.all body) a

end

/-- Operational proof-search judgment `P ⊢_O G` directly matching `fig:op-sem`, `def:op-prov`,
and `def:atomic-quant`, consulting the elaborated program `[P]` at atomic goals. -/
inductive SearchDerives {At : Type u} : Set (LPFormula At) → LPFormula At → Prop where
  /-- Atomic fact (`\textsc{Fact}`): `P ⊢_O A` if `A ∈ [P]`. -/
  | fact {P : Set (LPFormula At)} {a : At} :
      Elaboration P (.atom a) → SearchDerives P (.atom a)
  /-- Atomic-head backchaining (`\textsc{Backchain}`): `P ⊢_O A` if `G ⊃ A ∈ [P]` and
  `P ⊢_O G`. -/
  | backchain {P : Set (LPFormula At)} {G : LPFormula At} {a : At} :
      Elaboration P (.imp G (.atom a)) → SearchDerives P G → SearchDerives P (.atom a)
  /-- Conjunction introduction (`\textsc{And}`). -/
  | and {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
      SearchDerives P G₁ → SearchDerives P G₂ → SearchDerives P (.and G₁ G₂)
  /-- Left disjunction introduction (`\textsc{Or}`). -/
  | orLeft {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
      SearchDerives P G₁ → SearchDerives P (.or G₁ G₂)
  /-- Right disjunction introduction (`\textsc{Or}`). -/
  | orRight {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
      SearchDerives P G₂ → SearchDerives P (.or G₁ G₂)
  /-- Implication introduction (`\textsc{Augment}`). -/
  | imp {P : Set (LPFormula At)} {D G : LPFormula At} :
      SearchDerives (insert D P) G → SearchDerives P (.imp D G)
  /-- Second-order universal introduction (`\textsc{Generic}`). -/
  | all {P : Set (LPFormula At)} {body : LPFormula At} {a : At} :
      a ∉ LPFormula.atomsSet P → a ∉ body.atoms →
      SearchDerives P (body.openAtom a) → SearchDerives P (.all body)

theorem OpDerives.focus_of_elaboration {At : Type u} {P : Set (LPFormula At)}
    {D : LPFormula At} {a : At} (hD : Elaboration P D) (hf : Focus P D a) :
    OpDerives P (.atom a) := by
  revert hf
  induction hD with
  | base hmem => exact fun hf ↦ .focus hmem hf
  | andLeft _ ih => exact fun hf ↦ ih (.andLeft hf)
  | andRight _ ih => exact fun hf ↦ ih (.andRight hf)
  | impAndLeft _ ih =>
    intro hf
    cases hf with
    | imp hf₁ hG => exact ih (.imp (.andLeft hf₁) hG)
  | impAndRight _ ih =>
    intro hf
    cases hf with
    | imp hf₂ hG => exact ih (.imp (.andRight hf₂) hG)
  | impImp _ ih =>
    intro hf
    cases hf with
    | imp hfD hGG' =>
      cases hGG' with
      | and hG hG' => exact ih (.imp (.imp hfD hG') hG)
  | all _ _ ih => exact fun hf ↦ ih (.all hf)
  | impAll _ _ ih =>
    intro hf
    cases hf with
    | imp hfBody hG => exact ih (.imp (.all hfBody) hG)

theorem searchDerives_to_opDerives {At : Type u} {P : Set (LPFormula At)} {G : LPFormula At}
    (h : SearchDerives P G) : OpDerives P G := by
  induction h with
  | fact ha => exact OpDerives.focus_of_elaboration ha .atom
  | backchain himp _ ih => exact OpDerives.focus_of_elaboration himp (.imp .atom ih)
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | imp _ ih => exact .imp ih
  | all haP hab _ ih => exact .all haP hab ih

private theorem opDerives_and_focus_to_searchDerives {At : Type u} :
    (∀ {P : Set (LPFormula At)} {G : LPFormula At}, OpDerives P G → SearchDerives P G) ∧
    (∀ {P : Set (LPFormula At)} {D : LPFormula At} {a : At}, Focus P D a →
      (Elaboration P D → SearchDerives P (.atom a)) ∧
      (∀ H : LPFormula At, Elaboration P (.imp H D) → SearchDerives P H →
        SearchDerives P (.atom a))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact @OpDerives.rec At
      (fun P G _ ↦ SearchDerives P G)
      (fun P D a _ ↦
        (Elaboration P D → SearchDerives P (.atom a)) ∧
        (∀ H : LPFormula At, Elaboration P (.imp H D) → SearchDerives P H →
          SearchDerives P (.atom a)))
      (fun hD _ ihf ↦ ihf.1 (.base hD))
      (fun _ _ ih₁ ih₂ ↦ .and ih₁ ih₂)
      (fun _ ih ↦ .orLeft ih)
      (fun _ ih ↦ .orRight ih)
      (fun _ ih ↦ .imp ih)
      (fun haP hab _ ih ↦ .all haP hab ih)
      ⟨fun hE ↦ .fact hE, fun _ hE hH ↦ .backchain hE hH⟩
      (fun _ ih ↦ ⟨fun hE ↦ ih.1 (.andLeft hE), fun H hE hH ↦ ih.2 H (.impAndLeft hE) hH⟩)
      (fun _ ih ↦ ⟨fun hE ↦ ih.1 (.andRight hE), fun H hE hH ↦ ih.2 H (.impAndRight hE) hH⟩)
      (fun _ _ ihD ihG ↦
        ⟨fun hE ↦ ihD.2 _ hE ihG, fun H hE hH ↦ ihD.2 (.and H _) (.impImp hE) (.and hH ihG)⟩)
      (fun {P body b a} _ ih ↦
        ⟨fun hE ↦ ih.1 (.all b hE), fun H hE hH ↦ ih.2 H (.impAll b hE) hH⟩)
      _ _ h
  · exact @Focus.rec At
      (fun P G _ ↦ SearchDerives P G)
      (fun P D a _ ↦
        (Elaboration P D → SearchDerives P (.atom a)) ∧
        (∀ H : LPFormula At, Elaboration P (.imp H D) → SearchDerives P H →
          SearchDerives P (.atom a)))
      (fun hD _ ihf ↦ ihf.1 (.base hD))
      (fun _ _ ih₁ ih₂ ↦ .and ih₁ ih₂)
      (fun _ ih ↦ .orLeft ih)
      (fun _ ih ↦ .orRight ih)
      (fun _ ih ↦ .imp ih)
      (fun haP hab _ ih ↦ .all haP hab ih)
      ⟨fun hE ↦ .fact hE, fun _ hE hH ↦ .backchain hE hH⟩
      (fun _ ih ↦ ⟨fun hE ↦ ih.1 (.andLeft hE), fun H hE hH ↦ ih.2 H (.impAndLeft hE) hH⟩)
      (fun _ ih ↦ ⟨fun hE ↦ ih.1 (.andRight hE), fun H hE hH ↦ ih.2 H (.impAndRight hE) hH⟩)
      (fun _ _ ihD ihG ↦
        ⟨fun hE ↦ ihD.2 _ hE ihG, fun H hE hH ↦ ihD.2 (.and H _) (.impImp hE) (.and hH ihG)⟩)
      (fun {P body b a} _ ih ↦
        ⟨fun hE ↦ ih.1 (.all b hE), fun H hE hH ↦ ih.2 H (.impAll b hE) hH⟩)
      _ _ _ h

theorem opDerives_to_searchDerives {At : Type u} {P : Set (LPFormula At)} {G : LPFormula At}
    (h : OpDerives P G) : SearchDerives P G :=
  opDerives_and_focus_to_searchDerives.1 h

theorem SearchDerives.focus_of_elaboration {At : Type u} {P : Set (LPFormula At)}
    {D : LPFormula At} {a : At} (hD : Elaboration P D) (hf : Focus P D a) :
    SearchDerives P (.atom a) :=
  (opDerives_and_focus_to_searchDerives.2 hf).1 hD

/-- Exact equivalence between the paper's elaboration-based proof-search rules (`SearchDerives`)
and focused uniform proof search (`OpDerives`). -/
theorem searchDerives_iff_opDerives {At : Type u} {P : Set (LPFormula At)} {G : LPFormula At} :
    SearchDerives P G ↔ OpDerives P G :=
  ⟨searchDerives_to_opDerives, opDerives_to_searchDerives⟩

end OperationalSemantics

section BasicRules

variable {At : Type u} {P : Set (LPFormula At)}

theorem OpDerives.atom_iff {a : At} :
    OpDerives P (.atom a) ↔ ∃ D ∈ P, Focus P D a := by
  constructor
  · intro h
    cases h with
    | focus hD hf => exact ⟨_, hD, hf⟩
  · rintro ⟨D, hD, hf⟩
    exact .focus hD hf

theorem OpDerives.and_iff {G₁ G₂ : LPFormula At} :
    OpDerives P (.and G₁ G₂) ↔ OpDerives P G₁ ∧ OpDerives P G₂ := by
  constructor
  · intro h
    cases h with
    | and h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact .and h₁ h₂

theorem OpDerives.or_iff {G₁ G₂ : LPFormula At} :
    OpDerives P (.or G₁ G₂) ↔ OpDerives P G₁ ∨ OpDerives P G₂ := by
  constructor
  · intro h
    cases h with
    | orLeft h₁ => exact Or.inl h₁
    | orRight h₂ => exact Or.inr h₂
  · rintro (h₁ | h₂)
    · exact .orLeft h₁
    · exact .orRight h₂

theorem OpDerives.imp_iff {D G : LPFormula At} :
    OpDerives P (.imp D G) ↔ OpDerives (insert D P) G := by
  constructor
  · intro h
    cases h with
    | imp h₁ => exact h₁
  · exact .imp

theorem OpDerives.all_elim {body : LPFormula At} (h : OpDerives P (.all body)) :
    ∃ a : At, a ∉ LPFormula.atomsSet P ∧ a ∉ body.atoms ∧ OpDerives P (body.openAtom a) := by
  cases h with
  | all haP hab hbody => exact ⟨_, haP, hab, hbody⟩

theorem OpDerives.not_bvar (P : Set (LPFormula At)) (n : ℕ) :
    ¬ OpDerives P (.bvar n) := by
  intro h
  cases h

theorem Focus.not_bvar (P : Set (LPFormula At)) (n : ℕ) (a : At) :
    ¬ Focus P (.bvar n) a := by
  intro h
  cases h

theorem Focus.not_or (P : Set (LPFormula At)) (D₁ D₂ : LPFormula At) (a : At) :
    ¬ Focus P (.or D₁ D₂) a := by
  intro h
  cases h

theorem Focus.atom_eq {b a : At} (h : Focus P (.atom b) a) : b = a := by
  cases h
  rfl

theorem Focus.imp_elim {G D : LPFormula At} {a : At} (h : Focus P (.imp G D) a) :
    Focus P D a ∧ OpDerives P G := by
  cases h with
  | imp hd hg => exact ⟨hd, hg⟩

/-- Admissibility of `\textsc{Fact}` from `[P]`. -/
theorem OpDerives.fact {a : At} (ha : Elaboration P (.atom a)) : OpDerives P (.atom a) :=
  OpDerives.focus_of_elaboration ha .atom

/-- Admissibility of `\textsc{Backchain}` from `[P]`. -/
theorem OpDerives.backchain {G : LPFormula At} {a : At}
    (himp : Elaboration P (.imp G (.atom a))) (hG : OpDerives P G) : OpDerives P (.atom a) :=
  OpDerives.focus_of_elaboration himp (.imp .atom hG)

/-- Admissibility of generalized clause backchaining from `[P]`. -/
theorem OpDerives.backchain_clause {G D : LPFormula At} {a : At}
    (himp : Elaboration P (.imp G D)) (hf : Focus P D a) (hG : OpDerives P G) :
    OpDerives P (.atom a) :=
  OpDerives.focus_of_elaboration himp (.imp hf hG)

theorem SearchDerives.atom_iff {a : At} :
    SearchDerives P (.atom a) ↔
      Elaboration P (.atom a) ∨ ∃ G : LPFormula At, Elaboration P (.imp G (.atom a)) ∧
        SearchDerives P G := by
  constructor
  · intro h
    cases h with
    | fact ha => exact Or.inl ha
    | backchain himp hG => exact Or.inr ⟨_, himp, hG⟩
  · rintro (ha | ⟨G, himp, hG⟩)
    · exact .fact ha
    · exact .backchain himp hG

theorem SearchDerives.and_iff {G₁ G₂ : LPFormula At} :
    SearchDerives P (.and G₁ G₂) ↔ SearchDerives P G₁ ∧ SearchDerives P G₂ := by
  constructor
  · intro h
    cases h with
    | and h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact .and h₁ h₂

theorem SearchDerives.or_iff {G₁ G₂ : LPFormula At} :
    SearchDerives P (.or G₁ G₂) ↔ SearchDerives P G₁ ∨ SearchDerives P G₂ := by
  constructor
  · intro h
    cases h with
    | orLeft h₁ => exact Or.inl h₁
    | orRight h₂ => exact Or.inr h₂
  · rintro (h₁ | h₂)
    · exact .orLeft h₁
    · exact .orRight h₂

theorem SearchDerives.imp_iff {D G : LPFormula At} :
    SearchDerives P (.imp D G) ↔ SearchDerives (insert D P) G := by
  constructor
  · intro h
    cases h with
    | imp h₁ => exact h₁
  · exact .imp

theorem SearchDerives.all_elim {body : LPFormula At} (h : SearchDerives P (.all body)) :
    ∃ a : At, a ∉ LPFormula.atomsSet P ∧ a ∉ body.atoms ∧
      SearchDerives P (body.openAtom a) := by
  cases h with
  | all haP hab hbody => exact ⟨_, haP, hab, hbody⟩

theorem SearchDerives.not_bvar (P : Set (LPFormula At)) (n : ℕ) :
    ¬ SearchDerives P (.bvar n) := by
  intro h
  cases h

end BasicRules

section Examples

/-- Section 2 Example 2 (`ex:rules-as-clauses`, `Rules as clauses`):
`{(A ⊃ B) ⊃ C} ⊢_O C` holds if and only if `{(A ⊃ B) ⊃ C, A} ⊢_O B`. -/
theorem example_atomic_rules_as_clauses {At : Type u} (a b c : At) :
    OpDerives ({LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c)} : Set (LPFormula At))
      (.atom c) ↔
    OpDerives (insert (.atom a)
      ({LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c)} : Set (LPFormula At)))
      (.atom b) := by
  constructor
  · intro h
    rcases OpDerives.atom_iff.mp h with ⟨D, hD, hf⟩
    rw [Set.mem_singleton_iff] at hD
    subst hD
    have ⟨_, hG⟩ := hf.imp_elim
    exact OpDerives.imp_iff.mp hG
  · intro h
    exact OpDerives.focus (Set.mem_singleton _) (.imp .atom (OpDerives.imp h))

/-- `SearchDerives` version of Section 2 Example 2 (`ex:rules-as-clauses`):
`{(A ⊃ B) ⊃ C} ⊢_O C` holds if and only if `{(A ⊃ B) ⊃ C, A} ⊢_O B`. -/
theorem example_atomic_rules_as_clauses_search {At : Type u} (a b c : At) :
    SearchDerives ({LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c)} : Set (LPFormula At))
      (.atom c) ↔
    SearchDerives (insert (.atom a)
      ({LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c)} : Set (LPFormula At)))
      (.atom b) := by
  simp only [searchDerives_iff_opDerives]
  exact example_atomic_rules_as_clauses a b c

end Examples

end Papers.arxiv_2603_13018

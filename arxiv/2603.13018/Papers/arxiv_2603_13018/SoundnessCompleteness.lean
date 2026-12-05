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

public import Papers.arxiv_2603_13018.SandqvistCompleteness
public import Papers.arxiv_2603_13018.GenInitAndCPS

/-!
# Soundness and Completeness: Support is Search

Continuation-passing encoding `encode φ` (`⟦φ⟧`) of intuitionistic propositional formulae as
neutral hereditary Harrop clauses, neutrality (`encode_neutral`, `encode_isNeutral`), the local
soundness and completeness theorem (`thm:snc`) for both `OpDerives` and `SearchDerives` together
with finite-context generalizations, the intuitionistic validity corollary (`cor:validity`), and
Sandqvist's disjunction base example `R`.

## Main declarations

- `Papers.«arxiv-2603.13018».encode`,
  `Papers.«arxiv-2603.13018».encode_var`,
  `Papers.«arxiv-2603.13018».encode_bot`,
  `Papers.«arxiv-2603.13018».encode_imp`,
  `Papers.«arxiv-2603.13018».encode_and`,
  `Papers.«arxiv-2603.13018».encode_or`:
  encoding `IntFormula At → LPFormula At` (`def:encoding`) and definitional rewrite lemmas.
- `Papers.«arxiv-2603.13018».encode_atoms`,
  `Papers.«arxiv-2603.13018».encode_isClosed`,
  `Papers.«arxiv-2603.13018».encode_hasNoOr`,
  `Papers.«arxiv-2603.13018».encode_neutral`,
  `Papers.«arxiv-2603.13018».encode_isNeutral`,
  `Papers.«arxiv-2603.13018».encode_isDefinite`,
  `Papers.«arxiv-2603.13018».encode_isGoal`,
  `Papers.«arxiv-2603.13018».encode_openAtom`,
  `Papers.«arxiv-2603.13018».encode_or_openAtom`,
  `Papers.«arxiv-2603.13018».encode_map`:
  atom occurrences, closure, neutrality (`def:neutral`, `lem:neutral` (ii)), opening, and
  renaming compatibility of `encode`.
- `Papers.«arxiv-2603.13018».support_iff_opDerives`,
  `Papers.«arxiv-2603.13018».support_iff_searchDerives`,
  `Papers.«arxiv-2603.13018».supportsCtx_iff_opDerives_of_finite`,
  `Papers.«arxiv-2603.13018».supportsCtx_iff_searchDerives_of_finite`:
  local soundness and completeness (`thm:snc`) and finite-context extensions for `OpDerives` and
  `SearchDerives`.
- `Papers.«arxiv-2603.13018».intProvable_iff_empty_opDerives`,
  `Papers.«arxiv-2603.13018».intProvable_iff_empty_searchDerives`:
  validity corollary (`cor:validity`) relating empty-context intuitionistic provability and
  empty-program operational proof search.
- `Papers.«arxiv-2603.13018».sandqvistRBase_disjunction_example`,
  `Papers.«arxiv-2603.13018».exists_supports_or_not_left_not_right`:
  Sandqvist's base `R = {⟦A₁ ∨ A₂⟧}` witnessing failure of the disjunction property for local
  base support and proof search, together with a concrete witness on `Base ℕ`.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 1 &
  Section 4: `def:encoding`, `def:neutral`, `lem:neutral`, `thm:snc`, `cor:validity`).
-/

public section

universe u v

namespace Papers.arxiv_2603_13018

section Encoding

variable {At : Type u}

/-- Continuation-passing encoding `⟦φ⟧` of an intuitionistic formula into `LPFormula At`
(`def:encoding`). -/
def encode : IntFormula At → LPFormula At
  | .var p => .atom p
  | .bot => .all (.bvar 0)
  | .imp φ ψ => .imp (encode φ) (encode ψ)
  | .and φ ψ => .and (encode φ) (encode ψ)
  | .or φ ψ =>
      .all (.imp (.and (.imp (encode φ) (.bvar 0)) (.imp (encode ψ) (.bvar 0))) (.bvar 0))

@[simp, grind =] theorem encode_var (p : At) : encode (.var p) = .atom p := by rfl
@[simp, grind =] theorem encode_bot : (encode (.bot : IntFormula At)) = .all (.bvar 0) := by rfl
@[simp, grind =] theorem encode_imp (φ ψ : IntFormula At) :
    encode (.imp φ ψ) = .imp (encode φ) (encode ψ) := by rfl
@[simp, grind =] theorem encode_and (φ ψ : IntFormula At) :
    encode (.and φ ψ) = .and (encode φ) (encode ψ) := by rfl
@[simp, grind =] theorem encode_or (φ ψ : IntFormula At) :
    encode (.or φ ψ) =
      .all (.imp (.and (.imp (encode φ) (.bvar 0)) (.imp (encode ψ) (.bvar 0))) (.bvar 0)) := by
  rfl

/-- Concrete atoms occurring in `encode φ` coincide with `φ.varSet`. -/
@[simp]
theorem encode_atoms (φ : IntFormula At) : (encode φ).atoms = φ.varSet := by
  induction φ with
  | var p => simp
  | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every encoded formula `encode φ` is locally closed. -/
theorem encode_isClosed (φ : IntFormula At) : (encode φ).IsClosed := by
  induction φ with
  | var p => exact LPFormula.isClosed_atom p
  | bot =>
    rw [encode_bot, LPFormula.isClosed_all, LPFormula.isClosedAt_bvar]
    omega
  | imp φ ψ ih₁ ih₂ => exact (LPFormula.isClosed_imp _ _).mpr ⟨ih₁, ih₂⟩
  | and φ ψ ih₁ ih₂ => exact (LPFormula.isClosed_and _ _).mpr ⟨ih₁, ih₂⟩
  | or φ ψ ih₁ ih₂ =>
    rw [encode_or, LPFormula.isClosed_all]
    have h₁ : (encode φ).IsClosedAt 1 := LPFormula.isClosedAt_mono (Nat.zero_le 1) ih₁
    have h₂ : (encode ψ).IsClosedAt 1 := LPFormula.isClosedAt_mono (Nat.zero_le 1) ih₂
    simp [h₁, h₂]

/-- Every encoded formula `encode φ` belongs to the neutral grammar `LPFormula.Neutral`
(`lem:neutral` (ii)). -/
theorem encode_neutral (φ : IntFormula At) : (encode φ).Neutral := by
  induction φ with
  | var p => exact .atom p
  | bot => exact .all (.bvar 0)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .all (.imp (.and (.imp ih₁ (.bvar 0)) (.imp ih₂ (.bvar 0))) (.bvar 0))

/-- Every encoded formula `encode φ` is disjunction-free. -/
theorem encode_hasNoOr (φ : IntFormula At) : (encode φ).HasNoOr :=
  (LPFormula.neutral_iff_hasNoOr _).mp (encode_neutral φ)

/-- Every encoded formula `encode φ` is neutral (both definite and goal, `lem:neutral`). -/
theorem encode_isNeutral (φ : IntFormula At) : (encode φ).IsNeutral :=
  (LPFormula.neutral_iff_isNeutral _).mp (encode_neutral φ)

/-- Every encoded formula `encode φ` is a definite clause (`lem:neutral`). -/
theorem encode_isDefinite (φ : IntFormula At) : (encode φ).IsDefinite :=
  LPFormula.isDefinite_of_isNeutral (encode_isNeutral φ)

/-- Every encoded formula `encode φ` is a goal formula (`lem:neutral`). -/
theorem encode_isGoal (φ : IntFormula At) : (encode φ).IsGoal :=
  LPFormula.isGoal_of_isNeutral (encode_isNeutral φ)

@[simp]
theorem encode_openAtom (φ : IntFormula At) (a : At) :
    (encode φ).openAtom a = encode φ :=
  LPFormula.openAtom_of_isClosed (encode_isClosed φ)

theorem encode_or_openAtom (φ ψ : IntFormula At) (a : At) :
    (LPFormula.imp (.and (.imp (encode φ) (.bvar 0)) (.imp (encode ψ) (.bvar 0)))
        (.bvar 0)).openAtom a =
      .imp (.and (.imp (encode φ) (.atom a)) (.imp (encode ψ) (.atom a))) (.atom a) := by
  simp

@[simp]
theorem encode_map {At' : Type v} (f : At → At') (φ : IntFormula At) :
    (encode φ).map f = encode (φ.map f) := by
  induction φ with
  | var p => simp
  | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

end Encoding

section SupportSoundnessCompleteness

variable {At : Type u}

/-- Soundness and Completeness (`thm:snc`, "Support is Search"): for any base `B` and
intuitionistic propositional formula `φ`, `Supports B φ ↔ OpDerives B.clauses (encode φ)`. -/
theorem support_iff_opDerives [Infinite At] (B : Base At) (φ : IntFormula At) :
    Supports B φ ↔ OpDerives B.clauses (encode φ) := by
  induction φ generalizing B with
  | var p => rw [supports_var, encode_var]
  | bot =>
    rw [supports_bot, encode_bot]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := B.atomsSet_compl_infinite.nonempty
      exact .all ha (by simp) (by simpa using h a)
    · intro h p
      simpa using opDerives_all_elim_any B.atomsSet_compl_infinite h p
  | imp φ ψ ih₁ ih₂ =>
    rw [supports_imp, encode_imp]
    constructor
    · intro h
      apply OpDerives.imp
      let C := B.extend (encode φ) (encode_isClosed φ) (encode_isDefinite φ)
      have hGen : OpDerives C.clauses (encode φ) := by
        rw [Base.extend_clauses]
        exact opDerives_gen_init (encode_isNeutral φ) (encode_isClosed φ)
          (atomsSet_compl_insert B.atomsSet_compl_infinite (encode φ))
      have hCφ : Supports C φ := (ih₁ C).mpr hGen
      have hCψ : OpDerives C.clauses (encode ψ) := (ih₂ C).mp (h C (B.le_extend _ _ _) hCφ)
      simpa [C, Base.extend_clauses] using hCψ
    · intro h C hBC hCφ
      have hDerφ : OpDerives C.clauses (encode φ) := (ih₁ C).mp hCφ
      have hDerImp := OpDerives.imp_iff.mp h
      have hLift : OpDerives (insert (encode φ) C.clauses) (encode ψ) :=
        opDerives_mono_finite (Set.insert_subset_insert hBC) (C.finite.insert _) hDerImp
      exact (ih₂ C).mpr (opDerives_cut_self C.atomsSet_compl_infinite hDerφ hLift)
  | and φ ψ ih₁ ih₂ =>
    rw [supports_and, encode_and, OpDerives.and_iff]
    exact and_congr (ih₁ B) (ih₂ B)
  | or φ ψ ih₁ ih₂ =>
    rw [supports_or, encode_or]
    constructor
    · intro h
      have hBad : (LPFormula.imp (.and (.imp (encode φ) (.bvar 0)) (.imp (encode ψ) (.bvar 0)))
          (.bvar 0)).atoms.Finite :=
        LPFormula.atoms_finite _
      obtain ⟨a, haB, haBody⟩ := (B.atomsSet_compl_infinite.sdiff hBad).nonempty
      refine .all haB haBody ?_
      rw [encode_or_openAtom]
      apply OpDerives.imp
      let D : LPFormula At := .and (.imp (encode φ) (.atom a)) (.imp (encode ψ) (.atom a))
      have hDclosed : D.IsClosed := by simp [D, encode_isClosed]
      have hDdef : D.IsDefinite := by simp [D, encode_isGoal]
      let C := B.extend D hDclosed hDdef
      have hBC : B ≤ C := B.le_extend D hDclosed hDdef
      have hDerC : OpDerives C.clauses (.atom a) := by
        refine h C hBC a ?_ ?_
        · intro C' hC' hC'φ
          have hDmem : D ∈ C'.clauses := hC' (by simp [C])
          exact .focus hDmem (.andLeft (.imp .atom ((ih₁ C').mp hC'φ)))
        · intro C' hC' hC'ψ
          have hDmem : D ∈ C'.clauses := hC' (by simp [C])
          exact .focus hDmem (.andRight (.imp .atom ((ih₂ C').mp hC'ψ)))
      simpa [C, D, Base.extend_clauses] using hDerC
    · intro h C hBC a ha₁ ha₂
      have hInst : OpDerives B.clauses
          (.imp (.and (.imp (encode φ) (.atom a)) (.imp (encode ψ) (.atom a))) (.atom a)) := by
        have h' := opDerives_all_elim_any B.atomsSet_compl_infinite h a
        rwa [encode_or_openAtom] at h'
      let D : LPFormula At := .and (.imp (encode φ) (.atom a)) (.imp (encode ψ) (.atom a))
      have hDerImp : OpDerives C.clauses (.imp D (.atom a)) :=
        opDerives_mono_finite hBC C.finite hInst
      have hCont : OpDerives (insert D C.clauses) (.atom a) := OpDerives.imp_iff.mp hDerImp
      have hBranch : ∀ χ : IntFormula At,
          (∀ B' : Base At, Supports B' χ ↔ OpDerives B'.clauses (encode χ)) →
          (∀ C' : Base At, C ≤ C' → Supports C' χ → OpDerives C'.clauses (.atom a)) →
          OpDerives C.clauses (.imp (encode χ) (.atom a)) := by
        intro χ ihχ haχ
        apply OpDerives.imp
        let Cχ := C.extend (encode χ) (encode_isClosed χ) (encode_isDefinite χ)
        have hGen : OpDerives Cχ.clauses (encode χ) := by
          rw [Base.extend_clauses]
          exact opDerives_gen_init (encode_isNeutral χ) (encode_isClosed χ)
            (atomsSet_compl_insert C.atomsSet_compl_infinite (encode χ))
        have hCχ : Supports Cχ χ := (ihχ Cχ).mpr hGen
        simpa [Cχ, Base.extend_clauses] using haχ Cχ (C.le_extend _ _ _) hCχ
      have hD : OpDerives C.clauses D :=
        OpDerives.and (hBranch φ ih₁ ha₁) (hBranch ψ ih₂ ha₂)
      exact opDerives_cut_self C.atomsSet_compl_infinite hD hCont

/-- Soundness and Completeness (`thm:snc`) phrased via `SearchDerives` (`⊢_O`): for any base `B`
and intuitionistic formula `φ`, `Supports B φ ↔ SearchDerives B.clauses (encode φ)`. -/
theorem support_iff_searchDerives [Infinite At] (B : Base At) (φ : IntFormula At) :
    Supports B φ ↔ SearchDerives B.clauses (encode φ) :=
  (support_iff_opDerives B φ).trans searchDerives_iff_opDerives.symm

/-- Finite-context generalization of `support_iff_opDerives`: for any finite context `Γ`,
`SupportsCtx B Γ φ` holds iff `B.clauses ∪ encode '' Γ ⊢_O encode φ`. -/
theorem supportsCtx_iff_opDerives_of_finite [Infinite At] (B : Base At)
    {Γ : Set (IntFormula At)} (hΓ : Γ.Finite) (φ : IntFormula At) :
    SupportsCtx B Γ φ ↔ OpDerives (B.clauses ∪ encode '' Γ) (encode φ) := by
  constructor
  · intro h
    let C : Base At :=
      { clauses := B.clauses ∪ encode '' Γ
        finite := B.finite.union (hΓ.image encode)
        closed := fun D hD ↦ by
          rcases hD with hDB | ⟨ψ, _, rfl⟩
          · exact B.closed D hDB
          · exact encode_isClosed ψ
        definite := fun D hD ↦ by
          rcases hD with hDB | ⟨ψ, _, rfl⟩
          · exact B.definite D hDB
          · exact encode_isDefinite ψ }
    have hBC : B ≤ C := Set.subset_union_left
    have hCΓ : ∀ ψ ∈ Γ, Supports C ψ := by
      intro ψ hψ
      exact (support_iff_opDerives C ψ).mpr (opDerives_gen_init_mem (Or.inr ⟨ψ, hψ, rfl⟩)
        (encode_isNeutral ψ) (encode_isClosed ψ) C.atomsSet_compl_infinite)
    exact (support_iff_opDerives C φ).mp (supportsCtx_iff.mp h C hBC hCΓ)
  · intro h
    rw [supportsCtx_iff]
    intro C hBC hCΓ
    rw [support_iff_opDerives]
    have hDer : OpDerives (C.clauses ∪ encode '' Γ) (encode φ) :=
      opDerives_mono_finite (Set.union_subset_union_left _ hBC) (C.finite.union (hΓ.image encode)) h
    have hCψ : ∀ ψ ∈ Γ, OpDerives C.clauses (encode ψ) :=
      fun ψ hψ ↦ (support_iff_opDerives C ψ).mp (hCΓ ψ hψ)
    clear h hCΓ hBC B
    induction Γ, hΓ using Set.Finite.induction_on with
    | empty => simpa using hDer
    | @insert ψ Δ _ hΔ ih =>
      have hIns : OpDerives (insert (encode ψ) (C.clauses ∪ encode '' Δ)) (encode φ) := by
        simpa [Set.image_insert_eq, Set.union_insert] using hDer
      have hCut := opDerives_cut_finite C.finite (C.finite.union (hΔ.image encode))
        (hCψ ψ (Set.mem_insert ψ Δ)) hIns
      have hUnion : C.clauses ∪ (C.clauses ∪ encode '' Δ) = C.clauses ∪ encode '' Δ := by
        rw [← Set.union_assoc, Set.union_self]
      rw [hUnion] at hCut
      exact ih hCut (fun χ hχ ↦ hCψ χ (Set.mem_insert_of_mem ψ hχ))

/-- Finite-context generalization of `support_iff_searchDerives`: for any finite context `Γ`,
`SupportsCtx B Γ φ` holds iff `SearchDerives (B.clauses ∪ encode '' Γ) (encode φ)`. -/
theorem supportsCtx_iff_searchDerives_of_finite [Infinite At] (B : Base At)
    {Γ : Set (IntFormula At)} (hΓ : Γ.Finite) (φ : IntFormula At) :
    SupportsCtx B Γ φ ↔ SearchDerives (B.clauses ∪ encode '' Γ) (encode φ) :=
  (supportsCtx_iff_opDerives_of_finite B hΓ φ).trans searchDerives_iff_opDerives.symm

/-- Intuitionistic validity characterization (`cor:validity`): a formula `φ` is intuitionistically
provable from the empty context iff `∅ ⊢_O ⟦φ⟧` under `OpDerives`. -/
theorem intProvable_iff_empty_opDerives [Infinite At] (φ : IntFormula At) :
    IntProvable (∅ : Set (IntFormula At)) φ ↔ OpDerives (∅ : Set (LPFormula At)) (encode φ) := by
  have hGlobal : (∀ B : Base At, Supports B φ) ↔ Supports (⊥ : Base At) φ :=
    ⟨fun h ↦ h ⊥, fun h B ↦ supports_mono bot_le h⟩
  rw [sandqvist_soundness_completeness φ, hGlobal, support_iff_opDerives, Base.bot_clauses]

/-- Intuitionistic validity characterization (`cor:validity`) phrased via `SearchDerives`:
a formula `φ` is intuitionistically provable from the empty context iff `∅ ⊢_O ⟦φ⟧`. -/
theorem intProvable_iff_empty_searchDerives [Infinite At] (φ : IntFormula At) :
    IntProvable (∅ : Set (IntFormula At)) φ ↔
      SearchDerives (∅ : Set (LPFormula At)) (encode φ) :=
  (intProvable_iff_empty_opDerives φ).trans searchDerives_iff_opDerives.symm

private def consEnv (P : Prop) (env : ℕ → Prop) : ℕ → Prop
  | 0 => P
  | n + 1 => env n

private def evalLP (v : At → Prop) : (ℕ → Prop) → LPFormula At → Prop
  | _, .atom a => v a
  | env, .bvar n => env n
  | env, .imp φ ψ => evalLP v env φ → evalLP v env ψ
  | env, .and φ ψ => evalLP v env φ ∧ evalLP v env ψ
  | env, .or φ ψ => evalLP v env φ ∨ evalLP v env ψ
  | env, .all body => ∀ P : Prop, evalLP v (consEnv P env) body

private theorem evalLP_env_congr {v : At → Prop} {φ : LPFormula At} :
    ∀ {k : ℕ} {env₁ env₂ : ℕ → Prop},
      φ.IsClosedAt k → (∀ n < k, env₁ n = env₂ n) → (evalLP v env₁ φ ↔ evalLP v env₂ φ) := by
  induction φ with
  | atom _ => intro _ _ _ _ _; exact Iff.rfl
  | bvar n =>
    intro k env₁ env₂ hcl heq
    exact Iff.of_eq (heq n hcl)
  | imp _ _ ih₁ ih₂ =>
    intro k env₁ env₂ hcl heq
    exact imp_congr (ih₁ hcl.1 heq) (ih₂ hcl.2 heq)
  | and _ _ ih₁ ih₂ =>
    intro k env₁ env₂ hcl heq
    exact and_congr (ih₁ hcl.1 heq) (ih₂ hcl.2 heq)
  | or _ _ ih₁ ih₂ =>
    intro k env₁ env₂ hcl heq
    exact or_congr (ih₁ hcl.1 heq) (ih₂ hcl.2 heq)
  | all _ ih =>
    intro k env₁ env₂ hcl heq
    refine forall_congr' fun P ↦ ih hcl fun n hn ↦ ?_
    cases n with
    | zero => rfl
    | succ m => exact heq m (Nat.lt_of_succ_lt_succ hn)

private theorem evalLP_openBVar_atom {v : At → Prop} {φ : LPFormula At} :
    ∀ {k : ℕ} {env : ℕ → Prop} {a : At},
      evalLP v env (φ.openBVar k (.atom a)) ↔ evalLP v (Function.update env k (v a)) φ := by
  classical
  induction φ with
  | atom _ => intro _ _ _; exact Iff.rfl
  | bvar n =>
    intro k env a
    by_cases h : n = k
    · subst h; simp [evalLP]
    · simp [evalLP, h]
  | imp _ _ ih₁ ih₂ => intro _ _ _; exact imp_congr ih₁ ih₂
  | and _ _ ih₁ ih₂ => intro _ _ _; exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => intro _ _ _; exact or_congr ih₁ ih₂
  | all body ih =>
    intro k env a
    refine forall_congr' fun P ↦ (ih (k := k + 1) (env := consEnv P env) (a := a)).trans ?_
    have hEq : Function.update (consEnv P env) (k + 1) (v a) =
        consEnv P (Function.update env k (v a)) := by
      funext n
      cases n with
      | zero => simp [consEnv]
      | succ m => by_cases h : m = k <;> simp [consEnv, h]
    rw [hEq]

private theorem evalLP_openAtom_of_isClosed {v : At → Prop} {body : LPFormula At}
    (hcl : (LPFormula.all body).IsClosed) (env : ℕ → Prop) (a : At) :
    evalLP v env (body.openAtom a) ↔ evalLP v (consEnv (v a) env) body := by
  classical
  rw [LPFormula.openAtom_def, evalLP_openBVar_atom]
  refine evalLP_env_congr hcl fun n hn ↦ ?_
  have hn0 : n = 0 := by omega
  subst hn0
  simp [consEnv]

private theorem evalLP_val_congr {v₁ v₂ : At → Prop} {φ : LPFormula At}
    (hv : ∀ b ∈ φ.atoms, v₁ b ↔ v₂ b) :
    ∀ {env : ℕ → Prop}, evalLP v₁ env φ ↔ evalLP v₂ env φ := by
  induction φ with
  | atom b => intro _; exact hv b rfl
  | bvar _ => intro _; exact Iff.rfl
  | imp _ _ ih₁ ih₂ =>
    intro _
    exact imp_congr (ih₁ fun b hb ↦ hv b (Or.inl hb)) (ih₂ fun b hb ↦ hv b (Or.inr hb))
  | and _ _ ih₁ ih₂ =>
    intro _
    exact and_congr (ih₁ fun b hb ↦ hv b (Or.inl hb)) (ih₂ fun b hb ↦ hv b (Or.inr hb))
  | or _ _ ih₁ ih₂ =>
    intro _
    exact or_congr (ih₁ fun b hb ↦ hv b (Or.inl hb)) (ih₂ fun b hb ↦ hv b (Or.inr hb))
  | all _ ih =>
    intro _
    exact forall_congr' fun _ ↦ ih hv

private theorem evalLP_of_opDerives {P : Set (LPFormula At)} {G : LPFormula At}
    (hder : OpDerives P G) (hG : G.IsClosed) (hPcl : ∀ D ∈ P, D.IsClosed)
    (v : At → Prop) (hPv : ∀ D ∈ P, evalLP v (fun _ ↦ False) D) :
    evalLP v (fun _ ↦ False) G := by
  classical
  refine @OpDerives.rec At
    (fun P G _ ↦ G.IsClosed → (∀ D ∈ P, D.IsClosed) →
      ∀ v : At → Prop, (∀ D ∈ P, evalLP v (fun _ ↦ False) D) → evalLP v (fun _ ↦ False) G)
    (fun P D a _ ↦ D.IsClosed → (∀ E ∈ P, E.IsClosed) →
      ∀ v : At → Prop, (∀ E ∈ P, evalLP v (fun _ ↦ False) E) →
        evalLP v (fun _ ↦ False) D → v a)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P G hder hG hPcl v hPv
  · intro _ D _ hD _ ih _ hPcl v hPv
    exact ih (hPcl D hD) hPcl v hPv (hPv D hD)
  · intro _ _ _ _ _ ih₁ ih₂ hG hPcl v hPv
    exact ⟨ih₁ hG.1 hPcl v hPv, ih₂ hG.2 hPcl v hPv⟩
  · intro _ _ _ _ ih hG hPcl v hPv
    exact Or.inl (ih hG.1 hPcl v hPv)
  · intro _ _ _ _ ih hG hPcl v hPv
    exact Or.inr (ih hG.2 hPcl v hPv)
  · intro _ _ _ _ ih hG hPcl v hPv hD
    exact ih hG.2 (Set.forall_mem_insert.mpr ⟨hG.1, hPcl⟩) v
      (Set.forall_mem_insert.mpr ⟨hD, hPv⟩)
  · intro P' body a haP hab _ ih hG hPcl v hPv Q
    let v' : At → Prop := Function.update v a Q
    have hPv' : ∀ D ∈ P', evalLP v' (fun _ ↦ False) D := by
      intro D hD
      refine (evalLP_val_congr fun b hb ↦ ?_).mpr (hPv D hD)
      have hba : b ≠ a := fun h ↦ haP ⟨D, hD, h ▸ hb⟩
      simp [v', hba]
    have hOpen := ih (LPFormula.openAtom_isClosed hG) hPcl v' hPv'
    have hCons := (evalLP_openAtom_of_isClosed hG (fun _ ↦ False) a).mp hOpen
    simp only [v', Function.update_self] at hCons
    refine (evalLP_val_congr fun b hb ↦ ?_).mp hCons
    have hba : b ≠ a := fun h ↦ hab (h ▸ hb)
    simp [hba]
  · intro _ _ _ _ _ _ hD; exact hD
  · intro _ _ _ _ _ ih hD hPcl v hPv hDv; exact ih hD.1 hPcl v hPv hDv.1
  · intro _ _ _ _ _ ih hD hPcl v hPv hDv; exact ih hD.2 hPcl v hPv hDv.2
  · intro _ _ _ _ _ _ ihD ihG hD hPcl v hPv hDv
    exact ihD hD.2 hPcl v hPv (hDv (ihG hD.1 hPcl v hPv))
  · intro _ body b _ _ ih hD hPcl v hPv hDv
    have hOpen := (evalLP_openAtom_of_isClosed hD (fun _ ↦ False) b).mpr (hDv (v b))
    exact ih (LPFormula.openAtom_isClosed hD) hPcl v hPv hOpen

/-- Sandqvist's disjunction base example (`support-is-search.tex`, Section 1 & Section 4):
for distinct atoms `a₁ ≠ a₂`, the base `R = {encode (a₁ ∨ a₂)}` is non-empty, supports `a₁ ∨ a₂`,
and derives `encode (a₁ ∨ a₂)` under both `OpDerives` and `SearchDerives`, yet neither supports
nor derives `a₁` or `a₂`. -/
theorem sandqvistRBase_disjunction_example [Infinite At] {a₁ a₂ : At} (hne : a₁ ≠ a₂) :
    let R : Base At :=
      Base.ofFinset {encode (.or (.var a₁) (.var a₂))}
        (fun E hE ↦ by
          simp only [Finset.mem_singleton] at hE
          subst hE
          exact encode_isClosed _)
        (fun E hE ↦ by
          simp only [Finset.mem_singleton] at hE
          subst hE
          exact encode_isDefinite _)
    R ≠ ⊥ ∧
      Supports R (.or (.var a₁) (.var a₂)) ∧
      OpDerives R.clauses (encode (.or (.var a₁) (.var a₂))) ∧
      SearchDerives R.clauses (encode (.or (.var a₁) (.var a₂))) ∧
      ¬ Supports R (.var a₁) ∧ ¬ Supports R (.var a₂) ∧
      ¬ SearchDerives R.clauses (.atom a₁) ∧ ¬ SearchDerives R.clauses (.atom a₂) := by
  intro R
  have hDmem : encode (.or (.var a₁) (.var a₂)) ∈ R.clauses := by simp [R]
  have hNe : R ≠ ⊥ := by
    intro hBot
    have h := hDmem
    rw [hBot, Base.bot_clauses] at h
    exact h
  have hOp : OpDerives R.clauses (encode (.or (.var a₁) (.var a₂))) :=
    opDerives_gen_init_mem hDmem (encode_isNeutral _) (encode_isClosed _) R.atomsSet_compl_infinite
  have hSearch : SearchDerives R.clauses (encode (.or (.var a₁) (.var a₂))) :=
    opDerives_to_searchDerives hOp
  have hSup : Supports R (.or (.var a₁) (.var a₂)) := (support_iff_opDerives R _).mpr hOp
  have hNot₁ : ¬ Supports R (.var a₁) := by
    intro h₁
    have hEval := evalLP_of_opDerives ((supports_var R a₁).mp h₁) (LPFormula.isClosed_atom a₁)
      R.closed (fun x ↦ x = a₂) (fun E hE ↦ by
        simp only [R, Base.ofFinset_clauses, Finset.coe_singleton, Set.mem_singleton_iff] at hE
        subst hE
        rintro P ⟨_, h₂⟩
        exact h₂ rfl)
    exact hne hEval
  have hNot₂ : ¬ Supports R (.var a₂) := by
    intro h₂
    have hEval := evalLP_of_opDerives ((supports_var R a₂).mp h₂) (LPFormula.isClosed_atom a₂)
      R.closed (fun x ↦ x = a₁) (fun E hE ↦ by
        simp only [R, Base.ofFinset_clauses, Finset.coe_singleton, Set.mem_singleton_iff] at hE
        subst hE
        rintro P ⟨h₁, _⟩
        exact h₁ rfl)
    exact hne.symm hEval
  have hNotSearch₁ : ¬ SearchDerives R.clauses (.atom a₁) :=
    fun h ↦ hNot₁ ((supports_var R a₁).mpr (searchDerives_to_opDerives h))
  have hNotSearch₂ : ¬ SearchDerives R.clauses (.atom a₂) :=
    fun h ↦ hNot₂ ((supports_var R a₂).mpr (searchDerives_to_opDerives h))
  exact ⟨hNe, hSup, hOp, hSearch, hNot₁, hNot₂, hNotSearch₁, hNotSearch₂⟩

/-- Concrete zero-hypothesis witness on `Base ℕ` for Sandqvist's disjunction base example:
there exists a non-empty base `B : Base ℕ` supporting `0 ∨ 1` (and deriving `encode (0 ∨ 1)`)
while supporting neither `0` nor `1`. -/
theorem exists_supports_or_not_left_not_right :
    ∃ B : Base ℕ, B ≠ ⊥ ∧
      Supports B (.or (.var 0) (.var 1)) ∧
      OpDerives B.clauses (encode (.or (.var 0) (.var 1))) ∧
      ¬ Supports B (.var 0) ∧ ¬ Supports B (.var 1) := by
  obtain ⟨hNe, hSup, hOp, _, hNot0, hNot1, _, _⟩ :=
    sandqvistRBase_disjunction_example (a₁ := (0 : ℕ)) (a₂ := 1) Nat.zero_ne_one
  exact ⟨_, hNe, hSup, hOp, hNot0, hNot1⟩

end SupportSoundnessCompleteness

end Papers.arxiv_2603_13018

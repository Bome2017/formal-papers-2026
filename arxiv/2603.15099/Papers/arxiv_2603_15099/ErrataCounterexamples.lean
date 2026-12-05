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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2603_15099.Normalization

/-!
# Counterexamples for Compiled-Source Statement Discrepancies

Formalizes machine-checked counterexamples for the five compiled-source statement discrepancies
documented in `README.md#formalization-notes` for Jan Laštovička, *Completeness of Relational
Algebra via Cylindric Algebra* (`arXiv:2603.15099v1`). Every counterexample is constructed over a
finite relation signature, a finite linearly ordered variable universe `X` satisfying
`3 * δ(r) ≤ |X|`, a valid `DBScheme`, and finite non-empty databases over `ℕ`:

1. **Unguarded Rule 8 of `expr(φ)` (`text.tex:303`, `lem:norm_form` at `text.tex:307–309`)**:
   `errata_counterexample_expr_rule8` shows that `(∃x₀)(r(x₀, x₁) ∧ (x₀ ≈ x₁))` is normalized,
   yet `ρ_{x₁ ← x₀}(r)` is not well-formed (`x₁ ∈ S(r)`) and even the raw piecewise tuple-renaming
   map (`text.tex:198–202`) yields a non-empty relation on `M = {0, 1}`, `r^M = {(0, 1)}` where
   `‖φ‖_M = ∅`.
2. **Missing scheme guard `FV(φ) ⊆ S(E)` in `thm:dom_idep` (`text.tex:273–276, 402–407`)**:
   `errata_counterexample_dom_indep` shows that `DEE` (`S(DEE) = ∅`) is semantically equivalent to
   `x₀ ≈ x₀` (`FV = {x₀}`), whereas `x₀ ≈ x₀` fails domain independence between finite databases
   `M₁` (`dom = {0}`) and `M₂` (`dom = {0, 1}`) with empty relations.
3. **Normalized-form and `FV` invariants of `gen(φ)` (`text.tex:647, 650, 656, 661, 665`)**:
   `errata_counterexample_gen` shows both that `r(x₀, x₀)` is allowed yet not normalized under
   `gen(r(x₁, …, xₙ)) = r(x₁, …, xₙ)`, and that on `φ = (x₀ ≈ x₁) ∧ 1` (`gen₀(φ) = ∅`), the
   unrestricted minimal representation `{⟨x₀, x₁⟩}` produces `(1 ∧ 1) ∧ (x₀ ≈ x₁)` with
   `FV = {x₀, x₁} ≠ gen₀(φ)` and failing `Formula.IsNormalized`.
4. **Top-level negated allowed sentences in `norm` (`text.tex:786–806, 1073–1078`)**:
   `errata_counterexample_norm_neg_sentence` shows that the negative sentence `¬(∃x₀) r(x₀)` is
   allowed, whereas any un-wrapped top-level complement `¬β` fails `Formula.IsNormalized`.
5. **Quantifier safety in polarity preservation and `lem:eq_coeq_norm`, `lem:norm_eq_wedge`,
   `lem:norm1` (`text.tex:849, 852–854, 881–898`)**:
   `errata_counterexample_norm_quantifier_safe` constructs a normalized guide `ψ = s(x₀, x₁, x₂)`
   and non-quantifier-safe conjunction `φ = t(x₀, x₁, x₂) ∧ ¬(∃x₃)¬(x₀ ≈ x₁)` (`FV(φ) = FV(ψ)`)
   on `M = {0, 1}` simultaneously refuting polarity preservation (`text.tex:849`),
   `eq(φ) ⊆ eq(norm(φ, ψ))` (`lem:eq_coeq_norm`), `‖norm(φ₁ ∧ φ₂, ψ)‖ ⊆ ‖φ₁ ≈_∧ φ₂‖`
   (`lem:norm_eq_wedge`), and `‖norm(φ, ψ)‖ ⊆ ‖gen(φ)‖` (`lem:norm1`) without `IsQuantifierSafe`.
-/

public section

namespace Papers.arxiv_2603_15099

/-! ### Shared finite signatures and database schemes (`X = Fin 6`) -/

/-- Single unary relation arity `δ(()) = 1`. -/
abbrev errataUnaryArity : Unit → ℕ := fun _ ↦ 1

/-- Standing variable-supply bound `3 * δ(r) ≤ |Fin 6|` for `errataUnaryArity`. -/
theorem errataUnaryArity_card_le (r : Unit) :
    3 * errataUnaryArity r ≤ Fintype.card (Fin 6) := by cases r; decide

/-- Valid unary database scheme `F = {r(x₀)}` over `X = Fin 6`. -/
def errataUnaryScheme : DBScheme Unit errataUnaryArity (Fin 6) where
  vars _ := ⟨![0], fun i j _ ↦ Subsingleton.elim i j⟩

@[simp] theorem errataUnaryScheme_vars (r : Unit) :
    (errataUnaryScheme.vars r : Fin 1 → Fin 6) = ![0] := by rfl

/-- Single binary relation arity `δ(()) = 2`. -/
abbrev errataBinaryArity : Unit → ℕ := fun _ ↦ 2

/-- Standing variable-supply bound `3 * δ(r) ≤ |Fin 6|` for `errataBinaryArity`. -/
theorem errataBinaryArity_card_le (r : Unit) :
    3 * errataBinaryArity r ≤ Fintype.card (Fin 6) := by cases r; decide

private theorem vec01_injective : Function.Injective (![0, 1] : Fin 2 → Fin 6) := fun i j hij ↦ by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => simp at hij

/-- Valid binary database scheme `F = {r(x₀, x₁)}` over `X = Fin 6`. -/
def errataBinaryScheme : DBScheme Unit errataBinaryArity (Fin 6) where
  vars _ := ⟨![0, 1], vec01_injective⟩

@[simp] theorem errataBinaryScheme_vars (r : Unit) :
    (errataBinaryScheme.vars r : Fin 2 → Fin 6) = ![0, 1] := by rfl

/-! ### 1. Unguarded Rule 8 of `expr(φ)` in Lemma `lem:norm_form` (`text.tex:303, 307–309`) -/

/-- Compiled-source translation `expr(φ)` (`text.tex:295–305`) with unguarded Rule 8
`expr((∃x)(φ₁ ∧ (x ≈ y))) = ρ_{y ← x}(expr(φ₁))` (`text.tex:303`). -/
def paperRawExpr {R : Type*} {δ : R → ℕ} {X : Type*} [DecidableEq X]
    (sch : DBScheme R δ X) : Formula R δ X → RelExpr sch
  | .verum => .dee
  | .rel r _ => .rel r
  | .and φ₁ (.eq x y) =>
    let E₁ := paperRawExpr sch φ₁
    if y ∈ φ₁.fv then .selectEq x y E₁
    else .selectEq x y (.join E₁ (.rename x y (.proj {x} E₁)))
  | .and φ₁ (.not φ₂) => .diff (paperRawExpr sch φ₁) (paperRawExpr sch φ₂)
  | .or φ₁ φ₂ => .union (paperRawExpr sch φ₁) (paperRawExpr sch φ₂)
  | .and φ₁ φ₂ => .join (paperRawExpr sch φ₁) (paperRawExpr sch φ₂)
  | .exists_ x (.and φ₁ (.eq x' y)) =>
    if x' = x then .rename x y (paperRawExpr sch φ₁)
    else .proj ((Formula.and φ₁ (.eq x' y)).fv.erase x) (paperRawExpr sch (.and φ₁ (.eq x' y)))
  | .exists_ x φ₁ => .proj (φ₁.fv.erase x) (paperRawExpr sch φ₁)
  | .eq _ _ | .not _ => .dee

/-- Raw piecewise tuple renaming `ρ_{y ← x}(t)` (`text.tex:198–202`) omitting `y ∉ S`. -/
def paperRawTupleRename {X M : Type*} [DecidableEq X] {S : Finset X} (x y : X) (hx : x ∈ S)
    (t : S → M) : ((S.erase x) ∪ {y} : Finset X) → M := fun z ↦
  if hzy : z.1 = y then t ⟨x, hx⟩
  else t ⟨z.1, Finset.mem_of_mem_erase
    (Or.resolve_right (Finset.mem_union.mp z.2) (by simpa using hzy))⟩

/-- Raw relation renaming `ρ_{y ← x}(T)` (`text.tex:194–202`) omitting `y ∉ S`. -/
def paperRawRelRename {X M : Type*} [DecidableEq X] {S : Finset X} (x y : X) (hx : x ∈ S)
    (T : Set (S → M)) : Set (((S.erase x) ∪ {y} : Finset X) → M) :=
  {t' | ∃ t ∈ T, paperRawTupleRename x y hx t = t'}

@[simp] theorem mem_paperRawRelRename {X M : Type*} [DecidableEq X] {S : Finset X}
    {x y : X} {hx : x ∈ S} {T : Set (S → M)} {t' : ((S.erase x) ∪ {y} : Finset X) → M} :
    t' ∈ paperRawRelRename x y hx T ↔ ∃ t ∈ T, paperRawTupleRename x y hx t = t' := by rfl

/-- Normalized formula `φ₁ = (∃x₀)(r(x₀, x₁) ∧ (x₀ ≈ x₁))` over `errataBinaryScheme`. -/
def errataExprFormula : Formula Unit errataBinaryArity (Fin 6) :=
  .exists_ 0 (.and (.rel () ![0, 1]) (.eq 0 1))

/-- Definitional expansion of `errataExprFormula`. -/
theorem errataExprFormula_def :
    errataExprFormula = .exists_ 0 (.and (.rel () ![0, 1]) (.eq 0 1)) := by rfl

/-- Finite non-empty database `M` with domain `{0, 1} ⊆ ℕ` and `r^M = {⟨0, 1⟩}`. -/
def errataExprDB : Database Unit errataBinaryArity ℕ where
  dom := {0, 1}
  dom_nonempty := ⟨0, by simp⟩
  interp _ := {![0, 1]}
  interp_dom := by
    rintro _ t ht i; rw [Set.mem_singleton_iff.mp ht]
    match i with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp

/-- Membership of `x₀ = 0` in `S(r) = {0, 1}` for `errataBinaryScheme`. -/
theorem mem_zero_errataBinaryRelScheme :
    (0 : Fin 6) ∈ (RelExpr.rel (sch := errataBinaryScheme) ()).scheme := by
  simp only [RelExpr.scheme_rel, errataBinaryScheme_vars, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨0, rfl⟩

/-- `errataExprFormula` is a normalized formula over `errataBinaryScheme`. -/
theorem errataExprFormula_isNormalized :
    Formula.IsNormalized errataBinaryScheme errataExprFormula := by
  refine .exists_ 0 (.and_eq ?_ ?_)
  · exact errataBinaryScheme_vars () ▸ Formula.IsNormalized.rel (sch := errataBinaryScheme) ()
  · simp only [Formula.fv_rel, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩

/-- Unguarded Rule 8 translates `errataExprFormula` to `.rename 0 1 (.rel ())`. -/
@[simp] theorem paperRawExpr_errataExprFormula :
    paperRawExpr errataBinaryScheme errataExprFormula = .rename 0 1 (.rel ()) := by rfl

/-- The unguarded Rule 8 expression `.rename 0 1 (.rel ())` is not well-formed (`1 ∈ S(r)`). -/
theorem not_isWellFormed_rename_errataBinaryRel :
    ¬ (RelExpr.rename (0 : Fin 6) 1 (.rel () : RelExpr errataBinaryScheme)).IsWellFormed := by
  rw [RelExpr.isWellFormed_rename_iff]
  exact fun ⟨_, _, hnot⟩ ↦ hnot (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)

/-- In `errataExprDB`, `‖(∃x₀)(r(x₀, x₁) ∧ (x₀ ≈ x₁))‖_M = ∅`. -/
theorem eval_errataExprFormula_eq_empty :
    Formula.eval errataExprDB.toStructure errataExprFormula = ∅ := by
  ext v
  simp only [errataExprFormula, Formula.eval_exists_, Formula.eval_and, Formula.eval_rel,
    Formula.eval_eq, mem_cylOp, Set.mem_inter_iff, mem_diagSet, Set.mem_empty_iff_false,
    iff_false, not_exists]
  rintro u ⟨⟨htu, hu01⟩, _⟩
  have ht : (fun i : Fin 2 ↦ (u (![0, 1] i)).1) = ![0, 1] := by
    rw [Set.mem_ofPred_eq, Database.mem_toStructure_interp] at htu; simpa [errataExprDB] using htu
  have h0 : (u 0).1 = 0 := by simpa using congrFun ht 0
  have h1 : (u 1).1 = 1 := by simpa using congrFun ht 1
  have heq : (u 0).1 = (u 1).1 := congrArg Subtype.val hu01
  omega

/-- Applying the raw piecewise tuple-renaming map `ρ_{x₁ ← x₀}` (`text.tex:198–202`) to `‖r‖_M` in
`errataExprDB` produces a non-empty relation whose `ε`-embedding differs from `‖φ₁‖_M = ∅`. -/
theorem paperRawRelRename_errataExprDB_nonempty :
    (paperRawRelRename (0 : Fin 6) 1 mem_zero_errataBinaryRelScheme
      (RelExpr.eval errataExprDB.toStructure (.rel () : RelExpr errataBinaryScheme))).Nonempty ∧
    imliEmbed (paperRawRelRename (0 : Fin 6) 1 mem_zero_errataBinaryRelScheme
      (RelExpr.eval errataExprDB.toStructure (.rel () : RelExpr errataBinaryScheme))) ≠
      Formula.eval errataExprDB.toStructure errataExprFormula := by
  let t₀ : (RelExpr.rel (sch := errataBinaryScheme) ()).scheme → errataExprDB.dom :=
    fun z ↦ if z.1 = 0 then ⟨0, by simp [errataExprDB]⟩ else ⟨1, by simp [errataExprDB]⟩
  have ht₀ : t₀ ∈
      RelExpr.eval errataExprDB.toStructure (.rel () : RelExpr errataBinaryScheme) := by
    simp only [RelExpr.eval_rel, Database.mem_toStructure_interp, errataExprDB,
      Set.mem_singleton_iff]
    ext i; match i with | ⟨0, _⟩ => simp [t₀] | ⟨1, _⟩ => simp [t₀]
  refine ⟨⟨paperRawTupleRename 0 1 mem_zero_errataBinaryRelScheme t₀, t₀, ht₀, rfl⟩, fun hEq ↦ ?_⟩
  let v₀ : Valuation (Fin 6) errataExprDB.dom := fun _ ↦ ⟨0, by simp [errataExprDB]⟩
  have hv₀ : v₀ ∈ imliEmbed (paperRawRelRename (0 : Fin 6) 1 mem_zero_errataBinaryRelScheme
      (RelExpr.eval errataExprDB.toStructure (.rel () : RelExpr errataBinaryScheme))) := by
    refine mem_imliEmbed.mpr ⟨t₀, ht₀, ?_⟩
    ext ⟨z, hz⟩
    have hz1 : z = 1 := by
      rcases Finset.mem_union.mp hz with hmem | hmem
      · rcases Finset.mem_erase.mp hmem with ⟨hz0, hzS⟩
        rcases Finset.mem_image.mp hzS with ⟨i, _, rfl⟩
        match i with | ⟨0, _⟩ => exact (hz0 rfl).elim | ⟨1, _⟩ => rfl
      · exact Finset.mem_singleton.mp hmem
    subst hz1; simp [paperRawTupleRename, t₀, v₀]
  rw [hEq, eval_errataExprFormula_eq_empty] at hv₀; exact hv₀

/-- Counterexample 1 (`text.tex:303, 307–309`): `errataExprFormula` is normalized over
`errataBinaryScheme`, yet unguarded Rule 8 (`paperRawExpr`) produces an ill-formed expression
and its raw tuple-renaming relation is non-empty on `errataExprDB` where `‖φ₁‖_M = ∅`. -/
theorem errata_counterexample_expr_rule8 :
    Formula.IsNormalized errataBinaryScheme errataExprFormula ∧
    ¬ (paperRawExpr errataBinaryScheme errataExprFormula).IsWellFormed ∧
    Formula.eval errataExprDB.toStructure errataExprFormula = ∅ ∧
    (paperRawRelRename (0 : Fin 6) 1 mem_zero_errataBinaryRelScheme
      (RelExpr.eval errataExprDB.toStructure (.rel () : RelExpr errataBinaryScheme))).Nonempty :=
  ⟨errataExprFormula_isNormalized,
    paperRawExpr_errataExprFormula ▸ not_isWellFormed_rename_errataBinaryRel,
    eval_errataExprFormula_eq_empty, paperRawRelRename_errataExprDB_nonempty.1⟩

/-! ### 2. Missing scheme guard `FV(φ) ⊆ S(E)` in Theorem `thm:dom_idep` (`text.tex:402–407`) -/

/-- Nullary tautology expression `DEE` over `errataUnaryScheme` (`S(DEE) = ∅`). -/
def errataDomIndepExpr : RelExpr errataUnaryScheme := .dee

/-- Reflexive equality formula `x₀ ≈ x₀` (`FV = {0}`) over `errataUnaryScheme`. -/
def errataDomIndepFormula : Formula Unit errataUnaryArity (Fin 6) := .eq 0 0

/-- Finite database `M₁` over `ℕ` with domain `{0}` and empty unary relation. -/
def errataDomIndepDB₁ : Database Unit errataUnaryArity ℕ where
  dom := {0}
  dom_nonempty := ⟨0, by simp⟩
  interp _ := ∅
  interp_dom _ _ ht := ht.elim

/-- Finite database `M₂` over `ℕ` with domain `{0, 1}` and empty unary relation. -/
def errataDomIndepDB₂ : Database Unit errataUnaryArity ℕ where
  dom := {0, 1}
  dom_nonempty := ⟨0, by simp⟩
  interp _ := ∅
  interp_dom _ _ ht := ht.elim

/-- `DEE` is semantically equivalent to `x₀ ≈ x₀` (both evaluate to `Set.univ` in every `db`). -/
theorem semEquivFormula_errataDomIndep :
    errataDomIndepExpr.SemEquivFormula errataDomIndepFormula := by
  rw [RelExpr.semEquivFormula_iff]; intro U db; ext v
  simp [errataDomIndepExpr, errataDomIndepFormula]

/-- `errataDomIndepDB₁` and `errataDomIndepDB₂` differ only in domains. -/
theorem differOnlyInDomains_errataDomIndepDB :
    Database.DifferOnlyInDomains errataDomIndepDB₁ errataDomIndepDB₂ :=
  Database.differOnlyInDomains_iff.mpr fun _ ↦ rfl

/-- The free-variable projections of `‖x₀ ≈ x₀‖` on `errataDomIndepDB₁` and `errataDomIndepDB₂`
differ as relations over `{0} ⊆ Fin 6`. -/
theorem liftRel_valProj_errataDomIndepDB_ne :
    errataDomIndepDB₁.liftRel (Database.valProj errataDomIndepFormula.fv
        (Formula.eval errataDomIndepDB₁.toStructure errataDomIndepFormula)) ≠
      errataDomIndepDB₂.liftRel (Database.valProj errataDomIndepFormula.fv
        (Formula.eval errataDomIndepDB₂.toStructure errataDomIndepFormula)) := by
  intro heq
  let v₂ : Valuation (Fin 6) errataDomIndepDB₂.dom := fun _ ↦ ⟨1, by simp [errataDomIndepDB₂]⟩
  have ht₂ : (fun _ : errataDomIndepFormula.fv ↦ (1 : ℕ)) ∈
      errataDomIndepDB₂.liftRel (Database.valProj errataDomIndepFormula.fv
        (Formula.eval errataDomIndepDB₂.toStructure errataDomIndepFormula)) :=
    (Database.mem_liftRel errataDomIndepDB₂).mpr
      ⟨tupleRestrictUniv v₂,
        Database.mem_valProj.mpr ⟨v₂, by simp [errataDomIndepFormula], rfl⟩,
        funext fun x ↦ by simp [v₂]⟩
  rw [← heq] at ht₂
  rcases (Database.mem_liftRel errataDomIndepDB₁).mp ht₂ with ⟨t₁, _, ht₁⟩
  have hx0 : (0 : Fin 6) ∈ errataDomIndepFormula.fv := by simp [errataDomIndepFormula]
  have hval := congrFun ht₁ ⟨0, hx0⟩
  have hdom : (t₁ ⟨0, hx0⟩).1 = 0 := by simpa [errataDomIndepDB₁] using (t₁ ⟨0, hx0⟩).2
  omega

/-- `x₀ ≈ x₀` is not domain independent. -/
theorem not_isDomainIndependent_errataDomIndepFormula :
    ¬ errataDomIndepFormula.IsDomainIndependent := fun hdi ↦
  liftRel_valProj_errataDomIndepDB_ne
    (Formula.isDomainIndependent_iff.mp hdi ℕ errataDomIndepDB₁ errataDomIndepDB₂
      differOnlyInDomains_errataDomIndepDB)

/-- Counterexample 2 (`text.tex:273–276, 402–407`): `DEE` (`S(DEE) = ∅`) is well-formed and
semantically equivalent to `x₀ ≈ x₀` (`FV = {0}`), yet `x₀ ≈ x₀` fails domain independence on
`errataDomIndepDB₁` and `errataDomIndepDB₂`. -/
theorem errata_counterexample_dom_indep :
    errataDomIndepExpr.IsWellFormed ∧ errataDomIndepExpr.scheme = ∅ ∧
    errataDomIndepFormula.fv = {0} ∧
    errataDomIndepExpr.SemEquivFormula errataDomIndepFormula ∧
    Database.DifferOnlyInDomains errataDomIndepDB₁ errataDomIndepDB₂ ∧
    ¬ errataDomIndepFormula.IsDomainIndependent :=
  ⟨RelExpr.isWellFormed_dee, rfl, by simp [errataDomIndepFormula],
    semEquivFormula_errataDomIndep, differOnlyInDomains_errataDomIndepDB,
    not_isDomainIndependent_errataDomIndepFormula⟩

/-! ### 3. Un-repaired `gen` failing `IsNormalized` and `FV(gen(φ)) = gen₀(φ)`
(`text.tex:647–665`) -/

/-- A binary relation `R₀` on `X` is a minimal representation of an equivalence relation `E`
(`text.tex:661`) if `EqvGen R₀ = E` and no proper subrelation of `R₀` generates `E`. -/
def IsMinimalEquivRep {X : Type*} (E R₀ : X → X → Prop) : Prop :=
  Relation.EqvGen R₀ = E ∧
    ∀ R' : X → X → Prop, (∀ a b, R' a b → R₀ a b) → Relation.EqvGen R' = E → R' = R₀

/-- Allowed binary atom `r(x₀, x₀)` with repeated variable over `errataBinaryScheme`. -/
def errataGenDupAtom : Formula Unit errataBinaryArity (Fin 6) := .rel () ![0, 0]

/-- Conjunction `φ₃ = (x₀ ≈ x₁) ∧ 1` over `errataBinaryScheme`. -/
def errataGenConjFormula : Formula Unit errataBinaryArity (Fin 6) := .and (.eq 0 1) .verum

/-- Un-repaired Rule 8 generator `(1 ∧ 1) ∧ (x₀ ≈ x₁)` (`text.tex:656, 661`) for `φ₃`. -/
def errataPaperRawGenConj : Formula Unit errataBinaryArity (Fin 6) :=
  .and (.and .verum .verum) (.eq 0 1)

/-- Under Rule 2 (`gen(r(x₁, …, xₙ)) = r(x₁, …, xₙ)` at `text.tex:650`), the allowed atom
`r(x₀, x₀)` is not normalized over `errataBinaryScheme`. -/
theorem not_isNormalized_errataGenDupAtom :
    errataGenDupAtom.IsAllowed ∧ ¬ Formula.IsNormalized errataBinaryScheme errataGenDupAtom := by
  refine ⟨by
    dsimp only [errataGenDupAtom]
    exact Formula.isAllowed_rel (δ := errataBinaryArity) () (![0, 0] : Fin 2 → Fin 6), fun h ↦ ?_⟩
  generalize hφ : errataGenDupAtom = φ at h
  cases h with
  | rel r =>
    cases r
    have h1 := congrFun (eq_of_heq (Formula.rel.inj hφ).2 :
      (![0, 0] : Fin 2 → Fin 6) = errataBinaryScheme.vars ()) 1
    simp [errataBinaryScheme] at h1
  | verum | and_eq _ _ | and_not _ _ _ | or _ _ _ | and _ _ | exists_ _ _ =>
    simp [errataGenDupAtom] at hφ

private theorem eqvGen_imp_eq {X : Type*} {r : X → X → Prop} (hr : ∀ a b, r a b → a = b)
    {u v : X} (huv : Relation.EqvGen r u v) : u = v := by
  induction huv with
  | rel x y hxy => exact hr x y hxy
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem eqRel_verum_and_verum :
    (Formula.and (.verum : Formula Unit errataBinaryArity (Fin 6)) .verum).eqRel = Eq := by
  rw [Formula.eqRel_and, Formula.eqRel_verum]; funext a b
  exact propext ⟨eqvGen_imp_eq fun _ _ h ↦ h.elim id id, fun h ↦ h ▸ Relation.EqvGen.refl a⟩

/-- Singleton relation `{⟨0, 1⟩}` is a minimal representation (`text.tex:661`) of
`Eq(eq(φ₃) \ eq(1 ∧ 1))` for `φ₃ = (x₀ ≈ x₁) ∧ 1`. -/
theorem isMinimalEquivRep_errataGenConj :
    IsMinimalEquivRep
      (Relation.EqvGen fun a b : Fin 6 ↦ errataGenConjFormula.eqRel a b ∧
        ¬ (Formula.and (.verum : Formula Unit errataBinaryArity (Fin 6)) .verum).eqRel a b)
      (fun a b : Fin 6 ↦ a = 0 ∧ b = 1) := by
  rw [eqRel_verum_and_verum]
  have hconj_eq : errataGenConjFormula.eqRel =
      Relation.EqvGen fun a b : Fin 6 ↦
        Relation.EqvGen (fun u v : Fin 6 ↦ u = 0 ∧ v = 1) a b ∨ a = b := by
    simp [errataGenConjFormula]
  have hgen : Relation.EqvGen (fun a b : Fin 6 ↦ errataGenConjFormula.eqRel a b ∧ a ≠ b) =
      Relation.EqvGen (fun a b : Fin 6 ↦ a = 0 ∧ b = 1) := by
    rw [hconj_eq]; funext u v; apply propext; constructor
    · intro huv
      induction huv with
      | rel a b hab =>
        rcases hab with ⟨hab_eq, hne⟩
        induction hab_eq with
        | rel _ _ hcd => exact hcd.elim id fun h ↦ (hne h).elim
        | refl _ => exact (hne rfl).elim
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ (ih hne.symm)
        | trans x y z _ _ ih₁ ih₂ =>
          exact if hxy : x = y then hxy ▸ ih₂ (hxy ▸ hne)
            else if hyz : y = z then hyz ▸ ih₁ hxy
            else Relation.EqvGen.trans x y z (ih₁ hxy) (ih₂ hyz)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    · intro huv
      induction huv with
      | rel _ _ hab =>
        rcases hab with ⟨rfl, rfl⟩
        exact Relation.EqvGen.rel 0 1
          ⟨Relation.EqvGen.rel 0 1 (Or.inl (Relation.EqvGen.rel 0 1 ⟨rfl, rfl⟩)), by decide⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  refine ⟨hgen.symm, fun R' hsub hR' ↦ ?_⟩
  have h01 : R' 0 1 := Classical.byContradiction fun hnot ↦ by
    have h01_eq : Relation.EqvGen R' 0 1 := by
      rw [hR', hgen]; exact Relation.EqvGen.rel 0 1 ⟨rfl, rfl⟩
    have hEq : (0 : Fin 6) = 1 := eqvGen_imp_eq
      (fun a b hab ↦ let ⟨ha, hb⟩ := hsub a b hab; (hnot (ha ▸ hb ▸ hab)).elim) h01_eq
    exact absurd hEq (by decide)
  funext a b; exact propext ⟨hsub a b, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ h01⟩

/-- `gen₀((x₀ ≈ x₁) ∧ 1) = ∅`, whereas `errataPaperRawGenConj` has `FV = {0, 1} ≠ ∅` and is not
normalized over `errataBinaryScheme`. -/
theorem errataPaperRawGenConj_discrepancy :
    errataGenConjFormula.gen₀ = ∅ ∧ errataPaperRawGenConj.fv = {0, 1} ∧
    errataPaperRawGenConj.fv ≠ errataGenConjFormula.gen₀ ∧
    ¬ Formula.IsNormalized errataBinaryScheme errataPaperRawGenConj := by
  have hgen₀ : errataGenConjFormula.gen₀ = ∅ := by simp [errataGenConjFormula]
  have hfv : errataPaperRawGenConj.fv = {0, 1} := by simp [errataPaperRawGenConj]
  refine ⟨hgen₀, hfv, fun heq ↦ ?_, fun hnorm ↦ ?_⟩
  · rw [hfv, hgen₀] at heq; exact Finset.notMem_empty (0 : Fin 6) (heq ▸ by simp)
  · cases hnorm with
    | and_eq _ hx => simp at hx
    | and _ h₂ => exact Formula.not_isNormalized_eq h₂

/-- Counterexample 3 (`text.tex:647, 650, 656, 661, 665`): combines the Rule 2 non-scheme atom
discrepancy on `r(x₀, x₀)` and the Rule 8 unrestricted minimal-representation discrepancy on
`(x₀ ≈ x₁) ∧ 1`. -/
theorem errata_counterexample_gen :
    (errataGenDupAtom.IsAllowed ∧ ¬ Formula.IsNormalized errataBinaryScheme errataGenDupAtom) ∧
    errataGenConjFormula.gen₀ = ∅ ∧ errataPaperRawGenConj.fv = {0, 1} ∧
    errataPaperRawGenConj.fv ≠ errataGenConjFormula.gen₀ ∧
    ¬ Formula.IsNormalized errataBinaryScheme errataPaperRawGenConj :=
  ⟨not_isNormalized_errataGenDupAtom, errataPaperRawGenConj_discrepancy.1,
    errataPaperRawGenConj_discrepancy.2.1, errataPaperRawGenConj_discrepancy.2.2.1,
    errataPaperRawGenConj_discrepancy.2.2.2⟩

/-! ### 4. Top-level negated allowed sentences in `norm` (`text.tex:786–806, 1073–1078`) -/

/-- Syntactic formula complement `φ̄` (`text.tex:750–755`), stripping a leading negation and
negating non-negated formulas. -/
def paperFormulaCompl {R : Type*} {δ : R → ℕ} {X : Type*} :
    Formula R δ X → Formula R δ X
  | .not φ₁ => φ₁
  | φ => .not φ

/-- Negative unary sentence `φ₄ = ¬(∃x₀) r(x₀)` over `errataUnaryScheme`. -/
def errataAllowedNegSentence : Formula Unit errataUnaryArity (Fin 6) :=
  .not (.exists_ 0 (.rel () ![0]))

/-- Recursive normalization `(∃x₀) r(x₀/x₀)` of the positive subformula `(∃x₀) r(x₀)` under
Rules 1 and 5 of `norm` (`text.tex:788, 802–804`). -/
def errataInnerNormExists : Formula Unit errataUnaryArity (Fin 6) :=
  .exists_ 0 (errataUnaryScheme.renameAtom () ![0])

/-- The negative sentence `¬(∃x₀) r(x₀)` is an allowed formula (`FV = ∅ = gen₀`, and
quantifier-safe). -/
theorem errataAllowedNegSentence_isAllowed : errataAllowedNegSentence.IsAllowed := by
  rw [Formula.isAllowed_iff]
  refine ⟨?_, ?_⟩
  · have hfv : errataAllowedNegSentence.fv = ∅ := by
      ext z
      simp only [errataAllowedNegSentence, Formula.fv_not, Formula.fv_exists_, Formula.fv_rel,
        Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_exists]
      intro hz0 i hi; cases Subsingleton.elim i 0; exact hz0 hi.symm
    exact hfv.trans (by simp [errataAllowedNegSentence] : errataAllowedNegSentence.gen₀ = ∅).symm
  · simp only [errataAllowedNegSentence, Formula.isQuantifierSafe_not_iff,
      Formula.isQuantifierSafe_exists_iff, Formula.gen₀_rel, Formula.isQuantifierSafe_rel,
      and_true, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨0, rfl⟩

/-- The recursive normalization `errataInnerNormExists` of `(∃x₀) r(x₀)` is normalized, and its
Rule 3 complement `paperFormulaCompl` is `.not errataInnerNormExists`. -/
theorem errataInnerNormExists_spec :
    Formula.IsNormalized errataUnaryScheme errataInnerNormExists ∧
    paperFormulaCompl errataInnerNormExists = .not errataInnerNormExists :=
  ⟨.exists_ 0 (errataUnaryScheme.isNormalized_renameAtom ![0] (errataUnaryArity_card_le ())),
    by rfl⟩

/-- Counterexample 4 (`text.tex:786–806, 1073–1078`): `¬(∃x₀) r(x₀)` is an allowed sentence, yet
for every formula `β` (in particular `errataInnerNormExists`), the un-wrapped top-level complement
`.not β` is not normalized over `errataUnaryScheme`. -/
theorem errata_counterexample_norm_neg_sentence :
    errataAllowedNegSentence.IsAllowed ∧
    (∀ β : Formula Unit errataUnaryArity (Fin 6),
      ¬ Formula.IsNormalized errataUnaryScheme (.not β)) ∧
    ¬ Formula.IsNormalized errataUnaryScheme (paperFormulaCompl errataInnerNormExists) :=
  ⟨errataAllowedNegSentence_isAllowed, fun _ ↦ Formula.not_isNormalized_not,
    errataInnerNormExists_spec.2 ▸ Formula.not_isNormalized_not⟩

/-! ### 5. Quantifier safety in `lem:eq_coeq_norm`, `lem:norm_eq_wedge`, and `lem:norm1` -/

/-- Two-symbol ternary arity `δ(false) = δ(true) = 3` (`false` = `t`, `true` = `s`). -/
abbrev errataTernaryArity : Bool → ℕ := fun _ ↦ 3

/-- Standing fresh-variable bound `3 * δ(b) ≤ |Fin 9|` (`9 ≤ 9`) for `errataTernaryArity`. -/
theorem errataTernaryArity_card_le (b : Bool) :
    3 * errataTernaryArity b ≤ Fintype.card (Fin 9) := by
  simp [errataTernaryArity]

private theorem vec012_injective : Function.Injective (![0, 1, 2] : Fin 3 → Fin 9) :=
  fun i j hij ↦ by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩
    | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => simp at hij

/-- Ternary database scheme over `Fin 9` with `t(x₀, x₁, x₂), s(x₀, x₁, x₂) ∈ F`. -/
def errataTernaryScheme : DBScheme Bool errataTernaryArity (Fin 9) where
  vars _ := ⟨![0, 1, 2], vec012_injective⟩

/-- Normalized ternary guide formula `ψ = s(x₀, x₁, x₂)` (`FV(ψ) = {0, 1, 2}`). -/
def errataQSGuide : Formula Bool errataTernaryArity (Fin 9) :=
  .rel true ![0, 1, 2]

/-- Positive ternary left conjunct `φ₁ = t(x₀, x₁, x₂)` (`FV(φ₁) = {0, 1, 2}`). -/
def errataQSLeft : Formula Bool errataTernaryArity (Fin 9) :=
  .rel false ![0, 1, 2]

/-- Non-quantifier-safe negative existential subformula `(∃x₃)¬(x₀ ≈ x₁)`. -/
def errataQSNegExists : Formula Bool errataTernaryArity (Fin 9) :=
  .exists_ 3 (.not (.eq 0 1))

/-- Right conjunct `φ₂ = ¬(∃x₃)¬(x₀ ≈ x₁)` (`FV(φ₂) = {0, 1}`). -/
def errataQSRight : Formula Bool errataTernaryArity (Fin 9) :=
  .not errataQSNegExists

/-- Conjunction `φ = t(x₀, x₁, x₂) ∧ ¬(∃x₃)¬(x₀ ≈ x₁)` (`FV(φ) = {0, 1, 2} = FV(ψ)`). -/
def errataQSConj : Formula Bool errataTernaryArity (Fin 9) :=
  .and errataQSLeft errataQSRight

/-- Finite non-empty database over `ℕ` with `dom = {0, 1}`, `t^M = {(0, 1, 0)}`, and `s^M = ∅`. -/
def errataQSDB : Database Bool errataTernaryArity ℕ where
  dom := {0, 1}
  dom_nonempty := ⟨0, by simp⟩
  interp b := if b then ∅ else {![0, 1, 0]}
  interp_dom b f hf i := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hf
      subst hf
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp
    · simp at hf

private theorem fv_errataTernaryVars :
    (Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 9)) = ({0, 1, 2} : Finset (Fin 9)) := by
  decide

private theorem fv_errataQSConj_eq_guide :
    errataQSConj.fv = errataQSGuide.fv ∧
    Formula.IsNormalized errataTernaryScheme errataQSGuide := by
  refine ⟨?_, .rel true⟩
  simp only [errataQSConj, errataQSLeft, errataQSRight, errataQSNegExists, errataQSGuide,
    Formula.fv_and, Formula.fv_not, Formula.fv_exists_, Formula.fv_eq, Formula.fv_rel,
    fv_errataTernaryVars]
  decide

private theorem eqRel_errataQSConj_zero_one : errataQSConj.eqRel 0 1 := by
  have h01 : (Formula.eq (R := Bool) (δ := errataTernaryArity) (0 : Fin 9) 1).eqRel 0 1 :=
    Formula.eqRel_eq_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hco : errataQSNegExists.coeqRel 0 1 := by
    rw [errataQSNegExists, Formula.coeqRel_exists_]
    exact Relation.EqvGen.rel 0 1 ⟨by decide, by decide, by simpa [Formula.coeqRel_not] using h01⟩
  rw [errataQSConj, Formula.eqRel_and]
  exact Relation.EqvGen.rel 0 1 (Or.inr (by simpa [errataQSRight, Formula.eqRel_not] using hco))

/-- Counterexample 5 (`text.tex:849, 852–854, 881–898`): on `errataTernaryScheme` (`3 * δ ≤ |X|`)
with normalized guide `ψ = errataQSGuide` satisfying `FV(φ) = FV(ψ)`, dropping `IsQuantifierSafe`
simultaneously refutes polarity preservation (`text.tex:849`), `lem:eq_coeq_norm`,
`lem:norm_eq_wedge`, and `lem:norm1` on the finite non-empty database `errataQSDB`. -/
theorem errata_counterexample_norm_quantifier_safe :
    Formula.IsNormalized errataTernaryScheme errataQSGuide ∧
    errataQSConj.fv = errataQSGuide.fv ∧
    (errataQSNegExists.IsNegative ∧
      (errataQSNegExists.norm errataTernaryScheme errataQSGuide).isNegated = false) ∧
    (errataQSConj.eqRel 0 1 ∧
      ¬ (errataQSConj.norm errataTernaryScheme errataQSGuide).eqRel 0 1) ∧
    ¬ (Formula.eval errataQSDB.toStructure
        (errataQSConj.norm errataTernaryScheme errataQSGuide) ⊆
      Formula.eval errataQSDB.toStructure
        (Formula.eqWedge errataTernaryScheme errataQSLeft errataQSRight)) ∧
    ¬ (Formula.eval errataQSDB.toStructure
        (errataQSConj.norm errataTernaryScheme errataQSGuide) ⊆
      Formula.eval errataQSDB.toStructure
        (errataQSConj.gen errataTernaryScheme)) := by
  have hguide := fv_errataQSConj_eq_guide
  have heq01 : errataQSConj.eqRel 0 1 := eqRel_errataQSConj_zero_one
  let v : Valuation (Fin 9) errataQSDB.dom := fun z ↦
    if z = 1 then ⟨1, by simp [errataQSDB]⟩ else ⟨0, by simp [errataQSDB]⟩
  have hv_ne : v 0 ≠ v 1 := by
    intro h; have := congrArg Subtype.val h; simp [v] at this
  have hv_left : v ∈ Formula.eval errataQSDB.toStructure errataQSLeft := by
    simp only [errataQSLeft, Formula.eval_rel, Database.mem_toStructure_interp,
      errataQSDB, Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff]
    ext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [v]
  have heval_guide : Formula.eval errataQSDB.toStructure errataQSGuide = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      simp only [errataQSGuide, Formula.eval_rel, Database.mem_toStructure_interp, errataQSDB,
        ↓reduceIte] at hu
      exact hu
  have hv_norm : v ∈ Formula.eval errataQSDB.toStructure
      (errataQSConj.norm errataTernaryScheme errataQSGuide) := by
    let ψ₁ := Formula.existsSet (errataQSGuide.fv \ errataQSLeft.fv) errataQSGuide
    let ψ₂ := Formula.existsSet (errataQSGuide.fv \ errataQSRight.fv) errataQSGuide
    let α₁ := errataQSLeft.norm errataTernaryScheme ψ₁
    let α₂ := errataQSRight.norm errataTernaryScheme ψ₂
    have hα₁_neg : α₁.isNegated = false := by
      simp only [α₁, errataQSLeft, Formula.norm_rel]
      exact errataTernaryScheme.isNegated_renameAtom ![0, 1, 2] (errataTernaryArity_card_le false)
    have hα₂_neg : α₂.isNegated = true := by
      simp [α₂, errataQSRight, errataQSNegExists]
    have hnorm_eq : errataQSConj.norm errataTernaryScheme errataQSGuide =
        .and (Formula.align α₁ errataQSGuide)
          (.not (Formula.align α₂.complement errataQSGuide)) := by
      rw [errataQSConj, Formula.norm_and]
      change (match α₁.isNegated, α₂.isNegated with
        | false, false => Formula.and α₁ α₂
        | false, true =>
            .and (Formula.align α₁ errataQSGuide)
              (.not (Formula.align α₂.complement errataQSGuide))
        | true, false =>
            .and (Formula.align α₂ errataQSGuide)
              (.not (Formula.align α₁.complement errataQSGuide))
        | true, true =>
            .not (.or (Formula.align α₁.complement errataQSGuide)
              (Formula.align α₂.complement errataQSGuide))) = _
      rw [hα₁_neg, hα₂_neg]
    rw [hnorm_eq, Formula.eval_and, Formula.eval_not]
    have hfv_α₁ : α₁.fv = errataQSGuide.fv := by
      simp only [α₁, errataQSLeft, Formula.norm_rel, errataQSGuide, Formula.fv_rel]
      exact errataTernaryScheme.fv_renameAtom ![0, 1, 2] (errataTernaryArity_card_le false)
    have halign₁ : Formula.align α₁ errataQSGuide = α₁ := by
      simp only [Formula.align_def, hfv_α₁, ↓reduceIte]
    have hv_α₁ : v ∈ Formula.eval errataQSDB.toStructure (Formula.align α₁ errataQSGuide) := by
      rw [halign₁]
      simp only [α₁, errataQSLeft, Formula.norm_rel, DBScheme.eval_renameAtom]
      exact hv_left
    have hfv_α₂c_ne : α₂.complement.fv ≠ errataQSGuide.fv := by
      intro hfv_eq
      have h2_in : (2 : Fin 9) ∈ errataQSGuide.fv := by
        simp [errataQSGuide, fv_errataTernaryVars]
      have h2_α₂ : (2 : Fin 9) ∈ α₂.complement.fv := hfv_eq ▸ h2_in
      simp only [α₂, errataQSRight, errataQSNegExists, Formula.norm_not, Formula.fv_complement,
        Formula.norm_exists_, Formula.fv_exists_, Formula.norm_eq, Formula.fv_and, Formula.fv_eq,
        Formula.fv_existsSet] at h2_α₂
      have h2_sub : (2 : Fin 9) ∈ ({0, 1} : Finset (Fin 9)) := by
        rcases Finset.mem_erase.mp h2_α₂ with ⟨_, hmem⟩
        rcases Finset.mem_union.mp hmem with hleft | hright
        · rcases Finset.mem_union.mp hleft with hgen | hψ₂
          · exfalso
            rw [Formula.fv_gen errataTernaryScheme errataTernaryArity_card_le, Formula.gen₀_not,
              Formula.cogen₀_eq] at hgen
            cases (Finset.mem_sdiff.mp hgen).1
          · simp only [ψ₂, errataQSGuide, errataQSRight, errataQSNegExists, Formula.fv_existsSet,
              Formula.fv_rel, Formula.fv_not, Formula.fv_exists_, Formula.fv_eq,
              fv_errataTernaryVars] at hψ₂
            exact absurd hψ₂ (by decide)
        · exact hright
      exact absurd h2_sub (by decide)
    have halign₂ : Formula.align α₂.complement errataQSGuide =
        .and α₂.complement (Formula.existsSet α₂.complement.fv errataQSGuide) := by
      simp only [Formula.align_def, hfv_α₂c_ne, ↓reduceIte]
    have hempty_exists : ∀ S : Finset (Fin 9),
        cylOpSet S (∅ : Set (Valuation (Fin 9) errataQSDB.dom)) = ∅ := by
      intro S; ext u; simp [mem_cylOpSet_iff]
    refine ⟨hv_α₁, ?_⟩
    rw [halign₂, Formula.eval_and, Formula.eval_existsSet, heval_guide, hempty_exists,
      Set.inter_empty]
    exact Set.notMem_empty v
  have hv_not_wedge : v ∉ Formula.eval errataQSDB.toStructure
      (Formula.eqWedge errataTernaryScheme errataQSLeft errataQSRight) := by
    intro hvw
    have h0_mem : (0 : Fin 9) ∈
        (errataQSLeft.gen errataTernaryScheme).fv ∪
          (errataQSRight.gen errataTernaryScheme).fv := by
      rw [Formula.fv_gen errataTernaryScheme errataTernaryArity_card_le]
      exact Finset.mem_union_left _ (by simp [errataQSLeft, fv_errataTernaryVars])
    have hdiag := Formula.eval_eqWedge_subset_diagSet errataQSDB.toStructure errataTernaryScheme
      h0_mem heq01 hvw
    exact hv_ne (mem_diagSet.mp hdiag)
  have hv_not_gen : v ∉ Formula.eval errataQSDB.toStructure
      (errataQSConj.gen errataTernaryScheme) := by
    rw [errataQSConj, Formula.eval_gen_and]
    exact fun h ↦ hv_not_wedge h.2
  have hnot_eqRel : ¬ (errataQSConj.norm errataTernaryScheme errataQSGuide).eqRel 0 1 := by
    intro heq_norm
    exact hv_ne (mem_diagSet.mp (Formula.eval_subset_diagSet_of_eqRel heq_norm hv_norm))
  refine ⟨hguide.2, hguide.1, ⟨?_, ?_⟩, ⟨heq01, hnot_eqRel⟩,
    fun hsub ↦ hv_not_wedge (hsub hv_norm), fun hsub ↦ hv_not_gen (hsub hv_norm)⟩
  · simp [errataQSNegExists]
  · simp [errataQSNegExists]

end Papers.arxiv_2603_15099

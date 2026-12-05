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
public import Papers.arxiv_2603_15099.Generators

/-!
# Formula Normalization and Completeness of Allowed Formulas

Formalizes the second half of Section 6 (lines 785–1079) and the two-way relational completeness
result (Section 1, line 59) of Jan Laštovička, *Completeness of Relational Algebra via Cylindric
Algebra* (`arXiv:2603.15099v1`), under standard Lean axioms: recursive formula normalization
`norm(φ, ψ)`, preservation of syntactic variable equality/coequality and active-domain generator/
cogenerator bounds, agreement of `norm(φ, ψ)` with `φ` inside `‖ψ‖_M`, semantic equivalence of
every allowed formula with its normalisation, constructive translation `allowedToRelExpr` to
well-formed relational expressions, domain independence of allowed formulas, two-way completeness
between allowed formulas and well-formed relational expressions, and a concrete relational-division
database witness.

## Main declarations
- `Formula.norm`, `Formula.norm_or_eq_not_and_not`, `Formula.isNegated_norm_eq`,
  `Formula.isPosBool_norm_eq`, `Formula.fv_norm`, `Formula.isNormalized_norm_of_isPositive`,
  `Formula.isNormalized_complement_norm_of_isNegative`: recursive normalization `norm(φ, ψ)` and
  its polarity, free-variable, and normalized-form invariants.
- `Formula.eqRel_le_norm`, `Formula.coeqRel_le_norm`, `Formula.eval_norm_and_subset_eqWedge`,
  `Formula.eval_norm_subset_gen`, `Formula.compl_eval_norm_subset_cogen`,
  `Formula.eval_norm_inter`: variable-equality preservation, generator/cogenerator containment,
  and relative valuation agreement of `norm(φ, ψ)`.
- `Formula.rawNormalisation`, `Formula.normalisation`, `Formula.semEquiv_rawNormalisation`,
  `Formula.semEquiv_normalisation`, `Formula.isNormalized_normalisation`: top-level formula
  normalisation and semantic equivalence for allowed formulas.
- `Formula.allowedToRelExpr`, `Formula.semEquivFormula_allowedToRelExpr`,
  `Formula.isDomainIndependent_of_isAllowed`: constructive translation from allowed formulas to
  well-formed relational expressions and domain independence of allowed formulas.
- `RelExpr.isAllowed_toFormula`, `completeness_of_relational_algebra`: converse translation to
  allowed formulas and full two-way relational completeness.
- `DivRelSym`, `divArity`, `divScheme`, `divFormula`, `divDB`: concrete relational-division
  non-vacuity witness over `Fin 6` and `ℕ`.
-/

public section

namespace Papers.arxiv_2603_15099

/-! ### Recursive formula normalization `norm(φ, ψ)` and syntactic invariants -/

namespace Formula

section NormDefAndInvariants

variable {R : Type*} {δ : R → ℕ} {X : Type*}

private def normRank : Formula R δ X → ℕ
  | .verum | .rel _ _ | .eq _ _ => 0
  | .not φ => normRank φ + 1
  | .and φ₁ φ₂ => normRank φ₁ + normRank φ₂ + 1
  | .or φ₁ φ₂ => normRank φ₁ + normRank φ₂ + 5
  | .exists_ _ φ => normRank φ + 1

private theorem IsNormalized.isPosBool_eq_true [LinearOrder X] {sch : DBScheme R δ X}
    {φ : Formula R δ X} (h : φ.IsNormalized sch) : φ.isPosBool = true := by
  induction h with
  | verum | rel _ | and_eq _ _ => simp
  | and_not _ _ _ ih₁ _ => simp [ih₁]
  | or _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ _ => simp [ih₁]
  | exists_ _ _ ih => simpa using ih

/-- Normalization `norm(φ, ψ)` of a formula `φ` relative to a bounding normalized formula `ψ`. -/
noncomputable def norm [Fintype X] [LinearOrder X] (sch : DBScheme R δ X) :
    Formula R δ X → Formula R δ X → Formula R δ X
  | .verum, _ => .verum
  | .rel r args, _ => sch.renameAtom r args
  | .eq x₁ x₂, ψ => .and ψ (.eq x₁ x₂)
  | .not φ₁, ψ => (norm sch φ₁ ψ).complement
  | .and φ₁ φ₂, ψ =>
    let ψ₁ := existsSet (ψ.fv \ φ₁.fv) ψ
    let ψ₂ := existsSet (ψ.fv \ φ₂.fv) ψ
    let α₁ := norm sch φ₁ ψ₁
    let α₂ := norm sch φ₂ ψ₂
    match α₁.isNegated, α₂.isNegated with
    | false, false => .and α₁ α₂
    | false, true => .and (align α₁ ψ) (.not (align α₂.complement ψ))
    | true, false => .and (align α₂ ψ) (.not (align α₁.complement ψ))
    | true, true => .not (.or (align α₁.complement ψ) (align α₂.complement ψ))
  | .or φ₁ φ₂, ψ =>
    let ψ₁ := existsSet (ψ.fv \ φ₁.fv) ψ
    let ψ₂ := existsSet (ψ.fv \ φ₂.fv) ψ
    let α₁ := (norm sch φ₁ ψ₁).complement
    let α₂ := (norm sch φ₂ ψ₂).complement
    Formula.complement
      (match α₁.isNegated, α₂.isNegated with
       | false, false => .and α₁ α₂
       | false, true => .and (align α₁ ψ) (.not (align α₂.complement ψ))
       | true, false => .and (align α₂ ψ) (.not (align α₁.complement ψ))
       | true, true => .not (.or (align α₁.complement ψ) (align α₂.complement ψ)))
  | .exists_ x φ₁, ψ =>
    let ψ₁ := φ₁.gen sch
    let X_set := ψ₁.fv.erase x
    .exists_ x (norm sch φ₁ (.and (existsSet X_set ψ₁) ψ))

@[simp] theorem norm_verum [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (ψ : Formula R δ X) :
    (verum : Formula R δ X).norm sch ψ = .verum := by rfl

@[simp] theorem norm_rel [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (r : R) (args : Fin (δ r) → X) (ψ : Formula R δ X) :
    (rel r args).norm sch ψ = sch.renameAtom r args := by rfl

@[simp] theorem norm_eq [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (x₁ x₂ : X) (ψ : Formula R δ X) :
    (eq x₁ x₂).norm sch ψ = .and ψ (.eq x₁ x₂) := by rfl

@[simp] theorem norm_not [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (φ₁ ψ : Formula R δ X) :
    (not φ₁).norm sch ψ = (φ₁.norm sch ψ).complement := by rfl

@[simp] theorem norm_and [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (φ₁ φ₂ ψ : Formula R δ X) :
    (and φ₁ φ₂).norm sch ψ =
      let ψ₁ := existsSet (ψ.fv \ φ₁.fv) ψ
      let ψ₂ := existsSet (ψ.fv \ φ₂.fv) ψ
      let α₁ := φ₁.norm sch ψ₁
      let α₂ := φ₂.norm sch ψ₂
      match α₁.isNegated, α₂.isNegated with
      | false, false => .and α₁ α₂
      | false, true => .and (align α₁ ψ) (.not (align α₂.complement ψ))
      | true, false => .and (align α₂ ψ) (.not (align α₁.complement ψ))
      | true, true => .not (.or (align α₁.complement ψ) (align α₂.complement ψ)) := by rfl

@[simp] theorem norm_or [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (φ₁ φ₂ ψ : Formula R δ X) :
    (or φ₁ φ₂).norm sch ψ =
      let ψ₁ := existsSet (ψ.fv \ φ₁.fv) ψ
      let ψ₂ := existsSet (ψ.fv \ φ₂.fv) ψ
      let α₁ := (φ₁.norm sch ψ₁).complement
      let α₂ := (φ₂.norm sch ψ₂).complement
      Formula.complement
        (match α₁.isNegated, α₂.isNegated with
         | false, false => .and α₁ α₂
         | false, true => .and (align α₁ ψ) (.not (align α₂.complement ψ))
         | true, false => .and (align α₂ ψ) (.not (align α₁.complement ψ))
         | true, true => .not (.or (align α₁.complement ψ) (align α₂.complement ψ))) := by rfl

@[simp] theorem norm_exists_ [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (x : X) (φ₁ ψ : Formula R δ X) :
    (exists_ x φ₁).norm sch ψ =
      let ψ₁ := φ₁.gen sch
      let X_set := ψ₁.fv.erase x
      .exists_ x (φ₁.norm sch (.and (existsSet X_set ψ₁) ψ)) := by rfl

/-- Normalization of `φ₁ ∨ φ₂` coincides syntactically with that of `¬(¬φ₁ ∧ ¬φ₂)`. -/
theorem norm_or_eq_not_and_not [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (φ₁ φ₂ ψ : Formula R δ X) :
    (or φ₁ φ₂).norm sch ψ = (not (and (not φ₁) (not φ₂))).norm sch ψ := by
  simp only [norm_or, norm_not, norm_and, fv_not]

private theorem isPosBool_not_and_not (φ₁ φ₂ : Formula R δ X) :
    (not (and (not φ₁) (not φ₂))).isPosBool = (or φ₁ φ₂).isPosBool := by
  simp only [isPosBool_not, isPosBool_and, isPosBool_or]
  cases φ₁.isPosBool <;> cases φ₂.isPosBool <;> rfl

private theorem isQuantifierSafe_not_and_not {X : Type*} [Fintype X] [DecidableEq X]
    {φ₁ φ₂ : Formula R δ X} (hqs : (or φ₁ φ₂).IsQuantifierSafe) :
    (not (and (not φ₁) (not φ₂))).IsQuantifierSafe := by
  obtain ⟨h₁, h₂⟩ := isQuantifierSafe_or_iff.mp hqs
  exact isQuantifierSafe_not_iff.mpr
    (isQuantifierSafe_and_iff.mpr ⟨isQuantifierSafe_not_iff.mpr h₁,
      isQuantifierSafe_not_iff.mpr h₂⟩)

private theorem and_sub_fv_existsSet [LinearOrder X] {φ₁ φ₂ ψ : Formula R δ X}
    (hfv : ψ.fv = (and φ₁ φ₂).fv) :
    φ₁.fv ⊆ ψ.fv ∧ φ₂.fv ⊆ ψ.fv ∧
      (existsSet (ψ.fv \ φ₁.fv) ψ).fv = φ₁.fv ∧
      (existsSet (ψ.fv \ φ₂.fv) ψ).fv = φ₂.fv := by
  have hsub₁ : φ₁.fv ⊆ ψ.fv := by rw [hfv, fv_and]; exact Finset.subset_union_left
  have hsub₂ : φ₂.fv ⊆ ψ.fv := by rw [hfv, fv_and]; exact Finset.subset_union_right
  exact ⟨hsub₁, hsub₂, by simp [Finset.sdiff_sdiff_eq_self hsub₁],
    by simp [Finset.sdiff_sdiff_eq_self hsub₂]⟩

private theorem norm_polarity_aux [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) :
    ∀ (φ ψ : Formula R δ X), φ.IsQuantifierSafe →
      (φ.norm sch ψ).isNegated = !φ.isPosBool ∧
      (φ.norm sch ψ).complement.isNegated = φ.isPosBool ∧
      (φ.norm sch ψ).isPosBool = φ.isPosBool
  | .verum, _, _ => ⟨by simp, by simp, by simp⟩
  | .rel r args, _, _ => by
    have hneg := sch.isNegated_renameAtom args (hvars r)
    have hpos := (sch.isNormalized_renameAtom args (hvars r)).isPosBool_eq_true
    exact ⟨by simpa using hneg, by simpa using isNegated_complement_of_not_isNegated hneg,
      by simpa using hpos⟩
  | .eq x₁ x₂, ψ, _ => by simp
  | .not φ₁, ψ, hqs => by
    have hqs₁ := isQuantifierSafe_not_iff.mp hqs
    obtain ⟨hneg₁, hcomp₁, hpos₁⟩ := norm_polarity_aux sch hvars φ₁ ψ hqs₁
    have hno_dbl : (φ₁.norm sch ψ).complement.isNegated = !(φ₁.norm sch ψ).isNegated := by
      rw [hcomp₁, hneg₁, Bool.not_not]
    refine ⟨by simpa using hcomp₁, ?_, by simp [hpos₁]⟩
    rw [norm_not, isNegated_complement_complement_of_eq hno_dbl, hcomp₁, isPosBool_not]
  | .and φ₁ φ₂, ψ, hqs => by
    obtain ⟨hqs₁, hqs₂⟩ := isQuantifierSafe_and_iff.mp hqs
    obtain ⟨hneg₁, _, hpos₁⟩ := norm_polarity_aux sch hvars φ₁ (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁
    obtain ⟨hneg₂, _, hpos₂⟩ := norm_polarity_aux sch hvars φ₂ (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂
    rw [norm_and]; dsimp only; rw [isPosBool_and]
    cases hb₁ : φ₁.isPosBool <;> cases hb₂ : φ₂.isPosBool
    · simp only [hb₁, Bool.not_false] at hneg₁ hpos₁
      simp only [hb₂, Bool.not_false] at hneg₂ hpos₂
      have hc₁ : (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).complement.IsPositive :=
        isPositive_iff_isPosBool.mpr (by simp [hpos₁])
      have hc₂ : (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).complement.IsPositive :=
        isPositive_iff_isPosBool.mpr (by simp [hpos₂])
      have ha₁ := isPositive_iff_isPosBool.mp (isPosBool_align_of_isPositive hc₁ (ψ := ψ))
      have ha₂ := isPositive_iff_isPosBool.mp (isPosBool_align_of_isPositive hc₂ (ψ := ψ))
      simp [hneg₁, hneg₂, ha₁, ha₂]
    · simp only [hb₁, Bool.not_false] at hneg₁ hpos₁
      simp only [hb₂, Bool.not_true] at hneg₂ hpos₂
      have ha₂ := isPositive_iff_isPosBool.mp
        (isPosBool_align_of_isPositive (isPositive_iff_isPosBool.mpr hpos₂) (ψ := ψ))
      simp [hneg₁, hneg₂, ha₂]
    · simp only [hb₁, Bool.not_true] at hneg₁ hpos₁
      simp only [hb₂, Bool.not_false] at hneg₂ hpos₂
      have ha₁ := isPositive_iff_isPosBool.mp
        (isPosBool_align_of_isPositive (isPositive_iff_isPosBool.mpr hpos₁) (ψ := ψ))
      simp [hneg₁, hneg₂, ha₁]
    · simp only [hb₁, Bool.not_true] at hneg₁ hpos₁
      simp only [hb₂, Bool.not_true] at hneg₂ hpos₂
      simp [hneg₁, hneg₂, hpos₁, hpos₂]
  | .or φ₁ φ₂, ψ, hqs => by
    obtain ⟨h₁, h₂, h₃⟩ := norm_polarity_aux sch hvars (not (and (not φ₁) (not φ₂))) ψ
      (isQuantifierSafe_not_and_not hqs)
    rw [norm_or_eq_not_and_not]
    have hpb := isPosBool_not_and_not φ₁ φ₂
    exact ⟨hpb ▸ h₁, hpb ▸ h₂, hpb ▸ h₃⟩
  | .exists_ x φ₁, ψ, hqs => by
    obtain ⟨hx_gen₀, hqs₁⟩ := isQuantifierSafe_exists_iff.mp hqs
    have hpos_φ₁ : φ₁.isPosBool = true :=
      isPositive_iff_isPosBool.mp (isPositive_of_mem_gen₀ hx_gen₀)
    obtain ⟨_, _, hpos₁⟩ := norm_polarity_aux sch hvars φ₁
      (.and (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) ψ) hqs₁
    rw [norm_exists_]; dsimp only
    simp [hpos_φ₁, hpos₁]
termination_by φ _ _ => φ.normRank
decreasing_by
  all_goals simp only [normRank]; omega

/-- Under `3 * δ r ≤ |X|`, for any quantifier-safe formula `φ`, `norm(φ, ψ)` is top-level negated
if and only if `φ` is syntactically negative. -/
theorem isNegated_norm_eq [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X}
    (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe) :
    (φ.norm sch ψ).isNegated = !φ.isPosBool :=
  (norm_polarity_aux sch hvars φ ψ hqs).1

/-- Under `3 * δ r ≤ |X|`, for any quantifier-safe formula `φ`, `norm(φ, ψ)` has the same
syntactic polarity as `φ`. -/
theorem isPosBool_norm_eq [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X}
    (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe) :
    (φ.norm sch ψ).isPosBool = φ.isPosBool :=
  (norm_polarity_aux sch hvars φ ψ hqs).2.2

/-- Under `3 * δ r ≤ |X|`, a quantifier-safe formula `φ` is positive if and only if `norm(φ, ψ)`
is positive. -/
theorem isPositive_norm_iff [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X}
    (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe) :
    (φ.norm sch ψ).IsPositive ↔ φ.IsPositive := by
  rw [isPositive_iff_isPosBool, isPositive_iff_isPosBool, isPosBool_norm_eq sch hvars ψ hqs]

/-- Under `3 * δ r ≤ |X|`, a quantifier-safe formula `φ` is negative if and only if `norm(φ, ψ)`
is negative. -/
theorem isNegative_norm_iff [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X}
    (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe) :
    (φ.norm sch ψ).IsNegative ↔ φ.IsNegative := by
  rw [isNegative_iff_isPosBool, isNegative_iff_isPosBool, isPosBool_norm_eq sch hvars ψ hqs]

private theorem exists_aux_fv [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {x : X} {φ₁ ψ : Formula R δ X}
    (hx_gen₀ : x ∈ φ₁.gen₀) (hfv : ψ.fv = (exists_ x φ₁).fv) :
    (Formula.and (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) ψ).fv = φ₁.fv := by
  have hx_ψ₁ : x ∈ (φ₁.gen sch).fv := (fv_gen sch hvars φ₁) ▸ hx_gen₀
  have hx_φ₁ : x ∈ φ₁.fv := gen₀_subset_fv φ₁ hx_gen₀
  have hX_fv : (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)).fv = {x} := by
    ext z
    simp only [fv_existsSet, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨hz, hne⟩ ↦ Classical.byContradiction fun hzx ↦ hne ⟨hzx, hz⟩,
      fun hzx ↦ ⟨hzx ▸ hx_ψ₁, fun h ↦ h.1 hzx⟩⟩
  rw [fv_and, hX_fv, hfv, fv_exists_, Finset.singleton_union, Finset.insert_erase hx_φ₁]

private theorem fv_norm_aux [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) :
    ∀ (φ ψ : Formula R δ X), φ.IsQuantifierSafe → ψ.fv = φ.fv → (φ.norm sch ψ).fv = φ.fv
  | .verum, _, _, _ => rfl
  | .rel r args, _, _, _ => by simp [sch.fv_renameAtom args (hvars r)]
  | .eq x₁ x₂, ψ, _, hfv => by simp [hfv]
  | .not φ₁, ψ, hqs, hfv => by
    have hfv₁ : ψ.fv = φ₁.fv := by simpa using hfv
    rw [norm_not, fv_complement,
      fv_norm_aux sch hvars φ₁ ψ (isQuantifierSafe_not_iff.mp hqs) hfv₁, fv_not]
  | .and φ₁ φ₂, ψ, hqs, hfv => by
    obtain ⟨hqs₁, hqs₂⟩ := isQuantifierSafe_and_iff.mp hqs
    obtain ⟨hsub₁, hsub₂, hfv₁, hfv₂⟩ := and_sub_fv_existsSet hfv
    have hα₁ := fv_norm_aux sch hvars φ₁ (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁ hfv₁
    have hα₂ := fv_norm_aux sch hvars φ₂ (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂ hfv₂
    rw [norm_and]; dsimp only
    cases (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).isNegated <;>
      cases (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).isNegated
    · simp [hα₁, hα₂]
    · rw [fv_and, fv_not, fv_align (by rw [hα₁]; exact hsub₁),
        fv_align (by rw [fv_complement, hα₂]; exact hsub₂), Finset.union_idempotent, hfv]
    · rw [fv_and, fv_not, fv_align (by rw [hα₂]; exact hsub₂),
        fv_align (by rw [fv_complement, hα₁]; exact hsub₁), Finset.union_idempotent, hfv]
    · rw [fv_not, fv_or, fv_align (by rw [fv_complement, hα₁]; exact hsub₁),
        fv_align (by rw [fv_complement, hα₂]; exact hsub₂), Finset.union_idempotent, hfv]
  | .or φ₁ φ₂, ψ, hqs, hfv => by
    have hfv' : ψ.fv = (not (and (not φ₁) (not φ₂))).fv := by simpa using hfv
    rw [norm_or_eq_not_and_not, fv_norm_aux sch hvars (not (and (not φ₁) (not φ₂))) ψ
      (isQuantifierSafe_not_and_not hqs) hfv']
    simp
  | .exists_ x φ₁, ψ, hqs, hfv => by
    obtain ⟨hx_gen₀, hqs₁⟩ := isQuantifierSafe_exists_iff.mp hqs
    have hψ'_fv := exists_aux_fv sch hvars hx_gen₀ hfv
    rw [norm_exists_]; dsimp only
    rw [fv_exists_, fv_norm_aux sch hvars φ₁ _ hqs₁ hψ'_fv, fv_exists_]
termination_by φ _ _ _ => φ.normRank
decreasing_by
  all_goals simp only [normRank]; omega

/-- Under `3 * δ r ≤ |X|`, normalizing a quantifier-safe formula `φ` against any `ψ` with
`FV(ψ) = FV(φ)` preserves free variables: `FV(norm(φ, ψ)) = FV(φ)`. -/
theorem fv_norm [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ ψ : Formula R δ X}
    (hqs : φ.IsQuantifierSafe) (hfv : ψ.fv = φ.fv) :
    (φ.norm sch ψ).fv = φ.fv :=
  fv_norm_aux sch hvars φ ψ hqs hfv

private theorem isNormalized_norm_aux [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) :
    ∀ (φ ψ : Formula R δ X), φ.IsQuantifierSafe → ψ.IsNormalized sch → ψ.fv = φ.fv →
      (φ.IsPositive → (φ.norm sch ψ).IsNormalized sch) ∧
      (φ.IsNegative → (φ.norm sch ψ).complement.IsNormalized sch)
  | .verum, _, _, _, _ => ⟨fun _ ↦ .verum, fun h ↦ by simp at h⟩
  | .rel r args, _, _, _, _ =>
    ⟨fun _ ↦ sch.isNormalized_renameAtom args (hvars r), fun h ↦ by simp at h⟩
  | .eq x₁ x₂, ψ, _, hψ, hfv =>
    ⟨fun _ ↦ .and_eq hψ (by simp [hfv]), fun h ↦ by simp at h⟩
  | .not φ₁, ψ, hqs, hψ, hfv => by
    have hfv₁ : ψ.fv = φ₁.fv := by simpa using hfv
    obtain ⟨ih_pos, ih_neg⟩ :=
      isNormalized_norm_aux sch hvars φ₁ ψ (isQuantifierSafe_not_iff.mp hqs) hψ hfv₁
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · exact ih_neg (isNegative_iff_not_isPositive.mpr (isPositive_not_iff.mp hpos))
    · have hnorm₁ := ih_pos (isNegative_not_iff.mp hneg)
      rw [norm_not, complement_complement_of_not_isNegated hnorm₁.isNegated_eq_false]
      exact hnorm₁
  | .and φ₁ φ₂, ψ, hqs, hψ, hfv => by
    obtain ⟨hqs₁, hqs₂⟩ := isQuantifierSafe_and_iff.mp hqs
    obtain ⟨hsub₁, hsub₂, hfv₁, hfv₂⟩ := and_sub_fv_existsSet hfv
    obtain ⟨ih₁_pos, ih₁_neg⟩ :=
      isNormalized_norm_aux sch hvars φ₁ (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁ (hψ.existsSet _) hfv₁
    obtain ⟨ih₂_pos, ih₂_neg⟩ :=
      isNormalized_norm_aux sch hvars φ₂ (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂ (hψ.existsSet _) hfv₂
    have hα₁_fv := fv_norm sch hvars hqs₁ hfv₁
    have hα₂_fv := fv_norm sch hvars hqs₂ hfv₂
    have hneg₁ := isNegated_norm_eq sch hvars (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁
    have hneg₂ := isNegated_norm_eq sch hvars (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂
    rw [norm_and]; dsimp only
    cases hb₁ : φ₁.isPosBool <;> cases hb₂ : φ₂.isPosBool
    · simp only [hb₁, Bool.not_false] at hneg₁
      simp only [hb₂, Bool.not_false] at hneg₂
      have hc₁ := ih₁_neg (isNegative_iff_isPosBool.mpr hb₁)
      have hc₂ := ih₂_neg (isNegative_iff_isPosBool.mpr hb₂)
      refine ⟨fun hpos ↦ by
          have := isPositive_iff_isPosBool.mp hpos; simp [hb₁, hb₂] at this, fun _ ↦ ?_⟩
      rw [hneg₁, hneg₂, complement_not]
      exact .or (isNormalized_align hc₁ hψ) (isNormalized_align hc₂ hψ)
        (by rw [fv_align (by rw [fv_complement, hα₁_fv]; exact hsub₁),
            fv_align (by rw [fv_complement, hα₂_fv]; exact hsub₂)])
    · simp only [hb₁, Bool.not_false] at hneg₁
      simp only [hb₂, Bool.not_true] at hneg₂
      refine ⟨fun _ ↦ ?_, fun hneg ↦ by
          have := isNegative_iff_isPosBool.mp hneg; simp [hb₁, hb₂] at this⟩
      rw [hneg₁, hneg₂]
      exact .and_not (isNormalized_align (ih₂_pos (isPositive_iff_isPosBool.mpr hb₂)) hψ)
        (isNormalized_align (ih₁_neg (isNegative_iff_isPosBool.mpr hb₁)) hψ)
        (by rw [fv_align (by rw [hα₂_fv]; exact hsub₂),
            fv_align (by rw [fv_complement, hα₁_fv]; exact hsub₁)])
    · simp only [hb₁, Bool.not_true] at hneg₁
      simp only [hb₂, Bool.not_false] at hneg₂
      refine ⟨fun _ ↦ ?_, fun hneg ↦ by
          have := isNegative_iff_isPosBool.mp hneg; simp [hb₁, hb₂] at this⟩
      rw [hneg₁, hneg₂]
      exact .and_not (isNormalized_align (ih₁_pos (isPositive_iff_isPosBool.mpr hb₁)) hψ)
        (isNormalized_align (ih₂_neg (isNegative_iff_isPosBool.mpr hb₂)) hψ)
        (by rw [fv_align (by rw [hα₁_fv]; exact hsub₁),
            fv_align (by rw [fv_complement, hα₂_fv]; exact hsub₂)])
    · simp only [hb₁, Bool.not_true] at hneg₁
      simp only [hb₂, Bool.not_true] at hneg₂
      refine ⟨fun _ ↦ ?_, fun hneg ↦ by
          have := isNegative_iff_isPosBool.mp hneg; simp [hb₁, hb₂] at this⟩
      rw [hneg₁, hneg₂]
      exact .and (ih₁_pos (isPositive_iff_isPosBool.mpr hb₁))
        (ih₂_pos (isPositive_iff_isPosBool.mpr hb₂))
  | .or φ₁ φ₂, ψ, hqs, hψ, hfv => by
    have hfv' : ψ.fv = (not (and (not φ₁) (not φ₂))).fv := by simpa using hfv
    obtain ⟨ih_pos, ih_neg⟩ := isNormalized_norm_aux sch hvars (not (and (not φ₁) (not φ₂))) ψ
      (isQuantifierSafe_not_and_not hqs) hψ hfv'
    have hpb := isPosBool_not_and_not φ₁ φ₂
    rw [norm_or_eq_not_and_not]
    exact ⟨fun h ↦ ih_pos
        (isPositive_iff_isPosBool.mpr (hpb.trans (isPositive_iff_isPosBool.mp h))),
      fun h ↦ ih_neg
        (isNegative_iff_isPosBool.mpr (hpb.trans (isNegative_iff_isPosBool.mp h)))⟩
  | .exists_ x φ₁, ψ, hqs, hψ, hfv => by
    obtain ⟨hx_gen₀, hqs₁⟩ := isQuantifierSafe_exists_iff.mp hqs
    have hψ'_norm : (Formula.and (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) ψ).IsNormalized
        sch := .and ((isNormalized_gen sch hvars φ₁).existsSet _) hψ
    have hψ'_fv := exists_aux_fv sch hvars hx_gen₀ hfv
    have hpos_φ₁ : φ₁.IsPositive := isPositive_of_mem_gen₀ hx_gen₀
    obtain ⟨ih_pos, _⟩ :=
      isNormalized_norm_aux sch hvars φ₁ _ hqs₁ hψ'_norm hψ'_fv
    rw [norm_exists_]; dsimp only
    refine ⟨fun _ ↦ .exists_ x (ih_pos hpos_φ₁), fun hneg ↦ ?_⟩
    exact ((isPositive_iff_not_isNegative.mp (isPositive_exists_iff.mpr hpos_φ₁)) hneg).elim
termination_by φ _ _ _ _ => φ.normRank
decreasing_by
  all_goals simp only [normRank]; omega

/-- Under `3 * δ r ≤ |X|`, if `φ` is quantifier-safe and positive, and `ψ` is normalized with
`FV(ψ) = FV(φ)`, then `norm(φ, ψ)` is normalized. -/
theorem isNormalized_norm_of_isPositive [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ ψ : Formula R δ X}
    (hqs : φ.IsQuantifierSafe) (hψ : ψ.IsNormalized sch) (hfv : ψ.fv = φ.fv)
    (hpos : φ.IsPositive) : (φ.norm sch ψ).IsNormalized sch :=
  (isNormalized_norm_aux sch hvars φ ψ hqs hψ hfv).1 hpos

/-- Under `3 * δ r ≤ |X|`, if `φ` is quantifier-safe and negative, and `ψ` is normalized with
`FV(ψ) = FV(φ)`, then `(norm(φ, ψ)).complement` is normalized. -/
theorem isNormalized_complement_norm_of_isNegative [Fintype X] [LinearOrder X]
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ ψ : Formula R δ X}
    (hqs : φ.IsQuantifierSafe) (hψ : ψ.IsNormalized sch) (hfv : ψ.fv = φ.fv)
    (hneg : φ.IsNegative) : (φ.norm sch ψ).complement.IsNormalized sch :=
  (isNormalized_norm_aux sch hvars φ ψ hqs hψ hfv).2 hneg

end NormDefAndInvariants

/-! ### Variable-equality preservation, generator bounds, and relative agreement -/

section NormSemanticLemmas

variable {R : Type*} {δ : R → ℕ} {X M : Type*}

private theorem eqvGen_mono_rel {r₁ r₂ : X → X → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {x y : X} (hxy : Relation.EqvGen r₁ x y) : Relation.EqvGen r₂ x y := by
  induction hxy with
  | rel a b hab => exact Relation.EqvGen.rel a b (h a b hab)
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans a b c ih₁ ih₂

private theorem eqvGen_or_eq_right {E : X → X → Prop} (hE : Equivalence E) {x y : X}
    (h : Relation.EqvGen (fun a b ↦ E a b ∨ a = b) x y) : E x y := by
  induction h with
  | rel a b hab => exact hab.elim id (fun heq ↦ heq ▸ hE.refl a)
  | refl a => exact hE.refl a
  | symm _ _ _ ih => exact hE.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact hE.trans ih₁ ih₂

private theorem eqvGen_or_eq_left {E : X → X → Prop} (hE : Equivalence E) {x y : X}
    (h : Relation.EqvGen (fun a b ↦ a = b ∨ E a b) x y) : E x y :=
  eqvGen_or_eq_right hE (eqvGen_mono_rel (fun _ _ h' ↦ h'.symm) h)

private theorem eqCoeqRel_norm_aux [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) :
    ∀ (φ ψ : Formula R δ X), φ.IsQuantifierSafe →
      (∀ {x y : X}, φ.eqRel x y → (φ.norm sch ψ).eqRel x y) ∧
      (∀ {x y : X}, φ.coeqRel x y → (φ.norm sch ψ).coeqRel x y)
  | .verum, _, _ =>
    ⟨fun h ↦ by rw [eqRel_verum] at h; exact h ▸ eqRel_refl _ _,
      fun h ↦ by rw [coeqRel_verum] at h; exact h ▸ coeqRel_refl _ _⟩
  | .rel _ _, _, _ =>
    ⟨fun h ↦ by rw [eqRel_rel] at h; exact h ▸ eqRel_refl _ _,
      fun h ↦ by rw [coeqRel_rel] at h; exact h ▸ coeqRel_refl _ _⟩
  | .eq x₁ x₂, ψ, _ => by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [coeqRel_eq] at h; exact h ▸ coeqRel_refl _ _⟩
    rw [norm_eq, eqRel_and]
    exact Relation.EqvGen.rel _ _ (Or.inr h)
  | .not φ₁, ψ, hqs => by
    obtain ⟨ih_eq, ih_coeq⟩ :=
      eqCoeqRel_norm_aux sch hvars φ₁ ψ (isQuantifierSafe_not_iff.mp hqs)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [norm_not, eqRel_complement]
      exact ih_coeq (by simpa using h)
    · rw [norm_not, coeqRel_complement]
      exact ih_eq (by simpa using h)
  | .and φ₁ φ₂, ψ, hqs => by
    obtain ⟨hqs₁, hqs₂⟩ := isQuantifierSafe_and_iff.mp hqs
    obtain ⟨ih₁_eq, ih₁_coeq⟩ :=
      eqCoeqRel_norm_aux sch hvars φ₁ (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁
    obtain ⟨ih₂_eq, ih₂_coeq⟩ :=
      eqCoeqRel_norm_aux sch hvars φ₂ (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂
    have hneg₁ := isNegated_norm_eq sch hvars (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁
    have hneg₂ := isNegated_norm_eq sch hvars (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂
    rw [norm_and]; dsimp only
    cases hb₁ : φ₁.isPosBool <;> cases hb₂ : φ₂.isPosBool
    · simp only [hb₁, Bool.not_false] at hneg₁
      simp only [hb₂, Bool.not_false] at hneg₂
      have hneg_and : (and φ₁ φ₂).IsNegative :=
        isNegative_and_iff.mpr ⟨isNegative_iff_isPosBool.mpr hb₁,
          isNegative_iff_isPosBool.mpr hb₂⟩
      rw [hneg₁, hneg₂]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [eqRel_eq_of_isNegative hneg_and] at h
        exact h ▸ eqRel_refl _ _
      · rw [coeqRel_and] at h
        rw [coeqRel_not, eqRel_or]
        exact ⟨eqRel_le_align _ ψ (by rw [eqRel_complement]; exact ih₁_coeq h.1),
          eqRel_le_align _ ψ (by rw [eqRel_complement]; exact ih₂_coeq h.2)⟩
    · simp only [hb₁, Bool.not_false] at hneg₁
      simp only [hb₂, Bool.not_true] at hneg₂
      have hneg₁' : φ₁.IsNegative := isNegative_iff_isPosBool.mpr hb₁
      have hpos_and : (and φ₁ φ₂).IsPositive :=
        isPositive_and_iff.mpr (Or.inr (isPositive_iff_isPosBool.mpr hb₂))
      rw [hneg₁, hneg₂]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [eqRel_and, eqRel_eq_of_isNegative hneg₁'] at h
        have h₂ := eqvGen_or_eq_left (equivalence_eqRel φ₂) h
        rw [eqRel_and]
        exact Relation.EqvGen.rel _ _ (Or.inl (eqRel_le_align _ ψ (ih₂_eq h₂)))
      · rw [coeqRel_eq_of_isPositive hpos_and] at h
        exact h ▸ coeqRel_refl _ _
    · simp only [hb₁, Bool.not_true] at hneg₁
      simp only [hb₂, Bool.not_false] at hneg₂
      have hneg₂' : φ₂.IsNegative := isNegative_iff_isPosBool.mpr hb₂
      have hpos_and : (and φ₁ φ₂).IsPositive :=
        isPositive_and_iff.mpr (Or.inl (isPositive_iff_isPosBool.mpr hb₁))
      rw [hneg₁, hneg₂]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [eqRel_and, eqRel_eq_of_isNegative hneg₂'] at h
        have h₁ := eqvGen_or_eq_right (equivalence_eqRel φ₁) h
        rw [eqRel_and]
        exact Relation.EqvGen.rel _ _ (Or.inl (eqRel_le_align _ ψ (ih₁_eq h₁)))
      · rw [coeqRel_eq_of_isPositive hpos_and] at h
        exact h ▸ coeqRel_refl _ _
    · simp only [hb₁, Bool.not_true] at hneg₁
      simp only [hb₂, Bool.not_true] at hneg₂
      have hpos_and : (and φ₁ φ₂).IsPositive :=
        isPositive_and_iff.mpr (Or.inl (isPositive_iff_isPosBool.mpr hb₁))
      rw [hneg₁, hneg₂]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [eqRel_and] at h ⊢
        exact eqvGen_mono_rel (fun _ _ hab ↦ hab.elim (Or.inl ∘ ih₁_eq) (Or.inr ∘ ih₂_eq)) h
      · rw [coeqRel_eq_of_isPositive hpos_and] at h
        exact h ▸ coeqRel_refl _ _
  | .or φ₁ φ₂, ψ, hqs => by
    obtain ⟨ih_eq, ih_coeq⟩ := eqCoeqRel_norm_aux sch hvars (not (and (not φ₁) (not φ₂))) ψ
      (isQuantifierSafe_not_and_not hqs)
    rw [norm_or_eq_not_and_not]
    exact ⟨fun h ↦ ih_eq (eqRel_or_eq_not_and_not φ₁ φ₂ ▸ h),
      fun h ↦ ih_coeq (coeqRel_or_eq_not_and_not φ₁ φ₂ ▸ h)⟩
  | .exists_ x φ₁, ψ, hqs => by
    obtain ⟨_, hqs₁⟩ := isQuantifierSafe_exists_iff.mp hqs
    obtain ⟨ih_eq, ih_coeq⟩ := eqCoeqRel_norm_aux sch hvars φ₁
      (.and (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) ψ) hqs₁
    rw [norm_exists_]; dsimp only
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [eqRel_exists_] at h ⊢
      exact eqvGen_mono_rel (fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨ha, hb, ih_eq hab⟩) h
    · rw [coeqRel_exists_] at h ⊢
      exact eqvGen_mono_rel (fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨ha, hb, ih_coeq hab⟩) h
termination_by φ _ _ => φ.normRank
decreasing_by
  all_goals simp only [normRank]; omega

/-- Under `3 * δ r ≤ |X|`, normalization preserves syntactic variable equality:
`eq(φ) ⊆ eq(norm(φ, ψ))` for any quantifier-safe formula `φ`. -/
theorem eqRel_le_norm [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X}
    (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe)
    {x y : X} (h : φ.eqRel x y) : (φ.norm sch ψ).eqRel x y :=
  (eqCoeqRel_norm_aux sch hvars φ ψ hqs).1 h

/-- Under `3 * δ r ≤ |X|`, normalization preserves syntactic variable coequality:
`coeq(φ) ⊆ coeq(norm(φ, ψ))` for any quantifier-safe formula `φ`. -/
theorem coeqRel_le_norm [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X}
    (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe)
    {x y : X} (h : φ.coeqRel x y) : (φ.norm sch ψ).coeqRel x y :=
  (eqCoeqRel_norm_aux sch hvars φ ψ hqs).2 h

/-- Under `3 * δ r ≤ |X|`, normalizing a quantifier-safe conjunction `φ₁ ∧ φ₂` stays within the
valuation set of its attached equality conjunction `φ₁ ≈_∧ φ₂`. -/
theorem eval_norm_and_subset_eqWedge [Fintype X] [LinearOrder X] (st : DBStructure R δ M)
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ₁ φ₂ : Formula R δ X} (ψ : Formula R δ X)
    (hqs : (Formula.and φ₁ φ₂).IsQuantifierSafe) :
    eval st ((Formula.and φ₁ φ₂).norm sch ψ) ⊆ eval st (eqWedge sch φ₁ φ₂) :=
  eval_subset_eqWedge_of_diag st sch fun _ _ hxy ↦
    eval_subset_diagSet_of_eqRel (eqRel_le_norm sch hvars ψ hqs hxy)

private theorem eval_norm_subset_gen_and_cogen [Fintype X] [LinearOrder X]
    (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) :
    ∀ (φ ψ : Formula R δ X), φ.IsQuantifierSafe →
      eval st (φ.norm sch ψ) ⊆ eval st (φ.gen sch) ∧
      (eval st (φ.norm sch ψ))ᶜ ⊆ eval st (φ.cogen sch)
  | .verum, _, _ => ⟨by simp, by simp⟩
  | .rel _ _, _, _ => ⟨by simp, by simp⟩
  | .eq _ _, _, _ => ⟨by simp, by simp⟩
  | .not φ₁, ψ, hqs => by
    obtain ⟨ih_gen, ih_cogen⟩ :=
      eval_norm_subset_gen_and_cogen st sch hvars φ₁ ψ (isQuantifierSafe_not_iff.mp hqs)
    rw [norm_not, eval_complement, compl_compl, gen_not, cogen_not]
    exact ⟨ih_cogen, ih_gen⟩
  | .and φ₁ φ₂, ψ, hqs => by
    obtain ⟨hqs₁, hqs₂⟩ := isQuantifierSafe_and_iff.mp hqs
    obtain ⟨ih₁_gen, ih₁_cogen⟩ :=
      eval_norm_subset_gen_and_cogen st sch hvars φ₁ (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁
    obtain ⟨ih₂_gen, ih₂_cogen⟩ :=
      eval_norm_subset_gen_and_cogen st sch hvars φ₂ (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂
    have hwedge := eval_norm_and_subset_eqWedge st sch hvars ψ hqs
    have hneg₁ := isNegated_norm_eq sch hvars (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁
    have hneg₂ := isNegated_norm_eq sch hvars (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂
    cases hb₁ : φ₁.isPosBool <;> cases hb₂ : φ₂.isPosBool
    · simp only [hb₁, Bool.not_false] at hneg₁
      simp only [hb₂, Bool.not_false] at hneg₂
      have hneg_and : (and φ₁ φ₂).IsNegative :=
        isNegative_and_iff.mpr ⟨isNegative_iff_isPosBool.mpr hb₁,
          isNegative_iff_isPosBool.mpr hb₂⟩
      refine ⟨by rw [eval_gen_of_isNegative st hneg_and]; exact Set.subset_univ _, ?_⟩
      rw [norm_and]; dsimp only
      rw [hneg₁, hneg₂, eval_not, compl_compl, eval_or, cogen_and]
      have h₁ : eval st (align (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).complement ψ) ⊆
          eval st (φ₁.cogen sch) :=
        (eval_align_subset st _ ψ).trans (by rw [eval_complement]; exact ih₁_cogen)
      have h₂ : eval st (align (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).complement ψ) ⊆
          eval st (φ₂.cogen sch) :=
        (eval_align_subset st _ ψ).trans (by rw [eval_complement]; exact ih₂_cogen)
      exact (Set.union_subset_union h₁ h₂).trans (union_eval_subset_orStar st _ _)
    · simp only [hb₁, Bool.not_false] at hneg₁
      simp only [hb₂, Bool.not_true] at hneg₂
      have hneg₁' : φ₁.IsNegative := isNegative_iff_isPosBool.mpr hb₁
      have hpos_and : (and φ₁ φ₂).IsPositive :=
        isPositive_and_iff.mpr (Or.inr (isPositive_iff_isPosBool.mpr hb₂))
      refine ⟨?_, by rw [eval_cogen_of_isPositive st hpos_and]; exact Set.subset_univ _⟩
      rw [eval_gen_and, eval_gen_of_isNegative st hneg₁', Set.univ_inter]
      refine Set.subset_inter ?_ hwedge
      rw [norm_and]; dsimp only
      rw [hneg₁, hneg₂, eval_and]
      exact Set.inter_subset_left.trans ((eval_align_subset st _ ψ).trans ih₂_gen)
    · simp only [hb₁, Bool.not_true] at hneg₁
      simp only [hb₂, Bool.not_false] at hneg₂
      have hneg₂' : φ₂.IsNegative := isNegative_iff_isPosBool.mpr hb₂
      have hpos_and : (and φ₁ φ₂).IsPositive :=
        isPositive_and_iff.mpr (Or.inl (isPositive_iff_isPosBool.mpr hb₁))
      refine ⟨?_, by rw [eval_cogen_of_isPositive st hpos_and]; exact Set.subset_univ _⟩
      rw [eval_gen_and, eval_gen_of_isNegative st hneg₂', Set.inter_univ]
      refine Set.subset_inter ?_ hwedge
      rw [norm_and]; dsimp only
      rw [hneg₁, hneg₂, eval_and]
      exact Set.inter_subset_left.trans ((eval_align_subset st _ ψ).trans ih₁_gen)
    · simp only [hb₁, Bool.not_true] at hneg₁
      simp only [hb₂, Bool.not_true] at hneg₂
      have hpos_and : (and φ₁ φ₂).IsPositive :=
        isPositive_and_iff.mpr (Or.inl (isPositive_iff_isPosBool.mpr hb₁))
      refine ⟨?_, by rw [eval_cogen_of_isPositive st hpos_and]; exact Set.subset_univ _⟩
      rw [eval_gen_and]
      refine Set.subset_inter ?_ hwedge
      rw [norm_and]; dsimp only
      rw [hneg₁, hneg₂, eval_and]
      exact Set.inter_subset_inter ih₁_gen ih₂_gen
  | .or φ₁ φ₂, ψ, hqs => by
    obtain ⟨ih_gen, ih_cogen⟩ :=
      eval_norm_subset_gen_and_cogen st sch hvars (not (and (not φ₁) (not φ₂))) ψ
        (isQuantifierSafe_not_and_not hqs)
    rw [norm_or_eq_not_and_not, gen_or_eq_not_and_not, cogen_or_eq_not_and_not]
    exact ⟨ih_gen, ih_cogen⟩
  | .exists_ x φ₁, ψ, hqs => by
    obtain ⟨_, hqs₁⟩ := isQuantifierSafe_exists_iff.mp hqs
    obtain ⟨ih_gen, ih_cogen⟩ := eval_norm_subset_gen_and_cogen st sch hvars φ₁
      (.and (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) ψ) hqs₁
    rw [norm_exists_]; dsimp only
    rw [eval_exists_, gen_exists_, eval_exists_, cogen_exists_, eval_exists_]
    exact ⟨cylOp_mono x ih_gen, (compl_cylOp_subset_cylOp_compl x _).trans (cylOp_mono x ih_cogen)⟩
termination_by φ _ _ => φ.normRank
decreasing_by
  all_goals simp only [normRank]; omega

/-- Under `3 * δ r ≤ |X|`, for every quantifier-safe formula `φ`,
`‖norm(φ, ψ)‖_M ⊆ ‖gen(φ)‖_M`. -/
theorem eval_norm_subset_gen [Fintype X] [LinearOrder X] (st : DBStructure R δ M)
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ : Formula R δ X} (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe) :
    eval st (φ.norm sch ψ) ⊆ eval st (φ.gen sch) :=
  (eval_norm_subset_gen_and_cogen st sch hvars φ ψ hqs).1

/-- Under `3 * δ r ≤ |X|`, for every quantifier-safe formula `φ`,
`(‖norm(φ, ψ)‖_M)ᶜ ⊆ ‖cogen(φ)‖_M`. -/
theorem compl_eval_norm_subset_cogen [Fintype X] [LinearOrder X] (st : DBStructure R δ M)
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ : Formula R δ X} (ψ : Formula R δ X) (hqs : φ.IsQuantifierSafe) :
    (eval st (φ.norm sch ψ))ᶜ ⊆ eval st (φ.cogen sch) :=
  (eval_norm_subset_gen_and_cogen st sch hvars φ ψ hqs).2

private theorem compl_inter_eq_of_inter_eq {U : Type*} {A B P : Set U}
    (h : A ∩ P = B ∩ P) : Aᶜ ∩ P = Bᶜ ∩ P := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_compl_iff]
  exact ⟨fun ⟨hna, hp⟩ ↦ ⟨fun hb ↦ hna ((Set.ext_iff.mp h v).mpr ⟨hb, hp⟩).1, hp⟩,
    fun ⟨hnb, hp⟩ ↦ ⟨fun ha ↦ hnb ((Set.ext_iff.mp h v).mp ⟨ha, hp⟩).1, hp⟩⟩

private theorem eval_norm_inter_aux [Fintype X] [LinearOrder X]
    (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) :
    ∀ (φ ψ : Formula R δ X), φ.IsQuantifierSafe → ψ.fv = φ.fv →
      eval st (φ.norm sch ψ) ∩ eval st ψ = eval st φ ∩ eval st ψ
  | .verum, _, _, _ => rfl
  | .rel r args, _, _, _ => by rw [norm_rel, sch.eval_renameAtom st r args]
  | .eq x₁ x₂, ψ, _, _ => by
    ext v
    simp only [norm_eq, eval_and, eval_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨hψ, heq⟩, _⟩ ↦ ⟨heq, hψ⟩, fun ⟨heq, hψ⟩ ↦ ⟨⟨hψ, heq⟩, hψ⟩⟩
  | .not φ₁, ψ, hqs, hfv => by
    have hfv₁ : ψ.fv = φ₁.fv := by simpa using hfv
    rw [norm_not, eval_complement, eval_not]
    exact compl_inter_eq_of_inter_eq
      (eval_norm_inter_aux st sch hvars φ₁ ψ (isQuantifierSafe_not_iff.mp hqs) hfv₁)
  | .and φ₁ φ₂, ψ, hqs, hfv => by
    obtain ⟨hqs₁, hqs₂⟩ := isQuantifierSafe_and_iff.mp hqs
    obtain ⟨hsub₁, hsub₂, hfv₁, hfv₂⟩ := and_sub_fv_existsSet hfv
    have ih₁ := eval_norm_inter_aux st sch hvars φ₁ (existsSet (ψ.fv \ φ₁.fv) ψ) hqs₁ hfv₁
    have ih₂ := eval_norm_inter_aux st sch hvars φ₂ (existsSet (ψ.fv \ φ₂.fv) ψ) hqs₂ hfv₂
    have hψ_sub₁ : eval st ψ ⊆ eval st (existsSet (ψ.fv \ φ₁.fv) ψ) := by
      rw [eval_existsSet]; exact subset_cylOpSet _ _
    have hψ_sub₂ : eval st ψ ⊆ eval st (existsSet (ψ.fv \ φ₂.fv) ψ) := by
      rw [eval_existsSet]; exact subset_cylOpSet _ _
    have hα₁_ψ : eval st (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)) ∩ eval st ψ =
        eval st φ₁ ∩ eval st ψ := by
      calc eval st (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)) ∩ eval st ψ
          = (eval st (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)) ∩
              eval st (existsSet (ψ.fv \ φ₁.fv) ψ)) ∩ eval st ψ := by
            rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hψ_sub₁]
        _ = (eval st φ₁ ∩ eval st (existsSet (ψ.fv \ φ₁.fv) ψ)) ∩ eval st ψ := by rw [ih₁]
        _ = eval st φ₁ ∩ eval st ψ := by
            rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hψ_sub₁]
    have hα₂_ψ : eval st (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)) ∩ eval st ψ =
        eval st φ₂ ∩ eval st ψ := by
      calc eval st (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)) ∩ eval st ψ
          = (eval st (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)) ∩
              eval st (existsSet (ψ.fv \ φ₂.fv) ψ)) ∩ eval st ψ := by
            rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hψ_sub₂]
        _ = (eval st φ₂ ∩ eval st (existsSet (ψ.fv \ φ₂.fv) ψ)) ∩ eval st ψ := by rw [ih₂]
        _ = eval st φ₂ ∩ eval st ψ := by
            rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hψ_sub₂]
    have hα₁_fv := fv_norm sch hvars hqs₁ hfv₁
    have hα₂_fv := fv_norm sch hvars hqs₂ hfv₂
    have hal₁ := eval_align_inter st (ψ := ψ) (by rw [hα₁_fv]; exact hsub₁)
    have hal₂ := eval_align_inter st (ψ := ψ) (by rw [hα₂_fv]; exact hsub₂)
    have halc₁ := eval_align_inter st (ψ := ψ) (φ := (φ₁.norm sch _).complement)
      (by rw [fv_complement, hα₁_fv]; exact hsub₁)
    have halc₂ := eval_align_inter st (ψ := ψ) (φ := (φ₂.norm sch _).complement)
      (by rw [fv_complement, hα₂_fv]; exact hsub₂)
    have hc₁_ψ : (eval st (align (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).complement ψ))ᶜ ∩
        eval st ψ = eval st φ₁ ∩ eval st ψ := by
      have htmp := compl_inter_eq_of_inter_eq
        (halc₁.trans ((eval_complement st _ ▸ compl_inter_eq_of_inter_eq hα₁_ψ)))
      simpa using htmp
    have hc₂_ψ : (eval st (align (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).complement ψ))ᶜ ∩
        eval st ψ = eval st φ₂ ∩ eval st ψ := by
      have htmp := compl_inter_eq_of_inter_eq
        (halc₂.trans ((eval_complement st _ ▸ compl_inter_eq_of_inter_eq hα₂_ψ)))
      simpa using htmp
    rw [norm_and]; dsimp only
    cases (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).isNegated <;>
      cases (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).isNegated
    · calc eval st (.and _ _) ∩ eval st ψ
          = (eval st (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)) ∩ eval st ψ) ∩
              (eval st (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)) ∩ eval st ψ) := by
            ext v; simp [and_assoc]
        _ = (eval st φ₁ ∩ eval st ψ) ∩ (eval st φ₂ ∩ eval st ψ) := by rw [hα₁_ψ, hα₂_ψ]
        _ = eval st (and φ₁ φ₂) ∩ eval st ψ := by ext v; simp [and_assoc]
    · calc eval st (.and _ (.not _)) ∩ eval st ψ
          = (eval st (align (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)) ψ) ∩ eval st ψ) ∩
              ((eval st (align (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).complement ψ))ᶜ ∩
                eval st ψ) := by
            ext v; simp [and_assoc]
        _ = (eval st φ₁ ∩ eval st ψ) ∩ (eval st φ₂ ∩ eval st ψ) := by
            rw [hal₁, hα₁_ψ, hc₂_ψ]
        _ = eval st (and φ₁ φ₂) ∩ eval st ψ := by ext v; simp [and_assoc]
    · calc eval st (.and _ (.not _)) ∩ eval st ψ
          = (eval st (align (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)) ψ) ∩ eval st ψ) ∩
              ((eval st (align (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).complement ψ))ᶜ ∩
                eval st ψ) := by
            ext v; simp [and_assoc]
        _ = (eval st φ₂ ∩ eval st ψ) ∩ (eval st φ₁ ∩ eval st ψ) := by
            rw [hal₂, hα₂_ψ, hc₁_ψ]
        _ = eval st (and φ₁ φ₂) ∩ eval st ψ := by ext v; simp [and_comm, and_left_comm, and_assoc]
    · calc eval st (.not (.or _ _)) ∩ eval st ψ
          = ((eval st (align (φ₁.norm sch (existsSet (ψ.fv \ φ₁.fv) ψ)).complement ψ))ᶜ ∩
              eval st ψ) ∩
            ((eval st (align (φ₂.norm sch (existsSet (ψ.fv \ φ₂.fv) ψ)).complement ψ))ᶜ ∩
              eval st ψ) := by
            ext v; simp [and_assoc]
        _ = (eval st φ₁ ∩ eval st ψ) ∩ (eval st φ₂ ∩ eval st ψ) := by rw [hc₁_ψ, hc₂_ψ]
        _ = eval st (and φ₁ φ₂) ∩ eval st ψ := by ext v; simp [and_assoc]
  | .or φ₁ φ₂, ψ, hqs, hfv => by
    have hfv' : ψ.fv = (not (and (not φ₁) (not φ₂))).fv := by simpa using hfv
    have ih := eval_norm_inter_aux st sch hvars (not (and (not φ₁) (not φ₂))) ψ
      (isQuantifierSafe_not_and_not hqs) hfv'
    have hor : eval st (not (and (not φ₁) (not φ₂))) = eval st (or φ₁ φ₂) := by ext v; simp
    rw [norm_or_eq_not_and_not, ih, hor]
  | .exists_ x φ₁, ψ, hqs, hfv => by
    obtain ⟨hx_gen₀, hqs₁⟩ := isQuantifierSafe_exists_iff.mp hqs
    let ψ' := Formula.and (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) ψ
    have hψ'_fv : ψ'.fv = φ₁.fv := exists_aux_fv sch hvars hx_gen₀ hfv
    have ih := eval_norm_inter_aux st sch hvars φ₁ ψ' hqs₁ hψ'_fv
    have hxψ : x ∉ ψ.fv := by rw [hfv, fv_exists_]; exact Finset.notMem_erase x φ₁.fv
    have hcyl_ψ : cylOp x (eval st ψ) = eval st ψ := cylOp_eval_of_not_mem_fv st hxψ
    have hsub_φ₁ : eval st φ₁ ⊆
        eval st (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) := by
      rw [eval_existsSet]
      exact (eval_subset_eval_gen st sch φ₁).trans (subset_cylOpSet _ _)
    have hsub_norm : eval st (φ₁.norm sch ψ') ⊆
        eval st (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch)) := by
      rw [eval_existsSet]
      exact (eval_norm_subset_gen st sch hvars ψ' hqs₁).trans (subset_cylOpSet _ _)
    have hcore : eval st (φ₁.norm sch ψ') ∩ eval st ψ = eval st φ₁ ∩ eval st ψ := by
      calc eval st (φ₁.norm sch ψ') ∩ eval st ψ
          = (eval st (φ₁.norm sch ψ') ∩
              eval st (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch))) ∩ eval st ψ := by
            rw [Set.inter_eq_self_of_subset_left hsub_norm]
        _ = eval st (φ₁.norm sch ψ') ∩ eval st ψ' := by
            dsimp only [ψ']; rw [eval_and, Set.inter_assoc]
        _ = eval st φ₁ ∩ eval st ψ' := ih
        _ = (eval st φ₁ ∩
              eval st (existsSet ((φ₁.gen sch).fv.erase x) (φ₁.gen sch))) ∩ eval st ψ := by
            dsimp only [ψ']; rw [eval_and, Set.inter_assoc]
        _ = eval st φ₁ ∩ eval st ψ := by
            rw [Set.inter_eq_self_of_subset_left hsub_φ₁]
    rw [norm_exists_]; dsimp only
    change eval st (.exists_ x (φ₁.norm sch ψ')) ∩ eval st ψ = _
    rw [eval_exists_, eval_exists_]
    calc cylOp x (eval st (φ₁.norm sch ψ')) ∩ eval st ψ
        = cylOp x (eval st (φ₁.norm sch ψ')) ∩ cylOp x (eval st ψ) := by rw [hcyl_ψ]
      _ = cylOp x (eval st (φ₁.norm sch ψ') ∩ cylOp x (eval st ψ)) :=
          (cylOp_inter_cylOp x _ _).symm
      _ = cylOp x (eval st (φ₁.norm sch ψ') ∩ eval st ψ) := by rw [hcyl_ψ]
      _ = cylOp x (eval st φ₁ ∩ eval st ψ) := by rw [hcore]
      _ = cylOp x (eval st φ₁ ∩ cylOp x (eval st ψ)) :=
          congrArg (fun W ↦ cylOp x (eval st φ₁ ∩ W)) hcyl_ψ.symm
      _ = cylOp x (eval st φ₁) ∩ cylOp x (eval st ψ) := cylOp_inter_cylOp x _ _
      _ = cylOp x (eval st φ₁) ∩ eval st ψ := by rw [hcyl_ψ]
termination_by φ _ _ _ => φ.normRank
decreasing_by
  all_goals simp only [normRank]; omega

/-- Under `3 * δ r ≤ |X|`, for any quantifier-safe formula `φ` and any formula `ψ` with
`FV(ψ) = FV(φ)`, `‖norm(φ, ψ)‖_M ∩ ‖ψ‖_M = ‖φ‖_M ∩ ‖ψ‖_M`. -/
theorem eval_norm_inter_of_isQuantifierSafe [Fintype X] [LinearOrder X]
    (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ ψ : Formula R δ X}
    (hqs : φ.IsQuantifierSafe) (hfv : ψ.fv = φ.fv) :
    eval st (φ.norm sch ψ) ∩ eval st ψ = eval st φ ∩ eval st ψ :=
  eval_norm_inter_aux st sch hvars φ ψ hqs hfv

/-- Under `3 * δ r ≤ |X|`, normalizing any allowed formula `φ` against `ψ` with `FV(ψ) = FV(φ)`
agrees with `φ` inside `‖ψ‖_M`. -/
theorem eval_norm_inter [Fintype X] [LinearOrder X] (st : DBStructure R δ M)
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ ψ : Formula R δ X} (hφ : φ.IsAllowed) (hfv : ψ.fv = φ.fv) :
    eval st (φ.norm sch ψ) ∩ eval st ψ = eval st φ ∩ eval st ψ :=
  eval_norm_inter_of_isQuantifierSafe st sch hvars (isAllowed_iff.mp hφ).2 hfv

end NormSemanticLemmas

/-! ### Top-level normalisation, constructive translation, and domain independence -/

section TopLevelNormalisation

variable {R : Type*} {δ : R → ℕ} {X M : Type*} [Fintype X] [LinearOrder X]

/-- Raw top-level normalisation `norm(φ, gen(φ))` of a formula `φ` relative to `sch`. -/
noncomputable def rawNormalisation (sch : DBScheme R δ X) (φ : Formula R δ X) :
    Formula R δ X :=
  φ.norm sch (φ.gen sch)

/-- Definitional expansion of `Formula.rawNormalisation`. -/
theorem rawNormalisation_def (sch : DBScheme R δ X) (φ : Formula R δ X) :
    φ.rawNormalisation sch = φ.norm sch (φ.gen sch) := by rfl

/-- Top-level normalisation of `φ`, wrapping a top-level negated sentence `¬β` as `1 ∧ ¬β` so
the output satisfies `IsNormalized sch` for every allowed formula `φ` (including negative
allowed sentences). -/
noncomputable def normalisation (sch : DBScheme R δ X) (φ : Formula R δ X) :
    Formula R δ X :=
  match φ.rawNormalisation sch with
  | .not β => .and .verum (.not β)
  | α => α

/-- Definitional expansion of `Formula.normalisation`. -/
theorem normalisation_def (sch : DBScheme R δ X) (φ : Formula R δ X) :
    φ.normalisation sch =
      match φ.rawNormalisation sch with
      | .not β => .and .verum (.not β)
      | α => α := by rfl

/-- Under `3 * δ r ≤ |X|`, `‖rawNormalisation(φ)‖_M = ‖φ‖_M` for every allowed formula `φ`. -/
theorem eval_rawNormalisation (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    eval st (φ.rawNormalisation sch) = eval st φ := by
  obtain ⟨hfv_gen₀, hqs⟩ := isAllowed_iff.mp hφ
  have hgen_fv : (φ.gen sch).fv = φ.fv := (fv_gen sch hvars φ).trans hfv_gen₀.symm
  calc eval st (φ.rawNormalisation sch)
      = eval st (φ.norm sch (φ.gen sch)) ∩ eval st (φ.gen sch) :=
        (Set.inter_eq_self_of_subset_left
          (eval_norm_subset_gen st sch hvars (φ.gen sch) hqs)).symm
    _ = eval st φ ∩ eval st (φ.gen sch) := eval_norm_inter st sch hvars hφ hgen_fv
    _ = eval st φ := Set.inter_eq_self_of_subset_left (eval_subset_eval_gen st sch φ)

/-- Under `3 * δ r ≤ |X|`, `‖normalisation(φ)‖_M = ‖φ‖_M` for every allowed formula `φ`. -/
theorem eval_normalisation (st : DBStructure R δ M) (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    eval st (φ.normalisation sch) = eval st φ := by
  rw [normalisation_def, ← eval_rawNormalisation st sch hvars hφ]
  cases φ.rawNormalisation sch <;> simp

/-- Every allowed formula `φ` (under `3 * δ r ≤ |X|`) is semantically equivalent to its raw
normalisation `norm(φ, gen(φ))`. -/
theorem semEquiv_rawNormalisation (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    φ.SemEquiv (φ.rawNormalisation sch) :=
  semEquiv_iff.mpr fun _ db ↦ (eval_rawNormalisation db.toStructure sch hvars hφ).symm

/-- Every allowed formula `φ` (under `3 * δ r ≤ |X|`) is semantically equivalent to its
normalisation. -/
theorem semEquiv_normalisation (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    φ.SemEquiv (φ.normalisation sch) :=
  semEquiv_iff.mpr fun _ db ↦ (eval_normalisation db.toStructure sch hvars hφ).symm

/-- Free variables of `normalisation(φ)` equal `FV(φ)` for every allowed formula `φ` under
`3 * δ r ≤ |X|`. -/
theorem fv_normalisation (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    (φ.normalisation sch).fv = φ.fv := by
  obtain ⟨hfv_gen₀, hqs⟩ := isAllowed_iff.mp hφ
  have hgen_fv : (φ.gen sch).fv = φ.fv := (fv_gen sch hvars φ).trans hfv_gen₀.symm
  have hraw_fv : (φ.rawNormalisation sch).fv = φ.fv := fv_norm sch hvars hqs hgen_fv
  rw [normalisation_def]
  cases hraw : φ.rawNormalisation sch with
  | not β =>
    rw [fv_and, fv_verum, Finset.empty_union]
    rwa [hraw] at hraw_fv
  | verum | rel _ _ | eq _ _ | and _ _ | or _ _ | exists_ _ _ =>
    rwa [hraw] at hraw_fv

/-- Under `3 * δ r ≤ |X|`, `normalisation(φ)` is in normalized form (`IsNormalized sch`) for
every allowed formula `φ`. -/
theorem isNormalized_normalisation (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    (φ.normalisation sch).IsNormalized sch := by
  obtain ⟨hfv_gen₀, hqs⟩ := isAllowed_iff.mp hφ
  have hgen_norm : (φ.gen sch).IsNormalized sch := isNormalized_gen sch hvars φ
  have hgen_fv : (φ.gen sch).fv = φ.fv := (fv_gen sch hvars φ).trans hfv_gen₀.symm
  rcases isPositive_or_isNegative φ with hpos | hneg
  · have hraw_norm : (φ.rawNormalisation sch).IsNormalized sch :=
      isNormalized_norm_of_isPositive sch hvars hqs hgen_norm hgen_fv hpos
    have hnot_neg := hraw_norm.isNegated_eq_false
    rw [normalisation_def]
    cases hraw : φ.rawNormalisation sch with
    | not β => simp [hraw] at hnot_neg
    | _ => simpa [hraw] using hraw_norm
  · have hcomp_norm : (φ.rawNormalisation sch).complement.IsNormalized sch :=
      isNormalized_complement_norm_of_isNegative sch hvars hqs hgen_norm hgen_fv hneg
    have hraw_neg : (φ.rawNormalisation sch).isNegated = true := by
      rw [rawNormalisation_def, isNegated_norm_eq sch hvars (φ.gen sch) hqs,
        isNegative_iff_isPosBool.mp hneg, Bool.not_false]
    have hfv_emp : φ.fv = ∅ := hfv_gen₀.trans (gen₀_eq_empty_of_isNegative hneg)
    have hraw_fv : (φ.rawNormalisation sch).fv = ∅ :=
      (fv_norm sch hvars hqs hgen_fv).trans hfv_emp
    rw [normalisation_def]
    cases hraw : φ.rawNormalisation sch with
    | not β =>
      simp only [hraw, complement_not] at hcomp_norm
      simp only [hraw, fv_not] at hraw_fv
      exact .and_not .verum hcomp_norm (by simp [hraw_fv])
    | verum | rel _ _ | eq _ _ | and _ _ | or _ _ | exists_ _ _ =>
      simp [hraw] at hraw_neg

/-- Constructive translation mapping an allowed formula `φ` to a relational expression over
`sch` via `expr(normalisation(φ))`. -/
noncomputable def allowedToRelExpr (sch : DBScheme R δ X) (φ : Formula R δ X) : RelExpr sch :=
  normToRelExpr sch (φ.normalisation sch)

/-- Definitional expansion of `Formula.allowedToRelExpr`. -/
theorem allowedToRelExpr_def (sch : DBScheme R δ X) (φ : Formula R δ X) :
    φ.allowedToRelExpr sch = normToRelExpr sch (φ.normalisation sch) := by rfl

/-- Under `3 * δ r ≤ |X|`, `φ.allowedToRelExpr sch` is well-formed for every allowed formula `φ`. -/
theorem isWellFormed_allowedToRelExpr (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    (φ.allowedToRelExpr sch).IsWellFormed :=
  isWellFormed_normToRelExpr (isNormalized_normalisation sch hvars hφ)

/-- Under `3 * δ r ≤ |X|`, the scheme of `φ.allowedToRelExpr sch` equals `FV(φ)` for every allowed
formula `φ`. -/
theorem scheme_allowedToRelExpr (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    (φ.allowedToRelExpr sch).scheme = φ.fv :=
  (scheme_normToRelExpr (isNormalized_normalisation sch hvars hφ)).trans
    (fv_normalisation sch hvars hφ)

/-- Under `3 * δ r ≤ |X|`, `φ.allowedToRelExpr sch` is semantically equivalent to `φ` for every
allowed formula `φ`. -/
theorem semEquivFormula_allowedToRelExpr (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    (φ.allowedToRelExpr sch).SemEquivFormula φ :=
  RelExpr.semEquivFormula_iff.mpr fun _ db ↦
    (imliEmbed_eval_normToRelExpr db.toStructure
      (isNormalized_normalisation sch hvars hφ)).trans
      (eval_normalisation db.toStructure sch hvars hφ)

/-- Every allowed formula `φ` (under `3 * δ r ≤ |X|`) is semantically equivalent to a well-formed
relational expression whose scheme equals `FV(φ)`. -/
theorem exists_wellFormed_relExpr_of_isAllowed (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    ∃ E : RelExpr sch, E.IsWellFormed ∧ E.scheme = φ.fv ∧ E.SemEquivFormula φ :=
  ⟨φ.allowedToRelExpr sch, isWellFormed_allowedToRelExpr sch hvars hφ,
    scheme_allowedToRelExpr sch hvars hφ, semEquivFormula_allowedToRelExpr sch hvars hφ⟩

private def schemeOfVarBound (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) : DBScheme R δ X where
  vars r := by
    let L := (Finset.univ : Finset X).sort (· ≤ ·)
    have hlen : δ r ≤ L.length := by
      have h3 := hvars r
      have hc : L.length = Fintype.card X := by simp [L, Finset.length_sort]
      omega
    exact ⟨fun i ↦ L[i.1]'(Nat.lt_of_lt_of_le i.2 hlen),
      fun _ _ hij ↦ Fin.ext
        ((((Finset.univ : Finset X).sort_nodup (· ≤ ·)).getElem_inj_iff).mp hij)⟩

/-- Every allowed formula over `(R, δ, X)` (under the standing variable bound `3 * δ r ≤ |X|`)
is domain independent. -/
theorem isDomainIndependent_of_isAllowed (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ : Formula R δ X} (hφ : φ.IsAllowed) : φ.IsDomainIndependent := by
  let sch := schemeOfVarBound hvars
  exact RelExpr.isDomainIndependent_of_semEquivFormula
    (semEquivFormula_allowedToRelExpr sch hvars hφ)
    (scheme_allowedToRelExpr sch hvars hφ).symm.subset

end TopLevelNormalisation

end Formula

/-! ### Converse translation to allowed formulas and two-way relational completeness -/

section ConverseAndCompleteness

private theorem isAllowed_foldr_exists {R : Type*} {δ : R → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] :
    ∀ (L : List X) {φ : Formula R δ X},
      L.Nodup → (∀ x ∈ L, x ∈ φ.fv) → φ.IsAllowed →
      (L.foldr Formula.exists_ φ).IsAllowed ∧
        (L.foldr Formula.exists_ φ).fv = φ.fv \ L.toFinset
  | [], _, _, _, hφ => ⟨hφ, by simp⟩
  | a :: L', φ, hnodup, hmem, hφ => by
    obtain ⟨ha_not_L', hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hψ_all, hψ_fv⟩ := isAllowed_foldr_exists L' hnodup'
      (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hφ
    obtain ⟨hψ_fv_eq, hψ_qs⟩ := Formula.isAllowed_iff.mp hψ_all
    have ha_ψ : a ∈ (L'.foldr Formula.exists_ φ).fv := by
      rw [hψ_fv, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨hmem a List.mem_cons_self, ha_not_L'⟩
    have ha_gen₀ : a ∈ (L'.foldr Formula.exists_ φ).gen₀ := hψ_fv_eq ▸ ha_ψ
    refine ⟨Formula.isAllowed_iff.mpr ⟨by simp [hψ_fv_eq],
        Formula.isQuantifierSafe_exists_iff.mpr ⟨ha_gen₀, hψ_qs⟩⟩, ?_⟩
    simp [hψ_fv, Finset.sdiff_insert, Finset.erase_eq]

private theorem isAllowed_existsSet_of_subset {R : Type*} {δ : R → ℕ} {X : Type*}
    [Fintype X] [LinearOrder X] {S : Finset X} {φ : Formula R δ X}
    (hφ : φ.IsAllowed) (hsub : S ⊆ φ.fv) :
    (Formula.existsSet S φ).IsAllowed := by
  rw [Formula.existsSet_def]
  exact (isAllowed_foldr_exists (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
    (fun x hx ↦ hsub ((Finset.mem_sort (· ≤ ·)).mp hx)) hφ).1

private theorem isAllowed_and_eq_of_mem {R : Type*} {δ : R → ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] {φ : Formula R δ X} {x y : X}
    (hφ : φ.IsAllowed) (hx : x ∈ φ.fv) :
    (Formula.and φ (.eq x y)).IsAllowed := by
  obtain ⟨hfv_gen₀, hqs⟩ := Formula.isAllowed_iff.mp hφ
  refine Formula.isAllowed_iff_fv_subset_gen₀.mpr
    ⟨fun z hz ↦ ?_, Formula.isQuantifierSafe_and_iff.mpr ⟨hqs, Formula.isQuantifierSafe_eq x y⟩⟩
  rw [Formula.gen₀_and, Formula.gen₀_eq, Finset.union_empty, mem_equivClosureSet]
  rw [Formula.fv_and, Formula.fv_eq] at hz
  rcases Finset.mem_union.mp hz with hz_φ | hz_eq
  · exact ⟨z, hfv_gen₀ ▸ hz_φ, Formula.eqRel_refl _ z⟩
  · rcases Finset.mem_insert.mp hz_eq with rfl | hzy
    · exact ⟨z, hfv_gen₀ ▸ hx, Formula.eqRel_refl _ z⟩
    · rcases Finset.mem_singleton.mp hzy with rfl
      have hxy : (Formula.and φ (.eq x z)).eqRel x z := by
        rw [Formula.eqRel_and]
        exact Relation.EqvGen.rel x z
          (Or.inr (Formula.eqRel_eq_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      exact ⟨x, hfv_gen₀ ▸ hx, hxy⟩

namespace RelExpr

variable {R : Type*} {δ : R → ℕ} {X : Type*} [Fintype X] [LinearOrder X]
  {sch : DBScheme R δ X}

/-- For every well-formed relational expression `E`, its canonical formula translation
`E.toFormula` is an allowed formula (`IsAllowed`). -/
theorem isAllowed_toFormula {E : RelExpr sch} (hE : E.IsWellFormed) :
    E.toFormula.IsAllowed := by
  induction E with
  | dee => rw [toFormula_dee]; exact Formula.isAllowed_verum
  | rel r => rw [toFormula_rel]; exact Formula.isAllowed_rel r (sch.vars r)
  | union E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_union_iff.mp hE with ⟨h₁, h₂, hsch⟩
    obtain ⟨hfv₁, hqs₁⟩ := Formula.isAllowed_iff.mp (ih₁ h₁)
    obtain ⟨hfv₂, hqs₂⟩ := Formula.isAllowed_iff.mp (ih₂ h₂)
    have heq_fv : E₁.toFormula.fv = E₂.toFormula.fv :=
      (fv_toFormula h₁).trans (hsch.trans (fv_toFormula h₂).symm)
    rw [toFormula_union]
    exact Formula.isAllowed_iff.mpr
      ⟨by simp [← hfv₁, ← hfv₂, heq_fv], Formula.isQuantifierSafe_or_iff.mpr ⟨hqs₁, hqs₂⟩⟩
  | diff E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_diff_iff.mp hE with ⟨h₁, h₂, hsch⟩
    obtain ⟨hfv₁, hqs₁⟩ := Formula.isAllowed_iff.mp (ih₁ h₁)
    obtain ⟨_, hqs₂⟩ := Formula.isAllowed_iff.mp (ih₂ h₂)
    have heq_fv : E₁.toFormula.fv = E₂.toFormula.fv :=
      (fv_toFormula h₁).trans (hsch.trans (fv_toFormula h₂).symm)
    refine Formula.isAllowed_iff_fv_subset_gen₀.mpr ⟨fun z hz ↦ ?_, ?_⟩
    · have hz₁ : z ∈ E₁.toFormula.gen₀ := by
        rw [← hfv₁]
        simpa [heq_fv] using hz
      rw [toFormula_diff, Formula.gen₀_and]
      exact subset_equivClosureSet (Formula.eqRel_refl _) _ (Finset.mem_union_left _ hz₁)
    · rw [toFormula_diff]
      exact Formula.isQuantifierSafe_and_iff.mpr ⟨hqs₁, Formula.isQuantifierSafe_not_iff.mpr hqs₂⟩
  | join E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_join_iff.mp hE with ⟨h₁, h₂⟩
    obtain ⟨hfv₁, hqs₁⟩ := Formula.isAllowed_iff.mp (ih₁ h₁)
    obtain ⟨hfv₂, hqs₂⟩ := Formula.isAllowed_iff.mp (ih₂ h₂)
    refine Formula.isAllowed_iff_fv_subset_gen₀.mpr ⟨fun z hz ↦ ?_, ?_⟩
    · rw [toFormula_join, Formula.fv_and, hfv₁, hfv₂] at hz
      rw [toFormula_join, Formula.gen₀_and]
      exact subset_equivClosureSet (Formula.eqRel_refl _) _ hz
    · rw [toFormula_join]
      exact Formula.isQuantifierSafe_and_iff.mpr ⟨hqs₁, hqs₂⟩
  | proj S' E ih =>
    rcases isWellFormed_proj_iff.mp hE with ⟨h₁, _⟩
    rw [toFormula_proj]
    exact isAllowed_existsSet_of_subset (ih h₁) (by rw [fv_toFormula h₁]; exact Finset.sdiff_subset)
  | selectEq x₁ x₂ E ih =>
    rcases isWellFormed_selectEq_iff.mp hE with ⟨h₁, hx₁, _⟩
    rw [toFormula_selectEq]
    exact isAllowed_and_eq_of_mem (ih h₁) ((fv_toFormula h₁).symm ▸ hx₁)
  | rename x y E ih =>
    rcases isWellFormed_rename_iff.mp hE with ⟨h₁, hx, _⟩
    rw [toFormula_rename, Formula.substVar_def]
    have hand := isAllowed_and_eq_of_mem (ih h₁) (y := y) ((fv_toFormula h₁).symm ▸ hx)
    obtain ⟨hfv_and, hqs_and⟩ := Formula.isAllowed_iff.mp hand
    have hx_gen₀ : x ∈ (Formula.and E.toFormula (.eq x y)).gen₀ := by
      rw [← hfv_and]; simp
    exact Formula.isAllowed_iff.mpr
      ⟨by simp [hfv_and], Formula.isQuantifierSafe_exists_iff.mpr ⟨hx_gen₀, hqs_and⟩⟩

/-- Every well-formed relational expression `E` has a semantically equivalent allowed formula with
free variables equal to `E.scheme`. -/
theorem exists_allowed_semEquivFormula {E : RelExpr sch} (hE : E.IsWellFormed) :
    ∃ φ : Formula R δ X, φ.IsAllowed ∧ φ.fv = E.scheme ∧ E.SemEquivFormula φ :=
  ⟨E.toFormula, isAllowed_toFormula hE, fv_toFormula hE, semEquivFormula_toFormula hE⟩

end RelExpr

/-- Two-way completeness of relational algebra with respect to Gelder–Topor allowed formulas:
under `3 * δ r ≤ |X|`, a first-order formula `φ` is semantically equivalent to a well-formed
relational expression of scheme `FV(φ)` if and only if `φ` is semantically equivalent to an
allowed formula with free variables `FV(φ)`. -/
theorem completeness_of_relational_algebra {R : Type*} {δ : R → ℕ} {X : Type*}
    [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X) (φ : Formula R δ X) :
    (∃ E : RelExpr sch, E.IsWellFormed ∧ E.scheme = φ.fv ∧ E.SemEquivFormula φ) ↔
      ∃ ψ : Formula R δ X, ψ.IsAllowed ∧ ψ.fv = φ.fv ∧ φ.SemEquiv ψ := by
  constructor
  · rintro ⟨E, hE, hsch, hEq⟩
    refine ⟨E.toFormula, RelExpr.isAllowed_toFormula hE,
      (RelExpr.fv_toFormula hE).trans hsch, Formula.semEquiv_iff.mpr fun U db ↦ ?_⟩
    rw [← RelExpr.semEquivFormula_iff.mp hEq U db, RelExpr.eval_toFormula db.toStructure hE]
  · rintro ⟨ψ, hψ, hfv, hsem⟩
    refine ⟨ψ.allowedToRelExpr sch, ψ.isWellFormed_allowedToRelExpr sch hvars hψ,
      (ψ.scheme_allowedToRelExpr sch hvars hψ).trans hfv,
      RelExpr.semEquivFormula_iff.mpr fun U db ↦ ?_⟩
    exact (RelExpr.semEquivFormula_iff.mp
      (ψ.semEquivFormula_allowedToRelExpr sch hvars hψ) U db).trans
      (Formula.semEquiv_iff.mp hsem U db).symm

end ConverseAndCompleteness

/-! ### Concrete intended-domain witness: relational division -/

section RelationalDivisionWitness

/-- Two-symbol relational signature `{s, r}` for relational division (`s` binary, `r` unary). -/
inductive DivRelSym : Type where
  /-- Dividend binary relation `s(x, y)`. -/
  | s : DivRelSym
  /-- Divisor unary relation `r(y)`. -/
  | r : DivRelSym
  deriving DecidableEq

/-- Finite enumeration instance on `DivRelSym`. -/
instance instFintypeDivRelSym : Fintype DivRelSym where
  elems := {.s, .r}
  complete x := by cases x <;> simp

/-- Arity assignment `δ(s) = 2`, `δ(r) = 1` for relational division. -/
abbrev divArity : DivRelSym → ℕ
  | .s => 2
  | .r => 1

/-- Variable universe `Fin 6` satisfies `3 * divArity sym ≤ |Fin 6|` for all `sym : DivRelSym`. -/
theorem divArity_var_bound :
    ∀ sym : DivRelSym, 3 * divArity sym ≤ Fintype.card (Fin 6)
  | .s => by decide
  | .r => by decide

/-- Canonical database scheme assigning `s(x₀, x₁)` and `r(x₁)` in `Fin 6`. -/
def divScheme : DBScheme DivRelSym divArity (Fin 6) where
  vars
    | .s => ⟨![0, 1], fun i j hij ↦ by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => simp at hij
        | ⟨n + 2, h⟩, _ | _, ⟨n + 2, h⟩ => dsimp only [divArity] at h; omega⟩
    | .r => ⟨![1], fun i j _ ↦ Subsingleton.elim i j⟩

/-- First-order relational division query `(∃x₁)s(x₀, x₁) ∧ ¬(∃x₁)(r(x₁) ∧ ¬s(x₀, x₁))`. -/
def divFormula : Formula DivRelSym divArity (Fin 6) :=
  .and (.exists_ 1 (.rel .s ![0, 1]))
    (.not (.exists_ 1 (.and (.rel .r ![1]) (.not (.rel .s ![0, 1])))))

/-- Free variables of `divFormula` equal `{0}`. -/
theorem divFormula_fv : divFormula.fv = {0} := by
  ext z
  simp only [divFormula, Formula.fv_and, Formula.fv_not, Formula.fv_exists_, Formula.fv_rel,
    Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  revert z; decide

/-- Relational division `divFormula` is a Gelder–Topor allowed formula. -/
theorem divFormula_isAllowed : divFormula.IsAllowed := by
  have h1_s : (1 : Fin 6) ∈ (Formula.rel (δ := divArity) .s ![0, 1]).gen₀ := by
    rw [Formula.gen₀_rel]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
  have h0_s : (0 : Fin 6) ∈ (Formula.rel (δ := divArity) .s ![0, 1]).gen₀ := by
    rw [Formula.gen₀_rel]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have h1_r : (1 : Fin 6) ∈ (Formula.rel (δ := divArity) .r ![1]).gen₀ := by
    rw [Formula.gen₀_rel]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have h1_inner : (1 : Fin 6) ∈
      (Formula.and (.rel (δ := divArity) .r ![1]) (.not (.rel .s ![0, 1]))).gen₀ := by
    rw [Formula.gen₀_and]
    exact subset_equivClosureSet (Formula.eqRel_refl _) _ (Finset.mem_union_left _ h1_r)
  have hqs : divFormula.IsQuantifierSafe := by
    simp only [divFormula, Formula.isQuantifierSafe_and_iff, Formula.isQuantifierSafe_exists_iff,
      Formula.isQuantifierSafe_not_iff]
    exact ⟨⟨h1_s, Formula.isQuantifierSafe_rel _ _⟩, h1_inner,
      ⟨Formula.isQuantifierSafe_rel _ _, Formula.isQuantifierSafe_rel _ _⟩⟩
  refine Formula.isAllowed_iff_fv_subset_gen₀.mpr ⟨fun z hz ↦ ?_, hqs⟩
  rw [divFormula_fv, Finset.mem_singleton] at hz
  subst hz
  have h0_ex : (0 : Fin 6) ∈ (Formula.exists_ 1 (.rel (δ := divArity) .s ![0, 1])).gen₀ := by
    rw [Formula.gen₀_exists_]
    exact Finset.mem_erase.mpr ⟨by decide, h0_s⟩
  dsimp only [divFormula]
  rw [Formula.gen₀_and]
  exact subset_equivClosureSet (Formula.eqRel_refl _) _ (Finset.mem_union_left _ h0_ex)

/-- The relational expression constructed by `allowedToRelExpr` from `divFormula` is
well-formed and has scheme `{0}`. -/
theorem divFormula_allowedToRelExpr_wf_and_scheme :
    (divFormula.allowedToRelExpr divScheme).IsWellFormed ∧
      (divFormula.allowedToRelExpr divScheme).scheme = {0} :=
  ⟨divFormula.isWellFormed_allowedToRelExpr divScheme divArity_var_bound divFormula_isAllowed,
    (divFormula.scheme_allowedToRelExpr divScheme divArity_var_bound divFormula_isAllowed).trans
      divFormula_fv⟩

private theorem fin2_vec_mem_dom {a b : ℕ} (ha : a ∈ ({1, 2, 3} : Finset ℕ))
    (hb : b ∈ ({1, 2, 3} : Finset ℕ)) (i : Fin 2) : ![a, b] i ∈ ({1, 2, 3} : Finset ℕ) := by
  match i with
  | ⟨0, _⟩ => exact ha
  | ⟨1, _⟩ => exact hb
  | ⟨n + 2, h⟩ => omega

/-- Concrete finite database over `ℕ` with domain `{1, 2, 3}`, divisor `r = {(1), (2)}`, and
dividend `s = {(1, 1), (1, 2), (2, 1)}`. -/
def divDB : Database DivRelSym divArity ℕ where
  dom := {1, 2, 3}
  dom_nonempty := ⟨1, by decide⟩
  interp
    | .s => {![1, 1], ![1, 2], ![2, 1]}
    | .r => {![1], ![2]}
  interp_dom := by
    intro sym t ht i
    cases sym with
    | s =>
      rcases ht with rfl | rfl | rfl
      · exact fin2_vec_mem_dom (by decide) (by decide) i
      · exact fin2_vec_mem_dom (by decide) (by decide) i
      · exact fin2_vec_mem_dom (by decide) (by decide) i
    | r =>
      rcases ht with rfl | rfl <;>
      · match i with
        | ⟨0, _⟩ => simp
        | ⟨n + 1, h⟩ => dsimp only [divArity] at h; omega

/-- Single-attribute ambient tuple assigning `n : ℕ` on `(divFormula.allowedToRelExpr divScheme)`.
-/
noncomputable def divSingletonTuple (n : ℕ) :
    (divFormula.allowedToRelExpr divScheme).scheme → ℕ :=
  fun _ ↦ n

/-- On `divDB`, relational division `divFormula.allowedToRelExpr divScheme` returns `1` (since
`(1, 1)` and `(1, 2)` both belong to `s`) and excludes `2` (since `2 ∈ r` while `(2, 2) ∉ s`). -/
theorem divDB_eval_allowedToRelExpr :
    divSingletonTuple 1 ∈
      divDB.liftRel (RelExpr.eval divDB.toStructure (divFormula.allowedToRelExpr divScheme)) ∧
    divSingletonTuple 2 ∉
      divDB.liftRel (RelExpr.eval divDB.toStructure (divFormula.allowedToRelExpr divScheme)) := by
  let E := divFormula.allowedToRelExpr divScheme
  have hsem := RelExpr.semEquivFormula_iff.mp
    (divFormula.semEquivFormula_allowedToRelExpr divScheme divArity_var_bound divFormula_isAllowed)
    ℕ divDB
  have hsch : E.scheme = {0} := divFormula_allowedToRelExpr_wf_and_scheme.2
  constructor
  · let v₁ : Valuation (Fin 6) divDB.dom := fun _ ↦ ⟨1, by decide⟩
    have hv₁_eval : v₁ ∈ Formula.eval divDB.toStructure divFormula := by
      simp only [divFormula, Formula.eval_and, Formula.eval_not, Formula.eval_exists_,
        Formula.eval_rel, Set.mem_inter_iff, Set.mem_compl_iff, mem_cylOp,
        Database.mem_toStructure_interp, Set.mem_ofPred_eq]
      refine ⟨⟨v₁, ?_, fun _ _ ↦ rfl⟩, ?_⟩
      · change (fun i : Fin 2 ↦ (v₁ (![0, 1] i)).1) ∈ ({![1, 1], ![1, 2], ![2, 1]} : Set _)
        have ht : (fun i : Fin 2 ↦ (v₁ (![0, 1] i)).1) = ![1, 1] := funext fun i ↦ by
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ => rfl
          | ⟨n + 2, h⟩ => omega
        rw [ht]; exact Or.inl rfl
      · rintro ⟨u, ⟨hur, huns⟩, huv₁⟩
        have hu0 : (u 0).1 = 1 := congrArg Subtype.val (huv₁ 0 (by decide))
        change (fun i : Fin 1 ↦ (u (![1] i)).1) ∈ ({![1], ![2]} : Set _) at hur
        change (fun i : Fin 2 ↦ (u (![0, 1] i)).1) ∉ ({![1, 1], ![1, 2], ![2, 1]} : Set _) at huns
        rcases hur with hur1 | hur2
        · have hu1 : (u 1).1 = 1 := congrFun hur1 0
          apply huns; left
          exact funext fun i ↦ by
            match i with
            | ⟨0, _⟩ => exact hu0
            | ⟨1, _⟩ => exact hu1
            | ⟨n + 2, h⟩ => omega
        · have hu1 : (u 1).1 = 2 := congrFun hur2 0
          apply huns; right; left
          exact funext fun i ↦ by
            match i with
            | ⟨0, _⟩ => exact hu0
            | ⟨1, _⟩ => exact hu1
            | ⟨n + 2, h⟩ => omega
    have hv₁_E : tupleRestrictUniv v₁ ∈ RelExpr.eval divDB.toStructure E := by
      have : v₁ ∈ imliEmbed (RelExpr.eval divDB.toStructure E) := hsem ▸ hv₁_eval
      exact mem_imliEmbed.mp this
    exact (Database.mem_liftRel divDB).mpr
      ⟨tupleRestrictUniv v₁, hv₁_E, by ext x; simp [v₁, divSingletonTuple]⟩
  · intro hmem
    rcases (Database.mem_liftRel divDB).mp hmem with ⟨t₀, ht₀, ht₀_eq⟩
    have h0_mem : (0 : Fin 6) ∈ E.scheme := by rw [hsch]; simp
    have ht₀_val : (t₀ ⟨0, h0_mem⟩).1 = 2 := congrFun ht₀_eq ⟨0, h0_mem⟩
    let v₂ : Valuation (Fin 6) divDB.dom :=
      fun x ↦ if hx : x ∈ E.scheme then t₀ ⟨x, hx⟩ else ⟨2, by decide⟩
    have hv₂_restr : tupleRestrictUniv v₂ = t₀ := by ext ⟨x, hx⟩; simp [v₂, E, hx]
    have hv₂_eval : v₂ ∈ Formula.eval divDB.toStructure divFormula := by
      rw [← hsem]; exact mem_imliEmbed.mpr (hv₂_restr.symm ▸ ht₀)
    have hv₂_right : v₂ ∈ Formula.eval divDB.toStructure
        (.not (.exists_ 1 (.and (.rel .r ![1]) (.not (.rel .s ![0, 1]))))) := by
      dsimp only [divFormula] at hv₂_eval
      rw [Formula.eval_and] at hv₂_eval
      exact hv₂_eval.2
    simp only [Formula.eval_not, Formula.eval_exists_, Formula.eval_and, Formula.eval_rel,
      Set.mem_compl_iff, mem_cylOp, Set.mem_inter_iff, Database.mem_toStructure_interp,
      Set.mem_ofPred_eq] at hv₂_right
    apply hv₂_right
    let u : Valuation (Fin 6) divDB.dom := Function.update v₂ 1 ⟨2, by decide⟩
    refine ⟨u, ⟨?_, ?_⟩, fun y hy ↦ Function.update_of_ne hy _ _⟩
    · change (fun i : Fin 1 ↦ (u (![1] i)).1) ∈ ({![1], ![2]} : Set _)
      right
      exact funext fun i ↦ by
        match i with
        | ⟨0, _⟩ => simp [u]
        | ⟨n + 1, h⟩ => omega
    · change (fun i : Fin 2 ↦ (u (![0, 1] i)).1) ∉ ({![1, 1], ![1, 2], ![2, 1]} : Set _)
      have hu0 : (u 0).1 = 2 := by
        have : u 0 = v₂ 0 := Function.update_of_ne (by decide) _ _
        simp [this, v₂, h0_mem, ht₀_val]
      have hu1 : (u 1).1 = 2 := by simp [u]
      rintro (h11 | h12 | h21)
      · have := congrFun h11 0; simp [hu0] at this
      · have := congrFun h12 0; simp [hu0] at this
      · have := congrFun h21 1; simp [hu1] at this

end RelationalDivisionWitness

end Papers.arxiv_2603_15099

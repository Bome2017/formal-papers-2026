module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.ClassicalCompleteness
public import Papers.arxiv_2602_06253.IntuitionisticCompleteness
public import Papers.arxiv_2602_06253.ClassicalAxiomaticSoundness
public import Papers.arxiv_2602_06253.NegativeTranslation
import all Papers.arxiv_2602_06253.Semantics

/-!
# Main Theorems, Grand Tours, and Non-Vacuity Witnesses

Assembles the main results of `arXiv:2602.06253v1`:
- `mlabIKt2_iff_labIKt2_formula` (`prop:multitosingle`);
- `soundness_completeness_classical` (`mainthm:soundness-completeness-classical`),
  `hauptsatz_classical` (`mainthm:hauptsatz` item 1), and `classical_grand_tour` (`fig:class-tour`);
- `soundness_completeness_intuitionistic` (`mainthm:soundness-completeness-intuitionistic`),
  `soundness_completeness_intuitionistic_pred`, `hauptsatz_intuitionistic` (`mainthm:hauptsatz`
  item 2), `hauptsatz_mlabIKt2`, and `intuitionistic_grand_tour` (`fig:int-tour`);
- `not_labIKt2_cutFree_bot_to_prop` (`labelledPT.tex` line 210);
- non-vacuity witnesses (`nonVacuousRelModel`, `nonVacuousBirelModel`, `nonVacuousPredModel`)
  showing nontriviality of all model classes, comprehensivity, and strict separation between `Kt2`
  and `IKt2` (`not_ikt2_dne`).
-/

namespace Papers.arxiv_2602_06253

public section

universe u

/-! ### Equivalence of Single- and Multi-Succedent Intuitionistic Calculi -/

/-- Proposition `prop:multitosingle` (`labelledPT.tex` line 294): `MLabIKt2` and `LabIKt2`
prove the same closed formulas, both with and without cut. -/
theorem mlabIKt2_iff_labIKt2_formula {cut : Bool} {A : Formula} :
    MLabIKt2.ProvableFormula cut A ↔ LabIKt2.ProvableFormula cut A :=
  ⟨mlabIKt2_to_labIKt2_formula, fun h => h.toMLabIKt2⟩

/-! ### Classical Grand Tour (`fig:class-tour`) -/

/-- Theorem `mainthm:soundness-completeness-classical` (`semantics.tex` line 387):
`Kt2 ⊢ A` if and only if `A` is valid in all comprehensive classical relational models. -/
theorem soundness_completeness_classical {A : Formula} (hA : A.IsClosed) :
    Kt2Provable A ↔ ∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A :=
  ⟨kt2_sound_rel, fun hval =>
    labKt2_axiomatic_soundness (classical_cut_free_completeness hA hval)⟩

/-- Theorem `mainthm:hauptsatz`, item 1 (`labelledPT.tex` line 126):
cut-admissibility for `LabKt2`. -/
theorem hauptsatz_classical {A : Formula} :
    LabKt2.ProvableFormula true A → LabKt2.ProvableFormula false A := by
  intro h
  have hA : A.IsClosed := h.isClosed_right ⟨0, A⟩ (Multiset.mem_singleton_self _)
  exact classical_cut_free_completeness.{0} hA (kt2_sound_rel (labKt2_axiomatic_soundness h))

/-- Classical grand tour (`fig:class-tour` in `intro.tex`): pairwise equivalence of `Kt2`
provability, relational validity, cut-free `LabKt2` provability, and cut-full `LabKt2`
provability for any closed formula `A`. -/
theorem classical_grand_tour {A : Formula} (hA : A.IsClosed) :
    (Kt2Provable A ↔ ∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A) ∧
    ((∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A) ↔ LabKt2.ProvableFormula false A) ∧
    (LabKt2.ProvableFormula false A ↔ LabKt2.ProvableFormula true A) ∧
    (LabKt2.ProvableFormula true A ↔ Kt2Provable A) := by
  have h12 : Kt2Provable A → ∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A := kt2_sound_rel
  have h23 : (∀ (R : RelModel.{u}), R.IsComprehensive → R.Valid A) →
      LabKt2.ProvableFormula false A := classical_cut_free_completeness hA
  have h34 : LabKt2.ProvableFormula false A → LabKt2.ProvableFormula true A :=
    LabKt2.mono_cut (fun h => by cases h)
  have h41 : LabKt2.ProvableFormula true A → Kt2Provable A := labKt2_axiomatic_soundness
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩,
    ⟨h41, fun h => h34 (h23 (h12 h))⟩⟩

/-! ### Intuitionistic Grand Tour (`fig:int-tour`) -/

/-- Theorem `mainthm:soundness-completeness-intuitionistic` (`semantics.tex` line 73):
`IKt2 ⊢ A` if and only if `A` is valid in all comprehensive birelational models. -/
theorem soundness_completeness_intuitionistic {A : Formula} (hA : A.IsClosed) :
    IKt2Provable A ↔ ∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A :=
  ⟨ikt2_sound_birel, fun hval =>
    labIKt2_axiomatic_soundness (birel_cut_free_completeness hA hval)⟩

/-- Soundness and completeness of `IKt2` with respect to comprehensive predicate models. -/
theorem soundness_completeness_intuitionistic_pred {A : Formula} (hA : A.IsClosed) :
    IKt2Provable A ↔ ∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A :=
  ⟨ikt2_sound_pred, fun hval =>
    labIKt2_axiomatic_soundness
      (mlabIKt2_to_labIKt2_formula (intuitionistic_cut_free_completeness hA hval))⟩

/-- Theorem `mainthm:hauptsatz`, item 2 (`labelledPT.tex` line 127):
cut-admissibility for `LabIKt2`. -/
theorem hauptsatz_intuitionistic {A : Formula} :
    LabIKt2.ProvableFormula true A → LabIKt2.ProvableFormula false A := by
  intro h
  exact birel_cut_free_completeness.{0} h.isClosed_right
    (ikt2_sound_birel (labIKt2_axiomatic_soundness h))

/-- Cut-admissibility for `MLabIKt2` on closed formulas. -/
theorem hauptsatz_mlabIKt2 {A : Formula} :
    MLabIKt2.ProvableFormula true A → MLabIKt2.ProvableFormula false A :=
  fun h => (hauptsatz_intuitionistic (mlabIKt2_to_labIKt2_formula h)).toMLabIKt2

/-- Intuitionistic grand tour (`fig:int-tour` in `intro.tex`): pairwise equivalence of `IKt2`
provability, birelational validity, predicate-model validity, cut-free `MLabIKt2` provability,
cut-free `LabIKt2` provability, and cut-full `LabIKt2` provability for any closed formula `A`. -/
theorem intuitionistic_grand_tour {A : Formula} (hA : A.IsClosed) :
    (IKt2Provable A ↔ ∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A) ∧
    ((∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A) ↔
      ∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A) ∧
    ((∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A) ↔
      MLabIKt2.ProvableFormula false A) ∧
    (MLabIKt2.ProvableFormula false A ↔ LabIKt2.ProvableFormula false A) ∧
    (LabIKt2.ProvableFormula false A ↔ LabIKt2.ProvableFormula true A) ∧
    (LabIKt2.ProvableFormula true A ↔ IKt2Provable A) := by
  have h12 : IKt2Provable A → ∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A :=
    ikt2_sound_birel
  have h23 : (∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A) →
      ∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A := birel_valid_to_pred_valid
  have h34 : (∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A) →
      MLabIKt2.ProvableFormula false A := intuitionistic_cut_free_completeness hA
  have h45 : MLabIKt2.ProvableFormula false A → LabIKt2.ProvableFormula false A :=
    mlabIKt2_to_labIKt2_formula
  have h56 : LabIKt2.ProvableFormula false A → LabIKt2.ProvableFormula true A :=
    LabIKt2.mono_cut (fun h => by cases h)
  have h61 : LabIKt2.ProvableFormula true A → IKt2Provable A := labIKt2_axiomatic_soundness
  exact ⟨⟨h12, fun h => h61 (h56 (h45 (h34 (h23 h))))⟩,
    ⟨h23, fun h => h12 (h61 (h56 (h45 (h34 h))))⟩,
    ⟨h34, fun h => h23 (h12 (h61 (h56 (h45 h))))⟩,
    ⟨h45, fun h => h34 (h23 (h12 (h61 (h56 h))))⟩,
    ⟨h56, fun h => h45 (h34 (h23 (h12 (h61 h))))⟩,
    ⟨h61, fun h => h56 (h45 (h34 (h23 (h12 h))))⟩⟩

/-! ### Unprovability of Disconnected Falsity Sequent (`labelledPT.tex` line 210) -/

private theorem labIKt2_cutFree_empty_prop_world_mem {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 false R Γ lf) :
    ∀ w P, R = ∅ → lf = ⟨w, .prop P⟩ → (∀ x ∈ Γ, x.world ≠ w) → False := by
  induction h with
  | id _ =>
    intro w P _ hlf hΓ
    exact hΓ _ (Multiset.mem_singleton_self _) (congrArg LabFormula.world hlf)
  | cut hc => exact absurd hc (by decide)
  | wkL _ _ ih =>
    intro w P hR hlf hΓ
    exact ih w P hR hlf fun x hx => hΓ x (Multiset.mem_cons_of_mem hx)
  | cntrL _ ih =>
    intro w P hR hlf hΓ
    refine ih w P hR hlf fun x hx => ?_
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hΓ _ (Multiset.mem_cons_self _ _)
    · exact hΓ x hx'
  | @impL R₀ Γ₁ Γ₂ v A B lf₀ _ h2 ih1 ih2 =>
    intro w P hR hlf hΓ
    refine ih2 w P hR hlf fun x hx => ?_
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hΓ ⟨v, .imp A B⟩ (Multiset.mem_cons_self _ _)
    · exact hΓ x (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx')))
  | impR =>
    intro w P _ hlf _
    cases hlf
  | @allL R₀ Γ₀ v A C lf₀ _ _ _ ih =>
    intro w P hR hlf hΓ
    refine ih w P hR hlf fun x hx => ?_
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hΓ ⟨v, .all A⟩ (Multiset.mem_cons_self _ _)
    · exact hΓ x (Multiset.mem_cons_of_mem hx')
  | allR =>
    intro w P _ hlf _
    cases hlf
  | boxL hr =>
    intro _ _ hR _ _
    subst hR
    exact Finset.notMem_empty _ hr
  | boxR =>
    intro w P _ hlf _
    cases hlf
  | bboxL hr =>
    intro _ _ hR _ _
    subst hR
    exact Finset.notMem_empty _ hr
  | bboxR =>
    intro w P _ hlf _
    cases hlf

/-- Non-provability of the disconnected falsity sequent (`labelledPT.tex` line 210):
`∅ | v : ⊥ ⇒ w : P` has no cut-free proof in `LabIKt2` whenever `v ≠ w`. -/
theorem not_labIKt2_cutFree_bot_to_prop {v w : WorldSym} {P : ℕ} (hvw : v ≠ w) :
    ¬ LabIKt2 false ∅ {⟨v, .bot⟩} ⟨w, .prop P⟩ := fun h =>
  labIKt2_cutFree_empty_prop_world_mem h w P rfl rfl fun x hx => by
    simp only [Multiset.mem_singleton] at hx
    subst hx
    exact hvw

/-! ### Non-Vacuity Witnesses and Separation of `IKt2` and `Kt2` -/

/-- A non-trivial two-world classical relational model (`0 → 1`) used for non-vacuity. -/
abbrev nonVacuousRelModel : RelModel.{0} where
  World := Fin 2
  rel a b := a = 0 ∧ b = 1
  predDom := Set.univ
  interp P w := P = 0 ∧ w = 1
  interp_mem _ := trivial

/-- `nonVacuousRelModel` is comprehensive, non-trivial, validates `Kt2` theorems, and refutes
non-valid formulas. -/
theorem nonVacuousRelModel_witness :
    nonVacuousRelModel.IsComprehensive ∧
    nonVacuousRelModel.rel (0 : Fin 2) (1 : Fin 2) ∧
    ¬ nonVacuousRelModel.rel (1 : Fin 2) (0 : Fin 2) ∧
    nonVacuousRelModel.Valid ((Formula.prop 0).neg.neg.imp (.prop 0)) ∧
    nonVacuousRelModel.sat (fun _ => nonVacuousRelModel.interp 0) (0 : Fin 2)
      (Formula.prop 0).dia ∧
    ¬ nonVacuousRelModel.Valid (.prop 0) := by
  refine ⟨fun _ _ _ => trivial, ⟨rfl, rfl⟩, (fun h => by cases h.1), ?_, ?_, ?_⟩
  · exact kt2_sound_rel (.axDNE (A := .prop 0) trivial) nonVacuousRelModel (fun _ _ _ => trivial)
  · exact RelModel.sat_dia_of_exists (R := nonVacuousRelModel) (w := (1 : Fin 2))
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  · intro hval
    have h0 := hval (0 : Fin 2)
    cases h0.2

/-- A non-trivial two-world intuitionistic birelational model with non-discrete partial order
(`0 ≤ 1`) and asymmetric accessibility (`0 R 0`, `0 R 1`, `1 R 1`, `¬ 1 R 0`). -/
abbrev nonVacuousBirelModel : BirelModel.{0} where
  World := Fin 2
  le a b := a ≤ b
  le_refl _ := Fin.le_def.mpr (Nat.le_refl _)
  le_trans h1 h2 := Fin.le_def.mpr (Nat.le_trans (Fin.le_def.mp h1) (Fin.le_def.mp h2))
  le_antisymm h1 h2 := Fin.ext (Nat.le_antisymm (Fin.le_def.mp h1) (Fin.le_def.mp h2))
  rel a b := a = 0 ∨ b = 1
  bisim_fwd {v w w'} hr hle :=
    if hv : v = 0 then ⟨(0 : Fin 2), hv ▸ Fin.le_def.mpr (Nat.le_refl _), Or.inl rfl⟩
    else
      have hw1 : w = 1 := hr.resolve_left hv
      ⟨v, Fin.le_def.mpr (Nat.le_refl _), Or.inr (Fin.ext (by
        have h1 : (1 : Fin 2).val ≤ w'.val := hw1 ▸ hle
        omega))⟩
  bisim_bwd {_ v' w} _ _ :=
    if hv' : v' = 0 then ⟨w, Fin.le_def.mpr (Nat.le_refl _), Or.inl hv'⟩
    else ⟨(1 : Fin 2), Fin.le_def.mpr (Nat.le_of_lt_succ w.isLt), Or.inr rfl⟩
  predDom := {V : Fin 2 → Prop | ∀ v v' : Fin 2, v ≤ v' → V v → V v'}
  predDom_upward {_} hV {v v'} hle hv := hV v v' hle hv
  interp P w := P = 0 ∧ w = 1
  interp_mem _ {v v'} hle h := ⟨h.1, Fin.ext (by
    have h1 : (1 : Fin 2).val ≤ v'.val := h.2 ▸ hle
    omega)⟩

/-- `nonVacuousBirelModel` is comprehensive and nontrivial. -/
theorem nonVacuousBirelModel_isComprehensive : nonVacuousBirelModel.IsComprehensive :=
  fun _ _ hρ _ _ hle hsat => nonVacuousBirelModel.sat_mono hρ hle hsat

/-- Non-vacuity and separation witness on `nonVacuousBirelModel`: validates `IKt2` theorems,
exhibits strict `le` and `rel` witnesses, and refutes classical double-negation elimination. -/
theorem nonVacuousBirelModel_witness :
    nonVacuousBirelModel.IsComprehensive ∧
    nonVacuousBirelModel.le (0 : Fin 2) (1 : Fin 2) ∧
    (0 : Fin 2) ≠ (1 : Fin 2) ∧
    nonVacuousBirelModel.rel (0 : Fin 2) (1 : Fin 2) ∧
    ¬ nonVacuousBirelModel.rel (1 : Fin 2) (0 : Fin 2) ∧
    nonVacuousBirelModel.Valid ((Formula.prop 0).imp (.prop 0)) ∧
    ¬ nonVacuousBirelModel.Valid ((Formula.prop 0).neg.neg.imp (.prop 0)) := by
  refine ⟨nonVacuousBirelModel_isComprehensive, (by decide), (by decide), Or.inl rfl,
    (by decide), ?_, ?_⟩
  · exact ikt2_sound_birel (ikt2_imp_refl (A := .prop 0) trivial) nonVacuousBirelModel
      nonVacuousBirelModel_isComprehensive
  · intro hval
    have h0 := hval (0 : Fin 2) (0 : Fin 2) (Fin.le_def.mpr (Nat.le_refl _))
    have hnn : nonVacuousBirelModel.sat (fun _ => nonVacuousBirelModel.interp 0)
        (0 : Fin 2) (Formula.prop 0).neg.neg := by
      intro v₁ _ hv₁
      have hbot1 : nonVacuousBirelModel.sat (fun _ => nonVacuousBirelModel.interp 0)
          (1 : Fin 2) .bot :=
        hv₁ (1 : Fin 2) (Fin.le_def.mpr (Nat.le_of_lt_succ v₁.isLt)) ⟨rfl, rfl⟩
      have hfalse : False :=
        hbot1 (1 : Fin 2) (Fin.le_def.mpr (Nat.le_refl _)) (fun _ => False) (fun _ _ _ h => h)
      exact False.elim hfalse
    have hp := h0 hnn
    cases hp.2

/-- Strict separation of classical `Kt2` from intuitionistic `IKt2`: double-negation elimination
for `P₀` is provable in `Kt2` and `LabKt2`, but not in `IKt2`, `LabIKt2`, or `MLabIKt2`. -/
theorem not_ikt2_dne :
    Kt2Provable ((Formula.prop 0).neg.neg.imp (.prop 0)) ∧
    ¬ IKt2Provable ((Formula.prop 0).neg.neg.imp (.prop 0)) ∧
    ¬ LabIKt2.ProvableFormula true ((Formula.prop 0).neg.neg.imp (.prop 0)) ∧
    ¬ MLabIKt2.ProvableFormula true ((Formula.prop 0).neg.neg.imp (.prop 0)) := by
  have hnotIKt2 : ¬ IKt2Provable ((Formula.prop 0).neg.neg.imp (.prop 0)) := fun h =>
    nonVacuousBirelModel_witness.2.2.2.2.2.2
      (ikt2_sound_birel h nonVacuousBirelModel nonVacuousBirelModel_isComprehensive)
  exact ⟨.axDNE trivial, hnotIKt2,
    fun h => hnotIKt2 (labIKt2_axiomatic_soundness h),
    fun h => hnotIKt2 (labIKt2_axiomatic_soundness (mlabIKt2_to_labIKt2_formula h))⟩

/-- A non-trivial constant-domain predicate model with two intuitionistic states (`0 ≤ 1`) and two
modal worlds (`0 → 1`) used for non-vacuity. -/
abbrev nonVacuousPredModel : PredModel.{0} where
  State := Fin 2
  le a b := a ≤ b
  le_refl _ := Fin.le_def.mpr (Nat.le_refl _)
  le_trans h1 h2 := Fin.le_def.mpr (Nat.le_trans (Fin.le_def.mp h1) (Fin.le_def.mp h2))
  le_antisymm h1 h2 := Fin.ext (Nat.le_antisymm (Fin.le_def.mp h1) (Fin.le_def.mp h2))
  World := Fin 2
  rel _ v w := v = 0 ∧ w = 1
  rel_mono _ hr := hr
  predDom := {V : Fin 2 → Fin 2 → Prop | ∀ a b v, a ≤ b → V a v → V b v}
  predDom_mono {_} hV {a b v} hab ha := hV a b v hab ha
  interp P a v := P = 0 ∧ a = 1 ∧ v = 1
  interp_mem _ {a b _} hle h := ⟨h.1, Fin.ext (by
    have h1 : (1 : Fin 2).val ≤ b.val := h.2.1 ▸ hle
    omega), h.2.2⟩

/-- `nonVacuousPredModel` is comprehensive and nontrivial. -/
theorem nonVacuousPredModel_isComprehensive : nonVacuousPredModel.IsComprehensive :=
  fun _ _ hρ _ _ _ hab hsat => nonVacuousPredModel.sat_mono hρ hab _ hsat

/-- Non-vacuity witness on `nonVacuousPredModel`: validates `IKt2` theorems, exhibits strict state
and world structure, and refutes classical double-negation elimination. -/
theorem nonVacuousPredModel_witness :
    nonVacuousPredModel.IsComprehensive ∧
    nonVacuousPredModel.le (0 : Fin 2) (1 : Fin 2) ∧
    (0 : Fin 2) ≠ (1 : Fin 2) ∧
    nonVacuousPredModel.rel (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) ∧
    ¬ nonVacuousPredModel.rel (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) ∧
    nonVacuousPredModel.Valid ((Formula.prop 0).imp (.prop 0)) ∧
    ¬ nonVacuousPredModel.Valid ((Formula.prop 0).neg.neg.imp (.prop 0)) := by
  refine ⟨nonVacuousPredModel_isComprehensive, (by decide), (by decide), ⟨rfl, rfl⟩,
    (fun h => by cases h.1), ?_, ?_⟩
  · exact ikt2_sound_pred (ikt2_imp_refl (A := .prop 0) trivial) nonVacuousPredModel
      nonVacuousPredModel_isComprehensive
  · intro hval
    have h0 := hval (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (Fin.le_def.mpr (Nat.le_refl _))
    have hnn : nonVacuousPredModel.sat (fun _ => nonVacuousPredModel.interp 0)
        (0 : Fin 2) (1 : Fin 2) (Formula.prop 0).neg.neg := by
      intro a₁ _ ha₁
      have hbot1 : nonVacuousPredModel.sat (fun _ => nonVacuousPredModel.interp 0)
          (1 : Fin 2) (1 : Fin 2) .bot :=
        ha₁ (1 : Fin 2) (Fin.le_def.mpr (Nat.le_of_lt_succ a₁.isLt)) ⟨rfl, rfl, rfl⟩
      have hfalse : False :=
        hbot1 (1 : Fin 2) (Fin.le_def.mpr (Nat.le_refl _)) (fun _ _ => False) (fun _ _ _ _ h => h)
      exact False.elim hfalse
    have hp := h0 hnn
    cases hp.2.1

end

end Papers.arxiv_2602_06253

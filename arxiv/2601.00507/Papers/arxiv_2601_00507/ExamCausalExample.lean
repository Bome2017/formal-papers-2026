module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Fanny Yang, Thomas Icard,
   "Counterfactual Spaces", arXiv:2601.00507 (v1), https://arxiv.org/abs/2601.00507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00507.ActualCausality
public import Papers.arxiv_2601_00507.CounterfactualCausal

/-!
# Revision-Class and Exam Counterfactual Causal Space, Conditional Effects, and Cyclic Obstruction

Formalizes the complete revision-class and exam counterfactual causal space, its symmetry breaking
under single-world intervention, its conditional and cross-world conditional causal-effect queries,
its cyclic causal structure, observational underdetermination of actual causal effects, and its
non-realisability by any structural causal model in Junhyung Park, Fanny Yang, and Thomas Icard,
*Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `ExamVar`, `ExamFiber`, `ExamOutcome`, `examConfigEquivWorld`, `examOutcomeEquivWorldProd`:
  two-variable coordinate family (`classAtt`, `examRes`) and measurable equivalences with
  `ExamWorld` and `ExamWorld × ExamWorld`.
- `examDoClassYesGrid`, `examDoClassNoGrid`, `examDoPassGrid`, `examSingleWorldWeight`,
  `examCausalSpace`, `examCausalSpace_isSymmetric`,
  `examCausalSpace_intervene_cfClass_not_isSymmetric`: interventional percentage tables,
  single-world marginal weights, the complete 16-subset symmetric `CounterfactualCausalSpace`
  extending `examObsSpace`, and symmetry breaking under single-world intervention.
- `examCausalSpace_unconditional_cfClass_effect`, `examCausalSpace_query_a_noClassFail_doYes`,
  `examCausalSpace_query_b_fPass`, `examCausalSpace_query_c_yesClassPass_doYes`,
  `examCausalSpace_query_d_noClassFail_doNo_vs_doYes`,
  `examCausalSpace_cross_world_condCausalEffect`: unconditional, conditional, and cross-world
  conditional causal-effect analyses.
- `examCausalSpace_cyclic_activeCausalEffects`, `not_exists_scm_realising_examCausalSpace`,
  `not_exists_acyclic_scm_realising_examCausalSpace_marginals`,
  `examCausalSpace_obs_underdetermines_cfExam_effect`: cyclic active causal effects between class
  attendance and exam result, impossibility of realising `examCausalSpace` via any (even cyclic)
  or acyclic `UniquelySolvableSCM`, and observational underdetermination of causal effects.

## Source correspondence

- `Sections/Counterfactual_Causal_Spaces.tex`,
   (line 88),
  , ,
   (lines 92–149): `ExamVar`, `ExamFiber`, `examConfigEquivWorld`,
  `examDoClassYesGrid`, `examDoClassNoGrid`, `examSingleWorldWeight`, `examCausalSpace`,
  `examCausalSpace_obs_map_worldProd`, `examCausalSpace_kernel_cfClass_yes`,
  `examCausalSpace_kernel_cfClass_no`, `examCausalSpace_kernel_fClass_yes`,
  `examCausalSpace_kernel_fClass_no`, `examCausalSpace_kernel_bothClass_on_counterfactual`,
  `examCausalSpace_isSymmetric`, `examCausalSpace_intervene_cfClass_not_isSymmetric`,
  `examCausalSpace_unconditional_cfClass_effect`,
  `examCausalSpace_query_a_noClassFail_doYes`, `examCausalSpace_query_b_fPass`,
  `examCausalSpace_query_c_yesClassPass_doYes`,
  `examCausalSpace_query_d_noClassFail_doNo_vs_doYes`,
  `examCausalSpace_cross_world_condCausalEffect`.
- `Sections/Actual_Causality.tex`, ,
   (lines 51–76): `examDoPassGrid`, `examCausalSpace_kernel_cfExam_pass`,
  `examCausalSpace_cyclic_activeCausalEffects`, `not_exists_scm_realising_examCausalSpace`,
  `not_exists_acyclic_scm_realising_examCausalSpace_marginals`,
  `examCausalSpace_obs_underdetermines_cfExam_effect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Coordinates, Fibers, and World Equivalences -/

/-- Endogenous variable index (`classAtt` or `examRes`) for the revision-class and exam model. -/
inductive ExamVar | classAtt | examRes deriving DecidableEq
instance instFintypeExamVar : Fintype ExamVar :=
  ⟨{.classAtt, .examRes}, fun v ↦ by cases v <;> simp⟩
/-- Enumeration of `Set.univ` on `ExamVar`. -/
theorem examVar_univ : (Set.univ : Set ExamVar) = {.classAtt, .examRes} := by
  ext v; cases v <;> simp

/-- Value fiber `ExamFiber v` (`ClassAtt` for `classAtt`, `ExamRes` for `examRes`). -/
@[expose] def ExamFiber : ExamVar → Type | .classAtt => ClassAtt | .examRes => ExamRes
instance instDecidableEqExamFiber : ∀ v : ExamVar, DecidableEq (ExamFiber v)
  | .classAtt => inferInstanceAs (DecidableEq ClassAtt)
  | .examRes => inferInstanceAs (DecidableEq ExamRes)
instance instFintypeExamFiber : ∀ v : ExamVar, Fintype (ExamFiber v)
  | .classAtt => instFintypeClassAtt | .examRes => instFintypeExamRes
@[instance_reducible] instance instMeasurableSpaceExamFiber :
    ∀ v : ExamVar, MeasurableSpace (ExamFiber v)
  | .classAtt => instMeasurableSpaceClassAtt | .examRes => instMeasurableSpaceExamRes
instance instDiscreteMeasurableSpaceExamFiber :
    ∀ v : ExamVar, DiscreteMeasurableSpace (ExamFiber v)
  | .classAtt => instDiscreteMeasurableSpaceClassAtt
  | .examRes => instDiscreteMeasurableSpaceExamRes

/-- Joint two-world configuration space over factual and counterfactual `ExamFiber` coordinates. -/
abbrev ExamOutcome := ∀ s : ExamVar ⊕ ExamVar, Sum.elim ExamFiber ExamFiber s

/-- Measurable equivalence between single-world `ExamFiber` configurations and `ExamWorld`. -/
@[expose] def examConfigEquivWorld : (∀ v : ExamVar, ExamFiber v) ≃ᵐ ExamWorld where
  toFun x := (x .classAtt, x .examRes)
  invFun w | .classAtt => w.1 | .examRes => w.2
  left_inv x := funext fun v ↦ by cases v <;> rfl
  right_inv w := by cases w; rfl
  measurable_toFun :=
    (measurable_pi_apply ExamVar.classAtt).prodMk (measurable_pi_apply ExamVar.examRes)
  measurable_invFun := measurable_pi_iff.mpr fun v ↦ by
    cases v <;> [exact measurable_fst; exact measurable_snd]

@[simp] theorem examConfigEquivWorld_apply (x : ∀ v : ExamVar, ExamFiber v) :
    examConfigEquivWorld x = (x .classAtt, x .examRes) := rfl
@[simp] theorem examConfigEquivWorld_symm_classAtt (w : ExamWorld) :
    examConfigEquivWorld.symm w .classAtt = w.1 := rfl
@[simp] theorem examConfigEquivWorld_symm_examRes (w : ExamWorld) :
    examConfigEquivWorld.symm w .examRes = w.2 := rfl

/-- Projection of a two-world `ExamOutcome` to its `(factual, counterfactual)` world pair. -/
@[expose] def examToWorldProd (ω : ExamOutcome) : ExamWorld × ExamWorld :=
  ((ω (.inl .classAtt), ω (.inl .examRes)), (ω (.inr .classAtt), ω (.inr .examRes)))
/-- Reconstruction of a two-world `ExamOutcome` from a `(factual, counterfactual)` world pair. -/
@[expose] def examOfWorldProd : ExamWorld × ExamWorld → ExamOutcome
  | (wF, _), .inl .classAtt => wF.1 | (wF, _), .inl .examRes => wF.2
  | (_, wCF), .inr .classAtt => wCF.1 | (_, wCF), .inr .examRes => wCF.2

@[simp] private lemma examOfWorldProd_inl_classAtt (p : ExamWorld × ExamWorld) :
    examOfWorldProd p (.inl .classAtt) = p.1.1 := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
@[simp] private lemma examOfWorldProd_inl_examRes (p : ExamWorld × ExamWorld) :
    examOfWorldProd p (.inl .examRes) = p.1.2 := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
@[simp] private lemma examOfWorldProd_inr_classAtt (p : ExamWorld × ExamWorld) :
    examOfWorldProd p (.inr .classAtt) = p.2.1 := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
@[simp] private lemma examOfWorldProd_inr_examRes (p : ExamWorld × ExamWorld) :
    examOfWorldProd p (.inr .examRes) = p.2.2 := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
private lemma examOfWorldProd_injective : Function.Injective examOfWorldProd := fun p q h ↦ by
  have hp := congrArg examToWorldProd h
  rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; exact hp

/-- Measurable equivalence between `ExamOutcome` and `ExamWorld × ExamWorld`. -/
@[expose] def examOutcomeEquivWorldProd : ExamOutcome ≃ᵐ (ExamWorld × ExamWorld) where
  toFun := examToWorldProd
  invFun := examOfWorldProd
  left_inv ω := funext fun | .inl v | .inr v => by cases v <;> rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  measurable_toFun :=
    ((measurable_pi_apply (Sum.inl ExamVar.classAtt)).prodMk
      (measurable_pi_apply (Sum.inl ExamVar.examRes))).prodMk
    ((measurable_pi_apply (Sum.inr ExamVar.classAtt)).prodMk
      (measurable_pi_apply (Sum.inr ExamVar.examRes)))
  measurable_invFun := measurable_pi_iff.mpr fun
    | .inl .classAtt => measurable_fst.comp measurable_fst
    | .inl .examRes => measurable_snd.comp measurable_fst
    | .inr .classAtt => measurable_fst.comp measurable_snd
    | .inr .examRes => measurable_snd.comp measurable_snd

instance instDiscreteMeasurableSpaceExamOutcome : DiscreteMeasurableSpace ExamOutcome := ⟨fun E ↦ by
  rw [show E = examOutcomeEquivWorldProd ⁻¹' (examOutcomeEquivWorldProd.symm ⁻¹' E) by ext ω; simp]
  exact examOutcomeEquivWorldProd.measurable .of_discrete⟩

@[simp] theorem examOutcomeEquivWorldProd_apply (ω : ExamOutcome) :
    examOutcomeEquivWorldProd ω =
      ((ω (.inl .classAtt), ω (.inl .examRes)), (ω (.inr .classAtt), ω (.inr .examRes))) := rfl
@[simp] theorem examOutcomeEquivWorldProd_symm_inl_classAtt (p : ExamWorld × ExamWorld) :
    examOutcomeEquivWorldProd.symm p (.inl .classAtt) = p.1.1 := examOfWorldProd_inl_classAtt p
@[simp] theorem examOutcomeEquivWorldProd_symm_inl_examRes (p : ExamWorld × ExamWorld) :
    examOutcomeEquivWorldProd.symm p (.inl .examRes) = p.1.2 := examOfWorldProd_inl_examRes p
@[simp] theorem examOutcomeEquivWorldProd_symm_inr_classAtt (p : ExamWorld × ExamWorld) :
    examOutcomeEquivWorldProd.symm p (.inr .classAtt) = p.2.1 := examOfWorldProd_inr_classAtt p
@[simp] theorem examOutcomeEquivWorldProd_symm_inr_examRes (p : ExamWorld × ExamWorld) :
    examOutcomeEquivWorldProd.symm p (.inr .examRes) = p.2.2 := examOfWorldProd_inr_examRes p

/-- Reference outcome assigning `(.yes, .pass)` in both worlds. -/
@[expose] def examOutcomeYes : ExamOutcome
  | .inl .classAtt | .inr .classAtt => .yes | .inl .examRes | .inr .examRes => .pass
/-- Reference outcome assigning `(.no, .fail)` in both worlds. -/
@[expose] def examOutcomeNo : ExamOutcome
  | .inl .classAtt | .inr .classAtt => .no | .inl .examRes | .inr .examRes => .fail

@[simp] theorem examOutcomeYes_inl_classAtt : examOutcomeYes (.inl .classAtt) = .yes := rfl
@[simp] theorem examOutcomeYes_inl_examRes : examOutcomeYes (.inl .examRes) = .pass := rfl
@[simp] theorem examOutcomeYes_inr_classAtt : examOutcomeYes (.inr .classAtt) = .yes := rfl
@[simp] theorem examOutcomeYes_inr_examRes : examOutcomeYes (.inr .examRes) = .pass := rfl
@[simp] theorem examOutcomeNo_inl_classAtt : examOutcomeNo (.inl .classAtt) = .no := rfl
@[simp] theorem examOutcomeNo_inl_examRes : examOutcomeNo (.inl .examRes) = .fail := rfl
@[simp] theorem examOutcomeNo_inr_classAtt : examOutcomeNo (.inr .classAtt) = .no := rfl
@[simp] theorem examOutcomeNo_inr_examRes : examOutcomeNo (.inr .examRes) = .fail := rfl

/-! ### 2. Interventional Percentage Grids and Single-World / Joint Weights -/

/-- Percentage grid for intervening on counterfactual class attendance to be `yes`. -/
@[expose] def examDoClassYesGrid : ExamWorld → ExamWorld → ℕ
  | (.yes, .pass), (.yes, .pass) => 39 | (.yes, .pass), (.yes, .fail) => 4
  | (.yes, .fail), (.yes, .pass) => 5  | (.yes, .fail), (.yes, .fail) => 16
  | (.no, .pass), (.yes, .pass) => 16  | (.no, .pass), (.yes, .fail) => 3
  | (.no, .fail), (.yes, .pass) => 4   | (.no, .fail), (.yes, .fail) => 13
  | _, _ => 0

/-- Percentage grid for intervening on counterfactual class attendance to be `no`. -/
@[expose] def examDoClassNoGrid : ExamWorld → ExamWorld → ℕ
  | (.yes, .pass), (.no, .pass) => 37 | (.yes, .pass), (.no, .fail) => 6
  | (.yes, .fail), (.no, .pass) => 5  | (.yes, .fail), (.no, .fail) => 16
  | (.no, .pass), (.no, .pass) => 15  | (.no, .pass), (.no, .fail) => 4
  | (.no, .fail), (.no, .pass) => 3   | (.no, .fail), (.no, .fail) => 14
  | _, _ => 0

/-- Percentage grid for intervening on counterfactual exam result to be `pass`. -/
@[expose] def examDoPassGrid : ExamWorld → ExamWorld → ℕ
  | (.yes, .pass), (.no, .pass) => 43 | (.yes, .fail), (.no, .pass) => 21
  | (.no, .pass), (.no, .pass) => 19  | (.no, .fail), (.no, .pass) => 17
  | _, _ => 0

private def examObsMarginal : ExamWorld → ℕ
  | (.yes, .pass) => 43 | (.yes, .fail) => 21 | (.no, .pass) => 19 | (.no, .fail) => 17
private def examDoClassMarginal : ClassAtt → ExamWorld → ℕ
  | .yes, (.yes, .pass) => 64 | .yes, (.yes, .fail) => 36
  | .no, (.no, .pass) => 60   | .no, (.no, .fail) => 40
  | _, _ => 0
private def examSingleMaskWeight : Bool × Bool → ExamWorld → ExamWorld → ℕ
  | (false, false), _, u => examObsMarginal u
  | (true, false), w, u => examDoClassMarginal w.1 u
  | (false, true), w, u => if u = (.no, w.2) then 100 else 0
  | (true, true), w, u => if u = w then 100 else 0

private noncomputable def examVarMask (S₀ : Set ExamVar) : Bool × Bool :=
  (@decide (.classAtt ∈ S₀) (Classical.propDecidable _),
   @decide (.examRes ∈ S₀) (Classical.propDecidable _))
@[simp] private lemma examVarMask_fst (S₀ : Set ExamVar) :
    (examVarMask S₀).1 = true ↔ .classAtt ∈ S₀ := @decide_eq_true_iff _ (Classical.propDecidable _)
@[simp] private lemma examVarMask_snd (S₀ : Set ExamVar) :
    (examVarMask S₀).2 = true ↔ .examRes ∈ S₀ := @decide_eq_true_iff _ (Classical.propDecidable _)
private lemma examVarMask_eq_of {S₀ : Set ExamVar} {b₁ b₂ : Bool}
    (h₁ : (b₁ = true) ↔ .classAtt ∈ S₀) (h₂ : (b₂ = true) ↔ .examRes ∈ S₀) :
    examVarMask S₀ = (b₁, b₂) :=
  Prod.ext (Bool.eq_iff_iff.mpr ((examVarMask_fst S₀).trans h₁.symm))
    (Bool.eq_iff_iff.mpr ((examVarMask_snd S₀).trans h₂.symm))

/-- Single-world marginal percentage weight (over `100`) for intervening on `S₀ : Set ExamVar`. -/
noncomputable def examSingleWorldWeight (S₀ : Set ExamVar) (w u : ExamWorld) : ℕ :=
  examSingleMaskWeight (examVarMask S₀) w u

@[simp] theorem examSingleWorldWeight_empty (w : ExamWorld) :
    examSingleWorldWeight ∅ w (.yes, .pass) = 43 ∧
      examSingleWorldWeight ∅ w (.yes, .fail) = 21 ∧
      examSingleWorldWeight ∅ w (.no, .pass) = 19 ∧
      examSingleWorldWeight ∅ w (.no, .fail) = 17 := by
  have hm := examVarMask_eq_of (S₀ := ∅) (b₁ := false) (b₂ := false) (by simp) (by simp)
  simp [examSingleWorldWeight, hm, examSingleMaskWeight, examObsMarginal]

@[simp] theorem examSingleWorldWeight_examRes (w u : ExamWorld) :
    examSingleWorldWeight {.examRes} w u = if u = (.no, w.2) then 100 else 0 := by
  have hm := examVarMask_eq_of (S₀ := {.examRes}) (b₁ := false) (b₂ := true) (by simp) (by simp)
  simp [examSingleWorldWeight, hm, examSingleMaskWeight]

private def examJointMaskWeight (mF mCF : Bool × Bool) (wF wCF uF uCF : ExamWorld) : ℕ :=
  match mF, mCF with
  | (false, false), (false, false) => examObsGrid uF uCF * 100
  | (false, false), (true, false) =>
      (if wCF.1 = .yes then examDoClassYesGrid uF uCF else examDoClassNoGrid uF uCF) * 100
  | (true, false), (false, false) =>
      (if wF.1 = .yes then examDoClassYesGrid uCF uF else examDoClassNoGrid uCF uF) * 100
  | mF, mCF => examSingleMaskWeight mF wF uF * examSingleMaskWeight mCF wCF uCF

private lemma examSingleMaskWeight_sum :
    ∀ (m : Bool × Bool) (w : ExamWorld), (∑ u : ExamWorld, examSingleMaskWeight m w u) = 100 := by
  decide
private lemma examSingleMaskWeight_det :
    ∀ (m : Bool × Bool) (w u : ExamWorld), examSingleMaskWeight m w u ≠ 0 →
      (m.1 = true → u.1 = w.1) ∧ (m.2 = true → u.2 = w.2) := by decide
private lemma examSingleMaskWeight_congr {m : Bool × Bool} {w₁ w₂ : ExamWorld}
    (h1 : m.1 = true → w₁.1 = w₂.1) (h2 : m.2 = true → w₁.2 = w₂.2) (u : ExamWorld) :
    examSingleMaskWeight m w₁ u = examSingleMaskWeight m w₂ u := by
  rcases m with ⟨_ | _, _ | _⟩ <;> dsimp only [examSingleMaskWeight]
  all_goals first | rw [Prod.ext (h1 rfl) (h2 rfl)] | rw [h2 rfl] | rw [h1 rfl]
private lemma examObsGrid_symm : ∀ u v : ExamWorld, examObsGrid v u = examObsGrid u v := by decide
private lemma examJointMaskWeight_swap (mF mCF : Bool × Bool) (wF wCF uF uCF : ExamWorld) :
    examJointMaskWeight mCF mF wCF wF uCF uF = examJointMaskWeight mF mCF wF wCF uF uCF := by
  rcases mF with ⟨⟨⟩, ⟨⟩⟩ <;> rcases mCF with ⟨⟨⟩, ⟨⟩⟩ <;>
    simp [examJointMaskWeight, examObsGrid_symm, Nat.mul_comm]
private lemma examJointMaskWeight_sum_right (mF mCF : Bool × Bool) (wF wCF uF : ExamWorld) :
    (∑ uCF : ExamWorld, examJointMaskWeight mF mCF wF wCF uF uCF) =
      examSingleMaskWeight mF wF uF * 100 := by
  have h1 : ∀ u : ExamWorld, (∑ v : ExamWorld, examObsGrid u v * 100) = examObsMarginal u * 100 :=
    by decide
  have h2 : ∀ (c : ClassAtt) (u : ExamWorld),
      (∑ v : ExamWorld,
        (if c = .yes then examDoClassYesGrid u v else examDoClassNoGrid u v) * 100) =
        examObsMarginal u * 100 := by decide
  have h3 : ∀ (c : ClassAtt) (u : ExamWorld),
      (∑ v : ExamWorld,
        (if c = .yes then examDoClassYesGrid v u else examDoClassNoGrid v u) * 100) =
        examDoClassMarginal c u * 100 := by decide
  rcases mF with ⟨⟨⟩, ⟨⟩⟩ <;> rcases mCF with ⟨⟨⟩, ⟨⟩⟩ <;> dsimp only [examJointMaskWeight]
  all_goals first | exact h1 uF | exact h2 wCF.1 uF | exact h3 wF.1 uF |
    rw [← Finset.mul_sum, examSingleMaskWeight_sum]
private lemma examJointMaskWeight_sum_left (mF mCF : Bool × Bool) (wF wCF uCF : ExamWorld) :
    (∑ uF : ExamWorld, examJointMaskWeight mF mCF wF wCF uF uCF) =
      examSingleMaskWeight mCF wCF uCF * 100 := by
  simp_rw [examJointMaskWeight_swap mCF mF wCF wF]
  exact examJointMaskWeight_sum_right mCF mF wCF wF uCF
private lemma examJointMaskWeight_sum_total (mF mCF : Bool × Bool) (wF wCF : ExamWorld) :
    (∑ p : ExamWorld × ExamWorld, examJointMaskWeight mF mCF wF wCF p.1 p.2) = 10000 := by
  rw [Fintype.sum_prod_type]
  simp_rw [examJointMaskWeight_sum_right, ← Finset.sum_mul, examSingleMaskWeight_sum]; rfl
private lemma examJointMaskWeight_det {mF mCF : Bool × Bool} {wF wCF uF uCF : ExamWorld}
    (h : examJointMaskWeight mF mCF wF wCF uF uCF ≠ 0) :
    (mF.1 = true → uF.1 = wF.1) ∧ (mF.2 = true → uF.2 = wF.2) ∧
      (mCF.1 = true → uCF.1 = wCF.1) ∧ (mCF.2 = true → uCF.2 = wCF.2) := by
  have hF0 : examSingleMaskWeight mF wF uF ≠ 0 := fun hz ↦ h <| Nat.eq_zero_of_le_zero <| by
    have := Finset.single_le_sum (f := fun v ↦ examJointMaskWeight mF mCF wF wCF uF v)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ uCF)
    rwa [examJointMaskWeight_sum_right, hz, zero_mul] at this
  have hCF0 : examSingleMaskWeight mCF wCF uCF ≠ 0 := fun hz ↦ h <| Nat.eq_zero_of_le_zero <| by
    have := Finset.single_le_sum (f := fun u ↦ examJointMaskWeight mF mCF wF wCF u uCF)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ uF)
    rwa [examJointMaskWeight_sum_left, hz, zero_mul] at this
  exact ⟨(examSingleMaskWeight_det mF wF uF hF0).1, (examSingleMaskWeight_det mF wF uF hF0).2,
    (examSingleMaskWeight_det mCF wCF uCF hCF0).1, (examSingleMaskWeight_det mCF wCF uCF hCF0).2⟩
private lemma examJointMaskWeight_congr {mF mCF : Bool × Bool} {wF₁ wF₂ wCF₁ wCF₂ : ExamWorld}
    (hF1 : mF.1 = true → wF₁.1 = wF₂.1) (hF2 : mF.2 = true → wF₁.2 = wF₂.2)
    (hCF1 : mCF.1 = true → wCF₁.1 = wCF₂.1) (hCF2 : mCF.2 = true → wCF₁.2 = wCF₂.2)
    (uF uCF : ExamWorld) :
    examJointMaskWeight mF mCF wF₁ wCF₁ uF uCF = examJointMaskWeight mF mCF wF₂ wCF₂ uF uCF := by
  rcases mF with ⟨⟨⟩, ⟨⟩⟩ <;> rcases mCF with ⟨⟨⟩, ⟨⟩⟩ <;> dsimp only [examJointMaskWeight]
  all_goals first | rw [hF1 rfl] | rw [hCF1 rfl] |
    rw [examSingleMaskWeight_congr hF1 hF2 uF, examSingleMaskWeight_congr hCF1 hCF2 uCF]

/-! ### 3. Complete 16-Subset Symmetric `examCausalSpace` -/

private noncomputable def examGridMeasure (d : ℕ) (g : ExamWorld → ExamWorld → ℕ) :
    Measure ExamOutcome :=
  ∑ p : ExamWorld × ExamWorld,
    (((g p.1 p.2 : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) • Measure.dirac (examOfWorldProd p)

private lemma examGridMeasure_apply (d : ℕ) (g : ExamWorld → ExamWorld → ℕ)
    (E : Set ExamOutcome) [DecidablePred fun p : ExamWorld × ExamWorld ↦
      examOfWorldProd p ∈ E] :
    examGridMeasure d g E =
      ((((∑ p : ExamWorld × ExamWorld,
        if examOfWorldProd p ∈ E then g p.1 p.2 else 0 : ℕ) : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) := by
  simp only [examGridMeasure, sum_apply, smul_apply, Measure.dirac_apply' _ .of_discrete,
    Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  have hite (p : ExamWorld × ExamWorld) :
      (((g p.1 p.2 : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) * (if examOfWorldProd p ∈ E then 1 else 0) =
        ((((if examOfWorldProd p ∈ E then g p.1 p.2 else 0 : ℕ) : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) := by
    split_ifs <;> simp
  simp_rw [hite, ← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div, ← Nat.cast_sum]

private lemma examGridMeasure_singleton (d : ℕ) (g : ExamWorld → ExamWorld → ℕ)
    (uF uCF : ExamWorld) :
    examGridMeasure d g {examOfWorldProd (uF, uCF)} = (((g uF uCF : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [examGridMeasure_apply]
  refine congrArg (fun n : ℕ ↦ (((n : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞)) ?_
  have hinj : ∀ p : ExamWorld × ExamWorld,
      (examOfWorldProd p ∈ ({examOfWorldProd (uF, uCF)} : Set ExamOutcome)) ↔ p = (uF, uCF) :=
    fun p ↦ ⟨fun h ↦ examOfWorldProd_injective (Set.mem_singleton_iff.mp h),
      fun h ↦ Set.mem_singleton_iff.mpr (congrArg _ h)⟩
  simp_rw [hinj]; simp

private lemma examGridMeasure_mul_const (d c : ℕ) (hc : c ≠ 0) (g : ExamWorld → ExamWorld → ℕ) :
    examGridMeasure (d * c) (fun uF uCF ↦ g uF uCF * c) = examGridMeasure d g := by
  unfold examGridMeasure; refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2; push_cast
  exact mul_div_mul_right (g p.1 p.2 : ℝ≥0) (d : ℝ≥0) (Nat.cast_ne_zero.mpr hc)

private lemma isProbabilityMeasure_examGridMeasure {d : ℕ} {g : ExamWorld → ExamWorld → ℕ}
    (hd : d ≠ 0) (hg : (∑ p : ExamWorld × ExamWorld, g p.1 p.2) = d) :
    IsProbabilityMeasure (examGridMeasure d g) := ⟨by
  rw [examGridMeasure_apply]; simp only [Set.mem_univ, ↓reduceIte, hg]
  rw [div_self (Nat.cast_ne_zero.mpr hd), ENNReal.coe_one]⟩

attribute [irreducible] examGridMeasure

private noncomputable def examKernelGrid (S : Set (ExamVar ⊕ ExamVar)) (ω : ExamOutcome)
    (uF uCF : ExamWorld) : ℕ :=
  examJointMaskWeight (examVarMask (Sum.inl ⁻¹' S)) (examVarMask (Sum.inr ⁻¹' S))
    (examToWorldProd ω).1 (examToWorldProd ω).2 uF uCF

private noncomputable def examKernelMeasure (S : Set (ExamVar ⊕ ExamVar)) (ω : ExamOutcome) :
    Measure ExamOutcome := examGridMeasure 10000 (examKernelGrid S ω)

private lemma examKernelMeasure_congr_on (S : Set (ExamVar ⊕ ExamVar)) {ω₁ ω₂ : ExamOutcome}
    (h : ∀ s ∈ S, ω₁ s = ω₂ s) : examKernelMeasure S ω₁ = examKernelMeasure S ω₂ := by
  unfold examKernelMeasure examKernelGrid; congr 1; ext uF uCF
  exact examJointMaskWeight_congr
    (fun hm ↦ h (.inl .classAtt) (by simpa using hm))
    (fun hm ↦ h (.inl .examRes) (by simpa using hm))
    (fun hm ↦ h (.inr .classAtt) (by simpa using hm))
    (fun hm ↦ h (.inr .examRes) (by simpa using hm)) uF uCF

private lemma measurable_examKernelMeasure (S : Set (ExamVar ⊕ ExamVar)) :
    @Measurable ExamOutcome (Measure ExamOutcome) (cylinderEvents S) _ (examKernelMeasure S) := by
  let clamp : ExamOutcome → ExamOutcome := fun ω ↦ patchConfig S ω examOutcomeYes
  have hclamp :
      @Measurable ExamOutcome ExamOutcome (cylinderEvents S) MeasurableSpace.pi clamp := by
    rw [@measurable_pi_iff _ _ _ (cylinderEvents S)]; intro s
    by_cases hs : s ∈ S
    · rw [show (fun ω ↦ clamp ω s) = fun ω ↦ ω s from
        funext fun ω ↦ patchConfig_of_mem ω examOutcomeYes hs]
      exact measurable_cylinderEvent_apply hs
    · rw [show (fun ω ↦ clamp ω s) = fun _ ↦ examOutcomeYes s from
        funext fun ω ↦ patchConfig_of_notMem ω examOutcomeYes hs]
      exact @measurable_const _ _ _ (cylinderEvents S) _
  rw [show examKernelMeasure S = (examKernelMeasure S) ∘ clamp from funext fun ω ↦
    examKernelMeasure_congr_on S fun s hs ↦ (patchConfig_of_mem ω examOutcomeYes hs).symm]
  exact Measurable.comp (mβ := MeasurableSpace.pi) Measurable.of_discrete hclamp

private noncomputable def examKernel (S : Set (ExamVar ⊕ ExamVar)) :
    @Kernel ExamOutcome ExamOutcome (cylinderEvents S) MeasurableSpace.pi :=
  @Kernel.mk ExamOutcome ExamOutcome (cylinderEvents S) MeasurableSpace.pi
    (examKernelMeasure S) (measurable_examKernelMeasure S)

@[simp] private lemma examKernel_apply (S : Set (ExamVar ⊕ ExamVar)) (ω : ExamOutcome) :
    examKernel S ω = examGridMeasure 10000 (examKernelGrid S ω) := rfl

private instance instIsMarkovKernelExamKernel (S : Set (ExamVar ⊕ ExamVar)) :
    IsMarkovKernel (examKernel S) :=
  ⟨fun _ ↦ isProbabilityMeasure_examGridMeasure (by decide)
    (examJointMaskWeight_sum_total _ _ _ _)⟩

/-- Complete 16-subset symmetric `CounterfactualCausalSpace` for the revision-class and exam model,
realising `examObsGrid`, `examDoClassYesGrid`, `examDoClassNoGrid`, their factual transposes, and
`examDoPassGrid`. -/
noncomputable def examCausalSpace : CounterfactualCausalSpace ExamFiber ExamFiber where
  obs := examGridMeasure 100 examObsGrid
  isProbabilityMeasure_obs := isProbabilityMeasure_examGridMeasure (by decide) (by decide)
  kernel := examKernel
  isMarkovKernel_kernel := instIsMarkovKernelExamKernel
  kernel_empty ω := by
    rw [examKernel_apply]
    have h1 := examVarMask_eq_of (S₀ := Sum.inl ⁻¹' (∅ : Set (ExamVar ⊕ ExamVar)))
      (b₁ := false) (b₂ := false) (by simp) (by simp)
    have h2 := examVarMask_eq_of (S₀ := Sum.inr ⁻¹' (∅ : Set (ExamVar ⊕ ExamVar)))
      (b₁ := false) (b₂ := false) (by simp) (by simp)
    rw [show examKernelGrid ∅ ω = fun uF uCF ↦ examObsGrid uF uCF * 100 from
      funext fun uF ↦ funext fun uCF ↦ by rw [examKernelGrid, h1, h2]; rfl]
    exact examGridMeasure_mul_const 100 100 (by decide) examObsGrid
  kernel_inter_eq_indicator_mul S ω {A B} hA _ := by
    classical
    rw [examKernel_apply, examGridMeasure_apply, examGridMeasure_apply]
    have hmem : ∀ p : ExamWorld × ExamWorld, examKernelGrid S ω p.1 p.2 ≠ 0 →
        (examOfWorldProd p ∈ A ↔ ω ∈ A) := fun p hp ↦ by
      obtain ⟨hF1, hF2, hCF1, hCF2⟩ := examJointMaskWeight_det hp
      refine mem_of_measurableSet_cylinderEvents hA fun s hs ↦ ?_
      rcases s with (_ | _) | (_ | _)
      · exact (examOfWorldProd_inl_classAtt p).trans (hF1 (by simpa using hs))
      · exact (examOfWorldProd_inl_examRes p).trans (hF2 (by simpa using hs))
      · exact (examOfWorldProd_inr_classAtt p).trans (hCF1 (by simpa using hs))
      · exact (examOfWorldProd_inr_examRes p).trans (hCF2 (by simpa using hs))
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, Pi.one_apply, one_mul]
      refine congrArg (fun n : ℕ ↦ (((n : ℝ≥0) / (10000 : ℕ) : ℝ≥0) : ℝ≥0∞)) ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : examKernelGrid S ω p.1 p.2 = 0 <;> simp [hp, (hmem p · |>.mpr hωA)]
    · rw [Set.indicator_of_notMem hωA, zero_mul]
      suffices h0 : (∑ p : ExamWorld × ExamWorld,
          if examOfWorldProd p ∈ A ∩ B then examKernelGrid S ω p.1 p.2 else 0) = 0 by
        rw [h0]; norm_num
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : examKernelGrid S ω p.1 p.2 = 0
      · simp only [hp, ite_self]
      · exact ite_eq_right_iff.mpr fun hm ↦ absurd ((hmem p hp).mp hm.1) hωA
  kernel_factual ω S {A} hA := by
    classical
    rw [examKernel_apply, examKernel_apply, examGridMeasure_apply, examGridMeasure_apply]
    have hindep (uF uCF : ExamWorld) :
        examOfWorldProd (uF, uCF) ∈ A ↔ examOfWorldProd (uF, (.yes, .pass)) ∈ A :=
      mem_of_measurableSet_cylinderEvents hA fun s ⟨v, hv⟩ ↦ by subst hv; cases v <;> rfl
    have hcalc (S' : Set (ExamVar ⊕ ExamVar)) :
        (∑ p : ExamWorld × ExamWorld,
          if examOfWorldProd p ∈ A then examKernelGrid S' ω p.1 p.2 else 0) =
        ∑ uF : ExamWorld, if examOfWorldProd (uF, (.yes, .pass)) ∈ A then
          examSingleMaskWeight (examVarMask (Sum.inl ⁻¹' S')) (examToWorldProd ω).1 uF * 100
        else 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun uF _ ↦ ?_
      simp_rw [hindep uF]; split_ifs <;> [exact examJointMaskWeight_sum_right _ _ _ _ uF; simp]
    have hpre : Sum.inl ⁻¹' (S ∩ factualCoords ExamVar ExamVar) = Sum.inl ⁻¹' S := by
      ext v; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_factualCoords,
        exists_apply_eq_apply, and_true]
    rw [hcalc S, hcalc (S ∩ factualCoords ExamVar ExamVar), hpre]
  kernel_counterfactual ω S {B} hB := by
    classical
    rw [examKernel_apply, examKernel_apply, examGridMeasure_apply, examGridMeasure_apply]
    have hindep (uF uCF : ExamWorld) :
        examOfWorldProd (uF, uCF) ∈ B ↔ examOfWorldProd ((.yes, .pass), uCF) ∈ B :=
      mem_of_measurableSet_cylinderEvents hB fun s ⟨v, hv⟩ ↦ by subst hv; cases v <;> rfl
    have hcalc (S' : Set (ExamVar ⊕ ExamVar)) :
        (∑ p : ExamWorld × ExamWorld,
          if examOfWorldProd p ∈ B then examKernelGrid S' ω p.1 p.2 else 0) =
        ∑ uCF : ExamWorld, if examOfWorldProd ((.yes, .pass), uCF) ∈ B then
          examSingleMaskWeight (examVarMask (Sum.inr ⁻¹' S')) (examToWorldProd ω).2 uCF * 100
        else 0 := by
      rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun uCF _ ↦ ?_
      simp_rw [hindep _ uCF]; split_ifs <;> [exact examJointMaskWeight_sum_left _ _ _ _ uCF; simp]
    have hpre : Sum.inr ⁻¹' (S ∩ counterfactualCoords ExamVar ExamVar) = Sum.inr ⁻¹' S := by
      ext v; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_counterfactualCoords,
        exists_apply_eq_apply, and_true]
    rw [hcalc S, hcalc (S ∩ counterfactualCoords ExamVar ExamVar), hpre]

private lemma examCausalSpace_obs_eq :
    examCausalSpace.obs = examGridMeasure 100 examObsGrid := rfl
private lemma examCausalSpace_kernel_eq (S : Set (ExamVar ⊕ ExamVar)) :
    examCausalSpace.kernel S = examKernel S := rfl

attribute [irreducible] examCausalSpace

/-! ### 4. Agreement with Observational and Interventional Tables and Symmetry -/

/-- Pushing `examCausalSpace.obs` along `examOutcomeEquivWorldProd` recovers `examObsSpace.obs`. -/
theorem examCausalSpace_obs_map_worldProd :
    examCausalSpace.obs.map examOutcomeEquivWorldProd = examObsSpace.obs := by
  classical
  ext E hE
  rw [Measure.map_apply examOutcomeEquivWorldProd.measurable hE,
    show E = ⋃ p ∈ (Finset.univ : Finset (ExamWorld × ExamWorld)).filter (· ∈ E), {p} by
      ext p; simp,
    Set.preimage_iUnion₂,
    measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_iff.mpr fun ω ⟨h1, h2⟩ ↦
      hpq (by simpa using (show examOutcomeEquivWorldProd ω = p from h1).symm.trans h2))
      (fun _ _ ↦ .of_discrete),
    measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
      (fun _ _ ↦ .of_discrete)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpre : examOutcomeEquivWorldProd ⁻¹' {p} = {examOfWorldProd p} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; exact (examOutcomeEquivWorldProd.left_inv ω).symm,
      fun h ↦ by rw [h]; exact examOutcomeEquivWorldProd.right_inv p⟩
  rw [hpre, examCausalSpace_obs_eq, examObsSpace_obs_singleton]
  exact examGridMeasure_singleton 100 examObsGrid p.1 p.2

@[simp] theorem examCausalSpace_obs_singleton (uF uCF : ExamWorld) :
    examCausalSpace.obs {examOutcomeEquivWorldProd.symm (uF, uCF)} =
      ((examObsGrid uF uCF / 100 : ℝ≥0) : ℝ≥0∞) := by
  change examCausalSpace.obs {examOfWorldProd (uF, uCF)} = _
  rw [examCausalSpace_obs_eq]; exact examGridMeasure_singleton 100 examObsGrid uF uCF

private lemma examCausalSpace_kernel_single_eq (s : ExamVar ⊕ ExamVar) (ω : ExamOutcome)
    (g : ExamWorld → ExamWorld → ℕ)
    (hg : ∀ uF uCF, examKernelGrid {s} ω uF uCF = g uF uCF * 100) :
    examCausalSpace.kernel {s} ω = examGridMeasure 100 g := by
  rw [examCausalSpace_kernel_eq, examKernel_apply, show examKernelGrid {s} ω =
    fun uF uCF ↦ g uF uCF * 100 from funext fun uF ↦ funext (hg uF)]
  exact examGridMeasure_mul_const 100 100 (by decide) g

private lemma examCausalSpace_kernel_cfClass_yes_eq {ω : ExamOutcome}
    (hω : ω (.inr .classAtt) = .yes) :
    examCausalSpace.kernel {.inr .classAtt} ω = examGridMeasure 100 examDoClassYesGrid := by
  have h1 := examVarMask_eq_of (S₀ := Sum.inl ⁻¹' ({.inr .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := false) (b₂ := false) (by simp) (by simp)
  have h2 := examVarMask_eq_of (S₀ := Sum.inr ⁻¹' ({.inr .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := true) (b₂ := false) (by simp) (by simp)
  exact examCausalSpace_kernel_single_eq _ ω _ fun uF uCF ↦ by
    simp [examKernelGrid, examToWorldProd, h1, h2, examJointMaskWeight, hω]

private lemma examCausalSpace_kernel_cfClass_no_eq {ω : ExamOutcome}
    (hω : ω (.inr .classAtt) = .no) :
    examCausalSpace.kernel {.inr .classAtt} ω = examGridMeasure 100 examDoClassNoGrid := by
  have h1 := examVarMask_eq_of (S₀ := Sum.inl ⁻¹' ({.inr .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := false) (b₂ := false) (by simp) (by simp)
  have h2 := examVarMask_eq_of (S₀ := Sum.inr ⁻¹' ({.inr .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := true) (b₂ := false) (by simp) (by simp)
  exact examCausalSpace_kernel_single_eq _ ω _ fun uF uCF ↦ by
    simp [examKernelGrid, examToWorldProd, h1, h2, examJointMaskWeight, hω]

private lemma examCausalSpace_kernel_fClass_yes_eq {ω : ExamOutcome}
    (hω : ω (.inl .classAtt) = .yes) :
    examCausalSpace.kernel {.inl .classAtt} ω =
      examGridMeasure 100 (fun uF uCF ↦ examDoClassYesGrid uCF uF) := by
  have h1 := examVarMask_eq_of (S₀ := Sum.inl ⁻¹' ({.inl .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := true) (b₂ := false) (by simp) (by simp)
  have h2 := examVarMask_eq_of (S₀ := Sum.inr ⁻¹' ({.inl .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := false) (b₂ := false) (by simp) (by simp)
  exact examCausalSpace_kernel_single_eq _ ω _ fun uF uCF ↦ by
    simp [examKernelGrid, examToWorldProd, h1, h2, examJointMaskWeight, hω]

private lemma examCausalSpace_kernel_fClass_no_eq {ω : ExamOutcome}
    (hω : ω (.inl .classAtt) = .no) :
    examCausalSpace.kernel {.inl .classAtt} ω =
      examGridMeasure 100 (fun uF uCF ↦ examDoClassNoGrid uCF uF) := by
  have h1 := examVarMask_eq_of (S₀ := Sum.inl ⁻¹' ({.inl .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := true) (b₂ := false) (by simp) (by simp)
  have h2 := examVarMask_eq_of (S₀ := Sum.inr ⁻¹' ({.inl .classAtt} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := false) (b₂ := false) (by simp) (by simp)
  exact examCausalSpace_kernel_single_eq _ ω _ fun uF uCF ↦ by
    simp [examKernelGrid, examToWorldProd, h1, h2, examJointMaskWeight, hω]

private lemma examCausalSpace_kernel_cfExam_pass_eq {ω : ExamOutcome}
    (hω : ω (.inr .examRes) = .pass) :
    examCausalSpace.kernel {.inr .examRes} ω = examGridMeasure 100 examDoPassGrid := by
  have h1 := examVarMask_eq_of (S₀ := Sum.inl ⁻¹' ({.inr .examRes} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := false) (b₂ := false) (by simp) (by simp)
  have h2 := examVarMask_eq_of (S₀ := Sum.inr ⁻¹' ({.inr .examRes} : Set (ExamVar ⊕ ExamVar)))
    (b₁ := false) (b₂ := true) (by simp) (by simp)
  have hpat : ∀ u v : ExamWorld,
      examObsMarginal u * (if v = (.no, .pass) then 100 else 0) = examDoPassGrid u v * 100 := by
    decide
  exact examCausalSpace_kernel_single_eq _ ω _ fun uF uCF ↦ by
    simp [examKernelGrid, examToWorldProd, h1, h2, examJointMaskWeight, examSingleMaskWeight, hω,
      hpat]

/-- Singleton evaluation of `examCausalSpace.kernel {.inr .classAtt}` at `yes` matches
`examDoClassYesGrid`. -/
theorem examCausalSpace_kernel_cfClass_yes {ω : ExamOutcome} (hω : ω (.inr .classAtt) = .yes)
    (uF uCF : ExamWorld) :
    examCausalSpace.kernel {.inr .classAtt} ω {examOutcomeEquivWorldProd.symm (uF, uCF)} =
      ((examDoClassYesGrid uF uCF / 100 : ℝ≥0) : ℝ≥0∞) := by
  rw [examCausalSpace_kernel_cfClass_yes_eq hω]
  exact examGridMeasure_singleton 100 examDoClassYesGrid uF uCF

/-- Singleton evaluation of `examCausalSpace.kernel {.inr .classAtt}` at `no` matches
`examDoClassNoGrid`. -/
theorem examCausalSpace_kernel_cfClass_no {ω : ExamOutcome} (hω : ω (.inr .classAtt) = .no)
    (uF uCF : ExamWorld) :
    examCausalSpace.kernel {.inr .classAtt} ω {examOutcomeEquivWorldProd.symm (uF, uCF)} =
      ((examDoClassNoGrid uF uCF / 100 : ℝ≥0) : ℝ≥0∞) := by
  rw [examCausalSpace_kernel_cfClass_no_eq hω]
  exact examGridMeasure_singleton 100 examDoClassNoGrid uF uCF

/-- Singleton evaluation of `examCausalSpace.kernel {.inl .classAtt}` at `yes` matches the
transpose of `examDoClassYesGrid`. -/
theorem examCausalSpace_kernel_fClass_yes {ω : ExamOutcome} (hω : ω (.inl .classAtt) = .yes)
    (uF uCF : ExamWorld) :
    examCausalSpace.kernel {.inl .classAtt} ω {examOutcomeEquivWorldProd.symm (uF, uCF)} =
      ((examDoClassYesGrid uCF uF / 100 : ℝ≥0) : ℝ≥0∞) := by
  rw [examCausalSpace_kernel_fClass_yes_eq hω]
  exact examGridMeasure_singleton 100 (fun u v ↦ examDoClassYesGrid v u) uF uCF

/-- Singleton evaluation of `examCausalSpace.kernel {.inl .classAtt}` at `no` matches the
transpose of `examDoClassNoGrid`. -/
theorem examCausalSpace_kernel_fClass_no {ω : ExamOutcome} (hω : ω (.inl .classAtt) = .no)
    (uF uCF : ExamWorld) :
    examCausalSpace.kernel {.inl .classAtt} ω {examOutcomeEquivWorldProd.symm (uF, uCF)} =
      ((examDoClassNoGrid uCF uF / 100 : ℝ≥0) : ℝ≥0∞) := by
  rw [examCausalSpace_kernel_fClass_no_eq hω]
  exact examGridMeasure_singleton 100 (fun u v ↦ examDoClassNoGrid v u) uF uCF

/-- Singleton evaluation of `examCausalSpace.kernel {.inr .examRes}` at `pass` matches
`examDoPassGrid`. -/
theorem examCausalSpace_kernel_cfExam_pass {ω : ExamOutcome} (hω : ω (.inr .examRes) = .pass)
    (uF uCF : ExamWorld) :
    examCausalSpace.kernel {.inr .examRes} ω {examOutcomeEquivWorldProd.symm (uF, uCF)} =
      ((examDoPassGrid uF uCF / 100 : ℝ≥0) : ℝ≥0∞) := by
  rw [examCausalSpace_kernel_cfExam_pass_eq hω]
  exact examGridMeasure_singleton 100 examDoPassGrid uF uCF

/-- Intervening simultaneously on factual and counterfactual class attendance agrees on all
counterfactual events with intervening on counterfactual class attendance alone. -/
theorem examCausalSpace_kernel_bothClass_on_counterfactual (ω : ExamOutcome)
    {A : Set ExamOutcome} (hA : MeasurableSet[causalCounterfactualSigma ExamFiber ExamFiber] A) :
    examCausalSpace.kernel {.inl .classAtt, .inr .classAtt} ω A =
      examCausalSpace.kernel {.inr .classAtt} ω A := by
  rw [examCausalSpace.kernel_counterfactual ω {.inl .classAtt, .inr .classAtt} hA]
  refine congrArg (· A) (examCausalSpace.toCausalSpace.kernel_eq_of_eq ?_ ω)
  ext s; rcases s with (_ | _) | (_ | _) <;> simp

/-- `examCausalSpace` is symmetric under exchanging the factual and counterfactual worlds. -/
theorem examCausalSpace_isSymmetric : examCausalSpace.IsSymmetric := by
  classical
  have hmem (x y : ExamWorld) (C D : Set (∀ t : ExamVar, ExamFiber t)) :
      examOfWorldProd (x, y) ∈ sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (C ×ˢ D) ↔
        examConfigEquivWorld.symm x ∈ C ∧ examConfigEquivWorld.symm y ∈ D := by
    simp only [Set.mem_preimage, Set.mem_prod]
    have hL : (sumPiEquivProdPi ExamFiber ExamFiber (examOfWorldProd (x, y))).1 =
        examConfigEquivWorld.symm x := funext fun v ↦ by cases v <;> rfl
    have hR : (sumPiEquivProdPi ExamFiber ExamFiber (examOfWorldProd (x, y))).2 =
        examConfigEquivWorld.symm y := funext fun v ↦ by cases v <;> rfl
    rw [hL, hR]
  refine ⟨fun A B _ _ ↦ ?_, fun A B _ _ S S' ω' ω'' ↦ ?_⟩
  · set E₁ : Set ExamOutcome := sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (A ×ˢ B)
    set E₂ : Set ExamOutcome := sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (B ×ˢ A)
    rw [examCausalSpace_obs_eq]
    conv_lhs => rw [examGridMeasure_apply]
    conv_rhs => rw [examGridMeasure_apply]
    refine congrArg (fun n : ℕ ↦ (((n : ℝ≥0) / (100 : ℕ) : ℝ≥0) : ℝ≥0∞)) ?_
    exact Fintype.sum_equiv (Equiv.prodComm ExamWorld ExamWorld) _ _ fun ⟨u, v⟩ ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, E₁, E₂, hmem, and_comm,
        examObsGrid_symm v u]
  · set E₁ : Set ExamOutcome := sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (A ×ˢ B)
    set E₂ : Set ExamOutcome := sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (B ×ˢ A)
    set w₁ : ExamOutcome := (sumPiEquivProdPi ExamFiber ExamFiber).symm (ω', ω'')
    set w₂ : ExamOutcome := (sumPiEquivProdPi ExamFiber ExamFiber).symm (ω'', ω')
    rw [examCausalSpace_kernel_eq, examCausalSpace_kernel_eq, examKernel_apply, examKernel_apply]
    conv_lhs => rw [examGridMeasure_apply]
    conv_rhs => rw [examGridMeasure_apply]
    refine congrArg (fun n : ℕ ↦ (((n : ℝ≥0) / (10000 : ℕ) : ℝ≥0) : ℝ≥0∞)) ?_
    have hpreL (U V : Set ExamVar) : Sum.inl ⁻¹' (Sum.inl '' U ∪ Sum.inr '' V) = U := by
      ext v; simp
    have hpreR (U V : Set ExamVar) : Sum.inr ⁻¹' (Sum.inl '' U ∪ Sum.inr '' V) = V := by
      ext v; simp
    have hw (a b : ∀ t : ExamVar, ExamFiber t) :
        examToWorldProd ((sumPiEquivProdPi ExamFiber ExamFiber).symm (a, b)) =
          (examConfigEquivWorld a, examConfigEquivWorld b) :=
      Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)
    exact Fintype.sum_equiv (Equiv.prodComm ExamWorld ExamWorld) _ _ fun ⟨u, v⟩ ↦ by
      simp only [Equiv.prodComm_apply, E₁, E₂, w₁, w₂, hmem, examKernelGrid, hpreL, hpreR, hw,
        examJointMaskWeight_swap]
      by_cases hu : examConfigEquivWorld.symm u ∈ A <;>
        by_cases hv : examConfigEquivWorld.symm v ∈ B <;> simp [hu, hv]

/-! ### 5. Unconditional, Conditional, and Cross-World Causal-Effect Queries -/

private lemma examGridMeasure_eq {μ : Measure ExamOutcome} {d : ℕ} {g : ExamWorld → ExamWorld → ℕ}
    (hμ : μ = examGridMeasure d g) {E : Set ExamOutcome} (b : ExamWorld × ExamWorld → Bool)
    (num den : ℕ) {q : ℝ≥0∞} (hd : d ≠ 0 := by decide) (hden : den ≠ 0 := by decide)
    (hb : ∀ p : ExamWorld × ExamWorld, examOfWorldProd p ∈ E ↔ b p = true)
    (heq : (∑ p : ExamWorld × ExamWorld, if b p then g p.1 p.2 else 0) * den =
      num * d := by decide)
    (hq : (((num : ℝ≥0) / den : ℝ≥0) : ℝ≥0∞) = q := by norm_cast; try norm_num) :
    μ E = q := by
  subst hμ hq; classical
  rw [examGridMeasure_apply]; simp_rw [hb]; congr 1
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hden)]
  exact_mod_cast heq

private lemma examGridMeasure_ne_zero {μ : Measure ExamOutcome} {d : ℕ}
    {g : ExamWorld → ExamWorld → ℕ} (hμ : μ = examGridMeasure d g) {E : Set ExamOutcome}
    (b : ExamWorld × ExamWorld → Bool) (num den : ℕ) (hnum : num ≠ 0 := by decide)
    (hd : d ≠ 0 := by decide) (hden : den ≠ 0 := by decide)
    (hb : ∀ p : ExamWorld × ExamWorld, examOfWorldProd p ∈ E ↔ b p = true)
    (heq : (∑ p : ExamWorld × ExamWorld, if b p then g p.1 p.2 else 0) * den =
      num * d := by decide) : μ E ≠ 0 := by
  rw [examGridMeasure_eq hμ b num den hd hden hb heq]; norm_cast; positivity

private lemma examGridMeasure_cond_eq {μ : Measure ExamOutcome} {d : ℕ}
    {g : ExamWorld → ExamWorld → ℕ} (hμ : μ = examGridMeasure d g) {A G : Set ExamOutcome}
    (bA bG : ExamWorld × ExamWorld → Bool) (num den : ℕ) {q : ℝ≥0∞}
    (hd : d ≠ 0 := by decide) (hden : den ≠ 0 := by decide)
    (hbA : ∀ p : ExamWorld × ExamWorld, examOfWorldProd p ∈ A ↔ bA p = true)
    (hbG : ∀ p : ExamWorld × ExamWorld, examOfWorldProd p ∈ G ↔ bG p = true)
    (hG : (∑ p : ExamWorld × ExamWorld, if bG p then g p.1 p.2 else 0) ≠ 0 := by decide)
    (heq : (∑ p : ExamWorld × ExamWorld, if bG p && bA p then g p.1 p.2 else 0) * den =
      num * (∑ p : ExamWorld × ExamWorld, if bG p then g p.1 p.2 else 0) := by decide)
    (hq : (((num : ℝ≥0) / den : ℝ≥0) : ℝ≥0∞) = q := by norm_cast; try norm_num) :
    μ[A | G] = q := by
  subst hμ hq; classical
  set sg : ℕ := ∑ p : ExamWorld × ExamWorld, if bG p = true then g p.1 p.2 else 0
  set sga : ℕ := ∑ p : ExamWorld × ExamWorld, if (bG p && bA p) = true then g p.1 p.2 else 0
  have hGm : examGridMeasure d g G = (((sg : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) := by
    rw [examGridMeasure_apply]; simp_rw [hbG]; rfl
  have hGAm : examGridMeasure d g (G ∩ A) = (((sga : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞) := by
    rw [examGridMeasure_apply]
    refine congrArg (fun n : ℕ ↦ (((n : ℝ≥0) / d : ℝ≥0) : ℝ≥0∞)) ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Set.mem_inter_iff, hbG p, hbA p]
  have hgd0 : ((sg : ℝ≥0) / (d : ℝ≥0)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hG) (Nat.cast_ne_zero.mpr hd)
  rw [ProbabilityTheory.cond_apply .of_discrete, hGm, hGAm, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.coe_div hgd0]
  congr 1
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hd),
    div_eq_div_iff (Nat.cast_ne_zero.mpr hG) (Nat.cast_ne_zero.mpr hden)]
  exact_mod_cast heq

/-- Counterfactual event that the student passes the exam (`ω (.inr .examRes) = .pass`). -/
@[expose] def examCFPassEvent : Set ExamOutcome := {ω | ω (.inr .examRes) = .pass}
/-- Counterfactual event that the student attends the class (`ω (.inr .classAtt) = .yes`). -/
@[expose] def examCFClassYesEvent : Set ExamOutcome := {ω | ω (.inr .classAtt) = .yes}
/-- Factual event that the student misses the class and fails the exam. -/
@[expose] def examFNoClassFailEvent : Set ExamOutcome :=
  {ω | ω (.inl .classAtt) = .no ∧ ω (.inl .examRes) = .fail}
/-- Factual event that the student passes the exam (`ω (.inl .examRes) = .pass`). -/
@[expose] def examFPassEvent : Set ExamOutcome := {ω | ω (.inl .examRes) = .pass}
/-- Factual event that the student attends the class and passes the exam. -/
@[expose] def examFYesClassPassEvent : Set ExamOutcome :=
  {ω | ω (.inl .classAtt) = .yes ∧ ω (.inl .examRes) = .pass}

@[simp] theorem mem_examCFPassEvent (ω : ExamOutcome) :
    ω ∈ examCFPassEvent ↔ ω (.inr .examRes) = .pass := Iff.rfl
@[simp] theorem mem_examCFClassYesEvent (ω : ExamOutcome) :
    ω ∈ examCFClassYesEvent ↔ ω (.inr .classAtt) = .yes := Iff.rfl
@[simp] theorem mem_examFNoClassFailEvent (ω : ExamOutcome) :
    ω ∈ examFNoClassFailEvent ↔ ω (.inl .classAtt) = .no ∧ ω (.inl .examRes) = .fail := Iff.rfl
@[simp] theorem mem_examFPassEvent (ω : ExamOutcome) :
    ω ∈ examFPassEvent ↔ ω (.inl .examRes) = .pass := Iff.rfl
@[simp] theorem mem_examFYesClassPassEvent (ω : ExamOutcome) :
    ω ∈ examFYesClassPassEvent ↔ ω (.inl .classAtt) = .yes ∧ ω (.inl .examRes) = .pass := Iff.rfl

private lemma ofWorldProd_mem_cfPass :
    ∀ p : ExamWorld × ExamWorld, examOfWorldProd p ∈ examCFPassEvent ↔ (p.2.2 == .pass) = true :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
    simp only [mem_examCFPassEvent, examOfWorldProd_inr_examRes, beq_iff_eq]; exact Iff.rfl
private lemma ofWorldProd_mem_cfClassYes :
    ∀ p : ExamWorld × ExamWorld,
      examOfWorldProd p ∈ examCFClassYesEvent ↔ (p.2.1 == .yes) = true :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
    simp only [mem_examCFClassYesEvent, examOfWorldProd_inr_classAtt, beq_iff_eq]; exact Iff.rfl
private lemma ofWorldProd_mem_fNoClassFail :
    ∀ p : ExamWorld × ExamWorld,
      examOfWorldProd p ∈ examFNoClassFailEvent ↔ ((p.1.1 == .no) && (p.1.2 == .fail)) = true :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
    simp only [mem_examFNoClassFailEvent, examOfWorldProd_inl_classAtt,
      examOfWorldProd_inl_examRes, Bool.and_eq_true, beq_iff_eq]; exact Iff.rfl
private lemma ofWorldProd_mem_fPass :
    ∀ p : ExamWorld × ExamWorld, examOfWorldProd p ∈ examFPassEvent ↔ (p.1.2 == .pass) = true :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
    simp only [mem_examFPassEvent, examOfWorldProd_inl_examRes, beq_iff_eq]; exact Iff.rfl
private lemma ofWorldProd_mem_fYesClassPass :
    ∀ p : ExamWorld × ExamWorld,
      examOfWorldProd p ∈ examFYesClassPassEvent ↔ ((p.1.1 == .yes) && (p.1.2 == .pass)) = true :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
    simp only [mem_examFYesClassPassEvent, examOfWorldProd_inl_classAtt,
      examOfWorldProd_inl_examRes, Bool.and_eq_true, beq_iff_eq]; exact Iff.rfl

theorem measurableSet_examCFPassEvent_cyl :
    MeasurableSet[cylinderEvents (X := Sum.elim ExamFiber ExamFiber) {.inr .examRes}]
      examCFPassEvent := by
  change MeasurableSet[cylinderEvents (X := Sum.elim ExamFiber ExamFiber) {.inr .examRes}]
    ((fun ω : ExamOutcome ↦ ω (.inr .examRes)) ⁻¹' {.pass})
  exact measurable_cylinderEvent_apply (Set.mem_singleton (Sum.inr ExamVar.examRes))
    (measurableSet_singleton ExamRes.pass)

theorem measurableSet_examCFPassEvent :
    MeasurableSet[causalCounterfactualSigma ExamFiber ExamFiber] examCFPassEvent :=
  cylinderEvents_mono (Set.singleton_subset_iff.mpr (inr_mem_counterfactualCoords .examRes)) _
    measurableSet_examCFPassEvent_cyl

theorem measurableSet_examCFClassYesEvent_cyl :
    MeasurableSet[cylinderEvents (X := Sum.elim ExamFiber ExamFiber) {.inr .classAtt}]
      examCFClassYesEvent := by
  change MeasurableSet[cylinderEvents (X := Sum.elim ExamFiber ExamFiber) {.inr .classAtt}]
    ((fun ω : ExamOutcome ↦ ω (.inr .classAtt)) ⁻¹' {.yes})
  exact measurable_cylinderEvent_apply (Set.mem_singleton (Sum.inr ExamVar.classAtt))
    (measurableSet_singleton ClassAtt.yes)

/-- Unconditional active causal effect of counterfactual class attendance `{.inr .classAtt}` on
`examCFPassEvent`: interventional pass probabilities `64/100` (`yes`) and `60/100` (`no`) bracket
the observational pass probability `62/100`. -/
theorem examCausalSpace_unconditional_cfClass_effect :
    examCausalSpace.obs examCFPassEvent = ((62 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.kernel {.inr .classAtt} examOutcomeYes examCFPassEvent =
        ((64 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.kernel {.inr .classAtt} examOutcomeNo examCFPassEvent =
        ((60 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      ((60 / 100 : ℝ≥0) : ℝ≥0∞) < ((62 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      ((62 / 100 : ℝ≥0) : ℝ≥0∞) < ((64 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffect {.inr .classAtt} examCFPassEvent ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffectSigma {.inr .classAtt}
        (causalCounterfactualSigma ExamFiber ExamFiber) := by
  have hobs := examGridMeasure_eq examCausalSpace_obs_eq (fun p ↦ p.2.2 == .pass) 62 100
    (hb := ofWorldProd_mem_cfPass)
  have hyes := examGridMeasure_eq (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.2 == .pass) 64 100 (hb := ofWorldProd_mem_cfPass)
  have hno := examGridMeasure_eq (examCausalSpace_kernel_cfClass_no_eq (ω := examOutcomeNo) rfl)
    (fun p ↦ p.2.2 == .pass) 60 100 (hb := ofWorldProd_mem_cfPass)
  have hact : examCausalSpace.toCausalSpace.HasActiveCausalEffect
      {.inr .classAtt} examCFPassEvent :=
    CausalSpace.hasActiveCausalEffect_iff.mpr
      ⟨examOutcomeYes, by rw [hyes, hobs]; norm_cast; norm_num⟩
  exact ⟨hobs, hyes, hno, by norm_cast; norm_num, by norm_cast; norm_num, hact,
    CausalSpace.hasActiveCausalEffectSigma_iff.mpr
      ⟨examCFPassEvent, measurableSet_examCFPassEvent, hact⟩⟩

/-- Conditional causal-effect query given factual non-attendance and failure
(`examFNoClassFailEvent`): forcing counterfactual class attendance raises the conditional pass
probability from `3/17` to `4/17` (below `62/100`), witnessing an active conditional effect. -/
theorem examCausalSpace_query_a_noClassFail_doYes :
    (examCausalSpace.kernel {.inr .classAtt} examOutcomeYes)[examCFPassEvent |
        examFNoClassFailEvent] = ((4 / 17 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.obs[examCFPassEvent | examFNoClassFailEvent] = ((3 / 17 : ℝ≥0) : ℝ≥0∞) ∧
      ((3 / 17 : ℝ≥0) : ℝ≥0∞) < ((4 / 17 : ℝ≥0) : ℝ≥0∞) ∧
      ((4 / 17 : ℝ≥0) : ℝ≥0∞) < ((62 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.toCausalSpace.HasActiveCondCausalEffect {.inr .classAtt}
        examCFPassEvent examFNoClassFailEvent := by
  have hdo := examGridMeasure_cond_eq
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 4 17
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fNoClassFail)
  have hobs := examGridMeasure_cond_eq examCausalSpace_obs_eq
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 3 17
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fNoClassFail)
  have hGobs := examGridMeasure_ne_zero (E := examFNoClassFailEvent) examCausalSpace_obs_eq
    (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 17 100 (hb := ofWorldProd_mem_fNoClassFail)
  have hGdo := examGridMeasure_ne_zero (E := examFNoClassFailEvent)
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 17 100 (hb := ofWorldProd_mem_fNoClassFail)
  exact ⟨hdo, hobs, by norm_cast; norm_num, by norm_cast; norm_num,
    CausalSpace.hasActiveCondCausalEffect_iff.mpr
      ⟨examOutcomeYes, hGobs, hGdo, by rw [hdo, hobs]; norm_cast; norm_num⟩⟩

/-- Conditional causal-effect query given factual exam pass (`examFPassEvent`): preventing
counterfactual class attendance yields `26/31` (`52/62`), observational conditioning yields
`27/31` (`54/62`), and forcing attendance yields `55/62`, with both `yes` and `no` witnessing an
active conditional causal effect. -/
theorem examCausalSpace_query_b_fPass :
    (examCausalSpace.kernel {.inr .classAtt} examOutcomeNo)[examCFPassEvent | examFPassEvent] =
        ((26 / 31 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.obs[examCFPassEvent | examFPassEvent] = ((27 / 31 : ℝ≥0) : ℝ≥0∞) ∧
      (examCausalSpace.kernel {.inr .classAtt} examOutcomeYes)[examCFPassEvent | examFPassEvent] =
        ((55 / 62 : ℝ≥0) : ℝ≥0∞) ∧
      ((62 / 100 : ℝ≥0) : ℝ≥0∞) < ((26 / 31 : ℝ≥0) : ℝ≥0∞) ∧
      ((26 / 31 : ℝ≥0) : ℝ≥0∞) < ((27 / 31 : ℝ≥0) : ℝ≥0∞) ∧
      ((27 / 31 : ℝ≥0) : ℝ≥0∞) < ((55 / 62 : ℝ≥0) : ℝ≥0∞) ∧
      (examCausalSpace.kernel {.inr .classAtt} examOutcomeNo)[examCFPassEvent | examFPassEvent] ≠
        examCausalSpace.obs[examCFPassEvent | examFPassEvent] ∧
      (examCausalSpace.kernel {.inr .classAtt} examOutcomeYes)[examCFPassEvent | examFPassEvent] ≠
        examCausalSpace.obs[examCFPassEvent | examFPassEvent] ∧
      examCausalSpace.toCausalSpace.HasActiveCondCausalEffect {.inr .classAtt}
        examCFPassEvent examFPassEvent := by
  have hno := examGridMeasure_cond_eq
    (examCausalSpace_kernel_cfClass_no_eq (ω := examOutcomeNo) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ p.1.2 == .pass) 26 31
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fPass)
  have hobs := examGridMeasure_cond_eq examCausalSpace_obs_eq
    (fun p ↦ p.2.2 == .pass) (fun p ↦ p.1.2 == .pass) 27 31
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fPass)
  have hyes := examGridMeasure_cond_eq
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ p.1.2 == .pass) 55 62
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fPass)
  have hGobs := examGridMeasure_ne_zero (E := examFPassEvent) examCausalSpace_obs_eq
    (fun p ↦ p.1.2 == .pass) 62 100 (hb := ofWorldProd_mem_fPass)
  have hGyes := examGridMeasure_ne_zero (E := examFPassEvent)
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.1.2 == .pass) 62 100 (hb := ofWorldProd_mem_fPass)
  have hne_no : (examCausalSpace.kernel {.inr .classAtt} examOutcomeNo)[examCFPassEvent |
      examFPassEvent] ≠ examCausalSpace.obs[examCFPassEvent | examFPassEvent] := by
    rw [hno, hobs]; norm_cast; norm_num
  have hne_yes : (examCausalSpace.kernel {.inr .classAtt} examOutcomeYes)[examCFPassEvent |
      examFPassEvent] ≠ examCausalSpace.obs[examCFPassEvent | examFPassEvent] := by
    rw [hyes, hobs]; norm_cast; norm_num
  exact ⟨hno, hobs, hyes, by norm_cast; norm_num, by norm_cast; norm_num, by norm_cast; norm_num,
    hne_no, hne_yes, CausalSpace.hasActiveCondCausalEffect_iff.mpr
      ⟨examOutcomeYes, hGobs, hGyes, hne_yes⟩⟩

/-- Conditional causal-effect query given factual class attendance and exam pass
(`examFYesClassPassEvent`): forcing counterfactual class attendance still shifts the conditional
pass probability from `38/43` to `39/43`. -/
theorem examCausalSpace_query_c_yesClassPass_doYes :
    examCausalSpace.obs[examCFPassEvent | examFYesClassPassEvent] = ((38 / 43 : ℝ≥0) : ℝ≥0∞) ∧
      (examCausalSpace.kernel {.inr .classAtt} examOutcomeYes)[examCFPassEvent |
        examFYesClassPassEvent] = ((39 / 43 : ℝ≥0) : ℝ≥0∞) ∧
      ((38 / 43 : ℝ≥0) : ℝ≥0∞) < ((39 / 43 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.toCausalSpace.HasActiveCondCausalEffect {.inr .classAtt}
        examCFPassEvent examFYesClassPassEvent := by
  have hobs := examGridMeasure_cond_eq examCausalSpace_obs_eq
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .yes) && (p.1.2 == .pass)) 38 43
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fYesClassPass)
  have hyes := examGridMeasure_cond_eq
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .yes) && (p.1.2 == .pass)) 39 43
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fYesClassPass)
  have hGobs := examGridMeasure_ne_zero (E := examFYesClassPassEvent) examCausalSpace_obs_eq
    (fun p ↦ (p.1.1 == .yes) && (p.1.2 == .pass)) 43 100 (hb := ofWorldProd_mem_fYesClassPass)
  have hGyes := examGridMeasure_ne_zero (E := examFYesClassPassEvent)
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ (p.1.1 == .yes) && (p.1.2 == .pass)) 43 100 (hb := ofWorldProd_mem_fYesClassPass)
  exact ⟨hobs, hyes, by norm_cast; norm_num,
    CausalSpace.hasActiveCondCausalEffect_iff.mpr
      ⟨examOutcomeYes, hGobs, hGyes, by rw [hyes, hobs]; norm_cast; norm_num⟩⟩

/-- Outcome-level asymmetry given factual non-attendance and failure (`examFNoClassFailEvent`):
preventing counterfactual class attendance leaves the conditional pass probability unchanged at
`3/17`, whereas forcing attendance shifts it to `4/17 ≠ 3/17`. -/
theorem examCausalSpace_query_d_noClassFail_doNo_vs_doYes :
    (examCausalSpace.kernel {.inr .classAtt} examOutcomeNo)[examCFPassEvent |
        examFNoClassFailEvent] = ((3 / 17 : ℝ≥0) : ℝ≥0∞) ∧
      (examCausalSpace.kernel {.inr .classAtt} examOutcomeNo)[examCFPassEvent |
        examFNoClassFailEvent] = examCausalSpace.obs[examCFPassEvent | examFNoClassFailEvent] ∧
      (examCausalSpace.kernel {.inr .classAtt} examOutcomeYes)[examCFPassEvent |
        examFNoClassFailEvent] ≠ examCausalSpace.obs[examCFPassEvent | examFNoClassFailEvent] := by
  have hno := examGridMeasure_cond_eq
    (examCausalSpace_kernel_cfClass_no_eq (ω := examOutcomeNo) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 3 17
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fNoClassFail)
  have hobs := examGridMeasure_cond_eq examCausalSpace_obs_eq
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 3 17
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fNoClassFail)
  have hyes := examGridMeasure_cond_eq
    (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ (p.1.1 == .no) && (p.1.2 == .fail)) 4 17
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fNoClassFail)
  exact ⟨hno, hno.trans hobs.symm, by rw [hyes, hobs]; norm_cast; norm_num⟩

/-- Cross-world conditional causal effect: factual class attendance `{.inl .classAtt}` has **no**
unconditional causal effect on counterfactual exam pass `examCFPassEvent`, yet has an **active
conditional causal effect** on `examCFPassEvent` given factual exam pass `examFPassEvent`
(`55/64 ≠ 27/31`). -/
theorem examCausalSpace_cross_world_condCausalEffect :
    examCausalSpace.toCausalSpace.HasNoCausalEffect {.inl .classAtt} examCFPassEvent ∧
      (examCausalSpace.kernel {.inl .classAtt} examOutcomeYes)[examCFPassEvent | examFPassEvent] =
        ((55 / 64 : ℝ≥0) : ℝ≥0∞) ∧
      ((55 / 64 : ℝ≥0) : ℝ≥0∞) ≠ ((27 / 31 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.toCausalSpace.HasActiveCondCausalEffect {.inl .classAtt}
        examCFPassEvent examFPassEvent := by
  have hno := (CausalSpace.hasNoCausalEffectSigma_iff.mp
    (examCausalSpace.hasNoCausalEffectSigma_counterfactual_of_subset_factual
      (Set.singleton_subset_iff.mpr (inl_mem_factualCoords .classAtt))))
    measurableSet_examCFPassEvent
  have hcond := examGridMeasure_cond_eq
    (examCausalSpace_kernel_fClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.2 == .pass) (fun p ↦ p.1.2 == .pass) 55 64
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fPass)
  have hobs := examGridMeasure_cond_eq examCausalSpace_obs_eq
    (fun p ↦ p.2.2 == .pass) (fun p ↦ p.1.2 == .pass) 27 31
    (hbA := ofWorldProd_mem_cfPass) (hbG := ofWorldProd_mem_fPass)
  have hGobs := examGridMeasure_ne_zero (E := examFPassEvent) examCausalSpace_obs_eq
    (fun p ↦ p.1.2 == .pass) 62 100 (hb := ofWorldProd_mem_fPass)
  have hGf := examGridMeasure_ne_zero (E := examFPassEvent)
    (examCausalSpace_kernel_fClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.1.2 == .pass) 64 100 (hb := ofWorldProd_mem_fPass)
  have hne : ((55 / 64 : ℝ≥0) : ℝ≥0∞) ≠ ((27 / 31 : ℝ≥0) : ℝ≥0∞) := by norm_cast; norm_num
  exact ⟨hno, hcond, hne, CausalSpace.hasActiveCondCausalEffect_iff.mpr
    ⟨examOutcomeYes, hGobs, hGf, by rw [hcond, hobs]; exact hne⟩⟩

/-! ### 6. Cyclic Causal Relationship and Non-Realisability by Any `UniquelySolvableSCM` -/

/-- Bidirectional active causal cycle in the counterfactual world of `examCausalSpace`:
`{.inr .classAtt}` has an active causal effect on `{.inr .examRes}` (`64/100 ≠ 62/100`), and
`{.inr .examRes}` has an active causal effect on `{.inr .classAtt}` (`0 ≠ 64/100`). -/
theorem examCausalSpace_cyclic_activeCausalEffects :
    examCausalSpace.obs examCFClassYesEvent = ((64 / 100 : ℝ≥0) : ℝ≥0∞) ∧
      examCausalSpace.kernel {.inr .examRes} examOutcomeYes examCFClassYesEvent = 0 ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffect {.inr .classAtt} examCFPassEvent ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffect {.inr .examRes} examCFClassYesEvent ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffectSigma {.inr .classAtt}
        (cylinderEvents {.inr .examRes}) ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffectSigma {.inr .examRes}
        (cylinderEvents {.inr .classAtt}) := by
  have hobsC := examGridMeasure_eq examCausalSpace_obs_eq (fun p ↦ p.2.1 == .yes) 64 100
    (hb := ofWorldProd_mem_cfClassYes)
  have hdoC := examGridMeasure_eq
    (examCausalSpace_kernel_cfExam_pass_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.1 == .yes) 0 1 (q := 0) (hq := by norm_num) (hb := ofWorldProd_mem_cfClassYes)
  have hact1 := examCausalSpace_unconditional_cfClass_effect.2.2.2.2.2.1
  have hact2 : examCausalSpace.toCausalSpace.HasActiveCausalEffect
      {.inr .examRes} examCFClassYesEvent :=
    CausalSpace.hasActiveCausalEffect_iff.mpr
      ⟨examOutcomeYes, by rw [hdoC, hobsC]; norm_cast; norm_num⟩
  exact ⟨hobsC, hdoC, hact1, hact2,
    CausalSpace.hasActiveCausalEffectSigma_iff.mpr
      ⟨examCFPassEvent, measurableSet_examCFPassEvent_cyl, hact1⟩,
    CausalSpace.hasActiveCausalEffectSigma_iff.mpr
      ⟨examCFClassYesEvent, measurableSet_examCFClassYesEvent_cyl, hact2⟩⟩

/-- **SCM non-realisability of `examCausalSpace` (including cyclic SCMs)**: over any exogenous
noise index `ιU` and measurable spaces `U`, no `UniquelySolvableSCM U ExamFiber` can
simultaneously realise the counterfactual observational marginal of `examCausalSpace.obs` and the
counterfactual `do(examRes = .pass)` interventional marginal of `examCausalSpace.kernel`. -/
theorem not_exists_scm_realising_examCausalSpace {ιU : Type*} {U : ιU → Type*}
    [∀ k, MeasurableSpace (U k)] {ω_pass : ExamOutcome} (hpass : ω_pass (.inr .examRes) = .pass) :
    ¬ ∃ (M : UniquelySolvableSCM U ExamFiber) (x_P : ∀ v : ExamVar, ExamFiber v),
      x_P .examRes = .pass ∧
        M.obsLaw = examCausalSpace.obs.map (fun ω (v : ExamVar) ↦ ω (.inr v)) ∧
        M.exoMeasure.map (M.response {.examRes} x_P) =
          (examCausalSpace.kernel {.inr .examRes} ω_pass).map
            (fun ω (v : ExamVar) ↦ ω (.inr v)) := by
  let cfProj : ExamOutcome → ∀ v : ExamVar, ExamFiber v := fun ω v ↦ ω (.inr v)
  have hmProj : Measurable cfProj := measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (Sum.inr v)
  let E : Set (∀ v : ExamVar, ExamFiber v) := {x | x .classAtt = .yes}
  have hE : MeasurableSet E := by
    change MeasurableSet ((fun x : ∀ v : ExamVar, ExamFiber v ↦ x .classAtt) ⁻¹' {.yes})
    exact measurable_pi_apply ExamVar.classAtt (measurableSet_singleton ClassAtt.yes)
  have hP : MeasurableSet {x : ∀ v : ExamVar, ExamFiber v | x .examRes = .pass} := by
    change MeasurableSet ((fun x : ∀ v : ExamVar, ExamFiber v ↦ x .examRes) ⁻¹' {.pass})
    exact measurable_pi_apply ExamVar.examRes (measurableSet_singleton ExamRes.pass)
  have hpos : (examCausalSpace.obs.map cfProj)
      ({x : ∀ v : ExamVar, ExamFiber v | x .examRes = .pass} ∩ E) ≠ 0 := by
    rw [Measure.map_apply hmProj (hP.inter hE)]
    exact examGridMeasure_ne_zero examCausalSpace_obs_eq
      (E := cfProj ⁻¹' ({x : ∀ v : ExamVar, ExamFiber v | x .examRes = .pass} ∩ E))
      (fun p ↦ (p.2.2 == .pass) && (p.2.1 == .yes)) 43 100
      (hb := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        dsimp only [cfProj, E]; simp only [Bool.and_eq_true, beq_iff_eq]; exact Iff.rfl)
  have hzero : ((examCausalSpace.kernel {.inr .examRes} ω_pass).map cfProj) E = 0 := by
    rw [Measure.map_apply hmProj hE]
    exact examGridMeasure_eq (examCausalSpace_kernel_cfExam_pass_eq hpass)
      (fun p ↦ p.2.1 == .yes) 0 1
      (hb := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        dsimp only [cfProj, E]; simp only [beq_iff_eq]; exact Iff.rfl)
  exact not_exists_scm_pos_obs_zero_intervene (ιU := ιU) (U := U)
    ExamVar.examRes ExamRes.pass hE hpos hzero

/-- **Acyclic SCM obstruction for the bidirectional interventional marginals**: over any exogenous
noise spaces `U`, no acyclic `UniquelySolvableSCM U ExamFiber` can realise both single-variable
interventional marginals (`do(classAtt = .yes)` shifting `examRes = .pass` from `62/100` to
`64/100` and `do(examRes = .pass)` shifting `classAtt = .yes` from `64/100` to `0`). -/
theorem not_exists_acyclic_scm_realising_examCausalSpace_marginals {ιU : Type*} {U : ιU → Type*}
    [∀ k, MeasurableSpace (U k)] {ω_yes ω_pass : ExamOutcome}
    (hyes : ω_yes (.inr .classAtt) = .yes) (hpass : ω_pass (.inr .examRes) = .pass) :
    ¬ ∃ (M : UniquelySolvableSCM U ExamFiber) (_ : WellFounded (fun j i ↦ j ∈ M.pa i))
        (x_Y x_P : ∀ v : ExamVar, ExamFiber v),
      M.obsLaw.map (fun v ↦ v .examRes) =
          examCausalSpace.obs.map (fun ω : ExamOutcome ↦ (ω (.inr .examRes) : ExamRes)) ∧
        M.obsLaw.map (fun v ↦ v .classAtt) =
          examCausalSpace.obs.map (fun ω : ExamOutcome ↦ (ω (.inr .classAtt) : ClassAtt)) ∧
        (M.exoMeasure.map (M.response {.classAtt} x_Y)).map (fun v ↦ v .examRes) =
          (examCausalSpace.kernel {.inr .classAtt} ω_yes).map
            (fun ω : ExamOutcome ↦ (ω (.inr .examRes) : ExamRes)) ∧
        (M.exoMeasure.map (M.response {.examRes} x_P)).map (fun v ↦ v .classAtt) =
          (examCausalSpace.kernel {.inr .examRes} ω_pass).map
            (fun ω : ExamOutcome ↦ (ω (.inr .classAtt) : ClassAtt)) := by
  rintro ⟨M, hwf, x_Y, x_P, hobsE, hobsC, hdoY, hdoP⟩
  rcases M.two_var_acyclic_one_dir_invariant hwf examVar_univ (by decide) with hinvC | hinvE
  · have heq := congrArg (· {ClassAtt.yes}) (hinvC x_P)
    rw [hdoP, hobsC] at heq
    have h1 : ((examCausalSpace.kernel {.inr .examRes} ω_pass).map
        (fun ω : ExamOutcome ↦ (ω (.inr .classAtt) : ClassAtt))) {ClassAtt.yes} = 0 := by
      rw [Measure.map_apply (measurable_pi_apply (Sum.inr ExamVar.classAtt))
        (measurableSet_singleton ClassAtt.yes)]
      exact examGridMeasure_eq (examCausalSpace_kernel_cfExam_pass_eq hpass)
        (fun p ↦ p.2.1 == .yes) 0 1 (hb := ofWorldProd_mem_cfClassYes)
    have h2 : (examCausalSpace.obs.map
        (fun ω : ExamOutcome ↦ (ω (.inr .classAtt) : ClassAtt))) {ClassAtt.yes} =
        ((64 / 100 : ℝ≥0) : ℝ≥0∞) := by
      rw [Measure.map_apply (measurable_pi_apply (Sum.inr ExamVar.classAtt))
        (measurableSet_singleton ClassAtt.yes)]
      exact examGridMeasure_eq examCausalSpace_obs_eq (fun p ↦ p.2.1 == .yes) 64 100
        (hb := ofWorldProd_mem_cfClassYes)
    have hcontra : (0 : ℝ≥0∞) = ((64 / 100 : ℝ≥0) : ℝ≥0∞) := h1.symm.trans (heq.trans h2)
    norm_cast at hcontra; norm_num at hcontra
  · have heq := congrArg (· {ExamRes.pass}) (hinvE x_Y)
    rw [hdoY, hobsE] at heq
    have h1 : ((examCausalSpace.kernel {.inr .classAtt} ω_yes).map
        (fun ω : ExamOutcome ↦ (ω (.inr .examRes) : ExamRes))) {ExamRes.pass} =
        ((64 / 100 : ℝ≥0) : ℝ≥0∞) := by
      rw [Measure.map_apply (measurable_pi_apply (Sum.inr ExamVar.examRes))
        (measurableSet_singleton ExamRes.pass)]
      exact examGridMeasure_eq (examCausalSpace_kernel_cfClass_yes_eq hyes)
        (fun p ↦ p.2.2 == .pass) 64 100 (hb := ofWorldProd_mem_cfPass)
    have h2 : (examCausalSpace.obs.map
        (fun ω : ExamOutcome ↦ (ω (.inr .examRes) : ExamRes))) {ExamRes.pass} =
        ((62 / 100 : ℝ≥0) : ℝ≥0∞) := by
      rw [Measure.map_apply (measurable_pi_apply (Sum.inr ExamVar.examRes))
        (measurableSet_singleton ExamRes.pass)]
      exact examGridMeasure_eq examCausalSpace_obs_eq (fun p ↦ p.2.2 == .pass) 62 100
        (hb := ofWorldProd_mem_cfPass)
    have hcontra : ((64 / 100 : ℝ≥0) : ℝ≥0∞) = ((62 / 100 : ℝ≥0) : ℝ≥0∞) :=
      h1.symm.trans (heq.trans h2)
    norm_cast at hcontra; norm_num at hcontra

private lemma examCausalSpace_intervene_cfClass_yes_obs (E : Set ExamOutcome) :
    (examCausalSpace.intervene {.inr .classAtt}
      (@Measure.dirac _ (cylinderEvents {.inr .classAtt}) examOutcomeYes)).obs E =
    examCausalSpace.kernel {.inr .classAtt} examOutcomeYes E := by
  change examCausalSpace.toCausalSpace.interveneObs {.inr .classAtt}
    (@Measure.dirac _ (cylinderEvents {.inr .classAtt}) examOutcomeYes) E = _
  rw [CausalSpace.interveneObs_apply _ _ _ .of_discrete]
  have hm : @Measurable ExamOutcome ℝ≥0∞
      (cylinderEvents ({Sum.inr ExamVar.classAtt} : Set (ExamVar ⊕ ExamVar))) inferInstance
      (fun ω : ExamOutcome ↦ examCausalSpace.kernel {.inr .classAtt} ω E) :=
    (examCausalSpace.kernel {.inr .classAtt}).measurable_coe .of_discrete
  exact @lintegral_dirac' ExamOutcome
    (cylinderEvents ({Sum.inr ExamVar.classAtt} : Set (ExamVar ⊕ ExamVar)))
    (f := fun ω : ExamOutcome ↦ examCausalSpace.kernel {.inr .classAtt} ω E) examOutcomeYes hm

private lemma examCausalSpace_kernel_cfClass_yes_cfClassYes :
    examCausalSpace.kernel {.inr .classAtt} examOutcomeYes examCFClassYesEvent =
      (((100 : ℝ≥0) / 100 : ℝ≥0) : ℝ≥0∞) :=
  examGridMeasure_eq (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.2.1 == .yes) 100 100 (hb := ofWorldProd_mem_cfClassYes)

private lemma examCausalSpace_kernel_cfClass_yes_fClassYes :
    examCausalSpace.kernel {.inr .classAtt} examOutcomeYes
      {ω : ExamOutcome | ω (.inl .classAtt) = .yes} = ((64 / 100 : ℝ≥0) : ℝ≥0∞) :=
  examGridMeasure_eq (examCausalSpace_kernel_cfClass_yes_eq (ω := examOutcomeYes) rfl)
    (fun p ↦ p.1.1 == .yes) 64 100
    (hb := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp only [beq_iff_eq]; exact Iff.rfl)

/-- Intervening solely in the counterfactual world (`do(cf.classAtt = .yes)`) on the symmetric
`examCausalSpace` produces a counterfactual causal space that is **not** symmetric. -/
theorem examCausalSpace_intervene_cfClass_not_isSymmetric :
    ¬ (examCausalSpace.intervene {.inr .classAtt}
        (@Measure.dirac _ (cylinderEvents {.inr .classAtt}) examOutcomeYes)).IsSymmetric := by
  intro hsymm
  let A : Set (∀ v : ExamVar, ExamFiber v) := Set.univ
  let B : Set (∀ v : ExamVar, ExamFiber v) := {x | x .classAtt = .yes}
  have hB : MeasurableSet B := by
    change MeasurableSet ((fun x : ∀ v : ExamVar, ExamFiber v ↦ x .classAtt) ⁻¹' {.yes})
    exact measurable_pi_apply ExamVar.classAtt (measurableSet_singleton ClassAtt.yes)
  have heq := hsymm.1 MeasurableSet.univ hB
  have hpre1 : sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (A ×ˢ B) = examCFClassYesEvent := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, A, B]
    exact Iff.rfl
  have hpre2 : sumPiEquivProdPi ExamFiber ExamFiber ⁻¹' (B ×ˢ A) =
      {ω : ExamOutcome | ω (.inl .classAtt) = .yes} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A, B]
    exact Iff.rfl
  rw [examCausalSpace_intervene_cfClass_yes_obs, examCausalSpace_intervene_cfClass_yes_obs,
    hpre1, hpre2] at heq
  have hcontra : (((100 : ℝ≥0) / 100 : ℝ≥0) : ℝ≥0∞) = ((64 / 100 : ℝ≥0) : ℝ≥0∞) :=
    examCausalSpace_kernel_cfClass_yes_cfClassYes.symm.trans
      (heq.trans examCausalSpace_kernel_cfClass_yes_fClassYes)
  have hnn : (100 : ℝ≥0) = 64 :=
    div_left_inj₀ (by norm_num : (100 : ℝ≥0) ≠ 0) |>.mp (ENNReal.coe_inj.mp hcontra)
  have hreal : (100 : ℝ) = 64 := congrArg NNReal.toReal hnn
  norm_num at hreal

private lemma ofObs_hasNoCausalEffect_singleton (μ : Measure ExamOutcome) [IsProbabilityMeasure μ] :
    (CounterfactualCausalSpace.ofObs μ).toCausalSpace.HasNoCausalEffect
      {.inr .examRes} examCFClassYesEvent := by
  refine CausalSpace.hasNoCausalEffect_iff.mpr fun S ω ↦ ?_
  change (CausalSpace.ofObs μ).kernel S ω examCFClassYesEvent =
    (CausalSpace.ofObs μ).kernel (S \ {.inr .examRes}) ω examCFClassYesEvent
  rw [CausalSpace.ofObs_kernel_apply, CausalSpace.ofObs_kernel_apply,
    Measure.map_apply Measurable.of_discrete .of_discrete,
    Measure.map_apply Measurable.of_discrete .of_discrete]
  congr 1; ext ω'
  have hnotmem : (Sum.inr ExamVar.classAtt : ExamVar ⊕ ExamVar) ∉
      ({.inr .examRes} : Set (ExamVar ⊕ ExamVar)) := by decide
  by_cases hs : (Sum.inr ExamVar.classAtt : ExamVar ⊕ ExamVar) ∈ S
  · have hs' : (Sum.inr ExamVar.classAtt : ExamVar ⊕ ExamVar) ∈ S \ {.inr .examRes} := ⟨hs, hnotmem⟩
    simp only [Set.mem_preimage, examCFClassYesEvent, Set.mem_ofPred_eq,
      patchConfig_of_mem _ _ hs, patchConfig_of_mem _ _ hs']
  · have hs' : (Sum.inr ExamVar.classAtt : ExamVar ⊕ ExamVar) ∉ S \ {.inr .examRes} :=
      fun h ↦ hs h.1
    simp only [Set.mem_preimage, examCFClassYesEvent, Set.mem_ofPred_eq,
      patchConfig_of_notMem _ _ hs, patchConfig_of_notMem _ _ hs']

/-- Observational underdetermination of causal effects: the canonical clamp-and-resample
`CounterfactualCausalSpace` induced by `examCausalSpace.toCounterfactualProbSpace` shares the exact
same observational distribution `obs` as `examCausalSpace`, yet `{.inr .examRes}` has **no** causal
effect on `examCFClassYesEvent` in the induced space whereas it has an **active** causal effect in
`examCausalSpace`. -/
theorem examCausalSpace_obs_underdetermines_cfExam_effect :
    let C_obs := examCausalSpace.toCounterfactualProbSpace.toCounterfactualCausalSpace
    C_obs.obs = examCausalSpace.obs ∧
      C_obs.toCausalSpace.HasNoCausalEffect {.inr .examRes} examCFClassYesEvent ∧
      examCausalSpace.toCausalSpace.HasActiveCausalEffect {.inr .examRes} examCFClassYesEvent := by
  intro C_obs
  let e := sumPiEquivProdPi ExamFiber ExamFiber
  have hobs : C_obs.obs = examCausalSpace.obs := by
    change (examCausalSpace.obs.map e).map e.symm = examCausalSpace.obs
    rw [Measure.map_map e.symm.measurable e.measurable,
      show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]
  exact ⟨hobs, ofObs_hasNoCausalEffect_singleton _,
    examCausalSpace_cyclic_activeCausalEffects.2.2.2.1⟩

end Papers.arxiv_2601_00507

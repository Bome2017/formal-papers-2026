module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Operations
public import Papers.arxiv_2608_14915.PosetDefs

import Mathlib.Tactic.Linarith

/-!
# Contours, Step Functions, and Symmetrized Distances

This module formalizes Section 5.7 and Sections 6.1–6.5 of Agerberg–Chachólski–Kapatsori
(`arXiv:2608.14915v1`), developing contours on $[0, \infty)^\ell_\infty$, step functions,
unitality, symmetrized distances, and the canonical bijection between contours and step functions.

## Main declarations

- `Persistence.HasClosedRayThresholds`, `Persistence.IsContourInfPreserving`,
  `Persistence.contour_right_continuous_iff_sInf_image`: right-continuity equivalence between
  closed-ray upper threshold sets `{t | w ≤ act v t}` and preservation of nonempty infima
  `act v (sInf T) = sInf ((act v) '' T)`.
- `Persistence.Contour`: contours in dimension `ℓ`, bundled with extensionality (`@[ext]`),
  function-like application `c v t`, `Contour.ofInfPreserving`, trivial contour `Contour.trivial`,
  standard contour `Contour.standard`, non-contour jump witness `Persistence.jumpLaxAction`, and
  unitality predicate `Contour.IsUnital`.
- `Persistence.Contour.stepFunction`, `Persistence.Contour.downSet`,
  `Persistence.Contour.stepFunction_eq_zero_of_le`,
  `Persistence.Contour.stepFunction_antitone_left`,
  `Persistence.Contour.stepFunction_triangle`, `Persistence.Contour.downSet_eq_Iic`: step function
  of a contour and its four fundamental properties.
- `Persistence.Contour.isUnital_iff_stepFunction_eq_zero`, `Persistence.Contour.symmDist`,
  `Persistence.Contour.symmDist_triangle`, `Persistence.Contour.symmDist_eq_zero_iff_of_isUnital`:
  characterization of unital contours and the symmetrized extended distance on
  $[0, \infty)^\ell_\infty$.
- `Persistence.StepFunction`, `Persistence.StepFunction.ofContour`,
  `Persistence.StepFunction.toContour`, `Persistence.contourEquivStepFunction`: step functions in
  dimension `ℓ` and their canonical bijection with contours.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{adfdsfshtf}` (Proposition 5.7): `Persistence.HasClosedRayThresholds`,
    `Persistence.IsContourInfPreserving`, `Persistence.contour_right_continuous_iff_sInf_image`.
  - `\label{assfadfhfgs}` (Section 6.1): `Persistence.Contour`, `Persistence.jumpLaxAction`,
    `Persistence.jumpLaxAction_lax_and_not_closed_ray`, `Persistence.Contour.trivial`,
    `Persistence.Contour.standard`, `Persistence.Contour.IsUnital`.
  - `\label{asdvghnghmn}`, `\label{asghfsgjfghdkj}` (Section 6.2 & Proposition 6.3):
    `Persistence.Contour.stepFunction`, `Persistence.Contour.stepFunction_trivial`,
    `Persistence.Contour.stepFunction_standard`, `Persistence.Contour.stepFunction_eq_zero_of_le`,
    `Persistence.Contour.stepFunction_antitone_left`, `Persistence.Contour.stepFunction_triangle`,
    `Persistence.Contour.downSet`, `Persistence.Contour.downSet_eq_Iic`.
  - `\label{sdfgsdfhf}` (Section 6.4): `Persistence.Contour.isUnital_iff_stepFunction_eq_zero`,
    `Persistence.Contour.symmDist`, `Persistence.Contour.symmDist_triangle`,
    `Persistence.Contour.symmDist_eq_zero_iff_of_isUnital`.
  - `\label{sdgsdfgh}` (Section 6.5 & Proposition 6.6): `Persistence.StepFunction`,
    `Persistence.StepFunction.ofContour`, `Persistence.StepFunction.toContour`,
    `Persistence.contourEquivStepFunction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2608_14915.Persistence

section RightContinuity

variable {ℓ : ℕ}

/-- Upper threshold sets `{t ∈ [0, ∞) | w ≤ act v t}` are either empty or closed rays
`Set.Ici d` for every `v, w ∈ [0, ∞)^ℓ_∞`. -/
def HasClosedRayThresholds (act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ) : Prop :=
  ∀ v w : ExtParamPoset ℓ,
    {t : ℝ≥0 | w ≤ act v t} = ∅ ∨ ∃ d : ℝ≥0, {t : ℝ≥0 | w ≤ act v t} = Set.Ici d

lemma hasClosedRayThresholds_def (act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ) :
    HasClosedRayThresholds act ↔
      ∀ v w : ExtParamPoset ℓ,
        {t : ℝ≥0 | w ≤ act v t} = ∅ ∨ ∃ d : ℝ≥0, {t : ℝ≥0 | w ≤ act v t} = Set.Ici d :=
  Iff.rfl

/-- Preservation of nonempty infima in the scale parameter: `act v (sInf T) = sInf ((act v) '' T)`
for every `v ∈ [0, ∞)^ℓ_∞` and nonempty `T ⊆ [0, ∞)`. -/
def IsContourInfPreserving (act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ) : Prop :=
  ∀ (v : ExtParamPoset ℓ) (T : Set ℝ≥0), T.Nonempty → act v (sInf T) = sInf ((act v) '' T)

lemma isContourInfPreserving_def (act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ) :
    IsContourInfPreserving act ↔
      ∀ (v : ExtParamPoset ℓ) (T : Set ℝ≥0), T.Nonempty → act v (sInf T) = sInf ((act v) '' T) :=
  Iff.rfl

/-- If `act : [0, ∞)^ℓ_∞ → ℝ≥0 → [0, ∞)^ℓ_∞` is monotone in both arguments, then closed-ray upper
threshold sets are equivalent to preserving nonempty infima in the scale parameter. -/
theorem contour_right_continuous_iff_sInf_image
    {act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ}
    (hmono : ∀ ⦃v w : ExtParamPoset ℓ⦄, v ≤ w → ∀ ⦃s t : ℝ≥0⦄, s ≤ t → act v s ≤ act w t) :
    HasClosedRayThresholds act ↔ IsContourInfPreserving act := by
  constructor
  · intro h4 v T hT
    apply le_antisymm
    · refine ExtParamPoset.le_sInf_of_forall ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmono le_rfl (csInf_le (OrderBot.bddBelow T) ht)
    · set u := sInf ((act v) '' T)
      have hsub : T ⊆ {t : ℝ≥0 | u ≤ act v t} := fun t ht ↦
        ExtParamPoset.sInf_le_of_mem ⟨t, ht, rfl⟩
      rcases h4 v u with hemp | ⟨d, hd⟩
      · obtain ⟨t₀, ht₀⟩ := hT
        exact False.elim (Set.notMem_empty t₀ (hemp ▸ hsub ht₀))
      · have hd_le : d ≤ sInf T := by
          refine le_csInf hT fun t ht ↦ ?_
          have ht' : t ∈ Set.Ici d := hd ▸ hsub ht
          exact ht'
        have hmem : sInf T ∈ {t : ℝ≥0 | u ≤ act v t} := by
          rw [hd]
          exact hd_le
        exact hmem
  · intro h4' v w
    set T := {t : ℝ≥0 | w ≤ act v t}
    rcases T.eq_empty_or_nonempty with hemp | hne
    · exact Or.inl hemp
    · refine Or.inr ⟨sInf T, Set.Subset.antisymm ?_ ?_⟩
      · intro t ht
        exact csInf_le (OrderBot.bddBelow T) ht
      · intro t (ht : sInf T ≤ t)
        have hinf : w ≤ act v (sInf T) := by
          rw [h4' v T hne]
          refine ExtParamPoset.le_sInf_of_forall ?_
          rintro _ ⟨s, hs, rfl⟩
          exact hs
        exact hinf.trans (hmono le_rfl ht)

end RightContinuity

/-- A contour in dimension `ℓ`: a right-continuous lax action of the additive monoid `[0, ∞)` on
`[0, ∞)^ℓ_∞` satisfying inflation, joint monotonicity, lax associativity, and closed-ray upper
threshold sets. -/
@[ext]
structure Contour (ℓ : ℕ) where
  /-- Underlying action `[0, ∞)^ℓ_∞ → [0, ∞) → [0, ∞)^ℓ_∞`. -/
  act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ
  /-- Inflation: `v ≤ act v t` for all `v` and `t`. -/
  le_act : ∀ (v : ExtParamPoset ℓ) (t : ℝ≥0), v ≤ act v t
  /-- Joint monotonicity: `act v s ≤ act w t` whenever `v ≤ w` and `s ≤ t`. -/
  mono : ∀ ⦃v w : ExtParamPoset ℓ⦄, v ≤ w → ∀ ⦃s t : ℝ≥0⦄, s ≤ t → act v s ≤ act w t
  /-- Lax associativity: `act (act v s) t ≤ act v (s + t)`. -/
  act_act_le : ∀ (v : ExtParamPoset ℓ) (s t : ℝ≥0), act (act v s) t ≤ act v (s + t)
  /-- Right-continuity: `{t | w ≤ act v t}` is empty or a closed ray `[d, ∞)`. -/
  closed_ray : HasClosedRayThresholds act

namespace Contour

variable {ℓ : ℕ}

instance instFunLike : FunLike (Contour ℓ) (ExtParamPoset ℓ) (ℝ≥0 → ExtParamPoset ℓ) where
  coe := Contour.act
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

@[simp]
lemma act_eq_coe (c : Contour ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) : c.act v t = c v t := rfl

lemma le_act_apply (c : Contour ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) : v ≤ c v t :=
  c.le_act v t

lemma mono_apply (c : Contour ℓ) {v w : ExtParamPoset ℓ} (hvw : v ≤ w) {s t : ℝ≥0}
    (hst : s ≤ t) : c v s ≤ c w t :=
  c.mono hvw hst

lemma act_act_le_apply (c : Contour ℓ) (v : ExtParamPoset ℓ) (s t : ℝ≥0) :
    c (c v s) t ≤ c v (s + t) :=
  c.act_act_le v s t

lemma closed_ray_apply (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    {t : ℝ≥0 | w ≤ c v t} = ∅ ∨ ∃ d : ℝ≥0, {t : ℝ≥0 | w ≤ c v t} = Set.Ici d :=
  c.closed_ray v w

/-- Construct a contour from inflation, joint monotonicity, lax associativity, and preservation of
nonempty infima in the scale parameter. -/
def ofInfPreserving (act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ)
    (hle : ∀ v t, v ≤ act v t)
    (hmono : ∀ ⦃v w⦄, v ≤ w → ∀ ⦃s t⦄, s ≤ t → act v s ≤ act w t)
    (hassoc : ∀ v s t, act (act v s) t ≤ act v (s + t))
    (hinf : IsContourInfPreserving act) : Contour ℓ where
  act := act
  le_act := hle
  mono := hmono
  act_act_le := hassoc
  closed_ray := (contour_right_continuous_iff_sInf_image hmono).mpr hinf

@[simp]
lemma ofInfPreserving_apply (act : ExtParamPoset ℓ → ℝ≥0 → ExtParamPoset ℓ)
    (hle : ∀ v t, v ≤ act v t)
    (hmono : ∀ ⦃v w⦄, v ≤ w → ∀ ⦃s t⦄, s ≤ t → act v s ≤ act w t)
    (hassoc : ∀ v s t, act (act v s) t ≤ act v (s + t))
    (hinf : IsContourInfPreserving act) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    ofInfPreserving act hle hmono hassoc hinf v t = act v t := rfl

/-- Every contour preserves nonempty infima in the scale parameter. -/
theorem apply_sInf (c : Contour ℓ) (v : ExtParamPoset ℓ) {T : Set ℝ≥0} (hT : T.Nonempty) :
    c v (sInf T) = sInf ((c v) '' T) :=
  (contour_right_continuous_iff_sInf_image c.mono).mp c.closed_ray v T hT

/-- `c ⊤ t = ⊤` for every contour `c` and `t : ℝ≥0`. -/
@[simp]
lemma apply_top (c : Contour ℓ) (t : ℝ≥0) : c ⊤ t = ⊤ :=
  top_le_iff.mp (c.le_act ⊤ t)

lemma mono_left (c : Contour ℓ) {v w : ExtParamPoset ℓ} (h : v ≤ w) (t : ℝ≥0) :
    c v t ≤ c w t :=
  c.mono h le_rfl

lemma mono_right (c : Contour ℓ) (v : ExtParamPoset ℓ) {s t : ℝ≥0} (h : s ≤ t) :
    c v s ≤ c v t :=
  c.mono le_rfl h

/-- The trivial contour sending every `(v, t)` to `⊤`. -/
def trivial (ℓ : ℕ) : Contour ℓ where
  act _ _ := ⊤
  le_act _ _ := le_top
  mono _ _ _ _ _ _ := le_rfl
  act_act_le _ _ _ := le_rfl
  closed_ray _ _ := Or.inr ⟨0, by ext t; simp⟩

@[simp, grind =]
lemma trivial_apply (v : ExtParamPoset ℓ) (t : ℝ≥0) : trivial ℓ v t = ⊤ := rfl

instance : Inhabited (Contour ℓ) := ⟨trivial ℓ⟩

/-- Action of the standard contour `v * t = v + (t, …, t)` on `[0, ∞)^ℓ_∞`. -/
def standardAct (ℓ : ℕ) (v : ExtParamPoset ℓ) (t : ℝ≥0) : ExtParamPoset ℓ :=
  v.map (fun v₀ ↦ v₀ + ParamPoset.diag ℓ t)

@[simp]
lemma standardAct_top (t : ℝ≥0) : standardAct ℓ ⊤ t = ⊤ := rfl

@[simp]
lemma standardAct_coe (v : ParamPoset ℓ) (t : ℝ≥0) :
    standardAct ℓ (v : ExtParamPoset ℓ) t = ↑(v + ParamPoset.diag ℓ t) := rfl

/-- The standard contour acting by `v + (t, …, t)` on finite elements `v` and fixing `⊤`. -/
noncomputable def standard (ℓ : ℕ) : Contour ℓ where
  act := standardAct ℓ
  le_act v t := by
    induction v using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe v₀ => exact WithTop.coe_le_coe.mpr fun i ↦ le_self_add
  mono v w hvw s t hst := by
    induction w using WithTop.recTopCoe with
    | top => exact le_top
    | coe w₀ =>
      induction v using WithTop.recTopCoe with
      | top => exact absurd hvw (WithTop.not_top_le_coe w₀)
      | coe v₀ =>
        exact WithTop.coe_le_coe.mpr fun i ↦ add_le_add (WithTop.coe_le_coe.mp hvw i) hst
  act_act_le v s t := by
    induction v using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe v₀ =>
      simp only [standardAct_coe, WithTop.coe_le_coe]
      intro i
      simp [add_assoc]
  closed_ray v w := by
    induction v using WithTop.recTopCoe with
    | top =>
      exact Or.inr ⟨0, by ext t; simp⟩
    | coe v₀ =>
      induction w using WithTop.recTopCoe with
      | top =>
        refine Or.inl ?_
        ext t
        simp
      | coe w₀ =>
        classical
        let d : ℝ≥0 := Finset.univ.sup (fun i : Fin ℓ ↦ w₀ i - v₀ i)
        refine Or.inr ⟨d, ?_⟩
        ext t
        simp only [Set.mem_ofPred_eq, standardAct_coe, WithTop.coe_le_coe, Set.mem_Ici, d,
          Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
        refine forall_congr' fun i ↦ ?_
        exact ⟨fun h ↦ tsub_le_iff_left.mpr h, fun h ↦ tsub_le_iff_left.mp h⟩

lemma standard_apply_top (t : ℝ≥0) : standard ℓ ⊤ t = ⊤ := rfl

@[simp, grind =]
lemma standard_apply_coe (v : ParamPoset ℓ) (t : ℝ≥0) :
    standard ℓ (v : ExtParamPoset ℓ) t = ↑(v + ParamPoset.diag ℓ t) := rfl

/-- A contour `c` is unital if `c v 0 = v` for every `v ∈ [0, ∞)^ℓ_∞`. -/
def IsUnital (c : Contour ℓ) : Prop :=
  ∀ v : ExtParamPoset ℓ, c v 0 = v

lemma isUnital_def (c : Contour ℓ) : c.IsUnital ↔ ∀ v : ExtParamPoset ℓ, c v 0 = v := Iff.rfl

@[simp, grind =]
lemma isUnital_iff (c : Contour ℓ) : c.IsUnital ↔ ∀ v : ExtParamPoset ℓ, c v 0 = v := Iff.rfl

/-- The standard contour is unital in every dimension `ℓ`. -/
theorem isUnital_standard (ℓ : ℕ) : (standard ℓ).IsUnital := by
  intro v
  induction v using WithTop.recTopCoe with
  | top => rfl
  | coe v₀ => simp

/-- The trivial contour is not unital in any dimension `ℓ`. -/
theorem not_isUnital_trivial (ℓ : ℕ) : ¬ (trivial ℓ).IsUnital := by
  intro h
  have h0 := h (0 : ParamPoset ℓ)
  exact WithTop.coe_ne_top h0.symm

end Contour

/-- The jump lax action `v * 0 = v`, `v * t = ⊤` for `t > 0`, which satisfies inflation,
monotonicity, and lax associativity, yet fails the closed-ray right-continuity axiom. -/
noncomputable def jumpLaxAction (ℓ : ℕ) (v : ExtParamPoset ℓ) (t : ℝ≥0) : ExtParamPoset ℓ :=
  if t = 0 then v else ⊤

lemma jumpLaxAction_def (ℓ : ℕ) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    jumpLaxAction ℓ v t = if t = 0 then v else ⊤ := rfl

@[simp]
lemma jumpLaxAction_zero (ℓ : ℕ) (v : ExtParamPoset ℓ) : jumpLaxAction ℓ v 0 = v := by
  simp [jumpLaxAction]

lemma jumpLaxAction_pos (ℓ : ℕ) (v : ExtParamPoset ℓ) {t : ℝ≥0} (ht : 0 < t) :
    jumpLaxAction ℓ v t = ⊤ := by
  simp [jumpLaxAction, ht.ne']

/-- `jumpLaxAction` satisfies inflation, monotonicity, and lax associativity, yet fails
`HasClosedRayThresholds`. -/
theorem jumpLaxAction_lax_and_not_closed_ray (ℓ : ℕ) :
    (∀ v t, v ≤ jumpLaxAction ℓ v t) ∧
    (∀ ⦃v w⦄, v ≤ w → ∀ ⦃s t⦄, s ≤ t → jumpLaxAction ℓ v s ≤ jumpLaxAction ℓ w t) ∧
    (∀ v s t, jumpLaxAction ℓ (jumpLaxAction ℓ v s) t ≤ jumpLaxAction ℓ v (s + t)) ∧
    ¬ HasClosedRayThresholds (jumpLaxAction ℓ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v t
    by_cases ht : t = 0 <;> simp [jumpLaxAction, ht]
  · intro v w hvw s t hst
    by_cases ht : t = 0
    · have hs : s = 0 := le_antisymm (ht ▸ hst) (by exact bot_le)
      simp [jumpLaxAction, hs, ht, hvw]
    · simp [jumpLaxAction, ht]
  · intro v s t
    by_cases hst : s + t = 0
    · have hs : s = 0 := (add_eq_zero.mp hst).1
      have ht : t = 0 := (add_eq_zero.mp hst).2
      simp [jumpLaxAction, hs, ht]
    · simp [jumpLaxAction, hst]
  · intro h4
    have hset : {t : ℝ≥0 | (⊤ : ExtParamPoset ℓ) ≤ jumpLaxAction ℓ (0 : ParamPoset ℓ) t} =
        Set.Ioi 0 := by
      ext t
      by_cases ht : t = 0
      · simp [jumpLaxAction, ht]
      · have hpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht
        simp [jumpLaxAction, ht, hpos]
    rcases h4 (0 : ParamPoset ℓ) ⊤ with hemp | ⟨d, hd⟩
    · rw [hset] at hemp
      have h1 : (1 : ℝ≥0) ∈ Set.Ioi (0 : ℝ≥0) := zero_lt_one
      rw [hemp] at h1
      exact h1
    · rw [hset] at hd
      have hd_mem : d ∈ Set.Ici d := Set.self_mem_Ici
      rw [← hd] at hd_mem
      have hd_pos : (0 : ℝ≥0) < d := hd_mem
      have hhalf_pos : (0 : ℝ≥0) < d / 2 := half_pos hd_pos
      have hhalf_mem : d / 2 ∈ Set.Ici d := hd ▸ hhalf_pos
      exact not_lt_of_ge hhalf_mem (half_lt_self hd_pos)

/-! ### Step functions, unitality, and the contour bijection -/

namespace Contour

variable {ℓ : ℕ}

/-- The step function `δ(v, w) = ⨅ {t ∈ [0, ∞) | w ≤ c v t}` associated with a contour `c`. -/
noncomputable def stepFunction (c : Contour ℓ) (v w : ExtParamPoset ℓ) : ℝ≥0∞ :=
  sInf ((ENNReal.ofNNReal) '' {t : ℝ≥0 | w ≤ c v t})

lemma stepFunction_def (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    c.stepFunction v w = sInf ((ENNReal.ofNNReal) '' {t : ℝ≥0 | w ≤ c v t}) := rfl

/-- Fundamental threshold characterization of the step function:
`c.stepFunction v w ≤ ↑t ↔ w ≤ c v t`. -/
@[simp, grind =]
theorem stepFunction_le_coe_iff (c : Contour ℓ) (v w : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.stepFunction v w ≤ (t : ℝ≥0∞) ↔ w ≤ c v t := by
  rcases c.closed_ray_apply v w with hemp | ⟨d, hd⟩
  · have hmem : ¬ w ≤ c v t := by
      intro hw
      exact Set.notMem_empty t (hemp ▸ hw)
    simp [stepFunction, hemp, hmem]
  · have hinf : c.stepFunction v w = (d : ℝ≥0∞) := by
      rw [stepFunction, hd]
      apply le_antisymm
      · exact sInf_le ⟨d, Set.self_mem_Ici, rfl⟩
      · refine le_sInf ?_
        rintro _ ⟨s, hs, rfl⟩
        exact ENNReal.coe_le_coe.mpr hs
    rw [hinf, ENNReal.coe_le_coe]
    have hmem : (d ≤ t) ↔ t ∈ Set.Ici d := Iff.rfl
    rw [hmem, ← hd]
    rfl

/-- Two contours/arguments with identical threshold sets have equal step function values. -/
theorem stepFunction_eq_of_threshold_eq {c₁ c₂ : Contour ℓ} {v₁ w₁ v₂ w₂ : ExtParamPoset ℓ}
    (h : ∀ t : ℝ≥0, w₁ ≤ c₁ v₁ t ↔ w₂ ≤ c₂ v₂ t) :
    c₁.stepFunction v₁ w₁ = c₂.stepFunction v₂ w₂ :=
  ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ by
    simpa only [stepFunction_le_coe_iff] using h t

/-- `{t | w ≤ c v t}` is nonempty if and only if `c.stepFunction v w < ⊤`. -/
theorem threshold_nonempty_iff_stepFunction_lt_top (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    {t : ℝ≥0 | w ≤ c v t}.Nonempty ↔ c.stepFunction v w < ⊤ := by
  constructor
  · rintro ⟨t, ht⟩
    exact lt_of_le_of_lt ((c.stepFunction_le_coe_iff v w t).mpr ht) ENNReal.coe_lt_top
  · intro hlt
    exact ⟨(c.stepFunction v w).toNNReal,
      (c.stepFunction_le_coe_iff v w _).mp (ENNReal.coe_toNNReal hlt.ne).ge⟩

/-- `c.stepFunction v w < ↑t` if and only if `∃ s < t, w ≤ c v s`. -/
theorem stepFunction_lt_coe_iff (c : Contour ℓ) (v w : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.stepFunction v w < (t : ℝ≥0∞) ↔ ∃ s : ℝ≥0, s < t ∧ w ≤ c v s := by
  constructor
  · intro hlt
    have hne : c.stepFunction v w ≠ ⊤ := (hlt.trans ENNReal.coe_lt_top).ne
    have hcoe : ((c.stepFunction v w).toNNReal : ℝ≥0∞) = c.stepFunction v w :=
      ENNReal.coe_toNNReal hne
    have hst : (c.stepFunction v w).toNNReal < t := ENNReal.coe_lt_coe.mp (hcoe.symm ▸ hlt)
    exact ⟨(c.stepFunction v w).toNNReal, hst, (c.stepFunction_le_coe_iff v w _).mp hcoe.ge⟩
  · rintro ⟨s, hst, hs⟩
    exact lt_of_le_of_lt ((c.stepFunction_le_coe_iff v w s).mpr hs) (ENNReal.coe_lt_coe.mpr hst)

/-- When `c.stepFunction v w = ↑d`, `{t | w ≤ c v t} = Set.Ici d`. -/
theorem threshold_eq_Ici_of_stepFunction_eq_coe (c : Contour ℓ) {v w : ExtParamPoset ℓ}
    {d : ℝ≥0} (hd : c.stepFunction v w = (d : ℝ≥0∞)) :
    {t : ℝ≥0 | w ≤ c v t} = Set.Ici d := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← c.stepFunction_le_coe_iff, hd, ENNReal.coe_le_coe]

/-- For the trivial contour, `δ(v, w) = 0` for all `v, w`. -/
@[simp]
theorem stepFunction_trivial (v w : ExtParamPoset ℓ) :
    (trivial ℓ).stepFunction v w = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, stepFunction_le_coe_iff]
  simp

/-- Explicit formula for the step function of the standard contour. -/
theorem stepFunction_standard (v w : ExtParamPoset ℓ) :
    (standard ℓ).stepFunction v w =
      match v, w with
      | ⊤, _ => 0
      | (_ : ParamPoset ℓ), ⊤ => ⊤
      | (v₀ : ParamPoset ℓ), (w₀ : ParamPoset ℓ) =>
          ↑(Finset.univ.sup fun i : Fin ℓ ↦ w₀ i - v₀ i) := by
  induction v using WithTop.recTopCoe with
  | top =>
    rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, stepFunction_le_coe_iff]
    simp
  | coe v₀ =>
    induction w using WithTop.recTopCoe with
    | top =>
      by_contra hne
      have hw := ((standard ℓ).stepFunction_le_coe_iff (↑v₀) ⊤
        ((standard ℓ).stepFunction (↑v₀) ⊤).toNNReal).mp (ENNReal.coe_toNNReal hne).ge
      simp at hw
    | coe w₀ =>
      dsimp only
      apply le_antisymm
      · rw [stepFunction_le_coe_iff, standard_apply_coe, WithTop.coe_le_coe]
        intro i
        exact tsub_le_iff_left.mp (Finset.le_sup (f := fun j : Fin ℓ ↦ w₀ j - v₀ j)
          (Finset.mem_univ i))
      · rcases eq_top_or_lt_top ((standard ℓ).stepFunction (↑v₀) (↑w₀)) with htop | hlt
        · simp [htop]
        · have hcoe : (((standard ℓ).stepFunction (↑v₀) (↑w₀)).toNNReal : ℝ≥0∞) =
              (standard ℓ).stepFunction (↑v₀) (↑w₀) := ENNReal.coe_toNNReal hlt.ne
          have hw := ((standard ℓ).stepFunction_le_coe_iff (↑v₀) (↑w₀) _).mp hcoe.ge
          rw [standard_apply_coe, WithTop.coe_le_coe] at hw
          rw [← hcoe, ENNReal.coe_le_coe, Finset.sup_le_iff]
          intro i _
          exact tsub_le_iff_left.mpr (hw i)

@[simp]
theorem stepFunction_standard_coe (v w : ParamPoset ℓ) :
    (standard ℓ).stepFunction (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ) =
      ↑(Finset.univ.sup fun i : Fin ℓ ↦ w i - v i) := by
  simpa using stepFunction_standard (v : ExtParamPoset ℓ) (w : ExtParamPoset ℓ)

/-- If `v ≤ w`, then `δ(w, v) = 0`. -/
theorem stepFunction_eq_zero_of_le (c : Contour ℓ) {v w : ExtParamPoset ℓ} (h : v ≤ w) :
    c.stepFunction w v = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, stepFunction_le_coe_iff]
  exact h.trans (c.le_act w 0)

@[simp]
theorem stepFunction_self (c : Contour ℓ) (v : ExtParamPoset ℓ) :
    c.stepFunction v v = 0 :=
  c.stepFunction_eq_zero_of_le le_rfl

@[simp]
theorem stepFunction_top_left (c : Contour ℓ) (w : ExtParamPoset ℓ) :
    c.stepFunction ⊤ w = 0 :=
  c.stepFunction_eq_zero_of_le le_top

/-- If `v ≤ w`, then `δ(w, u) ≤ δ(v, u)`. -/
theorem stepFunction_antitone_left (c : Contour ℓ) {v w : ExtParamPoset ℓ} (h : v ≤ w)
    (u : ExtParamPoset ℓ) :
    c.stepFunction w u ≤ c.stepFunction v u := by
  rcases eq_top_or_lt_top (c.stepFunction v u) with htop | hlt
  · simp [htop]
  · have hcoe : ((c.stepFunction v u).toNNReal : ℝ≥0∞) = c.stepFunction v u :=
      ENNReal.coe_toNNReal hlt.ne
    have hmem : u ≤ c v (c.stepFunction v u).toNNReal :=
      (c.stepFunction_le_coe_iff v u _).mp hcoe.ge
    rw [← hcoe, stepFunction_le_coe_iff]
    exact hmem.trans (c.mono_left h _)

lemma stepFunction_mono_right (c : Contour ℓ) (v : ExtParamPoset ℓ) {u w : ExtParamPoset ℓ}
    (h : u ≤ w) :
    c.stepFunction v u ≤ c.stepFunction v w := by
  rcases eq_top_or_lt_top (c.stepFunction v w) with htop | hlt
  · simp [htop]
  · have hcoe : ((c.stepFunction v w).toNNReal : ℝ≥0∞) = c.stepFunction v w :=
      ENNReal.coe_toNNReal hlt.ne
    have hmem : w ≤ c v (c.stepFunction v w).toNNReal :=
      (c.stepFunction_le_coe_iff v w _).mp hcoe.ge
    rw [← hcoe, stepFunction_le_coe_iff]
    exact h.trans hmem

/-- Triangle inequality for the step function: `δ(v, z) ≤ δ(v, w) + δ(w, z)`. -/
theorem stepFunction_triangle (c : Contour ℓ) (v w z : ExtParamPoset ℓ) :
    c.stepFunction v z ≤ c.stepFunction v w + c.stepFunction w z := by
  rcases eq_top_or_lt_top (c.stepFunction v w) with htop₁ | hlt₁
  · simp [htop₁]
  rcases eq_top_or_lt_top (c.stepFunction w z) with htop₂ | hlt₂
  · simp [htop₂]
  have hs : ((c.stepFunction v w).toNNReal : ℝ≥0∞) = c.stepFunction v w :=
    ENNReal.coe_toNNReal hlt₁.ne
  have ht : ((c.stepFunction w z).toNNReal : ℝ≥0∞) = c.stepFunction w z :=
    ENNReal.coe_toNNReal hlt₂.ne
  have hvw : w ≤ c v (c.stepFunction v w).toNNReal :=
    (c.stepFunction_le_coe_iff v w _).mp hs.ge
  have hwz : z ≤ c w (c.stepFunction w z).toNNReal :=
    (c.stepFunction_le_coe_iff w z _).mp ht.ge
  rw [← hs, ← ht, ← ENNReal.coe_add, stepFunction_le_coe_iff]
  exact hwz.trans ((c.mono_left hvw _).trans (c.act_act_le v _ _))

/-- Down-set `D_δ(v, t) = {u | δ(v, u) ≤ t}` associated with a contour `c`. -/
def downSet (c : Contour ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) : Set (ExtParamPoset ℓ) :=
  {u : ExtParamPoset ℓ | c.stepFunction v u ≤ (t : ℝ≥0∞)}

lemma downSet_def (c : Contour ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.downSet v t = {u : ExtParamPoset ℓ | c.stepFunction v u ≤ (t : ℝ≥0∞)} := rfl

@[simp]
lemma mem_downSet_iff (c : Contour ℓ) (v u : ExtParamPoset ℓ) (t : ℝ≥0) :
    u ∈ c.downSet v t ↔ c.stepFunction v u ≤ (t : ℝ≥0∞) := Iff.rfl

/-- Every down-set `D_δ(v, t)` is principal, generated by `c v t`: `D_δ(v, t) = Set.Iic (c v t)`. -/
theorem downSet_eq_Iic (c : Contour ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    c.downSet v t = Set.Iic (c v t) := by
  ext u
  exact c.stepFunction_le_coe_iff v u t

/-- If `c w 0 = w`, then `δ(w, v) = 0 ↔ v ≤ w`. -/
theorem stepFunction_eq_zero_iff_of_apply_zero (c : Contour ℓ) {w : ExtParamPoset ℓ}
    (hw : c w 0 = w) (v : ExtParamPoset ℓ) :
    c.stepFunction w v = 0 ↔ v ≤ w := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, stepFunction_le_coe_iff, hw]

/-- A contour `c` is unital if and only if `δ(w, v) = 0` and `δ(v, w) = 0` imply `v = w` for all
`v, w ∈ [0, ∞)^ℓ_∞`. -/
theorem isUnital_iff_stepFunction_eq_zero (c : Contour ℓ) :
    c.IsUnital ↔
      ∀ v w : ExtParamPoset ℓ, c.stepFunction w v = 0 → c.stepFunction v w = 0 → v = w := by
  constructor
  · intro hunital v w hwv hvw
    have h₁ : v ≤ w := (c.stepFunction_eq_zero_iff_of_apply_zero (hunital w) v).mp hwv
    have h₂ : w ≤ v := (c.stepFunction_eq_zero_iff_of_apply_zero (hunital v) w).mp hvw
    exact le_antisymm h₁ h₂
  · intro hsep v
    have h₁ : c.stepFunction v (c v 0) = 0 := by
      rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, stepFunction_le_coe_iff]
    have h₂ : c.stepFunction (c v 0) v = 0 :=
      c.stepFunction_eq_zero_of_le (c.le_act v 0)
    exact hsep (c v 0) v h₁ h₂

/-- Symmetrized distance `d(v, w) = δ(v, w) + δ(w, v)` on `[0, ∞)^ℓ_∞`. -/
noncomputable def symmDist (c : Contour ℓ) (v w : ExtParamPoset ℓ) : ℝ≥0∞ :=
  c.stepFunction v w + c.stepFunction w v

lemma symmDist_def (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    c.symmDist v w = c.stepFunction v w + c.stepFunction w v := rfl

lemma stepFunction_le_symmDist_left (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    c.stepFunction v w ≤ c.symmDist v w :=
  le_self_add

lemma stepFunction_le_symmDist_right (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    c.stepFunction w v ≤ c.symmDist v w :=
  le_add_self

@[simp]
lemma symmDist_self (c : Contour ℓ) (v : ExtParamPoset ℓ) : c.symmDist v v = 0 := by
  simp [symmDist]

lemma symmDist_comm (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    c.symmDist v w = c.symmDist w v :=
  add_comm _ _

/-- Triangle inequality for the symmetrized extended distance `symmDist`. -/
theorem symmDist_triangle (c : Contour ℓ) (u v w : ExtParamPoset ℓ) :
    c.symmDist u w ≤ c.symmDist u v + c.symmDist v w := by
  calc
    c.symmDist u w = c.stepFunction u w + c.stepFunction w u := rfl
    _ ≤ (c.stepFunction u v + c.stepFunction v w) +
          (c.stepFunction w v + c.stepFunction v u) :=
      add_le_add (c.stepFunction_triangle u v w) (c.stepFunction_triangle w v u)
    _ = c.symmDist u v + c.symmDist v w := by
      simp only [symmDist]
      ac_rfl

/-- When `c` is unital, `c.symmDist` separates points: `c.symmDist v w = 0 ↔ v = w`. -/
theorem symmDist_eq_zero_iff_of_isUnital {c : Contour ℓ} (hc : c.IsUnital)
    (v w : ExtParamPoset ℓ) :
    c.symmDist v w = 0 ↔ v = w := by
  constructor
  · intro h
    rw [symmDist, add_eq_zero] at h
    exact (c.isUnital_iff_stepFunction_eq_zero.mp hc) v w h.2 h.1
  · rintro rfl
    exact c.symmDist_self v

end Contour

/-- A step function in dimension `ℓ`: a function `δ : [0, ∞)^ℓ_∞ → [0, ∞)^ℓ_∞ → ℝ≥0∞`
satisfying the four axioms characterizing contour step functions. -/
@[ext]
structure StepFunction (ℓ : ℕ) where
  /-- Underlying cost function `[0, ∞)^ℓ_∞ → [0, ∞)^ℓ_∞ → ℝ≥0∞`. -/
  toFun : ExtParamPoset ℓ → ExtParamPoset ℓ → ℝ≥0∞
  /-- Zero below order: `v ≤ w → δ(w, v) = 0`. -/
  eq_zero_of_le : ∀ ⦃v w : ExtParamPoset ℓ⦄, v ≤ w → toFun w v = 0
  /-- Antitone in the first argument: `v ≤ w → δ(w, u) ≤ δ(v, u)`. -/
  antitone_left : ∀ ⦃v w : ExtParamPoset ℓ⦄, v ≤ w → ∀ u : ExtParamPoset ℓ, toFun w u ≤ toFun v u
  /-- Triangle inequality: `δ(v, z) ≤ δ(v, w) + δ(w, z)`. -/
  triangle : ∀ v w z : ExtParamPoset ℓ, toFun v z ≤ toFun v w + toFun w z
  /-- Principal down-sets: `{u | δ(v, u) ≤ t} = Set.Iic a` for some `a`. -/
  principal_downSet : ∀ (v : ExtParamPoset ℓ) (t : ℝ≥0),
    ∃ a : ExtParamPoset ℓ, {u : ExtParamPoset ℓ | toFun v u ≤ (t : ℝ≥0∞)} = Set.Iic a

namespace StepFunction

variable {ℓ : ℕ}

instance instFunLike : FunLike (StepFunction ℓ) (ExtParamPoset ℓ) (ExtParamPoset ℓ → ℝ≥0∞) where
  coe := StepFunction.toFun
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr

@[simp]
lemma toFun_eq_coe (δ : StepFunction ℓ) (v w : ExtParamPoset ℓ) : δ.toFun v w = δ v w := rfl

lemma apply_eq_zero_of_le (δ : StepFunction ℓ) {v w : ExtParamPoset ℓ} (h : v ≤ w) :
    δ w v = 0 :=
  δ.eq_zero_of_le h

lemma apply_antitone_left (δ : StepFunction ℓ) {v w : ExtParamPoset ℓ} (h : v ≤ w)
    (u : ExtParamPoset ℓ) : δ w u ≤ δ v u :=
  δ.antitone_left h u

lemma apply_triangle (δ : StepFunction ℓ) (v w z : ExtParamPoset ℓ) :
    δ v z ≤ δ v w + δ w z :=
  δ.triangle v w z

/-- Bundled `StepFunction` induced by a `Contour`. -/
noncomputable def ofContour (c : Contour ℓ) : StepFunction ℓ where
  toFun := c.stepFunction
  eq_zero_of_le _ _ h := c.stepFunction_eq_zero_of_le h
  antitone_left _ _ h u := c.stepFunction_antitone_left h u
  triangle := c.stepFunction_triangle
  principal_downSet v t := ⟨c v t, c.downSet_eq_Iic v t⟩

@[simp]
lemma ofContour_apply (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    ofContour c v w = c.stepFunction v w := rfl

/-- Unique maximum of `{u | δ(v, u) ≤ t}` for a step function `δ`. -/
noncomputable def maxDownSet (δ : StepFunction ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    ExtParamPoset ℓ :=
  (δ.principal_downSet v t).choose

theorem le_maxDownSet_iff (δ : StepFunction ℓ) (v u : ExtParamPoset ℓ) (t : ℝ≥0) :
    u ≤ δ.maxDownSet v t ↔ δ v u ≤ (t : ℝ≥0∞) := by
  have h := (δ.principal_downSet v t).choose_spec
  change u ∈ Set.Iic (δ.maxDownSet v t) ↔ u ∈ {u | δ.toFun v u ≤ (t : ℝ≥0∞)}
  rw [maxDownSet, ← h]

/-- Contour reconstructed from a step function `δ` via `v * t = max {u | δ v u ≤ t}`. -/
noncomputable def toContour (δ : StepFunction ℓ) : Contour ℓ where
  act := δ.maxDownSet
  le_act v t := by
    rw [le_maxDownSet_iff, δ.apply_eq_zero_of_le le_rfl]
    exact bot_le
  mono v w hvw s t hst := by
    rw [le_maxDownSet_iff]
    have hv : δ v (δ.maxDownSet v s) ≤ (s : ℝ≥0∞) :=
      (δ.le_maxDownSet_iff v (δ.maxDownSet v s) s).mp le_rfl
    exact (δ.apply_antitone_left hvw _).trans (hv.trans (ENNReal.coe_le_coe.mpr hst))
  act_act_le v s t := by
    rw [le_maxDownSet_iff, ENNReal.coe_add]
    have h₁ : δ v (δ.maxDownSet v s) ≤ (s : ℝ≥0∞) :=
      (δ.le_maxDownSet_iff v (δ.maxDownSet v s) s).mp le_rfl
    have h₂ : δ (δ.maxDownSet v s) (δ.maxDownSet (δ.maxDownSet v s) t) ≤ (t : ℝ≥0∞) :=
      (δ.le_maxDownSet_iff _ _ t).mp le_rfl
    exact (δ.apply_triangle v _ _).trans (add_le_add h₁ h₂)
  closed_ray v w := by
    have hset : {t : ℝ≥0 | w ≤ δ.maxDownSet v t} = {t : ℝ≥0 | δ v w ≤ (t : ℝ≥0∞)} := by
      ext t
      exact δ.le_maxDownSet_iff v w t
    rw [hset]
    rcases eq_top_or_lt_top (δ v w) with htop | hlt
    · refine Or.inl ?_
      ext t
      simp [htop]
    · refine Or.inr ⟨(δ v w).toNNReal, ?_⟩
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hlt.ne]

@[simp]
lemma toContour_apply (δ : StepFunction ℓ) (v : ExtParamPoset ℓ) (t : ℝ≥0) :
    δ.toContour v t = δ.maxDownSet v t := rfl

@[simp]
theorem toContour_ofContour (c : Contour ℓ) : (ofContour c).toContour = c := by
  ext v t
  apply le_antisymm
  · have h := ((ofContour c).le_maxDownSet_iff v ((ofContour c).maxDownSet v t) t).mp le_rfl
    exact (c.stepFunction_le_coe_iff v _ t).mp h
  · change c v t ≤ (ofContour c).toContour v t
    rw [toContour_apply, le_maxDownSet_iff, ofContour_apply, c.stepFunction_le_coe_iff]

@[simp]
theorem ofContour_toContour (δ : StepFunction ℓ) : ofContour δ.toContour = δ := by
  ext v w
  change δ.toContour.stepFunction v w = δ v w
  apply le_antisymm
  · rcases eq_top_or_lt_top (δ v w) with htop | hlt
    · simp [htop]
    · have ht : ((δ v w).toNNReal : ℝ≥0∞) = δ v w := ENNReal.coe_toNNReal hlt.ne
      rw [← ht, δ.toContour.stepFunction_le_coe_iff, toContour_apply, δ.le_maxDownSet_iff]
      exact ht.ge
  · rcases eq_top_or_lt_top (δ.toContour.stepFunction v w) with htop | hlt
    · simp [htop]
    · have ht : ((δ.toContour.stepFunction v w).toNNReal : ℝ≥0∞) =
          δ.toContour.stepFunction v w := ENNReal.coe_toNNReal hlt.ne
      have hw : w ≤ δ.maxDownSet v (δ.toContour.stepFunction v w).toNNReal :=
        (δ.toContour.stepFunction_le_coe_iff v w _).mp ht.ge
      exact ((δ.le_maxDownSet_iff v w _).mp hw).trans ht.le

end StepFunction

/-- Canonical bijection (`Equiv`) between contours in dimension `ℓ` and step functions in
dimension `ℓ`. -/
noncomputable def contourEquivStepFunction (ℓ : ℕ) : Contour ℓ ≃ StepFunction ℓ where
  toFun := StepFunction.ofContour
  invFun := StepFunction.toContour
  left_inv := StepFunction.toContour_ofContour
  right_inv := StepFunction.ofContour_toContour

@[simp]
lemma contourEquivStepFunction_apply {ℓ : ℕ} (c : Contour ℓ) :
    contourEquivStepFunction ℓ c = StepFunction.ofContour c := rfl

@[simp]
lemma contourEquivStepFunction_symm_apply {ℓ : ℕ} (δ : StepFunction ℓ) :
    (contourEquivStepFunction ℓ).symm δ = StepFunction.toContour δ := rfl

end Papers.arxiv_2608_14915.Persistence

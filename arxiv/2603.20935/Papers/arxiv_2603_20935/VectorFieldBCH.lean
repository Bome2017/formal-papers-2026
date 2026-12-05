module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.BCHDefs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.VectorField
import Papers.arxiv_2603_20935.DynkinLowDegree

/-!
# Vector-Field Germ Lie Transfer, Order-6 Expansion, Order-3 Switching, and Remark 1

Smooth vector-field germ Lie-algebra transfer (`SmoothVFGerm`), exact vector-field Dynkin
brackets of degrees `4, 5, 6`, exact `N = 2` order-`6` expansion (`Remark 1`,
`L249-253`; tabulated in the `v1` Appendix), general `N`-step order-`3` switching expansion
(`\eqref{F_general}`, repaired) with `O(τ^4)` error bound, and Remark 1
control-affine bracket expansions for `arXiv:2603.20935v3`.

## Main declarations

* `vfBchDynkinHomog_four`, `vfBchDynkinHomog_five`, `vfBchDynkinHomog_six`: vector-field Dynkin
  terms at degrees `4, 5, 6`.
* `bchSwitchedVF_N2_appendix_order6`, `bchStepVF_N2_appendix_order6`: exact `N = 2` order-`6`
  higher-order BCHD formula (`Remark 1` / `v1` Appendix).
* `bchSwitchedVF_order3_expansion`, `bchSwitchedVF_order3_derivs`,
  `bchSwitchedVF_sub_repairedFGeneralOrder3_isBigO`: order-`3` switching expansion and `O(τ^4)`
  remainder estimate (`\eqref{F_general}`, repaired).
* `rem1_controlAffine_brackets`: Remark 1 control-affine Lie bracket expansion.
-/

public section

open Filter Set
open scoped Asymptotics ContDiff

namespace Papers.arxiv_2603_20935

section SmoothVFGerms

private abbrev SmoothVF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) : Type _ :=
  { f : E → E // ContDiffOn ℝ ∞ f D }

private def smoothVFSetoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) : Setoid (SmoothVF D) where
  r f g := Set.EqOn f.1 g.1 D
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h _ hx ↦ (h hx).symm, fun h₁ h₂ _ hx ↦ (h₁ hx).trans (h₂ hx)⟩

private def SmoothVFGerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (_hD : IsOpen D) := Quotient (smoothVFSetoid (E := E) D)

section GermInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {hD : IsOpen D}

private def mkGerm (hD : IsOpen D) (f : SmoothVF D) : SmoothVFGerm hD :=
  Quotient.mk (smoothVFSetoid D) f

private lemma infty_add_nat_le (k : ℕ) : (∞ : ℕ∞ω) + ((k : ℕ) : ℕ∞ω) ≤ ∞ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      show (∞ : ℕ∞ω) + ((k : ℕ) : ℕ∞ω) = ∞ from le_antisymm ih le_self_add,
      show (∞ : ℕ∞ω) + 1 = ∞ from rfl]

private noncomputable instance : Zero (SmoothVFGerm hD) := ⟨mkGerm hD ⟨0, contDiffOn_const⟩⟩
private noncomputable instance : Add (SmoothVFGerm hD) :=
  ⟨Quotient.map₂ (fun f g ↦ ⟨f.1 + g.1, f.2.add g.2⟩)
    fun _ _ h₁ _ _ h₂ _ hx ↦ congrArg₂ (· + ·) (h₁ hx) (h₂ hx)⟩
private noncomputable instance : Neg (SmoothVFGerm hD) :=
  ⟨Quotient.map (fun f ↦ ⟨-f.1, f.2.neg⟩) fun _ _ h _ hx ↦ congrArg Neg.neg (h hx)⟩
private noncomputable instance : Sub (SmoothVFGerm hD) :=
  ⟨Quotient.map₂ (fun f g ↦ ⟨f.1 - g.1, f.2.sub g.2⟩)
    fun _ _ h₁ _ _ h₂ _ hx ↦ congrArg₂ (· - ·) (h₁ hx) (h₂ hx)⟩

private noncomputable instance : AddCommGroup (SmoothVFGerm hD) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by rintro ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound fun _ _ ↦ add_assoc _ _ _
  zero_add := by rintro ⟨f⟩; exact Quotient.sound fun _ _ ↦ zero_add _
  add_zero := by rintro ⟨f⟩; exact Quotient.sound fun _ _ ↦ add_zero _
  neg_add_cancel := by rintro ⟨f⟩; exact Quotient.sound fun _ _ ↦ neg_add_cancel _
  add_comm := by rintro ⟨f⟩ ⟨g⟩; exact Quotient.sound fun _ _ ↦ add_comm _ _
  sub_eq_add_neg := by rintro ⟨f⟩ ⟨g⟩; exact Quotient.sound fun _ _ ↦ sub_eq_add_neg _ _

private noncomputable instance : Module ℝ (SmoothVFGerm hD) where
  smul c := Quotient.map (fun f ↦ ⟨fun x ↦ c • f.1 x, f.2.const_smul c⟩)
    fun _ _ h _ hx ↦ congrArg (c • ·) (h hx)
  one_smul := by rintro ⟨f⟩; exact Quotient.sound fun _ _ ↦ one_smul _ _
  mul_smul := by rintro a b ⟨f⟩; exact Quotient.sound fun _ _ ↦ mul_smul a b _
  smul_zero := fun c ↦ Quotient.sound fun _ _ ↦ smul_zero c
  smul_add := by rintro c ⟨f⟩ ⟨g⟩; exact Quotient.sound fun _ _ ↦ smul_add c _ _
  add_smul := by rintro a b ⟨f⟩; exact Quotient.sound fun _ _ ↦ add_smul a b _
  zero_smul := by rintro ⟨f⟩; exact Quotient.sound fun _ _ ↦ zero_smul _ _

private noncomputable instance : Module ℚ (SmoothVFGerm hD) :=
  Module.compHom (SmoothVFGerm hD) (algebraMap ℚ ℝ)

private noncomputable def cdLB (f g : SmoothVF D) (hD : IsOpen D) : SmoothVF D :=
  ⟨VectorField.lieBracket ℝ f.1 g.1, fun x hx ↦
    ((f.2.contDiffAt (hD.mem_nhds hx)).lieBracket_vectorField
      (g.2.contDiffAt (hD.mem_nhds hx)) (by simp)).contDiffWithinAt⟩

private noncomputable instance : LieRing (SmoothVFGerm hD) where
  bracket := Quotient.map₂ (fun f g ↦ cdLB f g hD) fun _ _ hf _ _ hg _ hx ↦
    Filter.EventuallyEq.lieBracket_vectorField_eq
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hx) hf)
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hx) hg)
  add_lie := by
    rintro ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound fun x hx ↦ VectorField.lieBracket_add_left
      ((f.2.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp))
      ((g.2.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp))
  lie_add := by
    rintro ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound fun x hx ↦ VectorField.lieBracket_add_right
      ((g.2.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp))
      ((h.2.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp))
  lie_self := by rintro ⟨f⟩; exact Quotient.sound fun x _ ↦ by simp [cdLB]
  leibniz_lie := by
    rintro ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound fun x hx ↦ VectorField.leibniz_identity_lieBracket (by simp)
      (f.2.contDiffAt (hD.mem_nhds hx)) (g.2.contDiffAt (hD.mem_nhds hx))
      (h.2.contDiffAt (hD.mem_nhds hx))

private noncomputable instance : LieAlgebra ℝ (SmoothVFGerm hD) where
  lie_smul := by
    rintro c ⟨f⟩ ⟨g⟩
    exact Quotient.sound fun x hx ↦ VectorField.lieBracket_const_smul_right
      ((g.2.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp))

private noncomputable def evalGerm {x : E} (hx : x ∈ D) : SmoothVFGerm hD →ₗ[ℝ] E where
  toFun := Quotient.lift (fun f ↦ f.1 x) fun _ _ h ↦ h hx
  map_add' := by rintro ⟨f⟩ ⟨g⟩; rfl
  map_smul' := by rintro c ⟨f⟩; rfl

private lemma SmoothVFGerm.ext {u v : SmoothVFGerm hD}
    (h : ∀ ⦃x⦄ (hx : x ∈ D), evalGerm (hD := hD) hx u = evalGerm (hD := hD) hx v) :
    u = v := by
  rcases u with ⟨u⟩; rcases v with ⟨v⟩; exact Quotient.sound h

private lemma evalGerm_mk {x : E} (hx : x ∈ D) (f : SmoothVF D) :
    evalGerm (hD := hD) hx (mkGerm hD f) = f.1 x := rfl

private lemma bracket_mk (f g : SmoothVF D) :
    ⁅mkGerm hD f, mkGerm hD g⁆ = mkGerm hD (cdLB f g hD) := rfl

private lemma cdLB_toFun (f g : SmoothVF D) :
    (cdLB f g hD).1 = VectorField.lieBracket ℝ f.1 g.1 := rfl

private lemma iteratedLieBracketRight_germ (fs : List (SmoothVF D)) :
    iteratedLieBracketRight (fs.map (mkGerm hD)) =
      mkGerm hD ⟨vfIteratedBracketRight (fs.map Subtype.val),
        contDiffOn_vfIteratedBracketRight hD (fun g hg ↦ by
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg; exact f.2) (infty_add_nat_le _)⟩ := by
  induction fs with
  | nil =>
    rw [List.map_nil, iteratedLieBracketRight_nil]
    refine SmoothVFGerm.ext fun x hx ↦ ?_
    rw [map_zero, evalGerm_mk]; dsimp only; simp [vfIteratedBracketRight_nil]
  | cons f rest ih =>
    cases rest with
    | nil =>
      rw [List.map_singleton, iteratedLieBracketRight_singleton]
      refine SmoothVFGerm.ext fun x hx ↦ ?_
      rw [evalGerm_mk, evalGerm_mk]; dsimp only; simp [vfIteratedBracketRight_singleton]
    | cons g tail =>
      simp only [List.map_cons, iteratedLieBracketRight_cons_cons,
        vfIteratedBracketRight_cons_cons] at ih ⊢
      rw [ih]; rfl

private lemma bchDynkinHomog_germ (d : ℕ) (X Y : SmoothVF D) :
    bchDynkinHomog d (mkGerm hD X) (mkGerm hD Y) =
      mkGerm hD ⟨vfBchDynkinHomog d X.1 Y.1,
        contDiffOn_vfBchDynkinHomog hD X.2 Y.2 (infty_add_nat_le _)⟩ := by
  refine SmoothVFGerm.ext fun x hx ↦ ?_
  have h1 : ∀ (q : ℚ) (v : SmoothVFGerm hD),
      evalGerm (hD := hD) hx (q • v) = (q : ℝ) • evalGerm (hD := hD) hx v :=
    fun q v ↦ map_smul (evalGerm (hD := hD) hx) (q : ℝ) v
  have hsum : ∀ l : List (SmoothVFGerm hD),
      evalGerm (hD := hD) hx l.sum = (l.map (evalGerm (hD := hD) hx)).sum := fun l ↦ by
    induction l <;> simp [*]
  rw [bchDynkinHomog_def, hsum, evalGerm_mk]; dsimp only; rw [vfBchDynkinHomog_apply]
  congr 1; simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun rs _ ↦ ?_
  rw [h1, ← map_dynkinWordList (mkGerm hD) X Y rs, iteratedLieBracketRight_germ, evalGerm_mk]
  dsimp only
  rw [map_dynkinWordList]

private lemma bchDynkinTrunc_germ (M : ℕ) (X Y : SmoothVF D) :
    bchDynkinTrunc M (mkGerm hD X) (mkGerm hD Y) =
      mkGerm hD ⟨bchStepVF M X.1 Y.1,
        contDiffOn_bchStepVF hD X.2 Y.2 (infty_add_nat_le _)⟩ := by
  refine SmoothVFGerm.ext fun x hx ↦ ?_
  rw [bchDynkinTrunc_def, map_sum, evalGerm_mk]; dsimp only; rw [bchStepVF_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [bchDynkinHomog_germ, evalGerm_mk]

private lemma bchMultiStepLie_germ (M : ℕ) (fs : List (SmoothVF D)) :
    bchMultiStepLie M (fs.map (mkGerm hD)) =
      mkGerm hD ⟨bchMultiStepVF M (fs.map Subtype.val),
        contDiffOn_bchMultiStepVF hD (fun g hg ↦ by
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg; exact f.2) (infty_add_nat_le _)⟩ := by
  refine SmoothVFGerm.ext fun x hx ↦ ?_
  rw [evalGerm_mk]; dsimp only
  cases fs with
  | nil =>
    rw [List.map_nil, bchMultiStepLie_nil, map_zero, List.map_nil, bchMultiStepVF_nil]; rfl
  | cons f rest =>
    rw [bchMultiStepLie_def, bchMultiStepVF_def]
    simp only [List.map_cons]
    have hfold : ∀ (ys : List (SmoothVF D)) (acc : SmoothVF D),
        (ys.map (mkGerm hD)).foldl (bchDynkinTrunc M) (mkGerm hD acc) =
          mkGerm hD ⟨(ys.map Subtype.val).foldl (bchStepVF M) acc.1, by
            have hacc := acc.2; clear f rest
            induction ys generalizing acc with
            | nil => simpa using hacc
            | cons y ys ih =>
              simp only [List.map_cons, List.foldl_cons]
              exact ih ⟨bchStepVF M acc.1 y.1,
                contDiffOn_bchStepVF hD acc.2 y.2 (infty_add_nat_le _)⟩
                (contDiffOn_bchStepVF hD acc.2 y.2 (infty_add_nat_le _))⟩ := by
      intro ys; induction ys with
      | nil => intro acc; rfl
      | cons y ys ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, bchDynkinTrunc_germ]
        exact ih ⟨bchStepVF M acc.1 y.1,
          contDiffOn_bchStepVF hD acc.2 y.2 (infty_add_nat_le _)⟩
    exact congrArg (evalGerm (hD := hD) hx) (hfold rest f)

end GermInstances

section AppendixAndVF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact degree-`4` vector-field Dynkin term on an open domain `D`. -/
theorem vfBchDynkinHomog_four {D : Set E} (hD : IsOpen D) {X Y : E → E}
    (hX : ContDiffOn ℝ ∞ X D) (hY : ContDiffOn ℝ ∞ Y D) {x : E} (hx : x ∈ D) :
    vfBchDynkinHomog 4 X Y x =
      -(1 / 24 : ℝ) • VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X
        (VectorField.lieBracket ℝ X Y)) x := by
  change evalGerm (hD := hD) hx (mkGerm hD ⟨vfBchDynkinHomog 4 X Y,
    contDiffOn_vfBchDynkinHomog hD hX hY (infty_add_nat_le _)⟩) = _
  rw [← bchDynkinHomog_germ (hD := hD) 4 ⟨X, hX⟩ ⟨Y, hY⟩, bchDynkinHomog_four]
  have hq : ∀ (q : ℚ) (v : SmoothVFGerm hD), q • v = (q : ℝ) • v := fun _ _ ↦ rfl
  simp only [hq, bracket_mk, map_smul, evalGerm_mk, cdLB_toFun]; norm_num

/-- Exact degree-`5` vector-field Dynkin term on an open domain `D`. -/
theorem vfBchDynkinHomog_five {D : Set E} (hD : IsOpen D) {X Y : E → E}
    (hX : ContDiffOn ℝ ∞ X D) (hY : ContDiffOn ℝ ∞ Y D) {x : E} (hx : x ∈ D) :
    vfBchDynkinHomog 5 X Y x =
      -(1 / 720 : ℝ) • (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ Y
          (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ Y X))) x +
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ X
          (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ X Y))) x) +
      (1 / 360 : ℝ) • (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y
          (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ Y X))) x +
        VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X
          (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ X Y))) x) +
      (1 / 120 : ℝ) • (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X
          (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X Y))) x +
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y
          (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y X))) x) := by
  change evalGerm (hD := hD) hx (mkGerm hD ⟨vfBchDynkinHomog 5 X Y,
    contDiffOn_vfBchDynkinHomog hD hX hY (infty_add_nat_le _)⟩) = _
  rw [← bchDynkinHomog_germ (hD := hD) 5 ⟨X, hX⟩ ⟨Y, hY⟩, bchDynkinHomog_five]
  have hq : ∀ (q : ℚ) (v : SmoothVFGerm hD), q • v = (q : ℝ) • v := fun _ _ ↦ rfl
  simp only [hq, bracket_mk, map_add, map_smul, evalGerm_mk, cdLB_toFun]; norm_num

/-- Exact degree-`6` vector-field Dynkin term on an open domain `D`. -/
theorem vfBchDynkinHomog_six {D : Set E} (hD : IsOpen D) {X Y : E → E}
    (hX : ContDiffOn ℝ ∞ X D) (hY : ContDiffOn ℝ ∞ Y D) {x : E} (hx : x ∈ D) :
    vfBchDynkinHomog 6 X Y x =
      (1 / 240 : ℝ) • VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y
        (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y
          (VectorField.lieBracket ℝ X Y)))) x +
      (1 / 720 : ℝ) • (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y
          (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ X
            (VectorField.lieBracket ℝ X Y)))) x -
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ X
          (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ Y
            (VectorField.lieBracket ℝ X Y)))) x) +
      (1 / 1440 : ℝ) • (VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y
          (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ Y
            (VectorField.lieBracket ℝ X Y)))) x -
        VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ X
          (VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X
            (VectorField.lieBracket ℝ X Y)))) x) := by
  change evalGerm (hD := hD) hx (mkGerm hD ⟨vfBchDynkinHomog 6 X Y,
    contDiffOn_vfBchDynkinHomog hD hX hY (infty_add_nat_le _)⟩) = _
  rw [← bchDynkinHomog_germ (hD := hD) 6 ⟨X, hX⟩ ⟨Y, hY⟩, bchDynkinHomog_six]
  have hq : ∀ (q : ℚ) (v : SmoothVFGerm hD), q • v = (q : ℝ) • v := fun _ _ ↦ rfl
  simp only [hq, bracket_mk, map_add, map_sub, map_smul, evalGerm_mk, cdLB_toFun]; norm_num

/-- Exact `N = 2` order-`6` BCHD expansion (`Remark 1`, `L249-253`, and
`Table 1`, `L542-545`; explicitly tabulated in the `v1` Appendix, removed in `v3`). -/
theorem bchSwitchedVF_N2_appendix_order6 {D : Set E} (hD : IsOpen D) (α₁ α₂ τ : ℝ)
    {f₁ f₂ : E → E} (hf₁ : AnalyticOnNhd ℝ f₁ D) (hf₂ : AnalyticOnNhd ℝ f₂ D)
    {x : E} (hx : x ∈ D) :
    let lb := VectorField.lieBracket ℝ
    bchSwitchedVF 6 ![α₁, α₂] τ ![f₁, f₂] x =
      τ • (α₁ • f₁ x + α₂ • f₂ x) +
      (α₁ * α₂ * τ ^ 2 / 2) • lb f₁ f₂ x +
      (α₁ * α₂ * τ ^ 3 / 12) • (α₁ • lb f₁ (lb f₁ f₂) x - α₂ • lb f₂ (lb f₁ f₂) x) -
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 4 / 24) • lb f₂ (lb f₁ (lb f₁ f₂)) x -
      (α₁ * α₂ * τ ^ 5 / 720) • (α₂ ^ 3 • lb f₂ (lb f₂ (lb f₂ (lb f₂ f₁))) x +
        α₁ ^ 3 • lb f₁ (lb f₁ (lb f₁ (lb f₁ f₂))) x) +
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 5 / 360) • (α₂ • lb f₁ (lb f₂ (lb f₂ (lb f₂ f₁))) x +
        α₁ • lb f₂ (lb f₁ (lb f₁ (lb f₁ f₂))) x) +
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 5 / 120) • (α₂ • lb f₂ (lb f₁ (lb f₂ (lb f₁ f₂))) x +
        α₁ • lb f₁ (lb f₂ (lb f₁ (lb f₂ f₁))) x) +
      (α₁ ^ 3 * α₂ ^ 3 * τ ^ 6 / 240) • lb f₁ (lb f₂ (lb f₁ (lb f₂ (lb f₁ f₂)))) x +
      (α₁ ^ 3 * α₂ ^ 2 * τ ^ 6 / 720) • (α₁ • lb f₁ (lb f₂ (lb f₁ (lb f₁ (lb f₁ f₂)))) x -
        α₂ • lb f₁ (lb f₁ (lb f₂ (lb f₂ (lb f₁ f₂)))) x) +
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 6 / 1440) • (α₂ ^ 2 • lb f₁ (lb f₂ (lb f₂ (lb f₂ (lb f₁ f₂)))) x -
        α₁ ^ 2 • lb f₁ (lb f₁ (lb f₂ (lb f₁ (lb f₁ f₂)))) x) := by
  have h1 : ContDiffOn ℝ ∞ f₁ D := (hf₁.contDiffOn hD.uniqueDiffOn).of_le le_top
  have h2 : ContDiffOn ℝ ∞ f₂ D := (hf₂.contDiffOn hD.uniqueDiffOn).of_le le_top
  let m₁ : SmoothVFGerm hD := mkGerm hD ⟨f₁, h1⟩
  let m₂ : SmoothVFGerm hD := mkGerm hD ⟨f₂, h2⟩
  let X : SmoothVFGerm hD := (α₁ * τ) • m₁; let Y : SmoothVFGerm hD := (α₂ * τ) • m₂
  have hsw : bchSwitchedVF 6 ![α₁, α₂] τ ![f₁, f₂] x =
      evalGerm (hD := hD) hx (bchDynkinTrunc 6 X Y) := by
    rw [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, bchMultiStepVF_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, List.foldl_cons, List.foldl_nil]
    change _ = evalGerm (hD := hD) hx (bchDynkinTrunc 6
      (mkGerm hD ⟨fun y ↦ (α₁ * τ) • f₁ y, h1.const_smul _⟩)
      (mkGerm hD ⟨fun y ↦ (α₂ * τ) • f₂ y, h2.const_smul _⟩))
    rw [bchDynkinTrunc_germ, evalGerm_mk]; rfl
  rw [hsw, bchDynkinTrunc_def, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    bchDynkinHomog_one, bchDynkinHomog_two, bchDynkinHomog_three,
    bchDynkinHomog_four, bchDynkinHomog_five, bchDynkinHomog_six]
  have hq : ∀ (q : ℚ) (v : SmoothVFGerm hD), q • v = (q : ℝ) • v := fun _ _ ↦ rfl
  simp only [X, Y, hq, lie_smul, smul_lie, smul_add, smul_sub, smul_smul,
    m₁, m₂, bracket_mk, map_add, map_sub, map_smul, evalGerm_mk, cdLB_toFun]
  norm_num; module

/-- Exact `N = 2` order-`6` `bchStepVF` expansion (`Remark 1`, `L249-253`, and
`Table 1`, `L542-545`; explicitly tabulated in the `v1` Appendix, removed in `v3`). -/
theorem bchStepVF_N2_appendix_order6 {D : Set E} (hD : IsOpen D) (α₁ α₂ τ : ℝ)
    {f₁ f₂ : E → E} (hf₁ : AnalyticOnNhd ℝ f₁ D) (hf₂ : AnalyticOnNhd ℝ f₂ D)
    {x : E} (hx : x ∈ D) :
    let lb := VectorField.lieBracket ℝ
    bchStepVF 6 (fun y ↦ (α₁ * τ) • f₁ y) (fun y ↦ (α₂ * τ) • f₂ y) x =
      τ • (α₁ • f₁ x + α₂ • f₂ x) +
      (α₁ * α₂ * τ ^ 2 / 2) • lb f₁ f₂ x +
      (α₁ * α₂ * τ ^ 3 / 12) • (α₁ • lb f₁ (lb f₁ f₂) x - α₂ • lb f₂ (lb f₁ f₂) x) -
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 4 / 24) • lb f₂ (lb f₁ (lb f₁ f₂)) x -
      (α₁ * α₂ * τ ^ 5 / 720) • (α₂ ^ 3 • lb f₂ (lb f₂ (lb f₂ (lb f₂ f₁))) x +
        α₁ ^ 3 • lb f₁ (lb f₁ (lb f₁ (lb f₁ f₂))) x) +
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 5 / 360) • (α₂ • lb f₁ (lb f₂ (lb f₂ (lb f₂ f₁))) x +
        α₁ • lb f₂ (lb f₁ (lb f₁ (lb f₁ f₂))) x) +
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 5 / 120) • (α₂ • lb f₂ (lb f₁ (lb f₂ (lb f₁ f₂))) x +
        α₁ • lb f₁ (lb f₂ (lb f₁ (lb f₂ f₁))) x) +
      (α₁ ^ 3 * α₂ ^ 3 * τ ^ 6 / 240) • lb f₁ (lb f₂ (lb f₁ (lb f₂ (lb f₁ f₂)))) x +
      (α₁ ^ 3 * α₂ ^ 2 * τ ^ 6 / 720) • (α₁ • lb f₁ (lb f₂ (lb f₁ (lb f₁ (lb f₁ f₂)))) x -
        α₂ • lb f₁ (lb f₁ (lb f₂ (lb f₂ (lb f₁ f₂)))) x) +
      (α₁ ^ 2 * α₂ ^ 2 * τ ^ 6 / 1440) • (α₂ ^ 2 • lb f₁ (lb f₂ (lb f₂ (lb f₂ (lb f₁ f₂)))) x -
        α₁ ^ 2 • lb f₁ (lb f₁ (lb f₂ (lb f₁ (lb f₁ f₂)))) x) := by
  have h := bchSwitchedVF_N2_appendix_order6 hD α₁ α₂ τ hf₁ hf₂ hx
  simpa [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_zero, bchMultiStepVF_def] using h

end AppendixAndVF

section Order3General

private def evalP {L : Type*} [AddCommMonoid L] [Module ℝ L]
    (ps : List (ℕ × L)) (τ : ℝ) : L :=
  (ps.map fun p ↦ τ ^ p.1 • p.2).sum

private lemma evalP_cons {L : Type*} [AddCommMonoid L] [Module ℝ L]
    (p : ℕ × L) (ps : List (ℕ × L)) (τ : ℝ) :
    evalP (p :: ps) τ = τ ^ p.1 • p.2 + evalP ps τ := by
  simp [evalP]

private lemma evalP_append {L : Type*} [AddCommMonoid L] [Module ℝ L]
    (ps qs : List (ℕ × L)) (τ : ℝ) : evalP (ps ++ qs) τ = evalP ps τ + evalP qs τ := by
  simp [evalP]

private lemma evalP_smul {L : Type*} [AddCommGroup L] [Module ℝ L]
    (r : ℝ) (ps : List (ℕ × L)) (τ : ℝ) :
    r • evalP ps τ = evalP (ps.map fun p ↦ (p.1, r • p.2)) τ := by
  induction ps with
  | nil => simp [evalP]
  | cons p ps ih =>
    rw [evalP_cons, smul_add, smul_comm r, ih, List.map_cons, evalP_cons]

private def bracketP {L : Type*} [LieRing L] (ps qs : List (ℕ × L)) : List (ℕ × L) :=
  ps.flatMap fun p ↦ qs.map fun q ↦ (p.1 + q.1, ⁅p.2, q.2⁆)

private lemma mem_bracketP {L : Type*} [LieRing L] {k : ℕ} {ps qs : List (ℕ × L)} {a b : ℕ}
    (ha : ∀ p ∈ ps, a ≤ p.1) (hb : ∀ q ∈ qs, b ≤ q.1) (hk : k ≤ a + b) :
    ∀ r ∈ bracketP ps qs, k ≤ r.1 := by
  simp only [bracketP, List.mem_flatMap, List.mem_map]
  rintro r ⟨p, hp, q, hq, rfl⟩; have := ha p hp; have := hb q hq; omega

private lemma evalP_bracketP {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ps qs : List (ℕ × L)) (τ : ℝ) :
    ⁅evalP ps τ, evalP qs τ⁆ = evalP (bracketP ps qs) τ := by
  induction ps with
  | nil => simp [evalP, bracketP]
  | cons p ps ih =>
    simp only [evalP, List.map_cons, List.sum_cons, add_lie, bracketP, List.flatMap_cons,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]; congr 1; clear ih
    induction qs with
    | nil => simp
    | cons q qs ihq =>
      simp only [List.map_cons, List.sum_cons, lie_add, ihq]
      congr 1; simp [smul_lie, lie_smul, smul_smul, pow_add, mul_comm (τ ^ p.1)]

private def iteratedBracketP {L : Type*} [LieRing L] : List (List (ℕ × L)) → List (ℕ × L)
  | [] => []
  | [ps] => ps
  | ps :: qs :: rs => bracketP ps (iteratedBracketP (qs :: rs))

private lemma evalP_iteratedBracketP {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    ∀ (ls : List (List (ℕ × L))) (τ : ℝ),
      iteratedLieBracketRight (ls.map (evalP · τ)) = evalP (iteratedBracketP ls) τ
  | [], _ => by simp [evalP, iteratedBracketP]
  | [ps], _ => by simp [iteratedBracketP]
  | ps :: qs :: rs, τ => by
    have hcons : evalP qs τ :: rs.map (evalP · τ) = (qs :: rs).map (evalP · τ) := rfl
    change iteratedLieBracketRight (evalP ps τ :: evalP qs τ :: rs.map (evalP · τ)) = _
    rw [iteratedLieBracketRight_cons_cons, hcons, evalP_iteratedBracketP (qs :: rs) τ,
      evalP_bracketP]; rfl

private lemma deg_iteratedBracketP {L : Type*} [LieRing L] :
    ∀ (ls : List (List (ℕ × L))), ls ≠ [] → (∀ ps ∈ ls, ∀ p ∈ ps, 1 ≤ p.1) →
      ∀ r ∈ iteratedBracketP ls, ls.length ≤ r.1
  | [], h, _, _, _ => absurd rfl h
  | [ps], _, hls, r, hr => hls ps List.mem_cons_self r hr
  | ps :: qs :: rs, _, hls, r, hr => by
    have ih := deg_iteratedBracketP (qs :: rs) (by simp)
      (fun x hx ↦ hls x (List.mem_cons_of_mem ps hx))
    exact mem_bracketP (hls ps List.mem_cons_self) ih (by simp) r hr

private lemma bchDynkinHomog_evalP_ge_four {L : Type*} [LieRing L] [LieAlgebra ℝ L] [Module ℚ L]
    {d : ℕ} (hd : 4 ≤ d) {ps qs : List (ℕ × L)}
    (hp : ∀ p ∈ ps, 1 ≤ p.1) (hq : ∀ q ∈ qs, 1 ≤ q.1) :
    ∃ R : List (ℕ × L), (∀ r ∈ R, 4 ≤ r.1) ∧ ∀ τ : ℝ,
      bchDynkinHomog d (evalP ps τ) (evalP qs τ) = evalP R τ := by
  have hq_rat : ∀ (r : ℚ) (z : L), r • z = (r : ℝ) • z := fun r z ↦
    congrArg (fun (m : Module ℚ L) ↦ @HSMul.hSMul ℚ L L (@instHSMul ℚ L m.toSMul) r z)
      (Subsingleton.elim _ (Module.compHom L (algebraMap ℚ ℝ)))
  have hlist : ∀ l : List (List (ℕ × ℕ)), (∀ rs ∈ l, rs ∈ dynkinCompositions d) →
      ∃ R : List (ℕ × L), (∀ r ∈ R, 4 ≤ r.1) ∧ ∀ τ : ℝ, (l.map fun rs ↦ dynkinTermCoeff rs •
        iteratedLieBracketRight (dynkinWordList (evalP ps τ) (evalP qs τ) rs)).sum = evalP R τ := by
    intro l hl; induction l with
    | nil => exact ⟨[], fun _ h ↦ by simp at h, fun _ ↦ by simp [evalP]⟩
    | cons rs l ih =>
      obtain ⟨R₁, hR₁, he₁⟩ := ih fun r hr ↦ hl r (List.mem_cons_of_mem rs hr)
      let ls := dynkinWordList ps qs rs
      have hlen : ls.length = d :=
        dynkinWordList_length_of_mem_dynkinCompositions _ _ (hl rs List.mem_cons_self)
      refine ⟨(iteratedBracketP ls).map (fun p ↦ (p.1, (dynkinTermCoeff rs : ℝ) • p.2)) ++ R₁,
        fun r hr ↦ ?_, fun τ ↦ ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hr
          have := deg_iteratedBracketP ls (List.ne_nil_of_length_pos (by omega)) (fun x hx ↦ by
            rcases mem_dynkinWordList hx with rfl | rfl <;> assumption) p hp'
          omega
        · exact hR₁ r hr
      · rw [List.map_cons, List.sum_cons, he₁ τ, hq_rat,
          ← map_dynkinWordList (evalP · τ) ps qs rs, evalP_iteratedBracketP, evalP_smul,
          evalP_append]
  obtain ⟨R, hR, he⟩ := hlist _ fun _ h ↦ h
  exact ⟨R, hR, fun τ ↦ by rw [bchDynkinHomog_def, he τ]⟩

private noncomputable def lieT1 {L : Type*} [AddCommMonoid L] [Module ℝ L]
    {N : ℕ} (α : Fin N → ℝ) (g : Fin N → L) : L := ∑ i : Fin N, α i • g i

private noncomputable def lieT2 {L : Type*} [LieRing L] [Module ℝ L]
    {N : ℕ} (α : Fin N → ℝ) (g : Fin N → L) : L :=
  (1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, if i < j then (α i * α j) • ⁅g i, g j⁆ else 0

private noncomputable def lieT3 {L : Type*} [LieRing L] [Module ℝ L]
    {N : ℕ} (α : Fin N → ℝ) (g : Fin N → L) : L :=
  (1 / 12 : ℝ) • (∑ i, ∑ j, if i < j then (α i ^ 2 * α j) • ⁅g i, ⁅g i, g j⁆⁆ else 0) -
  (1 / 12 : ℝ) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) • ⁅g j, ⁅g i, g j⁆⁆ else 0) +
  (1 / 12 : ℝ) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (α i * α j * α k) •
    (⁅g i, ⁅g j, g k⁆⁆ + ⁅g j, ⁅g i, g k⁆⁆) else 0) -
  (1 / 4 : ℝ) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
    (α i * α j * α k) • ⁅g k, ⁅g i, g j⁆⁆ else 0)

private lemma lieT_castSucc_step {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {n : ℕ} (α : Fin (n + 2) → ℝ) (g : Fin (n + 2) → L) :
    let α' : Fin (n + 1) → ℝ := fun i ↦ α i.castSucc
    let g' : Fin (n + 1) → L := fun i ↦ g i.castSucc
    let q : L := α (Fin.last (n + 1)) • g (Fin.last (n + 1))
    lieT1 α g = lieT1 α' g' + q ∧
    lieT2 α g = lieT2 α' g' + (1 / 2 : ℝ) • ⁅lieT1 α' g', q⁆ ∧
    lieT3 α g = lieT3 α' g' + (1 / 2 : ℝ) • ⁅lieT2 α' g', q⁆ +
      (1 / 12 : ℝ) • ⁅lieT1 α' g', ⁅lieT1 α' g', q⁆⁆ -
      (1 / 12 : ℝ) • ⁅q, ⁅lieT1 α' g', q⁆⁆ := by
  intro α' g' q
  have h1 : lieT1 α g = lieT1 α' g' + q := by
    rw [lieT1, Fin.sum_univ_castSucc]; rfl
  have hlt : ∀ i : Fin (n + 1), i.castSucc < Fin.last (n + 1) := fun i ↦ i.isLt
  have hlast_not : ∀ j : Fin (n + 2), ¬Fin.last (n + 1) < j :=
    fun j ↦ by simp [Fin.le_last]
  have h2 : lieT2 α g = lieT2 α' g' + (1 / 2 : ℝ) • ⁅lieT1 α' g', q⁆ := by
    conv_lhs =>
      rw [lieT2]
      simp only [Fin.sum_univ_castSucc (n := n + 1), hlt, ↓reduceIte, hlast_not,
        Finset.sum_const_zero, add_zero, Fin.castSucc_lt_castSucc_iff, Finset.sum_add_distrib]
    rw [lieT2, lieT1, smul_add, add_right_inj]
    congr 1
    simp only [q, sum_lie, lie_smul, smul_lie, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul]; congr 1; ring
  refine ⟨h1, h2, ?_⟩
  have hS1 : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      if i < j then (α i ^ 2 * α j) • ⁅g i, ⁅g i, g j⁆⁆ else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i < j then (α' i ^ 2 * α' j) • ⁅g' i, ⁅g' i, g' j⁆⁆ else 0) +
      ∑ i : Fin (n + 1),
        (α' i ^ 2 * α (Fin.last (n + 1))) • ⁅g' i, ⁅g' i, g (Fin.last (n + 1))⁆⁆ := by
    conv_lhs =>
      simp only [Fin.sum_univ_castSucc (n := n + 1), hlt, ↓reduceIte, hlast_not,
        Finset.sum_const_zero, add_zero, Fin.castSucc_lt_castSucc_iff, Finset.sum_add_distrib]
  have hS2 : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      if i < j then (α i * α j ^ 2) • ⁅g j, ⁅g i, g j⁆⁆ else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i < j then (α' i * α' j ^ 2) • ⁅g' j, ⁅g' i, g' j⁆⁆ else 0) +
      ⁅q, ⁅lieT1 α' g', q⁆⁆ := by
    conv_lhs =>
      simp only [Fin.sum_univ_castSucc (n := n + 1), hlt, ↓reduceIte, hlast_not,
        Finset.sum_const_zero, add_zero, Fin.castSucc_lt_castSucc_iff, Finset.sum_add_distrib]
    congr 1; simp only [lieT1, q, sum_lie, lie_sum, lie_smul, smul_lie, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul, ← mul_smul]; congr 1; ring
  have hS4 : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
      if i < j ∧ j < k then (α i * α j * α k) • ⁅g k, ⁅g i, g j⁆⁆ else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if i < j ∧ j < k then (α' i * α' j * α' k) • ⁅g' k, ⁅g' i, g' j⁆⁆ else 0) -
      ⁅∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i < j then (α' i * α' j) • ⁅g' i, g' j⁆ else 0, q⁆ := by
    conv_lhs =>
      simp only [Fin.sum_univ_castSucc (n := n + 1), Fin.castSucc_lt_castSucc_iff, hlt, and_true,
        true_and, hlast_not, and_false, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib]
    rw [sub_eq_add_neg, lie_skew q _]; congr 1
    simp only [q, lie_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [smul_lie, lie_smul, α', g']; rw [← mul_smul]
    · simp
  have hS3 : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
      if i < j ∧ j < k then (α i * α j * α k) • (⁅g i, ⁅g j, g k⁆⁆ + ⁅g j, ⁅g i, g k⁆⁆) else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if i < j ∧ j < k then (α' i * α' j * α' k) •
          (⁅g' i, ⁅g' j, g' k⁆⁆ + ⁅g' j, ⁅g' i, g' k⁆⁆) else 0) +
      (⁅lieT1 α' g', ⁅lieT1 α' g', q⁆⁆ - ∑ i : Fin (n + 1),
        (α' i ^ 2 * α (Fin.last (n + 1))) • ⁅g' i, ⁅g' i, g (Fin.last (n + 1))⁆⁆) := by
    conv_lhs =>
      simp only [Fin.sum_univ_castSucc (n := n + 1), Fin.castSucc_lt_castSucc_iff, hlt, and_true,
        true_and, hlast_not, and_false, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib]
    congr 1
    have hsplit : ⁅lieT1 α' g', ⁅lieT1 α' g', q⁆⁆ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (α' i * α' j * α (Fin.last (n + 1))) • ⁅g' i, ⁅g' j, g (Fin.last (n + 1))⁆⁆ := by
      simp only [lieT1, q, sum_lie, lie_sum, lie_smul, smul_lie, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_smul, ← mul_smul]; congr 1; ring
    rw [hsplit]
    have hpart : ∀ i j : Fin (n + 1),
        (α' i * α' j * α (Fin.last (n + 1))) • ⁅g' i, ⁅g' j, g (Fin.last (n + 1))⁆⁆ =
        (if i < j then (α' i * α' j * α (Fin.last (n + 1))) •
          ⁅g' i, ⁅g' j, g (Fin.last (n + 1))⁆⁆ else 0) +
        (if i = j then (α' i ^ 2 * α (Fin.last (n + 1))) •
          ⁅g' i, ⁅g' i, g (Fin.last (n + 1))⁆⁆ else 0) +
        (if j < i then (α' j * α' i * α (Fin.last (n + 1))) •
          ⁅g' i, ⁅g' j, g (Fin.last (n + 1))⁆⁆ else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij, hij.ne, not_lt_of_gt hij]
      · simp [sq, mul_assoc]
      · simp [hij, hij.ne.symm, not_lt_of_gt hij, mul_comm (α' i) (α' j)]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpart i j]
    simp only [Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then (α' i ^ 2 *
        α (Fin.last (n + 1))) • ⁅g' i, ⁅g' i, g (Fin.last (n + 1))⁆⁆ else 0) =
        ∑ i : Fin (n + 1), (α' i ^ 2 * α (Fin.last (n + 1))) •
          ⁅g' i, ⁅g' i, g (Fin.last (n + 1))⁆⁆ := by simp
    have hsymm : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if j < i then (α' j * α' i *
        α (Fin.last (n + 1))) • ⁅g' i, ⁅g' j, g (Fin.last (n + 1))⁆⁆ else 0) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then (α' i * α' j *
          α (Fin.last (n + 1))) • ⁅g' j, ⁅g' i, g (Fin.last (n + 1))⁆⁆ else 0 := Finset.sum_comm
    rw [hdiag, hsymm, add_right_comm _ _ (∑ i, ∑ j, _), add_sub_cancel_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [smul_add, α', g']
  rw [lieT3, hS1, hS2, hS3, hS4, lieT3, lieT2]
  simp only [smul_lie, smul_add, smul_sub, smul_smul]; module

private lemma bchMultiStepLie_order3_alg {L : Type*} [LieRing L] [LieAlgebra ℝ L] [Module ℚ L]
    {M : ℕ} (hM : 3 ≤ M) : ∀ (N : ℕ) (α : Fin N → ℝ) (g : Fin N → L),
      ∃ R : List (ℕ × L), (∀ p ∈ R, 4 ≤ p.1) ∧ ∀ τ : ℝ,
        bchMultiStepLie M (List.ofFn fun i : Fin N ↦ (α i * τ) • g i) =
          τ • lieT1 α g + τ ^ 2 • lieT2 α g + τ ^ 3 • lieT3 α g + evalP R τ
  | 0, α, g => ⟨[], fun _ h ↦ by simp at h, fun _ ↦ by simp [lieT1, lieT2, lieT3, evalP]⟩
  | 1, α, g => ⟨[], fun _ h ↦ by simp at h, fun τ ↦ by
      simp [lieT1, lieT2, lieT3, evalP, mul_smul, smul_comm (α 0) τ]⟩
  | n + 2, α, g => by
    let α' : Fin (n + 1) → ℝ := fun i ↦ α i.castSucc
    let g' : Fin (n + 1) → L := fun i ↦ g i.castSucc
    obtain ⟨R', hz', hIH⟩ := bchMultiStepLie_order3_alg hM (n + 1) α' g'
    let q : L := α (Fin.last (n + 1)) • g (Fin.last (n + 1))
    let P₃ : List (ℕ × L) := (3, lieT3 α' g') :: R'
    let P₂ : List (ℕ × L) := (2, lieT2 α' g') :: P₃
    let P : List (ℕ × L) := (1, lieT1 α' g') :: P₂
    let Q : List (ℕ × L) := [(1, q)]
    have hP_deg : ∀ p ∈ P, 1 ≤ p.1 := fun p hp ↦ by
      simp only [P, P₂, P₃, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · omega
      · omega
      · omega
      · have := hz' p hp; omega
    have hP₂_deg : ∀ p ∈ P₂, 2 ≤ p.1 := fun p hp ↦ by
      simp only [P₂, P₃, List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · omega
      · omega
      · have := hz' p hp; omega
    have hP₃_deg : ∀ p ∈ P₃, 3 ≤ p.1 := fun p hp ↦ by
      simp only [P₃, List.mem_cons] at hp
      rcases hp with rfl | hp
      · omega
      · have := hz' p hp; omega
    have hQ_deg : ∀ p ∈ Q, 1 ≤ p.1 := fun p hp ↦ by simp only [Q, List.mem_singleton] at hp; rw [hp]
    have hhi_rec : ∀ k : ℕ, ∃ R_hi : List (ℕ × L), (∀ p ∈ R_hi, 4 ≤ p.1) ∧ ∀ τ : ℝ,
        (∑ d ∈ Finset.Icc 4 k, bchDynkinHomog d (evalP P τ) (evalP Q τ)) = evalP R_hi τ := by
      intro k; induction k with
      | zero => exact ⟨[], fun _ h ↦ by simp at h, fun _ ↦ by simp [evalP]⟩
      | succ k ih =>
        rcases lt_or_ge (k + 1) 4 with hlt | hge
        · refine ⟨[], fun _ h ↦ by simp at h, fun _ ↦ ?_⟩
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, evalP]; simp
        · obtain ⟨Rs, hzs, hes⟩ := ih
          obtain ⟨Rd, hzd, hed⟩ := bchDynkinHomog_evalP_ge_four hge hP_deg hQ_deg
          refine ⟨Rs ++ Rd, fun p hp ↦ (List.mem_append.mp hp).elim (hzs p) (hzd p), fun τ ↦ ?_⟩
          rw [show Finset.Icc 4 (k + 1) = insert (k + 1) (Finset.Icc 4 k) by ext x; simp; omega,
            Finset.sum_insert (by simp), hes τ, hed τ, add_comm, evalP_append]
    obtain ⟨R_hi, hz_hi, he_hi⟩ := hhi_rec M
    have hq_rat : ∀ (r : ℚ) (z : L), r • z = (r : ℝ) • z := fun r z ↦
      congrArg (fun (m : Module ℚ L) ↦ @HSMul.hSMul ℚ L L (@instHSMul ℚ L m.toSMul) r z)
        (Subsingleton.elim _ (Module.compHom L (algebraMap ℚ ℝ)))
    let R_a := (bracketP P₃ Q).map fun p ↦ (p.1, (1 / 2 : ℝ) • p.2)
    let B₃ := bracketP P₂ Q
    let R_b := (bracketP [(1, lieT1 α' g')] B₃ ++ bracketP P₂ ((2, ⁅lieT1 α' g', q⁆) :: B₃)).map
      fun p ↦ (p.1, (1 / 12 : ℝ) • p.2)
    let R_c := (bracketP Q B₃).map fun p ↦ (p.1, -(1 / 12 : ℝ) • p.2)
    refine ⟨R' ++ R_a ++ R_b ++ R_c ++ R_hi, fun p hp ↦ ?_, fun τ ↦ ?_⟩
    · have hB₃ : ∀ r ∈ B₃, 3 ≤ r.1 := mem_bracketP hP₂_deg hQ_deg le_rfl
      simp only [List.mem_append] at hp
      rcases hp with ((((hp | hp) | hp) | hp) | hp)
      · exact hz' p hp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact mem_bracketP hP₃_deg hQ_deg le_rfl r hr
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        rcases List.mem_append.mp hr with hr | hr
        · exact mem_bracketP (by simp) hB₃ le_rfl r hr
        · exact mem_bracketP (b := 2) hP₂_deg (fun x hx ↦ by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · have := hB₃ x hx; omega) le_rfl r hr
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact mem_bracketP hQ_deg hB₃ le_rfl r hr
      · exact hz_hi p hp
    · have hP_eval : evalP P τ = τ • lieT1 α' g' + τ ^ 2 • lieT2 α' g' + τ ^ 3 • lieT3 α' g' +
          evalP R' τ := by simp [P, P₂, P₃, evalP, add_assoc]
      have hQ_eval : evalP Q τ = τ • q := by simp [Q, evalP]
      have hPQ_a : ⁅evalP P τ, evalP Q τ⁆ =
          τ ^ 2 • ⁅lieT1 α' g', q⁆ + τ ^ 3 • ⁅lieT2 α' g', q⁆ + evalP (bracketP P₃ Q) τ := by
        rw [evalP_bracketP]
        have hbr : bracketP P Q =
            (2, ⁅lieT1 α' g', q⁆) :: (3, ⁅lieT2 α' g', q⁆) :: bracketP P₃ Q := rfl
        rw [hbr, evalP_cons, evalP_cons, add_assoc]
      have hPQ_b : ⁅evalP P τ, evalP Q τ⁆ = evalP ((2, ⁅lieT1 α' g', q⁆) :: B₃) τ := by
        rw [evalP_bracketP]; rfl
      have hPPQ : ⁅evalP P τ, ⁅evalP P τ, evalP Q τ⁆⁆ = τ ^ 3 • ⁅lieT1 α' g', ⁅lieT1 α' g', q⁆⁆ +
          evalP (bracketP [(1, lieT1 α' g')] B₃ ++
            bracketP P₂ ((2, ⁅lieT1 α' g', q⁆) :: B₃)) τ := by
        rw [hPQ_b, evalP_bracketP, show P = [(1, lieT1 α' g')] ++ P₂ from rfl]
        have hbr1 : bracketP ([(1, lieT1 α' g')] ++ P₂) ((2, ⁅lieT1 α' g', q⁆) :: B₃) =
            (3, ⁅lieT1 α' g', ⁅lieT1 α' g', q⁆⁆) ::
              (bracketP [(1, lieT1 α' g')] B₃ ++
                bracketP P₂ ((2, ⁅lieT1 α' g', q⁆) :: B₃)) := by
          simp only [bracketP, List.cons_append, List.nil_append, List.flatMap_cons,
            List.flatMap_nil, List.map_cons, List.append_nil]
        rw [hbr1, evalP_cons]
      have hQPQ : ⁅evalP Q τ, ⁅evalP P τ, evalP Q τ⁆⁆ =
          τ ^ 3 • ⁅q, ⁅lieT1 α' g', q⁆⁆ + evalP (bracketP Q B₃) τ := by
        rw [hPQ_b, evalP_bracketP]
        have hbr2 : bracketP Q ((2, ⁅lieT1 α' g', q⁆) :: B₃) =
            (3, ⁅q, ⁅lieT1 α' g', q⁆⁆) :: bracketP Q B₃ := rfl
        rw [hbr2, evalP_cons]
      have hsplit : bchMultiStepLie M (List.ofFn fun i : Fin (n + 2) ↦ (α i * τ) • g i) =
          bchDynkinTrunc M (evalP P τ) (evalP Q τ) := by
        have hfn : List.ofFn (fun i : Fin (n + 2) ↦ (α i * τ) • g i) =
            (List.ofFn fun i : Fin (n + 1) ↦ (α' i * τ) • g' i) ++ [τ • q] := by
          rw [List.ofFn_succ', List.concat_eq_append]
          congr 1; simp [q, mul_comm, mul_smul]
        obtain ⟨acc, xs, hxs⟩ := List.exists_cons_of_ne_nil (by simp :
          (List.ofFn fun i : Fin (n + 1) ↦ (α' i * τ) • g' i) ≠ [])
        have hfold : bchMultiStepLie M (acc :: (xs ++ [τ • q])) =
            bchDynkinTrunc M (bchMultiStepLie M (acc :: xs)) (τ • q) := by
          simp [bchMultiStepLie_def, List.foldl_append]
        rw [hfn, hxs, List.cons_append, hfold, ← hxs, hIH τ, ← hP_eval, ← hQ_eval]
      have htrunc : bchDynkinTrunc M (evalP P τ) (evalP Q τ) =
          bchDynkinTrunc 3 (evalP P τ) (evalP Q τ) +
          ∑ d ∈ Finset.Icc 4 M, bchDynkinHomog d (evalP P τ) (evalP Q τ) := by
        rw [bchDynkinTrunc_def, bchDynkinTrunc_def,
          show Finset.Icc 1 M = Finset.Icc 1 3 ∪ Finset.Icc 4 M by ext d; simp; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
            simp only [Finset.mem_Icc] at h1 h2; omega)]
      have hq2 : ∀ z : L, (1 / 2 : ℚ) • z = (1 / 2 : ℝ) • z := fun z ↦ by
        rw [hq_rat]; push_cast; rfl
      have hq12 : ∀ z : L, (1 / 12 : ℚ) • z = (1 / 12 : ℝ) • z := fun z ↦ by
        rw [hq_rat]; push_cast; rfl
      rw [hsplit, htrunc, bchDynkinTrunc_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        bchDynkinHomog_one, bchDynkinHomog_two, bchDynkinHomog_three, hq2, hq12, hq12,
        he_hi τ, hPPQ, hQPQ, hPQ_a, hP_eval, hQ_eval]
      have hRa : (1 / 2 : ℝ) • evalP (bracketP P₃ Q) τ = evalP R_a τ := evalP_smul _ _ _
      have hRb : (1 / 12 : ℝ) • evalP (bracketP [(1, lieT1 α' g')] B₃ ++
          bracketP P₂ ((2, ⁅lieT1 α' g', q⁆) :: B₃)) τ = evalP R_b τ := evalP_smul _ _ _
      have hRc : -(1 / 12 : ℝ) • evalP (bracketP Q B₃) τ = evalP R_c τ := by
        rw [neg_smul, ← neg_smul, evalP_smul]
      have hsteps :
          lieT1 α g = lieT1 α' g' + q ∧
          lieT2 α g = lieT2 α' g' + (1 / 2 : ℝ) • ⁅lieT1 α' g', q⁆ ∧
          lieT3 α g = lieT3 α' g' + (1 / 2 : ℝ) • ⁅lieT2 α' g', q⁆ +
            (1 / 12 : ℝ) • ⁅lieT1 α' g', ⁅lieT1 α' g', q⁆⁆ -
            (1 / 12 : ℝ) • ⁅q, ⁅lieT1 α' g', q⁆⁆ := lieT_castSucc_step α g
      rw [hsteps.1, hsteps.2.1, hsteps.2.2]
      simp only [smul_add, sub_eq_add_neg, neg_add, ← neg_smul]
      rw [hRa, hRb, hRc]
      simp only [evalP_append, smul_comm (τ ^ 2), smul_comm (τ ^ 3)]
      abel

end Order3General

section VectorFieldOrder3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polynomial remainder expansion of `bchSwitchedVF M` around `repairedFGeneralOrder3`
for every truncation order `M ≥ 3` and analytic vector fields `f` on open `D`. -/
theorem bchSwitchedVF_order3_expansion {D : Set E} (hD : IsOpen D) {M N : ℕ} (hM : 3 ≤ M)
    (α : Fin N → ℝ) {f : Fin N → E → E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) D)
    {x : E} (hx : x ∈ D) :
    ∃ K : ℕ, ∃ R : ℕ → E, ∀ τ : ℝ,
      bchSwitchedVF M α τ f x =
        repairedFGeneralOrder3 α τ f x + ∑ k ∈ Finset.Icc 4 K, τ ^ k • R k := by
  let gs : Fin N → SmoothVF D := fun i ↦ ⟨f i, ((hf i).contDiffOn hD.uniqueDiffOn).of_le le_top⟩
  let gGerm : Fin N → SmoothVFGerm hD := fun i ↦ mkGerm hD (gs i)
  obtain ⟨Rlist, hz, hAlg⟩ := bchMultiStepLie_order3_alg hM N α gGerm
  let K := (Rlist.map Prod.fst).foldl max 4
  let R : ℕ → E := fun k ↦
    ((Rlist.filter fun p ↦ p.1 == k).map fun p ↦ evalGerm (hD := hD) hx p.2).sum
  have hmemK : ∀ (L : List (ℕ × SmoothVFGerm hD)) (m : ℕ), 4 ≤ m → (∀ p ∈ L, 4 ≤ p.1) →
      ∀ p ∈ L, p.1 ∈ Finset.Icc 4 ((L.map Prod.fst).foldl max m) := by
    intro L; induction L with
    | nil => simp
    | cons p L ih =>
      intro m hm h4 q hq
      have hmax : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a := fun l ↦ by
        induction l with
        | nil => simp
        | cons x l ihl => intro a; exact (le_max_left a x).trans (ihl _)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Finset.mem_Icc.mpr ⟨h4 q List.mem_cons_self, by
          simpa using (le_max_right m q.1).trans (hmax (L.map Prod.fst) (max m q.1))⟩
      · exact ih (max m p.1) (le_trans hm (le_max_left _ _))
          (fun r hr ↦ h4 r (List.mem_cons_of_mem p hr)) q hq
  have hpoly : ∀ (L : List (ℕ × SmoothVFGerm hD)) (τ : ℝ),
      (∀ p ∈ L, p.1 ∈ Finset.Icc 4 K) →
      evalGerm (hD := hD) hx (evalP L τ) = ∑ k ∈ Finset.Icc 4 K,
        τ ^ k • ((L.filter fun p ↦ p.1 == k).map fun p ↦ evalGerm (hD := hD) hx p.2).sum := by
    intro L τ hL; induction L with
    | nil => simp [evalP]
    | cons p L ih =>
      rw [evalP_cons, map_add, map_smul, ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)]
      simp_rw [List.filter_cons]
      have hsingle : τ ^ p.1 • evalGerm (hD := hD) hx p.2 = ∑ k ∈ Finset.Icc 4 K,
          if (p.1 == k) = true then τ ^ p.1 • evalGerm (hD := hD) hx p.2 else 0 := by
        rw [Finset.sum_eq_single p.1
          (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [beq_iff_eq] using h) hk.symm)
          (fun hc ↦ absurd (hL p List.mem_cons_self) hc)]
        simp
      rw [hsingle]
      have hsum_add : ∀ k ∈ Finset.Icc 4 K,
          (if (p.1 == k) = true then τ ^ p.1 • evalGerm (hD := hD) hx p.2 else 0) +
          τ ^ k • ((L.filter fun q ↦ q.1 == k).map fun q ↦ evalGerm (hD := hD) hx q.2).sum =
          τ ^ k • ((if p.1 == k then p :: L.filter fun q ↦ q.1 == k
            else L.filter fun q ↦ q.1 == k).map fun q ↦ evalGerm (hD := hD) hx q.2).sum :=
        fun k _ ↦ by
          by_cases hpk : p.1 = k
          · subst hpk; simp [smul_add]
          · simp [hpk]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsum_add
  refine ⟨K, R, fun τ ↦ ?_⟩
  have hsw : bchSwitchedVF M α τ f x =
      evalGerm (hD := hD) hx (bchMultiStepLie M (List.ofFn fun i ↦ (α i * τ) • gGerm i)) := by
    rw [bchSwitchedVF_apply]
    let gτ : Fin N → SmoothVF D := fun i ↦
      ⟨fun y ↦ (α i * τ) • f i y, ((hf i).contDiffOn hD.uniqueDiffOn).of_le le_top |>.const_smul _⟩
    have hmap : (List.ofFn fun i : Fin N ↦ (α i * τ) • gGerm i) =
        (List.ofFn gτ).map (mkGerm hD) := by
      rw [List.map_ofFn]; rfl
    rw [hmap, bchMultiStepLie_germ, evalGerm_mk]; dsimp only; rw [List.map_ofFn]; rfl
  have hrep : evalGerm (hD := hD) hx (τ • lieT1 α gGerm + τ ^ 2 • lieT2 α gGerm +
      τ ^ 3 • lieT3 α gGerm) = repairedFGeneralOrder3 α τ f x := by
    have hite : ∀ {P : Prop} [Decidable P] (v : SmoothVFGerm hD),
        evalGerm (hD := hD) hx (if P then v else 0) =
          if P then evalGerm (hD := hD) hx v else 0 := fun v ↦ by split_ifs <;> simp
    simp only [lieT1, lieT2, lieT3, gGerm, gs, map_add, map_sub, map_smul, map_sum,
      repairedFGeneralOrder3_apply]
    simp only [hite, bracket_mk, map_add, map_smul, evalGerm_mk, cdLB_toFun]
    simp only [smul_add, smul_sub]
    simp_rw [← mul_smul, mul_one_div]
    abel
  rw [hsw, hAlg τ, map_add, hrep, hpoly Rlist τ (hmemK Rlist 4 le_rfl hz)]

/-- Matching of derivatives up to order `3` at `τ = 0` between `bchSwitchedVF M` and
`repairedFGeneralOrder3` for all `M ≥ 3`. -/
theorem bchSwitchedVF_order3_derivs {D : Set E} (hD : IsOpen D) {M N : ℕ} (hM : 3 ≤ M)
    (α : Fin N → ℝ) {f : Fin N → E → E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) D)
    {x : E} (hx : x ∈ D) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv j (fun τ : ℝ ↦ bchSwitchedVF M α τ f x - repairedFGeneralOrder3 α τ f x) 0 =
      0 := by
  obtain ⟨K, R, hR⟩ := bchSwitchedVF_order3_expansion hD hM α hf hx
  have hfun : (fun τ : ℝ ↦ bchSwitchedVF M α τ f x - repairedFGeneralOrder3 α τ f x) =
      fun τ ↦ ∑ k ∈ Finset.Icc 4 K, τ ^ k • R k := by ext τ; rw [hR τ, add_sub_cancel_left]
  rw [hfun, iteratedDeriv_fun_sum fun k _ ↦ (contDiffAt_id.pow k).smul contDiffAt_const]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [iteratedDeriv_smul_const (contDiffAt_id.pow k) (R k), iteratedDeriv_fun_pow_zero,
    ite_eq_right_iff.mpr (by omega), Nat.cast_zero, zero_smul]

/-- Asymptotic `O(τ^4)` error bound between `bchSwitchedVF M` and `repairedFGeneralOrder3`
as `τ → 0` for all `M ≥ 3`. -/
theorem bchSwitchedVF_sub_repairedFGeneralOrder3_isBigO {D : Set E} (hD : IsOpen D) {M N : ℕ}
    (hM : 3 ≤ M) (α : Fin N → ℝ) {f : Fin N → E → E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) D)
    {x : E} (hx : x ∈ D) :
    (fun τ : ℝ ↦ bchSwitchedVF M α τ f x - repairedFGeneralOrder3 α τ f x) =O[nhds (0 : ℝ)]
      fun τ ↦ τ ^ 4 := by
  obtain ⟨K, R, hR⟩ := bchSwitchedVF_order3_expansion hD hM α hf hx
  refine Asymptotics.isBigO_iff.mpr ⟨∑ k ∈ Finset.Icc 4 K, ‖R k‖,
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun τ hτ ↦ ?_⟩
  have hτ1 : |τ| ≤ 1 := by
    simpa [Real.norm_eq_abs, dist_zero_right] using (Metric.mem_ball.mp hτ).le
  rw [hR τ, add_sub_cancel_left]
  calc ‖∑ k ∈ Finset.Icc 4 K, τ ^ k • R k‖
      ≤ ∑ k ∈ Finset.Icc 4 K, ‖τ ^ k • R k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 4 K, (|τ| ^ (k - 4) * ‖R k‖) * ‖τ ^ 4‖ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : |τ| ^ k = |τ| ^ (k - 4) * |τ| ^ 4 := by
        rw [← pow_add, Nat.sub_add_cancel hk4]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow, hpow]; ring
    _ ≤ ∑ k ∈ Finset.Icc 4 K, ‖R k‖ * ‖τ ^ 4‖ := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg τ) hτ1)
    _ = (∑ k ∈ Finset.Icc 4 K, ‖R k‖) * ‖τ ^ 4‖ := (Finset.sum_mul _ _ _).symm

/-- Remark 1: expansion of binary and ternary Lie brackets of control-affine
switched vector fields `f_k = driftlessVectorField f₀ g uSeq k` in terms of `f₀` and `g`. -/
theorem rem1_controlAffine_brackets {D : Set E} (hD : IsOpen D) {m N : ℕ}
    {f₀ : E → E} {g : Fin m → E → E} (hf₀ : ContDiffOn ℝ ∞ f₀ D)
    (hg : ∀ j, ContDiffOn ℝ ∞ (g j) D) (uSeq : Fin N → Fin m → ℝ) {x : E} (hx : x ∈ D)
    (i j k : Fin N) :
    let f := driftlessVectorField f₀ g uSeq
    let lb := VectorField.lieBracket ℝ
    lb (f i) (f k) x =
      ∑ a : Fin m, (uSeq k a - uSeq i a) • lb f₀ (g a) x +
      ∑ a : Fin m, ∑ b : Fin m, (uSeq i a * uSeq k b) • lb (g a) (g b) x ∧
    lb (f i) (lb (f j) (f k)) x =
      ∑ b : Fin m, (uSeq k b - uSeq j b) • lb f₀ (lb f₀ (g b)) x +
      ∑ b : Fin m, ∑ c : Fin m, (uSeq j b * uSeq k c) • lb f₀ (lb (g b) (g c)) x +
      ∑ a : Fin m, ∑ b : Fin m, (uSeq i a * (uSeq k b - uSeq j b)) • lb (g a) (lb f₀ (g b)) x +
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        (uSeq i a * uSeq j b * uSeq k c) • lb (g a) (lb (g b) (g c)) x := by
  let F₀ : SmoothVFGerm hD := mkGerm hD ⟨f₀, hf₀⟩
  let G : Fin m → SmoothVFGerm hD := fun a ↦ mkGerm hD ⟨g a, hg a⟩
  let F : Fin N → SmoothVFGerm hD := fun r ↦ F₀ + ∑ a : Fin m, uSeq r a • G a
  have hF : ∀ r : Fin N, F r = mkGerm hD ⟨driftlessVectorField f₀ g uSeq r, by
      rw [driftlessVectorField_def]; exact contDiffOn_controlAffineField hf₀ hg (uSeq r)⟩ :=
    fun r ↦ SmoothVFGerm.ext fun y _ ↦ by
      simp [F, F₀, G, map_add, map_sum, map_smul, evalGerm_mk, driftlessVectorField_apply]
  have hbin : ∀ r s : Fin N, ⁅F r, F s⁆ = ∑ a : Fin m, (uSeq s a - uSeq r a) • ⁅F₀, G a⁆ +
      ∑ a : Fin m, ∑ b : Fin m, (uSeq r a * uSeq s b) • ⁅G a, G b⁆ := fun r s ↦ by
    simp only [F, add_lie, lie_add, lie_self, zero_add, sum_lie, lie_sum, lie_smul, smul_lie,
      smul_add, Finset.smul_sum, Finset.sum_add_distrib, ← lie_skew (G _) F₀, smul_neg,
      sub_eq_add_neg]
    simp_rw [← mul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ (uSeq s x * uSeq r y) • ⁅G y, G x⁆)]
    simp only [mul_comm (uSeq s _), add_smul, neg_smul, Finset.sum_add_distrib]; abel
  have htern : ⁅F i, ⁅F j, F k⁆⁆ =
      ∑ b : Fin m, (uSeq k b - uSeq j b) • ⁅F₀, ⁅F₀, G b⁆⁆ +
      ∑ b : Fin m, ∑ c : Fin m, (uSeq j b * uSeq k c) • ⁅F₀, ⁅G b, G c⁆⁆ +
      ∑ a : Fin m, ∑ b : Fin m, (uSeq i a * (uSeq k b - uSeq j b)) • ⁅G a, ⁅F₀, G b⁆⁆ +
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        (uSeq i a * uSeq j b * uSeq k c) • ⁅G a, ⁅G b, G c⁆⁆ := by
    rw [hbin j k]
    simp only [F, add_lie, lie_add, sum_lie, lie_sum, lie_smul, smul_lie, smul_add,
      Finset.smul_sum, Finset.sum_add_distrib, ← mul_smul]
    have h3 : (∑ b : Fin m, ∑ a : Fin m,
        ((uSeq k b - uSeq j b) * uSeq i a) • ⁅G a, ⁅F₀, G b⁆⁆) =
        ∑ a : Fin m, ∑ b : Fin m, (uSeq i a * (uSeq k b - uSeq j b)) • ⁅G a, ⁅F₀, G b⁆⁆ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm]
    have h4 : (∑ b : Fin m, ∑ c : Fin m, ∑ a : Fin m,
        (uSeq j b * uSeq k c * uSeq i a) • ⁅G a, ⁅G b, G c⁆⁆) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          (uSeq i a * uSeq j b * uSeq k c) • ⁅G a, ⁅G b, G c⁆⁆ := by
      have hswap : ∀ b : Fin m, (∑ c : Fin m, ∑ a : Fin m,
          (uSeq j b * uSeq k c * uSeq i a) • ⁅G a, ⁅G b, G c⁆⁆) =
          ∑ a : Fin m, ∑ c : Fin m,
            (uSeq j b * uSeq k c * uSeq i a) • ⁅G a, ⁅G b, G c⁆⁆ := fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by congr 1; ring
    rw [h3, h4]; abel
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (evalGerm (hD := hD) hx) (hbin i k)
    rw [hF i, hF k, bracket_mk] at h1
    simpa [F₀, G, bracket_mk, map_add, map_sum, map_smul, evalGerm_mk, cdLB_toFun] using h1
  · have h2 := congrArg (evalGerm (hD := hD) hx) htern
    rw [hF i, hF j, hF k, bracket_mk, bracket_mk] at h2
    simpa [F₀, G, bracket_mk, map_add, map_sum, map_smul, evalGerm_mk, cdLB_toFun] using h2

end VectorFieldOrder3

end SmoothVFGerms

end Papers.arxiv_2603_20935

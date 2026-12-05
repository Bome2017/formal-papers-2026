module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2608_07794.SetAlgebra
/-!
# Algebraic Substitution and Gaussian Elimination for Set Inequality Systems

Formal substitution for set polynomials, the rearrangement, cancellation, and substitution lemmas
preserving smallest solutions, Gaussian elimination into parameter-only expressions, and the worked
two-variable four-parameter example system.

## Main declarations
- `Convex.substAssign`, `Convex.substCL`, `Convex.substMonomial`, `Convex.substPoly`,
  `Convex.evalPoly_substPoly_sameConvexHull`, `Convex.rearrangePoly`, `Convex.rearrangedRHS`,
  `Convex.rearrangePoly_subset_iff`, `Convex.cancelPoly`, `Convex.elimVarPoly`,
  `Convex.smallestSol_cancel`, `Convex.smallestSol_elimVar`, `Convex.smallestSol_subst`,
  `Convex.smallestSol_substAll`.
- `Convex.gaussianElim`, `Convex.smallestSol_eq_convexHull_evalPoly_gaussianElim`,
  `Convex.gaussianElimSystem`, `Convex.smallestSol_eq_convexHull_evalPoly_gaussianElimSystem`.
- `Convex.runningExampleSystem`, `Convex.evalPoly_substPoly_exampleOnePhi_sameConvexHull`,
  `Convex.evalPoly_substPoly_exampleTwoPhi_sameConvexHull`,
  `Convex.smallestSol_runningExampleSystem_zero`, `Convex.smallestSol_runningExampleSystem_one`.

## Source correspondence
Corresponds to `arxiv-system-algebra.tex` and
`arxiv-example.tex` (`arXiv:2608.07794v1`):
- `\label{subsubsec:algebraic-solution:prelim}`, `\label{lem:substitute-poly-property}`:
  `Convex.substAssign`, `Convex.substCL`, `Convex.substMonomial`, `Convex.substPoly`,
  `Convex.evalPoly_substPoly_sameConvexHull`
- `\label{lem:rearrangement}`, `\label{lem:substitute}`:
  `Convex.rearrangePoly`, `Convex.rearrangedRHS`, `Convex.rearrangePoly_subset_iff`,
  `Convex.cancelPoly`, `Convex.elimVarPoly`, `Convex.smallestSol_cancel`,
  `Convex.smallestSol_elimVar`, `Convex.smallestSol_subst`, `Convex.smallestSol_substAll`
- `\label{fig:gaussian-elim}`, `\label{thm:gaussian-elim}`: `Convex.gaussianElim`,
  `Convex.smallestSol_eq_convexHull_evalPoly_gaussianElim`, `Convex.gaussianElimSystem`,
  `Convex.smallestSol_eq_convexHull_evalPoly_gaussianElimSystem`
- `\label{eqn:running-example}`, `\label{eg:2}`: `Convex.runningExampleSystem`,
  `Convex.evalPoly_substPoly_exampleOnePhi_sameConvexHull`,
  `Convex.evalPoly_substPoly_exampleTwoPhi_sameConvexHull`,
  `Convex.smallestSol_runningExampleSystem_zero`, `Convex.smallestSol_runningExampleSystem_one`

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2608_07794
open Set _root_.Convex
open scoped Pointwise
namespace Convex
section ACInstances
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
private instance : Std.Associative (posGeomJoin (V := V)) :=
  ⟨fun A B C ↦ (posGeomJoin_assoc A B C).symm⟩
private instance : Std.Commutative (posGeomJoin (V := V)) := ⟨posGeomJoin_comm⟩
end ACInstances
/-! ### Functoriality of `liftVars` and Formal Substitution on `Option Ω_v'` -/
section LiftVarsComp
variable {Ω_p : Type*} [Fintype Ω_p]
@[simp] theorem FormalCL.liftVars_id {Ω_v : Type*} [Fintype Ω_v] (E : FormalCL Ω_v Ω_p) :
    E.liftVars id = E := by
  ext (v | p)
  · exact FormalCL.coeff_liftVars_inl_apply_of_injective Function.injective_id E v
  · simp
theorem FormalCL.liftVars_comp {Ω_v₁ Ω_v₂ Ω_v₃ : Type*} [Fintype Ω_v₁] [Fintype Ω_v₂]
    [Fintype Ω_v₃] {g : Ω_v₂ → Ω_v₃} {f : Ω_v₁ → Ω_v₂} (hg : Function.Injective g)
    (hf : Function.Injective f) (E : FormalCL Ω_v₁ Ω_p) :
    (E.liftVars f).liftVars g = E.liftVars (g ∘ f) := by
  ext (w | p)
  · by_cases hw : w ∈ Set.range g
    · rcases hw with ⟨u, rfl⟩; rw [FormalCL.coeff_liftVars_inl_apply_of_injective hg]
      by_cases hu : u ∈ Set.range f
      · rcases hu with ⟨v, rfl⟩; rw [FormalCL.coeff_liftVars_inl_apply_of_injective hf]
        exact (FormalCL.coeff_liftVars_inl_apply_of_injective (hg.comp hf) E v).symm
      · rw [FormalCL.coeff_liftVars_inl_of_notMem_range hu,
          FormalCL.coeff_liftVars_inl_of_notMem_range]
        rintro ⟨v, hv⟩; exact hu ⟨v, hg hv⟩
    · rw [FormalCL.coeff_liftVars_inl_of_notMem_range hw,
        FormalCL.coeff_liftVars_inl_of_notMem_range]
      rintro ⟨v, rfl⟩; exact hw ⟨f v, rfl⟩
  · simp
@[simp] theorem SetMonomial.liftVars_id {Ω_v : Type*} [Fintype Ω_v] (M : SetMonomial Ω_v Ω_p) :
    M.liftVars id = M := by ext E; simp
theorem SetMonomial.liftVars_comp {Ω_v₁ Ω_v₂ Ω_v₃ : Type*} [Fintype Ω_v₁] [Fintype Ω_v₂]
    [Fintype Ω_v₃] {g : Ω_v₂ → Ω_v₃} {f : Ω_v₁ → Ω_v₂} (hg : Function.Injective g)
    (hf : Function.Injective f) (M : SetMonomial Ω_v₁ Ω_p) :
    (M.liftVars f).liftVars g = M.liftVars (g ∘ f) := by
  ext E; simp only [SetMonomial.mem_supp_liftVars]
  exact ⟨fun ⟨_, ⟨E₀, hE₀, rfl⟩, hEq⟩ ↦
      ⟨E₀, hE₀, (FormalCL.liftVars_comp hg hf E₀).symm.trans hEq⟩,
    fun ⟨E₀, hE₀, hEq⟩ ↦
      ⟨E₀.liftVars f, ⟨E₀, hE₀, rfl⟩, (FormalCL.liftVars_comp hg hf E₀).trans hEq⟩⟩
@[simp] theorem SetPoly.liftVars_id {Ω_v : Type*} [Fintype Ω_v] (φ : SetPoly Ω_v Ω_p) :
    φ.liftVars id = φ := by ext M; simp
theorem SetPoly.liftVars_comp {Ω_v₁ Ω_v₂ Ω_v₃ : Type*} [Fintype Ω_v₁] [Fintype Ω_v₂]
    [Fintype Ω_v₃] {g : Ω_v₂ → Ω_v₃} {f : Ω_v₁ → Ω_v₂} (hg : Function.Injective g)
    (hf : Function.Injective f) (φ : SetPoly Ω_v₁ Ω_p) :
    (φ.liftVars f).liftVars g = φ.liftVars (g ∘ f) := by
  ext M; simp only [SetPoly.mem_mono_liftVars]
  exact ⟨fun ⟨_, ⟨M₀, hM₀, rfl⟩, hEq⟩ ↦
      ⟨M₀, hM₀, (SetMonomial.liftVars_comp hg hf M₀).symm.trans hEq⟩,
    fun ⟨M₀, hM₀, hEq⟩ ↦
      ⟨M₀.liftVars f, ⟨M₀, hM₀, rfl⟩, (SetMonomial.liftVars_comp hg hf M₀).trans hEq⟩⟩
end LiftVarsComp
section Substitution
variable {Ω_v' Ω_p : Type*} [Fintype Ω_v'] [Fintype Ω_p]
private lemma sum_option_sum_coeff (E : FormalCL (Option Ω_v') Ω_p) : E.coeff (.inl none) +
      ((∑ v : Ω_v', E.coeff (.inl (some v))) + ∑ p : Ω_p, E.coeff (.inr p)) = 1 := by
  have h1 := E.sum_coeff; rw [Fintype.sum_sum_type, Fintype.sum_option] at h1; linarith
/-- Normalized projection of `E : FormalCL (Option Ω_v') Ω_p` with `E.coeff (.inl none) < 1` onto
`(Ω_v', Ω_p)`. -/
noncomputable def FormalCL.dropNone (E : FormalCL (Option Ω_v') Ω_p)
    (h : E.coeff (.inl none) < 1) : FormalCL Ω_v' Ω_p where
  coeff | .inl v => E.coeff (.inl (some v)) / (1 - E.coeff (.inl none))
        | .inr p => E.coeff (.inr p) / (1 - E.coeff (.inl none))
  coeff_nonneg | .inl v => div_nonneg (E.coeff_nonneg (.inl (some v))) (sub_pos.mpr h).le
               | .inr p => div_nonneg (E.coeff_nonneg (.inr p)) (sub_pos.mpr h).le
  sum_coeff := by
    have h1ρ : 0 < 1 - E.coeff (.inl none) := sub_pos.mpr h; rw [Fintype.sum_sum_type]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    rw [show (∑ v : Ω_v', E.coeff (.inl (some v))) + ∑ p : Ω_p, E.coeff (.inr p) =
      1 - E.coeff (.inl none) by linarith [sum_option_sum_coeff E], mul_inv_cancel₀ h1ρ.ne']
@[simp, grind =] theorem FormalCL.coeff_dropNone_inl (E : FormalCL (Option Ω_v') Ω_p)
    (h : E.coeff (.inl none) < 1) (v : Ω_v') :
    (E.dropNone h).coeff (.inl v) = E.coeff (.inl (some v)) / (1 - E.coeff (.inl none)) := by rfl
@[simp, grind =] theorem FormalCL.coeff_dropNone_inr (E : FormalCL (Option Ω_v') Ω_p)
    (h : E.coeff (.inl none) < 1) (p : Ω_p) :
    (E.dropNone h).coeff (.inr p) = E.coeff (.inr p) / (1 - E.coeff (.inl none)) := by rfl
theorem FormalCL.eq_ofVar_none_of_coeff_eq_one {E : FormalCL (Option Ω_v') Ω_p}
    (h : E.coeff (.inl none) = 1) : E = FormalCL.ofVar none := by
  have hsum : (∑ v : Ω_v', E.coeff (.inl (some v))) + ∑ p : Ω_p, E.coeff (.inr p) = 0 := by
    linarith [sum_option_sum_coeff E]
  have hnn_v := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ E.coeff_nonneg (.inl (some v))
  have hnn_p := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ E.coeff_nonneg (.inr p)
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ E.coeff_nonneg (.inl (some v))).mp
    (by linarith)
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ E.coeff_nonneg (.inr p)).mp (by linarith)
  ext ((_ | v) | p)
  · simp [h]
  · simp [hv0 v (Finset.mem_univ v), FormalCL.coeff_ofVar_inl_of_ne (Option.some_ne_none v)]
  · simp [hp0 p (Finset.mem_univ p)]
theorem FormalCL.eq_convexComb_dropNone (E : FormalCL (Option Ω_v') Ω_p)
    (h : E.coeff (.inl none) < 1) :
    E = FormalCL.convexComb (E.coeff (.inl none)) (E.coeff_nonneg (.inl none)) h.le
      (FormalCL.ofVar none) ((E.dropNone h).liftVars some) := by
  have h1ρ : 1 - E.coeff (.inl none) ≠ 0 := (sub_pos.mpr h).ne'; ext ((_ | v) | p)
  · simp [FormalCL.coeff_liftVars_inl_of_notMem_range
      (by simp : (none : Option Ω_v') ∉ Set.range (some : Ω_v' → Option Ω_v'))]
  · simp [FormalCL.coeff_ofVar_inl_of_ne (Option.some_ne_none v),
      FormalCL.coeff_liftVars_inl_apply_of_injective (Option.some_injective Ω_v'),
      mul_div_cancel₀ _ h1ρ]
  · simp [mul_div_cancel₀ _ h1ρ]
theorem FormalCL.eq_liftVars_some_dropNone {E : FormalCL (Option Ω_v') Ω_p}
    (h0 : E.coeff (.inl none) = 0) : E = ((E.dropNone (h0 ▸ zero_lt_one)).liftVars some) := by
  ext ((_ | v) | p)
  · simp [h0, FormalCL.coeff_liftVars_inl_of_notMem_range
      (by simp : (none : Option Ω_v') ∉ Set.range (some : Ω_v' → Option Ω_v'))]
  · simp [FormalCL.coeff_liftVars_inl_apply_of_injective (Option.some_injective Ω_v'), h0]
  · simp [h0]
theorem FormalCL.disjoint_ofVar_none_dropNone (E : FormalCL (Option Ω_v') Ω_p)
    (h : E.coeff (.inl none) < 1) (ω : Option Ω_v' ⊕ Ω_p) :
    (FormalCL.ofVar (none : Option Ω_v') : FormalCL (Option Ω_v') Ω_p).coeff ω = 0 ∨
      ((E.dropNone h).liftVars some).coeff ω = 0 := by
  rcases ω with ((_ | v) | p)
  · exact .inr (FormalCL.coeff_liftVars_inl_of_notMem_range (by simp) _)
  · exact .inl (FormalCL.coeff_ofVar_inl_of_ne (Option.some_ne_none v))
  · exact .inl (FormalCL.coeff_ofVar_inr none p)
/-- Updated convex assignment `(X, P)⟦none ← φ_X⟧`. -/
noncomputable def substAssign {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) (φ_X : SetPoly Ω_v' Ω_p) :
    Option Ω_v' → ConvexSubset V
  | none => ConvexSubset.ofHull (evalPoly φ_X (fun v ↦ (X (some v) : Set V)) P)
  | some v => X (some v)
theorem substAssign_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) (φ_X : SetPoly Ω_v' Ω_p)
    (w : Option Ω_v') : substAssign X P φ_X w = match w with
      | none => ConvexSubset.ofHull (evalPoly φ_X (fun v ↦ (X (some v) : Set V)) P)
      | some v => X (some v) := by cases w <;> rfl
@[simp, grind =] theorem substAssign_none {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) (φ_X : SetPoly Ω_v' Ω_p) :
    substAssign X P φ_X none =
      ConvexSubset.ofHull (evalPoly φ_X (fun v ↦ (X (some v) : Set V)) P) := by rfl
@[simp, grind =] theorem substAssign_some {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) (φ_X : SetPoly Ω_v' Ω_p) (v : Ω_v') :
    substAssign X P φ_X (some v) = X (some v) := by rfl
/-- Single-factor substitution `E⟦none ← F⟧` in `FormalCL Ω_v' Ω_p`. -/
noncomputable def substCLFactor (E : FormalCL (Option Ω_v') Ω_p) (F : FormalCL Ω_v' Ω_p) :
    FormalCL Ω_v' Ω_p := by
  classical exact if h : E.coeff (.inl none) < 1 then
    FormalCL.convexComb (E.coeff (.inl none)) (E.coeff_nonneg (.inl none)) h.le F (E.dropNone h)
  else F
theorem substCLFactor_of_lt_one {E : FormalCL (Option Ω_v') Ω_p}
    (h : E.coeff (.inl none) < 1) (F : FormalCL Ω_v' Ω_p) :
    substCLFactor E F = FormalCL.convexComb (E.coeff (.inl none))
      (E.coeff_nonneg (.inl none)) h.le F (E.dropNone h) := by unfold substCLFactor; simp [h]
theorem substCLFactor_of_eq_one {E : FormalCL (Option Ω_v') Ω_p}
    (h : E.coeff (.inl none) = 1) (F : FormalCL Ω_v' Ω_p) :
    substCLFactor E F = F := by unfold substCLFactor; simp [h]
/-- Formal substitution `E⟦none ← φ_X⟧` of `φ_X` for variable `none` in `E`. -/
noncomputable def substCL (E : FormalCL (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p) :
    SetPoly Ω_v' Ω_p := by
  classical exact if h0 : E.coeff (.inl none) = 0 then SetPoly.ofCL (E.dropNone (h0 ▸ zero_lt_one))
  else if E.coeff (.inl none) = 1 then φ_X
  else SetPoly.finsetCplus φ_X.mono (fun N ↦ SetPoly.ofMonomial
    (SetMonomial.finsetMul N.supp N.supp_nonempty (fun F ↦ SetMonomial.single (substCLFactor E F))))
theorem substCL_of_coeff_eq_zero {E : FormalCL (Option Ω_v') Ω_p}
    (h0 : E.coeff (.inl none) = 0) (φ_X : SetPoly Ω_v' Ω_p) :
    substCL E φ_X = SetPoly.ofCL (E.dropNone (h0 ▸ zero_lt_one)) := by unfold substCL; simp [h0]
theorem substCL_of_coeff_eq_one {E : FormalCL (Option Ω_v') Ω_p}
    (h1 : E.coeff (.inl none) = 1) (φ_X : SetPoly Ω_v' Ω_p) :
    substCL E φ_X = φ_X := by unfold substCL; simp [h1]
theorem substCL_of_pos_of_lt_one {E : FormalCL (Option Ω_v') Ω_p}
    (h0 : 0 < E.coeff (.inl none)) (h1 : E.coeff (.inl none) < 1) (φ_X : SetPoly Ω_v' Ω_p) :
    substCL E φ_X = SetPoly.finsetCplus φ_X.mono (fun N ↦ SetPoly.ofMonomial
      (SetMonomial.finsetMul N.supp N.supp_nonempty
        (fun F ↦ SetMonomial.single (substCLFactor E F)))) := by
  unfold substCL; simp [h0.ne', h1.ne]
private lemma evalMonomial_finsetMul_single_sameConvexHull {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] {s : Finset ι} (hs : s.Nonempty) (g : ι → FormalCL Ω_v' Ω_p)
    (X' : Ω_v' → Set V) (P : Ω_p → Set V) :
    SameConvexHull (evalMonomial (SetMonomial.finsetMul s hs (fun i ↦ SetMonomial.single (g i)))
      X' P) (finsetPosGeomJoin s (fun i ↦ evalCL (g i) X' P)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton _ => simp
  | cons i s hi hs ih =>
    have hmul : SetMonomial.finsetMul (s.cons i hi) (Finset.cons_nonempty hi)
        (fun j ↦ SetMonomial.single (g j)) =
        (SetMonomial.single (g i)).mul
          (SetMonomial.finsetMul s hs (fun j ↦ SetMonomial.single (g j))) := by ext F; simp
    rw [hmul, Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi]
    exact (evalMonomial_mul_sameConvexHull _ _ X' P).trans
      (by simpa using (SameConvexHull.refl (evalCL (g i) X' P)).posGeomJoin ih)
/-- Evaluation of `E` under `substAssign X P φ_X` is convex-hull equivalent to evaluating
`substCL E φ_X` under `X ∘ some`. -/
theorem evalCL_substAssign_sameConvexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : FormalCL (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p)
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) :
    SameConvexHull (evalCL E (fun w ↦ (substAssign X P φ_X w : Set V)) P)
      (evalPoly (substCL E φ_X) (fun v ↦ (X (some v) : Set V)) P) := by
  set ρ := E.coeff (.inl none); set X' : Ω_v' → Set V := fun v ↦ (X (some v) : Set V)
  rcases (E.coeff_nonneg (.inl none)).eq_or_lt with h0 | h0
  · rw [substCL_of_coeff_eq_zero h0.symm, evalPoly_ofCL]
    conv_lhs => rw [E.eq_liftVars_some_dropNone h0.symm]
    rw [evalCL_liftVars (Option.some_injective Ω_v')]; exact SameConvexHull.refl _
  · rcases (E.coeff_le_one (.inl none)).eq_or_lt with h1 | h1
    · rw [substCL_of_coeff_eq_one h1, E.eq_ofVar_none_of_coeff_eq_one h1, evalCL_ofVar,
        substAssign_none, ConvexSubset.coe_ofHull]
      exact sameConvexHull_convexHull_left _
    · have hdecomp : evalCL E (fun w ↦ (substAssign X P φ_X w : Set V)) P =
          ρ • convexHull ℝ (evalPoly φ_X X' P) + (1 - ρ) • evalCL (E.dropNone h1) X' P := by
        conv_lhs => rw [E.eq_convexComb_dropNone h1]
        rw [evalCL_convexComb_of_disjoint h0 h1 (E.disjoint_ofVar_none_dropNone h1),
          evalCL_ofVar, substAssign_none, ConvexSubset.coe_ofHull,
          evalCL_liftVars (Option.some_injective Ω_v')]
        rfl
      rw [hdecomp, substCL_of_pos_of_lt_one h0 h1, evalPoly_finsetCplus]
      refine ((sameConvexHull_convexHull_left (evalPoly φ_X X' P)).smul ρ |>.add
        (.refl _)).trans ?_
      rw [evalPoly_def, smul_set_biUnion]
      have hdist : (⋃ M ∈ φ_X.mono, ρ • evalMonomial M X' P) +
            (1 - ρ) • evalCL (E.dropNone h1) X' P =
          ⋃ M ∈ φ_X.mono, (ρ • evalMonomial M X' P + (1 - ρ) • evalCL (E.dropNone h1) X' P) := by
        ext z; simp only [Set.mem_add, mem_iUnion, exists_prop]; grind
      rw [hdist]
      refine SameConvexHull.biUnion fun N _ ↦ ?_
      rw [evalPoly_ofMonomial, evalMonomial_def, smul_finsetPosGeomJoin]
      refine (finsetPosGeomJoin_add_sameConvexHull N.supp _ _).trans ?_
      refine (SameConvexHull.finsetPosGeomJoin fun F _ ↦ ?_).trans
        (evalMonomial_finsetMul_single_sameConvexHull N.supp_nonempty _ X' P).symm
      rw [substCLFactor_of_lt_one h1 F]
      exact (evalCL_convexComb_sameConvexHull h0 h1 F (E.dropNone h1) X' P).symm
/-- Formal substitution `M⟦none ← φ_X⟧` of `φ_X` for variable `none` in a monomial `M`. -/
noncomputable def substMonomial (M : SetMonomial (Option Ω_v') Ω_p)
    (φ_X : SetPoly Ω_v' Ω_p) : SetPoly Ω_v' Ω_p := by
  classical
  let D := M.supp.filter (fun E ↦ 0 < E.coeff (.inl none))
  let R := M.supp.filter (fun E ↦ E.coeff (.inl none) = 0)
  exact if hD : D.Nonempty then
    SetPoly.finsetCplus (Finset.univ : Finset (∀ E : D, φ_X.mono)) (fun Nvec ↦
      SetPoly.ofMonomial ⟨R.attach.image (fun E ↦ E.1.dropNone (by
          linarith [(Finset.mem_filter.mp E.2).2])) ∪
        D.attach.biUnion (fun E ↦ (Nvec E).1.supp.image (fun F ↦ substCLFactor E.1 F)), by
        rcases hD with ⟨E₀, hE₀⟩; rcases (Nvec ⟨E₀, hE₀⟩).1.supp_nonempty with ⟨F₀, hF₀⟩
        exact ⟨substCLFactor E₀ F₀, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨E₀, hE₀⟩, Finset.mem_attach _ _,
            Finset.mem_image_of_mem _ hF₀⟩)⟩⟩)
  else
    SetPoly.ofMonomial ⟨M.supp.attach.image (fun E ↦ E.1.dropNone (by
        have hle := E.1.coeff_nonneg (.inl none)
        have hnot : ¬ 0 < E.1.coeff (.inl none) := fun hp ↦
          hD ⟨E.1, Finset.mem_filter.mpr ⟨E.2, hp⟩⟩
        linarith)), M.supp_nonempty.attach.image _⟩
private lemma finsetPosGeomJoin_image_sameConvexHull {V α β : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq β] (s : Finset α) (f : α → β) (A : β → Set V) :
    SameConvexHull (finsetPosGeomJoin (s.image f) A) (finsetPosGeomJoin s (A ∘ f)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton _ => simp
    | cons a s ha hs ih =>
      rw [Finset.cons_eq_insert, Finset.image_insert,
        finsetPosGeomJoin_insert_of_notMem hs ha, ← Finset.singleton_union]
      exact (finsetPosGeomJoin_union_sameConvexHull (Finset.singleton_nonempty _)
        (hs.image f) A).trans (by simpa using (SameConvexHull.refl (A (f a))).posGeomJoin ih)
private lemma finsetPosGeomJoin_biUnion_finset_sameConvexHull {V α β : Type*} [AddCommGroup V]
    [Module ℝ V] [DecidableEq β] {s : Finset α} (hs : s.Nonempty) (t : α → Finset β)
    (ht : ∀ a ∈ s, (t a).Nonempty) (A : β → Set V) :
    SameConvexHull (finsetPosGeomJoin (s.biUnion t) A)
      (finsetPosGeomJoin s (fun a ↦ finsetPosGeomJoin (t a) A)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton _ => simp
  | cons a s ha hs ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, finsetPosGeomJoin_insert_of_notMem hs ha]
    have hts : (s.biUnion t).Nonempty := by
      rcases hs with ⟨b, hb⟩; rcases ht b (Finset.mem_cons_of_mem hb) with ⟨x, hx⟩
      exact ⟨x, Finset.mem_biUnion.mpr ⟨b, hb, hx⟩⟩
    exact (finsetPosGeomJoin_union_sameConvexHull (ht a (Finset.mem_cons_self a s)) hts A).trans
      ((SameConvexHull.refl _).posGeomJoin (ih fun b hb ↦ ht b (Finset.mem_cons_of_mem hb)))
private lemma finsetPosGeomJoin_dropNone_attach_same {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq (FormalCL Ω_v' Ω_p)] (S : Finset (FormalCL (Option Ω_v') Ω_p))
    (h0 : ∀ E ∈ S, E.coeff (.inl none) = 0) (hS : ∀ E : S, E.1.coeff (.inl none) < 1)
    (Y : Option Ω_v' → Set V) (P : Ω_p → Set V) :
    SameConvexHull (finsetPosGeomJoin (S.attach.image fun E ↦ E.1.dropNone (hS E))
      (fun G ↦ evalCL G (fun v ↦ Y (some v)) P))
      (finsetPosGeomJoin S (fun E ↦ evalCL E Y P)) := by
  refine (finsetPosGeomJoin_image_sameConvexHull S.attach _ _).trans ?_
  have hmap : S.attach.map (Function.Embedding.subtype _) = S := by ext x; simp
  conv_rhs => rw [← hmap, finsetPosGeomJoin_map]
  refine SameConvexHull.finsetPosGeomJoin fun E _ ↦ ?_
  simp only [Function.comp_apply, Function.Embedding.coe_subtype]
  conv_rhs => rw [E.1.eq_liftVars_some_dropNone (h0 E.1 E.2)]
  rw [evalCL_liftVars (Option.some_injective Ω_v')]; exact SameConvexHull.refl _
/-- Evaluation of `M` under `substAssign X P φ_X` is convex-hull equivalent to evaluating
`substMonomial M φ_X` under `X ∘ some`. -/
theorem evalMonomial_substAssign_sameConvexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : SetMonomial (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p)
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) :
    SameConvexHull (evalMonomial M (fun w ↦ (substAssign X P φ_X w : Set V)) P)
      (evalPoly (substMonomial M φ_X) (fun v ↦ (X (some v) : Set V)) P) := by
  classical
  set X' : Ω_v' → Set V := fun v ↦ (X (some v) : Set V)
  set Y : Option Ω_v' → Set V := fun w ↦ (substAssign X P φ_X w : Set V)
  let D := M.supp.filter (fun E ↦ 0 < E.coeff (.inl none))
  let R := M.supp.filter (fun E ↦ E.coeff (.inl none) = 0)
  by_cases hD : D.Nonempty
  · have hsupp_part : M.supp = R ∪ D := by
      ext E; simp only [R, D, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hM ↦ (E.coeff_nonneg (.inl none)).eq_or_lt.imp
          (fun h0 ↦ ⟨hM, h0.symm⟩) (fun hp ↦ ⟨hM, hp⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisjRD : Disjoint R D := Finset.disjoint_left.mpr fun E hR hDp ↦ by
      linarith [(Finset.mem_filter.mp hR).2, (Finset.mem_filter.mp hDp).2]
    have hE_eq : ∀ E ∈ D, SameConvexHull (evalCL E Y P)
        (⋃ N ∈ φ_X.mono, finsetPosGeomJoin N.supp (fun F ↦ evalCL (substCLFactor E F) X' P)) := by
      intro E hE; have hp : 0 < E.coeff (.inl none) := (Finset.mem_filter.mp hE).2
      refine (evalCL_substAssign_sameConvexHull E φ_X X P).trans ?_
      rcases (E.coeff_le_one (.inl none)).eq_or_lt with h1 | h1
      · rw [substCL_of_coeff_eq_one h1, evalPoly_def]; refine SameConvexHull.biUnion fun N _ ↦ ?_
        rw [evalMonomial_def, finsetPosGeomJoin_congr
          (B := fun F ↦ evalCL (substCLFactor E F) X' P)
          (fun F _ ↦ by rw [substCLFactor_of_eq_one h1])]
      · rw [substCL_of_pos_of_lt_one hp h1, evalPoly_finsetCplus]
        refine SameConvexHull.biUnion fun N _ ↦ ?_; rw [evalPoly_ofMonomial]
        exact evalMonomial_finsetMul_single_sameConvexHull N.supp_nonempty _ X' P
    have hD_join : SameConvexHull (finsetPosGeomJoin D (fun E ↦ evalCL E Y P))
        (⋃ Nvec : ∀ E : D, φ_X.mono, finsetPosGeomJoin D.attach (fun E ↦
          finsetPosGeomJoin (Nvec E).1.supp (fun F ↦ evalCL (substCLFactor E.1 F) X' P))) := by
      refine (SameConvexHull.finsetPosGeomJoin hE_eq).trans ?_; rw [finsetPosGeomJoin_biUnion]
    have hD_term : ∀ Nvec : ∀ E : D, φ_X.mono, SameConvexHull
        (finsetPosGeomJoin (D.attach.biUnion (fun E ↦
          (Nvec E).1.supp.image (fun F ↦ substCLFactor E.1 F))) (fun G ↦ evalCL G X' P))
        (finsetPosGeomJoin D.attach (fun E ↦
          finsetPosGeomJoin (Nvec E).1.supp (fun F ↦ evalCL (substCLFactor E.1 F) X' P))) :=
      fun Nvec ↦ (finsetPosGeomJoin_biUnion_finset_sameConvexHull hD.attach _
        (fun E _ ↦ (Nvec E).1.supp_nonempty.image _) _).trans
        (SameConvexHull.finsetPosGeomJoin fun E _ ↦
          finsetPosGeomJoin_image_sameConvexHull (Nvec E).1.supp _ _)
    have hsubst_eq : substMonomial M φ_X =
        SetPoly.finsetCplus (Finset.univ : Finset (∀ E : D, φ_X.mono)) (fun Nvec ↦
          SetPoly.ofMonomial ⟨R.attach.image (fun E ↦ E.1.dropNone (by
              linarith [(Finset.mem_filter.mp E.2).2])) ∪
            D.attach.biUnion (fun E ↦ (Nvec E).1.supp.image (fun F ↦ substCLFactor E.1 F)), by
            rcases hD with ⟨E₀, hE₀⟩; rcases (Nvec ⟨E₀, hE₀⟩).1.supp_nonempty with ⟨F₀, hF₀⟩
            exact ⟨substCLFactor E₀ F₀, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨E₀, hE₀⟩, Finset.mem_attach _ _,
                Finset.mem_image_of_mem _ hF₀⟩)⟩⟩) := by unfold substMonomial; simp [D, R, hD]
    rw [hsubst_eq, evalPoly_finsetCplus]
    conv_lhs => rw [evalMonomial_def, hsupp_part]
    rcases R.eq_empty_or_nonempty with hR_emp | hR
    · conv_lhs => rw [hR_emp, Finset.empty_union]
      refine hD_join.trans ?_
      rw [show (⋃ Nvec : ∀ E : D, φ_X.mono, finsetPosGeomJoin D.attach (fun E ↦
            finsetPosGeomJoin (Nvec E).1.supp (fun F ↦ evalCL (substCLFactor E.1 F) X' P))) =
          ⋃ Nvec ∈ (Finset.univ : Finset (∀ E : D, φ_X.mono)), finsetPosGeomJoin D.attach (fun E ↦
            finsetPosGeomJoin (Nvec E).1.supp (fun F ↦ evalCL (substCLFactor E.1 F) X' P)) by simp]
      refine SameConvexHull.biUnion fun Nvec _ ↦ ?_
      rw [evalPoly_ofMonomial, evalMonomial_def]; dsimp only
      have hemp_img : R.attach.image (fun E ↦ E.1.dropNone (by
          linarith [(Finset.mem_filter.mp E.2).2])) = ∅ := by simp [hR_emp]
      rw [hemp_img, Finset.empty_union]; exact (hD_term Nvec).symm
    · conv_lhs => rw [finsetPosGeomJoin_union_disjoint hR hD hdisjRD]
      have hR_eq := finsetPosGeomJoin_dropNone_attach_same R
        (fun _ hE ↦ (Finset.mem_filter.mp hE).2)
        (fun E ↦ by linarith [(Finset.mem_filter.mp E.2).2]) Y P
      refine ((SameConvexHull.refl _).posGeomJoin hD_join).trans ?_
      have hdist : posGeomJoin (finsetPosGeomJoin R (fun E ↦ evalCL E Y P))
            (⋃ Nvec : ∀ E : D, φ_X.mono, finsetPosGeomJoin D.attach (fun E ↦
              finsetPosGeomJoin (Nvec E).1.supp (fun F ↦ evalCL (substCLFactor E.1 F) X' P))) =
          ⋃ Nvec ∈ (Finset.univ : Finset (∀ E : D, φ_X.mono)),
            posGeomJoin (finsetPosGeomJoin R (fun E ↦ evalCL E Y P))
              (finsetPosGeomJoin D.attach (fun E ↦ finsetPosGeomJoin (Nvec E).1.supp
                (fun F ↦ evalCL (substCLFactor E.1 F) X' P))) := by
        simpa using posGeomJoin_biUnion_right (finsetPosGeomJoin R (fun E ↦ evalCL E Y P))
          (Finset.univ : Finset (∀ E : D, φ_X.mono)) _
      rw [hdist]; refine SameConvexHull.biUnion fun Nvec _ ↦ ?_
      rw [evalPoly_ofMonomial, evalMonomial_def]
      have hne_r : (D.attach.biUnion (fun E ↦
          (Nvec E).1.supp.image (fun F ↦ substCLFactor E.1 F))).Nonempty := by
        rcases hD with ⟨E₀, hE₀⟩; rcases (Nvec ⟨E₀, hE₀⟩).1.supp_nonempty with ⟨F₀, hF₀⟩
        exact ⟨substCLFactor E₀ F₀, Finset.mem_biUnion.mpr ⟨⟨E₀, hE₀⟩, Finset.mem_attach _ _,
          Finset.mem_image_of_mem _ hF₀⟩⟩
      exact (hR_eq.symm.posGeomJoin (hD_term Nvec).symm).trans
        (finsetPosGeomJoin_union_sameConvexHull (hR.attach.image _) hne_r _).symm
  · have hsubst_eq : substMonomial M φ_X =
        SetPoly.ofMonomial ⟨M.supp.attach.image (fun E ↦ E.1.dropNone (by
            have hle := E.1.coeff_nonneg (.inl none)
            have hnot : ¬ 0 < E.1.coeff (.inl none) := fun hp ↦
              hD ⟨E.1, Finset.mem_filter.mpr ⟨E.2, hp⟩⟩
            linarith)), M.supp_nonempty.attach.image _⟩ := by unfold substMonomial; simp [D, hD]
    rw [hsubst_eq, evalPoly_ofMonomial, evalMonomial_def, evalMonomial_def]
    exact (finsetPosGeomJoin_dropNone_attach_same M.supp
      (fun E hE ↦ le_antisymm (not_lt.mp fun hp ↦ hD ⟨E, Finset.mem_filter.mpr ⟨hE, hp⟩⟩)
        (E.coeff_nonneg (.inl none))) _ Y P).symm
/-- Formal substitution `φ⟦none ← φ_X⟧` of `φ_X` for variable `none` in a set polynomial `φ`. -/
noncomputable def substPoly (φ : SetPoly (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p) :
    SetPoly Ω_v' Ω_p := SetPoly.finsetCplus φ.mono (fun M ↦ substMonomial M φ_X)
theorem substPoly_def (φ : SetPoly (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p) :
    substPoly φ φ_X = SetPoly.finsetCplus φ.mono (fun M ↦ substMonomial M φ_X) := by rfl
/-- Evaluating `φ` under `(X, P)⟦none ← φ_X⟧` is convex-hull equivalent to evaluating
`substPoly φ φ_X` under `X ∘ some`. -/
theorem evalPoly_substPoly_sameConvexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : SetPoly (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p)
    (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) :
    SameConvexHull (evalPoly φ (fun w ↦ (substAssign X P φ_X w : Set V)) P)
      (evalPoly (substPoly φ φ_X) (fun v ↦ (X (some v) : Set V)) P) := by
  rw [evalPoly_def, substPoly_def, evalPoly_finsetCplus]
  exact SameConvexHull.biUnion fun M _ ↦ evalMonomial_substAssign_sameConvexHull M φ_X X P
end Substitution

/-! ### Rearrangement, Cancellation, and Substitution Lemmas -/

section EliminationLemmas
variable {Ω_v' Ω_p : Type*} [Fintype Ω_v'] [Fintype Ω_p]
/-- Constructive rearrangement decomposing `φ : SetPoly (Option Ω_v') Ω_p` into `(φ', Ms)` over
`(Ω_v', Ω_p)` isolating occurrences of `none`. -/
noncomputable def rearrangePoly (φ : SetPoly (Option Ω_v') Ω_p) :
    SetPoly Ω_v' Ω_p × Finset (SetMonomial Ω_v' Ω_p) := by
  classical
  let indep := φ.mono.filter (fun N ↦ ∀ E ∈ N.supp, E.coeff (.inl none) = 0)
  let dep := φ.mono.filter (fun N ↦ (∃ E ∈ N.supp, 0 < E.coeff (.inl none)) ∧
    (∃ E ∈ N.supp, E.coeff (.inl none) < 1))
  exact (SetPoly.finsetCplus indep.attach (fun N ↦ SetPoly.ofMonomial
    ⟨N.1.supp.attach.image (fun E ↦ E.1.dropNone (by
        linarith [(Finset.mem_filter.mp N.2).2 E.1 E.2])),
      N.1.supp_nonempty.attach.image _⟩),
    dep.attach.image (fun N ↦
      let rem : Finset (FormalCL (Option Ω_v') Ω_p) :=
        N.1.supp.filter (fun E ↦ E.coeff (.inl none) < 1)
      have hrem : rem.Nonempty := by
        obtain ⟨E, hE, hlt⟩ := (Finset.mem_filter.mp N.2).2.2
        exact ⟨E, Finset.mem_filter.mpr ⟨hE, hlt⟩⟩
      ⟨rem.attach.image (fun E ↦ E.1.dropNone (Finset.mem_filter.mp E.2).2),
        hrem.attach.image _⟩))
/-- The structured right-hand side `φ' ⊕ bigoplus_{M ∈ Ms} (none ⋆ M)` in
`SetPoly (Option Ω_v') Ω_p`. -/
noncomputable def rearrangedRHS (φ' : SetPoly Ω_v' Ω_p)
    (Ms : Finset (SetMonomial Ω_v' Ω_p)) : SetPoly (Option Ω_v') Ω_p :=
  (φ'.liftVars some).cplus (SetPoly.finsetCplus Ms (fun M ↦
    SetPoly.ofMonomial ((SetMonomial.single (FormalCL.ofVar none)).mul (M.liftVars some))))
private lemma evalPoly_rearrangedRHS {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ' : SetPoly Ω_v' Ω_p) (Ms : Finset (SetMonomial Ω_v' Ω_p))
    (X : Option Ω_v' → Set V) (P : Ω_p → Set V) :
    evalPoly (rearrangedRHS φ' Ms) X P = evalPoly φ' (X ∘ some) P ∪
      ⋃ M ∈ Ms, posGeomJoin (X none) (evalMonomial M (X ∘ some) P) := by
  rw [rearrangedRHS, evalPoly_cplus, evalPoly_liftVars (Option.some_injective Ω_v'),
    evalPoly_finsetCplus]
  congr 1; refine iUnion₂_congr fun M _ ↦ ?_
  have hdisj : Disjoint (SetMonomial.single (FormalCL.ofVar (none : Option Ω_v')) :
      SetMonomial (Option Ω_v') Ω_p).supp (M.liftVars some).supp := by
    rw [SetMonomial.supp_single, Finset.disjoint_singleton_left]; intro hmem
    rcases SetMonomial.mem_supp_liftVars.mp hmem with ⟨E', _, hEq⟩
    have h1 : (E'.liftVars some).coeff (.inl none) = 1 := by rw [hEq]; simp
    have h0 := FormalCL.coeff_liftVars_inl_of_notMem_range
      (by simp : (none : Option Ω_v') ∉ Set.range (some : Ω_v' → Option Ω_v')) E'
    linarith
  rw [evalPoly_ofMonomial, evalMonomial_mul_disjoint hdisj, evalMonomial_single, evalCL_ofVar,
    evalMonomial_liftVars (Option.some_injective Ω_v')]
private lemma pullout_finset_with_B {V α : Type*} [AddCommGroup V] [Module ℝ V]
    {X₀ : Set V} (hX₀ : Convex ℝ X₀) {T : Finset α} (hT : T.Nonempty)
    {ρ : α → ℝ} {g : α → Set V} (hρ : ∀ a ∈ T, 0 < ρ a ∧ ρ a < 1) (B : Set V) :
    posGeomJoin (finsetPosGeomJoin T (fun a ↦ ρ a • X₀ + (1 - ρ a) • g a)) B ⊆ X₀ ↔
      posGeomJoin X₀ (posGeomJoin (finsetPosGeomJoin T g) B) ⊆ X₀ := by
  classical
  revert hρ B; induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro hρ B; obtain ⟨h0, h1⟩ := hρ a (Finset.mem_singleton_self a)
    simp only [finsetPosGeomJoin_singleton]
    rw [subset_smul_add_posGeomJoin_iff hX₀ h0 h1, ← posGeomJoin_assoc]
  | cons a T haT hT ih =>
    intro hρ B; obtain ⟨h0, h1⟩ := hρ a (Finset.mem_cons_self a T)
    rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hT haT,
      finsetPosGeomJoin_insert_of_notMem hT haT, ← posGeomJoin_assoc,
      subset_smul_add_posGeomJoin_iff hX₀ h0 h1,
      show posGeomJoin (posGeomJoin X₀ (g a))
          (posGeomJoin (finsetPosGeomJoin T (fun b ↦ ρ b • X₀ + (1 - ρ b) • g b)) B) =
        posGeomJoin (finsetPosGeomJoin T (fun b ↦ ρ b • X₀ + (1 - ρ b) • g b))
          (posGeomJoin X₀ (posGeomJoin (g a) B)) by ac_rfl,
      ih (fun b hb ↦ hρ b (Finset.mem_cons_of_mem hb)),
      show posGeomJoin X₀ (posGeomJoin (finsetPosGeomJoin T g)
          (posGeomJoin X₀ (posGeomJoin (g a) B))) =
        posGeomJoin (posGeomJoin X₀ X₀) (posGeomJoin (posGeomJoin (g a)
          (finsetPosGeomJoin T g)) B) by ac_rfl,
      posGeomJoin_self_of_convex hX₀]
private lemma pullout_finset_no_B {V α : Type*} [AddCommGroup V] [Module ℝ V]
    {X₀ : Set V} (hX₀ : Convex ℝ X₀) {T : Finset α} (hT : T.Nonempty)
    {ρ : α → ℝ} {g : α → Set V} (hρ : ∀ a ∈ T, 0 < ρ a ∧ ρ a < 1) :
    finsetPosGeomJoin T (fun a ↦ ρ a • X₀ + (1 - ρ a) • g a) ⊆ X₀ ↔
      posGeomJoin X₀ (finsetPosGeomJoin T g) ⊆ X₀ := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨h0, h1⟩ := hρ a (Finset.mem_singleton_self a); simp only [finsetPosGeomJoin_singleton]
    exact subset_smul_add_iff_posGeomJoin hX₀ h0 h1
  | cons a T haT hT _ =>
    obtain ⟨h0, h1⟩ := hρ a (Finset.mem_cons_self a T)
    rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hT haT,
      finsetPosGeomJoin_insert_of_notMem hT haT, subset_smul_add_posGeomJoin_iff hX₀ h0 h1,
      show posGeomJoin (posGeomJoin X₀ (g a))
          (finsetPosGeomJoin T (fun b ↦ ρ b • X₀ + (1 - ρ b) • g b)) =
        posGeomJoin (finsetPosGeomJoin T (fun b ↦ ρ b • X₀ + (1 - ρ b) • g b))
          (posGeomJoin X₀ (g a)) by ac_rfl,
      pullout_finset_with_B hX₀ hT (fun b hb ↦ hρ b (Finset.mem_cons_of_mem hb)),
      show posGeomJoin X₀ (posGeomJoin (finsetPosGeomJoin T g) (posGeomJoin X₀ (g a))) =
        posGeomJoin (posGeomJoin X₀ X₀) (posGeomJoin (g a) (finsetPosGeomJoin T g)) by ac_rfl,
      posGeomJoin_self_of_convex hX₀]
/-- Rearrangement Lemma: containment `X none ≥ φ` is equivalent under every assignment `(X, P)` to
`X none ≥ rearrangedRHS (rearrangePoly φ).1 (rearrangePoly φ).2`. -/
theorem rearrangePoly_subset_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : SetPoly (Option Ω_v') Ω_p) (X : Option Ω_v' → ConvexSubset V) (P : Ω_p → Set V) :
    evalPoly φ (fun w ↦ (X w : Set V)) P ⊆ (X none : Set V) ↔
      evalPoly (rearrangedRHS (rearrangePoly φ).1 (rearrangePoly φ).2)
        (fun w ↦ (X w : Set V)) P ⊆ (X none : Set V) := by
  classical
  set Xv : Option Ω_v' → Set V := fun w ↦ (X w : Set V)
  set X' : Ω_v' → Set V := Xv ∘ some; have hX₀ : Convex ℝ (X none : Set V) := (X none).convex
  let indep := φ.mono.filter (fun N ↦ ∀ E ∈ N.supp, E.coeff (.inl none) = 0)
  let dep := φ.mono.filter (fun N ↦ (∃ E ∈ N.supp, 0 < E.coeff (.inl none)) ∧
    (∃ E ∈ N.supp, E.coeff (.inl none) < 1))
  have hindep_eq : ∀ N : indep,
      evalMonomial ⟨N.1.supp.attach.image (fun E ↦ E.1.dropNone (by
        linarith [(Finset.mem_filter.mp N.2).2 E.1 E.2])),
        N.1.supp_nonempty.attach.image _⟩ X' P = evalMonomial N.1 Xv P := fun N ↦ by
    have hlift : (⟨N.1.supp.attach.image (fun E ↦ E.1.dropNone (by
        linarith [(Finset.mem_filter.mp N.2).2 E.1 E.2])),
        N.1.supp_nonempty.attach.image _⟩ : SetMonomial Ω_v' Ω_p).liftVars some = N.1 := by
      ext F
      simp only [SetMonomial.mem_supp_liftVars, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨fun ⟨_, ⟨E, hE, rfl⟩, hEq⟩ ↦ hEq ▸
          E.eq_liftVars_some_dropNone ((Finset.mem_filter.mp N.2).2 E hE) ▸ hE,
        fun hF ↦ ⟨_, ⟨F, hF, rfl⟩,
          (F.eq_liftVars_some_dropNone ((Finset.mem_filter.mp N.2).2 F hF)).symm⟩⟩
    exact (evalMonomial_liftVars (Option.some_injective Ω_v') _ Xv P).symm.trans
      (congrArg (fun M ↦ evalMonomial M Xv P) hlift)
  have hdep_iff : ∀ N : dep,
      (evalMonomial N.1 Xv P ⊆ (X none : Set V)) ↔
        posGeomJoin (X none : Set V)
          (evalMonomial (let rem : Finset (FormalCL (Option Ω_v') Ω_p) :=
              N.1.supp.filter (fun E ↦ E.coeff (.inl none) < 1)
            have hrem : rem.Nonempty := by
              obtain ⟨E, hE, hlt⟩ := (Finset.mem_filter.mp N.2).2.2
              exact ⟨E, Finset.mem_filter.mpr ⟨hE, hlt⟩⟩
            ⟨rem.attach.image (fun E ↦ E.1.dropNone (Finset.mem_filter.mp E.2).2),
              hrem.attach.image _⟩) X' P) ⊆ (X none : Set V) := by
    intro N; let rem := N.1.supp.filter (fun E ↦ E.coeff (.inl none) < 1)
    have hrem : rem.Nonempty := by
      rcases (Finset.mem_filter.mp N.2).2.2 with ⟨E, hE, hlt⟩
      exact ⟨E, Finset.mem_filter.mpr ⟨hE, hlt⟩⟩
    let S₁ := N.1.supp.filter (fun E ↦ E.coeff (.inl none) = 1)
    let Sm := rem.attach.filter (fun E ↦ 0 < E.1.coeff (.inl none))
    let R := rem.attach.filter (fun E ↦ E.1.coeff (.inl none) = 0)
    let fDrop : rem → Set V := fun E ↦ evalCL (E.1.dropNone (Finset.mem_filter.mp E.2).2) X' P
    let fFull : rem → Set V := fun E ↦
      if 0 < E.1.coeff (.inl none) then
        E.1.coeff (.inl none) • (X none : Set V) + (1 - E.1.coeff (.inl none)) • fDrop E
      else fDrop E
    have hrem_part : rem.attach = Sm ∪ R := by
      ext E; simp only [Sm, R, Finset.mem_attach, Finset.mem_union, Finset.mem_filter, true_and]
      exact ⟨fun _ ↦ (E.1.coeff_nonneg (.inl none)).eq_or_lt.symm.imp id Eq.symm, fun _ ↦ trivial⟩
    have hdisj_SmR : Disjoint Sm R := Finset.disjoint_left.mpr fun E h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hcongr1 : finsetPosGeomJoin Sm fFull = finsetPosGeomJoin Sm (fun E ↦
        E.1.coeff (.inl none) • (X none : Set V) + (1 - E.1.coeff (.inl none)) • fDrop E) :=
      finsetPosGeomJoin_congr fun E hE ↦ by simp [fFull, (Finset.mem_filter.mp hE).2]
    have hcongr2 : finsetPosGeomJoin R fFull = finsetPosGeomJoin R fDrop :=
      finsetPosGeomJoin_congr fun E hE ↦ by
        simp [fFull, show ¬ 0 < E.1.coeff (.inl none) by linarith [(Finset.mem_filter.mp hE).2]]
    have hMN_same : SameConvexHull
        (evalMonomial ⟨rem.attach.image (fun E ↦ E.1.dropNone (Finset.mem_filter.mp E.2).2),
          hrem.attach.image _⟩ X' P) (finsetPosGeomJoin rem.attach fDrop) := by
      rw [evalMonomial_def]; exact finsetPosGeomJoin_image_sameConvexHull rem.attach _ _
    rw [subset_iff_of_sameConvexHull hX₀ ((SameConvexHull.refl _).posGeomJoin hMN_same)]
    have hsupp_part : N.1.supp = S₁ ∪ rem := by
      ext E; simp only [S₁, rem, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hE ↦ (E.coeff_le_one (.inl none)).eq_or_lt.symm.imp
          (fun hlt ↦ ⟨hE, hlt⟩) (fun heq ↦ ⟨hE, heq⟩) |>.symm, fun h ↦ h.elim And.left And.left⟩
    have hdisj_S₁ : Disjoint S₁ rem := Finset.disjoint_left.mpr fun E h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hrem_ev : finsetPosGeomJoin rem (fun E ↦ evalCL E Xv P) =
        finsetPosGeomJoin rem.attach fFull := by
      have hmap : rem.attach.map (Function.Embedding.subtype _) = rem := by ext x; simp
      conv_lhs => rw [← hmap, finsetPosGeomJoin_map]
      refine finsetPosGeomJoin_congr fun E _ ↦ ?_
      simp only [Function.comp_apply, Function.Embedding.coe_subtype, fFull, fDrop]
      have hlt : E.1.coeff (.inl none) < 1 := (Finset.mem_filter.mp E.2).2
      by_cases hp : 0 < E.1.coeff (.inl none)
      · simp only [hp, ↓reduceIte]; conv_lhs => rw [E.1.eq_convexComb_dropNone hlt]
        rw [evalCL_convexComb_of_disjoint hp hlt (E.1.disjoint_ofVar_none_dropNone hlt),
          evalCL_ofVar, evalCL_liftVars (Option.some_injective Ω_v')]
      · simp only [hp, ↓reduceIte]
        conv_lhs => rw [E.1.eq_liftVars_some_dropNone
          (le_antisymm (not_lt.mp hp) (E.1.coeff_nonneg (.inl none)))]
        rw [evalCL_liftVars (Option.some_injective Ω_v')]
    have hS₁_ev : ∀ _ : S₁.Nonempty,
        finsetPosGeomJoin S₁ (fun E ↦ evalCL E Xv P) = (X none : Set V) := fun ⟨E₀, hE₀⟩ ↦ by
      have hsub : S₁ = {FormalCL.ofVar none} := by
        ext E; simp only [S₁, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, h1⟩ ↦ E.eq_ofVar_none_of_coeff_eq_one h1, ?_⟩
        rintro rfl; have hE₀_eq := E₀.eq_ofVar_none_of_coeff_eq_one (Finset.mem_filter.mp hE₀).2
        exact ⟨hE₀_eq ▸ (Finset.mem_filter.mp hE₀).1, FormalCL.coeff_ofVar_inl_self none⟩
      rw [hsub, finsetPosGeomJoin_singleton, evalCL_ofVar]
    conv_lhs => rw [evalMonomial_def, hsupp_part]
    rcases S₁.eq_empty_or_nonempty with hS₁_emp | hS₁_ne
    · rw [hS₁_emp, Finset.empty_union, hrem_ev, hrem_part]
      have hSm_ne : Sm.Nonempty := by
        rcases (Finset.mem_filter.mp N.2).2.1 with ⟨E, hE, hp⟩
        exact ⟨⟨E, Finset.mem_filter.mpr ⟨hE, (E.coeff_le_one (.inl none)).lt_of_ne fun h1 ↦
          Finset.notMem_empty E (hS₁_emp ▸ Finset.mem_filter.mpr ⟨hE, h1⟩)⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩⟩
      have hρ_Sm : ∀ E ∈ Sm, 0 < E.1.coeff (.inl none) ∧ E.1.coeff (.inl none) < 1 :=
        fun E hE ↦ ⟨(Finset.mem_filter.mp hE).2, (Finset.mem_filter.mp E.2).2⟩
      rcases R.eq_empty_or_nonempty with hR_emp | hR_ne
      · rw [hR_emp, Finset.union_empty, hcongr1]; exact pullout_finset_no_B hX₀ hSm_ne hρ_Sm
      · rw [finsetPosGeomJoin_union_disjoint hSm_ne hR_ne hdisj_SmR,
          finsetPosGeomJoin_union_disjoint hSm_ne hR_ne hdisj_SmR, hcongr1, hcongr2]
        exact pullout_finset_with_B hX₀ hSm_ne hρ_Sm _
    · rw [finsetPosGeomJoin_union_disjoint hS₁_ne hrem hdisj_S₁, hS₁_ev hS₁_ne, hrem_ev, hrem_part]
      rcases Sm.eq_empty_or_nonempty with hSm_emp | hSm_ne
      · rw [hSm_emp, Finset.empty_union, hcongr2]
      · have hρ_Sm : ∀ E ∈ Sm, 0 < E.1.coeff (.inl none) ∧ E.1.coeff (.inl none) < 1 :=
          fun E hE ↦ ⟨(Finset.mem_filter.mp hE).2, (Finset.mem_filter.mp E.2).2⟩
        rcases R.eq_empty_or_nonempty with hR_emp | hR_ne
        · rw [hR_emp, Finset.union_empty, hcongr1, posGeomJoin_comm (X none : Set V),
            pullout_finset_with_B hX₀ hSm_ne hρ_Sm,
            show posGeomJoin (X none : Set V)
                (posGeomJoin (finsetPosGeomJoin Sm fDrop) (X none : Set V)) =
              posGeomJoin (posGeomJoin (X none : Set V) (X none : Set V))
                (finsetPosGeomJoin Sm fDrop) by ac_rfl,
            posGeomJoin_self_of_convex hX₀]
        · rw [finsetPosGeomJoin_union_disjoint hSm_ne hR_ne hdisj_SmR,
            finsetPosGeomJoin_union_disjoint hSm_ne hR_ne hdisj_SmR, hcongr1, hcongr2,
            show posGeomJoin (X none : Set V) (posGeomJoin
                (finsetPosGeomJoin Sm (fun E ↦ E.1.coeff (.inl none) • (X none : Set V) +
                  (1 - E.1.coeff (.inl none)) • fDrop E)) (finsetPosGeomJoin R fDrop)) =
              posGeomJoin (finsetPosGeomJoin Sm (fun E ↦ E.1.coeff (.inl none) • (X none : Set V) +
                  (1 - E.1.coeff (.inl none)) • fDrop E))
                (posGeomJoin (X none : Set V) (finsetPosGeomJoin R fDrop)) by ac_rfl,
            pullout_finset_with_B hX₀ hSm_ne hρ_Sm,
            show posGeomJoin (X none : Set V) (posGeomJoin (finsetPosGeomJoin Sm fDrop)
                (posGeomJoin (X none : Set V) (finsetPosGeomJoin R fDrop))) =
              posGeomJoin (posGeomJoin (X none : Set V) (X none : Set V))
                (posGeomJoin (finsetPosGeomJoin Sm fDrop) (finsetPosGeomJoin R fDrop)) by ac_rfl,
            posGeomJoin_self_of_convex hX₀]
  rw [evalPoly_rearrangedRHS, union_subset_iff]
  have hφ'_eq : evalPoly (rearrangePoly φ).1 X' P = ⋃ N ∈ indep, evalMonomial N Xv P := by
    change evalPoly (SetPoly.finsetCplus indep.attach _) X' P = _; rw [evalPoly_finsetCplus]
    ext z; simp only [mem_iUnion, evalPoly_ofMonomial, Subtype.exists, Finset.mem_attach,
      exists_true_left]
    exact exists_congr fun N ↦ exists_congr fun hN ↦ by rw [hindep_eq ⟨N, hN⟩]
  have hMs_sub : (⋃ M ∈ (rearrangePoly φ).2, posGeomJoin (X none : Set V) (evalMonomial M X' P) ⊆
      (X none : Set V)) ↔ ∀ N ∈ dep, evalMonomial N Xv P ⊆ (X none : Set V) := by
    change (⋃ M ∈ dep.attach.image _, _ ⊆ _) ↔ _
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, iUnion_exists,
      iUnion_subset_iff]
    exact ⟨fun h N hN ↦ (hdep_iff ⟨N, hN⟩).mpr (h _ N hN rfl),
      fun h _ N hN hEq ↦ hEq ▸ (hdep_iff ⟨N, hN⟩).mp (h N hN)⟩
  change evalPoly φ Xv P ⊆ (X none : Set V) ↔ evalPoly (rearrangePoly φ).1 X' P ⊆ (X none : Set V) ∧
    (⋃ M ∈ (rearrangePoly φ).2, posGeomJoin (X none : Set V) (evalMonomial M X' P)) ⊆
      (X none : Set V)
  rw [hφ'_eq, hMs_sub, evalPoly_def]; simp only [iUnion_subset_iff]
  refine ⟨fun hAll ↦ ⟨fun N hN ↦ hAll N (Finset.mem_filter.mp hN).1,
    fun N hN ↦ hAll N (Finset.mem_filter.mp hN).1⟩, fun ⟨hInd, hDep⟩ N hN ↦ ?_⟩
  by_cases h0 : ∀ E ∈ N.supp, E.coeff (.inl none) = 0
  · exact hInd N (Finset.mem_filter.mpr ⟨hN, h0⟩)
  · push Not at h0; rcases h0 with ⟨E₀, hE₀, hne0⟩
    have hp : 0 < E₀.coeff (.inl none) := (E₀.coeff_nonneg (.inl none)).lt_of_ne hne0.symm
    by_cases hlt : ∃ E ∈ N.supp, E.coeff (.inl none) < 1
    · exact hDep N (Finset.mem_filter.mpr ⟨hN, ⟨E₀, hE₀, hp⟩, hlt⟩)
    · push Not at hlt
      have hN_single : N = SetMonomial.single (FormalCL.ofVar none) := by
        ext E; simp only [SetMonomial.supp_single, Finset.mem_singleton]
        refine ⟨fun hE ↦ E.eq_ofVar_none_of_coeff_eq_one
          (le_antisymm (E.coeff_le_one (.inl none)) (hlt E hE)), ?_⟩
        rintro rfl
        exact (E₀.eq_ofVar_none_of_coeff_eq_one
          (le_antisymm (E₀.coeff_le_one (.inl none)) (hlt E₀ hE₀))) ▸ hE₀
      rw [hN_single, evalMonomial_single, evalCL_ofVar]
/-- Cancellation polynomial `\widetilde{\varphi}` over `(Ω_v', Ω_p)`. -/
noncomputable def cancelPoly (φ' : SetPoly Ω_v' Ω_p)
    (Ms : Finset (SetMonomial Ω_v' Ω_p)) : SetPoly Ω_v' Ω_p :=
  SetPoly.finsetCplus φ'.mono (fun M' ↦
    (SetPoly.ofMonomial M').cplus (SetPoly.finsetCplus Ms (fun M ↦ SetPoly.ofMonomial (M'.mul M))))
/-- Combined rearrangement and cancellation eliminating variable `none` from `φ`. -/
noncomputable def elimVarPoly (φ : SetPoly (Option Ω_v') Ω_p) : SetPoly Ω_v' Ω_p :=
  cancelPoly (rearrangePoly φ).1 (rearrangePoly φ).2
private lemma smallestSol_pivot_eq_ofHull {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {f : Option Ω_v' → Ω_v} (hf : Function.Injective f)
    (I : IneqSystem Ω_v Ω_p) (ψ : SetPoly Ω_v' Ω_p)
    (hpiv : I (f none) = ψ.liftVars (f ∘ some)) (P : Ω_p → Set V) :
    smallestSol I P (f none) =
      ConvexSubset.ofHull (evalPoly ψ (fun v' ↦ (smallestSol I P (f (some v')) : Set V)) P) := by
  classical
  set S := smallestSol I P
  have hS : ∀ w, evalPoly (I w) (fun u ↦ (S u : Set V)) P ⊆ (S w : Set V) :=
    isSolution_iff.mp (mem_solutions_iff.mp (smallestSol_mem_solutions I P))
  have hf_some : Function.Injective (f ∘ some : Ω_v' → Ω_v) := hf.comp (Option.some_injective Ω_v')
  set A := ConvexSubset.ofHull (evalPoly ψ (fun v' ↦ (S (f (some v')) : Set V)) P)
  have hle : A ≤ S (f none) := convexHull_min
    (by have h := hS (f none); rwa [hpiv, evalPoly_liftVars hf_some] at h) (S (f none)).convex
  refine le_antisymm ?_ hle
  let S' : Ω_v → ConvexSubset V := fun w ↦ if w = f none then A else S w
  have hS'_le : S' ≤ S := fun w ↦ by
    dsimp only [S']; split_ifs with hw
    · exact hw ▸ hle
    · exact le_rfl
  have hS'_mem : S' ∈ solutions I P := by
    rw [mem_solutions_iff, isSolution_iff]; intro w
    by_cases hw : w = f none
    · subst hw
      have hcomp : (fun u ↦ (S' u : Set V)) ∘ (f ∘ some) = fun v' ↦ (S (f (some v')) : Set V) := by
        ext v'; have hne : f (some v') ≠ f none := fun h ↦ Option.some_ne_none v' (hf h)
        simp [Function.comp_apply, S', hne]
      rw [hpiv, evalPoly_liftVars hf_some, hcomp]; simp only [S', ↓reduceIte]
      exact subset_convexHull ℝ _
    · have hsub : evalPoly (I w) (fun u ↦ (S' u : Set V)) P ⊆
          evalPoly (I w) (fun u ↦ (S u : Set V)) P :=
        evalPoly_mono (fun u ↦ hS'_le u) (fun _ ↦ Subset.rfl)
      simpa [S', hw] using hsub.trans (hS w)
  have hmin : S (f none) ≤ S' (f none) := smallestSol_le hS'_mem (f none)
  simpa [S'] using hmin
private lemma smallestSol_cancel_along {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {f : Option Ω_v' → Ω_v} (hf : Function.Injective f)
    (I I' : IneqSystem Ω_v Ω_p) (φ' : SetPoly Ω_v' Ω_p) (Ms : Finset (SetMonomial Ω_v' Ω_p))
    (hI : I (f none) = (rearrangedRHS φ' Ms).liftVars f)
    (hI' : I' (f none) = (cancelPoly φ' Ms).liftVars (f ∘ some))
    (hother : ∀ w, w ≠ f none → I' w = I w) (P : Ω_p → Set V) :
    smallestSol I P = smallestSol I' P := by
  have hf_some : Function.Injective (f ∘ some : Ω_v' → Ω_v) := hf.comp (Option.some_injective Ω_v')
  have hsol_sub : solutions I P ⊆ solutions I' P := by
    intro X hX; rw [mem_solutions_iff, isSolution_iff] at hX ⊢; intro w
    by_cases hw : w = f none
    · subst hw; have hpiv := hX (f none)
      rw [hI, evalPoly_liftVars hf, evalPoly_rearrangedRHS, union_subset_iff] at hpiv
      rcases hpiv with ⟨hφ', hMs⟩
      rw [hI', evalPoly_liftVars hf_some, cancelPoly, evalPoly_finsetCplus]
      refine iUnion₂_subset fun M' hM' ↦ ?_
      rw [evalPoly_cplus, evalPoly_ofMonomial, evalPoly_finsetCplus, union_subset_iff]
      have hM'_sub : evalMonomial M' (fun v' ↦ (X (f (some v')) : Set V)) P ⊆
          (X (f none) : Set V) := by
        rw [evalPoly_def] at hφ'
        exact (subset_biUnion_of_mem (u := fun N ↦ evalMonomial N _ P) hM').trans hφ'
      refine ⟨hM'_sub, iUnion₂_subset fun M hM ↦ ?_⟩
      rw [evalPoly_ofMonomial, subset_iff_of_sameConvexHull (X (f none)).convex
        (evalMonomial_mul_sameConvexHull M' M _ P)]
      exact (posGeomJoin_mono hM'_sub Subset.rfl).trans ((subset_biUnion_of_mem
        (u := fun N ↦ posGeomJoin (X (f none) : Set V) (evalMonomial N _ P)) hM).trans hMs)
    · rw [hother w hw]; exact hX w
  have hss_mem : smallestSol I' P ∈ solutions I P := by
    set S := smallestSol I' P
    have hS := isSolution_iff.mp (mem_solutions_iff.mp (smallestSol_mem_solutions I' P))
    have hpiv_eq := smallestSol_pivot_eq_ofHull hf I' (cancelPoly φ' Ms) hI' P
    rw [mem_solutions_iff, isSolution_iff]; intro w
    by_cases hw : w = f none
    · subst hw
      set S' : Ω_v' → Set V := fun v' ↦ (S (f (some v')) : Set V)
      set U := evalPoly φ' S' P; set W := ⋃ M ∈ Ms, evalMonomial M S' P
      have hcancel_same : SameConvexHull (evalPoly (cancelPoly φ' Ms) S' P)
          (U ∪ posGeomJoin U W) := by
        rw [cancelPoly, evalPoly_finsetCplus]
        refine (SameConvexHull.biUnion (A' := fun M' ↦ evalMonomial M' S' P ∪
            ⋃ M ∈ Ms, posGeomJoin (evalMonomial M' S' P) (evalMonomial M S' P)) fun M' _ ↦ by
          rw [evalPoly_cplus, evalPoly_ofMonomial, evalPoly_finsetCplus]
          exact (SameConvexHull.refl _).union (SameConvexHull.biUnion fun M _ ↦ by
            rw [evalPoly_ofMonomial]; exact evalMonomial_mul_sameConvexHull M' M S' P)).trans ?_
        simp_rw [← posGeomJoin_biUnion_right]
        rw [show (⋃ M' ∈ φ'.mono, (evalMonomial M' S' P ∪ posGeomJoin (evalMonomial M' S' P) W)) =
            (⋃ M' ∈ φ'.mono, evalMonomial M' S' P) ∪
              ⋃ M' ∈ φ'.mono, posGeomJoin (evalMonomial M' S' P) W by
            ext z; simp only [mem_union, mem_iUnion, exists_prop]; grind,
          ← posGeomJoin_biUnion_left, ← evalPoly_def]
      have hS_none : (S (f none) : Set V) = convexHull ℝ (U ∪ posGeomJoin U W) := by
        dsimp only [S]; rw [hpiv_eq, ConvexSubset.coe_ofHull, sameConvexHull_iff.mp hcancel_same]
      rw [hI, evalPoly_liftVars hf, evalPoly_rearrangedRHS]
      change U ∪ (⋃ M ∈ Ms, posGeomJoin (S (f none) : Set V) (evalMonomial M S' P)) ⊆
        (S (f none) : Set V)
      rw [← posGeomJoin_biUnion_right, union_subset_iff]
      refine ⟨hS_none ▸ subset_union_left.trans (subset_convexHull ℝ _), ?_⟩
      have hjoin_same : SameConvexHull (posGeomJoin (S (f none) : Set V) W)
          (posGeomJoin U W ∪ posGeomJoin U W) := by
        rw [hS_none]
        refine ((sameConvexHull_convexHull_left (U ∪ posGeomJoin U W)).posGeomJoin
          (.refl W)).trans ?_
        rw [posGeomJoin_union_left, ← posGeomJoin_assoc]
        exact (SameConvexHull.refl _).union
          ((SameConvexHull.refl U).posGeomJoin (posGeomJoin_self_sameConvexHull W))
      rw [union_self] at hjoin_same
      rw [subset_iff_of_sameConvexHull (S (f none)).convex hjoin_same, hS_none]
      exact subset_union_right.trans (subset_convexHull ℝ _)
    · rw [← hother w hw]; exact hS w
  exact le_antisymm (smallestSol_le hss_mem)
    (smallestSol_le (hsol_sub (smallestSol_mem_solutions I P)))
private lemma smallestSol_elimVar_along {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {f : Option Ω_v' → Ω_v} (hf : Function.Injective f)
    (I I' : IneqSystem Ω_v Ω_p) (φ : SetPoly (Option Ω_v') Ω_p)
    (hI : I (f none) = φ.liftVars f)
    (hI' : I' (f none) = (elimVarPoly φ).liftVars (f ∘ some))
    (hother : ∀ w, w ≠ f none → I' w = I w) (P : Ω_p → Set V) :
    smallestSol I P = smallestSol I' P := by
  classical
  let Irearr : IneqSystem Ω_v Ω_p := fun w ↦
    if w = f none then (rearrangedRHS (rearrangePoly φ).1 (rearrangePoly φ).2).liftVars f
    else I w
  have hsol_eq : solutions I P = solutions Irearr P := by
    ext X; simp only [mem_solutions_iff, isSolution_iff]
    refine forall_congr' fun w ↦ ?_
    by_cases hw : w = f none
    · subst hw; simp only [Irearr, ↓reduceIte, hI, evalPoly_liftVars hf]
      exact rearrangePoly_subset_iff φ (X ∘ f) P
    · simp [Irearr, hw]
  have hss1 : smallestSol I P = smallestSol Irearr P := by
    rw [smallestSol_def, smallestSol_def, hsol_eq]
  exact hss1.trans (smallestSol_cancel_along hf Irearr I' (rearrangePoly φ).1 (rearrangePoly φ).2
    (by simp [Irearr]) hI' (fun w hw ↦ by rw [hother w hw]; simp [Irearr, hw]) P)
/-- Cancellation Lemma on `Option Ω_v'`. -/
theorem smallestSol_cancel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (I I' : IneqSystem (Option Ω_v') Ω_p) (φ' : SetPoly Ω_v' Ω_p)
    (Ms : Finset (SetMonomial Ω_v' Ω_p))
    (hI : I none = rearrangedRHS φ' Ms) (hI' : I' none = (cancelPoly φ' Ms).liftVars some)
    (hother : ∀ v : Ω_v', I' (some v) = I (some v)) (P : Ω_p → Set V) :
    smallestSol I P = smallestSol I' P :=
  smallestSol_cancel_along Function.injective_id I I' φ' Ms (by simpa using hI)
    (by simpa using hI') (fun | none, hne => (hne rfl).elim | some v, _ => hother v) P
/-- Combined Rearrangement and Cancellation on `Option Ω_v'`. -/
theorem smallestSol_elimVar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (I I' : IneqSystem (Option Ω_v') Ω_p) (hI' : I' none = (elimVarPoly (I none)).liftVars some)
    (hother : ∀ v : Ω_v', I' (some v) = I (some v)) (P : Ω_p → Set V) :
    smallestSol I P = smallestSol I' P :=
  smallestSol_elimVar_along Function.injective_id I I' (I none) (by simp) (by simpa using hI')
    (fun | none, hne => (hne rfl).elim | some v, _ => hother v) P
private lemma smallestSol_subst_along {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {f : Option Ω_v' → Ω_v} (hf : Function.Injective f)
    (S_set : Set Ω_v) (I' I'' : IneqSystem Ω_v Ω_p) (φ_X : SetPoly Ω_v' Ω_p)
    (φ_row : Ω_v → SetPoly (Option Ω_v') Ω_p) (hpiv' : I' (f none) = φ_X.liftVars (f ∘ some))
    (hpiv'' : I'' (f none) = I' (f none)) (hS_in : ∀ w ∈ S_set, w ≠ f none →
      I' w = (φ_row w).liftVars f ∧ I'' w = (substPoly (φ_row w) φ_X).liftVars (f ∘ some))
    (hS_out : ∀ w, w ∉ S_set → w ≠ f none → I'' w = I' w) (P : Ω_p → Set V) :
    smallestSol I' P = smallestSol I'' P := by
  have hf_some : Function.Injective (f ∘ some : Ω_v' → Ω_v) := hf.comp (Option.some_injective Ω_v')
  have hsol_sub : solutions I' P ⊆ solutions I'' P := by
    intro X hX; rw [mem_solutions_iff, isSolution_iff] at hX ⊢; intro w
    by_cases hw_piv : w = f none
    · rw [hw_piv, hpiv'']; exact hX (f none)
    · by_cases hwS : w ∈ S_set
      · obtain ⟨h1, h2⟩ := hS_in w hwS hw_piv
        have hsub_le : substAssign (X ∘ f) P φ_X ≤ X ∘ f := by
          rintro (_ | v')
          · rw [substAssign_none, ConvexSubset.le_iff_subset, ConvexSubset.coe_ofHull]
            exact convexHull_min
              (by have hev := hX (f none); rwa [hpiv', evalPoly_liftVars hf_some] at hev)
              (X (f none)).convex
          · exact le_rfl
        rw [h2, evalPoly_liftVars hf_some]
        change evalPoly (substPoly (φ_row w) φ_X) (fun v ↦ ((X ∘ f) (some v) : Set V)) P ⊆
          (X w : Set V)
        rw [subset_iff_of_sameConvexHull (X w).convex
          (evalPoly_substPoly_sameConvexHull (φ_row w) φ_X (X ∘ f) P).symm]
        refine (evalPoly_mono (fun u ↦ hsub_le u) (fun _ ↦ Subset.rfl)).trans ?_
        have hev := hX w; rwa [h1, evalPoly_liftVars hf] at hev
      · rw [hS_out w hwS hw_piv]; exact hX w
  have hss_mem : smallestSol I'' P ∈ solutions I' P := by
    set S := smallestSol I'' P
    have hS := isSolution_iff.mp (mem_solutions_iff.mp (smallestSol_mem_solutions I'' P))
    have hpiv_eq := smallestSol_pivot_eq_ofHull hf I'' φ_X (hpiv''.trans hpiv') P
    have hsubst_eq : substAssign (S ∘ f) P φ_X = S ∘ f := by
      funext w; cases w with | none => exact hpiv_eq.symm | some _ => rfl
    rw [mem_solutions_iff, isSolution_iff]; intro w
    by_cases hw_piv : w = f none
    · rw [hw_piv, ← hpiv'']; exact hS (f none)
    · by_cases hwS : w ∈ S_set
      · obtain ⟨h1, h2⟩ := hS_in w hwS hw_piv
        rw [h1, evalPoly_liftVars hf]
        change evalPoly (φ_row w) (fun u ↦ ((S ∘ f) u : Set V)) P ⊆ (S w : Set V)
        have hsame : SameConvexHull (evalPoly (φ_row w) (fun u ↦ ((S ∘ f) u : Set V)) P)
            (evalPoly (substPoly (φ_row w) φ_X) (fun v' ↦ (S (f (some v')) : Set V)) P) := by
          conv_lhs => rw [← hsubst_eq]
          exact evalPoly_substPoly_sameConvexHull (φ_row w) φ_X (S ∘ f) P
        rw [subset_iff_of_sameConvexHull (S w).convex hsame]; have hev := hS w
        rwa [h2, evalPoly_liftVars hf_some] at hev
      · rw [← hS_out w hwS hw_piv]; exact hS w
  exact le_antisymm (smallestSol_le hss_mem)
    (smallestSol_le (hsol_sub (smallestSol_mem_solutions I' P)))
/-- Substitution Lemma: replacing `I' (some y)` by `(substPoly (I' (some y)) φ_X).liftVars some`
preserves `smallestSol` when `I' none = φ_X.liftVars some`. -/
theorem smallestSol_subst {V : Type*} [AddCommGroup V] [Module ℝ V]
    (I' I'' : IneqSystem (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p) (y : Ω_v')
    (hpiv : I' none = φ_X.liftVars some) (hpiv'' : I'' none = I' none)
    (hy : I'' (some y) = (substPoly (I' (some y)) φ_X).liftVars some)
    (hother : ∀ z : Ω_v', z ≠ y → I'' (some z) = I' (some z)) (P : Ω_p → Set V) :
    smallestSol I' P = smallestSol I'' P :=
  smallestSol_subst_along Function.injective_id {some y} I' I'' φ_X I' (by simpa using hpiv) hpiv''
    (by rintro w hw _; rw [mem_singleton_iff] at hw; subst hw; exact ⟨by simp, by simpa using hy⟩)
    (fun | none, _, hne => (hne rfl).elim | some z, hz, _ => hother z fun hzy ↦ hz (by simp [hzy]))
    P
/-- Simultaneous Substitution Lemma on `Option Ω_v'`. -/
theorem smallestSol_substAll {V : Type*} [AddCommGroup V] [Module ℝ V]
    (I' I'' : IneqSystem (Option Ω_v') Ω_p) (φ_X : SetPoly Ω_v' Ω_p)
    (hpiv : I' none = φ_X.liftVars some) (hpiv'' : I'' none = I' none)
    (hall : ∀ y : Ω_v', I'' (some y) = (substPoly (I' (some y)) φ_X).liftVars some)
    (P : Ω_p → Set V) : smallestSol I' P = smallestSol I'' P :=
  smallestSol_subst_along Function.injective_id Set.univ I' I'' φ_X I' (by simpa using hpiv) hpiv''
    (fun | none, _, hne => (hne rfl).elim | some y, _, _ => ⟨by simp, by simpa using hall y⟩)
    (fun _ hw _ ↦ (hw (mem_univ _)).elim) P
end EliminationLemmas

/-! ### Gaussian Elimination Procedure and Closed-Form Smallest Solution -/

section GaussianElimination
variable {Ω_p : Type*} [Fintype Ω_p]
/-- Auxiliary elimination loop eliminating `m` active variables via `emb : Fin m ↪ Fin n`. -/
noncomputable def gaussianElimAux {n : ℕ} :
    ∀ (m : ℕ), (Fin m ↪ Fin n) → (Fin n → SetPoly (Fin m) Ω_p) → (Fin n → SetPoly Empty Ω_p)
  | 0, _, sys => fun i ↦ (sys i).liftVars finZeroElim
  | k + 1, emb, sys =>
    let pivot := emb 0; let toOpt : Fin (k + 1) → Option (Fin k) := Fin.cases none some
    let φ_tilde := elimVarPoly ((sys pivot).liftVars toOpt)
    gaussianElimAux k ((Fin.succEmb k).trans emb) fun i ↦
      if i = pivot then φ_tilde else substPoly ((sys i).liftVars toOpt) φ_tilde
/-- Constructive Gaussian elimination procedure producing parameter-only polynomials. -/
noncomputable def gaussianElim {n : ℕ} (I : IneqSystem (Fin n) Ω_p) : Fin n → SetPoly Empty Ω_p :=
  gaussianElimAux n (Function.Embedding.refl (Fin n)) I
private lemma smallestSol_gaussianElimAux {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (m : ℕ) (emb : Fin m ↪ Fin n) (sys : Fin n → SetPoly (Fin m) Ω_p) (P : Ω_p → Set V) :
    smallestSol (fun i ↦ (sys i).liftVars emb) P =
      smallestSol (fun i ↦ (gaussianElimAux m emb sys i).liftVars Empty.elim) P := by
  induction m with
  | zero =>
    have hsys : (fun i ↦ (sys i).liftVars emb) =
        fun i ↦ ((sys i).liftVars finZeroElim).liftVars Empty.elim := by
      ext i : 1; rw [SetPoly.liftVars_comp (Function.injective_of_subsingleton Empty.elim)
        (Function.injective_of_subsingleton finZeroElim)]; congr 1; ext x; exact x.elim0
    simpa [gaussianElimAux] using congrArg (fun J ↦ smallestSol J P) hsys
  | succ k ih =>
    set pivot := emb 0; let toOpt : Fin (k + 1) → Option (Fin k) := Fin.cases none some
    let φ_tilde := elimVarPoly ((sys pivot).liftVars toOpt); let emb' := (Fin.succEmb k).trans emb
    let f : Option (Fin k) → Fin n := fun x ↦ Option.elim x pivot emb'
    have hf_comp : f ∘ toOpt = emb := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have htoOpt_bij : Function.Bijective toOpt :=
      ⟨fun i j h ↦ by
          cases i using Fin.cases with
          | zero => cases j using Fin.cases with | zero => rfl | succ _ => simp [toOpt] at h
          | succ r => cases j using Fin.cases with
            | zero => simp [toOpt] at h | succ s => simpa [toOpt] using h,
        fun | none => ⟨0, rfl⟩ | some r => ⟨r.succ, rfl⟩⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      obtain ⟨i, rfl⟩ := htoOpt_bij.2 x; obtain ⟨j, rfl⟩ := htoOpt_bij.2 y
      have h1 : emb i = emb j := by
        change (f ∘ toOpt) i = (f ∘ toOpt) j at hxy; rwa [hf_comp] at hxy
      exact congrArg toOpt (emb.injective h1)
    let I₀ : IneqSystem (Fin n) Ω_p := fun i ↦ (sys i).liftVars emb
    let I₁ : IneqSystem (Fin n) Ω_p := fun i ↦ if i = pivot then φ_tilde.liftVars emb' else I₀ i
    let sys' : Fin n → SetPoly (Fin k) Ω_p := fun i ↦
      if i = pivot then φ_tilde else substPoly ((sys i).liftVars toOpt) φ_tilde
    let I₂ : IneqSystem (Fin n) Ω_p := fun i ↦ (sys' i).liftVars emb'
    have hlift_eq : ∀ i, ((sys i).liftVars toOpt).liftVars f = I₀ i := fun i ↦ by
      rw [SetPoly.liftVars_comp hf_inj htoOpt_bij.1, hf_comp]
    have hstep1 := smallestSol_elimVar_along hf_inj I₀ I₁ ((sys pivot).liftVars toOpt)
      (hlift_eq pivot).symm (by simp [I₁, f, pivot, φ_tilde]; rfl)
      (fun w hw ↦ by have hw' : w ≠ pivot := hw; simp [I₁, hw']) P
    have hstep2 := smallestSol_subst_along hf_inj Set.univ I₁ I₂ φ_tilde
      (fun w ↦ (sys w).liftVars toOpt) (by simp [I₁, f, pivot]; rfl)
      (by simp [I₁, I₂, sys', f, pivot])
      (fun w _ hw ↦ by
        have hw' : w ≠ pivot := hw
        exact ⟨by simp [I₁, hw', hlift_eq w], by simp [I₂, sys', hw']; rfl⟩)
      (fun _ hw _ ↦ (hw (mem_univ _)).elim) P
    simpa [gaussianElimAux, I₀, I₂, sys', emb', pivot, toOpt, φ_tilde] using
      (hstep1.trans hstep2).trans (ih emb' sys')
/-- Gaussian Elimination Theorem over `Fin n`. -/
theorem smallestSol_eq_convexHull_evalPoly_gaussianElim {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (I : IneqSystem (Fin n) Ω_p) (P : Ω_p → Set V) (j : Fin n) :
    ((smallestSol I P j : ConvexSubset V) : Set V) =
      convexHull ℝ (evalPoly (gaussianElim I j) Empty.elim P) := by
  have hI : I = fun i ↦ (I i).liftVars (Function.Embedding.refl (Fin n)) := by
    ext i : 1; exact (SetPoly.liftVars_id (I i)).symm
  have hss : smallestSol I P = smallestSol (fun i ↦ (gaussianElim I i).liftVars Empty.elim) P := by
    conv_lhs => rw [hI]
    exact smallestSol_gaussianElimAux n (Function.Embedding.refl (Fin n)) I P
  rw [hss, smallestSol_of_liftVars_empty _ (gaussianElim I) (fun _ ↦ rfl) P j]
/-- Reindexing an inequality system along an equivalence `e : Ω_v₁ ≃ Ω_v₂`. -/
noncomputable def reindexSystem {Ω_v₁ Ω_v₂ : Type*} [Fintype Ω_v₁] [Fintype Ω_v₂]
    (e : Ω_v₁ ≃ Ω_v₂) (I : IneqSystem Ω_v₂ Ω_p) : IneqSystem Ω_v₁ Ω_p :=
  fun v₁ ↦ (I (e v₁)).liftVars e.symm
theorem smallestSol_reindexSystem {V Ω_v₁ Ω_v₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v₁] [Fintype Ω_v₂] (e : Ω_v₁ ≃ Ω_v₂) (I : IneqSystem Ω_v₂ Ω_p)
    (P : Ω_p → Set V) (v₁ : Ω_v₁) :
    smallestSol (reindexSystem e I) P v₁ = smallestSol I P (e v₁) := by
  have hmem1 : (fun v₁ ↦ smallestSol I P (e v₁)) ∈ solutions (reindexSystem e I) P := by
    rw [mem_solutions_iff, isSolution_iff]; intro u₁
    rw [reindexSystem, evalPoly_liftVars e.symm.injective,
      show (fun w₁ ↦ (smallestSol I P (e w₁) : Set V)) ∘ e.symm =
        fun w₂ ↦ (smallestSol I P w₂ : Set V) from by ext w₂; simp]
    exact isSolution_iff.mp (mem_solutions_iff.mp (smallestSol_mem_solutions I P)) (e u₁)
  have hmem2 : (fun v₂ ↦ smallestSol (reindexSystem e I) P (e.symm v₂)) ∈ solutions I P := by
    rw [mem_solutions_iff, isSolution_iff]; intro u₂
    have hev := isSolution_iff.mp
      (mem_solutions_iff.mp (smallestSol_mem_solutions (reindexSystem e I) P)) (e.symm u₂)
    rwa [reindexSystem, e.apply_symm_apply, evalPoly_liftVars e.symm.injective] at hev
  exact le_antisymm (smallestSol_le hmem1 v₁) (by simpa using smallestSol_le hmem2 (e v₁))
/-- Gaussian elimination over an arbitrary finite variable type `Ω_v` via `Fintype.equivFin Ω_v`. -/
noncomputable def gaussianElimSystem {Ω_v : Type*} [Fintype Ω_v] (I : IneqSystem Ω_v Ω_p) :
    Ω_v → SetPoly Empty Ω_p :=
  let e := (Fintype.equivFin Ω_v).symm
  fun v ↦ gaussianElim (reindexSystem e I) (e.symm v)
/-- Arbitrary-`Fintype` Gaussian Elimination Theorem. -/
theorem smallestSol_eq_convexHull_evalPoly_gaussianElimSystem {V Ω_v : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype Ω_v] (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) (v : Ω_v) :
    ((smallestSol I P v : ConvexSubset V) : Set V) =
      convexHull ℝ (evalPoly (gaussianElimSystem I v) Empty.elim P) := by
  let e := (Fintype.equivFin Ω_v).symm; have hre := smallestSol_reindexSystem e I P (e.symm v)
  rw [e.apply_symm_apply] at hre
  rw [← hre, smallestSol_eq_convexHull_evalPoly_gaussianElim (reindexSystem e I) P (e.symm v)]; rfl
end GaussianElimination

/-! ### Worked Two-Variable Four-Parameter Example System -/

section RunningExample
/-- The two-variable four-parameter running example system:
`X_0 ≥ P_0 ⊕ X_0 ⋆ (1/2 X_1 + 1/2 P_2)` and `X_1 ≥ P_1 ⊕ X_1 ⋆ (1/2 X_0 + 1/2 P_3)`. -/
noncomputable def runningExampleSystem : IneqSystem (Fin 2) (Fin 4)
  | 0 => (SetPoly.ofCL (FormalCL.ofParam 0)).cplus
      (SetPoly.ofMonomial ((SetMonomial.single (FormalCL.ofVar 0)).mul
        (SetMonomial.single (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
          (FormalCL.ofVar 1) (FormalCL.ofParam 2)))))
  | 1 => (SetPoly.ofCL (FormalCL.ofParam 1)).cplus
      (SetPoly.ofMonomial ((SetMonomial.single (FormalCL.ofVar 1)).mul
        (SetMonomial.single (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
          (FormalCL.ofVar 0) (FormalCL.ofParam 3)))))
private lemma smul_add_distrib_set {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : ℝ)
    (A B : Set V) : ρ • (A + B) = ρ • A + ρ • B := by
  ext x; simp only [Set.mem_smul_set, Set.mem_add]; constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨ρ • a, ⟨a, ha, rfl⟩, ρ • b, ⟨b, hb, rfl⟩, (smul_add ρ a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add ρ a b⟩
private lemma add_union_left_set {V : Type*} [AddCommGroup V] (A B C : Set V) :
    (A ∪ B) + C = (A + C) ∪ (B + C) := by ext x; simp only [Set.mem_add, mem_union]; grind
private lemma evalPoly_param_cplus_half {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {E₀ : FormalCL Ω_v (Fin 4)} {v₁ : Ω_v} {p₀ p₁ : Fin 4}
    (hne : E₀ ≠ FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
      (FormalCL.ofVar v₁) (FormalCL.ofParam p₁)) (X : Ω_v → Set V) (P : Fin 4 → Set V) :
    evalPoly ((SetPoly.ofCL (FormalCL.ofParam p₀)).cplus
      (SetPoly.ofMonomial ((SetMonomial.single E₀).mul
        (SetMonomial.single (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
          (FormalCL.ofVar v₁) (FormalCL.ofParam p₁)))))) X P =
      P p₀ ∪ posGeomJoin (evalCL E₀ X P) ((1 / 2 : ℝ) • X v₁ + (1 / 2 : ℝ) • P p₁) := by
  have hdisj_comb : ∀ ω : Ω_v ⊕ Fin 4,
      (FormalCL.ofVar v₁ : FormalCL Ω_v (Fin 4)).coeff ω = 0 ∨
        (FormalCL.ofParam p₁ : FormalCL Ω_v (Fin 4)).coeff ω = 0 :=
    fun | .inl _ => .inr (by simp) | .inr _ => .inl (by simp)
  have hdisj_s : Disjoint (SetMonomial.single E₀).supp
      (SetMonomial.single (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
        (FormalCL.ofVar v₁) (FormalCL.ofParam p₁))).supp := by
    rw [SetMonomial.supp_single, SetMonomial.supp_single, Finset.disjoint_singleton]; exact hne
  rw [evalPoly_cplus, evalPoly_ofCL, evalCL_ofParam, evalPoly_ofMonomial,
    evalMonomial_mul_disjoint hdisj_s, evalMonomial_single, evalMonomial_single,
    evalCL_convexComb_of_disjoint (by norm_num) (by norm_num) hdisj_comb,
    evalCL_ofVar, evalCL_ofParam]
  norm_num
private lemma evalPoly_runningExample_row {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {v₀ v₁ : Ω_v} (hv : v₀ ≠ v₁) (p₀ p₁ : Fin 4) (X : Ω_v → Set V)
    (P : Fin 4 → Set V) :
    evalPoly ((SetPoly.ofCL (FormalCL.ofParam p₀)).cplus
      (SetPoly.ofMonomial ((SetMonomial.single (FormalCL.ofVar v₀)).mul
        (SetMonomial.single (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
          (FormalCL.ofVar v₁) (FormalCL.ofParam p₁)))))) X P =
      P p₀ ∪ posGeomJoin (X v₀) ((1 / 2 : ℝ) • X v₁ + (1 / 2 : ℝ) • P p₁) := by
  rw [evalPoly_param_cplus_half (fun heq ↦ by
    have h1 := congrArg (fun E ↦ E.coeff (.inl v₀)) heq
    simp [FormalCL.coeff_ofVar_inl_of_ne hv] at h1), evalCL_ofVar]
private lemma evalMonomial_mul_single_same {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Ω_v] {M : SetMonomial Ω_v (Fin 4)} {E : FormalCL Ω_v (Fin 4)}
    {Y : Ω_v → Set V} {P : Fin 4 → Set V} {A B : Set V}
    (hA : SameConvexHull (evalMonomial M Y P) A) (hB : SameConvexHull (evalCL E Y P) B) :
    SameConvexHull (evalMonomial (M.mul (SetMonomial.single E)) Y P) (posGeomJoin A B) :=
  (evalMonomial_mul_sameConvexHull _ _ _ P).trans
    (by rw [evalMonomial_single]; exact hA.posGeomJoin hB)
private lemma evalCL_half_same {V Ω_v : Type*} [AddCommGroup V] [Module ℝ V] [Fintype Ω_v]
    {E₁ E₂ : FormalCL Ω_v (Fin 4)} {Y : Ω_v → Set V} {P : Fin 4 → Set V} {A₁ A₂ : Set V}
    (h₁ : SameConvexHull (evalCL E₁ Y P) A₁) (h₂ : SameConvexHull (evalCL E₂ Y P) A₂) :
    SameConvexHull (evalCL (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num) E₁ E₂) Y P)
      ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) := by
  refine (evalCL_convexComb_sameConvexHull (ρ := 1 / 2)
    (by norm_num) (by norm_num) E₁ E₂ Y P).trans ?_
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; exact (h₁.smul _).add (h₂.smul _)
/-- Outer set polynomial `φ = P_1 ⊕ X_2 ⋆ (1/2 X_1 + 1/2 P_4)` with `none` representing `X_1`. -/
noncomputable def exampleOnePhi : SetPoly (Option (Fin 1)) (Fin 4) :=
  (SetPoly.ofCL (FormalCL.ofParam 1)).cplus (SetPoly.ofMonomial
    ((SetMonomial.single (FormalCL.ofVar (some 0))).mul (SetMonomial.single
      (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
        (FormalCL.ofVar none) (FormalCL.ofParam 3)))))
/-- Inner set polynomial `φ_{X_1} = P_0 ⊕ P_0 ⋆ (1/2 X_2 + 1/2 P_2)` substituted for `X_1`. -/
noncomputable def exampleOnePhiSub : SetPoly (Fin 1) (Fin 4) :=
  (SetPoly.ofCL (FormalCL.ofParam 0)).cplus (SetPoly.ofMonomial
    ((SetMonomial.single (FormalCL.ofParam 0)).mul (SetMonomial.single
      (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
        (FormalCL.ofVar 0) (FormalCL.ofParam 2)))))
/-- Expanded target set polynomial in `X_2` after substituting `exampleOnePhiSub` into
`exampleOnePhi`. -/
noncomputable def exampleOneTarget : SetPoly (Fin 1) (Fin 4) :=
  let E_p0p3 : FormalCL (Fin 1) (Fin 4) := FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
    (FormalCL.ofParam 0) (FormalCL.ofParam 3)
  let E_mix : FormalCL (Fin 1) (Fin 4) := FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
    (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num) (FormalCL.ofVar 0)
      (FormalCL.ofParam 2)) (FormalCL.ofParam 3)
  let M1 := (SetMonomial.single (FormalCL.ofVar 0)).mul (SetMonomial.single E_p0p3)
  ((SetPoly.ofCL (FormalCL.ofParam 1)).cplus (SetPoly.ofMonomial M1)).cplus
    (SetPoly.ofMonomial (M1.mul (SetMonomial.single E_mix)))
/-- Convex-hull equivalence between `substPoly exampleOnePhi exampleOnePhiSub` and
`exampleOneTarget`. -/
theorem evalPoly_substPoly_exampleOnePhi_sameConvexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X' : Fin 1 → Set V) (P : Fin 4 → Set V) :
    SameConvexHull (evalPoly (substPoly exampleOnePhi exampleOnePhiSub) X' P)
      (evalPoly exampleOneTarget X' P) := by
  let Xopt : Option (Fin 1) → ConvexSubset V := fun _ ↦ ConvexSubset.ofHull (X' 0)
  have hX' : ∀ v : Fin 1, SameConvexHull (X' v) (Xopt (some v) : Set V) :=
    fun v ↦ by simp [Xopt, Fin.eq_zero v]
  refine (evalPoly_sameConvexHull _ hX' (fun _ ↦ .refl _)).trans
    ((evalPoly_substPoly_sameConvexHull exampleOnePhi exampleOnePhiSub Xopt P).symm.trans
      ((?_ : SameConvexHull _
        (evalPoly exampleOneTarget (fun v ↦ (Xopt (some v) : Set V)) P)).trans
        (evalPoly_sameConvexHull _ (fun v ↦ (hX' v).symm) (fun _ ↦ .refl _))))
  set C₂ : Set V := (Xopt (some 0) : Set V)
  have hev_phi : evalPoly exampleOnePhi
      (fun w ↦ (substAssign Xopt P exampleOnePhiSub w : Set V)) P = P 1 ∪ posGeomJoin C₂
      ((1 / 2 : ℝ) • convexHull ℝ (evalPoly exampleOnePhiSub (fun _ ↦ C₂) P) +
        (1 / 2 : ℝ) • P 3) := by
    simpa [exampleOnePhi, C₂] using evalPoly_runningExample_row (Option.some_ne_none 0) 1 3
      (fun w ↦ (substAssign Xopt P exampleOnePhiSub w : Set V)) P
  have hev_X1 : evalPoly exampleOnePhiSub (fun _ ↦ C₂) P =
      P 0 ∪ posGeomJoin (P 0) ((1 / 2 : ℝ) • C₂ + (1 / 2 : ℝ) • P 2) := by
    rw [exampleOnePhiSub, evalPoly_param_cplus_half (fun heq ↦ by
      have h1 := congrArg (fun E ↦ E.coeff (.inr 0)) heq
      simp [FormalCL.coeff_ofParam_inr_of_ne (by decide : (0 : Fin 4) ≠ 2)] at h1), evalCL_ofParam]
  rw [hev_phi, hev_X1]; set B_13 := (1 / 2 : ℝ) • P 0 + (1 / 2 : ℝ) • P 3
  set D_mix := (1 / 2 : ℝ) • ((1 / 2 : ℝ) • C₂ + (1 / 2 : ℝ) • P 2) + (1 / 2 : ℝ) • P 3
  refine (SameConvexHull.trans
    (B := (P 1 ∪ posGeomJoin C₂ B_13) ∪ posGeomJoin (posGeomJoin C₂ B_13) D_mix)
    ((SameConvexHull.refl (P 1)).union (SameConvexHull.posGeomJoin (.refl C₂)
      (((sameConvexHull_convexHull_left _).smul (1 / 2 : ℝ)).add (.refl _))) |>.trans ?_) ?_)
  · rw [smul_set_union, add_union_left_set, smul_posGeomJoin, posGeomJoin_union_right,
      ← union_assoc]
    exact (SameConvexHull.refl _).union (((SameConvexHull.refl C₂).posGeomJoin
      (posGeomJoin_add_sameConvexHull _ _ _)).trans (by rw [posGeomJoin_assoc]))
  · rw [exampleOneTarget, evalPoly_cplus, evalPoly_cplus, evalPoly_ofCL, evalCL_ofParam,
      evalPoly_ofMonomial, evalPoly_ofMonomial]
    have hE1 := evalCL_half_same (Y := fun _ : Fin 1 ↦ C₂) (P := P)
      (by rw [evalCL_ofParam] : SameConvexHull (evalCL (FormalCL.ofParam 0) _ P) (P 0))
      (by rw [evalCL_ofParam] : SameConvexHull (evalCL (FormalCL.ofParam 3) _ P) (P 3))
    have hE2 := evalCL_half_same (Y := fun _ : Fin 1 ↦ C₂) (P := P)
      (evalCL_half_same
        (by rw [evalCL_ofVar] : SameConvexHull (evalCL (FormalCL.ofVar (0 : Fin 1)) _ P) C₂)
        (by rw [evalCL_ofParam] : SameConvexHull (evalCL (FormalCL.ofParam 2) _ P) (P 2)))
      (by rw [evalCL_ofParam] : SameConvexHull (evalCL (FormalCL.ofParam 3) _ P) (P 3))
    have hm0 : SameConvexHull (evalMonomial (SetMonomial.single (FormalCL.ofVar (0 : Fin 1)))
        (fun _ ↦ C₂) P) C₂ := by rw [evalMonomial_single, evalCL_ofVar]
    have hm1 := evalMonomial_mul_single_same hm0 hE1
    exact (((SameConvexHull.refl (P 1)).union hm1.symm).union
      (evalMonomial_mul_single_same hm1 hE2).symm)
/-- Outer set polynomial `φ = P_0 ⊕ P_0 ⋆ (1/2 X_2 + 1/2 P_2)` with `none` representing `X_2`. -/
noncomputable def exampleTwoPhi : SetPoly (Option Empty) (Fin 4) :=
  (SetPoly.ofCL (FormalCL.ofParam 0)).cplus (SetPoly.ofMonomial
    ((SetMonomial.single (FormalCL.ofParam 0)).mul (SetMonomial.single
      (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
        (FormalCL.ofVar none) (FormalCL.ofParam 2)))))
/-- Parameter-only set polynomial `φ_{X_2}` substituted for `X_2` in `exampleTwoPhi`. -/
noncomputable def exampleTwoPhiSub : SetPoly Empty (Fin 4) :=
  let E_p0p3 : FormalCL Empty (Fin 4) := FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
    (FormalCL.ofParam 0) (FormalCL.ofParam 3)
  let E_p2p3 : FormalCL Empty (Fin 4) := FormalCL.convexComb (1 / 3) (by norm_num) (by norm_num)
    (FormalCL.ofParam 2) (FormalCL.ofParam 3)
  let M1 := (SetMonomial.single (FormalCL.ofParam 1)).mul (SetMonomial.single E_p0p3)
  ((SetPoly.ofCL (FormalCL.ofParam 1)).cplus (SetPoly.ofMonomial M1)).cplus
    (SetPoly.ofMonomial (M1.mul (SetMonomial.single E_p2p3)))
/-- Expanded parameter-only target set polynomial after substituting `exampleTwoPhiSub` into
`exampleTwoPhi`. -/
noncomputable def exampleTwoTarget : SetPoly Empty (Fin 4) :=
  let F1 : FormalCL Empty (Fin 4) := FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
    (FormalCL.ofParam 1) (FormalCL.ofParam 2)
  let F2 : FormalCL Empty (Fin 4) := FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
    (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
      (FormalCL.ofParam 0) (FormalCL.ofParam 3)) (FormalCL.ofParam 2)
  let F3 : FormalCL Empty (Fin 4) := FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
    (FormalCL.convexComb (1 / 3) (by norm_num) (by norm_num)
      (FormalCL.ofParam 2) (FormalCL.ofParam 3)) (FormalCL.ofParam 2)
  let M1 := (SetMonomial.single (FormalCL.ofParam 0)).mul (SetMonomial.single F1)
  let M2 := M1.mul (SetMonomial.single F2); let M3 := M2.mul (SetMonomial.single F3)
  (((SetPoly.ofCL (FormalCL.ofParam 0)).cplus (SetPoly.ofMonomial M1)).cplus
    (SetPoly.ofMonomial M2)).cplus (SetPoly.ofMonomial M3)
/-- Convex-hull equivalence between `substPoly exampleTwoPhi exampleTwoPhiSub` and
`exampleTwoTarget`. -/
theorem evalPoly_substPoly_exampleTwoPhi_sameConvexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → Set V) :
    SameConvexHull (evalPoly (substPoly exampleTwoPhi exampleTwoPhiSub) Empty.elim P)
      (evalPoly exampleTwoTarget Empty.elim P) := by
  let Xopt : Option Empty → ConvexSubset V := fun _ ↦ ⊥
  have hEmpty : (fun v : Empty ↦ (Xopt (some v) : Set V)) = Empty.elim := by ext v; exact v.elim
  rw [← hEmpty]
  refine (evalPoly_substPoly_sameConvexHull exampleTwoPhi exampleTwoPhiSub Xopt P).symm.trans ?_
  rw [hEmpty]
  have hev_phi : evalPoly exampleTwoPhi
      (fun w ↦ (substAssign Xopt P exampleTwoPhiSub w : Set V)) P =
      P 0 ∪ posGeomJoin (P 0) ((1 / 2 : ℝ) • convexHull ℝ
        (evalPoly exampleTwoPhiSub Empty.elim P) + (1 / 2 : ℝ) • P 2) := by
    rw [exampleTwoPhi, evalPoly_param_cplus_half (fun heq ↦ by
      have h1 := congrArg (fun E ↦ E.coeff (.inr 0)) heq
      simp [FormalCL.coeff_ofParam_inr_of_ne (by decide : (0 : Fin 4) ≠ 2)] at h1),
      evalCL_ofParam, substAssign_none, ConvexSubset.coe_ofHull, hEmpty]
  rw [hev_phi]; set B_03 := (1 / 2 : ℝ) • P 0 + (1 / 2 : ℝ) • P 3
  set C_23 := (1 / 3 : ℝ) • P 2 + (2 / 3 : ℝ) • P 3
  have hB := evalCL_half_same (Y := (Empty.elim : Empty → Set V)) (P := P)
    (by rw [evalCL_ofParam] : SameConvexHull (evalCL (FormalCL.ofParam 0) _ P) (P 0))
    (by rw [evalCL_ofParam] : SameConvexHull (evalCL (FormalCL.ofParam 3) _ P) (P 3))
  have hC : SameConvexHull (evalCL (FormalCL.convexComb (1 / 3) (by norm_num) (by norm_num)
      (FormalCL.ofParam 2) (FormalCL.ofParam 3) : FormalCL Empty (Fin 4)) Empty.elim P) C_23 := by
    refine (evalCL_convexComb_sameConvexHull (ρ := 1 / 3) (by norm_num) (by norm_num)
      _ _ (Empty.elim : Empty → Set V) P).trans ?_
    rw [evalCL_ofParam, evalCL_ofParam, show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num]
  have hev_X2 : SameConvexHull (evalPoly exampleTwoPhiSub Empty.elim P)
      ((P 1 ∪ posGeomJoin (P 1) B_03) ∪ posGeomJoin (posGeomJoin (P 1) B_03) C_23) := by
    rw [exampleTwoPhiSub, evalPoly_cplus, evalPoly_cplus, evalPoly_ofCL, evalCL_ofParam,
      evalPoly_ofMonomial, evalPoly_ofMonomial]
    have hm0 : SameConvexHull (evalMonomial (SetMonomial.single (FormalCL.ofParam (1 : Fin 4)))
        Empty.elim P) (P 1) := by rw [evalMonomial_single, evalCL_ofParam]
    have hm1 := evalMonomial_mul_single_same hm0 hB
    exact ((SameConvexHull.refl (P 1)).union hm1).union (evalMonomial_mul_single_same hm1 hC)
  set G1 := (1 / 2 : ℝ) • P 1 + (1 / 2 : ℝ) • P 2; set G2 := (1 / 2 : ℝ) • B_03 + (1 / 2 : ℝ) • P 2
  set G3 := (1 / 2 : ℝ) • C_23 + (1 / 2 : ℝ) • P 2
  refine (SameConvexHull.trans
    (B := ((P 0 ∪ posGeomJoin (P 0) G1) ∪ posGeomJoin (posGeomJoin (P 0) G1) G2) ∪
      posGeomJoin (posGeomJoin (posGeomJoin (P 0) G1) G2) G3)
    (((SameConvexHull.refl (P 0)).union ((SameConvexHull.refl (P 0)).posGeomJoin
      ((((sameConvexHull_convexHull_left _).trans hev_X2).smul (1 / 2 : ℝ)).add
        (.refl _)))).trans ?_) ?_)
  · rw [smul_set_union, smul_set_union, add_union_left_set, add_union_left_set,
      smul_posGeomJoin, smul_posGeomJoin, smul_posGeomJoin,
      posGeomJoin_union_right, posGeomJoin_union_right, ← union_assoc, ← union_assoc]
    have h2 : SameConvexHull (posGeomJoin (P 0)
        (posGeomJoin ((1 / 2 : ℝ) • P 1) ((1 / 2 : ℝ) • B_03) + (1 / 2 : ℝ) • P 2))
        (posGeomJoin (posGeomJoin (P 0) G1) G2) :=
      ((SameConvexHull.refl (P 0)).posGeomJoin (posGeomJoin_add_sameConvexHull _ _ _)).trans
        (by rw [posGeomJoin_assoc])
    have h3 : SameConvexHull (posGeomJoin (P 0) (posGeomJoin (posGeomJoin ((1 / 2 : ℝ) • P 1)
          ((1 / 2 : ℝ) • B_03)) ((1 / 2 : ℝ) • C_23) + (1 / 2 : ℝ) • P 2))
        (posGeomJoin (posGeomJoin (posGeomJoin (P 0) G1) G2) G3) := by
      refine ((SameConvexHull.refl (P 0)).posGeomJoin
        ((posGeomJoin_add_sameConvexHull _ _ _).trans
          ((posGeomJoin_add_sameConvexHull _ _ _).posGeomJoin (.refl G3)))).trans ?_
      rw [posGeomJoin_assoc, posGeomJoin_assoc]
    exact (((SameConvexHull.refl (P 0)).union (.refl _)).union h2).union h3
  · rw [exampleTwoTarget, evalPoly_cplus, evalPoly_cplus, evalPoly_cplus, evalPoly_ofCL,
      evalCL_ofParam, evalPoly_ofMonomial, evalPoly_ofMonomial, evalPoly_ofMonomial]
    have hP2 : SameConvexHull (evalCL (FormalCL.ofParam 2 : FormalCL Empty (Fin 4))
        Empty.elim P) (P 2) := by rw [evalCL_ofParam]
    have hF1 := evalCL_half_same (by rw [evalCL_ofParam] :
      SameConvexHull (evalCL (FormalCL.ofParam 1) Empty.elim P) (P 1)) hP2
    have hF2 := evalCL_half_same hB hP2; have hF3 := evalCL_half_same hC hP2
    have hm0 : SameConvexHull (evalMonomial (SetMonomial.single (FormalCL.ofParam (0 : Fin 4)))
        Empty.elim P) (P 0) := by rw [evalMonomial_single, evalCL_ofParam]
    have hm1 := evalMonomial_mul_single_same hm0 hF1
    have hm2 := evalMonomial_mul_single_same hm1 hF2
    exact ((((SameConvexHull.refl (P 0)).union hm1.symm).union hm2.symm).union
      (evalMonomial_mul_single_same hm2 hF3).symm)
private noncomputable def runningExampleCand {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P₀ P₁ P₂ P₃ : Set V) : Set V :=
  P₀ ∪ posGeomJoin P₀ ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂) ∪
    posGeomJoin (posGeomJoin P₀ ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂))
      ((2 / 3 : ℝ) • P₂ + (1 / 3 : ℝ) • P₃)
private lemma runningExample_lower_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X₀ X₁ P₀ P₁ P₂ P₃ : Set V} (hX₀ : Convex ℝ X₀)
    (h0 : P₀ ∪ posGeomJoin X₀ ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • P₂) ⊆ X₀)
    (h1 : P₁ ∪ posGeomJoin X₁ ((1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • P₃) ⊆ X₁) :
    convexHull ℝ (runningExampleCand P₀ P₁ P₂ P₃) ⊆ X₀ := by
  rcases union_subset_iff.mp h0 with ⟨hP₀, hJ₀⟩; rcases union_subset_iff.mp h1 with ⟨hP₁, hJ₁⟩
  set B₀ := (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂; set C₀ := (2 / 3 : ℝ) • P₂ + (1 / 3 : ℝ) • P₃
  refine convexHull_min (union_subset (union_subset hP₀ ?_) ?_) hX₀
  · exact (posGeomJoin_mono hP₀ (Set.add_subset_add (Set.smul_set_mono hP₁) Subset.rfl)).trans hJ₀
  · have hX₁_sub := (posGeomJoin_mono hP₁ Subset.rfl).trans hJ₁
    have hstep1 := (posGeomJoin_mono Subset.rfl
      (Set.add_subset_add (Set.smul_set_mono hX₁_sub) Subset.rfl)).trans hJ₀
    have hlin : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • P₃) + (1 / 2 : ℝ) • P₂ =
        (1 / 4 : ℝ) • X₀ + (1 - 1 / 4 : ℝ) • C₀ := by
      simp only [C₀, smul_add_distrib_set, smul_smul]; norm_num; abel
    have hsame : SameConvexHull
        (posGeomJoin X₀ ((1 / 2 : ℝ) • posGeomJoin P₁ ((1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • P₃) +
          (1 / 2 : ℝ) • P₂))
        (posGeomJoin ((1 / 4 : ℝ) • X₀ + (1 - 1 / 4 : ℝ) • C₀) (posGeomJoin X₀ B₀)) := by
      rw [smul_posGeomJoin]
      refine ((SameConvexHull.refl X₀).posGeomJoin (posGeomJoin_add_sameConvexHull _ _ _)).trans ?_
      rw [hlin, show posGeomJoin X₀ (posGeomJoin B₀ ((1 / 4 : ℝ) • X₀ + (1 - 1 / 4 : ℝ) • C₀)) =
        posGeomJoin ((1 / 4 : ℝ) • X₀ + (1 - 1 / 4 : ℝ) • C₀) (posGeomJoin X₀ B₀) by ac_rfl]
    rw [subset_iff_of_sameConvexHull hX₀ hsame,
      subset_smul_add_posGeomJoin_iff hX₀ (by norm_num) (by norm_num),
      show posGeomJoin (posGeomJoin X₀ C₀) (posGeomJoin X₀ B₀) =
        posGeomJoin (posGeomJoin (posGeomJoin X₀ X₀) B₀) C₀ by ac_rfl,
      posGeomJoin_self_of_convex hX₀] at hstep1
    exact (posGeomJoin_mono (posGeomJoin_mono hP₀ Subset.rfl) Subset.rfl).trans hstep1
private lemma runningExample_is_solution {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P₀ P₁ P₂ P₃ : Set V) :
    P₀ ∪ posGeomJoin (convexHull ℝ (runningExampleCand P₀ P₁ P₂ P₃))
      ((1 / 2 : ℝ) • convexHull ℝ (runningExampleCand P₁ P₀ P₃ P₂) + (1 / 2 : ℝ) • P₂) ⊆
      convexHull ℝ (runningExampleCand P₀ P₁ P₂ P₃) := by
  set S₀ := runningExampleCand P₀ P₁ P₂ P₃; set S₁ := runningExampleCand P₁ P₀ P₃ P₂
  set U₀ := convexHull ℝ S₀; have hU₀ : Convex ℝ U₀ := convex_convexHull ℝ S₀
  set B₀ := (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂; set C₀ := (2 / 3 : ℝ) • P₂ + (1 / 3 : ℝ) • P₃
  set B₁ := (1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₃; set C₁ := (2 / 3 : ℝ) • P₃ + (1 / 3 : ℝ) • P₂
  have hP₀U : P₀ ⊆ U₀ := (subset_union_left.trans subset_union_left).trans (subset_convexHull ℝ S₀)
  have hP₀B₀ : posGeomJoin P₀ B₀ ⊆ U₀ :=
    (subset_union_right.trans subset_union_left).trans (subset_convexHull ℝ S₀)
  have hP₀B₀C₀ : posGeomJoin (posGeomJoin P₀ B₀) C₀ ⊆ U₀ :=
    subset_union_right.trans (subset_convexHull ℝ S₀)
  have hBB := (SameConvexHull.refl P₀).posGeomJoin (posGeomJoin_self_sameConvexHull B₀)
  have hU₀B₀ : posGeomJoin U₀ B₀ ⊆ U₀ := by
    rw [subset_iff_of_sameConvexHull hU₀
      ((sameConvexHull_convexHull_left S₀).posGeomJoin (.refl B₀))]
    dsimp only [S₀, runningExampleCand]
    rw [posGeomJoin_union_left, posGeomJoin_union_left, union_subset_iff, union_subset_iff]
    refine ⟨⟨hP₀B₀, by rw [← posGeomJoin_assoc]; rwa [subset_iff_of_sameConvexHull hU₀ hBB]⟩, ?_⟩
    rw [show posGeomJoin (posGeomJoin (posGeomJoin P₀ B₀) C₀) B₀ =
      posGeomJoin (posGeomJoin P₀ (posGeomJoin B₀ B₀)) C₀ by ac_rfl]
    rwa [subset_iff_of_sameConvexHull hU₀ (hBB.posGeomJoin (.refl C₀))]
  have hU₀B₀C₀ : posGeomJoin U₀ (posGeomJoin B₀ C₀) ⊆ U₀ := by
    rw [subset_iff_of_sameConvexHull hU₀
      ((sameConvexHull_convexHull_left S₀).posGeomJoin (.refl _))]
    dsimp only [S₀, runningExampleCand]
    rw [posGeomJoin_union_left, posGeomJoin_union_left, union_subset_iff, union_subset_iff]
    refine ⟨⟨posGeomJoin_assoc P₀ B₀ C₀ ▸ hP₀B₀C₀, ?_⟩, ?_⟩
    · rw [show posGeomJoin (posGeomJoin P₀ B₀) (posGeomJoin B₀ C₀) =
        posGeomJoin (posGeomJoin P₀ (posGeomJoin B₀ B₀)) C₀ by ac_rfl]
      rwa [subset_iff_of_sameConvexHull hU₀ (hBB.posGeomJoin (.refl C₀))]
    · rw [show posGeomJoin (posGeomJoin (posGeomJoin P₀ B₀) C₀) (posGeomJoin B₀ C₀) =
        posGeomJoin (posGeomJoin P₀ (posGeomJoin B₀ B₀)) (posGeomJoin C₀ C₀) by ac_rfl]
      rwa [subset_iff_of_sameConvexHull hU₀ (hBB.posGeomJoin (posGeomJoin_self_sameConvexHull C₀))]
  refine union_subset hP₀U ?_
  rw [subset_iff_of_sameConvexHull hU₀ ((SameConvexHull.refl U₀).posGeomJoin
    (((sameConvexHull_convexHull_left S₁).smul (1 / 2 : ℝ)).add (.refl _)))]
  dsimp only [S₁, runningExampleCand]
  rw [smul_set_union, smul_set_union, add_union_left_set, add_union_left_set,
    posGeomJoin_union_right, posGeomJoin_union_right, union_subset_iff, union_subset_iff]
  have hD₀_sub : (1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • P₂ ⊆ posGeomJoin U₀ C₀ := by
    rw [show (1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • P₂ = (1 / 4 : ℝ) • P₀ + (1 - 1 / 4 : ℝ) • C₀ by
      simp only [B₁, C₀, smul_add_distrib_set, smul_smul]; norm_num; abel]
    intro z hz; rcases Set.mem_add.mp hz with ⟨_, ⟨p, hp, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    rw [mem_posGeomJoin_iff]; exact ⟨1 / 4, by norm_num, by norm_num, p, hP₀U hp, c, hc, rfl⟩
  refine ⟨⟨hU₀B₀, ?_⟩, ?_⟩
  · rw [smul_posGeomJoin, subset_iff_of_sameConvexHull hU₀
      ((SameConvexHull.refl U₀).posGeomJoin (posGeomJoin_add_sameConvexHull _ _ _))]
    refine (posGeomJoin_mono Subset.rfl (posGeomJoin_mono Subset.rfl hD₀_sub)).trans ?_
    rw [show posGeomJoin U₀ (posGeomJoin B₀ (posGeomJoin U₀ C₀)) =
      posGeomJoin (posGeomJoin U₀ U₀) (posGeomJoin B₀ C₀) by ac_rfl,
      posGeomJoin_self_of_convex hU₀]; exact hU₀B₀C₀
  · rw [smul_posGeomJoin, smul_posGeomJoin]
    have hC₁_same : SameConvexHull ((1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • P₂) C₀ := by
      have hp2_same : SameConvexHull ((1 / 6 : ℝ) • P₂ + (1 / 2 : ℝ) • P₂) ((2 / 3 : ℝ) • P₂) :=
        (((sameConvexHull_convexHull_right P₂).smul (1 / 6 : ℝ)).add
          ((sameConvexHull_convexHull_right P₂).smul (1 / 2 : ℝ))).trans (by
          rw [← (convex_convexHull ℝ P₂).add_smul (by norm_num) (by norm_num),
            show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num]
          exact (sameConvexHull_convexHull_left P₂).smul (2 / 3 : ℝ))
      dsimp only [C₀]; rw [show (1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • P₂ =
          (1 / 3 : ℝ) • P₃ + ((1 / 6 : ℝ) • P₂ + (1 / 2 : ℝ) • P₂) by
          simp only [C₁, smul_add_distrib_set, smul_smul]; norm_num; abel,
        add_comm ((2 / 3 : ℝ) • P₂) ((1 / 3 : ℝ) • P₃)]
      exact (SameConvexHull.refl _).add hp2_same
    rw [subset_iff_of_sameConvexHull hU₀ ((SameConvexHull.refl U₀).posGeomJoin
      ((posGeomJoin_add_sameConvexHull _ _ _).trans
        ((posGeomJoin_add_sameConvexHull _ _ _).posGeomJoin hC₁_same)))]
    refine (posGeomJoin_mono Subset.rfl
      (posGeomJoin_mono (posGeomJoin_mono Subset.rfl hD₀_sub) Subset.rfl)).trans ?_
    rw [show posGeomJoin U₀ (posGeomJoin (posGeomJoin B₀ (posGeomJoin U₀ C₀)) C₀) =
      posGeomJoin (posGeomJoin U₀ U₀) (posGeomJoin B₀ (posGeomJoin C₀ C₀)) by ac_rfl,
      posGeomJoin_self_of_convex hU₀]
    rwa [subset_iff_of_sameConvexHull hU₀ ((SameConvexHull.refl U₀).posGeomJoin
      ((SameConvexHull.refl B₀).posGeomJoin (posGeomJoin_self_sameConvexHull C₀)))]
private lemma smallestSol_runningExample_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → Set V) : smallestSol runningExampleSystem P = fun i ↦
      if i = 0 then ConvexSubset.ofHull (runningExampleCand (P 0) (P 1) (P 2) (P 3))
      else ConvexSubset.ofHull (runningExampleCand (P 1) (P 0) (P 3) (P 2)) := by
  let Xcand : Fin 2 → ConvexSubset V := fun i ↦
    if i = 0 then ConvexSubset.ofHull (runningExampleCand (P 0) (P 1) (P 2) (P 3))
    else ConvexSubset.ofHull (runningExampleCand (P 1) (P 0) (P 3) (P 2))
  have hmem : Xcand ∈ solutions runningExampleSystem P := by
    rw [mem_solutions_iff, isSolution_iff]; rintro ⟨_ | _ | n, hn⟩
    · change evalPoly (runningExampleSystem 0) (fun w ↦ (Xcand w : Set V)) P ⊆ (Xcand 0 : Set V)
      rw [runningExampleSystem, evalPoly_runningExample_row (by decide : (0 : Fin 2) ≠ 1) 0 2
        (fun w ↦ (Xcand w : Set V)) P]
      simpa [Xcand] using runningExample_is_solution (P 0) (P 1) (P 2) (P 3)
    · change evalPoly (runningExampleSystem 1) (fun w ↦ (Xcand w : Set V)) P ⊆ (Xcand 1 : Set V)
      rw [runningExampleSystem, evalPoly_runningExample_row (by decide : (1 : Fin 2) ≠ 0) 1 3
        (fun w ↦ (Xcand w : Set V)) P]
      simpa [Xcand] using runningExample_is_solution (P 1) (P 0) (P 3) (P 2)
    · omega
  refine le_antisymm (smallestSol_le hmem) ?_
  set S := smallestSol runningExampleSystem P
  have hS := isSolution_iff.mp
    (mem_solutions_iff.mp (smallestSol_mem_solutions runningExampleSystem P))
  have hS0 : P 0 ∪ posGeomJoin (S 0 : Set V) ((1 / 2 : ℝ) • (S 1 : Set V) + (1 / 2 : ℝ) • P 2) ⊆
      (S 0 : Set V) := by
    have h0 := hS 0
    rwa [runningExampleSystem, evalPoly_runningExample_row (by decide : (0 : Fin 2) ≠ 1) 0 2
      (fun w ↦ (S w : Set V)) P] at h0
  have hS1 : P 1 ∪ posGeomJoin (S 1 : Set V) ((1 / 2 : ℝ) • (S 0 : Set V) + (1 / 2 : ℝ) • P 3) ⊆
      (S 1 : Set V) := by
    have h1 := hS 1
    rwa [runningExampleSystem, evalPoly_runningExample_row (by decide : (1 : Fin 2) ≠ 0) 1 3
      (fun w ↦ (S w : Set V)) P] at h1
  rintro ⟨_ | _ | n, hn⟩
  · exact runningExample_lower_bound (S 0).convex hS0 hS1
  · exact runningExample_lower_bound (S 1).convex hS1 hS0
  · omega
/-- Closed-form expression for `(smallestSol runningExampleSystem P 0 : Set V)`. -/
theorem smallestSol_runningExampleSystem_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → Set V) : ((smallestSol runningExampleSystem P 0 : ConvexSubset V) : Set V) =
      convexHull ℝ (P 0 ∪ posGeomJoin (P 0) ((1 / 2 : ℝ) • P 1 + (1 / 2 : ℝ) • P 2) ∪
        posGeomJoin (posGeomJoin (P 0) ((1 / 2 : ℝ) • P 1 + (1 / 2 : ℝ) • P 2))
          ((2 / 3 : ℝ) • P 2 + (1 / 3 : ℝ) • P 3)) := by rw [smallestSol_runningExample_eq]; rfl
/-- Closed-form expression for `(smallestSol runningExampleSystem P 1 : Set V)`. -/
theorem smallestSol_runningExampleSystem_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → Set V) : ((smallestSol runningExampleSystem P 1 : ConvexSubset V) : Set V) =
      convexHull ℝ (P 1 ∪ posGeomJoin (P 1) ((1 / 2 : ℝ) • P 0 + (1 / 2 : ℝ) • P 3) ∪
        posGeomJoin (posGeomJoin (P 1) ((1 / 2 : ℝ) • P 0 + (1 / 2 : ℝ) • P 3))
          ((2 / 3 : ℝ) • P 3 + (1 / 3 : ℝ) • P 2)) := by rw [smallestSol_runningExample_eq]; rfl
/-- Connection between `gaussianElim runningExampleSystem 0` and the closed-form solution. -/
theorem convexHull_evalPoly_gaussianElim_runningExampleSystem_zero {V : Type*} [AddCommGroup V]
    [Module ℝ V] (P : Fin 4 → Set V) :
    convexHull ℝ (evalPoly (gaussianElim runningExampleSystem 0) Empty.elim P) =
      convexHull ℝ (P 0 ∪ posGeomJoin (P 0) ((1 / 2 : ℝ) • P 1 + (1 / 2 : ℝ) • P 2) ∪
        posGeomJoin (posGeomJoin (P 0) ((1 / 2 : ℝ) • P 1 + (1 / 2 : ℝ) • P 2))
          ((2 / 3 : ℝ) • P 2 + (1 / 3 : ℝ) • P 3)) := by
  rw [← smallestSol_eq_convexHull_evalPoly_gaussianElim, smallestSol_runningExampleSystem_zero]
/-- Connection between `gaussianElim runningExampleSystem 1` and the closed-form solution. -/
theorem convexHull_evalPoly_gaussianElim_runningExampleSystem_one {V : Type*} [AddCommGroup V]
    [Module ℝ V] (P : Fin 4 → Set V) :
    convexHull ℝ (evalPoly (gaussianElim runningExampleSystem 1) Empty.elim P) =
      convexHull ℝ (P 1 ∪ posGeomJoin (P 1) ((1 / 2 : ℝ) • P 0 + (1 / 2 : ℝ) • P 3) ∪
        posGeomJoin (posGeomJoin (P 1) ((1 / 2 : ℝ) • P 0 + (1 / 2 : ℝ) • P 3))
          ((2 / 3 : ℝ) • P 3 + (1 / 3 : ℝ) • P 2)) := by
  rw [← smallestSol_eq_convexHull_evalPoly_gaussianElim, smallestSol_runningExampleSystem_one]
end RunningExample
end Convex
end Papers.arxiv_2608_07794

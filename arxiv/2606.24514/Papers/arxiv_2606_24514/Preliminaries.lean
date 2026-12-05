module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_24514.Defs
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.CAD.Partition
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Preliminaries: Arithmetic Semialgebraicity, Sublevel Integrals, and Adapted CADs

This module formalizes the core definitions and existence theorems of Section 2 (`sections/cad.tex`)
of *Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition*
(`arXiv:2606.24514v1`) under standard Lean axioms, building on `Papers.arxiv_2606_24514.Defs`:

1. **Proposition 1 and hypograph semialgebraicity**:
   single-division rational normal form (`ArithExpr.eval_eq_div_toFraction`), sign decomposition
   (`setOf_div_lt_zero_eq`), semialgebraicity of division (`isSemialgebraicMap_div`) and arbitrary
   radical-free arithmetic expressions (`ArithExpr.isSemialgebraicMap_eval`,
   `isSemialgebraic_setOf_arithExpr_lt_zero`), and semialgebraicity of joint sublevel hypographs
   in the `TauCeti.IsCAD (k + 1)` coordinate order (`jointInput` / `jointThreshold`).
2. **General joint sublevel CDF integral**:
   `jointSublevelCdf` and `prodDensity` (with the four independent binary density formulas
   `\label{eq:independent}` proved in `Papers.arxiv_2606_24514.IndependentDensities`).
3. **Adapted cylindrical algebraic decompositions**:
   `IsCADAdaptedToSets`, `IsCADAdaptedToPolys`, and existence of adapted CADs for finite families
   of polynomials and semialgebraic sets (`exists_isCADAdaptedToPolys`, `exists_isCADAdaptedToSets`,
   `exists_isCADAdaptedToArithExprSublevel`). The explicit unit-disk CAD of Example 1 / Figure 1
   is in `Papers.arxiv_2606_24514.UnitDiskCAD`.

## Main declarations

- `Papers.arxiv_2606_24514.ArithExpr.eval_toMvPolynomial`,
  `Papers.arxiv_2606_24514.ArithExpr.eval_eq_div_toFraction`,
  `Papers.arxiv_2606_24514.isSemialgebraicMap_div`,
  `Papers.arxiv_2606_24514.ArithExpr.isSemialgebraicMap_eval`,
  `Papers.arxiv_2606_24514.isSemialgebraic_setOf_arithExpr_lt_zero`,
  `Papers.arxiv_2606_24514.isSemialgebraic_setOf_denomNonzero_and_arithExpr_lt_jointThreshold`:
  rational normal form and semialgebraicity of arithmetic sublevel sets and joint hypographs.
- `Papers.arxiv_2606_24514.jointSublevelCdf`, `Papers.arxiv_2606_24514.prodDensity`:
  general sublevel CDF integral and product density.
- `Papers.arxiv_2606_24514.IsCADAdaptedToSets`,
  `Papers.arxiv_2606_24514.IsCADAdaptedToPolys`,
  `Papers.arxiv_2606_24514.exists_isCADAdaptedToPolys`,
  `Papers.arxiv_2606_24514.exists_isCADAdaptedToSets`: adapted CAD predicates and existence.

## Source correspondence

- Section 2 (`\label{sec:prelim}` in `sections/cad.tex`):
  - General sublevel CDF integral (`\label{eq:general_integral}`, line 27): `jointSublevelCdf`,
    `prodDensity`.
  - Proposition 1 (`\label{prop:division_free}`, lines 34–45):
    `ArithExpr.eval_eq_div_toFraction`, `setOf_div_lt_zero_eq`,
    `isSemialgebraic_setOf_toFraction_lt_zero`, `isSemialgebraicMap_div`,
    `ArithExpr.isSemialgebraicMap_eval`, `isSemialgebraic_setOf_arithExpr_lt_zero`.
  - Cylindrical algebraic decomposition and adapted CADs (lines 47–77):
    `IsCADAdaptedToSets`, `IsCADAdaptedToPolys`, `isCADAdaptedToSets_iff_subset_or_disjoint`,
    `exists_isCADAdaptedToPolys`, `exists_isCADAdaptedToSets`,
    `exists_isCADAdaptedToArithExprSublevel`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory MvPolynomial Set
open scoped ENNReal

namespace Papers.arxiv_2606_24514

variable {k n : ℕ}

/-! ### Proposition 1: Rational normal form and semialgebraicity of arithmetic expressions -/

namespace ArithExpr

/-- On any polynomial arithmetic expression `e.IsPolynomial`, evaluating `e.toMvPolynomial`
agrees with `e.eval`. -/
theorem eval_toMvPolynomial {e : ArithExpr k} (he : e.IsPolynomial) (x : Fin k → ℝ) :
    MvPolynomial.eval x e.toMvPolynomial = e.eval x := by
  induction e with
  | var i => simp
  | const c => simp
  | add e₁ e₂ ih₁ ih₂ =>
    rw [isPolynomial_add] at he
    simp [ih₁ he.1, ih₂ he.2]
  | sub e₁ e₂ ih₁ ih₂ =>
    rw [isPolynomial_sub] at he
    simp [ih₁ he.1, ih₂ he.2]
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [isPolynomial_mul] at he
    simp [ih₁ he.1, ih₂ he.2]
  | div e₁ e₂ => exact False.elim ((not_isPolynomial_div e₁ e₂) he)

/-- Every polynomial expression satisfies `DenomNonzero` at every point `x`. -/
theorem IsPolynomial.denomNonzero {e : ArithExpr k} (he : e.IsPolynomial) (x : Fin k → ℝ) :
    e.DenomNonzero x := by
  induction e with
  | var _ => simp
  | const _ => simp
  | add _ _ ih₁ ih₂ =>
    rw [isPolynomial_add] at he
    exact (denomNonzero_add _ _ _).mpr ⟨ih₁ he.1, ih₂ he.2⟩
  | sub _ _ ih₁ ih₂ =>
    rw [isPolynomial_sub] at he
    exact (denomNonzero_sub _ _ _).mpr ⟨ih₁ he.1, ih₂ he.2⟩
  | mul _ _ ih₁ ih₂ =>
    rw [isPolynomial_mul] at he
    exact (denomNonzero_mul _ _ _).mpr ⟨ih₁ he.1, ih₂ he.2⟩
  | div e₁ e₂ => exact False.elim ((not_isPolynomial_div e₁ e₂) he)

private theorem toFraction_spec {e : ArithExpr k} {x : Fin k → ℝ} (h : e.DenomNonzero x) :
    MvPolynomial.eval x e.toFraction.2 ≠ 0 ∧
      e.eval x = MvPolynomial.eval x e.toFraction.1 / MvPolynomial.eval x e.toFraction.2 := by
  induction e with
  | var i => simp
  | const c => simp
  | add e₁ e₂ ih₁ ih₂ =>
    rw [denomNonzero_add] at h
    obtain ⟨hd₁, he₁⟩ := ih₁ h.1
    obtain ⟨hd₂, he₂⟩ := ih₂ h.2
    refine ⟨by simp [hd₁, hd₂], ?_⟩
    simp only [eval_add, toFraction_add, map_add, map_mul, he₁, he₂]
    rw [div_add_div _ _ hd₁ hd₂]
    ring
  | sub e₁ e₂ ih₁ ih₂ =>
    rw [denomNonzero_sub] at h
    obtain ⟨hd₁, he₁⟩ := ih₁ h.1
    obtain ⟨hd₂, he₂⟩ := ih₂ h.2
    refine ⟨by simp [hd₁, hd₂], ?_⟩
    simp only [eval_sub, toFraction_sub, map_sub, map_mul, he₁, he₂]
    rw [div_sub_div _ _ hd₁ hd₂]
    ring
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [denomNonzero_mul] at h
    obtain ⟨hd₁, he₁⟩ := ih₁ h.1
    obtain ⟨hd₂, he₂⟩ := ih₂ h.2
    refine ⟨by simp [hd₁, hd₂], ?_⟩
    simp only [eval_mul, toFraction_mul, map_mul, he₁, he₂]
    exact div_mul_div_comm _ _ _ _
  | div e₁ e₂ ih₁ ih₂ =>
    rw [denomNonzero_div] at h
    obtain ⟨hd₁, he₁⟩ := ih₁ h.1
    obtain ⟨_, he₂⟩ := ih₂ h.2.1
    have hn₂ : MvPolynomial.eval x e₂.toFraction.1 ≠ 0 := by
      intro hzero
      apply h.2.2
      rw [he₂, hzero, zero_div]
    refine ⟨by simp [hd₁, hn₂], ?_⟩
    simp only [eval_div, toFraction_div, map_mul, he₁, he₂]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]

/-- At any point `x` where all divisor subterms of `e` are nonzero, the denominator polynomial
`e.toFraction.2` of the single-division normal form evaluates to a nonzero real number. -/
theorem DenomNonzero.toFraction_snd_ne_zero {e : ArithExpr k} {x : Fin k → ℝ}
    (h : e.DenomNonzero x) : MvPolynomial.eval x e.toFraction.2 ≠ 0 :=
  (toFraction_spec h).1

/-- At any point `x` where all divisor subterms of `e` are nonzero, `e.eval x` equals the quotient
of the numerator and denominator polynomials of `e.toFraction`. -/
theorem eval_eq_div_toFraction {e : ArithExpr k} {x : Fin k → ℝ} (h : e.DenomNonzero x) :
    e.eval x = MvPolynomial.eval x e.toFraction.1 / MvPolynomial.eval x e.toFraction.2 :=
  (toFraction_spec h).2

end ArithExpr

/-- Sign-decomposition identity for a quotient `p(x) / q(x) < 0`: a ratio of real values is
strictly negative if and only if numerator and denominator have opposite strict signs. -/
theorem setOf_div_lt_zero_eq {α : Type*} (p q : α → ℝ) :
    {x : α | p x / q x < 0} =
      {x : α | 0 < q x ∧ p x < 0} ∪ {x : α | q x < 0 ∧ 0 < p x} := by
  ext x
  simp only [mem_ofPred_eq, mem_union, div_neg_iff]
  tauto

/-- The strict negativity locus of the single-division polynomial quotient `e.toFraction` is
semialgebraic. -/
theorem isSemialgebraic_setOf_toFraction_lt_zero (e : ArithExpr k) :
    TauCeti.IsSemialgebraic
      {x : Fin k → ℝ |
        MvPolynomial.eval x e.toFraction.1 / MvPolynomial.eval x e.toFraction.2 < 0} := by
  rw [setOf_div_lt_zero_eq]
  exact ((TauCeti.isSemialgebraic_eval_pos e.toFraction.2).inter
    (TauCeti.isSemialgebraic_eval_neg e.toFraction.1)).union
    ((TauCeti.isSemialgebraic_eval_neg e.toFraction.2).inter
      (TauCeti.isSemialgebraic_eval_pos e.toFraction.1))

/-- Real division `(x₀, x₁) ↦ x₀ / x₁` on `Fin 2 → ℝ` (with `x₀ / 0 = 0`) is a semialgebraic
map. -/
theorem isSemialgebraicMap_div :
    TauCeti.IsSemialgebraicMap (fun x : Fin 2 → ℝ ↦ fun _ : Unit ↦ x 0 / x 1) := by
  rw [TauCeti.isSemialgebraicMap_def]
  have hgraph :
      Equiv.sumArrowEquivProdArrow (Fin 2) Unit ℝ ⁻¹'
          Set.univ.graphOn (fun x : Fin 2 → ℝ ↦ fun _ : Unit ↦ x 0 / x 1) =
        ({z : Fin 2 ⊕ Unit → ℝ | MvPolynomial.eval z (MvPolynomial.X (.inl 1)) = 0} ∩
          {z : Fin 2 ⊕ Unit → ℝ | MvPolynomial.eval z (MvPolynomial.X (.inr ())) = 0}) ∪
        ({z : Fin 2 ⊕ Unit → ℝ | MvPolynomial.eval z (MvPolynomial.X (.inl 1)) ≠ 0} ∩
          {z : Fin 2 ⊕ Unit → ℝ |
            MvPolynomial.eval z
              (MvPolynomial.X (.inr ()) * MvPolynomial.X (.inl 1) -
                MvPolynomial.X (.inl 0)) = 0}) := by
    ext z
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [mem_univ, Function.comp_apply, true_and, mem_union, mem_inter_iff, mem_ofPred_eq,
      eval_X, map_sub, map_mul, sub_eq_zero]
    by_cases h1 : z (.inl 1) = 0
    · simp [h1, eq_comm]
    · simp [h1, div_eq_iff h1, eq_comm]
  rw [hgraph]
  exact ((TauCeti.isSemialgebraic_eval_eq_zero _).inter
    (TauCeti.isSemialgebraic_eval_eq_zero _)).union
    ((TauCeti.isSemialgebraic_eval_ne_zero _).inter
      (TauCeti.isSemialgebraic_eval_eq_zero _))

/-- Evaluation of any radical-free arithmetic expression `e : ArithExpr k` defines a semialgebraic
map `(Fin k → ℝ) → (Unit → ℝ)`. -/
theorem ArithExpr.isSemialgebraicMap_eval (e : ArithExpr k) :
    TauCeti.IsSemialgebraicMap (fun x : Fin k → ℝ ↦ fun _ : Unit ↦ e.eval x) := by
  induction e with
  | var i =>
    simpa using TauCeti.isSemialgebraicMap_eval
      (fun _ : Unit ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℝ))
  | const c => simp [TauCeti.isSemialgebraicMap_const]
  | add e₁ e₂ ih₁ ih₂ =>
    simpa [Pi.add_def] using ih₁.add ih₂
  | sub e₁ e₂ ih₁ ih₂ =>
    simpa [Pi.sub_def] using ih₁.sub ih₂
  | mul e₁ e₂ ih₁ ih₂ =>
    simpa [Pi.mul_def] using ih₁.mul ih₂
  | div e₁ e₂ ih₁ ih₂ =>
    let pair : (Fin k → ℝ) → (Fin 2 → ℝ) := fun x ↦ Fin.cons (e₁.eval x) (fun _ ↦ e₂.eval x)
    have hpair : TauCeti.IsSemialgebraicMap pair := by
      rw [← TauCeti.isSemialgebraicOn_univ]
      refine TauCeti.IsSemialgebraicOn.pi TauCeti.isSemialgebraic_univ fun i ↦ ?_
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · simpa [pair] using TauCeti.isSemialgebraicOn_univ.mpr ih₁
      · simpa [pair] using TauCeti.isSemialgebraicOn_univ.mpr ih₂
    simpa [Function.comp_def, pair] using isSemialgebraicMap_div.comp hpair

/-- For any radical-free arithmetic expression `e(X₁, …, Xₖ)`, the strict negativity set
`{x ∈ ℝ^k | e(x) < 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_lt_zero (e : ArithExpr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.eval x < 0} := by
  simpa using e.isSemialgebraicMap_eval.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_neg (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For any radical-free arithmetic expression `e(X₁, …, Xₖ)`, the zero locus
`{x ∈ ℝ^k | e(x) = 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_eq_zero (e : ArithExpr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.eval x = 0} := by
  simpa using e.isSemialgebraicMap_eval.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_eq_zero (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For any radical-free arithmetic expression `e(X₁, …, Xₖ)`, the strict positivity set
`{x ∈ ℝ^k | 0 < e(x)}` is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_pos (e : ArithExpr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | 0 < e.eval x} := by
  simpa using e.isSemialgebraicMap_eval.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For any radical-free arithmetic expression `e(X₁, …, Xₖ)`, the nonpositivity set
`{x ∈ ℝ^k | e(x) ≤ 0}` is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_le_zero (e : ArithExpr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.eval x ≤ 0} := by
  simpa using e.isSemialgebraicMap_eval.isSemialgebraic_preimage
    (TauCeti.isSemialgebraic_eval_nonpos (MvPolynomial.X () : MvPolynomial Unit ℝ))

/-- For any radical-free arithmetic expression `e(X₁, …, Xₖ)` and threshold `t ∈ ℝ`, the strict
sublevel set `{x ∈ ℝ^k | e(x) < t}` is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_lt (e : ArithExpr k) (t : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.eval x < t} := by
  simpa [sub_lt_zero] using isSemialgebraic_setOf_arithExpr_lt_zero (e.sub (.const t))

/-- For any radical-free arithmetic expression `e(X₁, …, Xₖ)` and threshold `t ∈ ℝ`, the sublevel
set `{x ∈ ℝ^k | e(x) ≤ t}` appearing in the general CDF integral is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_le (e : ArithExpr k) (t : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.eval x ≤ t} := by
  simpa [sub_nonpos] using isSemialgebraic_setOf_arithExpr_le_zero (e.sub (.const t))

/-- The domain `{x ∈ ℝ^k | e.DenomNonzero x}` on which all divisor subterms of `e` are nonzero
is semialgebraic. -/
theorem isSemialgebraic_setOf_denomNonzero (e : ArithExpr k) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | e.DenomNonzero x} := by
  induction e with
  | var _ => simp [TauCeti.isSemialgebraic_univ]
  | const _ => simp [TauCeti.isSemialgebraic_univ]
  | add e₁ e₂ ih₁ ih₂ =>
    simpa [Set.ofPred_and] using ih₁.inter ih₂
  | sub e₁ e₂ ih₁ ih₂ =>
    simpa [Set.ofPred_and] using ih₁.inter ih₂
  | mul e₁ e₂ ih₁ ih₂ =>
    simpa [Set.ofPred_and] using ih₁.inter ih₂
  | div e₁ e₂ ih₁ ih₂ =>
    have hne : TauCeti.IsSemialgebraic {x : Fin k → ℝ | e₂.eval x ≠ 0} :=
      (isSemialgebraic_setOf_arithExpr_eq_zero e₂).compl
    simpa [Set.ofPred_and] using ih₁.inter (ih₂.inter hne)

/-- Lift of an arithmetic expression `e : ArithExpr k` in `x₀, …, xₖ₋₁` to an arithmetic expression
in `y : Fin (k + 1) → ℝ` matching the `TauCeti.IsCAD (k + 1)` coordinate order of `jointInput`,
mapping variable `i` to `(Fin.rev i).castSucc`. -/
def ArithExpr.liftJoint : ArithExpr k → ArithExpr (k + 1)
  | .var i => .var (Fin.rev i).castSucc
  | .const c => .const c
  | .add e₁ e₂ => .add e₁.liftJoint e₂.liftJoint
  | .sub e₁ e₂ => .sub e₁.liftJoint e₂.liftJoint
  | .mul e₁ e₂ => .mul e₁.liftJoint e₂.liftJoint
  | .div e₁ e₂ => .div e₁.liftJoint e₂.liftJoint

/-- Evaluating `e.liftJoint` at `y : Fin (k + 1) → ℝ` evaluates `e` at `jointInput y`. -/
@[simp, grind =]
theorem ArithExpr.eval_liftJoint (e : ArithExpr k) (y : Fin (k + 1) → ℝ) :
    e.liftJoint.eval y = e.eval (jointInput y) := by
  induction e with
  | var i => simp [liftJoint, jointInput_def]
  | const c => simp [liftJoint]
  | add e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]

/-- Nonvanishing of divisors for `e.liftJoint` at `y` is equivalent to `e.DenomNonzero` at
`jointInput y`. -/
@[simp, grind =]
theorem ArithExpr.denomNonzero_liftJoint (e : ArithExpr k) (y : Fin (k + 1) → ℝ) :
    e.liftJoint.DenomNonzero y ↔ e.DenomNonzero (jointInput y) := by
  induction e with
  | var i => simp [liftJoint]
  | const c => simp [liftJoint]
  | add e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ => simp [liftJoint, ih₁, ih₂]

/-- The strict sublevel hypograph `{y ∈ ℝ^(k + 1) | e.eval (jointInput y) < jointThreshold y}` in
the `TauCeti.IsCAD (k + 1)` coordinate order is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_lt_jointThreshold (e : ArithExpr k) :
    TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ | e.eval (jointInput y) < jointThreshold y} := by
  simpa [sub_lt_zero, jointThreshold_def] using
    isSemialgebraic_setOf_arithExpr_lt_zero (e.liftJoint.sub (.var (Fin.last k)))

/-- The non-strict sublevel hypograph `{y ∈ ℝ^(k + 1) | e.eval (jointInput y) ≤ jointThreshold y}`
in the `TauCeti.IsCAD (k + 1)` coordinate order is semialgebraic. -/
theorem isSemialgebraic_setOf_arithExpr_le_jointThreshold (e : ArithExpr k) :
    TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ | e.eval (jointInput y) ≤ jointThreshold y} := by
  simpa [sub_nonpos, jointThreshold_def] using
    isSemialgebraic_setOf_arithExpr_le_zero (e.liftJoint.sub (.var (Fin.last k)))

/-- The divisor-guarded strict sublevel hypograph
`{y ∈ ℝ^(k + 1) | e.DenomNonzero (jointInput y) ∧ e.eval (jointInput y) < jointThreshold y}` in
the `TauCeti.IsCAD (k + 1)` coordinate order is semialgebraic. -/
theorem isSemialgebraic_setOf_denomNonzero_and_arithExpr_lt_jointThreshold (e : ArithExpr k) :
    TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ |
        e.DenomNonzero (jointInput y) ∧ e.eval (jointInput y) < jointThreshold y} := by
  have hdom : TauCeti.IsSemialgebraic {y : Fin (k + 1) → ℝ | e.DenomNonzero (jointInput y)} := by
    simpa using isSemialgebraic_setOf_denomNonzero e.liftJoint
  simpa [Set.ofPred_and] using hdom.inter (isSemialgebraic_setOf_arithExpr_lt_jointThreshold e)

/-- The divisor-guarded non-strict sublevel hypograph
`{y ∈ ℝ^(k + 1) | e.DenomNonzero (jointInput y) ∧ e.eval (jointInput y) ≤ jointThreshold y}` in
the `TauCeti.IsCAD (k + 1)` coordinate order is semialgebraic. -/
theorem isSemialgebraic_setOf_denomNonzero_and_arithExpr_le_jointThreshold (e : ArithExpr k) :
    TauCeti.IsSemialgebraic
      {y : Fin (k + 1) → ℝ |
        e.DenomNonzero (jointInput y) ∧ e.eval (jointInput y) ≤ jointThreshold y} := by
  have hdom : TauCeti.IsSemialgebraic {y : Fin (k + 1) → ℝ | e.DenomNonzero (jointInput y)} := by
    simpa using isSemialgebraic_setOf_denomNonzero e.liftJoint
  simpa [Set.ofPred_and] using hdom.inter (isSemialgebraic_setOf_arithExpr_le_jointThreshold e)

/-! ### General CDF sublevel integral and product density -/

/-- Cumulative distribution function of an expression `φ : (Fin n → ℝ) → ℝ` over random variables
with joint density `f : (Fin n → ℝ) → ℝ`, given by the sublevel integral
`F(t) = ∫_{x | φ(x) ≤ t} f(x) dx`. -/
noncomputable def jointSublevelCdf (φ : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in {x : Fin n → ℝ | φ x ≤ t}, f x

/-- Explicit definitional formula for `jointSublevelCdf`. -/
@[simp, grind =]
theorem jointSublevelCdf_def (φ : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℝ) (t : ℝ) :
    jointSublevelCdf φ f t = ∫ x in {x : Fin n → ℝ | φ x ≤ t}, f x := by rfl

/-- Joint product density `f(x₁, …, xₙ) = ∏ i, fᵢ(xᵢ)` of `n` independent real random variables
with marginal densities `f i`. -/
def prodDensity (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ := ∏ i, f i (x i)

/-- Explicit definitional formula for `prodDensity`. -/
@[simp, grind =]
theorem prodDensity_def (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    prodDensity f x = ∏ i, f i (x i) := by rfl

/-! ### Cylindrical algebraic decompositions adapted to sets and polynomials -/

/-- A cylindrical algebraic decomposition `𝒞` of `ℝ^n` is *adapted to a family `T` of subsets of
`ℝ^n`* if `𝒞` is a CAD of `ℝ^n` and every member `s ∈ T` is a union of cells of `𝒞`. -/
def IsCADAdaptedToSets (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ)))
    (T : Set (Set (Fin n → ℝ))) : Prop :=
  TauCeti.IsCAD n 𝒞 ∧ ∀ s ∈ T, ∃ 𝒜 ⊆ 𝒞, s = ⋃₀ 𝒜

/-- Explicit definitional formula for `IsCADAdaptedToSets`. -/
theorem isCADAdaptedToSets_def (n : ℕ) (𝒞 T : Set (Set (Fin n → ℝ))) :
    IsCADAdaptedToSets n 𝒞 T ↔ TauCeti.IsCAD n 𝒞 ∧ ∀ s ∈ T, ∃ 𝒜 ⊆ 𝒞, s = ⋃₀ 𝒜 :=
  Iff.rfl

/-- A CAD `𝒞` is adapted to a family of sets `T` if and only if every cell `E ∈ 𝒞` is either
contained in or disjoint from each set `s ∈ T`. -/
theorem isCADAdaptedToSets_iff_subset_or_disjoint {𝒞 T : Set (Set (Fin n → ℝ))} :
    IsCADAdaptedToSets n 𝒞 T ↔
      TauCeti.IsCAD n 𝒞 ∧ ∀ s ∈ T, ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s := by
  refine ⟨fun ⟨h𝒞, hT⟩ ↦ ⟨h𝒞, fun s hs E hE ↦ ?_⟩, fun ⟨h𝒞, hT⟩ ↦ ⟨h𝒞, fun s hs ↦ ?_⟩⟩
  · obtain ⟨𝒜, h𝒜𝒞, rfl⟩ := hT s hs
    by_cases hE𝒜 : E ∈ 𝒜
    · exact Or.inl (subset_sUnion_of_mem hE𝒜)
    · refine Or.inr (disjoint_sUnion_right.mpr fun E' hE' ↦ ?_)
      exact h𝒞.isPartition.pairwiseDisjoint hE (h𝒜𝒞 hE') fun hEq ↦ hE𝒜 (hEq ▸ hE')
  · exact ⟨{E ∈ 𝒞 | E ⊆ s}, sep_subset _ _, (h𝒞.sUnion_sep_subset (hT s hs)).symm⟩

/-- A cylindrical algebraic decomposition `𝒞` of `ℝ^n` is *adapted to a family `P` of multivariate
polynomials* if `𝒞` is a CAD of `ℝ^n` and every polynomial `p ∈ P` is sign-invariant on every cell
`E ∈ 𝒞`. -/
def IsCADAdaptedToPolys (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ)))
    (P : Set (MvPolynomial (Fin n) ℝ)) : Prop :=
  TauCeti.IsCAD n 𝒞 ∧
    ∀ p ∈ P, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x p) E

/-- Explicit definitional formula for `IsCADAdaptedToPolys`. -/
theorem isCADAdaptedToPolys_def (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ)))
    (P : Set (MvPolynomial (Fin n) ℝ)) :
    IsCADAdaptedToPolys n 𝒞 P ↔
      TauCeti.IsCAD n 𝒞 ∧
        ∀ p ∈ P, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x p) E :=
  Iff.rfl

/-- Every finite family of real polynomials in `n` variables admits an adapted cylindrical
algebraic decomposition of `ℝ^n`. -/
theorem exists_isCADAdaptedToPolys (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, IsCADAdaptedToPolys n 𝒞 (F : Set (MvPolynomial (Fin n) ℝ)) :=
  TauCeti.exists_isCAD_signInvariant F

/-- If a CAD `𝒞` is adapted to a family of polynomials `P`, then it is adapted to every set
defined by sign conditions on polynomials in `P`. -/
theorem IsCADAdaptedToPolys.exists_subset_sUnion_of_sign {𝒞 : Set (Set (Fin n → ℝ))}
    {P : Set (MvPolynomial (Fin n) ℝ)} (h : IsCADAdaptedToPolys n 𝒞 P) {ι : Type*}
    (p : ι → MvPolynomial (Fin n) ℝ) (hp : ∀ i, p i ∈ P) (Φ : (ι → SignType) → Prop) :
    ∃ 𝒜 ⊆ 𝒞, {x : Fin n → ℝ | Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))} = ⋃₀ 𝒜 := by
  have hsub : ∀ E ∈ 𝒞,
      E ⊆ {x : Fin n → ℝ | Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))} ∨
        Disjoint E {x : Fin n → ℝ | Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))} :=
    fun E hE ↦ TauCeti.subset_or_disjoint_setOf_sign (fun i ↦ h.2 (p i) (hp i) E hE) Φ
  exact ⟨{E ∈ 𝒞 | E ⊆ {x | Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))}},
    sep_subset _ _, (h.1.sUnion_sep_subset hsub).symm⟩

/-- Every finite family `T` of semialgebraic subsets of `ℝ^n` admits an adapted cylindrical
algebraic decomposition of `ℝ^n`. -/
theorem exists_isCADAdaptedToSets {T : Set (Set (Fin n → ℝ))} (hTfin : T.Finite)
    (hT : ∀ s ∈ T, TauCeti.IsSemialgebraic s) :
    ∃ 𝒞, IsCADAdaptedToSets n 𝒞 T := by
  classical
  have hsign (s : T) : ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ)
      (Φ : (Fin m → SignType) → Prop),
      (s : Set (Fin n → ℝ)) = {x | Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))} :=
    (hT s.1 s.2).exists_eq_setOf_sign_eval
  choose m p Φ hΦ using hsign
  let _ : Fintype T := hTfin.fintype
  let F : Finset (MvPolynomial (Fin n) ℝ) :=
    Finset.univ.biUnion fun s : T ↦ Finset.univ.image (p s)
  obtain ⟨𝒞, h𝒞, hF⟩ := TauCeti.exists_isCAD_signInvariant F
  refine ⟨𝒞, isCADAdaptedToSets_iff_subset_or_disjoint.mpr ⟨h𝒞, fun s hs E hE ↦ ?_⟩⟩
  have hs' : s = {x | Φ ⟨s, hs⟩ fun i ↦ SignType.sign (MvPolynomial.eval x (p ⟨s, hs⟩ i))} :=
    hΦ ⟨s, hs⟩
  rw [hs']
  refine TauCeti.subset_or_disjoint_setOf_sign (fun i ↦ hF (p ⟨s, hs⟩ i) ?_ E hE) (Φ ⟨s, hs⟩)
  exact Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- Any semialgebraic subset `s ⊆ ℝ^n` admits a CAD of `ℝ^n` adapted to `{s}`. -/
theorem exists_isCADAdaptedToSets_singleton {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ 𝒞, IsCADAdaptedToSets n 𝒞 {s} :=
  exists_isCADAdaptedToSets (finite_singleton s) fun _ h ↦ (mem_singleton_iff.mp h) ▸ hs

/-- For any radical-free arithmetic expression `e : ArithExpr k`, there exists a CAD of
`ℝ^(k + 1)` adapted to the divisor-guarded strict sublevel hypograph
`{y ∈ ℝ^(k + 1) | e.DenomNonzero (jointInput y) ∧ e.eval (jointInput y) < jointThreshold y}`. -/
theorem exists_isCADAdaptedToArithExprSublevel (e : ArithExpr k) :
    ∃ 𝒞, IsCADAdaptedToSets (k + 1) 𝒞
      {{y : Fin (k + 1) → ℝ |
        e.DenomNonzero (jointInput y) ∧ e.eval (jointInput y) < jointThreshold y}} :=
  exists_isCADAdaptedToSets_singleton
    (isSemialgebraic_setOf_denomNonzero_and_arithExpr_lt_jointThreshold e)

end Papers.arxiv_2606_24514

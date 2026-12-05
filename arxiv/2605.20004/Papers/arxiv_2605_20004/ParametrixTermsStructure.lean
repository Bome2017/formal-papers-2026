module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.EllipticClassicalSymbols
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition

/-!
# Structural Expansion of Divergence-Schrödinger Parametrix Terms

Separated coefficient-expression algebra `CoeffExpr`, pure-frequency homogeneous symbols
`PureFreqHomog`, exact separated expansion of `(divSchrodClassical γ_ext q_ext).rightInverseTerms`,
uniform $C^N(\overline{\Omega})$ bounds on `CoeffExpr` factors, and exact symbol identity for
applying `divSchrodApplySchwartz` to `Op(b) w` in Lean with standard axioms for Cătălin I. Cârstea,
*"A note on several inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `CoeffExpr`, `CoeffExpr.evalExt`, `CoeffExpr.evalSOC`, `CoeffExpr.deriv`, `CoeffExpr.iterDeriv`,
  `CoeffExpr.maxOrder`, `CoeffExpr.boundVal`: differential-polynomial expressions in
  `(\gamma, \gamma^{-1}, q)` closed under coordinate differentiation, with uniform $C^N$ and
  pointwise bounds.
* `PureFreqHomog`, `rightInvExpansion`, `rightInverseTerms_eq_sum_rightInvExpansion`: exact
  separation of spatial coefficients from $(\gamma, q)$-independent frequency-homogeneous symbols
  for every parametrix term `r_k`.
* `divSchrodApplySchwartz_quantizeSchwartzValue_eq`: exact symbolic composition formula for
  $(-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) + q_{\mathrm{ext}}) \circ \mathrm{Op}(b)$ for any
  compactly spatially supported symbol $b$.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: polynomial structure and
  uniform $C^N$ control of interior parametrix terms $r_{-2-k}$ in terms of $\gamma$, $\gamma^{-1}$,
  $q$, and their derivatives.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff LineDeriv Real RealInnerProductSpace SchwartzMap

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Differential-Polynomial Coefficient Expressions in `(γ, γ⁻¹, q)` -/

section CoeffExpressions

/-- Differential-polynomial expressions in `(γ, γ⁻¹, q)` closed under coordinate derivatives. -/
inductive CoeffExpr (n : ℕ) : Type
  | const (c : ℝ) : CoeffExpr n
  | gammaDeriv (w : List (Fin n)) : CoeffExpr n
  | gammaInv : CoeffExpr n
  | potDeriv (w : List (Fin n)) : CoeffExpr n
  | add (e₁ e₂ : CoeffExpr n) : CoeffExpr n
  | smul (c : ℝ) (e : CoeffExpr n) : CoeffExpr n
  | mul (e₁ e₂ : CoeffExpr n) : CoeffExpr n

namespace CoeffExpr

/-- Ambient real evaluation of a `CoeffExpr` at global functions `γ_ext, q_ext`. -/
def evalExt {n : ℕ} (e : CoeffExpr n) (γ_ext q_ext : CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) : ℝ :=
  match e with
  | const c => c
  | gammaDeriv w => TauCeti.coordinateDeriv w γ_ext x
  | gammaInv => (γ_ext x)⁻¹
  | potDeriv w => TauCeti.coordinateDeriv w q_ext x
  | add e₁ e₂ => e₁.evalExt γ_ext q_ext x + e₂.evalExt γ_ext q_ext x
  | smul c e₁ => c * e₁.evalExt γ_ext q_ext x
  | mul e₁ e₂ => e₁.evalExt γ_ext q_ext x * e₂.evalExt γ_ext q_ext x

/-- Formal coordinate derivative `∂_{x_j}` of a `CoeffExpr`. -/
def deriv {n : ℕ} (j : Fin n) : CoeffExpr n → CoeffExpr n
  | const _ => const 0
  | gammaDeriv w => gammaDeriv (j :: w)
  | gammaInv => smul (-1) (mul (gammaDeriv [j]) (mul gammaInv gammaInv))
  | potDeriv w => potDeriv (j :: w)
  | add e₁ e₂ => add (e₁.deriv j) (e₂.deriv j)
  | smul c e₁ => smul c (e₁.deriv j)
  | mul e₁ e₂ => add (mul (e₁.deriv j) e₂) (mul e₁ (e₂.deriv j))

/-- Iterated formal coordinate derivative along `α : List (Fin n)`. -/
def iterDeriv {n : ℕ} : List (Fin n) → CoeffExpr n → CoeffExpr n
  | [], e => e
  | j :: α, e => (e.iterDeriv α).deriv j

/-- Maximum derivative order of `γ` or `q` occurring in a `CoeffExpr`. -/
def maxOrder {n : ℕ} : CoeffExpr n → ℕ
  | const _ => 0
  | gammaDeriv w => w.length
  | gammaInv => 0
  | potDeriv w => w.length
  | add e₁ e₂ => max e₁.maxOrder e₂.maxOrder
  | smul _ e₁ => e₁.maxOrder
  | mul e₁ e₂ => max e₁.maxOrder e₂.maxOrder

/-- Quantitative pointwise upper bound built from bounds `cInv` on `γ⁻¹`, `G` on `cNorm γ`, and
`Q` on `cNorm q`. -/
def boundVal {n : ℕ} (e : CoeffExpr n) (cInv G Q : ℝ) : ℝ :=
  match e with
  | const c => |c|
  | gammaDeriv _ => G
  | gammaInv => cInv
  | potDeriv _ => Q
  | add e₁ e₂ => e₁.boundVal cInv G Q + e₂.boundVal cInv G Q
  | smul c e₁ => |c| * e₁.boundVal cInv G Q
  | mul e₁ e₂ => e₁.boundVal cInv G Q * e₂.boundVal cInv G Q

theorem boundVal_nonneg {n : ℕ} (e : CoeffExpr n) {cInv G Q : ℝ}
    (hc : 0 ≤ cInv) (hG : 0 ≤ G) (hQ : 0 ≤ Q) : 0 ≤ e.boundVal cInv G Q := by
  induction e with
  | const c => exact abs_nonneg c
  | gammaDeriv _ => exact hG
  | gammaInv => exact hc
  | potDeriv _ => exact hQ
  | add e₁ e₂ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | smul c e ih => exact mul_nonneg (abs_nonneg c) ih
  | mul e₁ e₂ ih₁ ih₂ => exact mul_nonneg ih₁ ih₂

theorem contDiff_evalExt {n : ℕ} (e : CoeffExpr n) {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0) (hq : ContDiff ℝ ∞ q_ext) :
    ContDiff ℝ ∞ (e.evalExt γ_ext q_ext) := by
  induction e with
  | const c => exact contDiff_const
  | gammaDeriv w => exact hγ.coordinateDeriv w
  | gammaInv => exact hγ.inv hγ_ne
  | potDeriv w => exact hq.coordinateDeriv w
  | add e₁ e₂ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c e ih => exact contDiff_const.mul ih
  | mul e₁ e₂ ih₁ ih₂ => exact ih₁.mul ih₂

private lemma coordinateDeriv_single_eq_fderiv {n : ℕ} (f : CoordinateSpace n → ℝ)
    (j : Fin n) (x : CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] f x = fderiv ℝ f x (eVec j) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

theorem coordinateDeriv_single_evalExt {n : ℕ} (e : CoeffExpr n)
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hq : ContDiff ℝ ∞ q_ext) (j : Fin n) (x : CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (e.evalExt γ_ext q_ext) x =
      (e.deriv j).evalExt γ_ext q_ext x := by
  induction e with
  | const c =>
    rw [deriv, evalExt]
    change TauCeti.coordinateDeriv [j] (fun _ ↦ c) x = 0
    simpa using congrFun
      (TauCeti.coordinateDeriv_const c (by simp : ([j] : List (Fin n)) ≠ [])) x
  | gammaDeriv w =>
    simp only [deriv, evalExt, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  | gammaInv =>
    have hd : DifferentiableAt ℝ γ_ext x := hγ.differentiable (by simp) x
    have h0 := (hasFDerivAt_inv (hγ_ne x)).comp x hd.hasFDerivAt
    rw [coordinateDeriv_single_eq_fderiv]
    change fderiv ℝ ((fun y : ℝ ↦ y⁻¹) ∘ γ_ext) x (eVec j) = _
    rw [h0.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, deriv, evalExt, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hne := hγ_ne x
    field_simp
  | potDeriv w =>
    simp only [deriv, evalExt, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  | add e₁ e₂ ih₁ ih₂ =>
    have hd₁ := (e₁.contDiff_evalExt hγ hγ_ne hq).differentiable (by simp) x
    have hd₂ := (e₂.contDiff_evalExt hγ hγ_ne hq).differentiable (by simp) x
    rw [coordinateDeriv_single_eq_fderiv]
    change fderiv ℝ (e₁.evalExt γ_ext q_ext + e₂.evalExt γ_ext q_ext) x (eVec j) = _
    rw [fderiv_add hd₁ hd₂]
    simpa [deriv, evalExt, coordinateDeriv_single_eq_fderiv] using congrArg₂ (· + ·) ih₁ ih₂
  | smul c e ih =>
    have hd := (e.contDiff_evalExt hγ hγ_ne hq).differentiable (by simp) x
    rw [coordinateDeriv_single_eq_fderiv]
    change fderiv ℝ (fun y ↦ c * e.evalExt γ_ext q_ext y) x (eVec j) = _
    rw [fderiv_const_mul hd]
    simpa [deriv, evalExt, coordinateDeriv_single_eq_fderiv] using congrArg (c * ·) ih
  | mul e₁ e₂ ih₁ ih₂ =>
    have hd₁ := (e₁.contDiff_evalExt hγ hγ_ne hq).differentiable (by simp) x
    have hd₂ := (e₂.contDiff_evalExt hγ hγ_ne hq).differentiable (by simp) x
    rw [coordinateDeriv_single_eq_fderiv]
    change fderiv ℝ (e₁.evalExt γ_ext q_ext * e₂.evalExt γ_ext q_ext) x (eVec j) = _
    rw [fderiv_mul hd₁ hd₂]
    simp only [add_apply, smul_apply, smul_eq_mul, deriv, evalExt]
    rw [← coordinateDeriv_single_eq_fderiv (e₁.evalExt γ_ext q_ext) j x, ih₁,
      ← coordinateDeriv_single_eq_fderiv (e₂.evalExt γ_ext q_ext) j x, ih₂]
    ring

theorem coordinateDeriv_evalExt {n : ℕ} (α : List (Fin n)) (e : CoeffExpr n)
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hq : ContDiff ℝ ∞ q_ext) (x : CoordinateSpace n) :
    TauCeti.coordinateDeriv α (e.evalExt γ_ext q_ext) x =
      (e.iterDeriv α).evalExt γ_ext q_ext x := by
  induction α generalizing x with
  | nil => simp [iterDeriv]
  | cons j α ih =>
    rw [iterDeriv, TauCeti.coordinateDeriv_cons]
    have heq : TauCeti.coordinateDeriv α (e.evalExt γ_ext q_ext) =
        fun y ↦ (e.iterDeriv α).evalExt γ_ext q_ext y := funext fun y ↦ ih y
    rw [heq, ← coordinateDeriv_single_eq_fderiv]
    exact coordinateDeriv_single_evalExt (e.iterDeriv α) hγ hγ_ne hq j x

private lemma abs_coordinateDeriv_le_cNorm_of_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (f : SmoothOnClosure Ω) (w : List (Fin n))
    {M : ℕ} (hw : w.length ≤ M) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    |TauCeti.coordinateDeriv w f.eval x| ≤ f.cNorm hΩ M := by
  rw [← f.iteratedCoordDeriv_eval_of_mem w hx, SmoothOnClosure.eval_of_mem _ hx]
  refine ((f.iteratedCoordDeriv w).abs_apply_le_cNorm hΩ (M - w.length)
    ⟨x, subset_closure hx⟩).trans ?_
  exact (f.cNorm_iteratedCoordDeriv_le hΩ (M - w.length) w).trans_eq (by
    rw [Nat.sub_add_cancel hw])

theorem abs_evalExt_le_boundVal {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (e : CoeffExpr n)
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {γ_ext q_ext : CoordinateSpace n → ℝ} {x : CoordinateSpace n} (hx : x ∈ Ω)
    (hγ_eq : γ_ext =ᶠ[𝓝 x] γ.eval) (hq_eq : q_ext =ᶠ[𝓝 x] q.eval)
    {M : ℕ} (he : e.maxOrder ≤ M)
    {c₀ cInv G Q : ℝ} (hc₀ : 0 < c₀) (hγ_lo : c₀ ≤ γ.eval x) (hcInv : c₀⁻¹ ≤ cInv)
    (hG : γ.toSmooth.cNorm hΩ M ≤ G) (hQ : q.toSmooth.cNorm hΩ M ≤ Q) :
    |e.evalExt γ_ext q_ext x| ≤ e.boundVal cInv G Q := by
  have hcInv0 : 0 ≤ cInv := (inv_pos.mpr hc₀).le.trans hcInv
  have hG0 : 0 ≤ G := (γ.toSmooth.cNorm_nonneg hΩ M).trans hG
  have hQ0 : 0 ≤ Q := (q.toSmooth.cNorm_nonneg hΩ M).trans hQ
  induction e with
  | const c => simp [evalExt, boundVal]
  | gammaDeriv w =>
    have hev : γ.eval =ᶠ[𝓝 x] γ.toSmooth.eval :=
      Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
        γ.eval_eq_toSmooth_eval_on (subset_closure hy)
    simp only [evalExt, boundVal]
    rw [(hγ_eq.coordinateDeriv w).self_of_nhds, (hev.coordinateDeriv w).self_of_nhds]
    exact (abs_coordinateDeriv_le_cNorm_of_le hΩ γ.toSmooth w he hx).trans hG
  | gammaInv =>
    simp only [evalExt, boundVal]
    rw [hγ_eq.self_of_nhds, abs_inv, abs_of_pos (lt_of_lt_of_le hc₀ hγ_lo)]
    exact (inv_anti₀ hc₀ hγ_lo).trans hcInv
  | potDeriv w =>
    simp only [evalExt, boundVal]
    rw [(hq_eq.coordinateDeriv w).self_of_nhds, SmoothNonnegPotential.eval_eq_toSmooth_eval]
    exact (abs_coordinateDeriv_le_cNorm_of_le hΩ q.toSmooth w he hx).trans hQ
  | add e₁ e₂ ih₁ ih₂ =>
    have he₁ : e₁.maxOrder ≤ M := (max_le_iff.mp he).1
    have he₂ : e₂.maxOrder ≤ M := (max_le_iff.mp he).2
    exact (abs_add_le _ _).trans (add_le_add (ih₁ he₁) (ih₂ he₂))
  | smul c e₁ ih =>
    simp only [evalExt, boundVal, abs_mul]
    exact mul_le_mul_of_nonneg_left (ih he) (abs_nonneg c)
  | mul e₁ e₂ ih₁ ih₂ =>
    have he₁ : e₁.maxOrder ≤ M := (max_le_iff.mp he).1
    have he₂ : e₂.maxOrder ≤ M := (max_le_iff.mp he).2
    simp only [evalExt, boundVal, abs_mul]
    exact mul_le_mul (ih₁ he₁) (ih₂ he₂) (abs_nonneg _)
      (boundVal_nonneg _ hcInv0 hG0 hQ0)

/-- Evaluate a `CoeffExpr` inside the Fréchet algebra `SmoothOnClosure Ω`. -/
def evalSOC {n : ℕ} {Ω : Opens (CoordinateSpace n)} (e : CoeffExpr n)
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) : SmoothOnClosure Ω :=
  match e with
  | const c => SmoothOnClosure.const c
  | gammaDeriv w => γ.toSmooth.iteratedCoordDeriv w
  | gammaInv => γ.toSmooth.invOfNeZero γ.apply_ne_zero
  | potDeriv w => q.toSmooth.iteratedCoordDeriv w
  | add e₁ e₂ => e₁.evalSOC γ q + e₂.evalSOC γ q
  | smul c e₁ => c • e₁.evalSOC γ q
  | mul e₁ e₂ => e₁.evalSOC γ q * e₂.evalSOC γ q

/-- On `Ω`, the ambient evaluation of `e.evalSOC γ q` matches `e.evalExt γ_ext q_ext` whenever
`γ_ext` and `q_ext` agree locally with `γ.eval` and `q.eval`. -/
theorem evalSOC_eval_eq {n : ℕ} {Ω : Opens (CoordinateSpace n)} (e : CoeffExpr n)
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {γ_ext q_ext : CoordinateSpace n → ℝ} {x : CoordinateSpace n} (hx : x ∈ Ω)
    (hγ_eq : γ_ext =ᶠ[𝓝 x] γ.eval) (hq_eq : q_ext =ᶠ[𝓝 x] q.eval) :
    (e.evalSOC γ q).eval x = e.evalExt γ_ext q_ext x := by
  induction e with
  | const c => simp [evalSOC, evalExt, SmoothOnClosure.const_eval c (subset_closure hx)]
  | gammaDeriv w =>
    have hev : γ.eval =ᶠ[𝓝 x] γ.toSmooth.eval :=
      Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
        γ.eval_eq_toSmooth_eval_on (subset_closure hy)
    simp only [evalSOC, evalExt]
    rw [SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w γ.toSmooth hx,
      ← (hev.coordinateDeriv w).self_of_nhds, (hγ_eq.coordinateDeriv w).self_of_nhds]
  | gammaInv =>
    simp only [evalSOC, evalExt, SmoothOnClosure.eval_of_mem _ hx,
      SmoothOnClosure.invOfNeZero_apply]
    rw [← SmoothOnClosure.eval_of_mem γ.toSmooth hx,
      ← γ.eval_eq_toSmooth_eval_on (subset_closure hx), hγ_eq.self_of_nhds]
  | potDeriv w =>
    simp only [evalSOC, evalExt]
    rw [SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w q.toSmooth hx,
      ← SmoothNonnegPotential.eval_eq_toSmooth_eval, (hq_eq.coordinateDeriv w).self_of_nhds]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalSOC, evalExt, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.add_apply]
    rw [← ih₁, ← ih₂, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.eval_of_mem _ hx]
  | smul c e₁ ih =>
    simp only [evalSOC, evalExt, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.smul_apply]
    rw [← ih, SmoothOnClosure.eval_of_mem _ hx]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalSOC, evalExt, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.mul_apply]
    rw [← ih₁, ← ih₂, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.eval_of_mem _ hx]

/-- Any `CoeffExpr` evaluated on uniformly bounded random conductivity and potential fields
remains uniformly $C^N(\overline{\Omega})$-bounded. -/
theorem isUniformlyCNBounded_evalSOC {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {γ : 𝒳 → SmoothPosConductivity Ω} {q : 𝒳 → SmoothNonnegPotential Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (e : CoeffExpr n) :
    IsUniformlyCNBounded hΩ μ (fun s ↦ e.evalSOC (γ s) (q s)) := by
  induction e with
  | const c => exact IsUniformlyCNBounded.const hΩ μ (SmoothOnClosure.const c)
  | gammaDeriv w => exact hγ.toSmooth.iteratedCoordDeriv w
  | gammaInv => exact hγ.toSmooth.invOfLowerBound (fun s ↦ (γ s).apply_ne_zero) hγ.2.2
  | potDeriv w => exact hq.toSmooth.iteratedCoordDeriv w
  | add e₁ e₂ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c e₁ ih => exact ih.smul c
  | mul e₁ e₂ ih₁ ih₂ => exact ih₁.mul ih₂

@[simp] theorem deriv_const {n : ℕ} (j : Fin n) (c : ℝ) :
    (const c : CoeffExpr n).deriv j = const 0 := by rfl

@[simp] theorem deriv_gammaDeriv {n : ℕ} (j : Fin n) (w : List (Fin n)) :
    (gammaDeriv w : CoeffExpr n).deriv j = gammaDeriv (j :: w) := by rfl

@[simp] theorem deriv_gammaInv {n : ℕ} (j : Fin n) :
    (gammaInv : CoeffExpr n).deriv j =
      smul (-1) (mul (gammaDeriv [j]) (mul gammaInv gammaInv)) := by rfl

@[simp] theorem deriv_potDeriv {n : ℕ} (j : Fin n) (w : List (Fin n)) :
    (potDeriv w : CoeffExpr n).deriv j = potDeriv (j :: w) := by rfl

@[simp] theorem deriv_add {n : ℕ} (j : Fin n) (e₁ e₂ : CoeffExpr n) :
    (add e₁ e₂).deriv j = add (e₁.deriv j) (e₂.deriv j) := by rfl

@[simp] theorem deriv_smul {n : ℕ} (j : Fin n) (c : ℝ) (e : CoeffExpr n) :
    (smul c e).deriv j = smul c (e.deriv j) := by rfl

@[simp] theorem deriv_mul {n : ℕ} (j : Fin n) (e₁ e₂ : CoeffExpr n) :
    (mul e₁ e₂).deriv j = add (mul (e₁.deriv j) e₂) (mul e₁ (e₂.deriv j)) := by rfl

@[simp] theorem iterDeriv_nil {n : ℕ} (e : CoeffExpr n) :
    e.iterDeriv [] = e := by rfl

@[simp] theorem iterDeriv_cons {n : ℕ} (j : Fin n) (α : List (Fin n)) (e : CoeffExpr n) :
    e.iterDeriv (j :: α) = (e.iterDeriv α).deriv j := by rfl

@[simp] theorem maxOrder_const {n : ℕ} (c : ℝ) :
    (const c : CoeffExpr n).maxOrder = 0 := by rfl

@[simp] theorem maxOrder_gammaDeriv {n : ℕ} (w : List (Fin n)) :
    (gammaDeriv w : CoeffExpr n).maxOrder = w.length := by rfl

@[simp] theorem maxOrder_gammaInv {n : ℕ} :
    (gammaInv : CoeffExpr n).maxOrder = 0 := by rfl

@[simp] theorem maxOrder_potDeriv {n : ℕ} (w : List (Fin n)) :
    (potDeriv w : CoeffExpr n).maxOrder = w.length := by rfl

@[simp] theorem maxOrder_add {n : ℕ} (e₁ e₂ : CoeffExpr n) :
    (add e₁ e₂).maxOrder = max e₁.maxOrder e₂.maxOrder := by rfl

@[simp] theorem maxOrder_smul {n : ℕ} (c : ℝ) (e : CoeffExpr n) :
    (smul c e).maxOrder = e.maxOrder := by rfl

@[simp] theorem maxOrder_mul {n : ℕ} (e₁ e₂ : CoeffExpr n) :
    (mul e₁ e₂).maxOrder = max e₁.maxOrder e₂.maxOrder := by rfl

@[simp] theorem evalExt_const {n : ℕ} (c : ℝ) (γ_ext q_ext : CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) : (const c : CoeffExpr n).evalExt γ_ext q_ext x = c := by rfl

@[simp] theorem evalExt_gammaDeriv {n : ℕ} (w : List (Fin n))
    (γ_ext q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    (gammaDeriv w : CoeffExpr n).evalExt γ_ext q_ext x =
      TauCeti.coordinateDeriv w γ_ext x := by rfl

@[simp] theorem evalExt_gammaInv {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) :
    (gammaInv : CoeffExpr n).evalExt γ_ext q_ext x = (γ_ext x)⁻¹ := by rfl

@[simp] theorem evalExt_potDeriv {n : ℕ} (w : List (Fin n))
    (γ_ext q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    (potDeriv w : CoeffExpr n).evalExt γ_ext q_ext x =
      TauCeti.coordinateDeriv w q_ext x := by rfl

@[simp] theorem evalExt_add {n : ℕ} (e₁ e₂ : CoeffExpr n)
    (γ_ext q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    (add e₁ e₂).evalExt γ_ext q_ext x =
      e₁.evalExt γ_ext q_ext x + e₂.evalExt γ_ext q_ext x := by rfl

@[simp] theorem evalExt_smul {n : ℕ} (c : ℝ) (e : CoeffExpr n)
    (γ_ext q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    (smul c e).evalExt γ_ext q_ext x = c * e.evalExt γ_ext q_ext x := by rfl

@[simp] theorem evalExt_mul {n : ℕ} (e₁ e₂ : CoeffExpr n)
    (γ_ext q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    (mul e₁ e₂).evalExt γ_ext q_ext x =
      e₁.evalExt γ_ext q_ext x * e₂.evalExt γ_ext q_ext x := by rfl

end CoeffExpr

end CoeffExpressions

/-! ### 2. Pure-Frequency Homogeneous Symbols and Parametrix Expansion -/

section PureFreqSymbols

/-- A scalar homogeneous symbol of degree `d` that is independent of the spatial variable `x`. -/
structure PureFreqHomog (n : ℕ) (d : ℝ) where
  /-- The underlying homogeneous symbol of degree `d`. -/
  sym : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d
  /-- Independence of the spatial variable `x`. -/
  indep_x : ∀ x y ξ, sym.coefficient (x, ξ) = sym.coefficient (y, ξ)

namespace PureFreqHomog

/-- Scalar complex value of a pure-frequency homogeneous symbol at `ξ`. -/
def val {n : ℕ} {d : ℝ} (f : PureFreqHomog n d) (ξ : CoordinateSpace n) : ℂ :=
  f.sym.coefficient (0, ξ) 1

theorem coefficient_eq_smul_id {n : ℕ} {d : ℝ} (f : PureFreqHomog n d)
    (x ξ : CoordinateSpace n) :
    f.sym.coefficient (x, ξ) = f.val ξ • ContinuousLinearMap.id ℂ ℂ := by
  apply ContinuousLinearMap.ext_ring
  rw [f.indep_x x 0 ξ, val, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Transport a pure-frequency homogeneous symbol across an equality of degrees. -/
def castDegree {n : ℕ} {d d' : ℝ} (h : d = d') (f : PureFreqHomog n d) : PureFreqHomog n d' where
  sym := f.sym.castDegree h
  indep_x x y ξ := by simpa using f.indep_x x y ξ

/-- Complex scalar multiple of a pure-frequency homogeneous symbol. -/
def smul {n : ℕ} {d : ℝ} (c : ℂ) (f : PureFreqHomog n d) : PureFreqHomog n d where
  sym := c • f.sym
  indep_x x y ξ := by simp [f.indep_x x y ξ]

/-- Pointwise composition of pure-frequency homogeneous symbols. -/
def comp {n : ℕ} {d₁ d₂ : ℝ} (f : PureFreqHomog n d₁) (g : PureFreqHomog n d₂) :
    PureFreqHomog n (d₁ + d₂) where
  sym := f.sym.comp g.sym
  indep_x x y ξ := by
    simp [HomogeneousSymbol.coefficient_comp, f.indep_x x y ξ, g.indep_x x y ξ]

/-- Unit pure-frequency symbol `1` of degree `0`. -/
def const1 (n : ℕ) : PureFreqHomog n 0 where
  sym := HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) ℂ
  indep_x x y ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [HomogeneousSymbol.coefficient_id hξ]

/-- Pure-frequency symbol `|ξ|^d` of degree `d`. -/
def normRpow (n : ℕ) (d : ℝ) : PureFreqHomog n d where
  sym := HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) ℂ d
  indep_x x y ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) ℂ d hξ]

private lemma contDiff_negICoord_fn {n : ℕ} (j : Fin n) :
    ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦
      (-Complex.I * (⟪p.2, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_snd.inner ℝ contDiff_const))).smul contDiff_const

/-- Pure-frequency linear symbol `-i ξ_j` of degree `1`. -/
def negICoord {n : ℕ} (j : Fin n) : PureFreqHomog n 1 where
  sym := HomogeneousSymbol.mk'
    (fun p ↦ (-Complex.I * (⟪p.2, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ)
    (contDiff_negICoord_fn j).contDiffOn
    fun _ ξ _ t ht ↦ by
      dsimp only
      rw [Real.rpow_one, real_inner_smul_left, Complex.ofReal_mul, ← Complex.coe_smul, smul_smul]
      congr 1; ring
  indep_x x y ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ]

@[simp]
theorem coefficient_negICoord_of_ne_zero {n : ℕ} (j : Fin n) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (negICoord j).sym.coefficient (x, ξ) =
      (-Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Frequency partial derivative `∂_{ξ_j}` of a pure-frequency homogeneous symbol. -/
def freqDeriv {n : ℕ} {d : ℝ} (j : Fin n) (f : PureFreqHomog n d) : PureFreqHomog n (d - 1) where
  sym := f.sym.frequencyDeriv (eVec j)
  indep_x x y ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have heq : (fun η ↦ f.sym.coefficient (x, η)) = fun η ↦ f.sym.coefficient (y, η) :=
        funext fun η ↦ f.indep_x x y η
      rw [HomogeneousSymbol.coefficient_frequencyDeriv f.sym (eVec j) hξ,
        HomogeneousSymbol.coefficient_frequencyDeriv f.sym (eVec j) hξ, heq]

/-- Iterated frequency coordinate derivative along `w : List (Fin n)`. -/
def iterFreqDeriv {n : ℕ} {d : ℝ} : (w : List (Fin n)) → PureFreqHomog n d →
    PureFreqHomog n (d - w.length)
  | [], f => f.castDegree (by simp)
  | j :: js, f => ((iterFreqDeriv js f).freqDeriv j).castDegree (by
      simp only [List.length_cons, Nat.cast_succ]; ring)

theorem coefficient_iterFreqDeriv {n : ℕ} {d : ℝ} (w : List (Fin n))
    (f : PureFreqHomog n d) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (f.iterFreqDeriv w).sym.coefficient (x, ξ) =
      TauCeti.coordinateDeriv w (fun η ↦ f.sym.coefficient (x, η)) ξ := by
  induction w generalizing ξ with
  | nil => simp [iterFreqDeriv, castDegree, HomogeneousSymbol.coefficient_castDegree]
  | cons j js ih =>
    rw [iterFreqDeriv, castDegree, HomogeneousSymbol.coefficient_castDegree, freqDeriv,
      HomogeneousSymbol.coefficient_frequencyDeriv _ (eVec j) hξ, TauCeti.coordinateDeriv_cons]
    have hev : (fun η ↦ (f.iterFreqDeriv js).sym.coefficient (x, η)) =ᶠ[𝓝 ξ]
        fun η ↦ TauCeti.coordinateDeriv js (fun ζ ↦ f.sym.coefficient (x, ζ)) η := by
      filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
      exact ih hη
    rw [hev.fderiv_eq]

end PureFreqHomog

/-- Separated `(CoeffExpr, PureFreqHomog)` expansion of `(divSchrodClassical γ_ext q_ext).term i`.
-/
def pTermList (n : ℕ) : (i : ℕ) → List (CoeffExpr n × PureFreqHomog n (2 - i))
  | 0 => [(CoeffExpr.gammaDeriv [], (PureFreqHomog.normRpow n 2).castDegree (by norm_num))]
  | 1 => (List.finRange n).map fun j ↦
      (CoeffExpr.gammaDeriv [j], (PureFreqHomog.negICoord j).castDegree (by norm_num))
  | 2 => [(CoeffExpr.potDeriv [], (PureFreqHomog.const1 n).castDegree (by norm_num))]
  | _ + 3 => []

private lemma list_map_sum_finRange {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin n → M) :
    ((List.finRange n).map g).sum = ∑ j : Fin n, g j := by
  simpa using (Fin.sum_univ_def g).symm

theorem term_divSchrodClassical_eq_sum_pTermList {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (i : ℕ) (x ξ : CoordinateSpace n) :
    ((divSchrodClassical γ_ext q_ext hγ hq).term i).coefficient (x, ξ) =
      ((pTermList n i).map fun p ↦
        ((p.1.evalExt γ_ext q_ext x : ℂ) • p.2.sym.coefficient (x, ξ))).sum := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [HomogeneousSymbol.zero_covector, smul_zero, List.map_const',
      List.sum_replicate, smul_zero]
  match i with
  | 0 =>
    simp only [pTermList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      CoeffExpr.evalExt, TauCeti.coordinateDeriv_nil, PureFreqHomog.castDegree,
      HomogeneousSymbol.coefficient_castDegree, PureFreqHomog.normRpow,
      HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) ℂ (2 : ℝ) hξ,
      term_divSchrodClassical_zero, coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ]
    rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, Real.rpow_two]
  | 1 =>
    simp only [pTermList, List.map_map, Function.comp_def, CoeffExpr.evalExt,
      TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, PureFreqHomog.castDegree,
      HomogeneousSymbol.coefficient_castDegree,
      PureFreqHomog.coefficient_negICoord_of_ne_zero _ x hξ,
      term_divSchrodClassical_one, coefficient_divSchrodOrder1_of_ne_zero γ_ext hγ x hξ]
    rw [list_map_sum_finRange]
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hγ.differentiable (by simp) x).lineDeriv_eq_fderiv]
    push_cast; ring
  | 2 =>
    simp only [pTermList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      CoeffExpr.evalExt, TauCeti.coordinateDeriv_nil, PureFreqHomog.castDegree,
      HomogeneousSymbol.coefficient_castDegree, PureFreqHomog.const1,
      HomogeneousSymbol.coefficient_id hξ,
      term_divSchrodClassical_two, coefficient_divSchrodOrder0_of_ne_zero q_ext hq x hξ]
  | k + 3 =>
    simp [pTermList, term_divSchrodClassical_add_three]

private lemma list_sum_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List β) (F : β → M) :
    ((l.flatMap g).map F).sum = (l.map fun a ↦ ((g a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private def allWordsLen (n : ℕ) : (m : ℕ) → List {w : List (Fin n) // w.length = m}
  | 0 => [⟨[], rfl⟩]
  | m + 1 => (List.finRange n).flatMap fun j ↦
      (allWordsLen n m).map fun w ↦ ⟨j :: w.1, by simp [w.2]⟩

private lemma sum_fin_eq_list_sum_allWordsLen {n m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : List (Fin n) → M) :
    (∑ w : Fin m → Fin n, g (List.ofFn w)) = ((allWordsLen n m).map fun w ↦ g w.1).sum := by
  induction m generalizing g with
  | zero =>
    have heq : (∑ w : Fin 0 → Fin n, g (List.ofFn w)) = g [] := by
      rw [Fintype.sum_unique]; simp [List.ofFn_zero]
    rw [heq]; simp [allWordsLen]
  | succ m ih =>
    let e : (Fin (m + 1) → Fin n) ≃ Fin n × (Fin m → Fin n) :=
      ⟨fun w ↦ (w 0, fun i ↦ w i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun w ↦ by ext i; cases i using Fin.cases with | zero => rfl | succ i => rfl,
        fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e _ (fun p ↦ g (p.1 :: List.ofFn p.2)) fun w ↦ by
      simp [e, List.ofFn_succ]]
    rw [Fintype.sum_prod_type]
    simp_rw [fun j : Fin n ↦ ih (fun l ↦ g (j :: l))]
    rw [allWordsLen, list_sum_flatMap, ← list_map_sum_finRange]
    congr 1
    simp [List.map_map, Function.comp_def]

/-- Exact separated expansion of `(divSchrodClassical γ_ext q_ext).rightInverseTerms hp k`
into spatial `CoeffExpr` factors and $(\gamma, q)$-independent `PureFreqHomog` factors. -/
def rightInvExpansion (n : ℕ) : (k : ℕ) → List (CoeffExpr n × PureFreqHomog n (-2 - k))
  | 0 => [(CoeffExpr.gammaInv, (PureFreqHomog.normRpow n (-2)).castDegree (by norm_num))]
  | k + 1 =>
    (List.range (k + 1)).flatMap fun j ↦
      if _hjk : j ≤ k then
        (List.range (k + 2)).flatMap fun i ↦
          if h : i + j ≤ k + 1 then
            let m := k + 1 - (i + j)
            let c : ℂ := -((-Complex.I) ^ m / (m.factorial : ℂ))
            (allWordsLen n m).flatMap fun (w : {w : List (Fin n) // w.length = m}) ↦
              have hdeg : (-2 : ℝ) + ((2 - (i : ℝ) - w.1.length) + (-2 - (j : ℝ))) =
                  -2 - ((k + 1 : ℕ) : ℝ) := by
                have hm : (w.1.length : ℝ) = (k + 1 : ℕ) - (i + j) := by
                  rw [w.2]; dsimp [m]; rw [Nat.cast_sub h]; push_cast; ring
                rw [hm]; push_cast; ring
              (pTermList n i).flatMap fun pf ↦
                (rightInvExpansion n j).map fun rf ↦
                  (CoeffExpr.mul CoeffExpr.gammaInv (CoeffExpr.mul pf.1 (rf.1.iterDeriv w.1)),
                    (PureFreqHomog.smul c
                      ((PureFreqHomog.normRpow n (-2)).comp
                        ((pf.2.iterFreqDeriv w.1).comp rf.2))).castDegree hdeg)
          else []
      else []
termination_by k => k
decreasing_by omega

private lemma rightInvExpansion_zero (n : ℕ) :
    rightInvExpansion n 0 =
      [(CoeffExpr.gammaInv, (PureFreqHomog.normRpow n (-2)).castDegree (by norm_num))] := by
  rw [rightInvExpansion]

private lemma rightInvExpansion_succ (n k : ℕ) :
    rightInvExpansion n (k + 1) =
      (List.range (k + 1)).flatMap fun j ↦
        if _hjk : j ≤ k then
          (List.range (k + 2)).flatMap fun i ↦
            if h : i + j ≤ k + 1 then
              let m := k + 1 - (i + j)
              let c : ℂ := -((-Complex.I) ^ m / (m.factorial : ℂ))
              (allWordsLen n m).flatMap fun (w : {w : List (Fin n) // w.length = m}) ↦
                have hdeg : (-2 : ℝ) + ((2 - (i : ℝ) - w.1.length) + (-2 - (j : ℝ))) =
                    -2 - ((k + 1 : ℕ) : ℝ) := by
                  have hm : (w.1.length : ℝ) = (k + 1 : ℕ) - (i + j) := by
                    rw [w.2]; dsimp [m]; rw [Nat.cast_sub h]; push_cast; ring
                  rw [hm]; push_cast; ring
                (pTermList n i).flatMap fun pf ↦
                  (rightInvExpansion n j).map fun rf ↦
                    (CoeffExpr.mul CoeffExpr.gammaInv (CoeffExpr.mul pf.1 (rf.1.iterDeriv w.1)),
                      (PureFreqHomog.smul c
                        ((PureFreqHomog.normRpow n (-2)).comp
                          ((pf.2.iterFreqDeriv w.1).comp rf.2))).castDegree hdeg)
            else []
        else [] := by
  rw [rightInvExpansion]

private lemma coordinateDeriv_ofReal_complex_word {n : ℕ} (w : List (Fin n))
    {f : CoordinateSpace n → ℝ} (hf : ContDiff ℝ ∞ f) (x : CoordinateSpace n) :
    TauCeti.coordinateDeriv w (fun y ↦ (f y : ℂ)) x =
      (TauCeti.coordinateDeriv (A := ℝ) w f x : ℂ) := by
  induction w generalizing x with
  | nil => simp
  | cons j js ih =>
    have heq : TauCeti.coordinateDeriv js (fun y ↦ (f y : ℂ)) =
        fun y ↦ (TauCeti.coordinateDeriv (A := ℝ) js f y : ℂ) := funext fun y ↦ ih y
    rw [TauCeti.coordinateDeriv_cons, heq, TauCeti.coordinateDeriv_cons]
    have hd : DifferentiableAt ℝ (TauCeti.coordinateDeriv (A := ℝ) js f) x :=
      (hf.coordinateDeriv js).differentiable (by simp) x
    have h1 : HasFDerivAt (fun y ↦ Complex.ofRealCLM (TauCeti.coordinateDeriv (A := ℝ) js f y))
        (Complex.ofRealCLM.comp (fderiv ℝ (TauCeti.coordinateDeriv (A := ℝ) js f) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
    change fderiv ℝ (fun y ↦ Complex.ofRealCLM (TauCeti.coordinateDeriv (A := ℝ) js f y)) x
      (eVec j) = _
    rw [h1.fderiv]
    simp

private lemma comp_finset_sum_left {ι V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
    (L : W →L[ℂ] U) (s : Finset ι) (f : ι → V →L[ℂ] W) :
    L.comp (∑ i ∈ s, f i) = ∑ i ∈ s, L.comp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ContinuousLinearMap.comp_add, ih]

private lemma list_sum_map_comp_left {α V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
    (L : W →L[ℂ] U) (l : List α) (f : α → V →L[ℂ] W) :
    L.comp (l.map f).sum = (l.map fun a ↦ L.comp (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, ContinuousLinearMap.comp_add, ih]

private lemma list_sum_map_comp_right {α V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
    (l : List α) (f : α → W →L[ℂ] U) (R : V →L[ℂ] W) :
    (l.map f).sum.comp R = (l.map fun a ↦ (f a).comp R).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, ContinuousLinearMap.add_comp, ih]

private lemma list_sum_map_smul {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (c : ℂ) (l : List α) (f : α → M) :
    c • (l.map f).sum = (l.map fun a ↦ c • f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, smul_add, ih]

private lemma finset_range_sum_eq_list_sum {m : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ i ∈ Finset.range m, f i) = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma list_sum_eq_of_forall_pointwise {α β : Type*} [AddCommMonoid β] (l : List α)
    (f g : α → β) (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private lemma contDiffOn_coordinateDeriv_local {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} (hU : IsOpen U) {f : CoordinateSpace n → A}
    (hf : ContDiffOn ℝ ∞ f U) (α : List (Fin n)) :
    ContDiffOn ℝ ∞ (TauCeti.coordinateDeriv α f) U := by
  induction α with
  | nil => simpa using hf
  | cons j js ih =>
    intro x hx
    rw [show TauCeti.coordinateDeriv (j :: js) f = fun y ↦
        fderiv ℝ (TauCeti.coordinateDeriv js f) y (eVec j) from
      funext fun y ↦ TauCeti.coordinateDeriv_cons j js f y]
    exact (((ih.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt

private lemma coordinateDeriv_add_eqOn_local {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {f g : CoordinateSpace n → A} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (α : List (Fin n)) :
    Set.EqOn (TauCeti.coordinateDeriv α (f + g))
      (TauCeti.coordinateDeriv α f + TauCeti.coordinateDeriv α g) U := by
  induction α with
  | nil => intro x _; simp
  | cons j js ih =>
    intro x hx
    have hev : TauCeti.coordinateDeriv js (f + g) =ᶠ[𝓝 x]
        TauCeti.coordinateDeriv js f + TauCeti.coordinateDeriv js g :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ih hy
    have hdf := ((contDiffOn_coordinateDeriv_local hU hf js).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((contDiffOn_coordinateDeriv_local hU hg js).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [TauCeti.coordinateDeriv_cons, Pi.add_apply, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_cons, hev.fderiv_eq, fderiv_add hdf hdg]
    rfl

private lemma contDiffOn_list_sum_local {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {α : Type*} {U : Set (CoordinateSpace n)} (l : List α)
    (f : α → CoordinateSpace n → A) (hf : ∀ a ∈ l, ContDiffOn ℝ ∞ (f a) U) :
    ContDiffOn ℝ ∞ (fun y ↦ (l.map fun a ↦ f a y).sum) U := by
  induction l with
  | nil => simpa using contDiffOn_const
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    simpa [List.map_cons, List.sum_cons] using ha.add hl

private lemma coordinateDeriv_list_sum_eqOn {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {α : Type*} {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    (w : List (Fin n)) (l : List α) (f : α → CoordinateSpace n → A)
    (hf : ∀ a ∈ l, ContDiffOn ℝ ∞ (f a) U) {x : CoordinateSpace n} (hx : x ∈ U) :
    TauCeti.coordinateDeriv w (fun y ↦ (l.map fun a ↦ f a y).sum) x =
      (l.map fun a ↦ TauCeti.coordinateDeriv w (f a) x).sum := by
  induction l with
  | nil =>
    change TauCeti.coordinateDeriv w 0 x = 0
    simp [TauCeti.coordinateDeriv_zero]
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := contDiffOn_list_sum_local l f fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    have hadd : (fun y ↦ ((a :: l).map fun b ↦ f b y).sum) =
        f a + fun y ↦ (l.map fun b ↦ f b y).sum := by
      ext y; simp [List.map_cons, List.sum_cons]
    rw [hadd, coordinateDeriv_add_eqOn_local hU ha hl w hx, Pi.add_apply,
      ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)]
    simp [List.map_cons, List.sum_cons]

/-- Every right-parametrix term `(divSchrodClassical γ_ext q_ext).rightInverseTerms hp k` agrees
everywhere on `ℝ^n × ℝ^n` (including `ξ = 0`) with `rightInvExpansion n k`. -/
theorem rightInverseTerms_eq_sum_rightInvExpansion {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hγ_ne : ∀ x, γ_ext x ≠ 0)
    (hq : ContDiff ℝ ∞ q_ext) (hp : (divSchrodClassical γ_ext q_ext hγ hq).principal.IsElliptic)
    (k : ℕ) (x ξ : CoordinateSpace n) :
    ((divSchrodClassical γ_ext q_ext hγ hq).rightInverseTerms hp k).coefficient (x, ξ) =
      ((rightInvExpansion n k).map fun p ↦
        ((p.1.evalExt γ_ext q_ext x : ℂ) • p.2.sym.coefficient (x, ξ))).sum := by
  induction k using Nat.strong_induction_on generalizing x ξ with
  | _ k ih =>
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [HomogeneousSymbol.zero_covector, smul_zero, List.map_const',
        List.sum_replicate, smul_zero]
    cases k with
    | zero =>
      apply ContinuousLinearMap.ext_ring
      rw [divSchrod_rightInverseTerms_zero hγ hq hp x hξ, rightInvExpansion_zero]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        CoeffExpr.evalExt, PureFreqHomog.castDegree, HomogeneousSymbol.coefficient_castDegree,
        PureFreqHomog.normRpow,
        HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) ℂ (-2 : ℝ) hξ,
        ← Complex.coe_smul, smul_smul, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        mul_one, ← Complex.ofReal_mul]
    | succ k =>
      let P := divSchrodClassical γ_ext q_ext hγ hq
      rw [ClassicalSymbol.coefficient_rightInverseTerms_succ,
        principal_divSchrodClassical, coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hξ,
        ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id]
      have h_inv : ((γ_ext x * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ =
          ((CoeffExpr.gammaInv.evalExt γ_ext q_ext x : ℂ) •
            (PureFreqHomog.normRpow n (-2)).sym.coefficient (x, ξ)) := by
        simp only [CoeffExpr.evalExt, PureFreqHomog.normRpow,
          HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) ℂ (-2 : ℝ) hξ,
          ← Complex.coe_smul, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv,
          ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_neg (norm_nonneg ξ), Nat.cast_ofNat]
      rw [h_inv, rightInvExpansion_succ]
      rw [list_sum_flatMap, ← finset_range_sum_eq_list_sum, comp_finset_sum_left,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k + 1 := Finset.mem_range.1 hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.1 hj_lt
      simp only [hj_le, ↓reduceDIte]
      rw [list_sum_flatMap, ← finset_range_sum_eq_list_sum, comp_finset_sum_left,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hij
      · set m := k + 1 - (i + j)
        set c : ℂ := -((-Complex.I) ^ m / (m.factorial : ℂ))
        rw [HomogeneousSymbol.coefficient_sharpTerm _ _ m hξ,
          sum_fin_eq_list_sum_allWordsLen (fun l ↦
            (TauCeti.coordinateDeriv l (fun η ↦ (P.term i).coefficient (x, η)) ξ).comp
              (TauCeti.coordinateDeriv l
                (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x)),
          list_sum_flatMap, ContinuousLinearMap.comp_smul, ← neg_smul]
        change c • _ = _
        have hc_eq : c •
            (((CoeffExpr.gammaInv.evalExt γ_ext q_ext x : ℂ) •
              (PureFreqHomog.normRpow n (-2)).sym.coefficient (x, ξ)).comp
              ((allWordsLen n m).map fun w ↦
                (TauCeti.coordinateDeriv w.1 (fun η ↦ (P.term i).coefficient (x, η)) ξ).comp
                  (TauCeti.coordinateDeriv w.1
                    (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x)).sum) =
            ((allWordsLen n m).map fun w ↦
              ((CoeffExpr.gammaInv.evalExt γ_ext q_ext x : ℂ) •
                (PureFreqHomog.normRpow n (-2)).sym.coefficient (x, ξ)).comp
                (c • ((TauCeti.coordinateDeriv w.1 (fun η ↦ (P.term i).coefficient (x, η)) ξ).comp
                  (TauCeti.coordinateDeriv w.1
                    (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x)))).sum := by
          rw [list_sum_map_comp_left, list_sum_map_smul]
          refine list_sum_eq_of_forall_pointwise _ _ _ fun w _ ↦ ?_
          rw [ContinuousLinearMap.comp_smul]
        rw [hc_eq]
        refine list_sum_eq_of_forall_pointwise _ _ _ fun w _ ↦ ?_
        have hleft : TauCeti.coordinateDeriv w.1 (fun η ↦ (P.term i).coefficient (x, η)) ξ =
            ((pTermList n i).map fun pf ↦ (pf.1.evalExt γ_ext q_ext x : ℂ) •
              (pf.2.iterFreqDeriv w.1).sym.coefficient (x, ξ)).sum := by
          have heq : (fun η ↦ (P.term i).coefficient (x, η)) = fun η ↦
              ((pTermList n i).map fun pf ↦
                (pf.1.evalExt γ_ext q_ext x : ℂ) • pf.2.sym.coefficient (x, η)).sum :=
            funext fun η ↦ term_divSchrodClassical_eq_sum_pTermList hγ hq i x η
          rw [heq]
          have hcd : ∀ pf ∈ pTermList n i, ContDiffOn ℝ ∞
              (fun η ↦ (pf.1.evalExt γ_ext q_ext x : ℂ) • pf.2.sym.coefficient (x, η))
              {η : CoordinateSpace n | η ≠ 0} := fun pf _ ↦
            ((pf.2.sym.contDiffOn_coefficient.comp (contDiff_const.prodMk contDiff_id).contDiffOn
              fun _ hη ↦ hη).const_smul _)
          rw [coordinateDeriv_list_sum_eqOn isOpen_ne w.1 _ _ hcd hξ]
          refine list_sum_eq_of_forall_pointwise _ _ _ fun pf _ ↦ ?_
          rw [show (fun η ↦ (pf.1.evalExt γ_ext q_ext x : ℂ) • pf.2.sym.coefficient (x, η)) =
                (pf.1.evalExt γ_ext q_ext x : ℂ) • (fun η ↦ pf.2.sym.coefficient (x, η)) from rfl,
              TauCeti.coordinateDeriv_const_smul, Pi.smul_apply,
              pf.2.coefficient_iterFreqDeriv w.1 x hξ]
        have hright :
            TauCeti.coordinateDeriv w.1
                (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x =
              ((rightInvExpansion n j).map fun rf ↦
                (((rf.1.iterDeriv w.1).evalExt γ_ext q_ext x : ℂ) •
                  rf.2.sym.coefficient (x, ξ))).sum := by
          have heq : (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) = fun y ↦
              ((rightInvExpansion n j).map fun rf ↦
                ((rf.1.evalExt γ_ext q_ext y : ℂ) • rf.2.sym.coefficient (x, ξ))).sum :=
            funext fun y ↦ (ih j hj_lt y ξ).trans
              (list_sum_eq_of_forall_pointwise _ _ _ fun rf _ ↦ by rw [rf.2.indep_x y x ξ])
          rw [heq]
          have hcd : ∀ rf ∈ rightInvExpansion n j, ContDiffOn ℝ ∞
              (fun y ↦ (rf.1.evalExt γ_ext q_ext y : ℂ) • rf.2.sym.coefficient (x, ξ))
              Set.univ :=
            fun rf _ ↦
            ((Complex.ofRealCLM.contDiff.comp (rf.1.contDiff_evalExt hγ hγ_ne hq)).smul
              contDiff_const).contDiffOn
          rw [coordinateDeriv_list_sum_eqOn isOpen_univ w.1 _ _ hcd (Set.mem_univ x)]
          refine list_sum_eq_of_forall_pointwise _ _ _ fun rf _ ↦ ?_
          let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
            ContinuousLinearMap.smulRight Complex.ofRealCLM (rf.2.sym.coefficient (x, ξ))
          have hL : (fun y ↦ (rf.1.evalExt γ_ext q_ext y : ℂ) • rf.2.sym.coefficient (x, ξ)) =
              L ∘ (rf.1.evalExt γ_ext q_ext) := funext fun y ↦ by
            simp [L, ContinuousLinearMap.smulRight_apply]
          rw [hL, L.coordinateDeriv_comp_left w.1
            ((rf.1.contDiff_evalExt hγ hγ_ne hq).of_le (by simp)) x,
            CoeffExpr.coordinateDeriv_evalExt w.1 rf.1 hγ hγ_ne hq x]
          simp [L, ContinuousLinearMap.smulRight_apply]
        rw [hleft, hright, list_sum_map_comp_right, ContinuousLinearMap.smul_comp,
          list_sum_map_smul, list_sum_map_comp_left, list_sum_map_smul, list_sum_flatMap]
        refine list_sum_eq_of_forall_pointwise _ _ _ fun pf _ ↦ ?_
        rw [list_sum_map_comp_left, ContinuousLinearMap.comp_smul, list_sum_map_comp_left,
          list_sum_map_smul, list_sum_map_smul, List.map_map]
        refine list_sum_eq_of_forall_pointwise _ _ _ fun rf _ ↦ ?_
        dsimp only [Function.comp_def]
        simp only [CoeffExpr.evalExt, PureFreqHomog.castDegree, PureFreqHomog.smul,
          PureFreqHomog.comp, HomogeneousSymbol.coefficient_castDegree,
          HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_comp, Pi.smul_apply,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          Complex.ofReal_mul]
        congr 1; ring
      · simp

end PureFreqSymbols

end Papers.arxiv_2605_20004

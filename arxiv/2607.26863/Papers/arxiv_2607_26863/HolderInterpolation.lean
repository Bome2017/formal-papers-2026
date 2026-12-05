module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Hölder Seminorms, Local Lagrange Interpolation Estimates, and Span Product Bounds

Formalization of the Hölder seminorm definitions (Section 3.2) and the univariate and bivariate
Lagrange interpolation error estimates and consecutive node-span product bound (Appendix A) of
Marc Aurèle Gilles, *Convergence rates for pivoted QR and LU* (`arXiv:2607.26863`).

## Main declarations

* `Papers.arxiv_2607_26863.holderSeminorm`, `Papers.arxiv_2607_26863.xHolderSeminorm`,
  `Papers.arxiv_2607_26863.yHolderSeminorm`, `Papers.arxiv_2607_26863.mixHolderSeminorm`,
  `Papers.arxiv_2607_26863.boxSupNorm`, `Papers.arxiv_2607_26863.partialX`,
  `Papers.arxiv_2607_26863.partialY`: univariate, uniform one-sided, and mixed Hölder
  seminorms, box supremum norm, and within-interval partial derivatives on `[-1, 1]^2`.
* `Papers.arxiv_2607_26863.lagrangeBasis`, `Papers.arxiv_2607_26863.lagrangeInterp`,
  `Papers.arxiv_2607_26863.lagrangeResidual`, `Papers.arxiv_2607_26863.lagrangeResidualX`,
  `Papers.arxiv_2607_26863.lagrangeResidualY`: Lagrange interpolation and residual operators.
* `Papers.arxiv_2607_26863.holder_lagrange_interpolation_bound`: univariate Hölder
  interpolation residual estimate.
* `Papers.arxiv_2607_26863.bivariate_holder_interpolation_bound`: bivariate iterated Hölder
  interpolation residual estimate.
* `Papers.arxiv_2607_26863.spanTerm`,
  `Papers.arxiv_2607_26863.consecutive_span_product_le`: local node-span factors and
  geometric-mean bound for products of consecutive ordered node spans.

## Source correspondence

* `lu.tex`, Section 3.2
  and Appendix A:
  * Seminorms and partial derivatives: `holderDiffSet`, `holderSeminorm`, `xHolderSeminorm`,
    `IsXHolderBounded`, `yHolderSeminorm`, `IsYHolderBounded`, `mixHolderDiffSet`,
    `mixHolderSeminorm`, `boxSupNorm`, `IsBoxSupBounded`, `partialX`, `HasPartialX`, `partialY`,
    `HasPartialY`.
  * Lagrange interpolation operators: `lagrangeBasis`, `lagrangeInterp`, `lagrangeResidual`,
    `lagrangeResidualX`, `lagrangeResidualY`.
  * Univariate and bivariate interpolation estimates: `holder_lagrange_interpolation_bound`,
    `bivariate_holder_interpolation_bound`.
  * Span product bound: `spanTerm`,
    `consecutive_span_product_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2607_26863

section HolderSeminorms

/-- Set of `α`-Hölder difference quotients `|g u - g v| / |u - v| ^ α` on `[-1, 1]`. -/
noncomputable def holderDiffSet (g : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {r | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
    u ≠ v ∧ r = |g u - g v| / |u - v| ^ α}

/-- Unfolding lemma for `holderDiffSet`. -/
theorem holderDiffSet_def (g : ℝ → ℝ) (α : ℝ) : holderDiffSet g α =
    {r | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
      u ≠ v ∧ r = |g u - g v| / |u - v| ^ α} := rfl

/-- Univariate `α`-Hölder seminorm `[[g]]_α` on `[-1, 1]`. -/
noncomputable def holderSeminorm (g : ℝ → ℝ) (α : ℝ) : ℝ := sSup (holderDiffSet g α)

/-- Unfolding lemma for `holderSeminorm`. -/
theorem holderSeminorm_def (g : ℝ → ℝ) (α : ℝ) :
    holderSeminorm g α = sSup (holderDiffSet g α) := rfl

/-- The univariate `α`-Hölder seminorm is always nonnegative. -/
theorem holderSeminorm_nonneg (g : ℝ → ℝ) (α : ℝ) : 0 ≤ holderSeminorm g α :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity)

/-- Pointwise `α`-Hölder increment bound on `[-1, 1]` in terms of `holderSeminorm`. -/
theorem abs_sub_le_holderSeminorm {g : ℝ → ℝ} {α : ℝ}
    (hg : BddAbove (holderDiffSet g α)) (hα : 0 < α) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      |g u - g v| ≤ holderSeminorm g α * |u - v| ^ α := by
  intro u hu v hv
  rcases eq_or_ne u v with rfl | huv
  · simp [Real.zero_rpow hα.ne']
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_sub_pos.mpr huv) α)).mp
      (le_csSup hg ⟨u, hu, v, hv, huv, rfl⟩)

/-- A global `α`-Hölder bound on `[-1, 1]` with nonnegative constant `c` yields boundedness of
`holderDiffSet g α` and `holderSeminorm g α ≤ c`. -/
theorem holderDiffSet_bddAbove_and_le {g : ℝ → ℝ} {α c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      |g u - g v| ≤ c * |u - v| ^ α) :
    BddAbove (holderDiffSet g α) ∧ holderSeminorm g α ≤ c := by
  have hub : ∀ r ∈ holderDiffSet g α, r ≤ c := by
    rintro _ ⟨u, hu, v, hv, _, rfl⟩
    exact div_le_of_le_mul₀ (Real.rpow_nonneg (abs_nonneg _) α) hc (hbound u hu v hv)
  exact ⟨⟨c, hub⟩, Real.sSup_le hub hc⟩

/-- Uniform `x`-slice `α`-Hölder seminorm `[[h]]_α^{(x)}` on `[-1, 1]^2`. -/
noncomputable def xHolderSeminorm (h : ℝ → ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup {r | ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun x ↦ h x y) α}

/-- Unfolding lemma for `xHolderSeminorm`. -/
theorem xHolderSeminorm_def (h : ℝ → ℝ → ℝ) (α : ℝ) : xHolderSeminorm h α =
    sSup {r | ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun x ↦ h x y) α} := rfl

/-- The uniform `x`-slice Hölder seminorm is nonnegative. -/
theorem xHolderSeminorm_nonneg (h : ℝ → ℝ → ℝ) (α : ℝ) : 0 ≤ xHolderSeminorm h α :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact holderSeminorm_nonneg _ α)

/-- Predicate stating that every `x`-slice of `h` on `[-1, 1]^2` is `α`-Hölder bounded and the
slice seminorms are uniformly bounded above. -/
def IsXHolderBounded (h : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  (∀ y ∈ Set.Icc (-1 : ℝ) 1, BddAbove (holderDiffSet (fun x ↦ h x y) α)) ∧
    BddAbove {r | ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun x ↦ h x y) α}

/-- Unfolding lemma for `IsXHolderBounded`. -/
theorem isXHolderBounded_def (h : ℝ → ℝ → ℝ) (α : ℝ) : IsXHolderBounded h α ↔
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, BddAbove (holderDiffSet (fun x ↦ h x y) α)) ∧
      BddAbove {r | ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun x ↦ h x y) α} := Iff.rfl

/-- Slice seminorm bound by `xHolderSeminorm` under `IsXHolderBounded`. -/
theorem holderSeminorm_le_xHolderSeminorm {h : ℝ → ℝ → ℝ} {α : ℝ}
    (hh : IsXHolderBounded h α) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    holderSeminorm (fun x ↦ h x y) α ≤ xHolderSeminorm h α :=
  le_csSup hh.2 ⟨y, hy, rfl⟩

/-- Uniform `y`-slice `β`-Hölder seminorm `[[h]]_β^{(y)}` on `[-1, 1]^2`. -/
noncomputable def yHolderSeminorm (h : ℝ → ℝ → ℝ) (β : ℝ) : ℝ :=
  sSup {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun y ↦ h x y) β}

/-- Unfolding lemma for `yHolderSeminorm`. -/
theorem yHolderSeminorm_def (h : ℝ → ℝ → ℝ) (β : ℝ) : yHolderSeminorm h β =
    sSup {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun y ↦ h x y) β} := rfl

/-- The uniform `y`-slice Hölder seminorm is nonnegative. -/
theorem yHolderSeminorm_nonneg (h : ℝ → ℝ → ℝ) (β : ℝ) : 0 ≤ yHolderSeminorm h β :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact holderSeminorm_nonneg _ β)

/-- Predicate stating that every `y`-slice of `h` on `[-1, 1]^2` is `β`-Hölder bounded and the
slice seminorms are uniformly bounded above. -/
def IsYHolderBounded (h : ℝ → ℝ → ℝ) (β : ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, BddAbove (holderDiffSet (fun y ↦ h x y) β)) ∧
    BddAbove {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun y ↦ h x y) β}

/-- Unfolding lemma for `IsYHolderBounded`. -/
theorem isYHolderBounded_def (h : ℝ → ℝ → ℝ) (β : ℝ) : IsYHolderBounded h β ↔
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, BddAbove (holderDiffSet (fun y ↦ h x y) β)) ∧
      BddAbove {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun y ↦ h x y) β} := Iff.rfl

/-- Slice seminorm bound by `yHolderSeminorm` under `IsYHolderBounded`. -/
theorem holderSeminorm_le_yHolderSeminorm {h : ℝ → ℝ → ℝ} {β : ℝ}
    (hh : IsYHolderBounded h β) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    holderSeminorm (fun y ↦ h x y) β ≤ yHolderSeminorm h β :=
  le_csSup hh.2 ⟨x, hx, rfl⟩

/-- Set of mixed `(α, β)`-Hölder difference quotients on `[-1, 1]^2`. -/
noncomputable def mixHolderDiffSet (h : ℝ → ℝ → ℝ) (α β : ℝ) : Set ℝ :=
  {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ x' ∈ Set.Icc (-1 : ℝ) 1,
    ∃ y ∈ Set.Icc (-1 : ℝ) 1, ∃ y' ∈ Set.Icc (-1 : ℝ) 1,
    x ≠ x' ∧ y ≠ y' ∧
      r = |h x y - h x' y - h x y' + h x' y'| / (|x - x'| ^ α * |y - y'| ^ β)}

/-- Unfolding lemma for `mixHolderDiffSet`. -/
theorem mixHolderDiffSet_def (h : ℝ → ℝ → ℝ) (α β : ℝ) : mixHolderDiffSet h α β =
    {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ x' ∈ Set.Icc (-1 : ℝ) 1,
      ∃ y ∈ Set.Icc (-1 : ℝ) 1, ∃ y' ∈ Set.Icc (-1 : ℝ) 1,
      x ≠ x' ∧ y ≠ y' ∧
        r = |h x y - h x' y - h x y' + h x' y'| / (|x - x'| ^ α * |y - y'| ^ β)} := rfl

/-- Mixed `(α, β)`-Hölder seminorm `[[h]]_{α,β}^{(\mathrm{mix})}` on `[-1, 1]^2`. -/
noncomputable def mixHolderSeminorm (h : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  sSup (mixHolderDiffSet h α β)

/-- Unfolding lemma for `mixHolderSeminorm`. -/
theorem mixHolderSeminorm_def (h : ℝ → ℝ → ℝ) (α β : ℝ) :
    mixHolderSeminorm h α β = sSup (mixHolderDiffSet h α β) := rfl

/-- The mixed Hölder seminorm is nonnegative. -/
theorem mixHolderSeminorm_nonneg (h : ℝ → ℝ → ℝ) (α β : ℝ) : 0 ≤ mixHolderSeminorm h α β :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; positivity)

/-- Rectangular mixed-difference bound on `[-1, 1]^2` in terms of `mixHolderSeminorm`. -/
theorem abs_mix_diff_le_mixHolderSeminorm {h : ℝ → ℝ → ℝ} {α β : ℝ}
    (hh : BddAbove (mixHolderDiffSet h α β)) (hα : 0 < α) (hβ : 0 < β) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1,
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ y' ∈ Set.Icc (-1 : ℝ) 1,
      |h x y - h x' y - h x y' + h x' y'| ≤
        mixHolderSeminorm h α β * |x - x'| ^ α * |y - y'| ^ β := by
  intro x hx x' hx' y hy y' hy'
  rcases eq_or_ne x x' with rfl | hxx'
  · simp [Real.zero_rpow hα.ne']
  · rcases eq_or_ne y y' with rfl | hyy'
    · simp [Real.zero_rpow hβ.ne']
    · have hpos : 0 < |x - x'| ^ α * |y - y'| ^ β :=
        mul_pos (Real.rpow_pos_of_pos (abs_sub_pos.mpr hxx') α)
          (Real.rpow_pos_of_pos (abs_sub_pos.mpr hyy') β)
      rw [mul_assoc]
      exact (div_le_iff₀ hpos).mp (le_csSup hh ⟨x, hx, x', hx', y, hy, y', hy', hxx', hyy', rfl⟩)

/-- Supremum norm `‖f‖_{L^∞([-1, 1]^2)}` on the square `[-1, 1]^2`. -/
noncomputable def boxSupNorm (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = |f x y|}

/-- Unfolding lemma for `boxSupNorm`. -/
theorem boxSupNorm_def (f : ℝ → ℝ → ℝ) : boxSupNorm f =
    sSup {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = |f x y|} := rfl

/-- The box supremum norm is nonnegative. -/
theorem boxSupNorm_nonneg (f : ℝ → ℝ → ℝ) : 0 ≤ boxSupNorm f :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; positivity)

/-- Boundedness predicate for `|f|` on `[-1, 1]^2`. -/
def IsBoxSupBounded (f : ℝ → ℝ → ℝ) : Prop :=
  BddAbove {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = |f x y|}

/-- Unfolding lemma for `IsBoxSupBounded`. -/
theorem isBoxSupBounded_def (f : ℝ → ℝ → ℝ) : IsBoxSupBounded f ↔
    BddAbove {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y ∈ Set.Icc (-1 : ℝ) 1, r = |f x y|} := Iff.rfl

/-- Pointwise bound by `boxSupNorm` on `[-1, 1]^2`. -/
theorem abs_apply_le_boxSupNorm {f : ℝ → ℝ → ℝ} (hf : IsBoxSupBounded f)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |f x y| ≤ boxSupNorm f := le_csSup hf ⟨x, hx, y, hy, rfl⟩

/-- Order-`q` partial derivative in the first variable within `[-1, 1]`. -/
noncomputable def partialX {Y : Type*} (q : ℕ) (f : ℝ → Y → ℝ) (x : ℝ) (y : Y) : ℝ :=
  iteratedDerivWithin q (fun t ↦ f t y) (Set.Icc (-1 : ℝ) 1) x

/-- Unfolding lemma for `partialX`. -/
@[simp, grind =]
theorem partialX_def {Y : Type*} (q : ℕ) (f : ℝ → Y → ℝ) (x : ℝ) (y : Y) :
    partialX q f x y = iteratedDerivWithin q (fun t ↦ f t y) (Set.Icc (-1 : ℝ) 1) x := rfl

/-- Slice `C^q` regularity in the first variable on `[-1, 1]`, uniformly for `y ∈ [-1, 1]`. -/
def HasPartialX (q : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ y ∈ Set.Icc (-1 : ℝ) 1, ContDiffOn ℝ q (fun x ↦ f x y) (Set.Icc (-1 : ℝ) 1)

/-- Unfolding lemma for `HasPartialX`. -/
theorem hasPartialX_def (q : ℕ) (f : ℝ → ℝ → ℝ) : HasPartialX q f ↔
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ContDiffOn ℝ q (fun x ↦ f x y) (Set.Icc (-1 : ℝ) 1) := Iff.rfl

/-- Order-`q` partial derivative in the second variable within `[-1, 1]`. -/
noncomputable def partialY (q : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDerivWithin q (fun s ↦ f x s) (Set.Icc (-1 : ℝ) 1) y

/-- Unfolding lemma for `partialY`. -/
@[simp, grind =]
theorem partialY_def (q : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY q f x y = iteratedDerivWithin q (fun s ↦ f x s) (Set.Icc (-1 : ℝ) 1) y := rfl

/-- Slice `C^q` regularity in the second variable on `[-1, 1]`, uniformly for `x ∈ [-1, 1]`. -/
def HasPartialY (q : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffOn ℝ q (fun y ↦ f x y) (Set.Icc (-1 : ℝ) 1)

/-- Unfolding lemma for `HasPartialY`. -/
theorem hasPartialY_def (q : ℕ) (f : ℝ → ℝ → ℝ) : HasPartialY q f ↔
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffOn ℝ q (fun y ↦ f x y) (Set.Icc (-1 : ℝ) 1) := Iff.rfl

end HolderSeminorms

section LagrangeInterpolation

/-- The `i`-th Lagrange basis polynomial at nodes `t : Fin (r + 1) → ℝ`, evaluated at `s`. -/
noncomputable def lagrangeBasis {r : ℕ} (t : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (s : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (s - t j) / (t i - t j)

/-- Unfolding lemma for `lagrangeBasis`. -/
theorem lagrangeBasis_def {r : ℕ} (t : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (s : ℝ) :
    lagrangeBasis t i s = ∏ j ∈ Finset.univ.erase i, (s - t j) / (t i - t j) := rfl

/-- Lagrange interpolant of `g` at nodes `t : Fin (r + 1) → ℝ`, evaluated at `s`. -/
noncomputable def lagrangeInterp {r : ℕ} (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin (r + 1), g (t i) * lagrangeBasis t i s

/-- Unfolding lemma for `lagrangeInterp`. -/
theorem lagrangeInterp_def {r : ℕ} (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ) (s : ℝ) :
    lagrangeInterp t g s = ∑ i : Fin (r + 1), g (t i) * lagrangeBasis t i s := rfl

/-- Univariate Lagrange interpolation residual `(R_t g)(s) = g s - (I_t g)(s)`. -/
noncomputable def lagrangeResidual {r : ℕ} (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s - lagrangeInterp t g s

/-- Unfolding lemma for `lagrangeResidual`. -/
theorem lagrangeResidual_def {r : ℕ} (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ) (s : ℝ) :
    lagrangeResidual t g s = g s - lagrangeInterp t g s := rfl

/-- Bivariate Lagrange interpolation residual applied along the first variable at nodes `ξ`. -/
noncomputable def lagrangeResidualX {r : ℕ} (ξ : Fin (r + 1) → ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  lagrangeResidual ξ (fun t ↦ φ t y) x

/-- Unfolding lemma for `lagrangeResidualX`. -/
theorem lagrangeResidualX_def {r : ℕ} (ξ : Fin (r + 1) → ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    lagrangeResidualX ξ φ x y = lagrangeResidual ξ (fun t ↦ φ t y) x := rfl

/-- Bivariate Lagrange interpolation residual applied along the second variable at nodes `η`. -/
noncomputable def lagrangeResidualY {r : ℕ} (η : Fin (r + 1) → ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  lagrangeResidual η (fun s ↦ φ x s) y

/-- Unfolding lemma for `lagrangeResidualY`. -/
theorem lagrangeResidualY_def {r : ℕ} (η : Fin (r + 1) → ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    lagrangeResidualY η φ x y = lagrangeResidual η (fun s ↦ φ x s) y := rfl

private lemma lagrangeInterp_eq_eval_interpolate {r : ℕ} (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ) :
    lagrangeInterp t g =
      fun s ↦ (Lagrange.interpolate Finset.univ t (fun i ↦ g (t i))).eval s := by
  ext s
  simp only [lagrangeInterp, lagrangeBasis, Lagrange.interpolate_apply, Lagrange.basis,
    Lagrange.basisDivisor, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, inv_mul_eq_div]

/-- At each distinct interpolation node `t k`, the Lagrange interpolation residual vanishes. -/
theorem lagrangeResidual_eq_zero_of_mem {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht : Function.Injective t) (g : ℝ → ℝ) (k : Fin (r + 1)) :
    lagrangeResidual t g (t k) = 0 := by
  rw [lagrangeResidual_def, lagrangeInterp_eq_eval_interpolate]
  dsimp only
  rw [Lagrange.eval_interpolate_at_node (fun i ↦ g (t i)) ht.injOn (Finset.mem_univ k), sub_self]

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (n : ℕ∞ω)
    (hF : ∀ i ∈ s, ContDiff ℝ n (F i)) : ContDiff ℝ n (fun x ↦ ∏ i ∈ s, F i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using contDiff_const
  | @cons a s ha ih =>
      have hconv : (fun x ↦ ∏ i ∈ Finset.cons a s ha, F i x) =
          fun x ↦ F a x * ∏ i ∈ s, F i x := by ext x; exact Finset.prod_cons ha
      rw [hconv]
      exact (hF a (Finset.mem_cons_self _ _)).mul
        (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

/-- The Lagrange interpolant is smooth of every order `n : ℕ∞ω` on `ℝ`. -/
theorem contDiff_lagrangeInterp {r : ℕ} (t : Fin (r + 1) → ℝ) (g : ℝ → ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (lagrangeInterp t g) := by
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_finset_prod _ _ n fun j _ ↦ ?_)
  exact (contDiff_id.sub contDiff_const).div_const _

private lemma iteratedDerivWithin_polynomial_eval (P : Polynomial ℝ) (k : ℕ) :
    Set.EqOn (iteratedDerivWithin k (fun s ↦ P.eval s) (Set.Icc (-1 : ℝ) 1))
      (fun s ↦ (Polynomial.derivative^[k] P).eval s) (Set.Icc (-1 : ℝ) 1) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx), Function.iterate_succ_apply']
      exact (Polynomial.derivative^[k] P).derivWithin (uniqueDiffOn_Icc (by norm_num) x hx)

private lemma natDegree_iterate_derivative_le (P : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k] P).natDegree ≤ P.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right ih 1)

/-- For `r + 1` distinct nodes, the `r`-th within-interval derivative of the Lagrange
interpolant is constant on `[-1, 1]`. -/
theorem iteratedDerivWithin_lagrangeInterp_const {r : ℕ} {t : Fin (r + 1) → ℝ}
    (ht : Function.Injective t) (g : ℝ → ℝ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      iteratedDerivWithin r (lagrangeInterp t g) (Set.Icc (-1 : ℝ) 1) x =
        iteratedDerivWithin r (lagrangeInterp t g) (Set.Icc (-1 : ℝ) 1) y := by
  intro x hx y hy
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ t (fun i ↦ g (t i))
  have hdeg : P.degree ≤ ((Finset.univ : Finset (Fin (r + 1))).card - 1 : ℕ) :=
    Lagrange.degree_interpolate_le (fun i ↦ g (t i)) ht.injOn
  rw [Finset.card_fin, Nat.add_sub_cancel] at hdeg
  have hP_deg : P.natDegree ≤ r := Polynomial.natDegree_le_of_degree_le hdeg
  have hderiv_deg : (Polynomial.derivative^[r] P).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative_le P r).trans
      (Nat.sub_eq_zero_of_le hP_deg).le)
  rw [lagrangeInterp_eq_eval_interpolate, iteratedDerivWithin_polynomial_eval P r hx,
    iteratedDerivWithin_polynomial_eval P r hy, Polynomial.eq_C_of_natDegree_eq_zero hderiv_deg]
  simp

end LagrangeInterpolation

section InterpolationBounds

private lemma rolle_iteratedDerivWithin_zeros {q : ℕ} {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ q r (Set.Icc (-1 : ℝ) 1)) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (k : ℕ) (hk : k ≤ q) (z₀ : Fin (q + 1) → ℝ) (hz₀Mono : StrictMono z₀)
    (hz₀Mem : ∀ i, z₀ i ∈ Set.Icc a b) (hz₀Zero : ∀ i, r (z₀ i) = 0) :
    ∃ z : Fin (q + 1 - k) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Set.Icc a b) ∧
      (∀ i, iteratedDerivWithin k r (Set.Icc (-1 : ℝ) 1) (z i) = 0) := by
  induction k with
  | zero =>
      exact ⟨z₀, hz₀Mono, hz₀Mem, fun i ↦ by rw [iteratedDerivWithin_zero]; exact hz₀Zero i⟩
  | succ k ih =>
      have hk_le : k ≤ q := Nat.le_of_succ_le hk
      obtain ⟨z, hzMono, hzMem, hzZero⟩ := ih hk_le
      have hsub : ∀ i : Fin (q + 1 - (k + 1)),
          ∃ c ∈ Set.Ioo (z ⟨i.val, by omega⟩) (z ⟨i.val + 1, by omega⟩),
            iteratedDerivWithin (k + 1) r (Set.Icc (-1 : ℝ) 1) c = 0 := by
        intro i
        let i₀ : Fin (q + 1 - k) := ⟨i.val, by omega⟩
        let i₁ : Fin (q + 1 - k) := ⟨i.val + 1, by omega⟩
        have hi_lt : z i₀ < z i₁ := hzMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
        have hcont : ContinuousOn (iteratedDerivWithin k r (Set.Icc (-1 : ℝ) 1))
            (Set.Icc (z i₀) (z i₁)) :=
          (hr.continuousOn_iteratedDerivWithin (by exact_mod_cast hk_le)
            (uniqueDiffOn_Icc (by norm_num))).mono fun x hx ↦
              ⟨le_trans (le_trans ha (hzMem i₀).1) hx.1, le_trans hx.2 (le_trans (hzMem i₁).2 hb)⟩
        have hderiv : ∀ x ∈ Set.Ioo (z i₀) (z i₁),
            HasDerivAt (iteratedDerivWithin k r (Set.Icc (-1 : ℝ) 1))
              (iteratedDerivWithin (k + 1) r (Set.Icc (-1 : ℝ) 1) x) x := fun x hx ↦
          hr.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hk)
            (Icc_mem_nhds (lt_of_le_of_lt (le_trans ha (hzMem i₀).1) hx.1)
              (lt_of_lt_of_le hx.2 (le_trans (hzMem i₁).2 hb)))
        exact exists_hasDerivAt_eq_zero hi_lt hcont ((hzZero i₀).trans (hzZero i₁).symm) hderiv
      choose z' hz'Ioo hz'Zero using hsub
      refine ⟨z', ?_, ?_, hz'Zero⟩
      · intro i j hij
        exact lt_of_lt_of_le (hz'Ioo i).2 (le_trans (hzMono.monotone (Fin.mk_le_mk.mpr hij))
          (hz'Ioo j).1.le)
      · intro i
        exact ⟨le_trans (hzMem ⟨i.val, by omega⟩).1 (hz'Ioo i).1.le,
          le_trans (hz'Ioo i).2.le (hzMem ⟨i.val + 1, by omega⟩).2⟩

private lemma abs_sub_le_mul_abs_sub_of_hasDerivAt {f f' : ℝ → ℝ} {a b B : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'B : ∀ x ∈ Set.Ioo a b, |f' x| ≤ B)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |f x - f y| ≤ B * |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hf.mono fun z hz ↦ ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩)
      (fun z hz ↦ hf' z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    rw [show f x - f y = -f' c * (y - x) by rw [hslope]; field_simp [sub_ne_zero.mpr hxy.ne']; ring,
      abs_mul, abs_neg, abs_sub_comm x y]
    exact mul_le_mul_of_nonneg_right
      (hf'B c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hyx
      (hf.mono fun z hz ↦ ⟨le_trans hy.1 hz.1, le_trans hz.2 hx.2⟩)
      (fun z hz ↦ hf' z ⟨lt_of_le_of_lt hy.1 hz.1, lt_of_lt_of_le hz.2 hx.2⟩)
    rw [show f x - f y = f' c * (x - y) by
      rw [hslope]; field_simp [sub_ne_zero.mpr hyx.ne'], abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hf'B c ⟨lt_of_le_of_lt hy.1 hc.1, lt_of_lt_of_le hc.2 hx.2⟩) (abs_nonneg _)

/-- **Univariate Hölder interpolation estimate**: if `g` is `C^q` on `[-1, 1]` and its `q`-th
within-interval derivative has finite `α`-Hölder seminorm (`0 < α`), then for strictly
increasing nodes `t₀ < ⋯ < t_{q+1}` in `[-1, 1]`, the Lagrange interpolation residual at `t_{q+1}`
from `t₀, …, t_q` is bounded by `[[g^{(q)}]]_α (t_{q+1} - t₀)^{q + α}`. -/
theorem holder_lagrange_interpolation_bound
    (q : ℕ) (α : ℝ) (hα0 : 0 < α)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ q g (Set.Icc (-1 : ℝ) 1))
    (hgBdd : BddAbove (holderDiffSet (iteratedDerivWithin q g (Set.Icc (-1 : ℝ) 1)) α))
    (t : Fin (q + 2) → ℝ) (htI : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) (htMono : StrictMono t) :
    |lagrangeResidual (fun i : Fin (q + 1) ↦ t i.castSucc) g (t (Fin.last (q + 1)))| ≤
      holderSeminorm (iteratedDerivWithin q g (Set.Icc (-1 : ℝ) 1)) α *
        (t (Fin.last (q + 1)) - t 0) ^ ((q : ℝ) + α) := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  let tPrefix : Fin (q + 1) → ℝ := fun i ↦ t i.castSucc
  let P : ℝ → ℝ := lagrangeInterp tPrefix g
  let r : ℝ → ℝ := lagrangeResidual tPrefix g
  let a : ℝ := t 0
  let b : ℝ := t (Fin.last (q + 1))
  let h : ℝ := b - a
  have hI_unique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hz₀Mono : StrictMono tPrefix := fun i j hij ↦ htMono (Fin.mk_lt_mk.mpr hij)
  have htPrefix_inj : Function.Injective tPrefix := hz₀Mono.injective
  have hP_cd : ContDiffOn ℝ q P I := (contDiff_lagrangeInterp tPrefix g q).contDiffOn
  have hr_cd : ContDiffOn ℝ q r I := hg.sub hP_cd
  have hz₀Mem : ∀ i : Fin (q + 1), tPrefix i ∈ Set.Icc a b := fun i ↦
    ⟨htMono.monotone (Fin.zero_le _), htMono.monotone (Fin.le_last _)⟩
  have hzeros : ∀ k ≤ q, ∃ ζ ∈ Set.Icc a b, iteratedDerivWithin k r I ζ = 0 := fun k hk ↦ by
    obtain ⟨z, _, hzMem, hzZero⟩ :=
      rolle_iteratedDerivWithin_zeros hr_cd (htI 0).1 (htI (Fin.last (q + 1))).2 k hk
        tPrefix hz₀Mono hz₀Mem (lagrangeResidual_eq_zero_of_mem htPrefix_inj g)
    exact ⟨z ⟨0, by omega⟩, hzMem _, hzZero _⟩
  let C : ℝ := holderSeminorm (iteratedDerivWithin q g I) α
  have hC0 : 0 ≤ C := holderSeminorm_nonneg _ α
  have hab_lt : a < b := htMono (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ q))
  have hh_pos : 0 < h := sub_pos.mpr hab_lt
  have hab_sub_I : Set.Icc a b ⊆ I := fun x hx ↦
    ⟨le_trans (htI 0).1 hx.1, le_trans hx.2 (htI (Fin.last (q + 1))).2⟩
  have hbound : ∀ m ≤ q, ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin (q - m) r I x| ≤ C * h ^ m * h ^ α := by
    intro m hm
    induction m with
    | zero =>
        intro x hx
        rw [Nat.sub_zero, pow_zero, mul_one]
        obtain ⟨ζ, hζ_ab, hζ_zero⟩ := hzeros q le_rfl
        have hxI : x ∈ I := hab_sub_I hx
        have hζI : ζ ∈ I := hab_sub_I hζ_ab
        have hsub_x := iteratedDerivWithin_sub hxI hI_unique (hg x hxI) (hP_cd x hxI)
        have hsub_ζ := iteratedDerivWithin_sub hζI hI_unique (hg ζ hζI) (hP_cd ζ hζI)
        have hP_const := iteratedDerivWithin_lagrangeInterp_const htPrefix_inj g x hxI ζ hζI
        have hdiff_eq : iteratedDerivWithin q r I x =
            iteratedDerivWithin q g I x - iteratedDerivWithin q g I ζ := by
          have hr_zero : iteratedDerivWithin q r I ζ = 0 := hζ_zero
          change iteratedDerivWithin q (g - P) I x = _
          change iteratedDerivWithin q (g - P) I ζ = 0 at hr_zero
          change iteratedDerivWithin q P I x = iteratedDerivWithin q P I ζ at hP_const
          rw [hsub_x, hP_const]
          rw [hsub_ζ] at hr_zero
          linarith
        rw [hdiff_eq]
        have hdist : |x - ζ| ≤ h := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hx.1, hx.2, hζ_ab.1, hζ_ab.2]
        exact (abs_sub_le_holderSeminorm hgBdd hα0 x hxI ζ hζI).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hα0.le) hC0)
    | succ m ih =>
        intro x hx
        have hm_le : m ≤ q := Nat.le_of_succ_le hm
        have hk_lt : q - (m + 1) < q := by omega
        have hk_le : q - (m + 1) ≤ q := by omega
        obtain ⟨ζ, hζ_ab, hζ_zero⟩ := hzeros (q - (m + 1)) hk_le
        have hcont : ContinuousOn (iteratedDerivWithin (q - (m + 1)) r I) (Set.Icc a b) :=
          (hr_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk_le)
            hI_unique).mono hab_sub_I
        have hderiv : ∀ y ∈ Set.Ioo a b,
            HasDerivAt (iteratedDerivWithin (q - (m + 1)) r I)
              (iteratedDerivWithin (q - m) r I y) y := fun y hy ↦ by
          rw [show q - m = q - (m + 1) + 1 by omega]
          exact hr_cd.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hk_lt)
            (Icc_mem_nhds (lt_of_le_of_lt (htI 0).1 hy.1)
              (lt_of_lt_of_le hy.2 (htI (Fin.last (q + 1))).2))
        have hmvt := abs_sub_le_mul_abs_sub_of_hasDerivAt hcont hderiv
          (fun y hy ↦ ih hm_le y ⟨hy.1.le, hy.2.le⟩) hx hζ_ab
        rw [hζ_zero, sub_zero] at hmvt
        have hdist : |x - ζ| ≤ h := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hx.1, hx.2, hζ_ab.1, hζ_ab.2]
        exact (hmvt.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq
          (by rw [pow_succ]; ring)
  have h0 := hbound q le_rfl b ⟨hab_lt.le, le_rfl⟩
  rw [Nat.sub_self, iteratedDerivWithin_zero] at h0
  exact h0.trans_eq (by rw [← Real.rpow_natCast h q, mul_assoc, ← Real.rpow_add hh_pos])

private lemma iteratedDerivWithin_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (n : ℕ) {U : Set ℝ} (hU : UniqueDiffOn ℝ U) {x : ℝ} (hx : x ∈ U)
    (hF : ∀ i ∈ s, ContDiffOn ℝ n (F i) U) :
    iteratedDerivWithin n (fun t ↦ ∑ i ∈ s, F i t) U x =
      ∑ i ∈ s, iteratedDerivWithin n (F i) U x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | @cons a s ha ih =>
      have hs_cd : ∀ i ∈ s, ContDiffOn ℝ n (F i) U := fun i hi ↦
        hF i (Finset.mem_cons_of_mem hi)
      have hconv : (fun t ↦ ∑ i ∈ Finset.cons a s ha, F i t) =
          fun t ↦ F a t + ∑ i ∈ s, F i t := by ext t; exact Finset.sum_cons ha
      rw [hconv, iteratedDerivWithin_fun_add hx hU (hF a (Finset.mem_cons_self _ _) x hx)
        (ContDiffOn.sum hs_cd x hx), ih hs_cd, Finset.sum_cons ha]

/-- **Bivariate Hölder interpolation estimate**: if `∂_x^{q_x} f` and `∂_y^{q_y} ∂_x^{q_x} f`
exist on `[-1, 1]^2` and `∂_y^{q_y} ∂_x^{q_x} f` has finite mixed `(α_x, α_y)`-Hölder seminorm
(`0 < α_x, α_y`), then the iterated Lagrange interpolation residual at `(ξ_{q_x+1}, η_{q_y+1})`
is bounded by
`[[∂_y^{q_y} ∂_x^{q_x} f]]_{α_x, α_y}^{(\mathrm{mix})} h_x^{q_x + α_x} h_y^{q_y + α_y}`. -/
theorem bivariate_holder_interpolation_bound
    (q_x q_y : ℕ) (α_x α_y : ℝ)
    (hαx0 : 0 < α_x) (hαy0 : 0 < α_y)
    (f : ℝ → ℝ → ℝ) (hfx : HasPartialX q_x f) (hfxy : HasPartialY q_y (partialX q_x f))
    (hmixBdd : BddAbove (mixHolderDiffSet (partialY q_y (partialX q_x f)) α_x α_y))
    (ξ : Fin (q_x + 2) → ℝ) (hξI : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hξMono : StrictMono ξ)
    (η : Fin (q_y + 2) → ℝ) (hηI : ∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) (hηMono : StrictMono η) :
    |lagrangeResidualX (fun i : Fin (q_x + 1) ↦ ξ i.castSucc)
        (lagrangeResidualY (fun j : Fin (q_y + 1) ↦ η j.castSucc) f)
        (ξ (Fin.last (q_x + 1))) (η (Fin.last (q_y + 1)))| ≤
      mixHolderSeminorm (partialY q_y (partialX q_x f)) α_x α_y *
        (ξ (Fin.last (q_x + 1)) - ξ 0) ^ ((q_x : ℝ) + α_x) *
        (η (Fin.last (q_y + 1)) - η 0) ^ ((q_y : ℝ) + α_y) := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  let ξPrefix : Fin (q_x + 1) → ℝ := fun i ↦ ξ i.castSucc
  let ηPrefix : Fin (q_y + 1) → ℝ := fun j ↦ η j.castSucc
  let ηLast : ℝ := η (Fin.last (q_y + 1))
  let hy : ℝ := ηLast - η 0
  let hx : ℝ := ξ (Fin.last (q_x + 1)) - ξ 0
  let K : ℝ → ℝ → ℝ := partialY q_y (partialX q_x f)
  let Mmix : ℝ := mixHolderSeminorm K α_x α_y
  have hy0 : 0 ≤ hy := sub_nonneg.mpr (hηMono.monotone (Fin.zero_le _))
  have hI_unique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  let G : ℝ → ℝ := fun x ↦ lagrangeResidualY ηPrefix f x ηLast
  have hG_cd : ContDiffOn ℝ q_x G I :=
    (hfx ηLast (hηI _)).sub (ContDiffOn.sum fun j _ ↦
      (hfx (ηPrefix j) (hηI _)).mul contDiffOn_const)
  have hG_deriv : ∀ x ∈ I, iteratedDerivWithin q_x G I x =
      lagrangeResidual ηPrefix (fun s ↦ partialX q_x f x s) ηLast := fun x hxI ↦ by
    have hterm_cd : ∀ j ∈ (Finset.univ : Finset (Fin (q_y + 1))),
        ContDiffOn ℝ q_x (fun t ↦ f t (ηPrefix j) * lagrangeBasis ηPrefix j ηLast) I :=
      fun j _ ↦ (hfx (ηPrefix j) (hηI _)).mul contDiffOn_const
    change iteratedDerivWithin q_x ((fun t ↦ f t ηLast) -
      fun t ↦ ∑ j : Fin (q_y + 1), f t (ηPrefix j) * lagrangeBasis ηPrefix j ηLast) I x = _
    rw [iteratedDerivWithin_sub hxI hI_unique (hfx ηLast (hηI _) x hxI)
      (ContDiffOn.sum hterm_cd x hxI),
      iteratedDerivWithin_finset_sum Finset.univ _ q_x hI_unique hxI hterm_cd]
    simp [I, lagrangeResidual_def, lagrangeInterp_def]
  have hG_diff_bound : ∀ u ∈ I, ∀ v ∈ I,
      |iteratedDerivWithin q_x G I u - iteratedDerivWithin q_x G I v| ≤
        (Mmix * hy ^ ((q_y : ℝ) + α_y)) * |u - v| ^ α_x := fun u hu v hv ↦ by
    rw [hG_deriv u hu, hG_deriv v hv]
    let H : ℝ → ℝ := fun s ↦ partialX q_x f u s - partialX q_x f v s
    have hH_deriv : ∀ s ∈ I, iteratedDerivWithin q_y H I s = K u s - K v s := fun s hs ↦
      iteratedDerivWithin_sub hs hI_unique (hfxy u hu s hs) (hfxy v hv s hs)
    have hH_hol_bound : ∀ s ∈ I, ∀ s' ∈ I,
        |iteratedDerivWithin q_y H I s - iteratedDerivWithin q_y H I s'| ≤
          (Mmix * |u - v| ^ α_x) * |s - s'| ^ α_y := fun s hs s' hs' ↦ by
      rw [hH_deriv s hs, hH_deriv s' hs',
        show |(K u s - K v s) - (K u s' - K v s')| = |K u s - K v s - K u s' + K v s'| by ring_nf]
      exact abs_mix_diff_le_mixHolderSeminorm hmixBdd hαx0 hαy0 u hu v hv s hs s' hs'
    obtain ⟨hH_bdd, hH_sem⟩ := holderDiffSet_bddAbove_and_le
      (mul_nonneg (mixHolderSeminorm_nonneg K α_x α_y) (Real.rpow_nonneg (abs_nonneg _) _))
      hH_hol_bound
    have hinterp_H := holder_lagrange_interpolation_bound q_y α_y hαy0 H
      ((hfxy u hu).sub (hfxy v hv)) hH_bdd η hηI hηMono
    have hres_eq : lagrangeResidual ηPrefix (fun s ↦ partialX q_x f u s) ηLast -
        lagrangeResidual ηPrefix (fun s ↦ partialX q_x f v s) ηLast =
        lagrangeResidual ηPrefix H ηLast := by
      simp only [lagrangeResidual_def, lagrangeInterp_def, H]
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hres_eq]
    exact (hinterp_H.trans (mul_le_mul_of_nonneg_right hH_sem (Real.rpow_nonneg hy0 _))).trans_eq
      (by ring)
  obtain ⟨hG_bdd, hG_sem⟩ := holderDiffSet_bddAbove_and_le
    (mul_nonneg (mixHolderSeminorm_nonneg K α_x α_y) (Real.rpow_nonneg hy0 _)) hG_diff_bound
  have hinterp_G :=
    holder_lagrange_interpolation_bound q_x α_x hαx0 G hG_cd hG_bdd ξ hξI hξMono
  change |lagrangeResidual ξPrefix G (ξ (Fin.last (q_x + 1)))| ≤
    Mmix * hx ^ ((q_x : ℝ) + α_x) * hy ^ ((q_y : ℝ) + α_y)
  exact (hinterp_G.trans (mul_le_mul_of_nonneg_right hG_sem
    (Real.rpow_nonneg (sub_nonneg.mpr (hξMono.monotone (Fin.zero_le _))) _))).trans_eq (by ring)

end InterpolationBounds

section ConsecutiveSpanProduct

/-- Local node-span factor `1` for `i < q` and `(z_i - z_{i-q})^μ` for `i ≥ q`. -/
noncomputable def spanTerm {n : ℕ} (z : Fin n → ℝ) (q : ℕ) (μ : ℝ) (i : Fin n) : ℝ :=
  if h : i.val < q then 1 else (z i - z ⟨i.val - q, by omega⟩) ^ μ

/-- Unfolding lemma for `spanTerm`. -/
theorem spanTerm_def {n : ℕ} (z : Fin n → ℝ) (q : ℕ) (μ : ℝ) (i : Fin n) :
    spanTerm z q μ i = if h : i.val < q then 1 else (z i - z ⟨i.val - q, by omega⟩) ^ μ := rfl

/-- Positivity of `spanTerm z q μ i` for strictly increasing nodes `z` and `q ≥ 1`. -/
theorem spanTerm_pos {n q : ℕ} (hq : 1 ≤ q) (μ : ℝ)
    (z : Fin n → ℝ) (hzMono : StrictMono z) (i : Fin n) :
    0 < spanTerm z q μ i := by
  rw [spanTerm_def]
  split_ifs with hi
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (sub_pos.mpr (hzMono (Fin.mk_lt_mk.mpr (by omega)))) μ

/-- **Consecutive span product bound**: for `n ≥ 1`, `q ≥ 1`, `μ > 0`, and strictly increasing
nodes `z₀ < ⋯ < z_{n-1}` in `[-1, 1]`, the geometric mean of `spanTerm z q μ` is at most
`(3 q)^μ n^{-μ}`. -/
theorem consecutive_span_product_le
    (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) (μ : ℝ) (hμ : 0 < μ)
    (z : Fin n → ℝ) (hzI : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (hzMono : StrictMono z) :
    (∏ i : Fin n, spanTerm z q μ i) ^ (1 / (n : ℝ)) ≤ (3 * (q : ℝ)) ^ μ * (n : ℝ) ^ (-μ) := by
  let hSpan : Fin n → ℝ := fun i ↦
    if h : i.val < q then 1 else z i - z ⟨i.val - q, by omega⟩
  have hh_nonneg : ∀ i : Fin n, 0 ≤ hSpan i := fun i ↦ by
    dsimp [hSpan]; split_ifs with hi
    · exact zero_le_one
    · exact sub_nonneg.mpr (hzMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hprod_eq : (∏ i : Fin n, spanTerm z q μ i) = (∏ i : Fin n, hSpan i) ^ μ := by
    have h1 : ∏ i : Fin n, spanTerm z q μ i = ∏ i : Fin n, hSpan i ^ μ :=
      Finset.prod_congr rfl fun i _ ↦ by dsimp [spanTerm, hSpan]; split_ifs <;> simp
    rw [h1, Real.finsetProd_rpow Finset.univ hSpan (fun i _ ↦ hh_nonneg i) μ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hamgm : (∏ i : Fin n, hSpan i) ^ (1 / (n : ℝ)) ≤ (∑ i : Fin n, hSpan i) / (n : ℝ) := by
    simpa [one_div] using Real.geom_mean_le_arith_mean Finset.univ (fun _ ↦ (1 : ℝ)) hSpan
      (fun _ _ ↦ zero_le_one) (by simp [hn_pos]) (fun i _ ↦ hh_nonneg i)
  let zExt : ℕ → ℝ := fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0
  have hzExt_lt : ∀ {k : ℕ} (hk : k < n), zExt k = z ⟨k, hk⟩ := fun hk ↦ dite_eq_left hk
  let δ : ℕ → ℝ := fun k ↦ zExt (k + 1) - zExt k
  have hδ_nonneg : ∀ k ∈ Finset.range (n - 1), 0 ≤ δ k := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    dsimp [δ]; rw [hzExt_lt (by omega), hzExt_lt (by omega)]
    exact sub_nonneg.mpr (hzMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)))
  have hspan_sum : ∑ i : Fin n, hSpan i ≤ 3 * (q : ℝ) := by
    let sLt := Finset.univ.filter (fun i : Fin n ↦ i.val < q)
    let sGe := Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < q)
    have hsplit : ∑ i : Fin n, hSpan i = (∑ i ∈ sLt, hSpan i) + (∑ i ∈ sGe, hSpan i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < q) hSpan).symm
    have hsLt_le : ∑ i ∈ sLt, hSpan i ≤ q := by
      have heq : ∑ i ∈ sLt, hSpan i = (sLt.card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hSpan, (Finset.mem_filter.mp hi).2]
      rw [heq]
      have hinj : Set.InjOn Fin.val (sLt : Set (Fin n)) := fun a _ b _ h ↦ Fin.ext h
      exact Nat.cast_le.mpr <| (Finset.card_image_of_injOn hinj).symm.trans_le <|
        (Finset.card_le_card fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2).trans (Finset.card_range q).le
    have hsGe_eq : ∑ i ∈ sGe, hSpan i = ∑ i ∈ sGe, ∑ k ∈ Finset.Ico (i.val - q) i.val, δ k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_not : ¬ i.val < q := (Finset.mem_filter.mp hi).2
      have hspan_i : hSpan i = zExt i.val - zExt (i.val - q) := by
        dsimp [hSpan]; rw [dite_eq_right hi_not, hzExt_lt i.isLt, hzExt_lt (by omega)]
      rw [hspan_i, Finset.sum_Ico_eq_sum_range]
      have htele := Finset.sum_range_sub (fun k ↦ zExt ((i.val - q) + k)) (i.val - (i.val - q))
      rw [show (i.val - q) + (i.val - (i.val - q)) = i.val by omega, add_zero] at htele
      rw [← htele]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [δ, add_assoc]
    have hsGe_swap : (∑ i ∈ sGe, ∑ k ∈ Finset.Ico (i.val - q) i.val, δ k) =
        ∑ k ∈ Finset.range (n - 1),
          (∑ i ∈ sGe, if k ∈ Finset.Ico (i.val - q) i.val then (1 : ℝ) else 0) * δ k := by
      have hrewrite : ∀ i ∈ sGe, (∑ k ∈ Finset.Ico (i.val - q) i.val, δ k) =
          ∑ k ∈ Finset.range (n - 1), if k ∈ Finset.Ico (i.val - q) i.val then δ k else 0 := by
        intro i _; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hcount_le : ∀ k : ℕ,
        (∑ i ∈ sGe, if k ∈ Finset.Ico (i.val - q) i.val then (1 : ℝ) else 0) ≤ q := fun k ↦ by
      let sK := sGe.filter (fun i : Fin n ↦ k ∈ Finset.Ico (i.val - q) i.val)
      have heq : (∑ i ∈ sGe, if k ∈ Finset.Ico (i.val - q) i.val then (1 : ℝ) else 0) =
          (sK.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [heq]
      have hinj : Set.InjOn Fin.val (sK : Set (Fin n)) := fun a _ b _ h ↦ Fin.ext h
      have hcard : sK.card ≤ q := calc
        sK.card = (sK.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico (k + 1) (k + 1 + q)).card := Finset.card_le_card fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
            rw [Finset.mem_filter, Finset.mem_Ico] at hi; rw [Finset.mem_Ico]; omega
        _ = q := by simp
      exact Nat.cast_le.mpr hcard
    have hsGe_le : ∑ i ∈ sGe, hSpan i ≤ 2 * (q : ℝ) := by
      rw [hsGe_eq, hsGe_swap]
      calc
        ∑ k ∈ Finset.range (n - 1),
            (∑ i ∈ sGe, if k ∈ Finset.Ico (i.val - q) i.val then (1 : ℝ) else 0) * δ k
            ≤ ∑ k ∈ Finset.range (n - 1), (q : ℝ) * δ k :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hcount_le k) (hδ_nonneg k hk)
        _ = (q : ℝ) * (zExt (n - 1) - zExt 0) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub zExt (n - 1)]
        _ ≤ (q : ℝ) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
              rw [hzExt_lt (by omega : n - 1 < n), hzExt_lt (by omega : 0 < n)]
              linarith [(hzI ⟨n - 1, by omega⟩).2, (hzI ⟨0, by omega⟩).1]
        _ = 2 * (q : ℝ) := by ring
    linarith
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, hSpan i := Finset.prod_nonneg fun i _ ↦ hh_nonneg i
  rw [hprod_eq, ← Real.rpow_mul hprod_nonneg, mul_comm μ _, Real.rpow_mul hprod_nonneg]
  calc
    ((∏ i : Fin n, hSpan i) ^ (1 / (n : ℝ))) ^ μ
        ≤ ((3 * (q : ℝ)) / (n : ℝ)) ^ μ := Real.rpow_le_rpow
          (Real.rpow_nonneg hprod_nonneg _)
          (hamgm.trans (div_le_div_of_nonneg_right hspan_sum hn_pos.le)) hμ.le
    _ = (3 * (q : ℝ)) ^ μ * (n : ℝ) ^ (-μ) := by
          rw [Real.div_rpow (by positivity) hn_pos.le μ, Real.rpow_neg hn_pos.le, div_eq_mul_inv]

end ConsecutiveSpanProduct

end Papers.arxiv_2607_26863

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2603_00125.GeneralizedVectorInvex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Separating Counterexamples for Generalized Vector Invexity (`arXiv:2603.00125v1`, §4.4)

Concrete one-dimensional smooth and nonsmooth examples on `EuclideanSpace ℝ (Fin 1)` separating the
generalized invexity classes and illustrating non-closure of scalar pseudoinvexity and
quasiinvexity under addition from Subsection 4.4 of `arXiv:2603.00125v1` (*KKT conditions for
optimization with generalized invex fuzzy functions*, Ville Rinne, Yury Nikulin, Marko M. Mäkelä):

1. **`V`-pseudoinvex and `V`-quasiinvex without `V`-invexity**: `F(x) = (-x³, -x)` on `ℝ` is both
   `IsVPseudoinvexOn` and `IsVQuasiinvexOn` (with `η(x, u) = x - u` and `β ≡ 1`), yet fails
   `IsVInvexOn` due to the critical point `0 ∈ ∂_C(-x³)(0)`.
2. **Non-closure of pseudoinvexity under addition**: `f₁(x) = 3x` and `f₂(x) = -eˣ` both satisfy
   `IsPseudoinvexOnWRT` for `η(x, u) = x - u`, whereas `f₁ + f₂` attains a strict global maximum at
   `x = log 3` and fails `IsPseudoinvexOn` for every kernel `η`.
3. **Non-closure of quasiinvexity under addition**: `f₁(x) = x²` and `f₂(x) = -x³` both satisfy
   `IsQuasiinvexOnWRT` for `η(x, u) = x - u`, whereas `f₁ + f₂` vanishes at `0` and `1`, equals
   `4 / 27 > 0` at `2 / 3`, and fails both `QuasiconvexOn` and `IsQuasiinvexOnWRT` for
   `η(x, u) = x - u`.
4. **Nonsmooth Bhatia–Garg piecewise examples at `u = 0`**:
   - `ex413Obj` has Clarke generalized gradients `[0, 1]` at `0`, satisfies `IsVPseudoinvexAtWRT`
     at `0` on `[-1, 1]`, and fails `IsVQuasiinvexAtWRT` at `0` both for `ex413Beta` at
     `x = -√(1/3)` and for every positive weight family `β > 0`.
   - `ex414Obj` has Clarke generalized gradients `[0, 1]` at `0`, satisfies `IsVQuasiinvexAtWRT`
     at `0` on `[-1, 1]`, refutes the fixed weight family `ex413Beta` at `x = -1`, and satisfies
     existential `IsVPseudoinvexAtWRT` via `β = (4, 1)`.

## Main declarations

- **Cubic-linear separation**: `ex410Obj`, `isVPseudoinvexOn_ex410Obj`,
  `isVQuasiinvexOn_ex410Obj`, `not_isVInvexOn_ex410Obj`.
- **Pseudoinvex sum counterexample**: `ex411F1`, `ex411F2`, `isPseudoinvexOnWRT_ex411F1`,
  `isPseudoinvexOnWRT_ex411F2`, `not_isPseudoinvexOn_ex411_add`.
- **Quasiinvex sum counterexample**: `ex412F1`, `ex412F2`, `isQuasiinvexOnWRT_ex412F1`,
  `isQuasiinvexOnWRT_ex412F2`, `ex412_add_values`, `not_quasiconvexOn_ex412_add`,
  `not_isQuasiinvexOnWRT_ex412_add`.
- **First piecewise example**: `ex413Set`, `ex413Obj`, `ex413Eta`, `ex413Beta`,
  `clarkeGradSubdiff_ex413Obj_zero_fst`, `clarkeGradSubdiff_ex413Obj_zero_snd`,
  `isVPseudoinvexAtWRT_ex413Obj_zero`, `ex413Obj_not_vquasiinvex_for_ex413Beta`,
  `not_isVQuasiinvexAtWRT_ex413Obj_zero`.
- **Second piecewise example**: `ex414Obj`, `ex414Eta`, `clarkeGradSubdiff_ex414Obj_zero_fst`,
  `clarkeGradSubdiff_ex414Obj_zero_snd`, `isVQuasiinvexAtWRT_ex414Obj_zero`,
  `ex414Obj_not_vpseudoinvex_for_ex413Beta`, `isVPseudoinvexAtWRT_ex414Obj_zero`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`, L631–679):
- Cubic-linear vector example (L631–632): `ex410Obj`, `isVPseudoinvexOn_ex410Obj`,
  `isVQuasiinvexOn_ex410Obj`, `not_isVInvexOn_ex410Obj`.
- Sum of pseudoinvex functions (L637–639): `ex411F1`, `ex411F2`, `isPseudoinvexOnWRT_ex411F1`,
  `isPseudoinvexOnWRT_ex411F2`, `not_isPseudoinvexOn_ex411_add`.
- Sum of quasiinvex functions (L641–642): `ex412F1`, `ex412F2`, `isQuasiinvexOnWRT_ex412F1`,
  `isQuasiinvexOnWRT_ex412F2`, `ex412_add_values`, `not_quasiconvexOn_ex412_add`,
  `not_isQuasiinvexOnWRT_ex412_add`.
- Piecewise `V`-pseudoinvex vs. `V`-quasiinvex example (L645–661): `ex413Set`, `ex413Obj`,
  `ex413Eta`, `ex413Beta`, `clarkeGradSubdiff_ex413Obj_zero_fst`,
  `clarkeGradSubdiff_ex413Obj_zero_snd`, `isVPseudoinvexAtWRT_ex413Obj_zero`,
  `ex413Obj_not_vquasiinvex_for_ex413Beta`, `not_isVQuasiinvexAtWRT_ex413Obj_zero`.
- Piecewise `V`-quasiinvex example (L663–679): `ex414Obj`, `ex414Eta`,
  `clarkeGradSubdiff_ex414Obj_zero_fst`, `clarkeGradSubdiff_ex414Obj_zero_snd`,
  `isVQuasiinvexAtWRT_ex414Obj_zero`, `ex414Obj_not_vpseudoinvex_for_ex413Beta`,
  `isVPseudoinvexAtWRT_ex414Obj_zero`.

## Formalization Notes

- **L645 & L655 domain typo**: prose states `x ∈ [0, 1]`, whereas the piecewise formulas (L646–652)
  specify branches on `[-1, 0]` and `[0, 1]` and the counterexample evaluation (L655–656) uses
  `x = -√(1/3) ∈ [-1, 1]`. Formalized on `ex413Set = {x | x 0 ∈ [-1, 1]}` (matching L663), where
  `(x² + 1)(-6x²) + (7x² + 9x⁶) = x²(3x² - 1)² ≥ 0` holds on all of `[-1, 0]` as well.
- **L675–678 fixed-`β` vs. existential-`β` gap**: L675–678 refutes the fixed weights
  `β₁(x, u) = x² + 1, β₂(x, u) = u² + 1` at `u = 0, x = -1`
  (`ex414Obj_not_vpseudoinvex_for_ex413Beta`), whereas `\label{q}` existentially quantifies over
  positive weights `β > 0`; choosing `β = (4, 1)` yields `4f₁(x) + f₂(x) ≥ 0` on `[-1, 1]`, so
  `IsVPseudoinvexAtWRT` actually holds (`isVPseudoinvexAtWRT_ex414Obj_zero`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis
open scoped Topology Pointwise InnerProductSpace BigOperators

section OneDimHelpers

private noncomputable def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t

@[simp] private lemma vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := rfl
@[simp] private lemma vec1_zero : vec1 0 = 0 := by ext i; simp [vec1]
@[simp] private lemma eucl_zero_apply (i : Fin 1) : (0 : EuclideanSpace ℝ (Fin 1)) i = 0 := rfl
@[simp] private lemma eucl_sub_apply (x y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (x - y) i = x i - y i := rfl

private lemma inner_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one, mul_comm]

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma le_of_cube_le_cube {a b : ℝ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hlt
  have hgt : b < a := not_le.mp hlt
  have hident : a ^ 3 - b ^ 3 = (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) := by ring
  rcases eq_or_ne b 0 with rfl | hb
  · linarith [pow_pos hgt 3]
  · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hfac : 0 < (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 := by positivity
    linarith [mul_pos (sub_pos.mpr hgt) hfac]

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

private lemma hasStrictFDerivAt_lift1 {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hcont : Continuous φ') (u : EuclideanSpace ℝ (Fin 1)) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0))
      (innerSL ℝ (vec1 (φ' (u 0)))) u := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (vec1 1)
  have hπ_apply : ∀ x : EuclideanSpace ℝ (Fin 1), π₀ x = x 0 := fun x ↦ by
    simp [π₀, inner_fin_one]
  have hfderiv : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0))
        (innerSL ℝ (vec1 (φ' (y 0)))) y := fun y ↦ by
    have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) π₀ y := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = π₀ := funext fun x ↦ (hπ_apply x).symm
      rw [heq]; exact π₀.hasFDerivAt
    refine ((hφ (y 0)).comp_hasFDerivAt y hcoord).congr_fderiv ?_
    ext v; simp [hπ_apply, inner_fin_one]
  have hg_cont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ vec1 (φ' (y 0)) := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ vec1 (φ' (y 0))) =
        fun y ↦ φ' (π₀ y) • vec1 1 := by ext y i; simp [hπ_apply]
    rw [h1]; exact (hcont.comp π₀.continuous).smul continuous_const
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f' := fun y ↦ innerSL ℝ (vec1 (φ' (y 0))))
    (Filter.Eventually.of_forall hfderiv)
    ((innerSL ℝ).continuous.continuousAt.comp hg_cont.continuousAt)

private lemma c1_lift_clarke {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hcont : Continuous φ') (u : EuclideanSpace ℝ (Fin 1)) :
    IsLocallyLipschitzAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) u ∧
      clarkeGradSubdiff (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) u = {vec1 (φ' (u 0))} := by
  have hstrict := hasStrictFDerivAt_lift1 hφ hcont u
  exact ⟨isLocallyLipschitzAt_of_hasStrictFDerivAt hstrict, hstrict.clarkeGradSubdiff_eq_singleton⟩

private noncomputable def posPart1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := max 0 (x 0)

private lemma posPart1_lip (u : EuclideanSpace ℝ (Fin 1)) : IsLocallyLipschitzAt posPart1 u := by
  refine ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
  rw [one_mul, norm_fin_one, eucl_sub_apply]
  change |max 0 (y 0) - max 0 (z 0)| ≤ |y 0 - z 0|
  rw [abs_le]
  have h1 : y 0 - z 0 ≤ |y 0 - z 0| := le_abs_self _
  have h2 : -(y 0 - z 0) ≤ |y 0 - z 0| := neg_le_abs _
  rcases le_total 0 (y 0) with hy | hy <;> rcases le_total 0 (z 0) with hz | hz
  · rw [max_eq_right hy, max_eq_right hz]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_right hy, max_eq_left hz]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hy, max_eq_right hz]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hy, max_eq_left hz]; exact ⟨by linarith, by linarith⟩

private lemma clarkeGradSubdiff_posPart1_zero :
    clarkeGradSubdiff posPart1 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} := by
  have hconv : ConvexOn ℝ Set.univ posPart1 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [posPart1]
    have hle : a * x 0 + b * y 0 ≤ a * max 0 (x 0) + b * max 0 (y 0) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (x 0)) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 (y 0)) hb)
    have hnn : 0 ≤ a * max 0 (x 0) + b * max 0 (y 0) :=
      add_nonneg (mul_nonneg ha (le_max_left 0 (x 0))) (mul_nonneg hb (le_max_left 0 (y 0)))
    have hcoord : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    rw [hcoord, max_le_iff]; exact ⟨hnn, hle⟩
  have hcont : Continuous posPart1 := by
    let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (vec1 1)
    have heq : posPart1 = fun x ↦ max 0 (π₀ x) := by ext x; simp [posPart1, π₀, inner_fin_one]
    rw [heq]; exact continuous_const.max π₀.continuous
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont.continuousAt]
  ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, posPart1, eucl_zero_apply, max_self, zero_add,
    sub_zero, inner_fin_one]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ y ↦ ?_⟩
  · have hm1 := h (vec1 (-1)); simp only [vec1_apply] at hm1
    linarith [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
  · have hp1 := h (vec1 1); simp only [vec1_apply] at hp1
    linarith [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  · rcases le_or_gt (y 0) 0 with hy | hy
    · rw [max_eq_left hy]; exact mul_nonpos_of_nonneg_of_nonpos h0 hy
    · rw [max_eq_right hy.le]; nlinarith

private lemma kink0_lift_clarke {P P' : ℝ → ℝ} (hP0 : P 0 = 0)
    (hP : ∀ t, HasDerivAt P (P' t) t) (hP'_cont : Continuous P') (hP'0 : P' 0 = 0) :
    IsLocallyLipschitzAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x 0 ≤ 0 then P (x 0) else x 0) 0 ∧
      clarkeGradSubdiff (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x 0 ≤ 0 then P (x 0) else x 0) 0 =
        {ξ | ξ 0 ∈ Set.Icc 0 1} := by
  let q : ℝ → ℝ := fun t ↦ if t ≤ 0 then P t else 0
  let q' : ℝ → ℝ := fun t ↦ if t ≤ 0 then P' t else 0
  have hq_deriv : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : q =ᶠ[𝓝 t] P :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [q, le_of_lt hs]
      have hq't : q' t = P' t := by simp [q', ht.le]
      rw [hq't]; exact (hP t).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt q 0 (Set.Iic 0) 0 := by
        have h1 : HasDerivWithinAt P 0 (Set.Iic 0) 0 := by
          simpa only [hP'0] using (hP 0).hasDerivWithinAt
        exact h1.congr (fun s hs ↦ by simp [q, Set.mem_Iic.mp hs]) (by simp [q])
      have hright : HasDerivWithinAt q 0 (Set.Ici 0) 0 := by
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun s hs ↦ ?_)
          (by simp [q, hP0])
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hpos
        · simp [q, hP0]
        · simp [q, not_le.mpr hpos]
      have hunion : HasDerivWithinAt q 0 Set.univ 0 := by
        rw [← Set.Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright
      have hq'0 : q' 0 = 0 := by simp [q', hP'0]
      rw [hq'0]; exact hasDerivWithinAt_univ.mp hunion
    · have hev : q =ᶠ[𝓝 t] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [q, not_le.mpr hs]
      have hq't : q' t = 0 := by simp [q', not_le.mpr ht]
      rw [hq't]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hq'_cont : Continuous q' := by
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : q' =ᶠ[𝓝 t] P' :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [q', le_of_lt hs]
      exact hP'_cont.continuousAt.congr hev.symm
    · rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hPδ⟩ := Metric.continuousAt_iff.mp hP'_cont.continuousAt ε hε
      refine ⟨δ, hδ, fun s hs ↦ ?_⟩
      have hq'0 : q' 0 = 0 := by simp [q', hP'0]
      rw [hq'0, Real.dist_eq, sub_zero]
      by_cases hs0 : s ≤ 0
      · simpa [q', hs0, hP'0, Real.dist_eq] using hPδ hs
      · simp [q', hs0, hε]
    · have hev : q' =ᶠ[𝓝 t] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [q', not_le.mpr hs]
      exact continuousAt_const.congr hev.symm
  have hstrict_q := hasStrictFDerivAt_lift1 hq_deriv hq'_cont 0
  have hq'0_vec : vec1 (q' ((0 : EuclideanSpace ℝ (Fin 1)) 0)) = 0 := by simp [q', hP'0]
  rw [hq'0_vec] at hstrict_q
  have hdecomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x 0 ≤ 0 then P (x 0) else x 0) =
      posPart1 + fun x ↦ q (x 0) := by
    ext x; simp only [Pi.add_apply, posPart1, q]; split_ifs with hx
    · rw [max_eq_left hx, zero_add]
    · rw [max_eq_right (le_of_lt (not_le.mp hx)), add_zero]
  rw [hdecomp]
  refine ⟨(posPart1_lip 0).add (isLocallyLipschitzAt_of_hasStrictFDerivAt hstrict_q), ?_⟩
  rw [clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict_q, clarkeGradSubdiff_posPart1_zero]
  simp

end OneDimHelpers

/-! ### 1. Cubic-Linear Separation (`V`-Pseudoinvex & `V`-Quasiinvex Without `V`-Invexity) -/

/-- Smooth bicriteria objective `F(x) = (-x³, -x)` on `EuclideanSpace ℝ (Fin 1)` separating
`IsVPseudoinvexOn` and `IsVQuasiinvexOn` from `IsVInvexOn`. -/
def ex410Obj (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ := ![-((x 0) ^ 3), -(x 0)]
/-- Definitional unfolding of `ex410Obj`. -/
theorem ex410Obj_def (x : EuclideanSpace ℝ (Fin 1)) : ex410Obj x = ![-((x 0) ^ 3), -(x 0)] := by
  rfl

private lemma clarkeGradSubdiff_ex410Obj_fst (u : EuclideanSpace ℝ (Fin 1)) :
    IsLocallyLipschitzAt (fun y ↦ ex410Obj y 0) u ∧
      clarkeGradSubdiff (fun y ↦ ex410Obj y 0) u = {vec1 (-3 * (u 0) ^ 2)} := by
  have heq : (fun y ↦ ex410Obj y 0) = fun y : EuclideanSpace ℝ (Fin 1) ↦ -((y 0) ^ 3) := by
    ext y; simp [ex410Obj_def]
  rw [heq]
  exact c1_lift_clarke (φ := fun t ↦ -(t ^ 3)) (φ' := fun t ↦ -3 * t ^ 2)
    (fun t ↦ by convert (hasDerivAt_pow 3 t).neg using 1; ring) (by fun_prop) u

private lemma clarkeGradSubdiff_ex410Obj_snd (u : EuclideanSpace ℝ (Fin 1)) :
    IsLocallyLipschitzAt (fun y ↦ ex410Obj y 1) u ∧
      clarkeGradSubdiff (fun y ↦ ex410Obj y 1) u = {vec1 (-1)} := by
  have heq : (fun y ↦ ex410Obj y 1) = fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0) := by
    ext y; simp [ex410Obj_def]
  rw [heq]
  exact c1_lift_clarke (φ := fun t ↦ -t) (φ' := fun _ ↦ -1)
    (fun t ↦ (hasDerivAt_id t).neg) continuous_const u

private lemma isVectorLLCOn_ex410Obj : IsVectorLLCOn Set.univ ex410Obj := by
  refine isVectorLLCOn_iff.mpr fun i ↦ isLLCOn_iff.mpr fun u _ ↦ ?_
  fin_cases i
  · exact (clarkeGradSubdiff_ex410Obj_fst u).1
  · exact (clarkeGradSubdiff_ex410Obj_snd u).1

/-- `ex410Obj` is `V`-pseudoinvex on `Set.univ` (witnessed by `η(x, u) = x - u` and `β ≡ 1`). -/
theorem isVPseudoinvexOn_ex410Obj : IsVPseudoinvexOn Set.univ ex410Obj := by
  refine isVPseudoinvexOn_iff.mpr ⟨isVectorLLCOn_ex410Obj, fun x u ↦ x - u, fun _ _ _ ↦ 1,
    fun _ _ _ _ _ ↦ zero_lt_one, fun x _ u _ ξ hξ hsum ↦ ?_⟩
  have hξ0 : ξ 0 = vec1 (-3 * (u 0) ^ 2) :=
    Set.mem_singleton_iff.mp ((clarkeGradSubdiff_ex410Obj_fst u).2 ▸ hξ 0)
  have hξ1 : ξ 1 = vec1 (-1) :=
    Set.mem_singleton_iff.mp ((clarkeGradSubdiff_ex410Obj_snd u).2 ▸ hξ 1)
  rw [Fin.sum_univ_two, hξ0, hξ1, inner_fin_one, inner_fin_one] at hsum
  simp only [vec1_apply, eucl_sub_apply] at hsum
  have hx_le_u : x 0 ≤ u 0 := by nlinarith [sq_nonneg (u 0)]
  rw [Fin.sum_univ_two]
  simp only [ex410Obj_def, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  have hfac : 0 < (u 0 + x 0 / 2) ^ 2 + 3 / 4 * (x 0) ^ 2 + 1 := by positivity
  have hident : (-((x 0) ^ 3) - -((u 0) ^ 3)) + (-(x 0) - -(u 0)) =
      (u 0 - x 0) * ((u 0 + x 0 / 2) ^ 2 + 3 / 4 * (x 0) ^ 2 + 1) := by ring
  rw [hident]; exact mul_nonneg (sub_nonneg.mpr hx_le_u) hfac.le

/-- `ex410Obj` is `V`-quasiinvex on `Set.univ` (witnessed by `η(x, u) = x - u` and `β ≡ 1`). -/
theorem isVQuasiinvexOn_ex410Obj : IsVQuasiinvexOn Set.univ ex410Obj := by
  refine isVQuasiinvexOn_iff.mpr ⟨isVectorLLCOn_ex410Obj, fun x u ↦ x - u, fun _ _ _ ↦ 1,
    fun _ _ _ _ _ ↦ zero_lt_one, fun x _ u _ ξ hξ hle ↦ ?_⟩
  rw [Fin.sum_univ_two] at hle
  simp only [ex410Obj_def, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hle
  have hfac : 0 < (u 0 + x 0 / 2) ^ 2 + 3 / 4 * (x 0) ^ 2 + 1 := by positivity
  have hident : (-((x 0) ^ 3) - -((u 0) ^ 3)) + (-(x 0) - -(u 0)) =
      (u 0 - x 0) * ((u 0 + x 0 / 2) ^ 2 + 3 / 4 * (x 0) ^ 2 + 1) := by ring
  rw [hident] at hle
  have hu_le_x : u 0 ≤ x 0 := sub_nonpos.mp (nonpos_of_mul_nonpos_left hle hfac)
  have hξ0 : ξ 0 = vec1 (-3 * (u 0) ^ 2) :=
    Set.mem_singleton_iff.mp ((clarkeGradSubdiff_ex410Obj_fst u).2 ▸ hξ 0)
  have hξ1 : ξ 1 = vec1 (-1) :=
    Set.mem_singleton_iff.mp ((clarkeGradSubdiff_ex410Obj_snd u).2 ▸ hξ 1)
  rw [Fin.sum_univ_two, hξ0, hξ1, inner_fin_one, inner_fin_one]
  simp only [vec1_apply, eucl_sub_apply]; nlinarith [sq_nonneg (u 0)]

/-- `ex410Obj` is not `V`-invex on `Set.univ` (`0 ∈ ∂_C(-x³)(0)` obstructs `x = 1`). -/
theorem not_isVInvexOn_ex410Obj : ¬ IsVInvexOn Set.univ ex410Obj := by
  intro hV
  obtain ⟨_, η, β, _, hineq⟩ := isVInvexOn_iff.mp hV
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ clarkeGradSubdiff (fun y ↦ ex410Obj y 0) 0 := by
    rw [(clarkeGradSubdiff_ex410Obj_fst 0).2]; simp
  have hbad := hineq (vec1 1) trivial 0 trivial 0 0 h0_mem
  simp [ex410Obj_def] at hbad; linarith

/-! ### 2. Non-Closure of Scalar Pseudoinvexity Under Addition -/

/-- First summand `f₁(x) = 3x` on `EuclideanSpace ℝ (Fin 1)`. -/
def ex411F1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 3 * x 0
/-- Definitional unfolding of `ex411F1`. -/
theorem ex411F1_def (x : EuclideanSpace ℝ (Fin 1)) : ex411F1 x = 3 * x 0 := by rfl
/-- Second summand `f₂(x) = -exp(x)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ex411F2 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -Real.exp (x 0)
/-- Definitional unfolding of `ex411F2`. -/
theorem ex411F2_def (x : EuclideanSpace ℝ (Fin 1)) : ex411F2 x = -Real.exp (x 0) := by rfl

/-- `ex411F1` (`f₁(x) = 3x`) is pseudoinvex on `Set.univ` with respect to `η(x, u) = x - u`. -/
theorem isPseudoinvexOnWRT_ex411F1 : IsPseudoinvexOnWRT Set.univ ex411F1 (fun x u ↦ x - u) := by
  refine isPseudoinvexOnWRT_iff.mpr fun u _ ↦ ?_
  have hc1 : IsLocallyLipschitzAt ex411F1 u ∧ clarkeGradSubdiff ex411F1 u = {vec1 3} := by
    rw [funext ex411F1_def]
    exact c1_lift_clarke (φ := fun t ↦ 3 * t) (φ' := fun _ ↦ 3)
      (fun t ↦ by simpa using (hasDerivAt_id t).const_mul (3 : ℝ)) continuous_const u
  refine isPseudoinvexAtWRT_iff.mpr ⟨hc1.1, fun x _ ξ hξ hnn ↦ ?_⟩
  rw [hc1.2, Set.mem_singleton_iff] at hξ; subst hξ
  rw [inner_fin_one] at hnn; simp only [vec1_apply, eucl_sub_apply] at hnn
  simp only [ex411F1_def]; linarith

/-- `ex411F2` (`f₂(x) = -exp(x)`) is pseudoinvex on `Set.univ` with respect to `η(x, u) = x - u`. -/
theorem isPseudoinvexOnWRT_ex411F2 : IsPseudoinvexOnWRT Set.univ ex411F2 (fun x u ↦ x - u) := by
  refine isPseudoinvexOnWRT_iff.mpr fun u _ ↦ ?_
  have hc1 : IsLocallyLipschitzAt ex411F2 u ∧
      clarkeGradSubdiff ex411F2 u = {vec1 (-Real.exp (u 0))} := by
    rw [funext ex411F2_def]
    exact c1_lift_clarke (φ := fun t ↦ -Real.exp t) (φ' := fun t ↦ -Real.exp t)
      (fun t ↦ (Real.hasDerivAt_exp t).neg) Real.continuous_exp.neg u
  refine isPseudoinvexAtWRT_iff.mpr ⟨hc1.1, fun x _ ξ hξ hnn ↦ ?_⟩
  rw [hc1.2, Set.mem_singleton_iff] at hξ; subst hξ
  rw [inner_fin_one] at hnn; simp only [vec1_apply, eucl_sub_apply] at hnn
  have hx_le_u : x 0 ≤ u 0 := by nlinarith [Real.exp_pos (u 0)]
  simp only [ex411F2_def, neg_le_neg_iff]; exact Real.exp_le_exp.mpr hx_le_u

/-- The sum `ex411F1 + ex411F2` (`3x - exp(x)`) fails `IsPseudoinvexOn Set.univ` for every kernel
`η`, since `u = log 3` is a stationary strict global maximizer. -/
theorem not_isPseudoinvexOn_ex411_add : ¬ IsPseudoinvexOn Set.univ (ex411F1 + ex411F2) := by
  intro hP
  obtain ⟨_, η, hWRT⟩ := isPseudoinvexOn_iff.mp hP
  let u := vec1 (Real.log 3); let x := vec1 (Real.log 3 + 1)
  have hc1 : clarkeGradSubdiff (ex411F1 + ex411F2) u = {vec1 (3 - Real.exp (u 0))} := by
    have heq : ex411F1 + ex411F2 = fun y : EuclideanSpace ℝ (Fin 1) ↦ 3 * y 0 - Real.exp (y 0) := by
      ext y; simp [ex411F1_def, ex411F2_def, sub_eq_add_neg]
    rw [heq]
    refine (c1_lift_clarke (φ := fun t ↦ 3 * t - Real.exp t) (φ' := fun t ↦ 3 - Real.exp t)
      (fun t ↦ ?_) (continuous_const.sub Real.continuous_exp) u).2
    have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    exact hlin.sub (Real.hasDerivAt_exp t)
  have hexp_log3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ clarkeGradSubdiff (ex411F1 + ex411F2) u := by
    rw [hc1, Set.mem_singleton_iff]; simp [u, hexp_log3]
  have hu := (isPseudoinvexAtWRT_iff.mp ((isPseudoinvexOnWRT_iff.mp hWRT) u trivial)).2
    x trivial 0 h0_mem (by simp)
  simp only [Pi.add_apply, ex411F1_def, ex411F2_def, u, x, vec1_apply] at hu
  rw [Real.exp_add, hexp_log3] at hu
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

/-! ### 3. Non-Closure of Scalar Quasiinvexity Under Addition -/

/-- First summand `f₁(x) = x²` on `EuclideanSpace ℝ (Fin 1)`. -/
def ex412F1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 2
/-- Definitional unfolding of `ex412F1`. -/
theorem ex412F1_def (x : EuclideanSpace ℝ (Fin 1)) : ex412F1 x = (x 0) ^ 2 := by rfl
/-- Second summand `f₂(x) = -x³` on `EuclideanSpace ℝ (Fin 1)`. -/
def ex412F2 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -((x 0) ^ 3)
/-- Definitional unfolding of `ex412F2`. -/
theorem ex412F2_def (x : EuclideanSpace ℝ (Fin 1)) : ex412F2 x = -((x 0) ^ 3) := by rfl

/-- `ex412F1` (`f₁(x) = x²`) is quasiinvex on `Set.univ` with respect to `η(x, u) = x - u`. -/
theorem isQuasiinvexOnWRT_ex412F1 : IsQuasiinvexOnWRT Set.univ ex412F1 (fun x u ↦ x - u) := by
  refine isQuasiinvexOnWRT_iff.mpr fun u _ ↦ ?_
  have hc1 : IsLocallyLipschitzAt ex412F1 u ∧
      clarkeGradSubdiff ex412F1 u = {vec1 (2 * u 0)} := by
    rw [funext ex412F1_def]
    exact c1_lift_clarke (φ := fun t ↦ t ^ 2) (φ' := fun t ↦ 2 * t)
      (fun t ↦ by convert hasDerivAt_pow 2 t using 1; ring) (by fun_prop) u
  refine isQuasiinvexAtWRT_iff.mpr ⟨hc1.1, fun x _ ξ hξ hle ↦ ?_⟩
  rw [hc1.2, Set.mem_singleton_iff] at hξ; subst hξ
  rw [inner_fin_one]; simp only [vec1_apply, eucl_sub_apply]
  simp only [ex412F1_def] at hle; nlinarith [sq_nonneg (x 0 - u 0)]

/-- `ex412F2` (`f₂(x) = -x³`) is quasiinvex on `Set.univ` with respect to `η(x, u) = x - u`. -/
theorem isQuasiinvexOnWRT_ex412F2 : IsQuasiinvexOnWRT Set.univ ex412F2 (fun x u ↦ x - u) := by
  refine isQuasiinvexOnWRT_iff.mpr fun u _ ↦ ?_
  have hc1 : IsLocallyLipschitzAt ex412F2 u ∧
      clarkeGradSubdiff ex412F2 u = {vec1 (-3 * (u 0) ^ 2)} := by
    rw [funext ex412F2_def]
    exact c1_lift_clarke (φ := fun t ↦ -(t ^ 3)) (φ' := fun t ↦ -3 * t ^ 2)
      (fun t ↦ by convert (hasDerivAt_pow 3 t).neg using 1; ring) (by fun_prop) u
  refine isQuasiinvexAtWRT_iff.mpr ⟨hc1.1, fun x _ ξ hξ hle ↦ ?_⟩
  rw [hc1.2, Set.mem_singleton_iff] at hξ; subst hξ
  simp only [ex412F2_def, neg_le_neg_iff] at hle
  have hu_le_x : u 0 ≤ x 0 := le_of_cube_le_cube hle
  rw [inner_fin_one]; simp only [vec1_apply, eucl_sub_apply]; nlinarith [sq_nonneg (u 0)]

/-- Explicit non-quasiconvexity values of `x² - x³` at `0`, `1`, and the interior point `2 / 3`. -/
theorem ex412_add_values :
    (ex412F1 + ex412F2) 0 = 0 ∧
      (ex412F1 + ex412F2) ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1) = 0 ∧
      (ex412F1 + ex412F2) ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2 / 3) = 4 / 27 := by
  simp only [Pi.add_apply, ex412F1_def, ex412F2_def, eucl_zero_apply, WithLp.equiv_symm_apply]
  norm_num

/-- The sum `ex412F1 + ex412F2` (`x² - x³`) is not quasiconvex on `Set.univ`. -/
theorem not_quasiconvexOn_ex412_add : ¬ QuasiconvexOn ℝ Set.univ (ex412F1 + ex412F2) := by
  intro hqc
  let y : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
  let z : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2 / 3
  have hmem := (hqc 0) ⟨trivial, ex412_add_values.1.le⟩ ⟨trivial, ex412_add_values.2.1.le⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hz : (1 / 3 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (2 / 3 : ℝ) • y = z := by
    ext i; simp [y, z]
  have hle : (ex412F1 + ex412F2) z ≤ 0 := hz ▸ hmem.2
  linarith [ex412_add_values.2.2]

/-- The sum `ex412F1 + ex412F2` (`x² - x³`) is not quasiinvex on `Set.univ` with respect to
`η(x, u) = x - u`. -/
theorem not_isQuasiinvexOnWRT_ex412_add :
    ¬ IsQuasiinvexOnWRT Set.univ (ex412F1 + ex412F2) (fun x u ↦ x - u) := by
  intro hQ; let u := vec1 (1 / 2); let x := vec1 1
  have hc1 : clarkeGradSubdiff (ex412F1 + ex412F2) u = {vec1 (2 * u 0 - 3 * (u 0) ^ 2)} := by
    have heq : ex412F1 + ex412F2 = fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 - (y 0) ^ 3 := by
      ext y; simp [ex412F1_def, ex412F2_def, sub_eq_add_neg]
    rw [heq]
    refine (c1_lift_clarke (φ := fun t ↦ t ^ 2 - t ^ 3) (φ' := fun t ↦ 2 * t - 3 * t ^ 2)
      (fun t ↦ ?_) (by fun_prop) u).2
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    exact h2.sub (by simpa using hasDerivAt_pow 3 t)
  have hξ_mem : vec1 (1 / 4) ∈ clarkeGradSubdiff (ex412F1 + ex412F2) u := by
    rw [hc1, Set.mem_singleton_iff]; ext i; simp [u]; norm_num
  have hle_val : (ex412F1 + ex412F2) x ≤ (ex412F1 + ex412F2) u := by
    simp only [Pi.add_apply, ex412F1_def, ex412F2_def, x, u, vec1_apply]; norm_num
  have hbad := (isQuasiinvexAtWRT_iff.mp ((isQuasiinvexOnWRT_iff.mp hQ) u trivial)).2
    x trivial (vec1 (1 / 4)) hξ_mem hle_val
  rw [inner_fin_one] at hbad; simp only [vec1_apply, eucl_sub_apply, x, u] at hbad; norm_num at hbad

/-! ### 4. First Piecewise Nonsmooth Example (`V`-Pseudoinvex Without `V`-Quasiinvex) -/

/-- Closed interval domain `[-1, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
def ex413Set : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1) 1}
/-- Definitional unfolding of `ex413Set`. -/
theorem ex413Set_def : ex413Set = {x | x 0 ∈ Set.Icc (-1) 1} := by rfl

/-- Nonsmooth piecewise polynomial objective `F = (f₁, f₂)` with `f₁(x) = -6x²` (`x ≤ 0`) or `x`
(`x > 0`), and `f₂(x) = 7x² + 9x⁶` (`x ≤ 0`) or `x` (`x > 0`). -/
noncomputable def ex413Obj (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![if x 0 ≤ 0 then -6 * (x 0) ^ 2 else x 0,
    if x 0 ≤ 0 then 7 * (x 0) ^ 2 + 9 * (x 0) ^ 6 else x 0]
/-- Definitional unfolding of `ex413Obj`. -/
theorem ex413Obj_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex413Obj x = ![if x 0 ≤ 0 then -6 * (x 0) ^ 2 else x 0,
      if x 0 ≤ 0 then 7 * (x 0) ^ 2 + 9 * (x 0) ^ 6 else x 0] := by rfl

/-- Kernel `η(x, u) = 1 - 2x² + u` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ex413Eta (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1 - 2 * (x 0) ^ 2 + u 0
/-- Definitional unfolding of `ex413Eta`. -/
theorem ex413Eta_def (x u : EuclideanSpace ℝ (Fin 1)) :
    ex413Eta x u = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1 - 2 * (x 0) ^ 2 + u 0 := by rfl

/-- Positive weight family `β(x, u) = (x² + 1, u² + 1)`. -/
def ex413Beta (x u : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ := ![(x 0) ^ 2 + 1, (u 0) ^ 2 + 1]
/-- Definitional unfolding of `ex413Beta`. -/
theorem ex413Beta_def (x u : EuclideanSpace ℝ (Fin 1)) :
    ex413Beta x u = ![(x 0) ^ 2 + 1, (u 0) ^ 2 + 1] := by rfl

private lemma ex413Obj_fst_clarke_zero :
    IsLocallyLipschitzAt (fun y ↦ ex413Obj y 0) 0 ∧
      clarkeGradSubdiff (fun y ↦ ex413Obj y 0) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} := by
  have heq : (fun y ↦ ex413Obj y 0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ if y 0 ≤ 0 then -6 * (y 0) ^ 2 else y 0 := by
    ext y; simp [ex413Obj_def]
  rw [heq]
  refine kink0_lift_clarke (P := fun t ↦ -6 * t ^ 2) (P' := fun t ↦ -12 * t)
    (by norm_num) (fun t ↦ ?_) (by fun_prop) (by norm_num)
  convert (hasDerivAt_pow 2 t).const_mul (-6 : ℝ) using 1; ring

private lemma ex413Obj_snd_clarke_zero :
    IsLocallyLipschitzAt (fun y ↦ ex413Obj y 1) 0 ∧
      clarkeGradSubdiff (fun y ↦ ex413Obj y 1) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} := by
  have heq : (fun y ↦ ex413Obj y 1) = fun y : EuclideanSpace ℝ (Fin 1) ↦
      if y 0 ≤ 0 then 7 * (y 0) ^ 2 + 9 * (y 0) ^ 6 else y 0 := by ext y; simp [ex413Obj_def]
  rw [heq]
  refine kink0_lift_clarke (P := fun t ↦ 7 * t ^ 2 + 9 * t ^ 6)
    (P' := fun t ↦ 14 * t + 54 * t ^ 5) (by norm_num) (fun t ↦ ?_) (by fun_prop) (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ ↦ 7 * s ^ 2) (14 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (7 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ 9 * s ^ 6) (54 * t ^ 5) t := by
    convert (hasDerivAt_pow 6 t).const_mul (9 : ℝ) using 1; ring
  exact h1.add h2

/-- Clarke generalized gradient of the first component of `ex413Obj` at `0` equals `[0, 1]`. -/
theorem clarkeGradSubdiff_ex413Obj_zero_fst :
    clarkeGradSubdiff (fun y ↦ ex413Obj y 0) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} :=
  ex413Obj_fst_clarke_zero.2

/-- Clarke generalized gradient of the second component of `ex413Obj` at `0` equals `[0, 1]`. -/
theorem clarkeGradSubdiff_ex413Obj_zero_snd :
    clarkeGradSubdiff (fun y ↦ ex413Obj y 1) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} :=
  ex413Obj_snd_clarke_zero.2

/-- `ex413Obj` is `V`-pseudoinvex at `u = 0` on `ex413Set` with respect to `ex413Eta`. -/
theorem isVPseudoinvexAtWRT_ex413Obj_zero :
    IsVPseudoinvexAtWRT ex413Set ex413Obj 0 ex413Eta := by
  refine isVPseudoinvexAtWRT_iff.mpr ⟨fun i ↦ ?_, ex413Beta, fun x _ i ↦ ?_, fun x _ _ _ _ ↦ ?_⟩
  · fin_cases i
    · exact ex413Obj_fst_clarke_zero.1
    · exact ex413Obj_snd_clarke_zero.1
  · rw [ex413Beta_def]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> dsimp <;> positivity
  · rw [Fin.sum_univ_two]
    simp only [ex413Beta_def, ex413Obj_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      eucl_zero_apply, le_refl, ↓reduceIte]
    split_ifs with hx
    · have hident : ((x 0) ^ 2 + 1) * (-6 * (x 0) ^ 2 - -6 * 0 ^ 2) +
          (0 ^ 2 + 1) * (7 * (x 0) ^ 2 + 9 * (x 0) ^ 6 - (7 * 0 ^ 2 + 9 * 0 ^ 6)) =
          (x 0) ^ 2 * (3 * (x 0) ^ 2 - 1) ^ 2 := by ring
      rw [hident]; positivity
    · have hx_pos : 0 < x 0 := not_le.mp hx
      have hident : ((x 0) ^ 2 + 1) * (x 0 - -6 * 0 ^ 2) +
          (0 ^ 2 + 1) * (x 0 - (7 * 0 ^ 2 + 9 * 0 ^ 6)) = ((x 0) ^ 2 + 2) * x 0 := by ring
      rw [hident]; positivity

/-- At `x = -√(1/3) ∈ ex413Set` and `u = 0`, the weighted objective difference with `ex413Beta`
vanishes while `ξ₁ = ξ₂ = 1 ∈ ∂_C f_i(0)` yields `(ξ₁ + ξ₂) η(x, 0) = 2 / 3 > 0`. -/
theorem ex413Obj_not_vquasiinvex_for_ex413Beta :
    ∃ x ∈ ex413Set, ∃ ξ : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ i : Fin 2, ξ i ∈ clarkeGradSubdiff (fun y ↦ ex413Obj y i) 0) ∧
        (∑ i : Fin 2, ex413Beta x 0 i * (ex413Obj x i - ex413Obj 0 i)) = 0 ∧
        0 < ∑ i : Fin 2, ⟪ξ i, ex413Eta x 0⟫_ℝ := by
  let x := vec1 (-Real.sqrt (1 / 3))
  have hsq : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_le_one : Real.sqrt (1 / 3 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_nonneg _
  have hx_mem : x ∈ ex413Set := by
    simp only [ex413Set_def, Set.mem_ofPred_eq, Set.mem_Icc, x, vec1_apply]
    exact ⟨by linarith, by linarith⟩
  refine ⟨x, hx_mem, fun _ ↦ vec1 1, fun i ↦ ?_, ?_, ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [clarkeGradSubdiff_ex413Obj_zero_fst]; simp
    · rw [clarkeGradSubdiff_ex413Obj_zero_snd]; simp
  · have hx_nonpos : x 0 ≤ 0 := by simp [x]
    rw [Fin.sum_univ_two]
    simp only [ex413Beta_def, ex413Obj_def, Matrix.cons_val_zero, Matrix.cons_val_one, hx_nonpos,
      eucl_zero_apply, le_refl, ↓reduceIte]
    have hx2 : (x 0) ^ 2 = 1 / 3 := by dsimp [x]; rw [neg_sq, hsq]
    have hx6 : (x 0) ^ 6 = (1 / 3 : ℝ) ^ 3 := by
      calc (x 0) ^ 6 = ((x 0) ^ 2) ^ 3 := by ring
        _ = (1 / 3 : ℝ) ^ 3 := by rw [hx2]
    rw [hx2, hx6]; norm_num
  · rw [Fin.sum_univ_two]; dsimp only; rw [inner_fin_one]
    simp only [vec1_apply, ex413Eta_def, WithLp.equiv_symm_apply, eucl_zero_apply, x, neg_sq, hsq]
    norm_num

/-- `ex413Obj` fails `IsVQuasiinvexAtWRT` at `u = 0` on `ex413Set` with respect to `ex413Eta` for
every positive weight family `β > 0`. -/
theorem not_isVQuasiinvexAtWRT_ex413Obj_zero :
    ¬ IsVQuasiinvexAtWRT ex413Set ex413Obj 0 ex413Eta := by
  intro hQ
  obtain ⟨_, β, _, himp⟩ := isVQuasiinvexAtWRT_iff.mp hQ
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ex413Set := by simp [ex413Set_def]
  have hξ_mem : ∀ i : Fin 2, vec1 1 ∈ clarkeGradSubdiff (fun y ↦ ex413Obj y i) 0 := by
    intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [clarkeGradSubdiff_ex413Obj_zero_fst]; simp
    · rw [clarkeGradSubdiff_ex413Obj_zero_snd]; simp
  have hbad := himp 0 h0_mem (fun _ ↦ vec1 1) hξ_mem (by simp)
  rw [Fin.sum_univ_two, inner_fin_one] at hbad; simp [ex413Eta_def] at hbad; linarith

/-! ### 5. Second Piecewise Nonsmooth Example (`V`-Quasiinvex & Weight Sensitivity) -/

/-- Nonsmooth piecewise quadratic-linear objective `F = (f₁, f₂)` with `f₁(x) = x²` (`x ≤ 0`) or
`x` (`x > 0`), and `f₂(x) = -3x²` (`x ≤ 0`) or `x` (`x > 0`). -/
noncomputable def ex414Obj (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![if x 0 ≤ 0 then (x 0) ^ 2 else x 0, if x 0 ≤ 0 then -3 * (x 0) ^ 2 else x 0]
/-- Definitional unfolding of `ex414Obj`. -/
theorem ex414Obj_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex414Obj x = ![if x 0 ≤ 0 then (x 0) ^ 2 else x 0,
      if x 0 ≤ 0 then -3 * (x 0) ^ 2 else x 0] := by rfl

/-- Kernel `η(x, u) = x² - 1 + u` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ex414Eta (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (x 0) ^ 2 - 1 + u 0
/-- Definitional unfolding of `ex414Eta`. -/
theorem ex414Eta_def (x u : EuclideanSpace ℝ (Fin 1)) :
    ex414Eta x u = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (x 0) ^ 2 - 1 + u 0 := by rfl

private lemma ex414Obj_fst_clarke_zero :
    IsLocallyLipschitzAt (fun y ↦ ex414Obj y 0) 0 ∧
      clarkeGradSubdiff (fun y ↦ ex414Obj y 0) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} := by
  have heq : (fun y ↦ ex414Obj y 0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ if y 0 ≤ 0 then (y 0) ^ 2 else y 0 := by
    ext y; simp [ex414Obj_def]
  rw [heq]
  refine kink0_lift_clarke (P := fun t ↦ t ^ 2) (P' := fun t ↦ 2 * t)
    (by norm_num) (fun t ↦ ?_) (by fun_prop) (by norm_num)
  convert hasDerivAt_pow 2 t using 1; ring

private lemma ex414Obj_snd_clarke_zero :
    IsLocallyLipschitzAt (fun y ↦ ex414Obj y 1) 0 ∧
      clarkeGradSubdiff (fun y ↦ ex414Obj y 1) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} := by
  have heq : (fun y ↦ ex414Obj y 1) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ if y 0 ≤ 0 then -3 * (y 0) ^ 2 else y 0 := by
    ext y; simp [ex414Obj_def]
  rw [heq]
  refine kink0_lift_clarke (P := fun t ↦ -3 * t ^ 2) (P' := fun t ↦ -6 * t)
    (by norm_num) (fun t ↦ ?_) (by fun_prop) (by norm_num)
  convert (hasDerivAt_pow 2 t).const_mul (-3 : ℝ) using 1; ring

/-- Clarke generalized gradient of the first component of `ex414Obj` at `0` equals `[0, 1]`. -/
theorem clarkeGradSubdiff_ex414Obj_zero_fst :
    clarkeGradSubdiff (fun y ↦ ex414Obj y 0) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} :=
  ex414Obj_fst_clarke_zero.2

/-- Clarke generalized gradient of the second component of `ex414Obj` at `0` equals `[0, 1]`. -/
theorem clarkeGradSubdiff_ex414Obj_zero_snd :
    clarkeGradSubdiff (fun y ↦ ex414Obj y 1) 0 = {ξ | ξ 0 ∈ Set.Icc 0 1} :=
  ex414Obj_snd_clarke_zero.2

/-- `ex414Obj` is `V`-quasiinvex at `u = 0` on `ex413Set` with respect to `ex414Eta` (witnessed by
`ex413Beta`). -/
theorem isVQuasiinvexAtWRT_ex414Obj_zero :
    IsVQuasiinvexAtWRT ex413Set ex414Obj 0 ex414Eta := by
  refine isVQuasiinvexAtWRT_iff.mpr ⟨fun i ↦ ?_, ex413Beta, fun x _ i ↦ ?_, fun x hx ξ hξ _ ↦ ?_⟩
  · fin_cases i
    · exact ex414Obj_fst_clarke_zero.1
    · exact ex414Obj_snd_clarke_zero.1
  · rw [ex413Beta_def]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> dsimp <;> positivity
  · obtain ⟨hx_lo, hx_hi⟩ : -1 ≤ x 0 ∧ x 0 ≤ 1 := by simpa [ex413Set_def] using hx
    have hξ0 : 0 ≤ ξ 0 0 := by
      have h := hξ 0; rw [clarkeGradSubdiff_ex414Obj_zero_fst] at h; exact h.1
    have hξ1 : 0 ≤ ξ 1 0 := by
      have h := hξ 1; rw [clarkeGradSubdiff_ex414Obj_zero_snd] at h; exact h.1
    have hsq_le : (x 0) ^ 2 ≤ 1 := by nlinarith
    rw [Fin.sum_univ_two, inner_fin_one, inner_fin_one]
    simp only [ex414Eta_def, WithLp.equiv_symm_apply, eucl_zero_apply, add_zero]; nlinarith

/-- For the fixed weight family `ex413Beta`, `x = -1 ∈ ex413Set` satisfies
`∑ i, ⟪ξ i, ex414Eta (-1) 0⟫_ℝ = 0` for all `ξ i ∈ ∂_C f_i(0)` while
`∑ i, ex413Beta (-1) 0 i * (ex414Obj (-1) i - ex414Obj 0 i) = -1 < 0`. -/
theorem ex414Obj_not_vpseudoinvex_for_ex413Beta :
    ∃ x ∈ ex413Set,
      (∀ ξ : Fin 2 → EuclideanSpace ℝ (Fin 1),
        (∀ i : Fin 2, ξ i ∈ clarkeGradSubdiff (fun y ↦ ex414Obj y i) 0) →
        (∑ i : Fin 2, ⟪ξ i, ex414Eta x 0⟫_ℝ) = 0) ∧
      (∑ i : Fin 2, ex413Beta x 0 i * (ex414Obj x i - ex414Obj 0 i)) < 0 := by
  refine ⟨vec1 (-1), by simp [ex413Set_def], fun ξ _ ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two, inner_fin_one, inner_fin_one]; simp [ex414Eta_def]
  · rw [Fin.sum_univ_two]; simp [ex413Beta_def, ex414Obj_def]; norm_num

/-- Under existential positive weight quantification (`β = (4, 1)`), `ex414Obj` does satisfy
`IsVPseudoinvexAtWRT` at `u = 0` on `ex413Set` with respect to `ex414Eta`. -/
theorem isVPseudoinvexAtWRT_ex414Obj_zero :
    IsVPseudoinvexAtWRT ex413Set ex414Obj 0 ex414Eta := by
  refine isVPseudoinvexAtWRT_iff.mpr ⟨fun i ↦ ?_, fun _ _ ↦ ![4, 1], fun _ _ i ↦ ?_,
    fun x _ _ _ _ ↦ ?_⟩
  · fin_cases i
    · exact ex414Obj_fst_clarke_zero.1
    · exact ex414Obj_snd_clarke_zero.1
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [ex414Obj_def, Matrix.cons_val_zero, Matrix.cons_val_one, eucl_zero_apply, le_refl,
      ↓reduceIte]
    split_ifs with hx
    · nlinarith [sq_nonneg (x 0)]
    · linarith [not_le.mp hx]

end Papers.arxiv_2603_00125

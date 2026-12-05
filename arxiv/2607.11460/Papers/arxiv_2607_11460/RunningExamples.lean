module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.ExactQMSTWDRO

import all Papers.arxiv_2607_11460.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Running Optimization Examples for Smooth WDRO

Formalization of the Traffic Assignment and Quadratic Minimum Spanning Tree examples from
Section 2.1 of Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), under standard Lean
axioms.

## Main declarations

* Traffic Assignment: `taLinkObj`, `taScenarioObj`, `taLinkObjExt`, `taScenarioObjExt`,
  `taLinkObj_eq_closedForm`, `hasFDerivAt_taLinkObj`, `gradient_taLinkObj`,
  `contDiffOn_taLinkObj_pos`, `contDiffOn_taLinkObj_nonneg`, `taLink_not_contDiffOn_half`,
  `taLinkObj_not_contDiffOn_half`, `convexOn_taLinkObj_nonneg`,
  `continuousOn_gradient_taLinkObj`, `isSmoothConvexObjective_taLinkObj`,
  `isSmoothConvexObjective_taLinkObj_nonneg`.
* QMSTP: `qmstScenarioMat`, `qmstScenarioObj`, `qmstObj_contDiff`, `hasFDerivAt_qmstObj`,
  `gradient_qmstObj`, `continuous_gradient_qmstObj`, `convexOn_qmstObj_of_posSemidef`,
  `qmstObj_not_convex_of_nonneg_entries`, `qmstObj_not_convex_on_treePolytope`,
  `isSmoothConvexObjective_qmst`.

## Source correspondence

* Traffic Assignment (`wdro.tex:391-408`): `eq: formulation of the TA` (`wdro.tex:394`),
  `eq: TA polytope` (`wdro.tex:397-404`), smoothness claim (`wdro.tex:405`), and gradient
  (`wdro.tex:406`).
* QMSTP (`wdro.tex:410-422`): `eq: formulation of the ST` (`wdro.tex:413`), `eq: ST polytope`
  (`wdro.tex:416-419`), and derivative/smoothness claim (`wdro.tex:421-422`).

## Formalization notes

* Traffic Assignment (`wdro.tex:391-408`): `wdro.tex:399-400` prints the path-flow and
  link-incidence sums swapped; the formalization directly models the link-cost objective
  `f(x, ξ)` (`wdro.tex:394`). Moreover, `wdro.tex:405` claims `C²` regularity for all `β > 0`,
  whereas `taLinkObj` fails `C²` at `x_a = 0` for `β = 1/2` (`taLink_not_contDiffOn_half`,
  `taLinkObj_not_contDiffOn_half`), while `C²` holds on `{x | ∀ a, 0 < x a}` for `β ≥ 0`
  (`contDiffOn_taLinkObj_pos`) and on `{x | ∀ a, 0 ≤ x a}` for `β = 0 ∨ 1 ≤ β`
  (`contDiffOn_taLinkObj_nonneg`).
* QMSTP (`wdro.tex:410-422`): entrywise `0 ≤ ζ i j` (`wdro.tex:411`) alone does not imply
  convexity of `x ↦ qmstObj x ζ`, even on `[0, 1]^2` (`qmstObj_not_convex_of_nonneg_entries`) or
  on the 3-vertex triangle graph `K_3` (`n = 3`, `m = 3`) tree polytope `eq: ST polytope`
  (`wdro.tex:417-418`, `{x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, x i = 2}`, where `x i ≤ 1`
  automatically enforces `∑_{i ∈ E(S)} x i ≤ |S| - 1` for every nonempty `S ⊆ Fin 3`;
  `qmstObj_not_convex_on_treePolytope`). Convexity holds when `(ζ + ζᵀ).PosSemidef`
  (`convexOn_qmstObj_of_posSemidef`, `isSmoothConvexObjective_qmst`).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators RealInnerProductSpace Topology Matrix

namespace Papers.arxiv_2607_11460

/-! ### 1. Traffic Assignment Problem (`wdro.tex:391-408`) -/

section TrafficAssignment

/-- Link-cost integral objective for the Traffic Assignment Problem (`wdro.tex:394`; flow polytope
`eq: TA polytope` at `wdro.tex:397-404`, where `wdro.tex:399-400` prints the path-flow and
link-incidence sums swapped). -/
def taLinkObj {m : ℕ} (c t0 : Fin m → ℝ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ a : Fin m, ∫ s in (0 : ℝ)..(x a), t0 a * (1 + α * (s / c a) ^ β)
theorem taLinkObj_def {m : ℕ} (c t0 : Fin m → ℝ) (α β : ℝ) :
    taLinkObj c t0 α β = fun x ↦
      ∑ a : Fin m, ∫ s in (0 : ℝ)..(x a), t0 a * (1 + α * (s / c a) ^ β) := by rfl
@[simp] theorem taLinkObj_apply {m : ℕ} (c t0 : Fin m → ℝ) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : taLinkObj c t0 α β x =
      ∑ a : Fin m, ∫ s in (0 : ℝ)..(x a), t0 a * (1 + α * (s / c a) ^ β) := by rfl

/-- Free-flow travel-time component `t0` extracted from `ξ ∈ ℝ^{m+2}`. -/
def taScenarioT0 {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) (a : Fin m) : ℝ :=
  ξ (Fin.castAdd 2 a)
theorem taScenarioT0_def {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) :
    taScenarioT0 ξ = fun a ↦ ξ (Fin.castAdd 2 a) := by rfl
@[simp] theorem taScenarioT0_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) (a : Fin m) :
    taScenarioT0 ξ a = ξ (Fin.castAdd 2 a) := by rfl

/-- Congestion multiplier `α` extracted from `ξ ∈ ℝ^{m+2}`. -/
def taScenarioAlpha {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) : ℝ := ξ (Fin.natAdd m 0)
theorem taScenarioAlpha_def {m : ℕ} :
    (taScenarioAlpha : EuclideanSpace ℝ (Fin (m + 2)) → ℝ) = fun ξ ↦ ξ (Fin.natAdd m 0) := by rfl
@[simp] theorem taScenarioAlpha_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) :
    taScenarioAlpha ξ = ξ (Fin.natAdd m 0) := by rfl

/-- Congestion exponent `β` extracted from `ξ ∈ ℝ^{m+2}`. -/
def taScenarioBeta {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) : ℝ := ξ (Fin.natAdd m 1)
theorem taScenarioBeta_def {m : ℕ} :
    (taScenarioBeta : EuclideanSpace ℝ (Fin (m + 2)) → ℝ) = fun ξ ↦ ξ (Fin.natAdd m 1) := by rfl
@[simp] theorem taScenarioBeta_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 2))) :
    taScenarioBeta ξ = ξ (Fin.natAdd m 1) := by rfl

/-- Pack Traffic Assignment parameters `(t0, α, β)` into `EuclideanSpace ℝ (Fin (m + 2))`. -/
def taScenarioVec {m : ℕ} (t0 : Fin m → ℝ) (α β : ℝ) : EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 fun k : Fin (m + 2) ↦
    if h : k.1 < m then t0 ⟨k.1, h⟩ else if k.1 = m then α else β
theorem taScenarioVec_def {m : ℕ} (t0 : Fin m → ℝ) (α β : ℝ) :
    taScenarioVec t0 α β = WithLp.toLp 2 fun k : Fin (m + 2) ↦
      if h : k.1 < m then t0 ⟨k.1, h⟩ else if k.1 = m then α else β := by rfl
@[simp] theorem taScenarioVec_apply {m : ℕ} (t0 : Fin m → ℝ) (α β : ℝ) (k : Fin (m + 2)) :
    taScenarioVec t0 α β k =
      if h : k.1 < m then t0 ⟨k.1, h⟩ else if k.1 = m then α else β := by rfl
theorem taScenarioT0_taScenarioVec {m : ℕ} (t0 : Fin m → ℝ) (α β : ℝ) (a : Fin m) :
    taScenarioT0 (taScenarioVec t0 α β) a = t0 a := by simp [a.isLt]
theorem taScenarioAlpha_taScenarioVec {m : ℕ} (t0 : Fin m → ℝ) (α β : ℝ) :
    taScenarioAlpha (taScenarioVec t0 α β) = α := by simp
theorem taScenarioBeta_taScenarioVec {m : ℕ} (t0 : Fin m → ℝ) (α β : ℝ) :
    taScenarioBeta (taScenarioVec t0 α β) = β := by simp

/-- Traffic Assignment objective `f(x, ξ)` for flow `x ∈ ℝ^m` and `ξ = (t0, α, β) ∈ ℝ^{m+2}`. -/
def taScenarioObj {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m + 2))) : ℝ :=
  taLinkObj c (taScenarioT0 ξ) (taScenarioAlpha ξ) (taScenarioBeta ξ) x
theorem taScenarioObj_def {m : ℕ} (c : Fin m → ℝ) :
    taScenarioObj c = fun x ξ ↦
      taLinkObj c (taScenarioT0 ξ) (taScenarioAlpha ξ) (taScenarioBeta ξ) x := by rfl
theorem taScenarioObj_eq_taLinkObj {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m + 2))) :
    taScenarioObj c x ξ =
      taLinkObj c (taScenarioT0 ξ) (taScenarioAlpha ξ) (taScenarioBeta ξ) x := by rfl
@[simp] theorem taScenarioObj_apply {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m + 2))) :
    taScenarioObj c x ξ = ∑ a : Fin m, ∫ s in (0 : ℝ)..(x a),
      ξ (Fin.castAdd 2 a) * (1 + ξ (Fin.natAdd m 0) * (s / c a) ^ ξ (Fin.natAdd m 1)) := by rfl

private lemma intervalIntegral_ta_term {c₀ t₀ α β u : ℝ} (hc : 0 < c₀) (hβ : 0 ≤ β)
    (hu : 0 ≤ u) :
    (∫ s in (0 : ℝ)..u, t₀ * (1 + α * (s / c₀) ^ β)) =
      t₀ * (u + (α * c₀ / (β + 1)) * (u / c₀) ^ (β + 1)) := by
  have hcongr : (∫ s in (0 : ℝ)..u, t₀ * (1 + α * (s / c₀) ^ β)) =
      ∫ s in (0 : ℝ)..u, (t₀ + (t₀ * α / c₀ ^ β) * s ^ β) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hu] at hs; rw [Real.div_rpow hs.1 hc.le]; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (t₀ * α / c₀ ^ β) * s ^ β) volume 0 u :=
    ((Real.continuous_rpow_const hβ).intervalIntegrable 0 u).const_mul _
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hcβ : c₀ ^ (β + 1) = c₀ ^ β * c₀ := by rw [Real.rpow_add hc, Real.rpow_one]
  have hcβ0 : c₀ ^ β ≠ 0 := (Real.rpow_pos_of_pos hc β).ne'
  rw [Real.zero_rpow hβ1, sub_zero, Real.div_rpow hu hc.le, hcβ]; field_simp

/-- Closed-form polynomial-power evaluation of `taLinkObj` on `{x | ∀ a, 0 ≤ x a}` for `c > 0`
and `β ≥ 0`. -/
theorem taLinkObj_eq_closedForm {m : ℕ} {c t0 : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ a, 0 < c a) (hβ : 0 ≤ β) {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ a, 0 ≤ x a) :
    taLinkObj c t0 α β x =
      ∑ a : Fin m, t0 a * (x a + (α * c a / (β + 1)) * (x a / c a) ^ (β + 1)) := by
  rw [taLinkObj_apply]
  exact Finset.sum_congr rfl fun a _ ↦ intervalIntegral_ta_term (hc a) hβ (hx a)

private lemma toDual_toLp_eq_sum {m : ℕ} (v : Fin m → ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 v) =
      ∑ a : Fin m, v a • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) a := by
  ext y
  simp only [InnerProductSpace.toDual_apply_apply, sum_apply, smul_apply, smul_eq_mul,
    PiLp.proj_apply]
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma hasFDerivAt_proj_coord {m : ℕ} (a : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z a)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) a) x :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) a).hasFDerivAt

private lemma contDiff_proj_coord {m : ℕ} {n : WithTop ℕ∞} (a : Fin m) :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin m) ↦ z a) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) a).contDiff

/-- Fréchet derivative of `taLinkObj` at any `x ∈ ℝ^m` for `0 ≤ β`. -/
theorem hasFDerivAt_taLinkObj {m : ℕ} (c t0 : Fin m → ℝ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (taLinkObj c t0 α β)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (WithLp.toLp 2 fun a ↦ t0 a * (1 + α * (x a / c a) ^ β))) x := by
  rw [taLinkObj_def, toDual_toLp_eq_sum]
  refine HasFDerivAt.fun_sum fun a _ ↦ ?_
  have hc : Continuous (fun s : ℝ ↦ t0 a * (1 + α * (s / c a) ^ β)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul
      ((Real.continuous_rpow_const hβ).comp (continuous_id.div_const (c a)))))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (x a))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).comp_hasFDerivAt x
    (hasFDerivAt_proj_coord a x)

/-- Gradient characterization of `taLinkObj` at any `x ∈ ℝ^m` for `0 ≤ β`. -/
theorem hasGradientAt_taLinkObj {m : ℕ} (c t0 : Fin m → ℝ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (taLinkObj c t0 α β)
      (WithLp.toLp 2 fun a ↦ t0 a * (1 + α * (x a / c a) ^ β)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_taLinkObj c t0 α hβ x)

/-- Closed-form Euclidean gradient of `taLinkObj` (`wdro.tex:406`) for `0 ≤ β`. -/
theorem gradient_taLinkObj {m : ℕ} (c t0 : Fin m → ℝ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin m)) :
    gradient (taLinkObj c t0 α β) x =
      WithLp.toLp 2 fun a ↦ t0 a * (1 + α * (x a / c a) ^ β) :=
  (hasGradientAt_taLinkObj c t0 α hβ x).gradient

/-- Coordinate-wise gradient formula for `taLinkObj` (`wdro.tex:406`). -/
theorem gradient_taLinkObj_apply {m : ℕ} (c t0 : Fin m → ℝ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin m)) (a : Fin m) :
    gradient (taLinkObj c t0 α β) x a = t0 a * (1 + α * (x a / c a) ^ β) := by
  rw [gradient_taLinkObj c t0 α hβ x]

/-- `taLinkObj` is `C²` on `{x | ∀ a, 0 < x a}` for `c > 0`, `β ≥ 0`. -/
theorem contDiffOn_taLinkObj_pos {m : ℕ} {c t0 : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ a, 0 < c a) (hβ : 0 ≤ β) :
    ContDiffOn ℝ 2 (taLinkObj c t0 α β) {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 < x a} := by
  refine ContDiffOn.congr (ContDiffOn.sum fun a _ ↦ ?_)
    fun x hx ↦ taLinkObj_eq_closedForm hc hβ fun a ↦ (hx a).le
  have hproj : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin m) ↦ x a)
      {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 < x a} := (contDiff_proj_coord a).contDiffOn
  exact contDiffOn_const.mul (hproj.add (contDiffOn_const.mul
    ((hproj.div_const (c a)).rpow_const_of_ne fun x hx ↦ (div_pos (hx a) (hc a)).ne')))

/-- `taLinkObj` is `C²` on `{x | ∀ a, 0 ≤ x a}` whenever `c > 0` and `β = 0 ∨ 1 ≤ β`. -/
theorem contDiffOn_taLinkObj_nonneg {m : ℕ} {c t0 : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ a, 0 < c a) (hβ : β = 0 ∨ 1 ≤ β) :
    ContDiffOn ℝ 2 (taLinkObj c t0 α β) {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 ≤ x a} := by
  have hβ0 : 0 ≤ β := hβ.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ zero_le_one.trans h)
  refine ContDiffOn.congr (ContDiffOn.sum fun a _ ↦ ?_)
    fun x hx ↦ taLinkObj_eq_closedForm hc hβ0 hx
  have hproj : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin m) ↦ x a) := contDiff_proj_coord a
  have hdiv := hproj.div_const (c a)
  rcases hβ with rfl | hβ1
  · exact (contDiff_const.mul (hproj.add (contDiff_const.mul
      (by simpa only [zero_add, Real.rpow_one] using hdiv)))).contDiffOn
  · exact (contDiff_const.mul (hproj.add (contDiff_const.mul
      (hdiv.rpow_const_of_le (by norm_num; linarith))))).contDiffOn

/-- Counterexample (`wdro.tex:405`): `x ↦ ∫ s in 0..x, (1 + s ^ (1/2))` fails `C²` on
`[0, ∞)`, whereas `wdro.tex:405` claims `C²` for all `β > 0`. -/
theorem taLink_not_contDiffOn_half :
    ¬ ContDiffOn ℝ 2 (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (1 + s ^ (1 / 2 : ℝ))) (Set.Ici 0) := by
  intro hF
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, (1 + s ^ (1 / 2 : ℝ))
  have hdiff : DifferentiableOn ℝ (derivWithin F (Set.Ici 0)) (Set.Ici 0) :=
    (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hF).2.2).differentiableOn
      one_ne_zero
  have hcont : Continuous (fun s : ℝ ↦ 1 + s ^ (1 / 2 : ℝ)) :=
    continuous_const.add (Real.continuous_rpow_const (by norm_num))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), derivWithin F (Set.Ici 0) x = 1 + x ^ (1 / 2 : ℝ) :=
    fun x hx ↦ (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont.continuousAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hdiff_pow : DifferentiableWithinAt ℝ (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (Set.Ici 0) 0 := by
    have h1 := (hdiff 0 le_rfl).congr (fun x hx ↦ (hderiv x hx).symm) (hderiv 0 le_rfl).symm
    rw [show (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = (fun x ↦ 1 + x ^ (1 / 2 : ℝ)) - fun _ ↦ 1 by
      ext x; simp]
    exact h1.sub (differentiableWithinAt_const (1 : ℝ))
  have htend : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (derivWithin (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (Set.Ici 0) 0)) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hdiff_pow.hasDerivWithinAt).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) 0 fun _ ht ↦ ⟨ht.le, ht.ne'⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
    rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)) _ htend

/-- Multivariate counterexample (`wdro.tex:405`): `taLinkObj` with `m = 1`, `c = 1`,
`t0 = 1`, `α = 1`, `β = 1/2` is not `C²` on `{x | ∀ a, 0 ≤ x a}`. -/
theorem taLinkObj_not_contDiffOn_half :
    ¬ ContDiffOn ℝ 2 (taLinkObj (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) 1 (1 / 2))
        {x : EuclideanSpace ℝ (Fin 1) | ∀ a, 0 ≤ x a} := by
  intro h
  let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
  exact taLink_not_contDiffOn_half ((h.comp L.contDiff.contDiffOn
    fun t ht _ ↦ by simpa [L] using ht).congr fun t _ ↦ by simp [L])

private lemma convex_nonnegOrthant {m : ℕ} :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 ≤ x a} :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private lemma convex_posOrthant {m : ℕ} :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 < x a} := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst b; simp [hy i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

private lemma isOpen_posOrthant {m : ℕ} :
    IsOpen {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 < x a} := by
  rw [show {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 < x a} =
      ⋂ a : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x a) ⁻¹' Set.Ioi 0 by ext x; simp]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ a)

private lemma convexOn_sum_finset {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {ι : Type*} (t : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) : ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, g i x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hs
  | @insert i t hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i t, g j x) = g i + fun x ↦ ∑ j ∈ t, g j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Convexity of `taLinkObj` on `{x | ∀ a, 0 ≤ x a}` for `c > 0`, `t0 ≥ 0`, `α ≥ 0`, `β ≥ 0`. -/
theorem convexOn_taLinkObj_nonneg {m : ℕ} {c t0 : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ a, 0 < c a) (ht0 : ∀ a, 0 ≤ t0 a) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 ≤ x a} (taLinkObj c t0 α β) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ a, 0 ≤ x a}
  refine ConvexOn.congr (convexOn_sum_finset convex_nonnegOrthant Finset.univ
    (fun a x ↦ t0 a * (x a + (α * c a / (β + 1)) * (x a / c a) ^ (β + 1))) fun a _ ↦ ?_)
    fun x hx ↦ (taLinkObj_eq_closedForm hc hβ hx).symm
  have hca := hc a
  have hcoeff : 0 ≤ α * c a / (β + 1) := by positivity
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := (c a)⁻¹ • PiLp.projₗ 2 (fun _ : Fin m ↦ ℝ) a
  have hrpow : ConvexOn ℝ S (fun x : EuclideanSpace ℝ (Fin m) ↦ (x a / c a) ^ (β + 1)) :=
    (((convexOn_rpow (p := β + 1) (by linarith)).comp_linearMap L).subset
      (fun x (hx : x ∈ S) ↦ mul_nonneg (inv_nonneg.mpr hca.le) (hx a))
      convex_nonnegOrthant).congr fun x _ ↦ by simp [L, div_eq_inv_mul]
  exact (((PiLp.projₗ 2 (fun _ : Fin m ↦ ℝ) a).convexOn convex_nonnegOrthant).add
    (hrpow.smul hcoeff)).smul (ht0 a) |>.congr fun _ _ ↦ rfl

private lemma continuousAt_taScenario_term {m : ℕ} {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    {a : Fin m} {ξ : EuclideanSpace ℝ (Fin (m + 2))} (hg : ContinuousAt g ξ) :
    ContinuousAt (fun η : EuclideanSpace ℝ (Fin (m + 2)) ↦
      taScenarioT0 η a * (1 + taScenarioAlpha η * g η)) ξ :=
  (PiLp.continuous_apply 2 _ (Fin.castAdd 2 a)).continuousAt.mul (continuousAt_const.add
    ((PiLp.continuous_apply 2 _ (Fin.natAdd m 0)).continuousAt.mul hg))

private lemma continuousOn_gradient_ta_aux {m : ℕ} {c : Fin m → ℝ}
    {Xi : Set (EuclideanSpace ℝ (Fin (m + 2)))} {x : EuclideanSpace ℝ (Fin m)}
    (hβ : ∀ ξ ∈ Xi, 0 ≤ taScenarioBeta ξ)
    (hpow : ∀ a : Fin m, ∀ ξ ∈ Xi, ContinuousAt
      (fun η : EuclideanSpace ℝ (Fin (m + 2)) ↦ (x a / c a) ^ taScenarioBeta η) ξ) :
    ContinuousOn (fun ξ ↦ gradient (fun y ↦ taScenarioObj c y ξ) x) Xi :=
  ContinuousOn.congr ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun a ξ
    hξ ↦ (continuousAt_taScenario_term (hpow a ξ hξ)).continuousWithinAt))
    fun ξ hξ ↦ gradient_taLinkObj c (taScenarioT0 ξ) (taScenarioAlpha ξ) (hβ ξ hξ) x

/-- Continuity of `ξ ↦ gradient (taScenarioObj c · ξ) x` when `0 < taScenarioBeta ξ` on `Xi`. -/
theorem continuousOn_gradient_taLinkObj {m : ℕ} (c : Fin m → ℝ)
    {Xi : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hXi : ∀ ξ ∈ Xi, 0 < taScenarioBeta ξ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun ξ ↦ gradient (fun y ↦ taScenarioObj c y ξ) x) Xi :=
  continuousOn_gradient_ta_aux (fun ξ hξ ↦ (hXi ξ hξ).le) fun a ξ hξ ↦
    (Real.continuousAt_rpow (x a / c a, taScenarioBeta ξ) (Or.inr (hXi ξ hξ))).comp₂
      continuousAt_const (PiLp.continuous_apply 2 _ (Fin.natAdd m 1)).continuousAt

/-- Continuity of `ξ ↦ gradient (taScenarioObj c · ξ) x` on `{ξ | 0 ≤ taScenarioBeta ξ}` for
`x` in the open positive orthant and `c > 0`. -/
theorem continuousOn_gradient_taLinkObj_pos {m : ℕ} {c : Fin m → ℝ} (hc : ∀ a, 0 < c a)
    {Xi : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hXi : ∀ ξ ∈ Xi, 0 ≤ taScenarioBeta ξ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ a, 0 < x a) :
    ContinuousOn (fun ξ ↦ gradient (fun y ↦ taScenarioObj c y ξ) x) Xi :=
  continuousOn_gradient_ta_aux hXi fun a _ _ ↦
    (Real.continuousAt_const_rpow (div_pos (hx a) (hc a)).ne').comp
      (PiLp.continuous_apply 2 _ (Fin.natAdd m 1)).continuousAt

/-- **Assumption 1 for Traffic Assignment on the open positive orthant**. -/
theorem isSmoothConvexObjective_taLinkObj {m : ℕ} {c : Fin m → ℝ} (hc : ∀ a, 0 < c a)
    {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX : X ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 < x a})
    {Xi : Set (EuclideanSpace ℝ (Fin (m + 2)))}
    (hXi : ∀ ξ ∈ Xi, (∀ a, 0 ≤ taScenarioT0 ξ a) ∧ 0 ≤ taScenarioAlpha ξ ∧
      0 ≤ taScenarioBeta ξ) :
    IsSmoothConvexObjective X Xi (taScenarioObj c) :=
  ⟨{x | ∀ a, 0 < x a}, isOpen_posOrthant, convex_posOrthant, convexHull_min hX convex_posOrthant,
    fun ξ hξ ↦ contDiffOn_taLinkObj_pos hc (hXi ξ hξ).2.2,
    fun ξ hξ ↦ (convexOn_taLinkObj_nonneg hc (hXi ξ hξ).1 (hXi ξ hξ).2.1
      (hXi ξ hξ).2.2).subset (fun _ hx a ↦ (hx a).le) convex_posOrthant,
    fun _ hx ↦ continuousOn_gradient_taLinkObj_pos hc (fun ξ hξ ↦ (hXi ξ hξ).2.2) hx⟩

/-- Regularity, convexity, and gradient continuity of `taScenarioObj c` on `{x | ∀ a, 0 ≤ x a}`
when `1 ≤ taScenarioBeta ξ` for all `ξ ∈ Xi`. -/
theorem taScenarioObj_smoothConvex_on_nonneg {m : ℕ} {c : Fin m → ℝ} (hc : ∀ a, 0 < c a)
    {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX : X ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ a, 0 ≤ x a})
    {Xi : Set (EuclideanSpace ℝ (Fin (m + 2)))}
    (hXi : ∀ ξ ∈ Xi, (∀ a, 0 ≤ taScenarioT0 ξ a) ∧ 0 ≤ taScenarioAlpha ξ ∧
      1 ≤ taScenarioBeta ξ) :
    let S : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ a, 0 ≤ x a}
    Convex ℝ S ∧ convexHull ℝ X ⊆ S ∧
      (∀ ξ ∈ Xi, ContDiffOn ℝ 2 (fun x ↦ taScenarioObj c x ξ) S) ∧
      (∀ ξ ∈ Xi, ConvexOn ℝ S (fun x ↦ taScenarioObj c x ξ)) ∧
      (∀ x ∈ S, ContinuousOn (fun ξ ↦ gradient (fun y ↦ taScenarioObj c y ξ) x) Xi) :=
  ⟨convex_nonnegOrthant, convexHull_min hX convex_nonnegOrthant,
    fun ξ hξ ↦ contDiffOn_taLinkObj_nonneg hc (Or.inr (hXi ξ hξ).2.2),
    fun ξ hξ ↦ convexOn_taLinkObj_nonneg hc (hXi ξ hξ).1 (hXi ξ hξ).2.1
      (zero_le_one.trans (hXi ξ hξ).2.2),
    fun x _ ↦ continuousOn_gradient_taLinkObj c
      (fun ξ hξ ↦ zero_lt_one.trans_le (hXi ξ hξ).2.2) x⟩

/-- Ambient `C²` convex extension of `taLinkObj` to `ℝ^m` agreeing with `taLinkObj` on
`{x | ∀ a, 0 ≤ x a}` for `β ≥ 0`. -/
def taLinkObjExt {m : ℕ} (c t0 : Fin m → ℝ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ a : Fin m, t0 a * (x a + (α * c a / (β + 1)) * (|x a| / c a) ^ (β + 1))
theorem taLinkObjExt_def {m : ℕ} (c t0 : Fin m → ℝ) (α β : ℝ) :
    taLinkObjExt c t0 α β = fun x ↦
      ∑ a : Fin m, t0 a * (x a + (α * c a / (β + 1)) * (|x a| / c a) ^ (β + 1)) := by rfl
@[simp] theorem taLinkObjExt_apply {m : ℕ} (c t0 : Fin m → ℝ) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : taLinkObjExt c t0 α β x =
      ∑ a : Fin m, t0 a * (x a + (α * c a / (β + 1)) * (|x a| / c a) ^ (β + 1)) := by rfl

/-- Scenario-parametrized ambient `C²` convex extension of `taScenarioObj`. -/
def taScenarioObjExt {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m + 2))) : ℝ :=
  taLinkObjExt c (taScenarioT0 ξ) (taScenarioAlpha ξ) (taScenarioBeta ξ) x
theorem taScenarioObjExt_def {m : ℕ} (c : Fin m → ℝ) :
    taScenarioObjExt c = fun x ξ ↦
      taLinkObjExt c (taScenarioT0 ξ) (taScenarioAlpha ξ) (taScenarioBeta ξ) x := by rfl
@[simp] theorem taScenarioObjExt_apply {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m + 2))) :
    taScenarioObjExt c x ξ = ∑ a : Fin m, ξ (Fin.castAdd 2 a) *
      (x a + (ξ (Fin.natAdd m 0) * c a / (ξ (Fin.natAdd m 1) + 1)) *
        (|x a| / c a) ^ (ξ (Fin.natAdd m 1) + 1)) := by rfl

/-- On `{x | ∀ a, 0 ≤ x a}`, `taLinkObjExt` equals `taLinkObj` for `c > 0` and `β ≥ 0`. -/
theorem taLinkObjExt_eqOn_nonneg {m : ℕ} {c t0 : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ a, 0 < c a) (hβ : 0 ≤ β) {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ a, 0 ≤ x a) :
    taLinkObjExt c t0 α β x = taLinkObj c t0 α β x := by
  rw [taLinkObjExt_apply, taLinkObj_eq_closedForm hc hβ hx]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [abs_of_nonneg (hx a)]

/-- On `{x | ∀ a, 0 ≤ x a}`, `taScenarioObjExt` agrees identically with `taScenarioObj`. -/
theorem taScenarioObjExt_eqOn_nonneg {m : ℕ} {c : Fin m → ℝ} (hc : ∀ a, 0 < c a)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ a, 0 ≤ x a)
    {ξ : EuclideanSpace ℝ (Fin (m + 2))} (hβ : 0 ≤ taScenarioBeta ξ) :
    taScenarioObjExt c x ξ = taScenarioObj c x ξ := taLinkObjExt_eqOn_nonneg hc hβ hx

private lemma hasDerivAt_zero_of_abs_rpow_le {f : ℝ → ℝ} {C p : ℝ} (hp : 0 < p)
    (hf0 : f 0 = 0) (hbound : ∀ t, ‖f t‖ ≤ C * |t| ^ p * |t|) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine squeeze_zero_norm (a := fun t : ℝ ↦ C * |t| ^ p) (fun t ↦ ?_) ?_
  · rcases eq_or_ne t 0 with rfl | ht
    · simp [Real.zero_rpow hp.ne']
    · simp only [slope_def_field, hf0, sub_zero, Real.norm_eq_abs, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr ht)).mpr (by simpa [Real.norm_eq_abs] using hbound t)
  · have ht0 : Tendsto (fun t : ℝ ↦ C * |t| ^ p) (𝓝 0) (𝓝 (C * |0| ^ p)) :=
      (continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
        continuous_abs)).continuousAt.tendsto
    simpa [Real.zero_rpow hp.ne'] using ht0.mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_abs_rpow_succ {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (β + 1))
      ((β + 1) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ β) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (((Real.hasDerivAt_rpow_const (x := -t) (p := β + 1)
      (Or.inl (neg_ne_zero.mpr ht.ne))).comp t (hasDerivAt_neg t)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs ↦ by simp [abs_of_neg hs])).congr_deriv ?_
    simp only [not_le.mpr ht, ↓reduceIte, abs_of_neg ht, add_sub_cancel_right]; ring
  · simp only [le_refl, ↓reduceIte, abs_zero, Real.zero_rpow hβ.ne', mul_zero]
    refine hasDerivAt_zero_of_abs_rpow_le (C := 1) hβ
      (by simp [Real.zero_rpow (by linarith : β + 1 ≠ 0)]) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_rpow_of_nonneg (abs_nonneg x), abs_abs, one_mul]
    rcases (abs_nonneg x).eq_or_lt' with h0 | hpos
    · simp [h0, Real.zero_rpow hβ.ne', Real.zero_rpow (by linarith : β + 1 ≠ 0)]
    · rw [Real.rpow_add_one hpos.ne']
  · refine ((Real.hasDerivAt_rpow_const (x := t) (p := β + 1)
      (Or.inl ht.ne')).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs ↦ by simp [abs_of_pos hs])).congr_deriv ?_
    simp only [ht.le, ↓reduceIte, abs_of_pos ht, add_sub_cancel_right]; ring

private lemma contDiff_abs_rpow_succ {β : ℝ} (hβ : 1 ≤ β) :
    ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ (β + 1)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ1
  · rw [show (fun t : ℝ ↦ |t| ^ ((1 : ℝ) + 1)) = fun t : ℝ ↦ t ^ 2 from by
      ext t; rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]]
    exact contDiff_id.pow 2
  · let g : ℝ → ℝ := fun t ↦ (β + 1) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ β
    let h : ℝ → ℝ := fun t ↦ (β + 1) * β * |t| ^ (β - 1)
    have hh_deriv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t ↦ by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · refine ((((Real.hasDerivAt_rpow_const (x := -t) (p := β)
          (Or.inl (neg_ne_zero.mpr ht.ne))).comp t (hasDerivAt_neg t)).const_mul
          (-(β + 1))).congr_of_eventuallyEq ((eventually_lt_nhds ht).mono fun s hs ↦ by
          simp [g, not_le.mpr hs, abs_of_neg hs])).congr_deriv ?_
        simp only [h, abs_of_neg ht]; ring
      · simp only [h, abs_zero, Real.zero_rpow (by linarith : β - 1 ≠ 0), mul_zero]
        refine hasDerivAt_zero_of_abs_rpow_le (C := β + 1) (by linarith : 0 < β - 1)
          (by simp [g, Real.zero_rpow (by linarith : β ≠ 0)]) fun x ↦ ?_
        rw [show ‖g x‖ = (β + 1) * |x| ^ β from by
          simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β + 1),
            abs_rpow_of_nonneg (abs_nonneg x), abs_abs]; split_ifs <;> simp, mul_assoc]
        rcases (abs_nonneg x).eq_or_lt' with h0 | hpos
        · simp [h0, Real.zero_rpow (by linarith : β ≠ 0), Real.zero_rpow (by linarith : β - 1 ≠ 0)]
        · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      · refine (((Real.hasDerivAt_rpow_const (x := t) (p := β) (Or.inl ht.ne')).const_mul
          (β + 1)).congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs ↦ by
          simp [g, hs.le, abs_of_pos hs])).congr_deriv ?_
        simp only [h, abs_of_pos ht]; ring
    have hg_cd : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hh_deriv t).differentiableAt, (show deriv g = h from funext fun t ↦
        (hh_deriv t).deriv) ▸ continuous_const.mul
        ((Real.continuous_rpow_const (by linarith)).comp continuous_abs)⟩
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_abs_rpow_succ (zero_lt_one.trans hβ1) t).differentiableAt,
      fun hω ↦ by simp at hω, ?_⟩
    rwa [show deriv (fun t : ℝ ↦ |t| ^ (β + 1)) = g from
      funext fun t ↦ (hasDerivAt_abs_rpow_succ (zero_lt_one.trans hβ1) t).deriv]

private lemma contDiff_taLinkObjExt {m : ℕ} {c t0 : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ a, 0 < c a) (hβ : 1 ≤ β) : ContDiff ℝ 2 (taLinkObjExt c t0 α β) := by
  rw [taLinkObjExt_def]; refine ContDiff.sum fun a _ ↦ contDiff_const.mul
    ((contDiff_proj_coord a).add (contDiff_const.mul ?_))
  rw [show (fun x : EuclideanSpace ℝ (Fin m) ↦ (|x a| / c a) ^ (β + 1)) =
      fun x ↦ (c a ^ (β + 1))⁻¹ * |x a| ^ (β + 1) from by
    ext x; rw [Real.div_rpow (abs_nonneg _) (hc a).le, div_eq_inv_mul]]
  exact contDiff_const.mul ((contDiff_abs_rpow_succ hβ).comp (contDiff_proj_coord a))

private lemma hasFDerivAt_taLinkObjExt {m : ℕ} (c t0 : Fin m → ℝ) (α : ℝ) {β : ℝ}
    (hc : ∀ a, 0 < c a) (hβ : 1 ≤ β) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (taLinkObjExt c t0 α β)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (WithLp.toLp 2 fun a ↦ t0 a * (1 + α *
          ((if 0 ≤ x a then (1 : ℝ) else -1) * (|x a| / c a) ^ β)))) x := by
  let φ : Fin m → ℝ → ℝ :=
    fun a t ↦ t0 a * (t + (α * c a / (β + 1)) * (|t| / c a) ^ (β + 1))
  have hgrad_1d : ∀ a : Fin m, HasDerivAt (φ a) (t0 a * (1 + α *
      ((if 0 ≤ x a then (1 : ℝ) else -1) * (|x a| / c a) ^ β))) (x a) := fun a ↦ by
    have hc_pos := hc a
    have hcβ : c a ^ (β + 1) = c a ^ β * c a := by rw [Real.rpow_add hc_pos, Real.rpow_one]
    have hcβ0 : c a ^ β ≠ 0 := (Real.rpow_pos_of_pos hc_pos β).ne'
    have hβ1 : β + 1 ≠ 0 := by linarith
    have hd1 := (funext fun t ↦ by rw [Real.div_rpow (abs_nonneg _) hc_pos.le, div_eq_inv_mul] :
        (fun t : ℝ ↦ (c a ^ (β + 1))⁻¹ * |t| ^ (β + 1)) = fun t ↦ (|t| / c a) ^ (β + 1)) ▸
      (hasDerivAt_abs_rpow_succ (zero_lt_one.trans_le hβ) (x a)).const_mul (c a ^ (β + 1))⁻¹
    refine (((hasDerivAt_id' (x a)).add (hd1.const_mul (α * c a / (β + 1)))).const_mul
      (t0 a)).congr_deriv ?_
    rw [Real.div_rpow (abs_nonneg _) hc_pos.le, hcβ]; field_simp
  rw [show taLinkObjExt c t0 α β = fun y ↦ ∑ a : Fin m, φ a (y a) from by ext y; simp [φ],
    toDual_toLp_eq_sum]
  exact HasFDerivAt.fun_sum fun a _ ↦ HasDerivAt.comp_hasFDerivAt (h₂ := φ a)
    (f := fun y : EuclideanSpace ℝ (Fin m) ↦ y a) x (hgrad_1d a) (hasFDerivAt_proj_coord a x)

/-- **Assumption 1 for Traffic Assignment on `{x | ∀ a, 0 ≤ x a}` when `β ≥ 1`**: `taScenarioObjExt`
agrees with `taScenarioObj` on `{x | ∀ a, 0 ≤ x a}` and satisfies `IsSmoothConvexObjective` on
`U = Set.univ`. -/
theorem isSmoothConvexObjective_taLinkObj_nonneg {m : ℕ} {c : Fin m → ℝ} (hc : ∀ a, 0 < c a)
    (X : Set (EuclideanSpace ℝ (Fin m)))
    {Xi : Set (EuclideanSpace ℝ (Fin (m + 2)))}
    (hXi : ∀ ξ ∈ Xi, (∀ a, 0 ≤ taScenarioT0 ξ a) ∧ 0 ≤ taScenarioAlpha ξ ∧
      1 ≤ taScenarioBeta ξ) :
    IsSmoothConvexObjective X Xi (taScenarioObjExt c) := by
  refine ⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _,
    fun ξ hξ ↦ (contDiff_taLinkObjExt hc (hXi ξ hξ).2.2).contDiffOn, ?_, ?_⟩
  · refine fun ξ hξ ↦ convexOn_sum_finset convex_univ Finset.univ
      (fun a (x : EuclideanSpace ℝ (Fin m)) ↦ taScenarioT0 ξ a *
        (x a + (taScenarioAlpha ξ * c a / (taScenarioBeta ξ + 1)) *
          (|x a| / c a) ^ (taScenarioBeta ξ + 1))) fun a _ ↦ ?_
    have hca := hc a; have hα := (hXi ξ hξ).2.1; have hβ := (hXi ξ hξ).2.2
    have hcoeff : 0 ≤ taScenarioAlpha ξ * c a / (taScenarioBeta ξ + 1) := by positivity
    have hrpow : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin m) ↦ (|x a| / c a) ^ (taScenarioBeta ξ + 1)) :=
      ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ (Real.rpow_le_rpow
        (div_nonneg (abs_nonneg _) hca.le) (by
          simp only [smul_eq_mul]
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hca]
          simpa [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using
            abs_add_le (s * x a) (t * y a)) (by linarith)).trans
        ((convexOn_rpow (p := taScenarioBeta ξ + 1) (by linarith)).2
          (div_nonneg (abs_nonneg _) hca.le) (div_nonneg (abs_nonneg _) hca.le) hs ht hst)⟩
    exact (((PiLp.projₗ 2 (fun _ : Fin m ↦ ℝ) a).convexOn convex_univ).add
      (hrpow.smul hcoeff)).smul ((hXi ξ hξ).1 a) |>.congr fun _ _ ↦ rfl
  · intro x _
    have heq : Set.EqOn (fun ξ ↦ gradient (fun y ↦ taScenarioObjExt c y ξ) x)
        (fun ξ ↦ WithLp.toLp 2 fun a ↦ taScenarioT0 ξ a * (1 + taScenarioAlpha ξ *
          ((if 0 ≤ x a then (1 : ℝ) else -1) * (|x a| / c a) ^ taScenarioBeta ξ))) Xi :=
      fun ξ hξ ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_taLinkObjExt c (taScenarioT0 ξ)
        (taScenarioAlpha ξ) hc (hXi ξ hξ).2.2 x)).gradient
    refine ContinuousOn.congr ((PiLp.continuous_toLp 2 _).comp_continuousOn ?_) heq
    exact continuousOn_pi.mpr fun a ξ hξ ↦ (continuousAt_taScenario_term (a := a)
      (continuousAt_const.mul ((Real.continuousAt_rpow (|x a| / c a, taScenarioBeta ξ)
        (Or.inr (zero_lt_one.trans_le (hXi ξ hξ).2.2))).comp₂ continuousAt_const
        (PiLp.continuous_apply 2 _ (Fin.natAdd m 1)).continuousAt))).continuousWithinAt

end TrafficAssignment

/-! ### 2. Quadratic Minimum Spanning Tree Problem (`wdro.tex:410-422`) -/

section QuadraticMST

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin (m * m))` and
`Matrix (Fin m) (Fin m) ℝ`. -/
def qmstScenarioMat {m : ℕ} :
    EuclideanSpace ℝ (Fin (m * m)) ≃L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  ({ toFun := fun ξ ↦ Matrix.of fun i j ↦ ξ (finProdFinEquiv (i, j))
     invFun := fun ζ ↦ WithLp.toLp 2 fun k ↦
       ζ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
     left_inv := fun ξ ↦ by ext k; exact congrArg ξ (finProdFinEquiv.apply_symm_apply k)
     right_inv := fun ζ ↦ by ext i j; simp
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin (m * m)) ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ).toContinuousLinearEquiv
theorem qmstScenarioMat_def {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m * m))) :
    qmstScenarioMat ξ = Matrix.of fun i j ↦ ξ (finProdFinEquiv (i, j)) := by rfl
@[simp] theorem qmstScenarioMat_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m * m))) (i j : Fin m) :
    qmstScenarioMat ξ i j = ξ (finProdFinEquiv (i, j)) := by rfl
@[simp] theorem qmstScenarioMat_symm_apply {m : ℕ} (ζ : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin (m * m)) : qmstScenarioMat.symm ζ k =
      ζ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Scenario-vector form of `qmstObj` (`wdro.tex:413`) taking
`ξ ∈ EuclideanSpace ℝ (Fin (m * m))`. -/
def qmstScenarioObj {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m * m))) : ℝ := qmstObj x (qmstScenarioMat ξ)
theorem qmstScenarioObj_def {m : ℕ} :
    (qmstScenarioObj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m * m)) → ℝ) =
      fun x ξ ↦ qmstObj x (qmstScenarioMat ξ) := by rfl
@[simp] theorem qmstScenarioObj_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m * m))) :
    qmstScenarioObj x ξ = qmstObj x (qmstScenarioMat ξ) := by rfl

/-- `x ↦ qmstObj x ζ` is `C^n` for every order `n : WithTop ℕ∞` (in particular `C²` and `C^∞`,
`wdro.tex:421`). -/
theorem qmstObj_contDiff {m : ℕ} {n : WithTop ℕ∞} (ζ : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ n (fun x ↦ qmstObj x ζ) := by
  let L := (Matrix.toEuclideanLin ζ).toContinuousLinearMap
  rw [show (fun x ↦ qmstObj x ζ) = fun x ↦ ⟪x, L x⟫ from by ext x; rw [qmstObj_def]; rfl]
  exact contDiff_id.inner ℝ L.contDiff

private lemma inner_toEuclideanLin_eq_transpose {m : ℕ} (ζ : Matrix (Fin m) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    ⟪x, Matrix.toEuclideanLin ζ v⟫ = ⟪Matrix.toEuclideanLin ζᵀ x, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
    dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fréchet derivative of `x ↦ qmstObj x ζ` at `x` (`wdro.tex:421`). -/
theorem hasFDerivAt_qmstObj {m : ℕ} (ζ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y ↦ qmstObj y ζ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin (ζ + ζᵀ) x)) x := by
  let L := (Matrix.toEuclideanLin ζ).toContinuousLinearMap
  rw [show (fun y ↦ qmstObj y ζ) = fun y ↦ ⟪y, L y⟫ from by ext y; rw [qmstObj_def]; rfl]
  refine ((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).congr_fderiv (by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, map_add, LinearMap.add_apply,
      add_apply, InnerProductSpace.toDual_apply_apply]
    rw [show ⟪x, L v⟫ = ⟪Matrix.toEuclideanLin ζᵀ x, v⟫ from
      inner_toEuclideanLin_eq_transpose ζ x v, real_inner_comm (L x) v, add_comm]; rfl)

/-- Gradient characterization of `x ↦ qmstObj x ζ` (`wdro.tex:421`). -/
theorem hasGradientAt_qmstObj {m : ℕ} (ζ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y ↦ qmstObj y ζ) (Matrix.toEuclideanLin (ζ + ζᵀ) x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_qmstObj ζ x)

/-- Closed-form gradient `(ζ + ζᵀ) x` of the QMSTP objective (`wdro.tex:421`). -/
theorem gradient_qmstObj {m : ℕ} (ζ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y ↦ qmstObj y ζ) x = Matrix.toEuclideanLin (ζ + ζᵀ) x :=
  (hasGradientAt_qmstObj ζ x).gradient

/-- Continuity of `ζ ↦ gradient (fun y ↦ qmstObj y ζ) x` for any fixed `x`
(`wdro.tex:421-422`). -/
theorem continuous_gradient_qmstObj {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun ζ : Matrix (Fin m) (Fin m) ℝ ↦ gradient (fun y ↦ qmstObj y ζ) x) := by
  rw [show (fun ζ : Matrix (Fin m) (Fin m) ℝ ↦ gradient (fun y ↦ qmstObj y ζ) x) =
      fun ζ ↦ Matrix.toEuclideanLin (ζ + ζᵀ) x from funext (gradient_qmstObj · x)]
  exact ({ toFun := fun ζ ↦ Matrix.toEuclideanLin (ζ + ζᵀ) x
           map_add' := fun ζ₁ ζ₂ ↦ by
             rw [Matrix.transpose_add]; simp only [map_add, LinearMap.add_apply]; abel
           map_smul' := fun r ζ ↦ by
             rw [Matrix.transpose_smul, ← smul_add, map_smul, LinearMap.smul_apply,
               RingHom.id_apply] } :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).continuous_of_finiteDimensional

private lemma two_mul_qmstObj {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (ζ : Matrix (Fin m) (Fin m) ℝ) : 2 * qmstObj x ζ = qmstObj x (ζ + ζᵀ) := by
  have htr : qmstObj x ζᵀ = qmstObj x ζ := by
    rw [qmstObj_eq_sum, qmstObj_eq_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_apply]; ring
  rw [qmstObj_add, htr, two_mul]

/-- Convexity of `x ↦ qmstObj x ζ` whenever `ζ + ζᵀ` is positive semidefinite. -/
theorem convexOn_qmstObj_of_posSemidef {m : ℕ} {ζ : Matrix (Fin m) (Fin m) ℝ}
    (hζ : (ζ + ζᵀ).PosSemidef) : ConvexOn ℝ Set.univ (fun x ↦ qmstObj x ζ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let L := Matrix.toEuclideanLin (ζ + ζᵀ)
  have hsymm : ∀ u v, ⟪u, L v⟫ = ⟪v, L u⟫ := fun u v ↦ by
    rw [inner_toEuclideanLin_eq_transpose (ζ + ζᵀ) u v, real_inner_comm,
      show (ζ + ζᵀ)ᵀ = ζ + ζᵀ by simp [add_comm]]
  have hnonneg : ∀ z, 0 ≤ ⟪z, L z⟫ := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa only [L, star_trivial, Matrix.toLpLin_apply] using hζ.dotProduct_mulVec_nonneg z.ofLp
  have hq : ∀ z, 2 * qmstObj z ζ = ⟪z, L z⟫ := fun z ↦ by rw [two_mul_qmstObj z ζ, qmstObj_def]
  have hdiff : 2 * (a * qmstObj x ζ + b * qmstObj y ζ - qmstObj (a • x + b • y) ζ) =
      a * b * ⟪x - y, L (x - y)⟫ := by
    rw [show 2 * (a * qmstObj x ζ + b * qmstObj y ζ - qmstObj (a • x + b • y) ζ) =
        a * ⟪x, L x⟫ + b * ⟪y, L y⟫ - ⟪a • x + b • y, L (a • x + b • y)⟫ from by
      rw [← hq x, ← hq y, ← hq (a • x + b • y)]; ring]
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm y x]
    rw [show b = 1 - a by linarith]; ring
  simp only [smul_eq_mul]; linarith [hdiff, mul_nonneg (mul_nonneg ha hb) (hnonneg (x - y))]

/-- Counterexample (`wdro.tex:410-422`): entrywise nonnegativity `0 ≤ ζ i j` alone does not
imply convexity of `x ↦ qmstObj x ζ` (even on `[0, 1]^2` or `{x | ∀ i, 0 ≤ x i}`). -/
theorem qmstObj_not_convex_of_nonneg_entries :
    let ζ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    (∀ i j, 0 ≤ ζ i j) ∧
      ¬ ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
        (fun x ↦ qmstObj x ζ) ∧
      ¬ ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x i} (fun x ↦ qmstObj x ζ) ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ qmstObj x ζ) := by
  intro ζ
  let S01 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have hconv01 : Convex ℝ S01 :=
    fun _ hx _ hy _ _ ha hb hab i ↦ (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab
  have hnot01 : ¬ ConvexOn ℝ S01 (fun x ↦ qmstObj x ζ) := fun hconv ↦ by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 1 then 1 else 0
    have hval0 : qmstObj x₀ ζ = 0 := by simp [qmstObj_eq_sum, Fin.sum_univ_two, x₀, ζ]
    have hval1 : qmstObj x₁ ζ = 0 := by simp [qmstObj_eq_sum, Fin.sum_univ_two, x₁, ζ]
    have hmid : qmstObj ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁) ζ = 1 / 2 := by
      simp [qmstObj_eq_sum, Fin.sum_univ_two, x₀, x₁, ζ]; norm_num
    have hineq := hconv.2 (x := x₀) (y := x₁) (fun i ↦ by fin_cases i <;> simp [x₀])
      (fun i ↦ by fin_cases i <;> simp [x₁]) (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hineq; linarith
  refine ⟨fun i j ↦ by dsimp [ζ]; split_ifs <;> norm_num, hnot01,
    fun hconv ↦ hnot01 (hconv.subset (fun x hx i ↦ (hx i).1) hconv01),
    fun hconv ↦ hnot01 (hconv.subset (Set.subset_univ _) hconv01)⟩

/-- Counterexample on the tree polytope (`eq: ST polytope`, `wdro.tex:416-419`):
for the 3-vertex triangle graph `K_3` (`n = 3`, `m = 3` edges), `∀ i, x i ≤ 1` automatically
enforces `∑_{i ∈ E(S)} x i ≤ |S| - 1` for every nonempty `S ⊆ Fin 3`, so the tree polytope is
`{x : EuclideanSpace ℝ (Fin 3) | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin 3, x i = 2}`.
With entrywise nonnegative `ζ` (`ζ 1 2 = ζ 2 1 = 1`, `0` elsewhere), `t₁ = (1, 1, 0)` and
`t₂ = (1, 0, 1)` have value `0`, while their midpoint `(1, 1/2, 1/2)` has value `1/2 > 0`,
refuting convexity on `X_tree` (`wdro.tex:413, 421-422`). -/
theorem qmstObj_not_convex_on_treePolytope :
    let ζ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    (∀ i j, 0 ≤ ζ i j) ∧
      ¬ ConvexOn ℝ
        {x : EuclideanSpace ℝ (Fin 3) |
          (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin 3, x i = 2}
        (fun x ↦ qmstObj x ζ) := by
  intro ζ
  refine ⟨fun i j ↦ by dsimp [ζ]; split_ifs <;> norm_num, fun hconv ↦ ?_⟩
  let t₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let t₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  have ht₁ : t₁ ∈ {x : EuclideanSpace ℝ (Fin 3) |
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin 3, x i = 2} :=
    ⟨fun i ↦ by fin_cases i <;> simp [t₁], by norm_num [Fin.sum_univ_three, t₁]⟩
  have ht₂ : t₂ ∈ {x : EuclideanSpace ℝ (Fin 3) |
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin 3, x i = 2} :=
    ⟨fun i ↦ by fin_cases i <;> simp [t₂], by norm_num [Fin.sum_univ_three, t₂]⟩
  have hval₁ : qmstObj t₁ ζ = 0 := by simp [qmstObj_eq_sum, Fin.sum_univ_three, t₁, ζ]
  have hval₂ : qmstObj t₂ ζ = 0 := by simp [qmstObj_eq_sum, Fin.sum_univ_three, t₂, ζ]
  have hmid : qmstObj ((1 / 2 : ℝ) • t₁ + (1 / 2 : ℝ) • t₂) ζ = 1 / 2 := by
    simp [qmstObj_eq_sum, Fin.sum_univ_three, t₁, t₂, ζ]; norm_num
  have hineq := hconv.2 ht₁ ht₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq; linarith

/-- **Assumption 1 for QMSTP** (`wdro.tex:410-422`, `assump: f is sufficiently smooth` at
`wdro.tex:381-387`): whenever `(qmstScenarioMat ξ + (qmstScenarioMat ξ)ᵀ).PosSemidef` for all
`ξ ∈ Xi`, `qmstScenarioObj` satisfies `IsSmoothConvexObjective X Xi qmstScenarioObj`. -/
theorem isSmoothConvexObjective_qmst {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {Xi : Set (EuclideanSpace ℝ (Fin (m * m)))}
    (hXi : ∀ ξ ∈ Xi, (qmstScenarioMat ξ + (qmstScenarioMat ξ)ᵀ).PosSemidef) :
    IsSmoothConvexObjective X Xi qmstScenarioObj :=
  ⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _,
    fun ξ _ ↦ (qmstObj_contDiff (qmstScenarioMat ξ)).contDiffOn,
    fun ξ hξ ↦ convexOn_qmstObj_of_posSemidef (hXi ξ hξ),
    fun x _ ↦ ((continuous_gradient_qmstObj x).comp qmstScenarioMat.continuous).continuousOn⟩

end QuadraticMST

end Papers.arxiv_2607_11460

end

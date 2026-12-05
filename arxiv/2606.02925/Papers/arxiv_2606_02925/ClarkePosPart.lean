module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Basic.Real.Sign

/-!
# Clarke Generalized Jacobian of the Componentwise Positive Part and $C^1$ Penalty Term

Formalization of Section 4.1 (Generalized Active-Set Derivatives) and the $C^1$ regularity of the
squared positive-part penalty $\frac{1}{2\alpha}\|\phi(z)\|^2$ from Fischer, Gauger, and Kusch,
*One-Shot Optimization with Additional Inequality Constraints* (`arXiv:2606.02925`).

## Main declarations
- `posPartVec`, `posPartEuc`, `lipschitzWith_one_posPartEuc`: componentwise positive part
  $\phi(z) = \max(0, z)$ on $\mathbb{R}^r$ and its global $1$-Lipschitz continuity in the
  Euclidean norm.
- `IsAdmissibleDiag`, `mem_clarkeJacobian_posPartEuc_iff`: exact characterization of the Clarke
  generalized Jacobian $\partial \phi(z)$ as diagonal matrices $D = \mathrm{diag}(d_i)$ with
  $d_i = 0$ for $z_i < 0$, $d_i \in [0, 1]$ for $z_i = 0$, and $d_i = 1$ for $z_i > 0$.
- `posPartVec_eq_diagonal_mulVec`, `posPartEuc_eq_clarkeJacobian_apply`: piecewise-linear identity
  $\phi(z) = D(z)z$ for every admissible selection $D(z) \in \partial \phi(z)$, plus a sharpness
  witness showing $D(z)^2 = D(z)$ fails at $z = 0$ for $d = 1/2$.
- `halfNormSqPosPart`, `hasDerivAt_max_zero_sq`, `contDiff_one_max_zero_sq`,
  `hasFDerivAt_halfNormSqPosPart`, `contDiff_one_halfNormSqPosPart`,
  `fderiv_halfNormSqPosPart_apply`: $C^1$ smoothness and exact gradient of
  $z \mapsto \frac{1}{2\alpha}\|\phi(z)\|^2$.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2606_02925

/-! ### Componentwise Positive Part Mapping -/

/-- Componentwise positive part $\phi(z)_i = \max(0, z_i)$ on $\mathbb{R}^r$. -/
def posPartVec {r : ℕ} (z : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ max 0 (z i)

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {r : ℕ} (z : Fin r → ℝ) :
    posPartVec z = fun i ↦ max 0 (z i) := rfl

/-- Coordinate evaluation of `posPartVec`. -/
@[simp, grind =] theorem posPartVec_apply {r : ℕ} (z : Fin r → ℝ) (i : Fin r) :
    posPartVec z i = max 0 (z i) := rfl

/-- Componentwise positive part $\phi(z) = \max(0, z)$ on `EuclideanSpace ℝ (Fin r)`. -/
def posPartEuc (r : ℕ) (z : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (posPartVec z.ofLp)

/-- Definitional unfolding of `posPartEuc`. -/
theorem posPartEuc_def (r : ℕ) (z : EuclideanSpace ℝ (Fin r)) :
    posPartEuc r z = WithLp.toLp 2 (posPartVec z.ofLp) := rfl

/-- Coordinate evaluation of `posPartEuc`. -/
@[simp, grind =] theorem posPartEuc_apply (r : ℕ) (z : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    posPartEuc r z i = max 0 (z i) := rfl

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- Global $1$-Lipschitz continuity of `posPartEuc r` in the Euclidean norm. -/
theorem lipschitzWith_one_posPartEuc (r : ℕ) : LipschitzWith 1 (posPartEuc r) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq]
  exact sq_le_sq.2 (by
    rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
    exact abs_max_zero_sub_max_zero_le (z i) (w i))

/-! ### Exact Clarke Generalized Jacobian of `posPartEuc` -/

/-- Admissibility condition for diagonal entries $d \in \mathbb{R}^r$ of an element of
$\partial \phi(z)$: $d_i = 0$ if $z_i < 0$, $d_i \in [0, 1]$ if $z_i = 0$, and $d_i = 1$ if
$z_i > 0$. -/
def IsAdmissibleDiag {r : ℕ} (z d : Fin r → ℝ) : Prop :=
  ∀ i, (z i < 0 → d i = 0) ∧ (z i = 0 → d i ∈ Set.Icc 0 1) ∧ (0 < z i → d i = 1)

/-- Definitional unfolding of `IsAdmissibleDiag`. -/
theorem isAdmissibleDiag_def {r : ℕ} (z d : Fin r → ℝ) :
    IsAdmissibleDiag z d ↔
      ∀ i, (z i < 0 → d i = 0) ∧ (z i = 0 → d i ∈ Set.Icc 0 1) ∧ (0 < z i → d i = 1) :=
  Iff.rfl

/-- Componentwise equivalence for `IsAdmissibleDiag`. -/
theorem isAdmissibleDiag_iff {r : ℕ} (z d : Fin r → ℝ) :
    IsAdmissibleDiag z d ↔
      ∀ i, (z i < 0 → d i = 0) ∧ (z i = 0 → d i ∈ Set.Icc 0 1) ∧ (0 < z i → d i = 1) :=
  Iff.rfl

private def cornerDiagSet {r : ℕ} (z : Fin r → ℝ) : Set (Fin r → ℝ) :=
  {s | ∀ i, (z i < 0 → s i = 0) ∧ (z i = 0 → s i ∈ ({0, 1} : Set ℝ)) ∧ (0 < z i → s i = 1)}

private def admissibleDiagSet {r : ℕ} (z : Fin r → ℝ) : Set (Fin r → ℝ) :=
  {d | IsAdmissibleDiag z d}

private def diagonalLinearMap (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun := Matrix.diagonal
  map_add' _ _ := (Matrix.diagonal_add _ _).symm
  map_smul' c d := by ext i j; by_cases h : i = j <;> simp [h]

private lemma cornerDiagSet_finite {r : ℕ} (z : Fin r → ℝ) : (cornerDiagSet z).Finite := by
  have hsub : cornerDiagSet z ⊆ {s : Fin r → ℝ | ∀ i, s i ∈ ({0, 1} : Set ℝ)} := by
    intro s hs i
    rcases lt_trichotomy (z i) 0 with h | h | h
    · exact Or.inl ((hs i).1 h)
    · exact (hs i).2.1 h
    · exact Or.inr ((hs i).2.2 h)
  exact (Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset hsub

private lemma convex_admissibleDiagSet {r : ℕ} (z : Fin r → ℝ) :
    Convex ℝ (admissibleDiagSet z) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab i
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [(hd₁ i).1 h, (hd₂ i).1 h]
  · have h1 := (hd₁ i).2.1 h
    have h2 := (hd₂ i).2.1 h
    change a * d₁ i + b * d₂ i ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hd₁ i).2.2 h, (hd₂ i).2.2 h, mul_one]
    exact hab

private lemma convexHull_cornerDiagSet_eq {r : ℕ} (z : Fin r → ℝ) :
    convexHull ℝ (cornerDiagSet z) = admissibleDiagSet z := by
  refine subset_antisymm (convexHull_min ?_ (convex_admissibleDiagSet z)) ?_
  · intro s hs i
    refine ⟨(hs i).1, fun h ↦ ?_, (hs i).2.2⟩
    rcases (hs i).2.1 h with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [Set.mem_singleton_iff.1 h1]; exact ⟨zero_le_one, le_rfl⟩
  · suffices h : ∀ S : Finset (Fin r), ∀ d ∈ admissibleDiagSet z,
        (∀ i ∉ S, d i ∈ ({0, 1} : Set ℝ)) → d ∈ convexHull ℝ (cornerDiagSet z) from
      fun d hd ↦ h Finset.univ d hd (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd hc
      refine subset_convexHull ℝ (cornerDiagSet z) fun i ↦ ?_
      exact ⟨(hd i).1, fun _ ↦ hc i (Finset.notMem_empty i), (hd i).2.2⟩
    | @insert a S ha ih =>
      intro d hd hc
      by_cases hza : z a = 0
      · have hda : d a ∈ Set.Icc (0 : ℝ) 1 := (hd a).2.1 hza
        let d₀ : Fin r → ℝ := Function.update d a 0
        let d₁ : Fin r → ℝ := Function.update d a 1
        have hd₀_adm : d₀ ∈ admissibleDiagSet z := by
          intro i
          by_cases hi : i = a
          · subst hi
            simp [d₀, hza, zero_le_one]
          · simpa [d₀, hi] using hd i
        have hd₁_adm : d₁ ∈ admissibleDiagSet z := by
          intro i
          by_cases hi : i = a
          · subst hi
            simp [d₁, hza, zero_le_one]
          · simpa [d₁, hi] using hd i
        have hd₀_mem : d₀ ∈ convexHull ℝ (cornerDiagSet z) := ih d₀ hd₀_adm fun i hi ↦ by
          by_cases hia : i = a
          · subst hia; simp [d₀]
          · simpa [d₀, hia] using hc i (fun him ↦ hi (Finset.mem_of_mem_insert_of_ne him hia))
        have hd₁_mem : d₁ ∈ convexHull ℝ (cornerDiagSet z) := ih d₁ hd₁_adm fun i hi ↦ by
          by_cases hia : i = a
          · subst hia; simp [d₁]
          · simpa [d₁, hia] using hc i (fun him ↦ hi (Finset.mem_of_mem_insert_of_ne him hia))
        have hcomb : d = (1 - d a) • d₀ + d a • d₁ := by
          ext i
          by_cases hia : i = a
          · subst hia; simp [d₀, d₁]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d₀, d₁,
              Function.update_of_ne hia]
            ring
        rw [hcomb]
        exact (convex_convexHull ℝ (cornerDiagSet z)) hd₀_mem hd₁_mem
          (sub_nonneg.2 hda.2) hda.1 (by ring)
      · refine ih d hd fun i hi ↦ ?_
        by_cases hia : i = a
        · subst hia
          rcases lt_or_gt_of_ne hza with hlt | hgt
          · exact Or.inl ((hd i).1 hlt)
          · exact Or.inr ((hd i).2.2 hgt)
        · exact hc i (fun him ↦ hi (Finset.mem_of_mem_insert_of_ne him hia))

private lemma not_differentiableAt_max_zero : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max 0 t) 0 := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hinv, .of_forall fun k ↦ ne_of_gt (by positivity)⟩
  have h2 : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using hinv.neg, .of_forall fun k ↦ ne_of_lt (neg_lt_zero.2 (by positivity))⟩
  have hright := hslope.comp h1
  have hleft := hslope.comp h2
  have hr1 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹)⁻¹ •
      (max (0 : ℝ) (0 + ((k : ℝ) + 1)⁻¹) - max 0 0)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ by
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      rw [zero_add, max_eq_right hk.le, max_self, sub_zero, smul_eq_mul, inv_inv,
        mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hl0 : Tendsto (fun k : ℕ ↦ (-((k : ℝ) + 1)⁻¹)⁻¹ •
      (max (0 : ℝ) (0 + (-((k : ℝ) + 1)⁻¹)) - max 0 0)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ by
      have hk : (-((k : ℝ) + 1)⁻¹ : ℝ) ≤ 0 := neg_nonpos.2 (by positivity)
      simp [max_eq_left hk]
  exact one_ne_zero ((tendsto_nhds_unique hr1 hright).trans (tendsto_nhds_unique hleft hl0))

private lemma ne_zero_of_differentiableAt_posPartEuc {r : ℕ} {u : EuclideanSpace ℝ (Fin r)}
    (hu : DifferentiableAt ℝ (posPartEuc r) u) (i : Fin r) : u i ≠ 0 := by
  intro hui
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ u + t • EuclideanSpace.single i 1) 0 :=
    (differentiableAt_const u).add (differentiableAt_id.smul_const (EuclideanSpace.single i 1))
  have hu0 : DifferentiableAt ℝ (posPartEuc r) (u + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hu
  have hcomp : DifferentiableAt ℝ
      ((fun w ↦ (EuclideanSpace.proj i) (posPartEuc r w)) ∘
        (fun t : ℝ ↦ u + t • EuclideanSpace.single i 1)) 0 :=
    ((EuclideanSpace.proj i).differentiableAt.comp _ hu0).comp 0 hline
  have hfun : ((fun w ↦ (EuclideanSpace.proj i) (posPartEuc r w)) ∘
      (fun t : ℝ ↦ u + t • EuclideanSpace.single i 1)) = fun t : ℝ ↦ max 0 t := by
    ext t
    simp [EuclideanSpace.proj, posPartEuc_apply, hui]
  rw [hfun] at hcomp
  exact not_differentiableAt_max_zero hcomp

private lemma posPartEuc_eventuallyEq_diagonal {r : ℕ} {u : EuclideanSpace ℝ (Fin r)}
    (hu : ∀ i, u i ≠ 0) :
    posPartEuc r =ᶠ[𝓝 u]
      (VariationalAnalysis.euclideanCLMToMatrix r r).symm
        (Matrix.diagonal (fun i ↦ if 0 < u i then (1 : ℝ) else 0)) := by
  let U : Set (EuclideanSpace ℝ (Fin r)) :=
    ⋂ i : Fin r, {w | if 0 < u i then 0 < w i else w i < 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ by
    by_cases h : 0 < u i
    · simpa [h] using isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
    · simpa [h] using isOpen_lt (EuclideanSpace.proj i).continuous continuous_const
  have huU : u ∈ U := Set.mem_iInter.2 fun i ↦ by
    by_cases h : 0 < u i
    · simp [h]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hu i)]
  filter_upwards [hU_open.mem_nhds huU] with w hw
  apply WithLp.ofLp_injective 2
  ext i
  rw [VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply, Matrix.mulVec_diagonal]
  change max 0 (w i) = (if 0 < u i then (1 : ℝ) else 0) * w i
  have hwi := Set.mem_iInter.1 hw i
  by_cases h : 0 < u i
  · simp only [h, ↓reduceIte, one_mul] at hwi ⊢
    exact max_eq_right hwi.le
  · simp only [h, ↓reduceIte, zero_mul] at hwi ⊢
    exact max_eq_left hwi.le

private lemma differentiableAt_posPartEuc_iff {r : ℕ} {u : EuclideanSpace ℝ (Fin r)} :
    DifferentiableAt ℝ (posPartEuc r) u ↔ ∀ i, u i ≠ 0 := by
  refine ⟨ne_zero_of_differentiableAt_posPartEuc, fun hu ↦ ?_⟩
  exact ContinuousLinearMap.differentiableAt _ |>.congr_of_eventuallyEq
    (posPartEuc_eventuallyEq_diagonal hu)

private lemma euclideanCLMToMatrix_fderiv_posPartEuc {r : ℕ} {u : EuclideanSpace ℝ (Fin r)}
    (hu : ∀ i, u i ≠ 0) :
    VariationalAnalysis.euclideanCLMToMatrix r r (fderiv ℝ (posPartEuc r) u) =
      Matrix.diagonal (fun i ↦ if 0 < u i then 1 else 0) := by
  rw [(posPartEuc_eventuallyEq_diagonal hu).fderiv_eq, ContinuousLinearMap.fderiv]
  exact (VariationalAnalysis.euclideanCLMToMatrix r r).apply_symm_apply _

private lemma bouligand_matrixSet_posPartEuc {r : ℕ} (z : EuclideanSpace ℝ (Fin r)) :
    {A : Matrix (Fin r) (Fin r) ℝ | ∃ u : ℕ → EuclideanSpace ℝ (Fin r),
      Tendsto u atTop (𝓝 z) ∧ (∀ k, DifferentiableAt ℝ (posPartEuc r) (u k)) ∧
      Tendsto (fun k ↦ VariationalAnalysis.euclideanCLMToMatrix r r
        (fderiv ℝ (posPartEuc r) (u k))) atTop (𝓝 A)} =
      Matrix.diagonal '' cornerDiagSet z.ofLp := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨u, huz, hud, huf⟩
    let s : ℕ → Fin r → ℝ := fun k i ↦ if 0 < u k i then 1 else 0
    have hdiag (k : ℕ) : VariationalAnalysis.euclideanCLMToMatrix r r
        (fderiv ℝ (posPartEuc r) (u k)) = Matrix.diagonal (s k) :=
      euclideanCLMToMatrix_fderiv_posPartEuc (differentiableAt_posPartEuc_iff.1 (hud k))
    have hev : ∀ᶠ k in atTop, s k ∈ cornerDiagSet z.ofLp := by
      have hcoord : ∀ i : Fin r, ∀ᶠ k in atTop,
          (z i < 0 → s k i = 0) ∧ (z i = 0 → s k i ∈ ({0, 1} : Set ℝ)) ∧
          (0 < z i → s k i = 1) := by
        intro i
        have hui : Tendsto (fun k ↦ u k i) atTop (𝓝 (z i)) :=
          (EuclideanSpace.proj i).continuous.tendsto z |>.comp huz
        rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
        · filter_upwards [hui.eventually (Iio_mem_nhds hlt)] with k hk
          refine ⟨fun _ ↦ by simp [s, not_lt.2 hk.le], fun h ↦ absurd h hlt.ne,
            fun h ↦ absurd h hlt.asymm⟩
        · filter_upwards with k
          refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ?_, fun h ↦ absurd h (by linarith)⟩
          by_cases hk : 0 < u k i <;> simp [s, hk]
        · filter_upwards [hui.eventually (Ioi_mem_nhds hgt)] with k hk
          refine ⟨fun h ↦ absurd h hgt.asymm, fun h ↦ absurd h hgt.ne',
            fun _ ↦ by simp [s, hk]⟩
      exact eventually_all.2 hcoord
    have hclosed : IsClosed (Matrix.diagonal '' cornerDiagSet z.ofLp) :=
      ((cornerDiagSet_finite z.ofLp).image Matrix.diagonal).isClosed
    exact hclosed.mem_of_tendsto huf (hev.mono fun k hk ↦ ⟨s k, hk, (hdiag k).symm⟩)
  · rintro ⟨s, hs, rfl⟩
    let v : ℕ → Fin r → ℝ := fun k i ↦
      z i + if z i = 0 then (if s i = 1 then ((k : ℝ) + 1)⁻¹ else -((k : ℝ) + 1)⁻¹) else 0
    let u : ℕ → EuclideanSpace ℝ (Fin r) := fun k ↦ WithLp.toLp 2 (v k)
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hvz : Tendsto v atTop (𝓝 z.ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      by_cases hzi : z i = 0
      · by_cases hsi : s i = 1
        · simpa [v, hzi, hsi] using (tendsto_const_nhds (x := (0 : ℝ))).add hinv
        · simpa [v, hzi, hsi] using (tendsto_const_nhds (x := (0 : ℝ))).add hinv.neg
      · simp [v, hzi]
    have huz : Tendsto u atTop (𝓝 z) := by
      have hz_eq : WithLp.toLp 2 z.ofLp = z := WithLp.toLp_ofLp 2 z
      have ht := ((PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).tendsto z.ofLp).comp hvz
      simpa [u, Function.comp_def, hz_eq] using ht
    have hpos (k : ℕ) (i : Fin r) : (0 < u k i ↔ s i = 1) ∧ u k i ≠ 0 := by
      have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
      · have hs0 : s i = 0 := (hs i).1 hlt
        simp [u, v, hlt.ne, hlt.not_gt, hs0]
      · simp only [u, v, heq, ↓reduceIte, zero_add]
        rcases (hs i).2.1 heq with h0 | h1
        · have hne : (-((k : ℝ) + 1)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.2 hkpos.ne'
          have hn : ¬ (0 : ℝ) < -((k : ℝ) + 1)⁻¹ := not_lt.2 (neg_nonpos.2 hkpos.le)
          simp [h0, hne, hn]
        · have hs1 : s i = 1 := Set.mem_singleton_iff.1 h1
          simp [hs1, hkpos, hkpos.ne']
      · have hs1 : s i = 1 := (hs i).2.2 hgt
        simp [u, v, hgt.ne', hgt, hs1]
    refine ⟨u, huz, fun k ↦ differentiableAt_posPartEuc_iff.2 fun i ↦ (hpos k i).2, ?_⟩
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [euclideanCLMToMatrix_fderiv_posPartEuc (fun i ↦ (hpos k i).2)]
    congr 1
    ext i
    rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
    · simp [(hpos k i).1, (hs i).1 hlt]
    · rcases (hs i).2.1 heq with h0 | h1
      · have h0' : s i = 0 := h0
        simp [(hpos k i).1, h0']
      · have h1' : s i = 1 := Set.mem_singleton_iff.1 h1
        simp [(hpos k i).1, h1']
    · simp [(hpos k i).1, (hs i).2.2 hgt]

/-- Exact characterization of the Clarke generalized Jacobian
`VariationalAnalysis.clarkeJacobian (posPartEuc r) z` as admissible diagonal operators. -/
theorem mem_clarkeJacobian_posPartEuc_iff {r : ℕ} (z : EuclideanSpace ℝ (Fin r))
    (M : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    M ∈ VariationalAnalysis.clarkeJacobian (posPartEuc r) z ↔
      ∃ d : Fin r → ℝ, IsAdmissibleDiag z.ofLp d ∧
        VariationalAnalysis.euclideanCLMToMatrix r r M = Matrix.diagonal d := by
  have him : VariationalAnalysis.euclideanCLMToMatrix r r ''
      VariationalAnalysis.clarkeJacobian (posPartEuc r) z =
      Matrix.diagonal '' admissibleDiagSet z.ofLp := by
    rw [VariationalAnalysis.image_euclideanCLMToMatrix_clarkeJacobian,
      bouligand_matrixSet_posPartEuc]
    change convexHull ℝ (diagonalLinearMap r '' cornerDiagSet z.ofLp) =
      diagonalLinearMap r '' admissibleDiagSet z.ofLp
    rw [← (diagonalLinearMap r).image_convexHull, convexHull_cornerDiagSet_eq]
  have him_iff : VariationalAnalysis.euclideanCLMToMatrix r r M ∈
      VariationalAnalysis.euclideanCLMToMatrix r r ''
        VariationalAnalysis.clarkeJacobian (posPartEuc r) z ↔
      M ∈ VariationalAnalysis.clarkeJacobian (posPartEuc r) z :=
    (VariationalAnalysis.euclideanCLMToMatrix r r).injective.mem_set_image
  rw [← him_iff, him]
  constructor
  · rintro ⟨d, hd, hMd⟩
    exact ⟨d, hd, hMd.symm⟩
  · rintro ⟨d, hd, hMd⟩
    exact ⟨d, hd, hMd.symm⟩

/-! ### Piecewise-Linear Identity and Idempotence Sharpness -/

/-- Componentwise piecewise-linear identity $\phi(z) = D z$ for any admissible diagonal $D$. -/
theorem posPartVec_eq_diagonal_mulVec {r : ℕ} {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    posPartVec z = Matrix.diagonal d *ᵥ z := by
  ext i
  rw [posPartVec_apply, Matrix.mulVec_diagonal]
  rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
  · simp [max_eq_left hlt.le, (hd i).1 hlt]
  · simp [heq]
  · simp [max_eq_right hgt.le, (hd i).2.2 hgt]

/-- For every $z \in \mathbb{R}^r$ and every $M \in \partial \phi(z)$, $\phi(z) = M z$. -/
theorem posPartEuc_eq_clarkeJacobian_apply {r : ℕ} (z : EuclideanSpace ℝ (Fin r))
    {M : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hM : M ∈ VariationalAnalysis.clarkeJacobian (posPartEuc r) z) :
    posPartEuc r z = M z := by
  obtain ⟨d, hd, hMd⟩ := (mem_clarkeJacobian_posPartEuc_iff z M).1 hM
  apply WithLp.ofLp_injective 2
  have hM' : M = (VariationalAnalysis.euclideanCLMToMatrix r r).symm (Matrix.diagonal d) :=
    (VariationalAnalysis.euclideanCLMToMatrix r r).injective (by simp [hMd])
  rw [hM', VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply]
  exact posPartVec_eq_diagonal_mulVec hd

/-- Sharpness witness for idempotence: at $z = 0 \in \mathbb{R}^1$, the admissible Clarke
generalized Jacobian element $M = \frac{1}{2} I \in \partial \phi(0)$ satisfies
$D^2 \neq D$ for its diagonal matrix $D = \mathrm{diag}(1/2)$. -/
theorem clarkeJacobian_posPartEuc_sq_ne_self :
    let M : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (VariationalAnalysis.euclideanCLMToMatrix 1 1).symm
        (Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))
    let D := VariationalAnalysis.euclideanCLMToMatrix 1 1 M
    M ∈ VariationalAnalysis.clarkeJacobian (posPartEuc 1) 0 ∧ D * D ≠ D := by
  intro M D
  refine ⟨(mem_clarkeJacobian_posPartEuc_iff 0 M).2 ⟨fun _ ↦ 1 / 2, fun i ↦ ?_, by simp [M]⟩, ?_⟩
  · refine ⟨fun h ↦ absurd h (by simp), fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun h ↦ absurd h (by simp)⟩
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp only [D, M, LinearEquiv.apply_symm_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq] at h00
    norm_num at h00

/-! ### $C^1$ Regularity and Exact Gradient of $\frac{1}{2\alpha}\|\phi(z)\|^2$ -/

/-- The squared positive-part penalty term $\frac{1}{2\alpha}\|\phi(z)\|^2$. -/
noncomputable def halfNormSqPosPart {r : ℕ} (alpha : ℝ) (z : Fin r → ℝ) : ℝ :=
  (1 / (2 * alpha)) * (posPartVec z ⬝ᵥ posPartVec z)

/-- Definitional unfolding of `halfNormSqPosPart`. -/
theorem halfNormSqPosPart_def {r : ℕ} (alpha : ℝ) (z : Fin r → ℝ) :
    halfNormSqPosPart alpha z = (1 / (2 * alpha)) * (posPartVec z ⬝ᵥ posPartVec z) := rfl

/-- Exact scalar derivative $\frac{d}{dt}(\max(0, t))^2 = 2 \max(0, t)$ at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [max_eq_left hs.le]
    simpa [max_eq_left hlt.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      sub_zero, smul_eq_mul, mul_zero]
    refine squeeze_zero_norm (fun s ↦ ?_) (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
    change ‖s⁻¹ * (max 0 s) ^ 2‖ ≤ ‖s‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_sq]
    rcases le_total s 0 with hs | hs
    · simp [max_eq_left hs]
    · by_cases hs0 : s = 0
      · simp [hs0]
      · rw [max_eq_right hs, sq, ← mul_assoc, abs_of_pos (lt_of_le_of_ne hs (Ne.symm hs0)),
          inv_mul_cancel₀ hs0, one_mul]
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [max_eq_right hs.le]
    simpa [max_eq_right hgt.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq hev

/-- Continuous differentiability ($C^1$) of $t \mapsto (\max(0, t))^2$ on $\mathbb{R}$. -/
theorem contDiff_one_max_zero_sq : ContDiff ℝ 1 (fun t : ℝ ↦ (max 0 t) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_max_zero_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ (max 0 t) ^ 2) = fun t ↦ 2 * max 0 t :=
    funext fun t ↦ (hasDerivAt_max_zero_sq t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_const.max continuous_id)

/-- Exact Fréchet derivative of `halfNormSqPosPart alpha` for $\alpha \neq 0$. -/
theorem hasFDerivAt_halfNormSqPosPart {r : ℕ} {alpha : ℝ} (hα : alpha ≠ 0) (z : Fin r → ℝ) :
    HasFDerivAt (halfNormSqPosPart alpha)
      (∑ i : Fin r, (alpha⁻¹ * max 0 (z i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i) z := by
  have hfun : halfNormSqPosPart alpha =
      fun w : Fin r → ℝ ↦ (1 / (2 * alpha)) * ∑ i : Fin r, (max 0 (w i)) ^ 2 := by
    ext w
    simp [halfNormSqPosPart_def, dotProduct, sq]
  rw [hfun]
  have hterm (i : Fin r) : HasFDerivAt (fun w : Fin r → ℝ ↦ (max 0 (w i)) ^ 2)
      ((2 * max 0 (z i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i) z := by
    have hcomp := (hasDerivAt_max_zero_sq (z i)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).hasFDerivAt
    simpa [Function.comp_def] using hcomp
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hmul := hsum.const_mul (1 / (2 * alpha))
  have heq : (∑ i : Fin r, (alpha⁻¹ * max 0 (z i)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i) =
      (1 / (2 * alpha)) • ∑ i : Fin r, (2 * max 0 (z i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    field_simp [hα]
  rw [heq]
  simpa [Finset.sum_apply] using hmul

/-- Continuous differentiability ($C^1$) of `halfNormSqPosPart alpha` on $\mathbb{R}^r$. -/
theorem contDiff_one_halfNormSqPosPart (r : ℕ) (alpha : ℝ) :
    ContDiff ℝ 1 (halfNormSqPosPart (r := r) alpha) := by
  have hfun : halfNormSqPosPart (r := r) alpha =
      fun w : Fin r → ℝ ↦ (1 / (2 * alpha)) * ∑ i : Fin r, (max 0 (w i)) ^ 2 := by
    ext w
    simp [halfNormSqPosPart_def, dotProduct, sq]
  rw [hfun]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    contDiff_one_max_zero_sq.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).contDiff)

/-- Exact directional evaluation of `fderiv ℝ (halfNormSqPosPart alpha) z` for $\alpha \neq 0$:
$\nabla_z \bigl(\frac{1}{2\alpha}\|\phi(z)\|^2\bigr) \cdot v = (\alpha^{-1} \phi(z)) \cdot v$. -/
theorem fderiv_halfNormSqPosPart_apply {r : ℕ} {alpha : ℝ} (hα : alpha ≠ 0)
    (z v : Fin r → ℝ) :
    fderiv ℝ (halfNormSqPosPart alpha) z v = (alpha⁻¹ • posPartVec z) ⬝ᵥ v := by
  rw [(hasFDerivAt_halfNormSqPosPart hα z).fderiv]
  simp [dotProduct, smul_eq_mul, mul_assoc]

end Papers.arxiv_2606_02925

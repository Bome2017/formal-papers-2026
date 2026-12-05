module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2603_17785.DualCertificates

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# ReLU Infinite-Width Network Operator, Dual Regions, and Sparse Characterization

Formalizes Sections 3.0–3.2 of *A Dual Certificate Approach to Sparsity in Infinite-Width Shallow
Neural Networks* (`arXiv:2603.17785`): the ReLU forward operator `K : M(𝕊^{d-1}) → ℝⁿ` and its
pre-adjoint `K_* : ℝⁿ → C(𝕊^{d-1})` (`lem:predual`), uniform convergence of noiseless dual
certificates (`prop:convdual`), hyperplane dual regions `R_π` and higher-codimension strata
`R_π^{J^k}` (`def:dualregion`, `def:hig_cod_reg`), piecewise linearity of dual certificates
(`lem:dualinregion`), unique critical points on strata (`unique_c.p.`, `unique_c.p.soft`), and the
sparse Dirac characterization of hard and soft minimizers (repaired `cor:exactreconstruction`).

## Main declarations

- **ReLU network operator and pre-adjoint**: `reluFeature`, `reluNetOp`, `reluNetPreAdjoint`,
  `isWeakStarToStrongContinuous_reluNetOp`, `isPreAdjoint_reluNetOp`,
  `tendsto_reluNetPreAdjoint_dualSoftMaximizer`.
- **Dual regions and higher-codimension strata**: `hyperplane`, `openHalfSpace`, `dualRegion`,
  `stratumSubspace`, `dualStratum`, `activeSet`, `signPattern`, `nonemptyDualRegions`,
  `nonemptyDualStrata`.
- **Gated vectors and critical-point uniqueness**: `gatedVector`, `projGatedVector`,
  `reluNetPreAdjoint_eq_sum_on_dualRegion`, `unique_extreme_in_dualStratum`,
  `unique_critical_point_hard`, `unique_critical_point_soft`.
- **Sparse minimizer representation**: `extremeSet`, `finite_extremeSet_of_mem_dualFeasibleSet`,
  `hard_minimizer_sparse_repr`, `soft_minimizer_sparse_repr`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Sections 3.0–3.2).

- Lemma `lem:predual` — `isWeakStarToStrongContinuous_reluNetOp`, `isPreAdjoint_reluNetOp`.
- Proposition `prop:convdual` — `tendsto_reluNetPreAdjoint_dualSoftMaximizer`.
- Definitions `def:dualregion`, `def:hig_cod_reg` — `dualRegion`, `stratumSubspace`, `dualStratum`.
- Lemma `lem:dualinregion` — `reluNetPreAdjoint_eq_sum_on_dualRegion`,
  `reluNetPreAdjoint_eq_inner_projGatedVector`.
- Lemmas `unique_c.p.`, `unique_c.p.soft` — `unique_critical_point_hard`,
  `unique_critical_point_soft`.
- Theorem `cor:exactreconstruction` (repaired with orthogonal projection `P_{L^{J^k}}`) —
  `hard_minimizer_sparse_repr`, `soft_minimizer_sparse_repr`.

## Formalization Notes

In Theorem `cor:exactreconstruction` (`main.tex`, lines 1117 and 1122), the formula for the atom
locations omits the orthogonal projection `P_{L^{J^k}}` onto `L^{J^k}` present in Lemmas
`unique_c.p.` and `unique_c.p.soft`. The statements `hard_minimizer_sparse_repr` and
`soft_minimizer_sparse_repr` formalize the projected version `projGatedVector`; an explicit
counterexample to the unprojected formula is formalized in `Uniqueness.lean` and documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section ReLUOperator

variable {d n : ℕ}

/-- Continuous ReLU ridge feature `w ↦ ReLU(⟨w, x⟩)` on the unit sphere `𝕊^{d-1}`. -/
def reluFeature (x : EuclideanSpace ℝ (Fin d)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) where
  toFun w := Real.relu ⟪w.1, x⟫
  continuous_toFun := Real.continuous_relu.comp (continuous_subtype_val.inner continuous_const)

@[simp]
theorem reluFeature_apply (x : EuclideanSpace ℝ (Fin d))
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    reluFeature x w = Real.relu ⟪w.1, x⟫ := by
  rw [reluFeature]; rfl

/-- The forward operator `K : M(𝕊^{d-1}) → ℝⁿ` of an infinite-width shallow ReLU network evaluated
at data points `x : Fin n → ℝᵈ`: `(K μ)_j = ∫_{𝕊^{d-1}} ReLU(⟨w, x^j⟩) dμ(w)`. -/
def reluNetOp (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun μ := WithLp.toLp 2 fun j ↦ μ.toContinuousMapDual (reluFeature (x j))
  map_add' μ ν := by
    ext j
    change (μ + ν).toContinuousMapDual (reluFeature (x j)) =
      μ.toContinuousMapDual (reluFeature (x j)) + ν.toContinuousMapDual (reluFeature (x j))
    rw [← LinearIsometry.coe_toLinearMap, map_add, LinearIsometry.coe_toLinearMap]
    rfl
  map_smul' c μ := by
    ext j
    change (c • μ).toContinuousMapDual (reluFeature (x j)) =
      c * μ.toContinuousMapDual (reluFeature (x j))
    rw [← LinearIsometry.coe_toLinearMap, map_smul, LinearIsometry.coe_toLinearMap]
    rfl

@[simp]
theorem reluNetOp_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (j : Fin n) :
    (reluNetOp x μ).ofLp j = μ.toContinuousMapDual (reluFeature (x j)) := by
  rw [reluNetOp]; rfl

/-- Evaluating `reluNetOp x` on a Dirac point mass `δ_w` gives `j ↦ ReLU(⟨w, x^j⟩)`. -/
theorem reluNetOp_dirac_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin n) :
    (reluNetOp x (RadonSignedMeasure.dirac w)).ofLp j = Real.relu ⟪w.1, x j⟫ := by
  rw [reluNetOp_apply, RadonSignedMeasure.toContinuousMapDual_dirac, reluFeature_apply]

/-- The pre-adjoint operator `K_* : ℝⁿ → C(𝕊^{d-1})` given by
`(K_* p)(w) = ∑_{j=1}^n p_j ReLU(⟨w, x^j⟩)` (`eq:predual`). -/
def reluNetPreAdjoint (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) where
  toFun p := ∑ j : Fin n, p.ofLp j • reluFeature (x j)
  map_add' p q := by
    ext w; simp [Finset.sum_add_distrib, add_mul]
  map_smul' c p := by
    ext w; simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem reluNetPreAdjoint_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin n)) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    reluNetPreAdjoint x p w = ∑ j : Fin n, p.ofLp j * Real.relu ⟪w.1, x j⟫ := by
  rw [reluNetPreAdjoint]
  simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]

/-- **Lemma `lem:predual` (part 1)**: the ReLU forward operator `K : M(𝕊^{d-1}) → ℝⁿ` is
weak*-to-strong continuous. -/
theorem isWeakStarToStrongContinuous_reluNetOp (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsWeakStarToStrongContinuous (reluNetOp x) := by
  rw [isWeakStarToStrongContinuous_def]
  have hEq : (fun φ : WeakDual ℝ C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) ↦
      reluNetOp x (signedRieszMarkovEquiv φ.toStrongDual)) =
      (WithLp.equiv 2 (Fin n → ℝ)).symm ∘ fun φ j ↦ φ (reluFeature (x j)) := by
    funext φ; ext j
    change (signedRieszMarkovEquiv φ.toStrongDual).toContinuousMapDual (reluFeature (x j)) =
      φ (reluFeature (x j))
    have hinv : (signedRieszMarkovEquiv φ.toStrongDual).toContinuousMapDual = φ.toStrongDual :=
      signedRieszMarkovEquiv.symm_apply_apply φ.toStrongDual
    rw [hinv]; rfl
  rw [hEq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp ?_
  exact continuous_pi fun j ↦ WeakDual.eval_continuous (reluFeature (x j))

/-- **Lemma `lem:predual` (part 2)**: `reluNetPreAdjoint x` is the pre-adjoint of `reluNetOp x`,
i.e., `⟨K μ, p⟩ = ∫_{𝕊^{d-1}} (K_* p) dμ`. -/
theorem isPreAdjoint_reluNetOp (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsPreAdjoint (reluNetOp x) (reluNetPreAdjoint x) := by
  rw [isPreAdjoint_def]
  intro μ p
  rw [PiLp.inner_apply, reluNetPreAdjoint]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reluNetOp_apply, RCLike.inner_apply, conj_trivial]

/-- Uniform bound `‖K_* p‖_∞ ≤ ∑_j ‖x^j‖ |p_j|`. -/
theorem norm_reluNetPreAdjoint_le_sum (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖reluNetPreAdjoint x p‖ ≤ ∑ j : Fin n, ‖x j‖ * |p.ofLp j| := by
  rw [ContinuousMap.norm_le _ (Finset.sum_nonneg fun j _ ↦ by positivity)]
  intro w
  rw [Real.norm_eq_abs, reluNetPreAdjoint_apply]
  calc |∑ j : Fin n, p.ofLp j * Real.relu ⟪w.1, x j⟫|
    _ ≤ ∑ j : Fin n, |p.ofLp j * Real.relu ⟪w.1, x j⟫| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |p.ofLp j| * Real.relu ⟪w.1, x j⟫ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Real.relu_nonneg _)]
    _ ≤ ∑ j : Fin n, ‖x j‖ * |p.ofLp j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hw : ‖w.1‖ = 1 := by simp
        have hrelu : Real.relu ⟪w.1, x j⟫ ≤ ‖x j‖ := by
          calc Real.relu ⟪w.1, x j⟫
            _ ≤ |⟪w.1, x j⟫| := Real.relu_le_abs _
            _ ≤ ‖w.1‖ * ‖x j‖ := abs_real_inner_le_norm _ _
            _ = ‖x j‖ := by rw [hw, one_mul]
        rw [mul_comm ‖x j‖]
        exact mul_le_mul_of_nonneg_left hrelu (abs_nonneg _)

/-- Operator-norm bound `‖K_* p‖_∞ ≤ (∑_j ‖x^j‖) ‖p‖`. -/
theorem norm_reluNetPreAdjoint_le (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖reluNetPreAdjoint x p‖ ≤ (∑ j : Fin n, ‖x j‖) * ‖p‖ := by
  calc ‖reluNetPreAdjoint x p‖
    _ ≤ ∑ j : Fin n, ‖x j‖ * |p.ofLp j| := norm_reluNetPreAdjoint_le_sum x p
    _ ≤ ∑ j : Fin n, ‖x j‖ * ‖p‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p j
    _ = (∑ j : Fin n, ‖x j‖) * ‖p‖ := (Finset.sum_mul _ _ _).symm

/-- Continuity of `p ↦ K_* p` from `ℝⁿ` into `C(𝕊^{d-1}, ℝ)`. -/
theorem continuous_reluNetPreAdjoint (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (reluNetPreAdjoint x) :=
  AddMonoidHomClass.continuous_of_bound (reluNetPreAdjoint x) (∑ j : Fin n, ‖x j‖)
    (norm_reluNetPreAdjoint_le x)

/-- **Proposition `prop:convdual` (Convergence of the dual certificates)**:
if `p₀` is the minimal-norm solution to `D_0(y₀)` and `p_{λ,0}` is the unique solution to
`D_λ(y₀)`, then `‖η_{λ,0} - η_0‖_∞ → 0` as `λ → 0⁺`. -/
theorem tendsto_reluNetPreAdjoint_dualSoftMaximizer (x : Fin n → EuclideanSpace ℝ (Fin d))
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsMinimalNormDualSolution (reluNetPreAdjoint x) y₀ p₀) :
    Tendsto (fun lam ↦ ‖reluNetPreAdjoint x
        (dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam y₀) - reluNetPreAdjoint x p₀‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hp_lim := tendsto_dualSoftMaximizer_minimalNorm (isPreAdjoint_reluNetOp x) hp₀
  have hη_lim : Tendsto (fun lam ↦ reluNetPreAdjoint x
      (dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam y₀))
      (𝓝[>] 0) (𝓝 (reluNetPreAdjoint x p₀)) :=
    (continuous_reluNetPreAdjoint x).continuousAt.tendsto.comp hp_lim
  simpa using (hη_lim.sub_const (reluNetPreAdjoint x p₀)).norm

end ReLUOperator

section DualRegions

variable {d n : ℕ}

/-- Separating hyperplane `H_i = {w ∈ ℝᵈ | ⟨w, x^i⟩ = 0}`. -/
def hyperplane (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ⟪w, x⟫ = 0}

theorem hyperplane_def (x : EuclideanSpace ℝ (Fin d)) :
    hyperplane x = {w | ⟪w, x⟫ = 0} := by
  rw [hyperplane]

@[simp]
theorem mem_hyperplane_iff {x w : EuclideanSpace ℝ (Fin d)} :
    w ∈ hyperplane x ↔ ⟪w, x⟫ = 0 := by
  rw [hyperplane]; rfl

/-- Open half-space `A_i^{1} = {w | ⟨w, x^i⟩ > 0}` (for `true`) and
`A_i^{0} = {w | ⟨w, x^i⟩ < 0}` (for `false`). -/
def openHalfSpace (x : EuclideanSpace ℝ (Fin d)) (b : Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  if b then {w | 0 < ⟪w, x⟫} else {w | ⟪w, x⟫ < 0}

theorem openHalfSpace_def (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    openHalfSpace x b = if b then {w | 0 < ⟪w, x⟫} else {w | ⟪w, x⟫ < 0} := by
  rw [openHalfSpace]

theorem isOpen_openHalfSpace (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    IsOpen (openHalfSpace x b) := by
  rw [openHalfSpace_def]
  cases b
  · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
  · exact isOpen_lt continuous_const (continuous_id.inner continuous_const)

/-- **Definition `def:dualregion` (Dual region)**: `R_π = ⋂_{i=1}^n A_i^{π_i}`. -/
def dualRegion (x : Fin n → EuclideanSpace ℝ (Fin d)) (π : Fin n → Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i : Fin n, openHalfSpace (x i) (π i)

theorem dualRegion_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (π : Fin n → Bool) :
    dualRegion x π = ⋂ i : Fin n, openHalfSpace (x i) (π i) := by
  rw [dualRegion]

theorem isOpen_dualRegion (x : Fin n → EuclideanSpace ℝ (Fin d)) (π : Fin n → Bool) :
    IsOpen (dualRegion x π) := by
  rw [dualRegion_def]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_openHalfSpace (x i) (π i)

/-- Ambient linear subspace `L^{J} = ⋂_{z ∈ I \ J} H_z` of a higher-codimension stratum. -/
def stratumSubspace (x : Fin n → EuclideanSpace ℝ (Fin d)) (J : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {w | ∀ i ∉ J, ⟪w, x i⟫ = 0}
  zero_mem' := by intro i _; simp
  add_mem' {u v} hu hv := by intro i hi; rw [inner_add_left, hu i hi, hv i hi, add_zero]
  smul_mem' c {u} hu := by intro i hi; rw [inner_smul_left, hu i hi, mul_zero]

@[simp]
theorem mem_stratumSubspace_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {J : Finset (Fin n)}
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ stratumSubspace x J ↔ ∀ i ∉ J, ⟪w, x i⟫ = 0 := by
  rw [stratumSubspace]; rfl

theorem stratumSubspace_univ (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    stratumSubspace x Finset.univ = ⊤ := by
  ext w; simp

/-- **Definition `def:hig_cod_reg` (Higher-codimension dual region / `J`-stratum)**:
`R_π^J = (⋂_{j ∈ J} A_j^{π_j}) ∩ L^J`. -/
def dualStratum (x : Fin n → EuclideanSpace ℝ (Fin d)) (J : Finset (Fin n)) (π : Fin n → Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (⋂ i ∈ J, openHalfSpace (x i) (π i)) ∩ (stratumSubspace x J : Set (EuclideanSpace ℝ (Fin d)))

theorem dualStratum_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (J : Finset (Fin n))
    (π : Fin n → Bool) :
    dualStratum x J π =
      (⋂ i ∈ J, openHalfSpace (x i) (π i)) ∩
        (stratumSubspace x J : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [dualStratum]

/-- Convention `R_π^I = R_π`. -/
theorem dualStratum_univ (x : Fin n → EuclideanSpace ℝ (Fin d)) (π : Fin n → Bool) :
    dualStratum x Finset.univ π = dualRegion x π := by
  ext w; simp [dualStratum_def, dualRegion_def]

theorem dualStratum_subset_stratumSubspace (x : Fin n → EuclideanSpace ℝ (Fin d))
    (J : Finset (Fin n)) (π : Fin n → Bool) :
    dualStratum x J π ⊆ (stratumSubspace x J : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [dualStratum_def]; exact Set.inter_subset_right

/-- Positive scaling invariance of `R_π^J`. -/
theorem smul_mem_dualStratum {x : Fin n → EuclideanSpace ℝ (Fin d)} {J : Finset (Fin n)}
    {π : Fin n → Bool} {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ dualStratum x J π)
    {c : ℝ} (hc : 0 < c) :
    c • w ∈ dualStratum x J π := by
  rw [dualStratum_def] at hw ⊢
  refine ⟨Set.mem_iInter₂.mpr fun i hi ↦ ?_, (stratumSubspace x J).smul_mem c hw.2⟩
  have hwi := Set.mem_iInter₂.mp hw.1 i hi
  rw [openHalfSpace_def] at hwi ⊢
  cases hπ : π i
  · simp only [hπ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hwi ⊢
    rw [inner_smul_left]; exact mul_neg_of_pos_of_neg hc hwi
  · simp only [hπ, ↓reduceIte, Set.mem_ofPred_eq] at hwi ⊢
    rw [inner_smul_left]; exact mul_pos hc hwi

/-- The open ambient set `U = ⋂_{i ∈ J} A_i^{π_i}` cutting out `R_π^J = U ∩ L^J`. -/
theorem exists_isOpen_dualStratum (x : Fin n → EuclideanSpace ℝ (Fin d))
    (J : Finset (Fin n)) (π : Fin n → Bool) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
      dualStratum x J π = U ∩ (stratumSubspace x J : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨⋂ i ∈ J, openHalfSpace (x i) (π i), ?_, dualStratum_def x J π⟩
  exact J.finite_toSet.isOpen_biInter fun i _ ↦ isOpen_openHalfSpace (x i) (π i)

/-- Every point `w` in the closure of `R_π^J` lies in `L^J` and satisfies the non-strict sign
inequalities for all `i ∈ J`. -/
theorem mem_closure_dualStratum_bounds {x : Fin n → EuclideanSpace ℝ (Fin d)} {J : Finset (Fin n)}
    {π : Fin n → Bool} {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ closure (dualStratum x J π)) :
    w ∈ stratumSubspace x J ∧
      ∀ i ∈ J, (π i = true → 0 ≤ ⟪w, x i⟫) ∧ (π i = false → ⟪w, x i⟫ ≤ 0) := by
  have hsub_closed : IsClosed (stratumSubspace x J : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hwL : w ∈ stratumSubspace x J :=
    closure_minimal (dualStratum_subset_stratumSubspace x J π) hsub_closed hw
  refine ⟨hwL, fun i hi ↦ ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩⟩
  · have hS : dualStratum x J π ⊆ {u | 0 ≤ ⟪u, x i⟫} := by
      intro u hu
      have hui := Set.mem_iInter₂.mp ((dualStratum_def x J π ▸ hu).1) i hi
      simp only [openHalfSpace_def, ht, ↓reduceIte, Set.mem_ofPred_eq] at hui
      exact le_of_lt hui
    exact closure_minimal hS
      (isClosed_le continuous_const (continuous_id.inner continuous_const)) hw
  · have hS : dualStratum x J π ⊆ {u | ⟪u, x i⟫ ≤ 0} := by
      intro u hu
      have hui := Set.mem_iInter₂.mp ((dualStratum_def x J π ▸ hu).1) i hi
      simp only [openHalfSpace_def, hf, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hui
      exact le_of_lt hui
    exact closure_minimal hS
      (isClosed_le (continuous_id.inner continuous_const) continuous_const) hw

/-- The set `J(w) = {i | ⟨w, x^i⟩ ≠ 0}` of non-vanishing indices for `w`. -/
def activeSet (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ⟪w, x i⟫ ≠ 0

theorem activeSet_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    activeSet x w = Finset.univ.filter fun i ↦ ⟪w, x i⟫ ≠ 0 := by
  rw [activeSet]

/-- The binary sign pattern `π(w)_i = 1_{⟨w, x^i⟩ > 0}`. -/
def signPattern (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    Fin n → Bool :=
  fun i ↦ decide (0 < ⟪w, x i⟫)

theorem signPattern_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    signPattern x w = fun i ↦ decide (0 < ⟪w, x i⟫) := by
  funext i; rw [signPattern]

/-- Every vector `w ∈ ℝᵈ` belongs to the stratum `R_{π(w)}^{J(w)}`. -/
theorem mem_dualStratum_activeSet (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ dualStratum x (activeSet x w) (signPattern x w) := by
  rw [dualStratum_def]
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_iInter, activeSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      openHalfSpace_def, signPattern_def]
    intro i hne
    by_cases hpos : 0 < ⟪w, x i⟫
    · simp [hpos]
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      exact lt_of_le_of_ne (not_lt.mp hpos) hne
  · rw [SetLike.mem_coe, mem_stratumSubspace_iff]
    intro i hi
    simp only [activeSet_def, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi

/-- Set `Θ` of binary sign patterns with nonempty open dual region `R_π`. -/
def nonemptyDualRegions (x : Fin n → EuclideanSpace ℝ (Fin d)) : Set (Fin n → Bool) :=
  {π | (dualRegion x π).Nonempty}

theorem nonemptyDualRegions_def (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    nonemptyDualRegions x = {π | (dualRegion x π).Nonempty} := by
  rw [nonemptyDualRegions]

@[simp]
theorem mem_nonemptyDualRegions_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {π : Fin n → Bool} :
    π ∈ nonemptyDualRegions x ↔ (dualRegion x π).Nonempty := by
  rw [nonemptyDualRegions]; rfl

/-- Set `Θ^J` of binary sign patterns with nonempty `J`-stratum `R_π^J`. -/
def nonemptyDualStrata (x : Fin n → EuclideanSpace ℝ (Fin d)) (J : Finset (Fin n)) :
    Set (Fin n → Bool) :=
  {π | (dualStratum x J π).Nonempty}

theorem nonemptyDualStrata_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (J : Finset (Fin n)) :
    nonemptyDualStrata x J = {π | (dualStratum x J π).Nonempty} := by
  rw [nonemptyDualStrata]

@[simp]
theorem mem_nonemptyDualStrata_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {J : Finset (Fin n)}
    {π : Fin n → Bool} :
    π ∈ nonemptyDualStrata x J ↔ (dualStratum x J π).Nonempty := by
  rw [nonemptyDualStrata]; rfl

end DualRegions

section CriticalPointsAndSparsity

variable {d n : ℕ}

/-- Gated gradient vector `z(p; J, π) = ∑_{i ∈ J} p_i π_i x^i` (`eq:gated_vector_1`). -/
def gatedVector (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (π : Fin n → Bool) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ J, if π i then p.ofLp i • x i else 0

theorem gatedVector_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (π : Fin n → Bool) :
    gatedVector x p J π = ∑ i ∈ J, if π i then p.ofLp i • x i else 0 := by
  rw [gatedVector]

/-- Orthogonally projected gated vector `tilde z(p; J, π) = P_{L^J}(z(p; J, π))`. -/
def projGatedVector (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (π : Fin n → Bool) : EuclideanSpace ℝ (Fin d) :=
  (stratumSubspace x J).starProjection (gatedVector x p J π)

theorem projGatedVector_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (π : Fin n → Bool) :
    projGatedVector x p J π = (stratumSubspace x J).starProjection (gatedVector x p J π) := by
  rw [projGatedVector]

/-- On codimension-0 regions (`J = I`), `L^I = ℝᵈ` so `tilde z = z`. -/
theorem projGatedVector_univ (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin n)) (π : Fin n → Bool) :
    projGatedVector x p Finset.univ π = gatedVector x p Finset.univ π := by
  rw [projGatedVector_def, Submodule.starProjection_eq_self_iff]
  simp

/-- Continuous linear dependence of `projGatedVector` on the dual vector `p`. -/
theorem continuous_projGatedVector (x : Fin n → EuclideanSpace ℝ (Fin d))
    (J : Finset (Fin n)) (π : Fin n → Bool) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ projGatedVector x p J π := by
  have hg : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ gatedVector x p J π := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin n) ↦ gatedVector x p J π) =
        fun p ↦ ∑ i ∈ J, if π i then p.ofLp i • x i else 0 := funext fun _ ↦ gatedVector_def ..
    rw [hfun]
    clear hfun
    induction J using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s has ih =>
      simp only [Finset.sum_cons]
      refine Continuous.add ?_ ih
      cases π a
      · exact continuous_const
      · exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).smul continuous_const
  have hp : (fun p : EuclideanSpace ℝ (Fin n) ↦ projGatedVector x p J π) =
      (stratumSubspace x J).starProjection ∘ (fun p ↦ gatedVector x p J π) :=
    funext fun _ ↦ projGatedVector_def ..
  rw [hp]
  exact ((stratumSubspace x J).starProjection.continuous).comp hg

/-- On the closure of any stratum `R_π^J`, `K_* p(w) = ⟨z(p; J, π), w⟩ = ⟨tilde z(p; J, π), w⟩`. -/
theorem reluNetPreAdjoint_eq_inner_gatedVector {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {J : Finset (Fin n)} {π : Fin n → Bool} (p : EuclideanSpace ℝ (Fin n))
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw : w.1 ∈ closure (dualStratum x J π)) :
    reluNetPreAdjoint x p w = ⟪gatedVector x p J π, w.1⟫ := by
  obtain ⟨hwL, hwJ⟩ := mem_closure_dualStratum_bounds hw
  rw [reluNetPreAdjoint_apply, gatedVector_def, sum_inner]
  rw [← Finset.sum_subset (Finset.subset_univ J)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    cases hπ : π i
    · simp only [Bool.false_eq_true, ↓reduceIte, inner_zero_left]
      rw [Real.relu_of_nonpos ((hwJ i hi).2 hπ), mul_zero]
    · simp only [↓reduceIte, inner_smul_left, RCLike.conj_to_real]
      rw [Real.relu_of_nonneg ((hwJ i hi).1 hπ), real_inner_comm]
  · intro i _ hi
    rw [mem_stratumSubspace_iff] at hwL
    rw [hwL i hi, Real.relu_zero, mul_zero]

/-- On `closure R_π^J ∩ 𝕊^{d-1}`, `K_* p(w) = ⟨tilde z(p; J, π), w⟩`. -/
theorem reluNetPreAdjoint_eq_inner_projGatedVector {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {J : Finset (Fin n)} {π : Fin n → Bool} (p : EuclideanSpace ℝ (Fin n))
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw : w.1 ∈ closure (dualStratum x J π)) :
    reluNetPreAdjoint x p w = ⟪projGatedVector x p J π, w.1⟫ := by
  have hwL : w.1 ∈ stratumSubspace x J := (mem_closure_dualStratum_bounds hw).1
  rw [reluNetPreAdjoint_eq_inner_gatedVector p hw, projGatedVector_def,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hwL]

/-- **Lemma `lem:dualinregion`**: on any dual region `R_π`, every dual certificate satisfies
`η(w) = ∑_{i=1}^n p_i π_i ⟨w, x^i⟩`. -/
theorem reluNetPreAdjoint_eq_sum_on_dualRegion {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {π : Fin n → Bool} (p : EuclideanSpace ℝ (Fin n))
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hw : w.1 ∈ dualRegion x π) :
    reluNetPreAdjoint x p w =
      ∑ i : Fin n, p.ofLp i * (if π i then (1 : ℝ) else 0) * ⟪w.1, x i⟫ := by
  rw [← dualStratum_univ] at hw
  rw [reluNetPreAdjoint_eq_inner_gatedVector p (subset_closure hw), gatedVector_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases π i <;> simp [inner_smul_left, real_inner_comm]

/-- **Unified critical-point characterization on strata** (core of Lemmas `unique_c.p.` and
`unique_c.p.soft`): for any dual-feasible vector `p` (`‖K_* p‖_∞ ≤ 1`), if `w₀ ∈ R_π^J ∩ 𝕊^{d-1}`
satisfies `|K_* p(w₀)| = 1`, then `tilde z ≠ 0`, `‖tilde z‖ = 1`,
`w₀ = sign(K_* p(w₀)) • (tilde z / ‖tilde z‖)`, and `|K_* p(w)| < 1` for every
`w ∈ (closure R_π^J ∩ 𝕊^{d-1}) \ {w₀}`. -/
theorem unique_extreme_in_dualStratum {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x))
    {J : Finset (Fin n)} {π : Fin n → Bool}
    {w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw₀ : w₀.1 ∈ dualStratum x J π) (hext : |reluNetPreAdjoint x p w₀| = 1) :
    projGatedVector x p J π ≠ 0 ∧
      ‖projGatedVector x p J π‖ = 1 ∧
      w₀.1 = Real.sign (reluNetPreAdjoint x p w₀) •
        (‖projGatedVector x p J π‖⁻¹ • projGatedVector x p J π) ∧
      ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w.1 ∈ closure (dualStratum x J π) → w ≠ w₀ → |reluNetPreAdjoint x p w| < 1 := by
  set z := projGatedVector x p J π with hz_def
  set η := reluNetPreAdjoint x p
  have hw₀_norm : ‖w₀.1‖ = 1 := by simp
  have hw₀_L : w₀.1 ∈ stratumSubspace x J := dualStratum_subset_stratumSubspace x J π hw₀
  have hz_L : z ∈ stratumSubspace x J := by
    rw [hz_def, projGatedVector_def]; exact Submodule.coe_mem _
  have hη₀ : η w₀ = ⟪z, w₀.1⟫ := reluNetPreAdjoint_eq_inner_projGatedVector p (subset_closure hw₀)
  have hη₀_sq : η w₀ ^ 2 = 1 := by nlinarith [sq_abs (η w₀)]
  have hη_le : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |η w| ≤ 1 := fun w ↦ by
    have h := ContinuousMap.norm_coe_le_norm η w
    rw [Real.norm_eq_abs] at h
    exact h.trans (mem_dualFeasibleSet_iff.mp hp)
  have horth : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ stratumSubspace x J → ⟪v, w₀.1⟫ = 0 → ⟪z, v⟫ = 0 := by
    intro v hvL hvw
    obtain ⟨U, hU_open, hU_eq⟩ := exists_isOpen_dualStratum x J π
    have hw₀U : w₀.1 ∈ U := (hU_eq ▸ hw₀).1
    have hcont : Continuous fun t : ℝ ↦ w₀.1 + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ w₀.1 + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hw₀U)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    have hineq : ∀ t : ℝ, |t| < δ →
        2 * t * (η w₀ * ⟪z, v⟫) + t ^ 2 * (⟪z, v⟫ ^ 2 - ‖v‖ ^ 2) ≤ 0 := by
      intro t ht
      have htU : w₀.1 + t • v ∈ U := hδ (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
      have htL : w₀.1 + t • v ∈ stratumSubspace x J :=
        (stratumSubspace x J).add_mem hw₀_L ((stratumSubspace x J).smul_mem t hvL)
      have htS : w₀.1 + t • v ∈ dualStratum x J π := hU_eq ▸ ⟨htU, htL⟩
      have hnsq : ‖w₀.1 + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, hw₀_norm, inner_smul_right, real_inner_comm v w₀.1, hvw,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hnpos : 0 < ‖w₀.1 + t • v‖ := by
        have : (0 : ℝ) < ‖w₀.1 + t • v‖ ^ 2 := by nlinarith [sq_nonneg (t * ‖v‖)]
        exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by simp [← h0] at this)
      let wt : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        ⟨‖w₀.1 + t • v‖⁻¹ • (w₀.1 + t • v), by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']⟩
      have hwt_mem : wt.1 ∈ dualStratum x J π :=
        smul_mem_dualStratum htS (inv_pos.mpr hnpos)
      have hηt : η wt = ‖w₀.1 + t • v‖⁻¹ * (η w₀ + t * ⟪z, v⟫) := by
        rw [reluNetPreAdjoint_eq_inner_projGatedVector p (subset_closure hwt_mem)]
        change ⟪z, ‖w₀.1 + t • v‖⁻¹ • (w₀.1 + t • v)⟫ = _
        rw [inner_smul_right, inner_add_right, inner_smul_right, hη₀]
      have hle1 : (η wt) ^ 2 ≤ 1 := by
        have h1 := hη_le wt
        nlinarith [sq_abs (η wt), abs_nonneg (η wt)]
      rw [hηt, mul_pow, inv_pow, inv_mul_le_iff₀ (pow_pos hnpos 2), mul_one, hnsq] at hle1
      nlinarith [hη₀_sq]
    have ha0 : η w₀ * ⟪z, v⟫ = 0 := by
      by_contra hne
      set a := η w₀ * ⟪z, v⟫
      set b := |⟪z, v⟫ ^ 2 - ‖v‖ ^ 2| + 1
      have hb : 0 < b := by positivity
      have ha_pos : 0 < |a| := abs_pos.mpr hne
      set r := min (δ / 2) (|a| / b)
      have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (div_pos ha_pos hb)
      have hr_lt : r < δ := (min_le_left _ _).trans_lt (by linarith)
      have hr_le : r * b ≤ |a| := (le_div_iff₀ hb).mp (min_le_right _ _)
      have hcase : 2 * r * |a| - r ^ 2 * b ≤ 0 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have h1 := hineq (-r) (by rw [abs_neg, abs_of_pos hr_pos]; exact hr_lt)
          have h2 : |a| = -a := abs_of_neg hneg
          have h3 : -(⟪z, v⟫ ^ 2 - ‖v‖ ^ 2) ≤ b := (neg_le_abs _).trans (by linarith)
          nlinarith [sq_nonneg r]
        · have h1 := hineq r (by rw [abs_of_pos hr_pos]; exact hr_lt)
          have h2 : |a| = a := abs_of_pos hpos
          have h3 : -(⟪z, v⟫ ^ 2 - ‖v‖ ^ 2) ≤ b := (neg_le_abs _).trans (by linarith)
          nlinarith [sq_nonneg r]
      nlinarith
    rcases mul_eq_zero.mp ha0 with h0 | h0
    · simp [h0] at hext
    · exact h0
  have hz_eq : z = η w₀ • w₀.1 := by
    let v := z - η w₀ • w₀.1
    have hvL : v ∈ stratumSubspace x J :=
      (stratumSubspace x J).sub_mem hz_L ((stratumSubspace x J).smul_mem _ hw₀_L)
    have hvw : ⟪v, w₀.1⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hw₀_norm, ← hη₀]; simp
    have hzv : ⟪z, v⟫ = 0 := horth v hvL hvw
    have hvv : ⟪v, v⟫ = 0 := by
      calc ⟪v, v⟫ = ⟪z - η w₀ • w₀.1, v⟫ := rfl
        _ = ⟪z, v⟫ - η w₀ * ⟪w₀.1, v⟫ := by rw [inner_sub_left, inner_smul_left]; simp
        _ = 0 := by rw [hzv, real_inner_comm v w₀.1, hvw]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hvv)
  have hz_norm : ‖z‖ = 1 := by
    rw [hz_eq, norm_smul, Real.norm_eq_abs, hext, hw₀_norm, mul_one]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  have hw₀_repr : w₀.1 = Real.sign (η w₀) • (‖z‖⁻¹ • z) := by
    have hsign : Real.sign (η w₀) = η w₀ := by
      rcases eq_or_eq_neg_of_abs_eq hext with h1 | h1 <;> simp [h1, Real.sign_one, Real.sign_neg]
    rw [hz_norm, inv_one, one_smul, hsign, hz_eq, smul_smul, ← sq, hη₀_sq, one_smul]
  refine ⟨hz_ne, hz_norm, hw₀_repr, fun w hw hne ↦ ?_⟩
  refine lt_of_le_of_ne (hη_le w) fun heq ↦ ?_
  have hw_norm : ‖w.1‖ = 1 := by simp
  have hηw : η w = η w₀ * ⟪w₀.1, w.1⟫ := by
    rw [reluNetPreAdjoint_eq_inner_projGatedVector p hw, ← hz_def, hz_eq, inner_smul_left]; simp
  have habs_inner : |⟪w₀.1, w.1⟫| = 1 := by
    have h1 : |η w₀ * ⟪w₀.1, w.1⟫| = 1 := hηw ▸ heq
    rwa [abs_mul, hext, one_mul] at h1
  rcases eq_or_eq_neg_of_abs_eq habs_inner with hpos | hneg
  · have hdiff : ‖w.1 - w₀.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hw_norm, hw₀_norm, real_inner_comm w₀.1 w.1, hpos]; ring
    exact hne (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))))
  · have hsum : ‖w.1 + w₀.1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hw_norm, hw₀_norm, real_inner_comm w₀.1 w.1, hneg]; ring
    have hw_neg : w.1 = -w₀.1 := eq_neg_of_add_eq_zero_left
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))
    have hJ_ne : J.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      subst hEmpty
      have hg0 : gatedVector x p ∅ π = 0 := by rw [gatedVector_def]; simp
      exact hz_ne (by rw [hz_def, projGatedVector_def, hg0, map_zero])
    obtain ⟨i, hi⟩ := hJ_ne
    have hwi_strict := Set.mem_iInter₂.mp ((dualStratum_def x J π ▸ hw₀).1) i hi
    have hwi_clos := (mem_closure_dualStratum_bounds hw).2 i hi
    rw [hw_neg, inner_neg_left] at hwi_clos
    rw [openHalfSpace_def] at hwi_strict
    cases hπ : π i
    · simp only [hπ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hwi_strict
      linarith [hwi_clos.2 hπ]
    · simp only [hπ, ↓reduceIte, Set.mem_ofPred_eq] at hwi_strict
      linarith [hwi_clos.1 hπ]

/-- **Lemma `unique_c.p.`** (critical-point characterization for hard-constrained dual
solutions). -/
theorem unique_critical_point_hard {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsDualHardMaximizer (reluNetPreAdjoint x) y₀ p₀)
    {J : Finset (Fin n)} {π : Fin n → Bool}
    {w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw₀ : w₀.1 ∈ dualStratum x J π) (hext : |reluNetPreAdjoint x p₀ w₀| = 1) :
    projGatedVector x p₀ J π ≠ 0 ∧
      w₀.1 = Real.sign (reluNetPreAdjoint x p₀ w₀) •
        (‖projGatedVector x p₀ J π‖⁻¹ • projGatedVector x p₀ J π) ∧
      ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w.1 ∈ closure (dualStratum x J π) → w ≠ w₀ → |reluNetPreAdjoint x p₀ w| < 1 := by
  rw [isDualHardMaximizer_def] at hp₀
  have h := unique_extreme_in_dualStratum hp₀.1 hw₀ hext
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- **Lemma `unique_c.p.soft`** (critical-point characterization for soft-constrained dual
solutions). -/
theorem unique_critical_point_soft {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} {y p : EuclideanSpace ℝ (Fin n)}
    (hp : IsDualSoftMaximizer (reluNetPreAdjoint x) lam y p)
    {J : Finset (Fin n)} {π : Fin n → Bool}
    {w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw₀ : w₀.1 ∈ dualStratum x J π) (hext : |reluNetPreAdjoint x p w₀| = 1) :
    projGatedVector x p J π ≠ 0 ∧
      w₀.1 = Real.sign (reluNetPreAdjoint x p w₀) •
        (‖projGatedVector x p J π‖⁻¹ • projGatedVector x p J π) ∧
      ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w.1 ∈ closure (dualStratum x J π) → w ≠ w₀ → |reluNetPreAdjoint x p w| < 1 := by
  rw [isDualSoftMaximizer_def] at hp
  have h := unique_extreme_in_dualStratum hp.1 hw₀ hext
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The extreme set `{w ∈ 𝕊^{d-1} | |K_* p(w)| = 1}` of a dual vector `p`. -/
def extremeSet (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {w | |reluNetPreAdjoint x p w| = 1}

theorem extremeSet_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n)) :
    extremeSet x p = {w | |reluNetPreAdjoint x p w| = 1} := by
  rw [extremeSet]

@[simp]
theorem mem_extremeSet_iff {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    w ∈ extremeSet x p ↔ |reluNetPreAdjoint x p w| = 1 := by
  rw [extremeSet]; rfl

/-- The extreme set `{w ∈ 𝕊^{d-1} | |K_* p(w)| = 1}` of any dual-feasible vector `p` is finite
(with at most `3^n` points, matching `eq:roughbound`). -/
theorem finite_extremeSet_of_mem_dualFeasibleSet {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) :
    (extremeSet x p).Finite := by
  let ternary : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → (Fin n → Fin 3) :=
    fun w i ↦ if 0 < ⟪w.1, x i⟫ then 1 else if ⟪w.1, x i⟫ < 0 then 2 else 0
  refine Set.Finite.of_finite_image (f := ternary) (Set.toFinite _) ?_
  intro w₁ hw₁ w₂ hw₂ hEq
  have hJ : activeSet x w₁.1 = activeSet x w₂.1 := by
    ext i
    have hi := congrFun hEq i
    simp only [ternary, activeSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases h1 : 0 < ⟪w₁.1, x i⟫ <;> by_cases h2 : ⟪w₁.1, x i⟫ < 0 <;>
      by_cases h3 : 0 < ⟪w₂.1, x i⟫ <;> by_cases h4 : ⟪w₂.1, x i⟫ < 0 <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at hi
    all_goals first
      | (exfalso; linarith)
      | (exfalso; revert hi; decide)
      | (constructor <;> intro h <;> first
          | linarith
          | exact absurd (le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)) h)
  have hπ : signPattern x w₁.1 = signPattern x w₂.1 := by
    funext i
    have hi := congrFun hEq i
    simp only [ternary, signPattern_def] at hi ⊢
    by_cases h1 : 0 < ⟪w₁.1, x i⟫ <;> by_cases h2 : ⟪w₁.1, x i⟫ < 0 <;>
      by_cases h3 : 0 < ⟪w₂.1, x i⟫ <;> by_cases h4 : ⟪w₂.1, x i⟫ < 0 <;>
      simp only [h1, h2, h3, h4, ↓reduceIte, decide_true, decide_false] at hi ⊢
    all_goals first | (exfalso; linarith) | (exfalso; revert hi; decide)
  have hw₁_mem : w₁.1 ∈ dualStratum x (activeSet x w₁.1) (signPattern x w₁.1) :=
    mem_dualStratum_activeSet x w₁.1
  have hw₂_mem : w₂.1 ∈ dualStratum x (activeSet x w₁.1) (signPattern x w₁.1) := by
    rw [hJ, hπ]; exact mem_dualStratum_activeSet x w₂.1
  have huniq := (unique_extreme_in_dualStratum hp hw₁_mem hw₁).2.2.2 w₂ (subset_closure hw₂_mem)
  by_contra hne
  have hlt := huniq (Ne.symm hne)
  rw [mem_extremeSet_iff.mp hw₂] at hlt
  exact lt_irrefl 1 hlt

private lemma sparse_repr_of_dualFeasible {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x)) :
    ∃ (N : ℕ) (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      Function.Injective w ∧
      (∀ i : Fin N, ∃ (J : Finset (Fin n)) (π : Fin n → Bool),
        (w i).1 ∈ dualStratum x J π ∧
        projGatedVector x p J π ≠ 0 ∧
        (w i).1 = Real.sign (reluNetPreAdjoint x p (w i)) •
          (‖projGatedVector x p J π‖⁻¹ • projGatedVector x p J π)) ∧
      ∀ μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        reluNetPreAdjoint x p ∈ tvSubdiff μ →
        ∃ c : Fin N → ℝ, μ = ∑ i : Fin N, c i • RadonSignedMeasure.dirac (w i) := by
  have hfin : (extremeSet x p).Finite := finite_extremeSet_of_mem_dualFeasibleSet hp
  let F : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := hfin.toFinset
  let e := F.equivFin
  refine ⟨F.card, fun i ↦ (e.symm i).1, fun i j hij ↦ e.symm.injective (Subtype.ext hij), ?_, ?_⟩
  · intro i
    have hmem : (e.symm i).1 ∈ extremeSet x p := hfin.mem_toFinset.mp (e.symm i).2
    refine ⟨activeSet x (e.symm i).1.1, signPattern x (e.symm i).1.1,
      mem_dualStratum_activeSet x _, ?_⟩
    have hcp := unique_extreme_in_dualStratum hp (mem_dualStratum_activeSet x _) hmem
    exact ⟨hcp.1, hcp.2.2.1⟩
  · intro μ hsub
    have hsupp : radonSupport μ ⊆ (F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
      intro w hw
      rw [Finset.mem_coe, hfin.mem_toFinset, mem_extremeSet_iff]
      exact radonSupport_subset_of_mem_tvSubdiff hsub hw
    have hsum := eq_sum_dirac_of_radonSupport_subset μ F hsupp
    refine ⟨fun i ↦ μ {(e.symm i).1}, ?_⟩
    conv_lhs => rw [hsum]
    rw [← Finset.sum_attach (s := F) (f := fun w ↦ μ {w} • RadonSignedMeasure.dirac w)]
    exact Fintype.sum_equiv e (fun a : F ↦ μ {a.1} • RadonSignedMeasure.dirac a.1)
      (fun i : Fin F.card ↦ μ {(e.symm i).1} • RadonSignedMeasure.dirac (e.symm i).1)
      (fun a ↦ by simp)

/-- **Theorem `cor:exactreconstruction` (part 1, repaired with orthogonal projection
`P_{L^{J^k}}`)**: given a dual solution `p₀` to `D_0(y₀)`, there exist `N ∈ ℕ` and unit vectors
`w₀^1, …, w₀^N` of the projected gated form `sign(η₀(w₀^i)) tilde z₀ / ‖tilde z₀‖` such that
every solution `μ₀` to `P_0(y₀)` is a finite linear combination `∑_{i=1}^N c₀^i δ_{w₀^i}`. -/
theorem hard_minimizer_sparse_repr {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsDualHardMaximizer (reluNetPreAdjoint x) y₀ p₀) :
    ∃ (N : ℕ) (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      Function.Injective w ∧
      (∀ i : Fin N, ∃ (J : Finset (Fin n)) (π : Fin n → Bool),
        (w i).1 ∈ dualStratum x J π ∧
        projGatedVector x p₀ J π ≠ 0 ∧
        (w i).1 = Real.sign (reluNetPreAdjoint x p₀ (w i)) •
          (‖projGatedVector x p₀ J π‖⁻¹ • projGatedVector x p₀ J π)) ∧
      ∀ μ₀, IsHardMinimizer (reluNetOp x) y₀ μ₀ →
        ∃ c : Fin N → ℝ, μ₀ = ∑ i : Fin N, c i • RadonSignedMeasure.dirac (w i) := by
  have hp₀' := (isDualHardMaximizer_def (reluNetPreAdjoint x) y₀ p₀).mp hp₀
  obtain ⟨N, w, hinj, hform, hrep⟩ := sparse_repr_of_dualFeasible hp₀'.1
  refine ⟨N, w, hinj, hform, fun μ₀ hμ₀ ↦ ?_⟩
  have hoc := (isHardMinimizer_and_dual_iff_oc
    (isWeakStarToStrongContinuous_reluNetOp x) (isPreAdjoint_reluNetOp x) y₀ μ₀ p₀).mp ⟨hμ₀, hp₀⟩
  exact hrep μ₀ ((isHardDualCertificate_def (reluNetOp x) (reluNetPreAdjoint x) y₀ μ₀ p₀).mp hoc).2

/-- **Theorem `cor:exactreconstruction` (part 2, repaired with orthogonal projection
`P_{L^{J^k}}`)**: for every `λ > 0` and `y_ζ ∈ ℝⁿ`, letting `p_{λ,ζ}` be the unique solution to
`D_λ(y_ζ)`, there exist `M ∈ ℕ` and unit vectors `w_{λ,ζ}^1, …, w_{λ,ζ}^M` of the projected gated
form `sign(η_{λ,ζ}(w^i)) tilde z_{λ,ζ} / ‖tilde z_{λ,ζ}‖` such that every solution `μ_{λ,ζ}` to
`P_λ(y_ζ)` is a finite linear combination `∑_{i=1}^M c_{λ,ζ}^i δ_{w_{λ,ζ}^i}`. -/
theorem soft_minimizer_sparse_repr {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    let p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam y
    ∃ (M : ℕ) (w : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      Function.Injective w ∧
      (∀ i : Fin M, ∃ (J : Finset (Fin n)) (π : Fin n → Bool),
        (w i).1 ∈ dualStratum x J π ∧
        projGatedVector x p J π ≠ 0 ∧
        (w i).1 = Real.sign (reluNetPreAdjoint x p (w i)) •
          (‖projGatedVector x p J π‖⁻¹ • projGatedVector x p J π)) ∧
      ∀ μ, IsSoftMinimizer (reluNetOp x) lam y μ →
        ∃ c : Fin M → ℝ, μ = ∑ i : Fin M, c i • RadonSignedMeasure.dirac (w i) := by
  intro p
  have hp : IsDualSoftMaximizer (reluNetPreAdjoint x) lam y p :=
    dualSoftMaximizer_spec (isPreAdjoint_reluNetOp x) hlam y
  have hp' := (isDualSoftMaximizer_def (reluNetPreAdjoint x) lam y p).mp hp
  obtain ⟨M, w, hinj, hform, hrep⟩ := sparse_repr_of_dualFeasible hp'.1
  refine ⟨M, w, hinj, hform, fun μ hμ ↦ ?_⟩
  have hoc := isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x) hlam hμ
  exact hrep μ ((isSoftDualCertificate_def (reluNetOp x) (reluNetPreAdjoint x) lam y μ p).mp hoc).2

end CriticalPointsAndSparsity

end Papers.arxiv_2603_17785

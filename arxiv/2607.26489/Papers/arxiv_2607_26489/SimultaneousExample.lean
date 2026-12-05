module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "A new theorem of
   alternatives leading to sufficient conditions for the superiorization guarantee question of
   Dynamic String-Averaging in the inconsistent case", arXiv:2607.26489,
   https://arxiv.org/abs/2607.26489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_26489.Alternatives

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries

/-!
# Fully-Simultaneous GDSA, Proximity Function Minimization, and Inconsistent Hyperplane Examples

This module formalizes the Section 3 fully-simultaneous GDSA specialization, proximity-function
variational characterization, and inconsistent parallel hyperplane analysis (both for the linear
objective $\phi(u) = -u_2$ and for general $C^1$ convex objectives) of Barshad and Censor (*"A new
theorem of alternatives leading to sufficient conditions for the superiorization guarantee question
of Dynamic String-Averaging in the inconsistent case"*, `arXiv:2607.26489`), proved in Lean under
standard Lean axioms over `Mathlib`, `TauCeti`, `PaperLib`, and
`Papers.«arxiv-2607.26489».Alternatives`.

## Main declarations

All declarations live in `Papers.«arxiv-2607.26489»`:

- Subdifferential-gradient bridge: `subdiff_eq_singleton_of_hasGradientAt`,
  `subdiff_eq_singleton_gradient`, `gradSubgradSelection`,
  `isSubgradSelection_gradSubgradSelection`.
- Fully-simultaneous GDSA: `simStringLen`, `simStrings`, `unitString`, `eq_unitString`,
  `unitString_injective`, `inducedWeight`, `sum_inducedWeight`, `simultaneousOp`,
  `stringAvgOp_simStrings_eq_simultaneousOp`, `opLimsupSet_simStrings`,
  `limsupFixedSet_simStrings`, `isLimsupAdmissible_simStrings`, `commonFixedSet_simStrings`,
  `simGDSA_tendsto_weak`.
- Simultaneous projections & proximity function: `simProjOp`, `proximityFn`,
  `gdsaMaxLen_simStringLen`, `gdsaRho_ones_simStringLen`, `convexOn_proximityFn`,
  `hasGradientAt_proximityFn`, `fixedPoints_simProjOp_eq_argminOn_proximityFn`,
  `isBoundedlyRegular_singleton`, `simProj_tendsto_weak`, `simProj_tendsto_strong`.
- Inconsistent parallel hyperplanes & non-vacuity: `vec2`, `parallelHyperplanePos`,
  `parallelHyperplaneNeg`, `parallelHyperplanes`, `uniformSimWeight`, `parallelProjOp`,
  `parallelGDSASeq`, `parallelSupSeq`, `linearNegCoordObj`,
  `parallelHyperplanePos_inter_neg_eq_empty`, `iInter_fixedPoints_parallelHyperplanes_eq_empty`,
  `gdsaSeq_parallel_eq_zero`, `supGDSASeq_parallel_linear_eq`,
  `norm_supGDSASeq_sub_gdsaSeq_parallel_linear`, `norm_supGDSASeq_sub_gdsaSeq_parallel_linear_lt`,
  `inner_parallel_linear_eq_and_le`, `parallel_linear_tendsto_and_strict_superiorization`,
  `inconsistent_parallel_hyperplanes_nonvacuity`.
- General $C^1$ convex objectives on parallel hyperplanes: `parallelC1Guarantee`,
  `exists_stepSizes_c1_parallel`, `c1_parallel_superiorization_guarantee`,
  `c1_parallel_one_step_superiorization_guarantee`, `exists_c1_parallel_superiorization_guarantee`,
  `c1_parallel_counterexample_two_inner_steps`.

## Source correspondence

Anchored to `thrm-alt-kb-yc-kb-yc-13072026.tex`, Example 3.5
(`\label{SimPro}`, lines 1023–1174):

- Fully-simultaneous GDSA (`\label{eq:-34}`, lines 1024–1042): `simStringLen`, `simStrings`,
  `unitString`, `inducedWeight`, `simultaneousOp`, `stringAvgOp_simStrings_eq_simultaneousOp`,
  `opLimsupSet_simStrings`, `commonFixedSet_simStrings`, `limsupFixedSet_simStrings`,
  `isLimsupAdmissible_simStrings`, `simGDSA_tendsto_weak`.
- Simultaneous projection method and proximity minimization (`\label{eq:-5}`, lines 1042–1061):
  `simProjOp`, `proximityFn`, `gdsaRho_ones_simStringLen`, `convexOn_proximityFn`,
  `hasGradientAt_proximityFn`, `fixedPoints_simProjOp_eq_argminOn_proximityFn`,
  `isBoundedlyRegular_singleton`, `simProj_tendsto_weak`, `simProj_tendsto_strong`.
- Inconsistent parallel hyperplanes with $\phi(u) = -u_2$ (lines 1062–1128):
  `parallelHyperplanePos`, `parallelHyperplaneNeg`, `parallelHyperplanes`, `uniformSimWeight`,
  `linearNegCoordObj`, `parallelHyperplanePos_inter_neg_eq_empty`,
  `iInter_fixedPoints_parallelHyperplanes_eq_empty`, `gdsaSeq_parallel_eq_zero`,
  `supGDSASeq_parallel_linear_eq`, `norm_supGDSASeq_sub_gdsaSeq_parallel_linear`,
  `norm_supGDSASeq_sub_gdsaSeq_parallel_linear_lt`, `inner_parallel_linear_eq_and_le` (noting that
  at $k = 0$ the empty prefix sum makes the inner product equal to $0 \le 0$, with strict
  negativity for all $k \ge 1$), `parallel_linear_tendsto_and_strict_superiorization`,
  `inconsistent_parallel_hyperplanes_nonvacuity`.
- General $C^1$ convex $\phi$ on parallel hyperplanes (`\label{eq:-2}`, lines 1130–1174):
  `subdiff_eq_singleton_gradient`, `gradSubgradSelection`, `exists_stepSizes_c1_parallel`,
  `c1_parallel_superiorization_guarantee`, `c1_parallel_one_step_superiorization_guarantee`,
  `exists_c1_parallel_superiorization_guarantee`,
  `c1_parallel_counterexample_two_inner_steps`.

## Formalization notes

In `arXiv:2607.26489`, Example 3.5 (`\label{SimPro}`, lines 1135–1155), condition
(`\label{eq:-2}`) evaluates $\frac{\partial\phi}{\partial u_2}$ at vertically projected points
$(0,\, y^k_2 + \sum_{i=1}^n \beta_{k,i} v^{k,i}_2)^T$, whereas for $N_k \ge 2$ the inner direction
$v^{k,i}$ ($i \ge 2$, line 1143) is evaluated at the unprojected point
$y^k + \sum_{j=1}^{i-1} \beta_{k,j} v^{k,j}$ whose first coordinate need not vanish when
$\frac{\partial\phi}{\partial u_1} \neq 0$. For $N_k = 2$ and
$\phi(u) = \frac{1}{2}(60 u_1 + 11 u_2 - 11)^2$, condition (`\label{eq:-2}`) holds for all
$k \in \mathbb{N}$ and $1 \le n \le N_k$ with $\sum_n \beta_{k,n} < k^{-2}$ ($k \ge 1$), while
$y^1 = 0 = y^0$ so $\|y^1 - x^1\| = \|y^0 - x^0\|$ (`c1_parallel_counterexample_two_inner_steps`).
When $N_k = 1$ for all $k$, (`\label{eq:-2}`) alone suffices
(`c1_parallel_one_step_superiorization_guarantee`); for general $N_k \ge 1$, requiring sign
preservation at the inner evaluation points (`c1_parallel_superiorization_guarantee`) — which is
automatically satisfied alongside (`\label{eq:-2}`) by small step sizes via continuity of
$\nabla\phi$ at $0 \in \mathbb{R}^2$ (`exists_stepSizes_c1_parallel`,
`exists_c1_parallel_superiorization_guarantee`) — establishes all stated conclusions.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2607_26489

/-! ### Gradient Characterization of Convex Subdifferentials -/

section SubdiffGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a globally convex function $\phi : H \to \mathbb{R}$ admitting Fréchet gradient $g$ at
$z \in H$, the convex subdifferential `subdiff φ z` is the singleton $\{g\}$. -/
theorem subdiff_eq_singleton_of_hasGradientAt {φ : H → ℝ} {g z : H}
    (hconv : ConvexOn ℝ Set.univ φ) (hg : HasGradientAt φ g z) : subdiff φ z = {g} := by
  have ho := Asymptotics.isLittleO_iff.mp (hasGradientAt_iff_isLittleO_nhds_zero.mp hg)
  ext v; rw [mem_subdiff_iff, Set.mem_singleton_iff]; constructor
  · intro hv; by_contra hne
    have hw_pos : 0 < ‖v - g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ho (by positivity : 0 < 2⁻¹ * ‖v - g‖))
    let t : ℝ := δ / (2 * ‖v - g‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have htw_lt : ‖t • (v - g)‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; dsimp only [t]
      rw [show δ / (2 * ‖v - g‖) * ‖v - g‖ = δ / 2 by field_simp [hw_pos.ne']]
      exact half_lt_self hδ
    have hbd : ‖φ (z + t • (v - g)) - φ z - ⟪g, t • (v - g)⟫_ℝ‖ ≤
        2⁻¹ * ‖v - g‖ * ‖t • (v - g)‖ :=
      hball (by simpa [Metric.mem_ball, dist_zero_right] using htw_lt)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
    have hhi := (le_abs_self _).trans hbd
    have hlo : ⟪v, t • (v - g)⟫_ℝ ≤ φ (z + t • (v - g)) - φ z := by
      simpa [add_sub_cancel_left] using hv (z + t • (v - g))
    rw [real_inner_smul_right] at hhi hlo
    have hdiff : t * ⟪v - g, v - g⟫_ℝ ≤ 2⁻¹ * t * ‖v - g‖ ^ 2 := by rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq] at hdiff
    linarith [mul_pos ht_pos (sq_pos_of_pos hw_pos)]
  · rintro rfl y
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := ε / (‖y - z‖ + 1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ho (div_pos hε (by positivity) : 0 < η))
    let t : ℝ := min 2⁻¹ (δ / (2 * (‖y - z‖ + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hδ (by positivity))
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htw_lt : ‖t • (y - z)‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (y - z)]
    have hbd : ‖φ (z + t • (y - z)) - φ z - ⟪v, t • (y - z)⟫_ℝ‖ ≤ η * ‖t • (y - z)‖ :=
      hball (by simpa [Metric.mem_ball, dist_zero_right] using htw_lt)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right] at hbd
    have hlo := neg_le_of_abs_le hbd
    have hcvx : φ (z + t • (y - z)) ≤ (1 - t) * φ z + t * φ y := by
      rw [← show (1 - t) • z + t • y = z + t • (y - z) by rw [sub_smul, one_smul, smul_sub]; abel]
      exact hconv.2 trivial trivial (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hdiv := le_of_mul_le_mul_left (by linarith : t * ⟪v, y - z⟫_ℝ ≤
      t * (φ y - φ z + η * ‖y - z‖)) ht_pos
    have hη_le : η * ‖y - z‖ ≤ ε := by
      dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (y - z)]
    linarith

/-- For a globally convex function $\phi : H \to \mathbb{R}$ differentiable at $z \in H$,
`subdiff φ z = {gradient φ z}`. -/
theorem subdiff_eq_singleton_gradient {φ : H → ℝ} {z : H}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : DifferentiableAt ℝ φ z) :
    subdiff φ z = {gradient φ z} :=
  subdiff_eq_singleton_of_hasGradientAt hconv hdiff.hasGradientAt

/-- Canonical gradient-based subgradient selection `(k, n, z) ↦ gradient φ z` for differentiable
convex objectives. -/
noncomputable def gradSubgradSelection (φ : H → ℝ) (N : ℕ → ℕ) : ∀ k, Fin (N k) → H → H :=
  fun _ _ z ↦ gradient φ z
/-- Definitional equality for `gradSubgradSelection`. -/
theorem gradSubgradSelection_def (φ : H → ℝ) (N : ℕ → ℕ) :
    gradSubgradSelection φ N = fun _ _ z ↦ gradient φ z := rfl
/-- Pointwise evaluation formula for `gradSubgradSelection`. -/
@[simp, grind =] theorem gradSubgradSelection_apply (φ : H → ℝ) (N : ℕ → ℕ) (k : ℕ)
    (n : Fin (N k)) (z : H) : gradSubgradSelection φ N k n z = gradient φ z := rfl

/-- For any globally convex differentiable objective $\phi : H \to \mathbb{R}$,
`gradSubgradSelection φ N` is a valid subgradient selection. -/
theorem isSubgradSelection_gradSubgradSelection {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) (N : ℕ → ℕ) :
    IsSubgradSelection φ (gradSubgradSelection φ N) := by
  intro k n z
  rw [gradSubgradSelection_apply, subdiff_eq_singleton_gradient hconv (hdiff z)]
  exact Set.mem_singleton _

end SubdiffGradient

/-! ### Part A: Fully-Simultaneous GDSA Method ($q_k = 1$) -/

section FullySimultaneousGDSA

/-- Constant unit string-length sequence $q_k = 1$ for fully-simultaneous GDSA. -/
abbrev simStringLen : ℕ → ℕ := fun _ ↦ 1
/-- Definitional equality for `simStringLen`. -/
theorem simStringLen_def : simStringLen = fun _ ↦ 1 := rfl
/-- Pointwise evaluation of `simStringLen`. -/
@[simp] theorem simStringLen_apply (k : ℕ) : simStringLen k = 1 := rfl

/-- Full string family $\Omega_k = \{0, \dots, m-1\}^{\{0\}}$ at iteration $k$ for
fully-simultaneous GDSA. -/
def simStrings (m : ℕ) : ∀ k, Finset (Fin (simStringLen k) → Fin m) := fun _ ↦ Finset.univ
/-- Definitional equality for `simStrings`. -/
theorem simStrings_def (m : ℕ) :
    simStrings m = fun _ ↦ (Finset.univ : Finset (Fin 1 → Fin m)) := rfl
/-- Pointwise evaluation of `simStrings`. -/
@[simp, grind =] theorem simStrings_apply (m k : ℕ) :
    simStrings m k = (Finset.univ : Finset (Fin (simStringLen k) → Fin m)) := rfl

/-- The unique length-one string $t^i : \mathrm{Fin}\,1 \to \mathrm{Fin}\,m$ taking value $i$. -/
def unitString {m : ℕ} (i : Fin m) : Fin 1 → Fin m := fun _ ↦ i
/-- Definitional equality for `unitString`. -/
theorem unitString_def {m : ℕ} (i : Fin m) : unitString i = fun _ ↦ i := rfl
/-- Pointwise evaluation of `unitString`. -/
@[simp, grind =] theorem unitString_apply {m : ℕ} (i : Fin m) (j : Fin 1) : unitString i j = i :=
  rfl
/-- Every length-one string $t : \mathrm{Fin}\,1 \to \mathrm{Fin}\,m$ equals `unitString (t 0)`. -/
theorem eq_unitString {m : ℕ} (t : Fin 1 → Fin m) : t = unitString (t 0) := by
  ext j; rw [Fin.eq_zero j, unitString_apply]
/-- Injectivity of `unitString`. -/
theorem unitString_injective {m : ℕ} : Function.Injective (unitString (m := m)) :=
  fun _ _ h ↦ congr_fun h 0

/-- Operator weight vector $\omega_i = \overline{\omega}(t^i)$ induced by a string weight function
$\overline{\omega} : (\mathrm{Fin}\,1 \to \mathrm{Fin}\,m) \to \mathbb{R}$. -/
def inducedWeight {m : ℕ} (ωBar : (Fin 1 → Fin m) → ℝ) (i : Fin m) : ℝ := ωBar (unitString i)
/-- Definitional equality for `inducedWeight`. -/
theorem inducedWeight_def {m : ℕ} (ωBar : (Fin 1 → Fin m) → ℝ) :
    inducedWeight ωBar = fun i ↦ ωBar (unitString i) := rfl
/-- Pointwise evaluation of `inducedWeight`. -/
@[simp, grind =] theorem inducedWeight_apply {m : ℕ} (ωBar : (Fin 1 → Fin m) → ℝ) (i : Fin m) :
    inducedWeight ωBar i = ωBar (unitString i) := rfl
/-- The sum of `inducedWeight ωBar` over `Fin m` equals the sum of `ωBar` over all length-one
strings. -/
theorem sum_inducedWeight {m : ℕ} (ωBar : (Fin 1 → Fin m) → ℝ) :
    ∑ i : Fin m, inducedWeight ωBar i = ∑ t : Fin 1 → Fin m, ωBar t :=
  Finset.sum_bij (fun i _ ↦ unitString i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ unitString_injective h)
    (fun t _ ↦ ⟨t 0, Finset.mem_univ _, (eq_unitString t).symm⟩) (fun _ _ ↦ rfl)

/-- The fully-simultaneous convex-combination operator $\sum_{i=0}^{m-1} w_i U_i$. -/
def simultaneousOp {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) : H → H := fun x ↦ ∑ i : Fin m, w i • U i x
/-- Definitional equality for `simultaneousOp`. -/
theorem simultaneousOp_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) : simultaneousOp U w = fun x ↦ ∑ i : Fin m, w i • U i x :=
  rfl
/-- Pointwise evaluation formula for `simultaneousOp`. -/
@[simp, grind =] theorem simultaneousOp_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (w : Fin m → ℝ) (x : H) :
    simultaneousOp U w x = ∑ i : Fin m, w i • U i x := rfl

/-- With unit-length strings `simStrings m k` and fixed string weights `ωBar`, `stringAvgOp`
reduces to `simultaneousOp U (inducedWeight ωBar)`. -/
theorem stringAvgOp_simStrings_eq_simultaneousOp {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (U : Fin m → H → H) (ωBar : (Fin 1 → Fin m) → ℝ) (k : ℕ) :
    stringAvgOp U (simStrings m k) ωBar = simultaneousOp U (inducedWeight ωBar) := by
  ext x; change (∑ t : Fin 1 → Fin m, ωBar t • stringOp U t x) =
    ∑ i : Fin m, inducedWeight ωBar i • U i x
  exact (Finset.sum_bij (fun i _ ↦ unitString i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ unitString_injective h)
    (fun t _ ↦ ⟨t 0, Finset.mem_univ _, (eq_unitString t).symm⟩)
    (fun i _ ↦ by rw [inducedWeight_apply, stringOp_one, unitString_apply])).symm
/-- For `simStrings`, `opLimsupSet` is `{simultaneousOp U (inducedWeight ωBar)}`. -/
theorem opLimsupSet_simStrings {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (ωBar : (Fin 1 → Fin m) → ℝ) :
    opLimsupSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar) =
      {simultaneousOp U (inducedWeight ωBar)} := by
  rw [funext (stringAvgOp_simStrings_eq_simultaneousOp U ωBar)]
  exact (isLimsupAdmissible_const (simultaneousOp U (inducedWeight ωBar))).2.1
/-- For `simStrings`, `limsupFixedSet` equals `Function.fixedPoints (simultaneousOp ...)`. -/
theorem limsupFixedSet_simStrings {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (ωBar : (Fin 1 → Fin m) → ℝ) :
    limsupFixedSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar) =
      Function.fixedPoints (simultaneousOp U (inducedWeight ωBar)) := by
  rw [funext (stringAvgOp_simStrings_eq_simultaneousOp U ωBar)]
  exact (isLimsupAdmissible_const (simultaneousOp U (inducedWeight ωBar))).2.2
/-- The constant simultaneous operator sequence generated by `simStrings` is
$\limsup$-admissible. -/
theorem isLimsupAdmissible_simStrings {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (ωBar : (Fin 1 → Fin m) → ℝ) :
    IsLimsupAdmissible (fun k ↦ stringAvgOp U (simStrings m k) ωBar) := by
  rw [funext (stringAvgOp_simStrings_eq_simultaneousOp U ωBar)]
  exact (isLimsupAdmissible_const (simultaneousOp U (inducedWeight ωBar))).1
/-- For `simStrings`, `commonFixedSet` equals `Function.fixedPoints (simultaneousOp ...)`. -/
theorem commonFixedSet_simStrings {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (ωBar : (Fin 1 → Fin m) → ℝ) :
    commonFixedSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar) =
      Function.fixedPoints (simultaneousOp U (inducedWeight ωBar)) := by
  rw [← (isLimsupAdmissible_simStrings U ωBar).limsupFixedSet_eq_commonFixedSet,
    limsupFixedSet_simStrings]
/-- Weak convergence of the fully-simultaneous GDSA method (`q_k = 1`, `simStrings m`) to a fixed
point of `simultaneousOp U (inducedWeight ωBar)` on a real Hilbert space. -/
theorem simGDSA_tendsto_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H}
    {ωBar : (Fin 1 → Fin m) → ℝ} {lam : ℕ → ℝ} {ε : ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hω_pos : ∀ t : Fin 1 → Fin m, 0 < ωBar t) (hω_sum : ∑ t : Fin 1 → Fin m, ωBar t = 1)
    (hfix : (Function.fixedPoints (simultaneousOp U (inducedWeight ωBar))).Nonempty)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α simStringLen - ε)) (x₀ : H) :
    ∃ xStar ∈ Function.fixedPoints (simultaneousOp U (inducedWeight ωBar)),
      Tendsto (fun k ↦ toWeakSpace ℝ H
          (gdsaSeq U simStringLen (simStrings m) (fun _ ↦ ωBar) lam x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hC : (limsupFixedSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar)).Nonempty := by
    rwa [limsupFixedSet_simStrings]
  obtain ⟨xStar, hxStar, hlim⟩ := gdsaSeq_tendsto_weak (q := simStringLen) (Ω := simStrings m)
    (ω := fun _ ↦ ωBar) hm hα hU (fun _ ↦ zero_lt_one) ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    (fun _ t _ ↦ hω_pos t) (fun _ ↦ hω_sum) hC (isLimsupAdmissible_simStrings U ωBar) hε hlam x₀
  rw [limsupFixedSet_simStrings] at hxStar; exact ⟨xStar, hxStar, hlim⟩

end FullySimultaneousGDSA

/-! ### Part B: Simultaneous Projection Method and Proximity Function Minimization -/

section SimultaneousProjection

/-- Maximum string length of `simStringLen` equals `1`. -/
@[simp] theorem gdsaMaxLen_simStringLen : gdsaMaxLen simStringLen = 1 := by
  rw [gdsaMaxLen_def, show Set.range simStringLen = {1} by ext n; simp, csSup_singleton]
/-- For firmly nonexpansive operators ($\alpha_i = 1$) and `simStringLen`, `gdsaRho = 1`. -/
theorem gdsaRho_ones_simStringLen {m : ℕ} (hm : 0 < m) :
    gdsaRho (fun _ : Fin m ↦ (1 : ℝ)) simStringLen = 1 := by
  refine gdsaRho_eq_one_of_two_div_succ_maxLen hm zero_lt_one
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ fun _ ↦ ?_
  rw [gdsaMaxLen_simStringLen]; norm_num
/-- Any singleton index family `{i₀}` with nonempty `F i₀` is boundedly regular. -/
theorem isBoundedlyRegular_singleton {ι H : Type*} [PseudoMetricSpace H]
    (i₀ : ι) {F : ι → Set H} (hF : (F i₀).Nonempty) : IsBoundedlyRegular {i₀} F := by
  rw [isBoundedlyRegular_iff, Set.biInter_singleton]
  exact ⟨hF, fun x _ hx ↦ hx i₀ (Set.mem_singleton i₀)⟩

section HilbertSimultaneousProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Simultaneous convex projection operator $\sum_{i=0}^{m-1} w_i P_{C_i}$. -/
noncomputable def simProjOp {m : ℕ} (C : Fin m → Set H) (w : Fin m → ℝ) : H → H :=
  simultaneousOp (fun i ↦ convexProjection (C i)) w
/-- Definitional equality for `simProjOp`. -/
theorem simProjOp_def {m : ℕ} (C : Fin m → Set H) (w : Fin m → ℝ) :
    simProjOp C w = simultaneousOp (fun i ↦ convexProjection (C i)) w := rfl
/-- Pointwise evaluation formula for `simProjOp`. -/
@[simp, grind =] theorem simProjOp_apply {m : ℕ} (C : Fin m → Set H) (w : Fin m → ℝ) (x : H) :
    simProjOp C w x = ∑ i : Fin m, w i • convexProjection (C i) x := rfl
/-- Weighted proximity function $f(x) = 2^{-1} \sum_{i=0}^{m-1} w_i \|P_{C_i}(x) - x\|^2$. -/
noncomputable def proximityFn {m : ℕ} (C : Fin m → Set H) (w : Fin m → ℝ) (x : H) : ℝ :=
  (2⁻¹ : ℝ) * ∑ i : Fin m, w i * ‖convexProjection (C i) x - x‖ ^ 2
/-- Definitional equality for `proximityFn`. -/
theorem proximityFn_def {m : ℕ} (C : Fin m → Set H) (w : Fin m → ℝ) :
    proximityFn C w =
      fun x ↦ (2⁻¹ : ℝ) * ∑ i : Fin m, w i * ‖convexProjection (C i) x - x‖ ^ 2 := rfl
/-- Pointwise evaluation formula for `proximityFn`. -/
@[simp, grind =] theorem proximityFn_apply {m : ℕ} (C : Fin m → Set H) (w : Fin m → ℝ) (x : H) :
    proximityFn C w x = (2⁻¹ : ℝ) * ∑ i : Fin m, w i * ‖convexProjection (C i) x - x‖ ^ 2 := rfl

private lemma convexProjection_eq_nearestPointProj {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) (x : H) :
    convexProjection C x = Metric.nearestPointProj C x :=
  (convexProjection_eq_iff_inner_le_zero hCne hCcl hCconv x (Metric.nearestPointProj C x)).mpr
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hCne hCcl hCconv x)

private lemma proximityFn_eq_sum_halfInfDistSq {m : ℕ} {C : Fin m → Set H}
    (hCne : ∀ i, (C i).Nonempty) (hCcl : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex ℝ (C i))
    (w : Fin m → ℝ) (x : H) :
    proximityFn C w x = ∑ i : Fin m, w i * VariationalAnalysis.halfInfDistSq (C i) x := by
  rw [proximityFn_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_rev, norm_sub_convexProjection_eq_infDist (hCne i) (hCcl i) (hCconv i) x,
    VariationalAnalysis.halfInfDistSq_def]; ring

/-- Global convexity of the proximity function `proximityFn C w` for nonempty, closed, convex
sets $C_i$ and nonnegative weights $w_i \ge 0$. -/
theorem convexOn_proximityFn {m : ℕ} {C : Fin m → Set H} {w : Fin m → ℝ}
    (hCne : ∀ i, (C i).Nonempty) (hCcl : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex ℝ (C i))
    (hw0 : ∀ i, 0 ≤ w i) : ConvexOn ℝ Set.univ (proximityFn C w) := by
  rw [funext (proximityFn_eq_sum_halfInfDistSq hCne hCcl hCconv w)]
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hci := (VariationalAnalysis.convexOn_halfInfDistSq_of_isClosed_convex
    (hCne i) (hCcl i) (hCconv i)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hci
  linarith [mul_le_mul_of_nonneg_left hci (hw0 i)]

/-- Fréchet gradient of `proximityFn C w`: when $\sum_{i=0}^{m-1} w_i = 1$,
$\nabla f(x) = x - \sum_{i=0}^{m-1} w_i P_{C_i}(x)$. -/
theorem hasGradientAt_proximityFn {m : ℕ} {C : Fin m → Set H} {w : Fin m → ℝ}
    (hCne : ∀ i, (C i).Nonempty) (hCcl : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex ℝ (C i))
    (hw1 : ∑ i : Fin m, w i = 1) (x : H) :
    HasGradientAt (proximityFn C w) (x - simProjOp C w x) x := by
  rw [funext (proximityFn_eq_sum_halfInfDistSq hCne hCcl hCconv w), hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun z : H ↦ w i • VariationalAnalysis.halfInfDistSq (C i) z)
        (w i • InnerProductSpace.toDual ℝ H (x - convexProjection (C i) x)) x := fun i _ ↦ by
    have hgi := VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
      (hCne i) (hCcl i) (hCconv i) x
    rw [← convexProjection_eq_nearestPointProj (hCne i) (hCcl i) (hCconv i) x,
      hasGradientAt_iff_hasFDerivAt] at hgi
    exact hgi.const_smul (w i)
  have hsum_fd := HasFDerivAt.sum hterm
  have hvec : (∑ i : Fin m, w i • (x - convexProjection (C i) x)) = x - simProjOp C w x := by
    rw [show (∑ i : Fin m, w i • (x - convexProjection (C i) x)) =
        (∑ i : Fin m, w i • x) - ∑ i : Fin m, w i • convexProjection (C i) x by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ smul_sub (w i) x (convexProjection (C i) x),
      ← Finset.sum_smul, hw1, one_smul, simProjOp_apply]
  have hdual : (∑ i : Fin m, w i • InnerProductSpace.toDual ℝ H (x - convexProjection (C i) x)) =
      InnerProductSpace.toDual ℝ H (x - simProjOp C w x) := by
    ext v; rw [← hvec]; simp [InnerProductSpace.toDual_apply_apply]
  have hfn : (∑ i : Fin m, fun z : H ↦ w i • VariationalAnalysis.halfInfDistSq (C i) z) =
      fun z : H ↦ ∑ i : Fin m, w i * VariationalAnalysis.halfInfDistSq (C i) z := by ext z; simp
  rwa [hfn, hdual] at hsum_fd

/-- Exact variational characterization of fixed points of the simultaneous projection operator:
for nonempty, closed, convex sets $C_i$ and convex weights $w_i \ge 0$ with $\sum_i w_i = 1$,
$\mathrm{Fix}(\sum_i w_i P_{C_i}) = \mathrm{Argmin}_{x \in H}\, f(x)$. -/
theorem fixedPoints_simProjOp_eq_argminOn_proximityFn {m : ℕ} {C : Fin m → Set H}
    {w : Fin m → ℝ} (hCne : ∀ i, (C i).Nonempty) (hCcl : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex ℝ (C i)) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin m, w i = 1) :
    Function.fixedPoints (simProjOp C w) = argminOn (proximityFn C w) Set.univ := by
  ext x
  rw [← zero_mem_subdiff_iff_mem_argminOn,
    subdiff_eq_singleton_of_hasGradientAt (convexOn_proximityFn hCne hCcl hCconv hw0)
      (hasGradientAt_proximityFn hCne hCcl hCconv hw1 x),
    Set.mem_singleton_iff, Function.mem_fixedPoints_iff]
  exact ⟨fun hx ↦ by rw [hx, sub_self], fun h0 ↦ (sub_eq_zero.mp h0.symm).symm⟩

private lemma isRelaxedFirmlyNonexpansive_one_convexProjection {C : Set H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) :
    IsRelaxedFirmlyNonexpansive 1 (convexProjection C) :=
  ⟨⟨zero_le_one, one_le_two⟩, convexProjection C,
    isFirmlyNonexpansive_convexProjection hCne hCcl hCconv, by ext x; simp [krasnoselskiiAvg_apply]⟩

/-- Weak convergence of the simultaneous projection method (`lam k ∈ Set.Icc ε (2 - ε)`) to a
global minimizer of the proximity function `proximityFn C (inducedWeight ωBar)`. -/
theorem simProj_tendsto_weak {m : ℕ} {C : Fin m → Set H} {ωBar : (Fin 1 → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m)
    (hCne : ∀ i, (C i).Nonempty) (hCcl : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex ℝ (C i))
    (hω_pos : ∀ t : Fin 1 → Fin m, 0 < ωBar t) (hω_sum : ∑ t : Fin 1 → Fin m, ωBar t = 1)
    (harg : (argminOn (proximityFn C (inducedWeight ωBar)) Set.univ).Nonempty)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε)) (x₀ : H) :
    ∃ xStar ∈ argminOn (proximityFn C (inducedWeight ωBar)) Set.univ,
      Tendsto (fun k ↦ toWeakSpace ℝ H
          (gdsaSeq (fun i ↦ convexProjection (C i)) simStringLen (simStrings m)
            (fun _ ↦ ωBar) lam x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hw0 : ∀ i, 0 ≤ inducedWeight ωBar i := fun i ↦ (hω_pos (unitString i)).le
  have hw1 : ∑ i : Fin m, inducedWeight ωBar i = 1 := (sum_inducedWeight ωBar).trans hω_sum
  have hfix_eq := fixedPoints_simProjOp_eq_argminOn_proximityFn hCne hCcl hCconv hw0 hw1
  have hfix : (Function.fixedPoints
      (simultaneousOp (fun i ↦ convexProjection (C i)) (inducedWeight ωBar))).Nonempty := by
    rwa [← simProjOp_def, hfix_eq]
  have hlam' : ∀ k, lam k ∈
      Set.Icc ε (1 + gdsaRho (fun _ : Fin m ↦ (1 : ℝ)) simStringLen - ε) := fun k ↦ by
    rw [gdsaRho_ones_simStringLen hm]; simpa [show (1 : ℝ) + 1 - ε = 2 - ε by ring] using hlam k
  obtain ⟨xStar, hxStar, hlim⟩ := simGDSA_tendsto_weak hm (fun _ ↦ zero_lt_one)
    (fun i ↦ isRelaxedFirmlyNonexpansive_one_convexProjection (hCne i) (hCcl i) (hCconv i))
    hω_pos hω_sum hfix hε hlam' x₀
  rw [← simProjOp_def, hfix_eq] at hxStar; exact ⟨xStar, hxStar, hlim⟩

/-- Strong convergence of the simultaneous projection method (`lam k ∈ Set.Icc ε (2 - ε)`) to a
global minimizer of `proximityFn C (inducedWeight ωBar)` when `simProjOp C (inducedWeight ωBar)`
is approximately shrinking. -/
theorem simProj_tendsto_strong {m : ℕ} {C : Fin m → Set H} {ωBar : (Fin 1 → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m)
    (hCne : ∀ i, (C i).Nonempty) (hCcl : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex ℝ (C i))
    (hω_pos : ∀ t : Fin 1 → Fin m, 0 < ωBar t) (hω_sum : ∑ t : Fin 1 → Fin m, ωBar t = 1)
    (harg : (argminOn (proximityFn C (inducedWeight ωBar)) Set.univ).Nonempty)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (h_shr : IsApproxShrinking (simProjOp C (inducedWeight ωBar))) (x₀ : H) :
    ∃ xStar ∈ argminOn (proximityFn C (inducedWeight ωBar)) Set.univ,
      Tendsto (gdsaSeq (fun i ↦ convexProjection (C i)) simStringLen (simStrings m)
          (fun _ ↦ ωBar) lam x₀)
        atTop (𝓝 xStar) := by
  let U : Fin m → H → H := fun i ↦ convexProjection (C i)
  have hw0 : ∀ i, 0 ≤ inducedWeight ωBar i := fun i ↦ (hω_pos (unitString i)).le
  have hw1 : ∑ i : Fin m, inducedWeight ωBar i = 1 := (sum_inducedWeight ωBar).trans hω_sum
  have hfix_eq := fixedPoints_simProjOp_eq_argminOn_proximityFn hCne hCcl hCconv hw0 hw1
  have hC_ne : (limsupFixedSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar)).Nonempty := by
    rwa [limsupFixedSet_simStrings, ← simProjOp_def, hfix_eq]
  have hlam' : ∀ k, lam k ∈
      Set.Icc ε (1 + gdsaRho (fun _ : Fin m ↦ (1 : ℝ)) simStringLen - ε) := fun k ↦ by
    rw [gdsaRho_ones_simStringLen hm]; simpa [show (1 : ℝ) + 1 - ε = 2 - ε by ring] using hlam k
  have hop := opLimsupSet_simStrings U ωBar
  have h_shr' : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar),
      IsApproxShrinking T := fun T hT ↦ by
    rw [hop, Set.mem_singleton_iff] at hT; rwa [hT, ← simProjOp_def]
  have h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (simStrings m k) ωBar))
      Function.fixedPoints := by
    rw [hop]; exact isBoundedlyRegular_singleton _ (by rwa [← limsupFixedSet_simStrings U ωBar])
  obtain ⟨xStar, hxStar, hlim⟩ := gdsaSeq_tendsto_strong (U := U) (q := simStringLen)
    (Ω := simStrings m) (ω := fun _ ↦ ωBar) hm (fun _ ↦ zero_lt_one)
    (fun i ↦ isRelaxedFirmlyNonexpansive_one_convexProjection (hCne i) (hCcl i) (hCconv i))
    (fun _ ↦ zero_lt_one) ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    (fun _ t _ ↦ hω_pos t) (fun _ ↦ hω_sum) hC_ne (isLimsupAdmissible_simStrings U ωBar)
    hε hlam' h_shr' h_reg x₀
  rw [limsupFixedSet_simStrings, ← simProjOp_def, hfix_eq] at hxStar
  exact ⟨xStar, hxStar, hlim⟩

end HilbertSimultaneousProjection

end SimultaneousProjection

/-! ### Part C: Inconsistent Parallel Hyperplanes in $\mathbb{R}^2$ with Linear Objective -/

section ParallelHyperplanesLinear

/-- Explicit vector constructor `(a, b)ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
/-- Definitional equality for `vec2`. -/
theorem vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl
/-- First coordinate of `vec2 a b`. -/
@[simp, grind =] theorem vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl
/-- Second coordinate of `vec2 a b`. -/
@[simp, grind =] theorem vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl
/-- Coordinate decomposition of any `u : EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_vec2 (u : EuclideanSpace ℝ (Fin 2)) : u = vec2 (u 0) (u 1) := by
  ext i; fin_cases i <;> rfl
/-- `vec2 0 0` is the zero vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
/-- Coordinatewise addition for `vec2`. -/
@[simp] theorem vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by ext i; fin_cases i <;> rfl
/-- Coordinatewise subtraction for `vec2`. -/
@[simp] theorem vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by ext i; fin_cases i <;> rfl
/-- Coordinatewise negation for `vec2`. -/
@[simp] theorem vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := by ext i; fin_cases i <;> rfl
/-- Coordinatewise scalar multiplication for `vec2`. -/
@[simp] theorem vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := by
  ext i; fin_cases i <;> rfl
/-- Euclidean inner product of two `vec2` vectors. -/
@[simp] theorem inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
/-- Squared Euclidean norm of `vec2 a b`. -/
theorem norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring
/-- Euclidean norm of a vertical vector `vec2 0 b`. -/
@[simp] theorem norm_vec2_zero_left (b : ℝ) : ‖vec2 0 b‖ = |b| := by
  have hsq : ‖vec2 0 b‖ ^ 2 = |b| ^ 2 := by rw [norm_sq_vec2, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma sum_vec2_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, vec2 0 (f i)) = vec2 0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, vec2_add, add_zero]

private lemma vec2_zero_eq_smul (t : ℝ) : vec2 0 t = t • vec2 0 1 := by
  rw [vec2_smul, mul_zero, mul_one]

private lemma continuous_vec2_zero : Continuous (fun t : ℝ ↦ vec2 0 t) := by
  rw [show (fun t : ℝ ↦ vec2 0 t) = fun t : ℝ ↦ t • vec2 0 1 from funext vec2_zero_eq_smul]
  exact continuous_id.smul continuous_const

/-- Right vertical hyperplane $C_1 = \{u \in \mathbb{R}^2 \mid u_1 = 1\}$. -/
def parallelHyperplanePos : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 = 1}
/-- Definitional equality for `parallelHyperplanePos`. -/
theorem parallelHyperplanePos_def :
    parallelHyperplanePos = {u : EuclideanSpace ℝ (Fin 2) | u 0 = 1} := rfl
/-- Membership characterization for `parallelHyperplanePos`. -/
@[simp, grind =] theorem mem_parallelHyperplanePos_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ parallelHyperplanePos ↔ u 0 = 1 := Iff.rfl
/-- Left vertical hyperplane $C_2 = \{u \in \mathbb{R}^2 \mid u_1 = -1\}$. -/
def parallelHyperplaneNeg : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 = -1}
/-- Definitional equality for `parallelHyperplaneNeg`. -/
theorem parallelHyperplaneNeg_def :
    parallelHyperplaneNeg = {u : EuclideanSpace ℝ (Fin 2) | u 0 = -1} := rfl
/-- Membership characterization for `parallelHyperplaneNeg`. -/
@[simp, grind =] theorem mem_parallelHyperplaneNeg_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ parallelHyperplaneNeg ↔ u 0 = -1 := Iff.rfl
/-- Two-set family $![C_1, C_2]$ of parallel vertical hyperplanes in $\mathbb{R}^2$. -/
def parallelHyperplanes : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![parallelHyperplanePos, parallelHyperplaneNeg]
/-- Definitional equality for `parallelHyperplanes`. -/
theorem parallelHyperplanes_def :
    parallelHyperplanes = ![parallelHyperplanePos, parallelHyperplaneNeg] := rfl
/-- First hyperplane `parallelHyperplanes 0 = parallelHyperplanePos`. -/
@[simp] theorem parallelHyperplanes_zero : parallelHyperplanes 0 = parallelHyperplanePos := rfl
/-- Second hyperplane `parallelHyperplanes 1 = parallelHyperplaneNeg`. -/
@[simp] theorem parallelHyperplanes_one : parallelHyperplanes 1 = parallelHyperplaneNeg := rfl
/-- Uniform string weight $\overline{\omega}(t) = 2^{-1}$ on
$(\mathrm{Fin}\,1 \to \mathrm{Fin}\,2)$. -/
noncomputable def uniformSimWeight : (Fin 1 → Fin 2) → ℝ := fun _ ↦ 2⁻¹
/-- Definitional equality for `uniformSimWeight`. -/
theorem uniformSimWeight_def : uniformSimWeight = fun _ ↦ (2⁻¹ : ℝ) := rfl
/-- Pointwise evaluation of `uniformSimWeight`. -/
@[simp, grind =] theorem uniformSimWeight_apply (t : Fin 1 → Fin 2) : uniformSimWeight t = 2⁻¹ :=
  rfl
/-- Induced operator weight of `uniformSimWeight` equals $2^{-1}$ for each index. -/
@[simp] theorem inducedWeight_uniformSimWeight (i : Fin 2) :
    inducedWeight uniformSimWeight i = 2⁻¹ := rfl
/-- The uniform string weights on $(\mathrm{Fin}\,1 \to \mathrm{Fin}\,2)$ sum to `1`. -/
theorem sum_uniformSimWeight : ∑ t : Fin 1 → Fin 2, uniformSimWeight t = 1 := by
  rw [← sum_inducedWeight, Fin.sum_univ_two]; norm_num
/-- Linear objective $\phi(u) = -u_2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def linearNegCoordObj (u : EuclideanSpace ℝ (Fin 2)) : ℝ := -u 1
/-- Definitional equality for `linearNegCoordObj`. -/
theorem linearNegCoordObj_def :
    linearNegCoordObj = fun u : EuclideanSpace ℝ (Fin 2) ↦ -u 1 := rfl
/-- Pointwise evaluation of `linearNegCoordObj`. -/
@[simp, grind =] theorem linearNegCoordObj_apply (u : EuclideanSpace ℝ (Fin 2)) :
    linearNegCoordObj u = -u 1 := rfl
/-- Nonemptiness of `parallelHyperplanePos`. -/
theorem parallelHyperplanePos_nonempty : parallelHyperplanePos.Nonempty := ⟨vec2 1 0, rfl⟩
/-- Closedness of `parallelHyperplanePos`. -/
theorem isClosed_parallelHyperplanePos : IsClosed parallelHyperplanePos :=
  isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
/-- Convexity of `parallelHyperplanePos`. -/
theorem convex_parallelHyperplanePos : Convex ℝ parallelHyperplanePos := by
  intro u hu v hv a b _ _ hab
  simp only [mem_parallelHyperplanePos_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
  rw [hu, hv, mul_one, mul_one, hab]
/-- Nonemptiness of `parallelHyperplaneNeg`. -/
theorem parallelHyperplaneNeg_nonempty : parallelHyperplaneNeg.Nonempty := ⟨vec2 (-1) 0, rfl⟩
/-- Closedness of `parallelHyperplaneNeg`. -/
theorem isClosed_parallelHyperplaneNeg : IsClosed parallelHyperplaneNeg :=
  isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
/-- Convexity of `parallelHyperplaneNeg`. -/
theorem convex_parallelHyperplaneNeg : Convex ℝ parallelHyperplaneNeg := by
  intro u hu v hv a b _ _ hab
  simp only [mem_parallelHyperplaneNeg_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
  rw [hu, hv]; linarith
/-- Every member of `parallelHyperplanes` is nonempty. -/
theorem parallelHyperplanes_nonempty (i : Fin 2) : (parallelHyperplanes i).Nonempty := by
  fin_cases i
  · exact parallelHyperplanePos_nonempty
  · exact parallelHyperplaneNeg_nonempty
/-- Every member of `parallelHyperplanes` is closed. -/
theorem isClosed_parallelHyperplanes (i : Fin 2) : IsClosed (parallelHyperplanes i) := by
  fin_cases i
  · exact isClosed_parallelHyperplanePos
  · exact isClosed_parallelHyperplaneNeg
/-- Every member of `parallelHyperplanes` is convex. -/
theorem convex_parallelHyperplanes (i : Fin 2) : Convex ℝ (parallelHyperplanes i) := by
  fin_cases i
  · exact convex_parallelHyperplanePos
  · exact convex_parallelHyperplaneNeg
/-- Disjointness $C_1 \cap C_2 = \emptyset$ of the two parallel hyperplanes. -/
theorem parallelHyperplanePos_inter_neg_eq_empty :
    parallelHyperplanePos ∩ parallelHyperplaneNeg = ∅ := by
  ext u
  simp only [Set.mem_inter_iff, mem_parallelHyperplanePos_iff, mem_parallelHyperplaneNeg_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; linarith
/-- Inconsistency of the parallel hyperplane projection operators:
$\bigcap_{i=0}^1 \mathrm{Fix}(P_{C_i}) = \emptyset$. -/
theorem iInter_fixedPoints_parallelHyperplanes_eq_empty :
    (⋂ i : Fin 2, Function.fixedPoints (convexProjection (parallelHyperplanes i))) = ∅ := by
  ext u; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]; intro hall
  have h0 : u ∈ parallelHyperplanePos := by
    have := hall 0
    rwa [parallelHyperplanes_zero, fixedPoints_convexProjection parallelHyperplanePos_nonempty
      isClosed_parallelHyperplanePos convex_parallelHyperplanePos] at this
  have h1 : u ∈ parallelHyperplaneNeg := by
    have := hall 1
    rwa [parallelHyperplanes_one, fixedPoints_convexProjection parallelHyperplaneNeg_nonempty
      isClosed_parallelHyperplaneNeg convex_parallelHyperplaneNeg] at this
  exact (Set.ext_iff.mp parallelHyperplanePos_inter_neg_eq_empty u).mp ⟨h0, h1⟩

/-- Projection operator family $i \mapsto P_{C_i}$ onto `parallelHyperplanes`. -/
noncomputable abbrev parallelProjOp :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ convexProjection (parallelHyperplanes i)

/-- Unperturbed simultaneous-projection trajectory on `parallelHyperplanes` with $\lambda_k = 1$. -/
noncomputable abbrev parallelGDSASeq (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) :=
  gdsaSeq parallelProjOp simStringLen (simStrings 2) (fun _ ↦ uniformSimWeight) (fun _ ↦ (1 : ℝ)) x₀
/-- Superiorized simultaneous-projection trajectory on `parallelHyperplanes` ($\lambda_k = 1$). -/
noncomputable abbrev parallelSupSeq (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℕ → ℕ)
    (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2) :=
  supGDSASeq parallelProjOp simStringLen (simStrings 2) (fun _ ↦ uniformSimWeight)
    (fun _ ↦ (1 : ℝ)) φ N β sel y₀

/-- Explicit metric projection onto `parallelHyperplanePos`: $P_{C_1}(u) = (1, u_2)ᵀ$. -/
@[simp] theorem convexProjection_parallelHyperplanePos (u : EuclideanSpace ℝ (Fin 2)) :
    convexProjection parallelHyperplanePos u = vec2 1 (u 1) := by
  refine (convexProjection_eq_iff_inner_le_zero parallelHyperplanePos_nonempty
    isClosed_parallelHyperplanePos convex_parallelHyperplanePos u (vec2 1 (u 1))).mpr ⟨rfl, ?_⟩
  intro w hw; rw [eq_vec2 u, eq_vec2 w, mem_parallelHyperplanePos_iff.mp hw]; simp
/-- Explicit metric projection onto `parallelHyperplaneNeg`: $P_{C_2}(u) = (-1, u_2)ᵀ$. -/
@[simp] theorem convexProjection_parallelHyperplaneNeg (u : EuclideanSpace ℝ (Fin 2)) :
    convexProjection parallelHyperplaneNeg u = vec2 (-1) (u 1) := by
  refine (convexProjection_eq_iff_inner_le_zero parallelHyperplaneNeg_nonempty
    isClosed_parallelHyperplaneNeg convex_parallelHyperplaneNeg u (vec2 (-1) (u 1))).mpr ⟨rfl, ?_⟩
  intro w hw; rw [eq_vec2 u, eq_vec2 w, mem_parallelHyperplaneNeg_iff.mp hw]; simp
/-- Simultaneous projection operator onto `parallelHyperplanes` with uniform weights maps
$u$ to $(0, u_2)ᵀ$. -/
theorem simProjOp_parallelHyperplanes_apply (u : EuclideanSpace ℝ (Fin 2)) :
    simProjOp parallelHyperplanes (inducedWeight uniformSimWeight) u = vec2 0 (u 1) := by
  rw [simProjOp_apply, Fin.sum_univ_two]
  simp only [inducedWeight_uniformSimWeight, parallelHyperplanes_zero, parallelHyperplanes_one,
    convexProjection_parallelHyperplanePos, convexProjection_parallelHyperplaneNeg,
    vec2_smul, vec2_add]
  congr 1 <;> ring
/-- String-averaging operator for `parallelHyperplanes` with `simStrings 2 k` and
`uniformSimWeight` maps $u$ to $(0, u_2)ᵀ$. -/
theorem stringAvgOp_parallelHyperplanes_apply (k : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight u = vec2 0 (u 1) := by
  rw [stringAvgOp_simStrings_eq_simultaneousOp, ← simProjOp_def,
    simProjOp_parallelHyperplanes_apply]
/-- Fixed-point set of `simProjOp parallelHyperplanes (inducedWeight uniformSimWeight)` is
`{u | u 0 = 0}`. -/
theorem fixedPoints_parallelHyperplanes_eq :
    Function.fixedPoints (simProjOp parallelHyperplanes (inducedWeight uniformSimWeight)) =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0} := by
  ext u; rw [Function.mem_fixedPoints_iff, simProjOp_parallelHyperplanes_apply, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by simpa using (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h).symm,
    fun hu0 ↦ by nth_rw 2 [eq_vec2 u]; rw [hu0]⟩
/-- Minimizer set of `proximityFn parallelHyperplanes (inducedWeight uniformSimWeight)` is
`{u | u 0 = 0}`. -/
theorem argminOn_proximityFn_parallelHyperplanes_eq :
    argminOn (proximityFn parallelHyperplanes (inducedWeight uniformSimWeight)) Set.univ =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0} := by
  rw [← fixedPoints_simProjOp_eq_argminOn_proximityFn parallelHyperplanes_nonempty
    isClosed_parallelHyperplanes convex_parallelHyperplanes (fun _ ↦ by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num), fixedPoints_parallelHyperplanes_eq]
/-- Asymptotic fixed-point set `limsupFixedSet` for the parallel hyperplane string-averaging
sequence is `{u | u 0 = 0}`. -/
theorem limsupFixedSet_parallelHyperplanes_eq :
    limsupFixedSet (fun k ↦ stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight) =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0} := by
  rw [limsupFixedSet_simStrings, ← simProjOp_def, fixedPoints_parallelHyperplanes_eq]

private lemma parallelProjOp_gdsa_props :
    (∀ i, IsRelaxedFirmlyNonexpansive 1 (parallelProjOp i)) ∧
    (∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight),
      IsApproxShrinking T) ∧
    IsBoundedlyRegular (opLimsupSet (fun k ↦
      stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)) Function.fixedPoints ∧
    (∀ _ : ℕ, (1 : ℝ) ∈ Set.Icc (2⁻¹ : ℝ)
      (1 + gdsaRho (fun _ : Fin 2 ↦ (1 : ℝ)) simStringLen - 2⁻¹)) := by
  have hU : ∀ i, IsRelaxedFirmlyNonexpansive 1 (parallelProjOp i) := fun i ↦
    isRelaxedFirmlyNonexpansive_one_convexProjection (parallelHyperplanes_nonempty i)
      (isClosed_parallelHyperplanes i) (convex_parallelHyperplanes i)
  have hop := opLimsupSet_simStrings parallelProjOp uniformSimWeight
  refine ⟨hU, fun T hT ↦ ?_, (by
    rw [hop]; exact isBoundedlyRegular_singleton _
      ⟨0, by rw [← simProjOp_def, fixedPoints_parallelHyperplanes_eq]; simp⟩), fun _ ↦ ?_⟩
  · rw [hop, Set.mem_singleton_iff] at hT; rw [hT]
    have hne : IsNonexpansive (simultaneousOp parallelProjOp (inducedWeight uniformSimWeight)) := by
      rw [← stringAvgOp_simStrings_eq_simultaneousOp parallelProjOp uniformSimWeight 0]
      exact isNonexpansive_stringAvgOp (q := simStringLen) (Ω := simStrings 2)
        (ω := fun _ ↦ uniformSimWeight) zero_lt_two (fun _ ↦ zero_lt_one) hU
        (fun _ ↦ zero_lt_one) ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
        (fun _ _ _ ↦ by norm_num [uniformSimWeight]) (fun _ ↦ sum_uniformSimWeight) 0
    exact isApproxShrinking_of_finiteDimensional hne.isQuasiNonexpansive hne.continuous
  · rw [gdsaRho_ones_simStringLen zero_lt_two]; constructor <;> norm_num

/-- Continuity of `linearNegCoordObj`. -/
theorem continuous_linearNegCoordObj : Continuous linearNegCoordObj :=
  (PiLp.continuous_apply 2 _ 1).neg
/-- Global convexity of `linearNegCoordObj`. -/
theorem convexOn_linearNegCoordObj : ConvexOn ℝ Set.univ linearNegCoordObj := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [linearNegCoordObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
/-- Convex subdifferential of `linearNegCoordObj` at every $u \in \mathbb{R}^2$ is
`{vec2 0 (-1)}`. -/
theorem subdiff_linearNegCoordObj (u : EuclideanSpace ℝ (Fin 2)) :
    subdiff linearNegCoordObj u = {vec2 0 (-1)} := by
  ext g; rw [mem_subdiff_iff, Set.mem_singleton_iff]; constructor
  · intro hg
    have htest := hg (u + (g - vec2 0 (-1)))
    rw [add_sub_cancel_left, show linearNegCoordObj (u + (g - vec2 0 (-1))) -
        linearNegCoordObj u = ⟪vec2 0 (-1), g - vec2 0 (-1)⟫_ℝ by
      nth_rw 2 [eq_vec2 g]; simp [linearNegCoordObj_apply]] at htest
    have hnorm : ‖g - vec2 0 (-1)‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]; linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (g - vec2 0 (-1))]))
  · rintro rfl y; rw [eq_vec2 y, eq_vec2 u]; simp [linearNegCoordObj_apply]
/-- Every inner superiorized GDSA direction vector for `linearNegCoordObj` equals `vec2 0 1`. -/
theorem supGDSAVec_parallel_linear_eq {N : ℕ → ℕ} (β : ∀ k, Fin (N k) → ℝ)
    {sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsel : IsSubgradSelection linearNegCoordObj sel)
    (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)) (n : Fin (N k)) :
    supGDSAVec linearNegCoordObj (β k) (sel k) y n = vec2 0 1 := by
  rw [supGDSAVec_apply]
  let z := supGDSAInner linearNegCoordObj (β k ∘ Fin.castLE n.isLt.le)
    (sel k ∘ Fin.castLE n.isLt.le) y
  have hmem : sel k n z = vec2 0 (-1) := by
    have := hsel k n z; rwa [subdiff_linearNegCoordObj, Set.mem_singleton_iff] at this
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ subdiff linearNegCoordObj z := by
    rw [subdiff_linearNegCoordObj, Set.mem_singleton_iff]
    intro h0; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; norm_num at h1
  rw [supGDSADir_of_zero_notMem h0_not, hmem, norm_vec2_zero_left]; norm_num
/-- Unperturbed simultaneous-projection trajectory on `parallelHyperplanes` from `0` with
$\lambda_k = 1$ stays identically at `0`. -/
theorem gdsaSeq_parallel_eq_zero (k : ℕ) : parallelGDSASeq 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [parallelGDSASeq]
    rw [gdsaSeq_succ_krasnoselskiiAvg, show gdsaSeq parallelProjOp simStringLen (simStrings 2)
      (fun _ ↦ uniformSimWeight) (fun _ ↦ (1 : ℝ)) 0 k = 0 from ih,
      krasnoselskiiAvg_apply, stringAvgOp_parallelHyperplanes_apply]; simp
/-- Superiorized simultaneous-projection trajectory on `parallelHyperplanes` with
`linearNegCoordObj` from `0` satisfies $y^k = (0, \sum_{i < k} \sum_n \beta_{i,n})ᵀ$. -/
theorem supGDSASeq_parallel_linear_eq {N : ℕ → ℕ} (β : ∀ k, Fin (N k) → ℝ)
    {sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsel : IsSubgradSelection linearNegCoordObj sel) (k : ℕ) :
    parallelSupSeq linearNegCoordObj N β sel 0 k =
      vec2 0 (∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only [parallelSupSeq]
    rw [supGDSASeq_succ_krasnoselskiiAvg]
    let yk := parallelSupSeq linearNegCoordObj N β sel 0 k
    have hsum : (∑ n : Fin (N k), β k n • supGDSAVec linearNegCoordObj (β k) (sel k) yk n) =
        vec2 0 (∑ n : Fin (N k), β k n) := by
      have hterm : ∀ n : Fin (N k),
          β k n • supGDSAVec linearNegCoordObj (β k) (sel k) yk n = vec2 0 (β k n) := fun n ↦ by
        rw [supGDSAVec_parallel_linear_eq β hsel, vec2_smul, mul_zero, mul_one]
      simp_rw [hterm]; exact sum_vec2_zero Finset.univ (β k)
    change krasnoselskiiAvg 1 (stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)
      (yk + ∑ n : Fin (N k), β k n • supGDSAVec linearNegCoordObj (β k) (sel k) yk n) = _
    rw [hsum, show yk = vec2 0 (∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n) from ih,
      vec2_add, add_zero, krasnoselskiiAvg_apply, stringAvgOp_parallelHyperplanes_apply,
      Finset.sum_range_succ]; simp
/-- Exact distance $\|y^k - x^k\| = \sum_{i < k} \sum_n \beta_{i,n}$ for the parallel hyperplane
example with `linearNegCoordObj`. -/
theorem norm_supGDSASeq_sub_gdsaSeq_parallel_linear {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hsel : IsSubgradSelection linearNegCoordObj sel) (k : ℕ) :
    ‖parallelSupSeq linearNegCoordObj N β sel 0 k - parallelGDSASeq 0 k‖ =
      ∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n := by
  rw [supGDSASeq_parallel_linear_eq β hsel k, gdsaSeq_parallel_eq_zero k, sub_zero,
    norm_vec2_zero_left]
  exact abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun n _ ↦ (hβ_pos i n).le)
/-- Strict distance growth $\|y^k - x^k\| < \|y^{k+1} - x^{k+1}\|$ at every step $k \in \mathbb{N}$
for the parallel hyperplane example with `linearNegCoordObj`. -/
theorem norm_supGDSASeq_sub_gdsaSeq_parallel_linear_lt {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hsel : IsSubgradSelection linearNegCoordObj sel) (k : ℕ) :
    ‖parallelSupSeq linearNegCoordObj N β sel 0 k - parallelGDSASeq 0 k‖ <
      ‖parallelSupSeq linearNegCoordObj N β sel 0 (k + 1) - parallelGDSASeq 0 (k + 1)‖ := by
  rw [norm_supGDSASeq_sub_gdsaSeq_parallel_linear hβ_pos hsel k,
    norm_supGDSASeq_sub_gdsaSeq_parallel_linear hβ_pos hsel (k + 1), Finset.sum_range_succ]
  linarith [Finset.sum_pos (fun n (_ : n ∈ Finset.univ) ↦ hβ_pos k n)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN k)))]
/-- Exact inner-product evaluation and sufficient-condition inequality for the parallel hyperplane
example with `linearNegCoordObj`: the inner product equals
$-\left(\sum_{i < k} \sum_n \beta_{i,n}\right)\left(\sum_n \beta_{k,n}\right) \le 0 =
\langle y^k - x^k, x^k - S_k(x^k)\rangle$ ($k \in \mathbb{N}$), strictly negative for $k \ge 1$. -/
theorem inner_parallel_linear_eq_and_le {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hsel : IsSubgradSelection linearNegCoordObj sel) (k : ℕ) :
    let yk := parallelSupSeq linearNegCoordObj N β sel 0 k
    let xk := parallelGDSASeq 0 k
    let vk := supGDSAVec linearNegCoordObj (β k) (sel k) yk
    let Sk := krasnoselskiiAvg (1 : ℝ)
      (stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)
    ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N k), β k n • vk n)⟫_ℝ =
        -((∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n) * (∑ n : Fin (N k), β k n)) ∧
      ⟪yk - xk, xk - Sk xk⟫_ℝ = 0 ∧
      ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N k), β k n • vk n)⟫_ℝ ≤ ⟪yk - xk, xk - Sk xk⟫_ℝ ∧
      (1 ≤ k → ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N k), β k n • vk n)⟫_ℝ < 0) := by
  intro yk xk vk Sk
  have hx0 : xk = 0 := gdsaSeq_parallel_eq_zero k
  have hSk_xk : Sk xk = 0 := by
    change krasnoselskiiAvg 1 (stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight) xk = 0
    rw [hx0, krasnoselskiiAvg_apply, stringAvgOp_parallelHyperplanes_apply]; simp
  have hyk1_eq : Sk (yk + ∑ n : Fin (N k), β k n • vk n) =
      vec2 0 ((∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n) + ∑ n : Fin (N k), β k n) := by
    have hsucc : Sk (yk + ∑ n : Fin (N k), β k n • vk n) =
        parallelSupSeq linearNegCoordObj N β sel 0 (k + 1) :=
      (supGDSASeq_succ_krasnoselskiiAvg parallelProjOp simStringLen (simStrings 2)
        (fun _ ↦ uniformSimWeight) (fun _ ↦ (1 : ℝ)) linearNegCoordObj N β sel 0 k).symm
    rw [hsucc, supGDSASeq_parallel_linear_eq β hsel (k + 1), Finset.sum_range_succ]
  have hlhs : ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N k), β k n • vk n)⟫_ℝ =
      -((∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n) * (∑ n : Fin (N k), β k n)) := by
    rw [hSk_xk, sub_zero, hyk1_eq, show yk = _ from supGDSASeq_parallel_linear_eq β hsel k,
      vec2_sub, inner_vec2]; ring
  have hrhs : ⟪yk - xk, xk - Sk xk⟫_ℝ = 0 := by rw [hSk_xk, hx0, sub_self, inner_zero_right]
  have hsum_k_pos := Finset.sum_pos (fun n (_ : n ∈ Finset.univ) ↦ hβ_pos k n)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN k)))
  have hpref_nonneg : 0 ≤ ∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun n _ ↦ (hβ_pos i n).le
  refine ⟨hlhs, hrhs, by rw [hlhs, hrhs]; nlinarith [mul_nonneg hpref_nonneg hsum_k_pos.le],
    fun hk ↦ ?_⟩
  rw [hlhs]
  have h0_pos := Finset.sum_pos (fun n (_ : n ∈ Finset.univ) ↦ hβ_pos 0 n)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN 0)))
  have hpref_pos := lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (f := fun i ↦ ∑ n : Fin (N i), β i n)
      (fun i _ ↦ Finset.sum_nonneg fun n _ ↦ (hβ_pos i n).le) (Finset.mem_range.mpr hk))
  nlinarith [mul_pos hpref_pos hsum_k_pos]
/-- Strong convergence and strict objective reduction for the parallel hyperplane example with
`linearNegCoordObj`: $x^k \to 0$, $y^k \to (0, L)ᵀ$, and $\phi(0, L) = -L < 0 = \phi(0)$. -/
theorem parallel_linear_tendsto_and_strict_superiorization {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection linearNegCoordObj sel) :
    let L : ℝ := ∑' k : ℕ, ∑ n : Fin (N k), β k n
    0 < L ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        limsupFixedSet (fun k ↦ stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight) ∧
      vec2 0 L ∈
        limsupFixedSet (fun k ↦ stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight) ∧
      Tendsto (parallelGDSASeq 0) atTop (𝓝 0) ∧
      Tendsto (parallelSupSeq linearNegCoordObj N β sel 0) atTop (𝓝 (vec2 0 L)) ∧
      linearNegCoordObj (vec2 0 L) = -L ∧ linearNegCoordObj 0 = 0 ∧
      linearNegCoordObj (vec2 0 L) < linearNegCoordObj 0 := by
  intro L
  have h0_pos := Finset.sum_pos (fun n (_ : n ∈ Finset.univ) ↦ hβ_pos 0 n)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN 0)))
  have hL_pos : 0 < L := lt_of_lt_of_le h0_pos
    (hβ_sum.le_tsum 0 fun k _ ↦ Finset.sum_nonneg fun n _ ↦ (hβ_pos k n).le)
  refine ⟨hL_pos, by rw [limsupFixedSet_parallelHyperplanes_eq]; simp,
    by rw [limsupFixedSet_parallelHyperplanes_eq]; simp,
    tendsto_const_nhds.congr fun k ↦ (gdsaSeq_parallel_eq_zero k).symm,
    ((continuous_vec2_zero.tendsto L).comp hβ_sum.hasSum.tendsto_sum_nat).congr fun k ↦
      (supGDSASeq_parallel_linear_eq β hsel k).symm,
    by simp, by simp, by simp [hL_pos]⟩
/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the genuinely inconsistent parallel
hyperplane problem ($\bigcap_i \mathrm{Fix}(U_i) = \emptyset$) achieving $\phi(y^*) < \phi(x^*)$. -/
theorem inconsistent_parallel_hyperplanes_nonvacuity :
    ∃ (m : ℕ) (α : Fin m → ℝ)
      (U : Fin m → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m)) (ω : ∀ k, (Fin (q k) → Fin m) → ℝ)
      (lam : ℕ → ℝ) (ε : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
      (sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ y₀ xStar yStar : EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℕ),
      (⋂ i : Fin m, Function.fixedPoints (U i)) = ∅ ∧
      0 < m ∧ (∀ i, 0 < α i) ∧ (∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i)) ∧
      (∀ k, 0 < q k) ∧ BddAbove (Set.range q) ∧
      (∀ k, ∀ t ∈ Ω k, 0 < ω k t) ∧ (∀ k, ∑ t ∈ Ω k, ω k t = 1) ∧
      (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty ∧
      IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)) ∧
      0 < ε ∧ (∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε)) ∧
      (∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T) ∧
      IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k))) Function.fixedPoints ∧
      ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧
      (∀ k, 0 < N k) ∧ (∀ k n, 0 < β k n) ∧ Summable (fun k ↦ ∑ n : Fin (N k), β k n) ∧
      IsSubgradSelection φ sel ∧
      xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)) ∧
      yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)) ∧
      Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
      Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar) ∧
      StrictMono γ ∧
      (∀ k : ℕ,
        let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
        let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
        let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
        ‖yk - xk‖ ≤
          ‖krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
              (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n) -
            krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k))) xk‖) ∧
      (∀ k : ℕ,
        let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
        let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
        let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
        let Sk := krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
        ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n)⟫_ℝ ≤
          ⟪yk - xk, xk - Sk xk⟫_ℝ) ∧
      φ yStar < φ xStar := by
  let N : ℕ → ℕ := fun _ ↦ 1
  let β : ∀ k, Fin (N k) → ℝ := fun k _ ↦ (2⁻¹ : ℝ) ^ (k + 1)
  let sel := canonicalSubgradSelection linearNegCoordObj N
  have hsel := isSubgradSelection_canonicalSubgradSelection convexOn_linearNegCoordObj
    continuous_linearNegCoordObj N
  have hN : ∀ k, 0 < N k := fun _ ↦ zero_lt_one
  have hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n := fun k _ ↦ by positivity
  have hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n) := by
    rw [show (fun k ↦ ∑ n : Fin (N k), β k n) = fun k : ℕ ↦ 2⁻¹ * (2⁻¹ : ℝ) ^ k by
      ext k; simp [N, β, pow_succ']]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2⁻¹
  obtain ⟨_, hx_mem, hy_mem, hx_lim, hy_lim, _, _, hφ_lt⟩ :=
    parallel_linear_tendsto_and_strict_superiorization hN hβ_pos hβ_sum hsel
  obtain ⟨hU, h_shr, h_reg, hlam⟩ := parallelProjOp_gdsa_props
  have hinner := fun k ↦ (inner_parallel_linear_eq_and_le hN hβ_pos hsel k).2.2.1
  exact ⟨2, fun _ ↦ 1, parallelProjOp, simStringLen, simStrings 2, fun _ ↦ uniformSimWeight,
    fun _ ↦ 1, 2⁻¹, linearNegCoordObj, N, β, sel, 0, 0, 0,
    vec2 0 (∑' k : ℕ, ∑ n : Fin (N k), β k n), id,
    iInter_fixedPoints_parallelHyperplanes_eq_empty, zero_lt_two, fun _ ↦ zero_lt_one, hU,
    fun _ ↦ zero_lt_one, ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩,
    fun _ _ _ ↦ by norm_num [uniformSimWeight], fun _ ↦ sum_uniformSimWeight,
    ⟨0, hx_mem⟩, isLimsupAdmissible_simStrings parallelProjOp uniformSimWeight,
    by norm_num, hlam, h_shr, h_reg, convexOn_linearNegCoordObj, continuous_linearNegCoordObj,
    hN, hβ_pos, hβ_sum, hsel, hx_mem, hy_mem, hx_lim, hy_lim, strictMono_id,
    fun k ↦ norm_sub_le_of_inner_sub_le (hinner k), hinner, hφ_lt⟩

end ParallelHyperplanesLinear

/-! ### Part D: General $C^1$ Convex Objectives on Parallel Hyperplanes -/

section ParallelHyperplanesC1

private lemma abs_coord_one_le_norm (u : EuclideanSpace ℝ (Fin 2)) : |u 1| ≤ ‖u‖ :=
  (sq_le_sq.mp (by nth_rw 2 [eq_vec2 u]; rw [norm_sq_vec2]; nlinarith [sq_nonneg (u 0)] :
    (u 1) ^ 2 ≤ ‖u‖ ^ 2)).trans_eq (abs_of_nonneg (norm_nonneg u))

private lemma sum_coord_one {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2)) :
    (∑ i ∈ s, f i) 1 = ∑ i ∈ s, f i 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma abs_sum_sub_coord_le {n : ℕ} (s : Finset (Fin n)) {b : Fin n → ℝ}
    {v : Fin n → EuclideanSpace ℝ (Fin 2)} (hb : ∀ i, 0 ≤ b i) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |∑ i ∈ s, b i * v i 1| ≤ ∑ i : Fin n, b i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg hb))
  rw [abs_mul, abs_of_nonneg (hb i)]
  exact mul_le_of_le_one_right (hb i) ((abs_coord_one_le_norm (v i)).trans (hv i))

private lemma supGDSASeq_parallel_succ_eq (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let yk := parallelSupSeq φ N β sel y₀ k
    parallelSupSeq φ N β sel y₀ (k + 1) =
      vec2 0 (yk 1 + ∑ n : Fin (N k), β k n * supGDSAVec φ (β k) (sel k) yk n 1) := by
  intro yk; dsimp only [parallelSupSeq]
  rw [supGDSASeq_succ_krasnoselskiiAvg, krasnoselskiiAvg_apply,
    stringAvgOp_parallelHyperplanes_apply, sub_self, zero_smul, zero_add, one_smul]
  change vec2 0 ((yk + ∑ n : Fin (N k), β k n • supGDSAVec φ (β k) (sel k) yk n) 1) = _
  rw [PiLp.add_apply, sum_coord_one]; simp [PiLp.smul_apply, smul_eq_mul]

private lemma supGDSASeq_parallel_zero_coord_eq_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ)
    (sel : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    parallelSupSeq φ N β sel 0 k 0 = 0 := by
  induction k with
  | zero => simp
  | succ k _ => rw [supGDSASeq_parallel_succ_eq]; simp

/-- Full Section 3 conclusion bundle for a $C^1$ convex objective $\phi$ on `parallelHyperplanes`:
vertical-axis confinement, monotonicity of $y^k_2$, strict norm growth, inner-product bound, and
strong convergence $y^k \to y^*$ with $\phi(y^*) \le \phi(0)$. -/
abbrev parallelC1Guarantee (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℕ → ℕ)
    (β : ∀ k, Fin (N k) → ℝ) : Prop :=
  let y := parallelSupSeq φ N β (gradSubgradSelection φ N) 0
  let x := parallelGDSASeq 0
  (∀ k : ℕ, y k 0 = 0) ∧
    ((gradient φ 0 1 < 0 → ∀ k : ℕ, 0 ≤ y k 1) ∧ (gradient φ 0 1 > 0 → ∀ k : ℕ, y k 1 ≤ 0)) ∧
    (∀ k : ℕ, ‖y k - x k‖ < ‖y (k + 1) - x (k + 1)‖) ∧
    (∀ k : ℕ,
      let vk := supGDSAVec φ (β k) (gradSubgradSelection φ N k) (y k)
      let Sk := krasnoselskiiAvg (1 : ℝ)
        (stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)
      ⟪y k - Sk (x k), y k - Sk (y k + ∑ n : Fin (N k), β k n • vk n)⟫_ℝ ≤
        ⟪y k - x k, x k - Sk (x k)⟫_ℝ) ∧
    ∃ yStar ∈ {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0},
      Tendsto y atTop (𝓝 yStar) ∧ φ yStar ≤ φ 0
/-- Existence of small positive summable step sizes for any globally convex $C^1$ objective $\phi$
on `EuclideanSpace ℝ (Fin 2)` with $\frac{\partial\phi}{\partial u_2}(0) \neq 0$, satisfying
$\sum_{n=1}^{N_k} \beta_{k,n} < k^{-2}$ ($k \ge 1$) together with sign preservation of
$\frac{\partial\phi}{\partial u_2}$ along vertically projected partial sums and inner points. -/
theorem exists_stepSizes_c1_parallel {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hc1 : ContDiff ℝ 1 φ) (hgrad0 : gradient φ 0 1 ≠ 0)
    {N : ℕ → ℕ} (hN : ∀ k, 0 < N k) :
    ∃ β : ∀ k, Fin (N k) → ℝ,
      (∀ k (n : Fin (N k)), 0 < β k n) ∧ Summable (fun k ↦ ∑ n : Fin (N k), β k n) ∧
      (∀ k ≥ 1, ∑ n : Fin (N k), β k n < ((k : ℝ) ^ 2)⁻¹) ∧
      (∀ k : ℕ, ∀ m ≤ N k,
        let yk := parallelSupSeq φ N β (gradSubgradSelection φ N) 0 k
        let vk := supGDSAVec φ (β k) (gradSubgradSelection φ N k) yk
        0 < gradient φ yk 1 * gradient φ (vec2 0 (yk 1 +
          ∑ i ∈ Finset.univ.filter (fun j : Fin (N k) ↦ j.val < m), β k i * vk i 1)) 1) ∧
      (∀ k : ℕ, ∀ n : Fin (N k),
        let yk := parallelSupSeq φ N β (gradSubgradSelection φ N) 0 k
        let vk := supGDSAVec φ (β k) (gradSubgradSelection φ N k) yk
        0 < gradient φ yk 1 * gradient φ (yk + ∑ j ∈ Finset.Iio n, β k j • vk j) 1) := by
  have hsel := isSubgradSelection_gradSubgradSelection hconv (hc1.differentiable one_ne_zero) N
  have hgrad_cont : Continuous (gradient φ) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous).comp
      (hc1.continuous_fderiv one_ne_zero)
  have hg_cont : Continuous (fun z ↦ gradient φ 0 1 * gradient φ z 1) :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp hgrad_cont)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp
    (hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr hgrad0)))
  have hball' : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < δ₀ → 0 < gradient φ 0 1 * gradient φ z 1 :=
    fun z hz ↦ hball (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  let a : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) ^ 2)⁻¹
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; positivity
  have ha_sum : Summable a :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun k ↦ by simp [a, one_div]
  let A : ℝ := ∑' k : ℕ, a k
  have hA_pos : 0 < A := lt_of_lt_of_le (ha_pos 0) (ha_sum.le_tsum 0 fun k _ ↦ (ha_pos k).le)
  let c : ℝ := min 1 (δ₀ / (2 * A))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hδ₀ (by positivity))
  have hcA_lt : c * A < δ₀ := by
    have h1 : c * A ≤ δ₀ / (2 * A) * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA_pos.le
    have h2 : δ₀ / (2 * A) * A = δ₀ / 2 := by field_simp [hA_pos.ne']
    linarith [half_lt_self hδ₀]
  let β : ∀ k, Fin (N k) → ℝ := fun k _ ↦ c * a k / (N k : ℝ)
  have hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n := fun k _ ↦
    div_pos (mul_pos hc_pos (ha_pos k)) (Nat.cast_pos.mpr (hN k))
  have hβ_row : ∀ k : ℕ, ∑ n : Fin (N k), β k n = c * a k := fun k ↦ by
    dsimp only [β]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hN k).ne')
  have hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n) := by
    simp_rw [hβ_row]; exact ha_sum.mul_left c
  have hβ_tsum : (∑' k : ℕ, ∑ n : Fin (N k), β k n) = c * A := by
    simp_rw [hβ_row]; exact tsum_mul_left
  have hβ_k2 : ∀ k ≥ 1, ∑ n : Fin (N k), β k n < ((k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    rw [hβ_row k]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact (mul_le_of_le_one_left (ha_pos k).le (min_le_left _ _)).trans_lt
      (inv_strictAnti₀ (sq_pos_of_pos hk_pos) (by nlinarith))
  let sel := gradSubgradSelection φ N
  let y := parallelSupSeq φ N β sel 0
  have hv_norm : ∀ k (n : Fin (N k)), ‖supGDSAVec φ (β k) (sel k) (y k) n‖ ≤ 1 := fun k n ↦ by
    rw [supGDSAVec_apply]; exact norm_supGDSADir_le_one (hsel k n _)
  have hy_bound : ∀ k : ℕ, |y k 1| ≤ ∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n := by
    intro k; induction k with
    | zero => simp [y]
    | succ k ih =>
      rw [show y (k + 1) = vec2 0 (y k 1 + ∑ n : Fin (N k), β k n *
          supGDSAVec φ (β k) (sel k) (y k) n 1) from supGDSASeq_parallel_succ_eq φ N β sel 0 k,
        vec2_apply_one, Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add ih
        (abs_sum_sub_coord_le Finset.univ (fun i ↦ (hβ_pos k i).le) (hv_norm k)))
  have hpref_lt : ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), ∑ n : Fin (N i), β i n) < δ₀ := fun k ↦
    (hβ_sum.sum_le_tsum (Finset.range (k + 1)) fun i _ ↦
      Finset.sum_nonneg fun n _ ↦ (hβ_pos i n).le).trans_lt (hβ_tsum.trans_lt hcA_lt)
  have hyk_norm : ∀ k : ℕ, ‖y k‖ = |y k 1| := fun k ↦ by
    nth_rw 1 [eq_vec2 (y k)]; rw [supGDSASeq_parallel_zero_coord_eq_zero, norm_vec2_zero_left]
  have hy_norm_lt : ∀ k : ℕ, ‖y k‖ < δ₀ := fun k ↦ by
    rw [hyk_norm k]
    have hle : ∑ i ∈ Finset.range k, ∑ n : Fin (N i), β i n ≤
        ∑ i ∈ Finset.range (k + 1), ∑ n : Fin (N i), β i n := by
      rw [Finset.sum_range_succ]
      linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦ (hβ_pos k n).le]
    exact ((hy_bound k).trans hle).trans_lt (hpref_lt k)
  refine ⟨β, hβ_pos, hβ_sum, hβ_k2, fun k m _ ↦ ?_, fun k n ↦ ?_⟩
  · have h1 := hball' (y k) (hy_norm_lt k)
    let s := ∑ i ∈ Finset.univ.filter (fun j : Fin (N k) ↦ j.val < m),
      β k i * supGDSAVec φ (β k) (sel k) (y k) i 1
    have hvec_lt : ‖vec2 0 (y k 1 + s)‖ < δ₀ := by
      rw [norm_vec2_zero_left]
      have hadd := (abs_add_le (y k 1) s).trans (add_le_add (hy_bound k)
        (abs_sum_sub_coord_le _ (fun i ↦ (hβ_pos k i).le) (hv_norm k)))
      rw [← Finset.sum_range_succ] at hadd; exact hadd.trans_lt (hpref_lt k)
    nlinarith [mul_pos h1 (hball' (vec2 0 (y k 1 + s)) hvec_lt), sq_nonneg (gradient φ 0 1)]
  · have h1 := hball' (y k) (hy_norm_lt k)
    let z := y k + ∑ j ∈ Finset.Iio n, β k j • supGDSAVec φ (β k) (sel k) (y k) j
    have hz_lt : ‖z‖ < δ₀ := by
      have hsum_le : ‖∑ j ∈ Finset.Iio n, β k j • supGDSAVec φ (β k) (sel k) (y k) j‖ ≤
          ∑ j : Fin (N k), β k j :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hβ_pos k j).le]
          exact mul_le_of_le_one_right (hβ_pos k j).le (hv_norm k j)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hβ_pos k j).le))
      have htri : ‖z‖ ≤ ∑ i ∈ Finset.range (k + 1), ∑ j : Fin (N i), β i j := by
        rw [Finset.sum_range_succ]
        exact (norm_add_le _ _).trans (by rw [hyk_norm k]; exact add_le_add (hy_bound k) hsum_le)
      exact htri.trans_lt (hpref_lt k)
    nlinarith [mul_pos h1 (hball' z hz_lt), sq_nonneg (gradient φ 0 1)]
/-- Trajectory, strict norm growth, inner-product inequality, and superiorization guarantee for a
globally convex $C^1$ objective $\phi$ on `EuclideanSpace ℝ (Fin 2)` with
$\frac{\partial\phi}{\partial u_2}(0) \neq 0$. -/
theorem c1_parallel_superiorization_guarantee {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hc1 : ContDiff ℝ 1 φ) (hgrad0 : gradient φ 0 1 ≠ 0)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsign_step : ∀ k : ℕ,
      0 < gradient φ (parallelSupSeq φ N β (gradSubgradSelection φ N) 0 k) 1 *
        gradient φ (parallelSupSeq φ N β (gradSubgradSelection φ N) 0 (k + 1)) 1)
    (hsign_inner : ∀ k : ℕ, ∀ n : Fin (N k),
      let yk := parallelSupSeq φ N β (gradSubgradSelection φ N) 0 k
      let vk := supGDSAVec φ (β k) (gradSubgradSelection φ N k) yk
      0 < gradient φ yk 1 * gradient φ (yk + ∑ j ∈ Finset.Iio n, β k j • vk j) 1) :
    parallelC1Guarantee φ N β := by
  dsimp only [parallelC1Guarantee]
  let sel := gradSubgradSelection φ N
  let y := parallelSupSeq φ N β sel 0
  let x := parallelGDSASeq 0
  have hdiff : Differentiable ℝ φ := hc1.differentiable one_ne_zero
  have hsel : IsSubgradSelection φ sel := isSubgradSelection_gradSubgradSelection hconv hdiff N
  have hy0 : ∀ k : ℕ, y k 0 = 0 := supGDSASeq_parallel_zero_coord_eq_zero φ N β sel
  have hy_vec : ∀ k : ℕ, y k = vec2 0 (y k 1) := fun k ↦ by
    nth_rw 1 [eq_vec2 (y k)]; rw [hy0 k]
  have hy_sign : ∀ k : ℕ, 0 < gradient φ 0 1 * gradient φ (y k) 1 := by
    intro k; induction k with
    | zero => exact mul_self_pos.mpr hgrad0
    | succ k ih => nlinarith [mul_pos ih (hsign_step k), sq_nonneg (gradient φ (y k) 1)]
  let Δ : ℕ → ℝ := fun k ↦ ∑ n : Fin (N k), β k n * supGDSAVec φ (β k) (sel k) (y k) n 1
  have hy_succ1 : ∀ k : ℕ, y (k + 1) 1 = y k 1 + Δ k := fun k ↦ by
    simpa [y, sel, Δ] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (supGDSASeq_parallel_succ_eq φ N β sel 0 k)
  have hΔ_sign : ∀ k : ℕ, 0 < (-gradient φ 0 1) * Δ k := fun k ↦ by
    dsimp only [Δ]; rw [Finset.mul_sum]
    refine Finset.sum_pos (fun n _ ↦ ?_)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN k)))
    let zn := y k + ∑ j ∈ Finset.Iio n, β k j • supGDSAVec φ (β k) (sel k) (y k) j
    have hzn_sign : 0 < gradient φ 0 1 * gradient φ zn 1 := by
      nlinarith [mul_pos (hy_sign k) (hsign_inner k n), sq_nonneg (gradient φ (y k) 1)]
    have hzn_ne : gradient φ zn ≠ 0 := fun h0 ↦ by
      rw [h0, PiLp.zero_apply, mul_zero] at hzn_sign; exact lt_irrefl 0 hzn_sign
    have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ subdiff φ zn := by
      rw [subdiff_eq_singleton_gradient hconv (hdiff zn), Set.mem_singleton_iff]; exact hzn_ne.symm
    have hvk1 : supGDSAVec φ (β k) (sel k) (y k) n 1 = -(‖gradient φ zn‖⁻¹ * gradient φ zn 1) := by
      rw [supGDSAVec_eq_supGDSADir]; dsimp only [sel]
      rw [gradSubgradSelection_apply, supGDSADir_of_zero_notMem h0_not, PiLp.smul_apply,
        smul_eq_mul, neg_mul]
    rw [hvk1]
    linarith [mul_pos (mul_pos (hβ_pos k n) (inv_pos.mpr (norm_pos_iff.mpr hzn_ne))) hzn_sign]
  have hsign_neg : gradient φ 0 1 < 0 → ∀ k : ℕ, 0 ≤ y k 1 ∧ 0 < Δ k := fun hlt ↦ by
    have hΔ_pos : ∀ j : ℕ, 0 < Δ j := fun j ↦ by have := hΔ_sign j; nlinarith
    intro k; refine ⟨?_, hΔ_pos k⟩; induction k with
    | zero => simp [y]
    | succ k ih => rw [hy_succ1 k]; linarith [hΔ_pos k]
  have hsign_pos : gradient φ 0 1 > 0 → ∀ k : ℕ, y k 1 ≤ 0 ∧ Δ k < 0 := fun hgt ↦ by
    have hΔ_neg : ∀ j : ℕ, Δ j < 0 := fun j ↦ by have := hΔ_sign j; nlinarith
    intro k; refine ⟨?_, hΔ_neg k⟩; induction k with
    | zero => simp [y]
    | succ k ih => rw [hy_succ1 k]; linarith [hΔ_neg k]
  have hnorm_lt : ∀ k : ℕ, ‖y k - x k‖ < ‖y (k + 1) - x (k + 1)‖ := fun k ↦ by
    dsimp only [x]
    rw [gdsaSeq_parallel_eq_zero k, gdsaSeq_parallel_eq_zero (k + 1), sub_zero, sub_zero,
      hy_vec k, hy_vec (k + 1), norm_vec2_zero_left, norm_vec2_zero_left, hy_succ1 k]
    rcases lt_or_gt_of_ne hgrad0 with hlt | hgt
    · obtain ⟨hyk_nn, hΔk_pos⟩ := hsign_neg hlt k
      rw [abs_of_nonneg hyk_nn, abs_of_nonneg (by linarith)]; linarith
    · obtain ⟨hyk_np, hΔk_neg⟩ := hsign_pos hgt k
      rw [abs_of_nonpos hyk_np, abs_of_nonpos (by linarith)]; linarith
  have hinner : ∀ k : ℕ,
      let vk := supGDSAVec φ (β k) (sel k) (y k)
      let Sk := krasnoselskiiAvg (1 : ℝ)
        (stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)
      ⟪y k - Sk (x k), y k - Sk (y k + ∑ n : Fin (N k), β k n • vk n)⟫_ℝ ≤
        ⟪y k - x k, x k - Sk (x k)⟫_ℝ := fun k ↦ by
    intro vk Sk
    have hxk : x k = 0 := gdsaSeq_parallel_eq_zero k
    have hSk_xk : Sk (x k) = 0 := by
      change krasnoselskiiAvg 1 (stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)
        (x k) = 0
      rw [hxk, krasnoselskiiAvg_apply, stringAvgOp_parallelHyperplanes_apply]; simp
    have hSk_yk : Sk (y k + ∑ n : Fin (N k), β k n • vk n) = y (k + 1) :=
      (supGDSASeq_succ_krasnoselskiiAvg parallelProjOp simStringLen (simStrings 2)
        (fun _ ↦ uniformSimWeight) (fun _ ↦ (1 : ℝ)) φ N β sel 0 k).symm
    rw [hSk_xk, hxk, sub_zero, sub_self, inner_zero_right, hSk_yk, hy_vec k, hy_vec (k + 1),
      hy_succ1 k, vec2_sub, inner_vec2]
    rcases lt_or_gt_of_ne hgrad0 with hlt | hgt
    · obtain ⟨hyk_nn, hΔk_pos⟩ := hsign_neg hlt k; nlinarith [mul_nonneg hyk_nn hΔk_pos.le]
    · obtain ⟨hyk_np, hΔk_neg⟩ := hsign_pos hgt k
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hyk_np hΔk_neg.le]
  obtain ⟨hU, h_shr, h_reg, hlam⟩ := parallelProjOp_gdsa_props
  have hC_ne : (limsupFixedSet
      (fun k ↦ stringAvgOp parallelProjOp (simStrings 2 k) uniformSimWeight)).Nonempty := by
    rw [limsupFixedSet_parallelHyperplanes_eq]; exact ⟨0, by simp⟩
  obtain ⟨xStar, _, yStar, hyStar_mem, hx_lim, hy_lim, hφ_le⟩ :=
    exists_strong_limits_and_le_of_subseq_inner_le_of_sel (U := parallelProjOp) (q := simStringLen)
      (Ω := simStrings 2) (ω := fun _ ↦ uniformSimWeight) (lam := fun _ ↦ (1 : ℝ)) (ε := 2⁻¹)
      zero_lt_two (fun _ ↦ zero_lt_one) hU (fun _ ↦ zero_lt_one)
      ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      (fun _ _ _ ↦ by norm_num [uniformSimWeight]) (fun _ ↦ sum_uniformSimWeight)
      hC_ne (isLimsupAdmissible_simStrings parallelProjOp uniformSimWeight) (by norm_num) hlam
      h_shr h_reg hc1.continuous hN hβ_pos hβ_sum hsel (x₀ := 0) (y₀ := 0) strictMono_id hinner
  have hxStar0 : xStar = 0 := tendsto_nhds_unique hx_lim
    (tendsto_const_nhds.congr fun k ↦ (gdsaSeq_parallel_eq_zero k).symm)
  rw [limsupFixedSet_parallelHyperplanes_eq] at hyStar_mem; rw [hxStar0] at hφ_le
  exact ⟨hy0, ⟨fun hlt k ↦ (hsign_neg hlt k).1, fun hgt k ↦ (hsign_pos hgt k).1⟩,
    hnorm_lt, hinner, yStar, hyStar_mem, hy_lim, hφ_le⟩
/-- Single-inner-step ($N_k = 1$) specialization: the vertical-axis sign condition alone suffices
for all trajectory, strict norm growth, inner-product, and superiorization conclusions. -/
theorem c1_parallel_one_step_superiorization_guarantee {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hc1 : ContDiff ℝ 1 φ) (hgrad0 : gradient φ 0 1 ≠ 0)
    {β : ℕ → Fin 1 → ℝ} (hβ_pos : ∀ k (n : Fin 1), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin 1, β k n))
    (hsign : ∀ k : ℕ,
      let yk := parallelSupSeq φ (fun _ ↦ 1) β (gradSubgradSelection φ (fun _ ↦ 1)) 0 k
      let vk := supGDSAVec φ (β k) (gradSubgradSelection φ (fun _ ↦ 1) k) yk
      0 < gradient φ yk 1 * gradient φ (vec2 0 (yk 1 + ∑ n : Fin 1, β k n * vk n 1)) 1) :
    parallelC1Guarantee φ (fun _ ↦ 1) β := by
  refine c1_parallel_superiorization_guarantee hconv hc1 hgrad0 (fun _ ↦ zero_lt_one)
    hβ_pos hβ_sum (fun k ↦ ?_) (fun k n ↦ ?_)
  · rw [supGDSASeq_parallel_succ_eq φ (fun _ ↦ 1) β (gradSubgradSelection φ (fun _ ↦ 1)) 0 k]
    exact hsign k
  · dsimp only
    have hn0 := Fin.eq_zero n; subst hn0
    rw [show (Finset.Iio (0 : Fin 1)) = ∅ from rfl, Finset.sum_empty, add_zero]
    have hk := hsign k; dsimp only at hk
    exact mul_self_pos.mpr fun h0 ↦ by rw [h0, zero_mul] at hk; exact lt_irrefl 0 hk
/-- Unconditional existence of small step sizes achieving `parallelC1Guarantee` for any globally
convex $C^1$ objective $\phi$ with $\frac{\partial\phi}{\partial u_2}(0) \neq 0$. -/
theorem exists_c1_parallel_superiorization_guarantee {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hc1 : ContDiff ℝ 1 φ) (hgrad0 : gradient φ 0 1 ≠ 0)
    {N : ℕ → ℕ} (hN : ∀ k, 0 < N k) :
    ∃ β : ∀ k, Fin (N k) → ℝ,
      (∀ k (n : Fin (N k)), 0 < β k n) ∧ Summable (fun k ↦ ∑ n : Fin (N k), β k n) ∧
      (∀ k ≥ 1, ∑ n : Fin (N k), β k n < ((k : ℝ) ^ 2)⁻¹) ∧ parallelC1Guarantee φ N β := by
  obtain ⟨β, hβ_pos, hβ_sum, hβ_k2, hsign_vert, hsign_inner⟩ :=
    exists_stepSizes_c1_parallel hconv hc1 hgrad0 hN
  refine ⟨β, hβ_pos, hβ_sum, hβ_k2, c1_parallel_superiorization_guarantee hconv hc1 hgrad0
    hN hβ_pos hβ_sum (fun k ↦ ?_) hsign_inner⟩
  have hm := hsign_vert k (N k) le_rfl
  rw [supGDSASeq_parallel_succ_eq φ N β (gradSubgradSelection φ N) 0 k]
  simpa only [Finset.filter_eq_self.mpr fun (j : Fin (N k)) _ ↦ j.isLt] using hm
/-- Counterexample showing that for $N_k = 2$ inner steps, the vertical-axis sign condition alone
(without sign preservation at unprojected intermediate inner points) allows exact cancellation
$y^1 = y^0 = 0$, so $\|y^1 - x^1\| = \|y^0 - x^0\|$. -/
theorem c1_parallel_counterexample_two_inner_steps :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℕ → ℕ) (β : ∀ k, Fin (N k) → ℝ),
      ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧ gradient φ 0 1 ≠ 0 ∧
      (∀ k, 0 < N k) ∧ (∀ k n, 0 < β k n) ∧ Summable (fun k ↦ ∑ n : Fin (N k), β k n) ∧
      (∀ k ≥ 1, ∑ n : Fin (N k), β k n < ((k : ℝ) ^ 2)⁻¹) ∧
      (∀ k : ℕ, ∀ m ≤ N k,
        let yk := parallelSupSeq φ N β (gradSubgradSelection φ N) 0 k
        let vk := supGDSAVec φ (β k) (gradSubgradSelection φ N k) yk
        0 < gradient φ yk 1 * gradient φ (vec2 0 (yk 1 +
          ∑ i ∈ Finset.univ.filter (fun j : Fin (N k) ↦ j.val < m), β k i * vk i 1)) 1) ∧
      ¬ (‖parallelSupSeq φ N β (gradSubgradSelection φ N) 0 0 - parallelGDSASeq 0 0‖ <
          ‖parallelSupSeq φ N β (gradSubgradSelection φ N) 0 1 - parallelGDSASeq 0 1‖) := by
  let Llin : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (60 : ℝ) • PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0 +
      (11 : ℝ) • PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 2⁻¹ * (Llin u - 11) ^ 2
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin 2), Llin u = 60 * u 0 + 11 * u 1 := fun u ↦ by
    simp [Llin]
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [φ, hL_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [sq_nonneg ((60 * x 0 + 11 * x 1) - (60 * y 0 + 11 * y 1)), mul_nonneg ha hb]
  have hc1 : ContDiff ℝ 1 φ := ContDiff.mul contDiff_const
    (ContDiff.pow (ContDiff.sub Llin.contDiff contDiff_const) 2)
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2),
      gradient φ u = (60 * u 0 + 11 * u 1 - 11) • vec2 60 11 := fun u ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    have h61 : ‖vec2 60 11‖ = 61 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [norm_sq_vec2]; norm_num)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (div_pos hc (by norm_num : (0 : ℝ) < 2 * 61 ^ 2))] with h hh
    have hh_lt : ‖h‖ < c / (2 * 61 ^ 2) := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have heq_in : ⟪vec2 60 11, h⟫_ℝ = 60 * h 0 + 11 * h 1 := by
      nth_rw 1 [eq_vec2 h]; rw [inner_vec2]
    have hcs : |60 * h 0 + 11 * h 1| ≤ 61 * ‖h‖ := by
      simpa [heq_in, h61] using abs_real_inner_le_norm (vec2 60 11) h
    rw [show φ (u + h) - φ u - ⟪(60 * u 0 + 11 * u 1 - 11) • vec2 60 11, h⟫_ℝ =
        2⁻¹ * (60 * h 0 + 11 * h 1) ^ 2 by
      simp only [φ, hL_apply, PiLp.add_apply, real_inner_smul_left, heq_in]; ring,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq_le : (60 * h 0 + 11 * h 1) ^ 2 ≤ 61 ^ 2 * ‖h‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hc_le : 2⁻¹ * 61 ^ 2 * ‖h‖ ≤ c := by
      have := mul_le_mul_of_nonneg_left hh_lt.le (by positivity : (0 : ℝ) ≤ 2⁻¹ * 61 ^ 2)
      have hring : 2⁻¹ * 61 ^ 2 * (c / (2 * 61 ^ 2)) = c / 4 := by field_simp; ring
      linarith
    nlinarith [norm_nonneg h]
  have hgrad0 : gradient φ 0 1 ≠ 0 := by rw [hgrad 0]; simp
  let N : ℕ → ℕ := fun _ ↦ 2
  let β : ∀ k, Fin (N k) → ℝ := fun k _ ↦
    if k = 0 then 22 / 61 else 8⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹
  have hN : ∀ k, 0 < N k := fun _ ↦ zero_lt_two
  have hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n := fun k _ ↦ by dsimp [β]; split_ifs <;> positivity
  have hβ_row_succ : ∀ j : ℕ, ∑ n : Fin (N (j + 1)), β (j + 1) n =
      4⁻¹ * (((j + 2 : ℝ)) ^ 2)⁻¹ := fun j ↦ by rw [Fin.sum_univ_two]; dsimp [β]; push_cast; ring
  have hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n) :=
    (summable_nat_add_iff 1).mp ((((summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 4⁻¹).congr fun j ↦ by
        rw [hβ_row_succ j]; push_cast; simp [one_div])
  have hβ_k2 : ∀ k ≥ 1, ∑ n : Fin (N k), β k n < ((k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [hβ_row_succ j]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hinv_lt : (((j + 2 : ℝ)) ^ 2)⁻¹ < (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      inv_strictAnti₀ (sq_pos_of_pos (Nat.cast_pos.mpr hk)) (by push_cast; nlinarith)
    linarith [show 0 < (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
  let sel := gradSubgradSelection φ N
  let y := parallelSupSeq φ N β sel 0
  have hnrm671 : ∀ s : ℝ, |s| = 11 → ‖s • vec2 60 11‖ = 671 := fun s hs ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [vec2_smul, norm_sq_vec2]; have : s ^ 2 = 121 := by rw [← sq_abs, hs]; norm_num
      nlinarith)
  have hv0_0 : supGDSAVec φ (β 0) (sel 0) (y 0) 0 = vec2 (60 / 61) (11 / 61) := by
    rw [supGDSAVec_eq_supGDSADir, show Finset.Iio (0 : Fin 2) = ∅ from rfl, Finset.sum_empty,
      add_zero]; change supGDSADir φ 0 (gradient φ 0) = _
    have hg0 : gradient φ 0 = (-11 : ℝ) • vec2 60 11 := by rw [hgrad 0]; simp
    have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ subdiff φ 0 := by
      rw [subdiff_eq_singleton_gradient hconv (hc1.differentiable one_ne_zero 0),
        Set.mem_singleton_iff, hg0]
      intro h; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1
    rw [supGDSADir_of_zero_notMem h0_not, hg0, hnrm671 (-11) (by norm_num)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hv0_1 : supGDSAVec φ (β 0) (sel 0) (y 0) 1 = vec2 (-60 / 61) (-11 / 61) := by
    rw [supGDSAVec_eq_supGDSADir, show Finset.Iio (1 : Fin 2) = {0} by
      ext j; fin_cases j <;> decide, Finset.sum_singleton, hv0_0]
    let z₁ : EuclideanSpace ℝ (Fin 2) := (22 / 61 : ℝ) • vec2 (60 / 61) (11 / 61)
    rw [show y 0 + β 0 0 • vec2 (60 / 61) (11 / 61) = z₁ by
      change (0 : EuclideanSpace ℝ (Fin 2)) + (22 / 61 : ℝ) • vec2 (60 / 61) (11 / 61) = z₁
      simp [z₁]]; dsimp only [sel]; rw [gradSubgradSelection_apply]
    have hgz₁ : gradient φ z₁ = (11 : ℝ) • vec2 60 11 := by
      rw [hgrad z₁]; congr 1; simp [z₁]; norm_num
    have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ subdiff φ z₁ := by
      rw [subdiff_eq_singleton_gradient hconv (hc1.differentiable one_ne_zero z₁),
        Set.mem_singleton_iff, hgz₁]
      intro h; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1
    rw [supGDSADir_of_zero_notMem h0_not, hgz₁, hnrm671 11 (by norm_num)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hy1_zero : y 1 = 0 := by
    have hsucc := supGDSASeq_parallel_succ_eq φ N β sel 0 0
    change y 1 = vec2 0 (y 0 1 + ∑ n : Fin 2, β 0 n * supGDSAVec φ (β 0) (sel 0) (y 0) n 1) at hsucc
    rw [hsucc, Fin.sum_univ_two, hv0_0, hv0_1]
    change vec2 0 (0 + ((22 / 61 : ℝ) * (11 / 61) + (22 / 61) * (-11 / 61))) = 0; norm_num
  have hnot_lt : ¬ (‖y 0 - parallelGDSASeq 0 0‖ < ‖y 1 - parallelGDSASeq 0 1‖) := by
    rw [show y 0 = 0 from rfl, hy1_zero, gdsaSeq_parallel_eq_zero 0, gdsaSeq_parallel_eq_zero 1]
    simp
  have hsel_valid := isSubgradSelection_gradSubgradSelection hconv
    (hc1.differentiable one_ne_zero) N
  have hv_norm : ∀ k (n : Fin (N k)), ‖supGDSAVec φ (β k) (sel k) (y k) n‖ ≤ 1 := fun k n ↦ by
    rw [supGDSAVec_apply]; exact norm_supGDSADir_le_one (hsel_valid k n _)
  have hy_tail : ∀ j : ℕ, |y (j + 1) 1| ≤ 4⁻¹ * (1 - ((j + 1 : ℝ))⁻¹) := by
    intro j; induction j with
    | zero => rw [hy1_zero]; norm_num
    | succ j ih =>
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hsucc := supGDSASeq_parallel_succ_eq φ N β sel 0 (j + 1)
      change y (j + 2) = _ at hsucc; rw [hsucc, vec2_apply_one]
      have hstep := (abs_sum_sub_coord_le Finset.univ (fun n ↦ (hβ_pos (j + 1) n).le)
        (hv_norm (j + 1))).trans_eq (hβ_row_succ j)
      have htele : (((j + 2 : ℝ)) ^ 2)⁻¹ ≤ ((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹ := by
        have h2 : (((j + 2 : ℝ)) ^ 2)⁻¹ ≤ (((j + 1 : ℝ) * (j + 2 : ℝ)))⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith)
        have h3 : (((j + 1 : ℝ) * (j + 2 : ℝ)))⁻¹ = ((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹ := by
          field_simp; ring
        linarith
      have hcomb : 4⁻¹ * (1 - ((j + 1 : ℝ))⁻¹) + 4⁻¹ * (((j + 2 : ℝ)) ^ 2)⁻¹ ≤
          4⁻¹ * (1 - (((j + 1 : ℕ) : ℝ) + 1)⁻¹) := by
        rw [show (((j + 1 : ℕ) : ℝ) + 1) = (j + 2 : ℝ) by push_cast; ring]; linarith
      exact (abs_add_le _ _).trans ((add_le_add ih hstep).trans hcomb)
  refine ⟨φ, N, β, hconv, hc1, hgrad0, hN, hβ_pos, hβ_sum, hβ_k2, fun k m _ ↦ ?_, hnot_lt⟩
  have hgrad_vert : ∀ t : ℝ, |t| < 1 → gradient φ (vec2 0 t) 1 < 0 := fun t ht ↦ by
    rw [hgrad (vec2 0 t)]; simp only [vec2_apply_zero, vec2_apply_one, PiLp.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp ht).2]
  rcases eq_or_ne k 0 with rfl | hk0
  · dsimp only
    have hy0_grad : gradient φ (y 0) 1 < 0 := by
      change gradient φ 0 1 < 0; rw [← vec2_zero_zero]; exact hgrad_vert 0 (by norm_num)
    have hs_lt : |y 0 1 + ∑ i ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.val < m),
        β 0 i * supGDSAVec φ (β 0) (sel 0) (y 0) i 1| < 1 := by
      rw [show y 0 1 = 0 from rfl, zero_add]
      have hle := abs_sum_sub_coord_le (Finset.univ.filter (fun j : Fin 2 ↦ j.val < m))
        (fun i ↦ (hβ_pos 0 i).le) (hv_norm 0)
      have hsum0 : ∑ i : Fin 2, β 0 i = 44 / 61 := by
        rw [Fin.sum_univ_two]; change (22 / 61 : ℝ) + 22 / 61 = 44 / 61; ring
      linarith
    exact mul_pos_of_neg_of_neg hy0_grad (hgrad_vert _ hs_lt)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    dsimp only
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hyj_lt : |y (j + 1) 1| < 4⁻¹ :=
      (hy_tail j).trans_lt (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < j + 1)])
    have hyj_grad : gradient φ (y (j + 1)) 1 < 0 := by
      rw [show y (j + 1) = vec2 0 (y (j + 1) 1) by
        nth_rw 1 [eq_vec2 (y (j + 1))]; rw [supGDSASeq_parallel_zero_coord_eq_zero]]
      exact hgrad_vert _ (hyj_lt.trans (by norm_num))
    have hstep_le : |∑ i ∈ Finset.univ.filter (fun n : Fin 2 ↦ n.val < m),
        β (j + 1) i * supGDSAVec φ (β (j + 1)) (sel (j + 1)) (y (j + 1)) i 1| ≤ 4⁻¹ := by
      refine (abs_sum_sub_coord_le _ (fun i ↦ (hβ_pos (j + 1) i).le) (hv_norm (j + 1))).trans ?_
      rw [hβ_row_succ j]
      exact mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ (j + 2 : ℝ) ^ 2))
    exact mul_pos_of_neg_of_neg hyj_grad (hgrad_vert _ ((abs_add_le _ _).trans_lt (by linarith)))

end ParallelHyperplanesC1

end Papers.arxiv_2607_26489

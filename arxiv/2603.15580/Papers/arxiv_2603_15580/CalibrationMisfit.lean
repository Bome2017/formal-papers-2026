module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leticia Becher, "A Data-Constrained
   Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine
   Complex", arXiv:2603.15580 (v1), https://arxiv.org/abs/2603.15580. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Compact

/-!
# Constrained Optimization and Volume-Weighted Calibration Misfits

This module formalizes the constrained nonlinear optimization framework, least-squares residual
objectives, candidate-pool ordering and DFO-LS pool replacement, two-tracer estuarine monthly
residual template with 3-month cyclic smoothing, and volume-weighted noise-perturbed multi-tracer
calibration misfit hierarchy on Euclidean parameter spaces `EuclideanSpace ℝ (Fin n)`. All proofs
rely solely on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.15580».constraintSet`: feasible set defined by finite inequality and
  equality constraints on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2603.15580».IsConstrainedLocalMinimizer`,
  `Papers.«arxiv-2603.15580».IsConstrainedGlobalMinimizer`: feasible Euclidean local and global
  minimizers, bridged to `IsLocalMinOn` and `IsMinOn` with compact Weierstrass attainment.
* `Papers.«arxiv-2603.15580».leastSquaresMisfit`,
  `Papers.«arxiv-2603.15580».halfLeastSquaresMisfit`: full and half-scaled squared Euclidean
  residual misfits and their equivalence for local and global constrained minimization.
* `Papers.«arxiv-2603.15580».IsOrderedCandidatePool`, `Papers.«arxiv-2603.15580».dfolsPoolUpdate`:
  non-decreasing misfit ordering of a `(p + 1)`-point DFO-LS candidate pool, worst-point
  replacement with sorted reordering, invariance of pool ordering, and monotone best-candidate
  descent (`isOrderedCandidatePool_dfolsPoolUpdate`, `dfolsPoolUpdate_best_le`,
  `dfolsPoolUpdate_best_eq_of_lt`).
* `Papers.«arxiv-2603.15580».pecMonthlyResidual`,
  `Papers.«arxiv-2603.15580».pecMonthlyResidual_nondegenerate_witness`,
  `Papers.«arxiv-2603.15580».cyclicThreeMonthAvg`: 24-component relative monthly nitrate and
  phytoplankton residual vector, zero-misfit exact-recovery characterization, non-degenerate
  positive-data witness, and 3-month backward cyclic moving average smoothing preserving annual
  sums (`sum_cyclicThreeMonthAvg_eq`) and bounds (`cyclicThreeMonthAvg_mem_Icc`).
* `Papers.«arxiv-2603.15580».regionVolumeWeight`,
  `Papers.«arxiv-2603.15580».subregionVolumeWeight`: regional and subregional volume weights and
  their partition-of-unity identities.
* `Papers.«arxiv-2603.15580».unweightedRegionalResidual`,
  `Papers.«arxiv-2603.15580».noisyWeightedRegionalResidual`,
  `Papers.«arxiv-2603.15580».weightedRegionalResidual`,
  `Papers.«arxiv-2603.15580».noisyTracerResidual`, `Papers.«arxiv-2603.15580».tracerResidual`,
  `Papers.«arxiv-2603.15580».noisyMultiTracerMisfit`,
  `Papers.«arxiv-2603.15580».multiTracerMisfit`,
  `Papers.«arxiv-2603.15580».multiTracerMisfit_nondegenerate_witness`: unweighted regional residual
  positive scaling (`unweightedRegionalResidual_smul`), multi-tracer volume-weighted calibration
  misfit hierarchy, zero-noise specialization, radical-free sum-of-squares expansion, positive
  tracer unit-rescaling invariance, exact-fit characterization, and multi-tracer witness.

## Source correspondence

* `chapterOptimization.tex` §3.1, Eq. (3.1) (`objective1constrained`) and Definition 3.1
  (`deflocalglobalmin`, lines 24–37), together with §3.4 Eqs. (3.15)–(3.17) (`Sdef`,
  `minProblem`, `ls2`, lines 179–194, 232–235) and §3.4.2 (lines 464–485) plus Appendix A.4
  Algorithm 1 (`algDFOLS`, lines 68–83) in `arXiv:2603.15580v1`.
* `chapterOptimization.tex` §3.2, Eqs. (3.2)–(3.11) (`minMisfit00`, `lqproblem`,
  `ProblemMisfit01`, lines 67–131) in `arXiv:2603.15580v1`.
* `chapterFramework.tex` §4.0, candidate-pool ordering Eq. (4.1) (`property1`, lines 22–43) and
  Example 4.1 (`exNotation`, lines 57–73) in `arXiv:2603.15580v1`.
* `chapterCalibratingEstuary.tex` §5.1 (line 8) in `arXiv:2603.15580v1`.

## Formalization notes

* In `chapterOptimization.tex` Eq. (3.10) (line 123), the noisy tracer residual
  `r_q^{\mathrm{Noise}}(\omega)` is printed with the noiseless regional residual
  `\tilde{r}_{q,j}(\omega)^2` inside the square root instead of the noisy regional residual
  `\tilde{r}_{q,j}^{\mathrm{Noise}}(\omega)^2` introduced immediately afterward in Eq. (3.11)
  (line 129). `noisyTracerResidual` uses `noisyWeightedRegionalResidual` so that observational
  noise perturbations enter `noisyMultiTracerMisfit` as intended and specialize to
  `tracerResidual` at zero noise.
-/

public section

namespace Papers.arxiv_2603_15580

/-! ### Constrained optimization feasible sets and minimizers (`chapterOptimization.tex` §3.1) -/

/-- Feasible parameter set cut out by `k` scalar inequality constraints `g ω i ≤ 0` and `ℓ`
scalar equality constraints `h ω j = 0` on Euclidean `n`-space. -/
def constraintSet {n k ℓ : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ω | (∀ i, g ω i ≤ 0) ∧ (∀ j, h ω j = 0)}

/-- Explicit set-builder characterization of `constraintSet`. -/
theorem constraintSet_def {n k ℓ : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ) :
    constraintSet g h = {ω | (∀ i, g ω i ≤ 0) ∧ (∀ j, h ω j = 0)} := by rfl

/-- Membership in `constraintSet` holds iff all inequality constraints are non-positive and all
equality constraints vanish. -/
@[simp] theorem mem_constraintSet_iff {n k ℓ : ℕ} {g : EuclideanSpace ℝ (Fin n) → Fin k → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ} {ω : EuclideanSpace ℝ (Fin n)} :
    ω ∈ constraintSet g h ↔ (∀ i, g ω i ≤ 0) ∧ (∀ j, h ω j = 0) := Iff.rfl

/-- Identically zero inequality and equality constraints cut out the entire parameter space. -/
@[simp] theorem constraintSet_zero {n k ℓ : ℕ} :
    constraintSet (0 : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
      (0 : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ) = Set.univ := by
  ext ω; simp

/-- Empty constraint index families cut out the entire Euclidean parameter space. -/
theorem constraintSet_fin_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin 0 → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin 0 → ℝ) : constraintSet g h = Set.univ := by
  ext ω; simp

/-- When every scalar constraint component is continuous, `constraintSet g h` is closed. -/
theorem isClosed_constraintSet {n k ℓ : ℕ} {g : EuclideanSpace ℝ (Fin n) → Fin k → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ} (hg : ∀ i, Continuous (fun ω ↦ g ω i))
    (hh : ∀ j, Continuous (fun ω ↦ h ω j)) : IsClosed (constraintSet g h) := by
  have heq : constraintSet g h =
      (⋂ i : Fin k, {ω | g ω i ≤ 0}) ∩ (⋂ j : Fin ℓ, {ω | h ω j = 0}) := by ext ω; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le (hg i) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_eq (hh j) continuous_const)

/-- Constrained local minimizer of `f` over `U`: `ωL ∈ U` and `f ωL ≤ f ω` on
`Metric.ball ωL ε ∩ U` for some radius `ε > 0`. -/
def IsConstrainedLocalMinimizer {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (ωL : EuclideanSpace ℝ (Fin n)) : Prop :=
  ωL ∈ U ∧ ∃ ε > 0, ∀ ω ∈ Metric.ball ωL ε ∩ U, f ωL ≤ f ω

/-- Unapplied definitional equality for `IsConstrainedLocalMinimizer`. -/
theorem isConstrainedLocalMinimizer_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsConstrainedLocalMinimizer f U =
      fun ωL ↦ ωL ∈ U ∧ ∃ ε > 0, ∀ ω ∈ Metric.ball ωL ε ∩ U, f ωL ≤ f ω := by rfl

/-- Pointwise characterization of `IsConstrainedLocalMinimizer`. -/
@[simp] theorem isConstrainedLocalMinimizer_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωL : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedLocalMinimizer f U ωL ↔
      ωL ∈ U ∧ ∃ ε > 0, ∀ ω ∈ Metric.ball ωL ε ∩ U, f ωL ≤ f ω := Iff.rfl

/-- Constrained global minimizer of `f` over `U`: `ωG ∈ U` and `f ωG ≤ f ω` for all `ω ∈ U`. -/
def IsConstrainedGlobalMinimizer {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (ωG : EuclideanSpace ℝ (Fin n)) : Prop :=
  ωG ∈ U ∧ ∀ ω ∈ U, f ωG ≤ f ω

/-- Unapplied definitional equality for `IsConstrainedGlobalMinimizer`. -/
theorem isConstrainedGlobalMinimizer_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsConstrainedGlobalMinimizer f U = fun ωG ↦ ωG ∈ U ∧ ∀ ω ∈ U, f ωG ≤ f ω := by rfl

/-- Pointwise characterization of `IsConstrainedGlobalMinimizer`. -/
@[simp] theorem isConstrainedGlobalMinimizer_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωG : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedGlobalMinimizer f U ωG ↔ ωG ∈ U ∧ ∀ ω ∈ U, f ωG ≤ f ω := Iff.rfl

/-- Equivalence between `IsConstrainedLocalMinimizer` and feasibility with `IsLocalMinOn`. -/
theorem isConstrainedLocalMinimizer_iff_isLocalMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωL : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedLocalMinimizer f U ωL ↔ ωL ∈ U ∧ IsLocalMinOn f U ωL := by
  rw [isConstrainedLocalMinimizer_iff, IsLocalMinOn, IsMinFilter,
    Metric.nhdsWithin_basis_ball.eventually_iff]

/-- Equivalence between `IsConstrainedGlobalMinimizer` and feasibility paired with `IsMinOn`. -/
theorem isConstrainedGlobalMinimizer_iff_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωG : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedGlobalMinimizer f U ωG ↔ ωG ∈ U ∧ IsMinOn f U ωG := by
  rw [isConstrainedGlobalMinimizer_iff, isMinOn_iff]

/-- Every constrained global minimizer is a constrained local minimizer. -/
theorem IsConstrainedGlobalMinimizer.isConstrainedLocalMinimizer {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ωG : EuclideanSpace ℝ (Fin n)} (hG : IsConstrainedGlobalMinimizer f U ωG) :
    IsConstrainedLocalMinimizer f U ωG := by
  rw [isConstrainedGlobalMinimizer_iff_isMinOn] at hG
  exact isConstrainedLocalMinimizer_iff_isLocalMinOn.mpr ⟨hG.1, hG.2.isLocalMinOn⟩

/-- Weierstrass attainment of a constrained global minimizer on a nonempty compact set. -/
theorem exists_isConstrainedGlobalMinimizer_of_isCompact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsCompact U) (hne : U.Nonempty) (hf : ContinuousOn f U) :
    ∃ ωG, IsConstrainedGlobalMinimizer f U ωG := by
  obtain ⟨ωG, hωG, hmin⟩ := hU.exists_isMinOn hne hf
  exact ⟨ωG, isConstrainedGlobalMinimizer_iff_isMinOn.mpr ⟨hωG, hmin⟩⟩

/-! ### Least-squares misfit, candidate pools, and PEC template (`chapterOptimization.tex` §3.4,
`chapterFramework.tex` §4.0) -/

/-- Squared Euclidean norm least-squares misfit `‖r ω‖ ^ 2` for residual map `r`. -/
noncomputable def leastSquaresMisfit {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖r ω‖ ^ 2

/-- Unapplied definitional equality for `leastSquaresMisfit`. -/
theorem leastSquaresMisfit_def {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    leastSquaresMisfit r = fun ω ↦ ‖r ω‖ ^ 2 := by rfl

/-- Evaluation of `leastSquaresMisfit` at a parameter vector `ω`. -/
@[simp] theorem leastSquaresMisfit_apply {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMisfit r ω = ‖r ω‖ ^ 2 := by rfl

/-- Half-scaled least-squares objective `(1 / 2) * ‖r ω‖ ^ 2` used in DFO-LS subproblems. -/
noncomputable def halfLeastSquaresMisfit {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖r ω‖ ^ 2

/-- Unapplied definitional equality for `halfLeastSquaresMisfit`. -/
theorem halfLeastSquaresMisfit_def {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    halfLeastSquaresMisfit r = fun ω ↦ (1 / 2 : ℝ) * ‖r ω‖ ^ 2 := by rfl

/-- Evaluation of `halfLeastSquaresMisfit` at a parameter vector `ω`. -/
@[simp] theorem halfLeastSquaresMisfit_apply {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n)) :
    halfLeastSquaresMisfit r ω = (1 / 2 : ℝ) * ‖r ω‖ ^ 2 := by rfl

/-- Coordinate sum-of-squares representation of `leastSquaresMisfit`. -/
theorem leastSquaresMisfit_eq_sum_sq {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMisfit r ω = ∑ i : Fin m, (r ω i) ^ 2 := by
  rw [leastSquaresMisfit_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The least-squares misfit is everywhere non-negative. -/
theorem leastSquaresMisfit_nonneg {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n)) :
    0 ≤ leastSquaresMisfit r ω := by
  rw [leastSquaresMisfit_apply]
  exact sq_nonneg ‖r ω‖

/-- The least-squares misfit vanishes at `ω` if and only if the residual vector `r ω` is zero. -/
theorem leastSquaresMisfit_eq_zero_iff {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ω : EuclideanSpace ℝ (Fin n)} :
    leastSquaresMisfit r ω = 0 ↔ r ω = 0 := by
  rw [leastSquaresMisfit_apply, sq_eq_zero_iff, norm_eq_zero]

/-- Any feasible parameter vector achieving zero residual is a constrained global minimizer. -/
theorem isConstrainedGlobalMinimizer_leastSquaresMisfit_of_eq_zero {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωG : EuclideanSpace ℝ (Fin n)}
    (hU : ωG ∈ U) (hr : r ωG = 0) :
    IsConstrainedGlobalMinimizer (leastSquaresMisfit r) U ωG := by
  refine isConstrainedGlobalMinimizer_iff.mpr ⟨hU, fun ω _ ↦ ?_⟩
  rw [leastSquaresMisfit_eq_zero_iff.mpr hr]
  exact leastSquaresMisfit_nonneg r ω

/-- `halfLeastSquaresMisfit` is one-half of `leastSquaresMisfit`. -/
theorem halfLeastSquaresMisfit_eq_half_leastSquaresMisfit {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : EuclideanSpace ℝ (Fin n)) :
    halfLeastSquaresMisfit r ω = (1 / 2 : ℝ) * leastSquaresMisfit r ω := by rfl

/-- Constrained global minimizers of `leastSquaresMisfit r` and `halfLeastSquaresMisfit r`
coincide on every feasible set `U`. -/
theorem isConstrainedGlobalMinimizer_leastSquaresMisfit_iff_half {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωG : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedGlobalMinimizer (leastSquaresMisfit r) U ωG ↔
      IsConstrainedGlobalMinimizer (halfLeastSquaresMisfit r) U ωG := by
  simp only [isConstrainedGlobalMinimizer_iff, leastSquaresMisfit_apply,
    halfLeastSquaresMisfit_apply]
  exact and_congr_right fun _ ↦ forall₂_congr fun ω _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Constrained local minimizers of `leastSquaresMisfit r` and `halfLeastSquaresMisfit r`
coincide on every feasible set `U`. -/
theorem isConstrainedLocalMinimizer_leastSquaresMisfit_iff_half {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ωL : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedLocalMinimizer (leastSquaresMisfit r) U ωL ↔
      IsConstrainedLocalMinimizer (halfLeastSquaresMisfit r) U ωL := by
  simp only [isConstrainedLocalMinimizer_iff, leastSquaresMisfit_apply,
    halfLeastSquaresMisfit_apply]
  refine and_congr_right fun _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun ω _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Non-decreasing misfit ordering on a `(p + 1)`-point candidate pool `Ω`: `0 ≤ f (Ω 0)` and
`f (Ω j.castSucc) ≤ f (Ω j.succ)` for all `j : Fin p`. -/
def IsOrderedCandidatePool {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ f (Ω 0) ∧ ∀ j : Fin p, f (Ω j.castSucc) ≤ f (Ω j.succ)

/-- Unapplied definitional equality for `IsOrderedCandidatePool`. -/
theorem isOrderedCandidatePool_def {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOrderedCandidatePool (p := p) f =
      fun Ω ↦ 0 ≤ f (Ω 0) ∧ ∀ j : Fin p, f (Ω j.castSucc) ≤ f (Ω j.succ) := by rfl

/-- Pointwise characterization of `IsOrderedCandidatePool`. -/
@[simp] theorem isOrderedCandidatePool_iff {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} :
    IsOrderedCandidatePool f Ω ↔
      0 ≤ f (Ω 0) ∧ ∀ j : Fin p, f (Ω j.castSucc) ≤ f (Ω j.succ) := Iff.rfl

/-- In an ordered candidate pool, `j ↦ f (Ω j)` is monotone across `Fin (p + 1)`. -/
theorem IsOrderedCandidatePool.monotone {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOrderedCandidatePool f Ω) :
    Monotone (fun j : Fin (p + 1) ↦ f (Ω j)) :=
  Fin.monotone_iff_le_succ.mpr hΩ.2

/-- Every candidate in an ordered pool has misfit at least that of the best candidate `Ω 0`. -/
theorem IsOrderedCandidatePool.best_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOrderedCandidatePool f Ω)
    (j : Fin (p + 1)) : f (Ω 0) ≤ f (Ω j) :=
  hΩ.monotone (Fin.zero_le j)

/-- Every candidate in an ordered pool has non-negative misfit. -/
theorem IsOrderedCandidatePool.nonneg {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOrderedCandidatePool f Ω)
    (j : Fin (p + 1)) : 0 ≤ f (Ω j) :=
  hΩ.1.trans (hΩ.best_le j)

/-- Every candidate in an ordered pool has misfit bounded above by `f (Ω (Fin.last p))`. -/
theorem IsOrderedCandidatePool.le_worst {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOrderedCandidatePool f Ω)
    (j : Fin (p + 1)) : f (Ω j) ≤ f (Ω (Fin.last p)) :=
  hΩ.monotone (Fin.le_last j)

/-- DFO-LS candidate-pool update (`chapterOptimization.tex` §3.4.2, Algorithm A.4): replace the
worst candidate slot `Fin.last p` with `ωNew` and reorder the `(p + 1)`-point pool in
non-decreasing order of `f`. -/
noncomputable def dfolsPoolUpdate {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (ωNew : EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) : EuclideanSpace ℝ (Fin n) :=
  Function.update Ω (Fin.last p) ωNew
    (Tuple.sort (fun i ↦ f (Function.update Ω (Fin.last p) ωNew i)) j)

/-- Unapplied definitional equality for `dfolsPoolUpdate`. -/
theorem dfolsPoolUpdate_def {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (ωNew : EuclideanSpace ℝ (Fin n)) :
    dfolsPoolUpdate f Ω ωNew = fun j ↦
      Function.update Ω (Fin.last p) ωNew
        (Tuple.sort (fun i ↦ f (Function.update Ω (Fin.last p) ωNew i)) j) := by rfl

/-- Evaluation of `dfolsPoolUpdate` at sorted pool index `j`. -/
@[simp] theorem dfolsPoolUpdate_apply {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (ωNew : EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) :
    dfolsPoolUpdate f Ω ωNew j =
      Function.update Ω (Fin.last p) ωNew
        (Tuple.sort (fun i ↦ f (Function.update Ω (Fin.last p) ωNew i)) j) := by rfl

/-- Replacing the worst pool candidate by a non-negative-misfit point `ωNew` and sorting
preserves `IsOrderedCandidatePool`. -/
theorem isOrderedCandidatePool_dfolsPoolUpdate {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} {ωNew : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOrderedCandidatePool f Ω) (hNew : 0 ≤ f ωNew) :
    IsOrderedCandidatePool f (dfolsPoolUpdate f Ω ωNew) := by
  let raw : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := Function.update Ω (Fin.last p) ωNew
  let σ : Equiv.Perm (Fin (p + 1)) := Tuple.sort (fun i ↦ f (raw i))
  have hmono : Monotone (fun j : Fin (p + 1) ↦ f (dfolsPoolUpdate f Ω ωNew j)) :=
    Tuple.monotone_sort (fun i ↦ f (raw i))
  refine isOrderedCandidatePool_iff.mpr ⟨?_, Fin.monotone_iff_le_succ.mp hmono⟩
  rw [dfolsPoolUpdate_apply]
  change 0 ≤ f (Function.update Ω (Fin.last p) ωNew (σ 0))
  by_cases h0 : σ 0 = Fin.last p
  · rw [h0, Function.update_self]
    exact hNew
  · rw [Function.update_of_ne h0]
    exact hΩ.nonneg (σ 0)

/-- When `0 < p`, the best candidate after `dfolsPoolUpdate` has misfit at most the previous
best misfit `f (Ω 0)`. -/
theorem dfolsPoolUpdate_best_le {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (ωNew : EuclideanSpace ℝ (Fin n))
    (hp : 0 < p) :
    f (dfolsPoolUpdate f Ω ωNew 0) ≤ f (Ω 0) := by
  let raw : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := Function.update Ω (Fin.last p) ωNew
  let σ : Equiv.Perm (Fin (p + 1)) := Tuple.sort (fun i ↦ f (raw i))
  have hmono : Monotone (fun j : Fin (p + 1) ↦ f (raw (σ j))) :=
    Tuple.monotone_sort (fun i ↦ f (raw i))
  have h0ne : (0 : Fin (p + 1)) ≠ Fin.last p := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hle : f (raw (σ 0)) ≤ f (raw (σ (σ⁻¹ 0))) := hmono (Fin.zero_le (σ⁻¹ 0))
  simpa [dfolsPoolUpdate_apply, raw, σ, Function.update_of_ne h0ne] using hle

/-- When `0 < p` and `Ω` is ordered, the updated best candidate misfit equals
`min (f (Ω 0)) (f ωNew)`. -/
theorem dfolsPoolUpdate_best_eq_min {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOrderedCandidatePool f Ω)
    (ωNew : EuclideanSpace ℝ (Fin n)) (hp : 0 < p) :
    f (dfolsPoolUpdate f Ω ωNew 0) = min (f (Ω 0)) (f ωNew) := by
  let raw : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := Function.update Ω (Fin.last p) ωNew
  let σ : Equiv.Perm (Fin (p + 1)) := Tuple.sort (fun i ↦ f (raw i))
  have hmono : Monotone (fun j : Fin (p + 1) ↦ f (raw (σ j))) :=
    Tuple.monotone_sort (fun i ↦ f (raw i))
  have hle_best : f (dfolsPoolUpdate f Ω ωNew 0) ≤ f (Ω 0) :=
    dfolsPoolUpdate_best_le f Ω ωNew hp
  have hle_new : f (dfolsPoolUpdate f Ω ωNew 0) ≤ f ωNew := by
    have hle := hmono (Fin.zero_le (σ⁻¹ (Fin.last p)))
    simpa [dfolsPoolUpdate_apply, raw, σ] using hle
  refine le_antisymm (le_min hle_best hle_new) ?_
  rw [dfolsPoolUpdate_apply]
  change min (f (Ω 0)) (f ωNew) ≤ f (Function.update Ω (Fin.last p) ωNew (σ 0))
  by_cases hlast : σ 0 = Fin.last p
  · rw [hlast, Function.update_self]
    exact min_le_right _ _
  · rw [Function.update_of_ne hlast]
    exact (min_le_left _ _).trans (hΩ.best_le (σ 0))

/-- If `Ω` is ordered and `f ωNew < f (Ω 0)`, then the updated best candidate achieves misfit
`f ωNew`. -/
theorem dfolsPoolUpdate_best_eq_of_lt {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} {ωNew : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOrderedCandidatePool f Ω) (hlt : f ωNew < f (Ω 0)) :
    f (dfolsPoolUpdate f Ω ωNew 0) = f ωNew := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h0 : Tuple.sort (fun i ↦ f (Function.update Ω (Fin.last 0) ωNew i)) 0 = Fin.last 0 := by
      ext; omega
    rw [dfolsPoolUpdate_apply, h0, Function.update_self]
  · rw [dfolsPoolUpdate_best_eq_min hΩ ωNew hp, min_eq_right hlt.le]

/-- Relative 24-component monthly residual vector stacking 12 monthly nitrate residuals followed
by 12 monthly phytoplankton residuals normalized by `24` times each monthly observation. -/
noncomputable def pecMonthlyResidual {n : ℕ}
    (nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ) (nObs pObs : Fin 12 → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 fun i : Fin 24 ↦
    if h : i.val < 12 then
      (nPred ω ⟨i.val, h⟩ - nObs ⟨i.val, h⟩) / (24 * nObs ⟨i.val, h⟩)
    else
      let k : Fin 12 := ⟨i.val - 12, by omega⟩
      (pPred ω k - pObs k) / (24 * pObs k)

/-- Unapplied definitional equality for `pecMonthlyResidual`. -/
theorem pecMonthlyResidual_def {n : ℕ} (nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ)
    (nObs pObs : Fin 12 → ℝ) :
    pecMonthlyResidual nPred pPred nObs pObs = fun ω ↦
      WithLp.toLp 2 fun i : Fin 24 ↦
        if h : i.val < 12 then (nPred ω ⟨i.val, h⟩ - nObs ⟨i.val, h⟩) / (24 * nObs ⟨i.val, h⟩)
        else
          let k : Fin 12 := ⟨i.val - 12, by omega⟩
          (pPred ω k - pObs k) / (24 * pObs k) := by rfl

/-- Coordinatewise piece-split formula for `pecMonthlyResidual` at any index `i : Fin 24`. -/
theorem pecMonthlyResidual_apply {n : ℕ} (nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ)
    (nObs pObs : Fin 12 → ℝ) (ω : EuclideanSpace ℝ (Fin n)) (i : Fin 24) :
    pecMonthlyResidual nPred pPred nObs pObs ω i =
      if h : i.val < 12 then (nPred ω ⟨i.val, h⟩ - nObs ⟨i.val, h⟩) / (24 * nObs ⟨i.val, h⟩)
      else
        (pPred ω ⟨i.val - 12, by omega⟩ - pObs ⟨i.val - 12, by omega⟩) /
          (24 * pObs ⟨i.val - 12, by omega⟩) := by rfl

/-- First 12 entries (`Fin.castAdd 12 k`) of `pecMonthlyResidual` give nitrate residuals. -/
@[simp] theorem pecMonthlyResidual_first12 {n : ℕ}
    (nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ) (nObs pObs : Fin 12 → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) (k : Fin 12) :
    pecMonthlyResidual nPred pPred nObs pObs ω (Fin.castAdd 12 k) =
      (nPred ω k - nObs k) / (24 * nObs k) := by
  rw [pecMonthlyResidual_apply]
  split_ifs with h
  · rfl
  · exact absurd k.isLt h

/-- Last 12 entries (`Fin.natAdd 12 k`) of `pecMonthlyResidual` give phytoplankton residuals. -/
@[simp] theorem pecMonthlyResidual_last12 {n : ℕ}
    (nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ) (nObs pObs : Fin 12 → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) (k : Fin 12) :
    pecMonthlyResidual nPred pPred nObs pObs ω (Fin.natAdd 12 k) =
      (pPred ω k - pObs k) / (24 * pObs k) := by
  rw [pecMonthlyResidual_apply]
  split_ifs with h
  · exfalso; simp at h
  · have hk : (⟨(Fin.natAdd 12 k).val - 12, by omega⟩ : Fin 12) = k := by ext; simp
    rw [hk]

/-- Decomposition of the 24-term PEC monthly least-squares misfit into nitrate and phytoplankton
12-month sums of squared relative residuals. -/
theorem leastSquaresMisfit_pecMonthlyResidual_eq {n : ℕ}
    (nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ) (nObs pObs : Fin 12 → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMisfit (pecMonthlyResidual nPred pPred nObs pObs) ω =
      (∑ k : Fin 12, ((nPred ω k - nObs k) / (24 * nObs k)) ^ 2) +
        (∑ k : Fin 12, ((pPred ω k - pObs k) / (24 * pObs k)) ^ 2) := by
  rw [leastSquaresMisfit_eq_sum_sq]
  change (∑ i : Fin (12 + 12), (pecMonthlyResidual nPred pPred nObs pObs ω i) ^ 2) = _
  rw [Fin.sum_univ_add]; simp

/-- Under positive monthly nitrate and phytoplankton observations, the PEC monthly least-squares
misfit vanishes iff all 12 nitrate and 12 phytoplankton predictions match their observations. -/
theorem leastSquaresMisfit_pecMonthlyResidual_eq_zero_iff {n : ℕ}
    {nPred pPred : EuclideanSpace ℝ (Fin n) → Fin 12 → ℝ} {nObs pObs : Fin 12 → ℝ}
    (hnObs : ∀ k : Fin 12, 0 < nObs k) (hpObs : ∀ k : Fin 12, 0 < pObs k)
    (ω : EuclideanSpace ℝ (Fin n)) :
    leastSquaresMisfit (pecMonthlyResidual nPred pPred nObs pObs) ω = 0 ↔
      (∀ k : Fin 12, nPred ω k = nObs k) ∧ (∀ k : Fin 12, pPred ω k = pObs k) := by
  rw [leastSquaresMisfit_pecMonthlyResidual_eq]
  have h1 : 0 ≤ ∑ k : Fin 12, ((nPred ω k - nObs k) / (24 * nObs k)) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ k : Fin 12, ((pPred ω k - pObs k) / (24 * pObs k)) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg h1 h2,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)]
  refine ⟨fun ⟨hN, hP⟩ ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩,
    fun ⟨hN, hP⟩ ↦ ⟨fun k _ ↦ by simp [hN k], fun k _ ↦ by simp [hP k]⟩⟩
  · have hk := sq_eq_zero_iff.mp (hN k (Finset.mem_univ k))
    have hden : (24 : ℝ) * nObs k ≠ 0 := mul_ne_zero (by norm_num) (hnObs k).ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right hden)
  · have hk := sq_eq_zero_iff.mp (hP k (Finset.mem_univ k))
    have hden : (24 : ℝ) * pObs k ≠ 0 := mul_ne_zero (by norm_num) (hpObs k).ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right hden)

/-- Non-degenerate witness on positive monthly nitrate (`10`) and phytoplankton (`5`) data
showing that `leastSquaresMisfit (pecMonthlyResidual nPred pPred nObs pObs)` vanishes at the
matching parameter vector `ωStar = ![10, 5]` and is strictly positive at `ωBad = ![12, 5]`. -/
theorem pecMonthlyResidual_nondegenerate_witness :
    let nObs : Fin 12 → ℝ := fun _ ↦ 10
    let pObs : Fin 12 → ℝ := fun _ ↦ 5
    let nPred : EuclideanSpace ℝ (Fin 2) → Fin 12 → ℝ := fun ω _ ↦ ω 0
    let pPred : EuclideanSpace ℝ (Fin 2) → Fin 12 → ℝ := fun ω _ ↦ ω 1
    let ωStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 5]
    let ωBad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12, 5]
    leastSquaresMisfit (pecMonthlyResidual nPred pPred nObs pObs) ωStar = 0 ∧
      0 < leastSquaresMisfit (pecMonthlyResidual nPred pPred nObs pObs) ωBad := by
  refine ⟨?_, ?_⟩
  · rw [leastSquaresMisfit_pecMonthlyResidual_eq]
    simp
  · rw [leastSquaresMisfit_pecMonthlyResidual_eq]
    simp
    norm_num

/-- Backward 3-month cyclic moving average `(x k + x (k - 1) + x (k - 2)) / 3` on monthly
series `x : Fin 12 → ℝ` (`chapterCalibratingEstuary.tex` §5.1). -/
noncomputable def cyclicThreeMonthAvg (x : Fin 12 → ℝ) (k : Fin 12) : ℝ :=
  (x k + x (k - 1) + x (k - 2)) / 3

/-- Unapplied definitional equality for `cyclicThreeMonthAvg`. -/
theorem cyclicThreeMonthAvg_def (x : Fin 12 → ℝ) :
    cyclicThreeMonthAvg x = fun k ↦ (x k + x (k - 1) + x (k - 2)) / 3 := by rfl

/-- Evaluation of `cyclicThreeMonthAvg` at month index `k : Fin 12`. -/
@[simp] theorem cyclicThreeMonthAvg_apply (x : Fin 12 → ℝ) (k : Fin 12) :
    cyclicThreeMonthAvg x k = (x k + x (k - 1) + x (k - 2)) / 3 := by rfl

/-- The 3-month cyclic moving average preserves the annual 12-month sum. -/
theorem sum_cyclicThreeMonthAvg_eq (x : Fin 12 → ℝ) :
    ∑ k : Fin 12, cyclicThreeMonthAvg x k = ∑ k : Fin 12, x k := by
  simp only [cyclicThreeMonthAvg_apply, ← Finset.sum_div, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin 12, x (k - 1) = ∑ k : Fin 12, x k :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin 12)) x
  have h2 : ∑ k : Fin 12, x (k - 2) = ∑ k : Fin 12, x k :=
    Equiv.sum_comp (Equiv.subRight (2 : Fin 12)) x
  rw [h1, h2]
  ring

/-- The 3-month cyclic moving average of a constant monthly series equals that constant. -/
theorem cyclicThreeMonthAvg_const (c : ℝ) (k : Fin 12) :
    cyclicThreeMonthAvg (fun _ ↦ c) k = c := by
  rw [cyclicThreeMonthAvg_apply]
  ring

/-- If every monthly value lies in `[a, b]`, then so does its 3-month cyclic moving average. -/
theorem cyclicThreeMonthAvg_mem_Icc {x : Fin 12 → ℝ} {a b : ℝ}
    (hx : ∀ j : Fin 12, x j ∈ Set.Icc a b) (k : Fin 12) :
    cyclicThreeMonthAvg x k ∈ Set.Icc a b := by
  obtain ⟨ha0, hb0⟩ := hx k
  obtain ⟨ha1, hb1⟩ := hx (k - 1)
  obtain ⟨ha2, hb2⟩ := hx (k - 2)
  rw [cyclicThreeMonthAvg_apply, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-! ### Volume-weighted noise-perturbed multi-tracer misfit (`chapterOptimization.tex` §3.2) -/

/-- Absolute pointwise misfit `|pred ω - obs|` between a scalar prediction and observation. -/
def pointwiseTracerMisfit {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ) (obs : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |pred ω - obs|

/-- Unapplied definitional equality for `pointwiseTracerMisfit`. -/
theorem pointwiseTracerMisfit_def {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ) (obs : ℝ) :
    pointwiseTracerMisfit pred obs = fun ω ↦ |pred ω - obs| := by rfl

/-- Evaluation of `pointwiseTracerMisfit` at `ω`. -/
@[simp] theorem pointwiseTracerMisfit_apply {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    pointwiseTracerMisfit pred obs ω = |pred ω - obs| := by rfl

/-- Non-negativity of `pointwiseTracerMisfit`. -/
theorem pointwiseTracerMisfit_nonneg {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ) (obs : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : 0 ≤ pointwiseTracerMisfit pred obs ω := by
  rw [pointwiseTracerMisfit_apply]; exact abs_nonneg _

/-- `pointwiseTracerMisfit` vanishes iff the prediction equals the observation. -/
theorem pointwiseTracerMisfit_eq_zero_iff {n : ℕ} {pred : EuclideanSpace ℝ (Fin n) → ℝ}
    {obs : ℝ} {ω : EuclideanSpace ℝ (Fin n)} :
    pointwiseTracerMisfit pred obs ω = 0 ↔ pred ω = obs := by
  rw [pointwiseTracerMisfit_apply, abs_eq_zero, sub_eq_zero]

/-- Noise-perturbed pointwise misfit `|pred ω - (obs + noise)|`. -/
def noisyPointwiseTracerMisfit {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |pred ω - (obs + noise)|

/-- Unapplied definitional equality for `noisyPointwiseTracerMisfit`. -/
theorem noisyPointwiseTracerMisfit_def {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : ℝ) :
    noisyPointwiseTracerMisfit pred obs noise = fun ω ↦ |pred ω - (obs + noise)| := by rfl

/-- Evaluation of `noisyPointwiseTracerMisfit` at `ω`. -/
@[simp] theorem noisyPointwiseTracerMisfit_apply {n : ℕ} (pred : EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyPointwiseTracerMisfit pred obs noise ω = |pred ω - (obs + noise)| := by rfl

/-- At zero noise, `noisyPointwiseTracerMisfit` coincides with `pointwiseTracerMisfit`. -/
@[simp] theorem noisyPointwiseTracerMisfit_zero_noise {n : ℕ}
    (pred : EuclideanSpace ℝ (Fin n) → ℝ) (obs : ℝ) :
    noisyPointwiseTracerMisfit pred obs 0 = pointwiseTracerMisfit pred obs := by ext ω; simp

/-- Unweighted regional residual `√(∑ i, |pred i ω - obs i| ^ 2)` over `ℓ` subregions. -/
noncomputable def unweightedRegionalResidual {n ℓ : ℕ}
    (pred : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ) (obs : Fin ℓ → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ i : Fin ℓ, pointwiseTracerMisfit (pred i) (obs i) ω ^ 2)

/-- Unapplied definitional equality for `unweightedRegionalResidual`. -/
theorem unweightedRegionalResidual_def {n ℓ : ℕ} (pred : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : Fin ℓ → ℝ) :
    unweightedRegionalResidual pred obs =
      fun ω ↦ Real.sqrt (∑ i : Fin ℓ, pointwiseTracerMisfit (pred i) (obs i) ω ^ 2) := by rfl

/-- Evaluation of `unweightedRegionalResidual` at `ω`. -/
@[simp] theorem unweightedRegionalResidual_apply {n ℓ : ℕ}
    (pred : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ) (obs : Fin ℓ → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    unweightedRegionalResidual pred obs ω =
      Real.sqrt (∑ i : Fin ℓ, pointwiseTracerMisfit (pred i) (obs i) ω ^ 2) := by rfl

/-- `unweightedRegionalResidual` vanishes iff every subregion prediction matches observation. -/
theorem unweightedRegionalResidual_eq_zero_iff {n ℓ : ℕ}
    {pred : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ} {obs : Fin ℓ → ℝ}
    {ω : EuclideanSpace ℝ (Fin n)} :
    unweightedRegionalResidual pred obs ω = 0 ↔ ∀ i : Fin ℓ, pred i ω = obs i := by
  rw [unweightedRegionalResidual_apply,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  exact pointwiseTracerMisfit_eq_zero_iff.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))

/-- Positive homogeneity of `unweightedRegionalResidual` under non-negative scalar rescaling
`0 ≤ c`: `unweightedRegionalResidual (c • pred) (c • obs) ω` equals
`c * unweightedRegionalResidual pred obs ω`. Unlike `noisyWeightedRegionalResidual_smul`, the
unweighted residual scales linearly with tracer units rather than being scale-invariant. -/
theorem unweightedRegionalResidual_smul {n ℓ : ℕ}
    (pred : Fin ℓ → EuclideanSpace ℝ (Fin n) → ℝ) (obs : Fin ℓ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (ω : EuclideanSpace ℝ (Fin n)) :
    unweightedRegionalResidual (c • pred) (c • obs) ω =
      c * unweightedRegionalResidual pred obs ω := by
  rw [unweightedRegionalResidual_apply, unweightedRegionalResidual_apply]
  have hsum : (∑ i : Fin ℓ, pointwiseTracerMisfit ((c • pred) i) ((c • obs) i) ω ^ 2) =
      c ^ 2 * ∑ i : Fin ℓ, pointwiseTracerMisfit (pred i) (obs i) ω ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, pointwiseTracerMisfit_apply, sq_abs]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Regional volume fraction `V j / ∑ j', V j'` of region `j` relative to total domain volume. -/
noncomputable def regionVolumeWeight {lRegions : ℕ} (V : Fin lRegions → ℝ)
    (j : Fin lRegions) : ℝ :=
  V j / ∑ j' : Fin lRegions, V j'

/-- Unapplied definitional equality for `regionVolumeWeight`. -/
theorem regionVolumeWeight_def {lRegions : ℕ} (V : Fin lRegions → ℝ) :
    regionVolumeWeight V = fun j ↦ V j / ∑ j' : Fin lRegions, V j' := by rfl

/-- Evaluation of `regionVolumeWeight` at region `j`. -/
@[simp] theorem regionVolumeWeight_apply {lRegions : ℕ} (V : Fin lRegions → ℝ)
    (j : Fin lRegions) : regionVolumeWeight V j = V j / ∑ j' : Fin lRegions, V j' := by rfl

/-- Subregional volume fraction `Vsub i / Vj` inside a parent region of volume `Vj`. -/
noncomputable def subregionVolumeWeight {ℓ : ℕ} (Vsub : Fin ℓ → ℝ) (Vj : ℝ) (i : Fin ℓ) : ℝ :=
  Vsub i / Vj

/-- Unapplied definitional equality for `subregionVolumeWeight`. -/
theorem subregionVolumeWeight_def {ℓ : ℕ} (Vsub : Fin ℓ → ℝ) (Vj : ℝ) :
    subregionVolumeWeight Vsub Vj = fun i ↦ Vsub i / Vj := by rfl

/-- Evaluation of `subregionVolumeWeight` at subregion `i`. -/
@[simp] theorem subregionVolumeWeight_apply {ℓ : ℕ} (Vsub : Fin ℓ → ℝ) (Vj : ℝ) (i : Fin ℓ) :
    subregionVolumeWeight Vsub Vj i = Vsub i / Vj := by rfl

/-- Partition-of-unity identity for regional volume weights when total volume is positive. -/
theorem sum_regionVolumeWeight_eq_one {lRegions : ℕ} {V : Fin lRegions → ℝ}
    (hV : 0 < ∑ j : Fin lRegions, V j) :
    ∑ j : Fin lRegions, regionVolumeWeight V j = 1 := by
  simp only [regionVolumeWeight_apply, ← Finset.sum_div]
  exact div_self hV.ne'

/-- Partition-of-unity identity for subregional volume weights partitioning positive `Vj`. -/
theorem sum_subregionVolumeWeight_eq_one {ℓ : ℕ} {Vsub : Fin ℓ → ℝ} {Vj : ℝ}
    (hVj : 0 < Vj) (hsum : Vj = ∑ i : Fin ℓ, Vsub i) :
    ∑ i : Fin ℓ, subregionVolumeWeight Vsub Vj i = 1 := by
  simp only [subregionVolumeWeight_apply, ← Finset.sum_div, ← hsum]
  exact div_self hVj.ne'

/-- Noise-perturbed, volume-weighted, observation-mean-normalized regional residual in region `j`.
-/
noncomputable def noisyWeightedRegionalResidual {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (regionVolumeWeight V j) *
    (Real.sqrt (∑ i : Fin (lSub j),
        noisyPointwiseTracerMisfit (pred j i) (obs j i) (noise j i) ω ^ 2 *
          subregionVolumeWeight (Vsub j) (V j) i) /
      (∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i))

/-- Unapplied definitional equality for `noisyWeightedRegionalResidual`. -/
theorem noisyWeightedRegionalResidual_def {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : ∀ j, Fin (lSub j) → ℝ) :
    noisyWeightedRegionalResidual V Vsub pred obs noise = fun j ω ↦
      Real.sqrt (regionVolumeWeight V j) *
        (Real.sqrt (∑ i : Fin (lSub j),
            noisyPointwiseTracerMisfit (pred j i) (obs j i) (noise j i) ω ^ 2 *
              subregionVolumeWeight (Vsub j) (V j) i) /
          (∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i)) := by rfl

/-- Evaluation of `noisyWeightedRegionalResidual` at region `j` and parameter `ω`. -/
@[simp] theorem noisyWeightedRegionalResidual_apply {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyWeightedRegionalResidual V Vsub pred obs noise j ω =
      Real.sqrt (regionVolumeWeight V j) *
        (Real.sqrt (∑ i : Fin (lSub j),
            noisyPointwiseTracerMisfit (pred j i) (obs j i) (noise j i) ω ^ 2 *
              subregionVolumeWeight (Vsub j) (V j) i) /
          (∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i)) := by rfl

/-- Noiseless volume-weighted, observation-mean-normalized regional residual in region `j`. -/
noncomputable def weightedRegionalResidual {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  noisyWeightedRegionalResidual V Vsub pred obs (fun _ _ ↦ 0) j ω

/-- Unapplied definitional equality for `weightedRegionalResidual`. -/
theorem weightedRegionalResidual_def {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ) :
    weightedRegionalResidual V Vsub pred obs =
      noisyWeightedRegionalResidual V Vsub pred obs (fun _ _ ↦ 0) := by rfl

/-- Zero-noise specialization of `noisyWeightedRegionalResidual` to `weightedRegionalResidual`. -/
theorem noisyWeightedRegionalResidual_zero_noise {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyWeightedRegionalResidual V Vsub pred obs (fun _ _ ↦ 0) j ω =
      weightedRegionalResidual V Vsub pred obs j ω := by rfl

/-- Explicit noiseless formula for `weightedRegionalResidual`. -/
@[simp] theorem weightedRegionalResidual_apply {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) :
    weightedRegionalResidual V Vsub pred obs j ω =
      Real.sqrt (regionVolumeWeight V j) *
        (Real.sqrt (∑ i : Fin (lSub j),
            pointwiseTracerMisfit (pred j i) (obs j i) ω ^ 2 *
              subregionVolumeWeight (Vsub j) (V j) i) /
          (∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i)) := by
  simp [weightedRegionalResidual_def]

/-- Noise-perturbed global residual for a single tracer across all `lRegions` regions. -/
noncomputable def noisyTracerResidual {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ j : Fin lRegions, noisyWeightedRegionalResidual V Vsub pred obs noise j ω ^ 2)

/-- Unapplied definitional equality for `noisyTracerResidual`. -/
theorem noisyTracerResidual_def {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : ∀ j, Fin (lSub j) → ℝ) :
    noisyTracerResidual V Vsub pred obs noise = fun ω ↦
      Real.sqrt (∑ j : Fin lRegions,
        noisyWeightedRegionalResidual V Vsub pred obs noise j ω ^ 2) := by rfl

/-- Evaluation of `noisyTracerResidual` at parameter `ω`. -/
@[simp] theorem noisyTracerResidual_apply {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    noisyTracerResidual V Vsub pred obs noise ω =
      Real.sqrt (∑ j : Fin lRegions,
        noisyWeightedRegionalResidual V Vsub pred obs noise j ω ^ 2) := by rfl

/-- Noiseless global residual for a single tracer across all `lRegions` regions. -/
noncomputable def tracerResidual {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ j : Fin lRegions, weightedRegionalResidual V Vsub pred obs j ω ^ 2)

/-- Unapplied definitional equality for `tracerResidual`. -/
theorem tracerResidual_def {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ) :
    tracerResidual V Vsub pred obs = fun ω ↦
      Real.sqrt (∑ j : Fin lRegions, weightedRegionalResidual V Vsub pred obs j ω ^ 2) := by rfl

/-- Evaluation of `tracerResidual` at parameter `ω`. -/
@[simp] theorem tracerResidual_apply {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    tracerResidual V Vsub pred obs ω =
      Real.sqrt (∑ j : Fin lRegions, weightedRegionalResidual V Vsub pred obs j ω ^ 2) := by rfl

/-- Zero-noise specialization of `noisyTracerResidual` to `tracerResidual`. -/
theorem noisyTracerResidual_zero_noise {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    noisyTracerResidual V Vsub pred obs (fun _ _ ↦ 0) ω = tracerResidual V Vsub pred obs ω := by
  rfl

/-- Noise-perturbed multi-tracer least-squares misfit across `lTracers` tracers. -/
noncomputable def noisyMultiTracerMisfit {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ q : Fin lTracers, noisyTracerResidual V Vsub (pred q) (obs q) (noise q) ω ^ 2

/-- Unapplied definitional equality for `noisyMultiTracerMisfit`. -/
theorem noisyMultiTracerMisfit_def {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) :
    noisyMultiTracerMisfit V Vsub pred obs noise = fun ω ↦
      ∑ q : Fin lTracers, noisyTracerResidual V Vsub (pred q) (obs q) (noise q) ω ^ 2 := by rfl

/-- Evaluation of `noisyMultiTracerMisfit` at parameter `ω`. -/
@[simp] theorem noisyMultiTracerMisfit_apply {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyMultiTracerMisfit V Vsub pred obs noise ω =
      ∑ q : Fin lTracers, noisyTracerResidual V Vsub (pred q) (obs q) (noise q) ω ^ 2 := by rfl

/-- Noiseless multi-tracer least-squares misfit across `lTracers` tracers. -/
noncomputable def multiTracerMisfit {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ q : Fin lTracers, tracerResidual V Vsub (pred q) (obs q) ω ^ 2

/-- Unapplied definitional equality for `multiTracerMisfit`. -/
theorem multiTracerMisfit_def {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) :
    multiTracerMisfit V Vsub pred obs =
      fun ω ↦ ∑ q : Fin lTracers, tracerResidual V Vsub (pred q) (obs q) ω ^ 2 := by rfl

/-- Evaluation of `multiTracerMisfit` at parameter `ω`. -/
@[simp] theorem multiTracerMisfit_apply {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    multiTracerMisfit V Vsub pred obs ω =
      ∑ q : Fin lTracers, tracerResidual V Vsub (pred q) (obs q) ω ^ 2 := by rfl

/-- Zero-noise specialization of `noisyMultiTracerMisfit` to `multiTracerMisfit`. -/
theorem noisyMultiTracerMisfit_zero_noise {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyMultiTracerMisfit V Vsub pred obs (fun _ _ _ ↦ 0) ω =
      multiTracerMisfit V Vsub pred obs ω := by rfl

/-- Squaring `noisyTracerResidual` eliminates the outer radical unconditionally. -/
theorem noisyTracerResidual_sq {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    noisyTracerResidual V Vsub pred obs noise ω ^ 2 =
      ∑ j : Fin lRegions, noisyWeightedRegionalResidual V Vsub pred obs noise j ω ^ 2 := by
  rw [noisyTracerResidual_apply]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squaring `tracerResidual` eliminates the outer radical unconditionally. -/
theorem tracerResidual_sq {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    tracerResidual V Vsub pred obs ω ^ 2 =
      ∑ j : Fin lRegions, weightedRegionalResidual V Vsub pred obs j ω ^ 2 := by
  rw [tracerResidual_apply]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Double sum-of-squares expansion of `noisyMultiTracerMisfit` over tracers and regions. -/
theorem noisyMultiTracerMisfit_eq_sum_sq {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyMultiTracerMisfit V Vsub pred obs noise ω =
      ∑ q : Fin lTracers, ∑ j : Fin lRegions,
        noisyWeightedRegionalResidual V Vsub (pred q) (obs q) (noise q) j ω ^ 2 := by
  rw [noisyMultiTracerMisfit_apply]
  exact Finset.sum_congr rfl fun q _ ↦ noisyTracerResidual_sq V Vsub (pred q) (obs q) (noise q) ω

/-- Double sum-of-squares expansion of `multiTracerMisfit` over tracers and regions. -/
theorem multiTracerMisfit_eq_sum_sq {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs : Fin lTracers → ∀ j, Fin (lSub j) → ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    multiTracerMisfit V Vsub pred obs ω =
      ∑ q : Fin lTracers, ∑ j : Fin lRegions,
        weightedRegionalResidual V Vsub (pred q) (obs q) j ω ^ 2 := by
  rw [multiTracerMisfit_apply]
  exact Finset.sum_congr rfl fun q _ ↦ tracerResidual_sq V Vsub (pred q) (obs q) ω

/-- Radical-free expansion of `noisyWeightedRegionalResidual ... ^ 2` under positive regional
volumes and non-negative subregional volumes. -/
theorem noisyWeightedRegionalResidual_sq {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    {V : Fin lRegions → ℝ} {Vsub : ∀ j, Fin (lSub j) → ℝ}
    (hVsum : 0 < ∑ j' : Fin lRegions, V j') (hV : ∀ j : Fin lRegions, 0 < V j)
    (hVsub : ∀ j (i : Fin (lSub j)), 0 ≤ Vsub j i)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyWeightedRegionalResidual V Vsub pred obs noise j ω ^ 2 =
      regionVolumeWeight V j *
        ((∑ i : Fin (lSub j),
            (pred j i ω - (obs j i + noise j i)) ^ 2 * subregionVolumeWeight (Vsub j) (V j) i) /
          (∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i) ^ 2) := by
  have hreg_nn : 0 ≤ regionVolumeWeight V j := by
    rw [regionVolumeWeight_apply]; exact div_nonneg (hV j).le hVsum.le
  have hsum_nn : 0 ≤ ∑ i : Fin (lSub j),
      noisyPointwiseTracerMisfit (pred j i) (obs j i) (noise j i) ω ^ 2 *
        subregionVolumeWeight (Vsub j) (V j) i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
      (by rw [subregionVolumeWeight_apply]; exact div_nonneg (hVsub j i) (hV j).le)
  rw [noisyWeightedRegionalResidual_apply, mul_pow, div_pow, Real.sq_sqrt hreg_nn,
    Real.sq_sqrt hsum_nn]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [noisyPointwiseTracerMisfit_apply, sq_abs]

/-- Radical-free expansion of `weightedRegionalResidual ... ^ 2` under positive regional volumes
and non-negative subregional volumes. -/
theorem weightedRegionalResidual_sq {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    {V : Fin lRegions → ℝ} {Vsub : ∀ j, Fin (lSub j) → ℝ}
    (hVsum : 0 < ∑ j' : Fin lRegions, V j') (hV : ∀ j : Fin lRegions, 0 < V j)
    (hVsub : ∀ j (i : Fin (lSub j)), 0 ≤ Vsub j i)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs : ∀ j, Fin (lSub j) → ℝ)
    (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) :
    weightedRegionalResidual V Vsub pred obs j ω ^ 2 =
      regionVolumeWeight V j *
        ((∑ i : Fin (lSub j),
            (pred j i ω - obs j i) ^ 2 * subregionVolumeWeight (Vsub j) (V j) i) /
          (∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i) ^ 2) := by
  have h := noisyWeightedRegionalResidual_sq hVsum hV hVsub pred obs (fun _ _ ↦ 0) j ω
  simpa [weightedRegionalResidual_def] using h

/-- Positive unit-rescaling invariance of `noisyWeightedRegionalResidual` for `c > 0`. -/
theorem noisyWeightedRegionalResidual_smul {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    {c : ℝ} (hc : 0 < c) (j : Fin lRegions) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyWeightedRegionalResidual V Vsub (c • pred) (c • obs) (c • noise) j ω =
      noisyWeightedRegionalResidual V Vsub pred obs noise j ω := by
  rw [noisyWeightedRegionalResidual_apply, noisyWeightedRegionalResidual_apply]
  congr 1
  have hnum : (∑ i : Fin (lSub j),
      noisyPointwiseTracerMisfit ((c • pred) j i) ((c • obs) j i) ((c • noise) j i) ω ^ 2 *
        subregionVolumeWeight (Vsub j) (V j) i) =
      c ^ 2 * ∑ i : Fin (lSub j),
        noisyPointwiseTracerMisfit (pred j i) (obs j i) (noise j i) ω ^ 2 *
          subregionVolumeWeight (Vsub j) (V j) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, noisyPointwiseTracerMisfit_apply, sq_abs]
    ring
  have hden : (∑ i : Fin (lSub j), (c • obs) j i * subregionVolumeWeight (Vsub j) (V j) i) =
      c * ∑ i : Fin (lSub j), obs j i * subregionVolumeWeight (Vsub j) (V j) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hnum, hden, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- Positive unit-rescaling invariance of `noisyTracerResidual` for `c > 0`. -/
theorem noisyTracerResidual_smul {n lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ) (obs noise : ∀ j, Fin (lSub j) → ℝ)
    {c : ℝ} (hc : 0 < c) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyTracerResidual V Vsub (c • pred) (c • obs) (c • noise) ω =
      noisyTracerResidual V Vsub pred obs noise ω := by
  simp only [noisyTracerResidual_apply,
    noisyWeightedRegionalResidual_smul V Vsub pred obs noise hc]

/-- Per-tracer independent unit-rescaling invariance of `noisyMultiTracerMisfit` for `c q > 0`. -/
theorem noisyMultiTracerMisfit_tracer_smul {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ)
    {c : Fin lTracers → ℝ} (hc : ∀ q, 0 < c q) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyMultiTracerMisfit V Vsub
      (fun q ↦ c q • pred q) (fun q ↦ c q • obs q) (fun q ↦ c q • noise q) ω =
      noisyMultiTracerMisfit V Vsub pred obs noise ω := by
  rw [noisyMultiTracerMisfit_apply, noisyMultiTracerMisfit_apply]
  exact Finset.sum_congr rfl fun q _ ↦
    by rw [noisyTracerResidual_smul V Vsub (pred q) (obs q) (noise q) (hc q) ω]

/-- Uniform positive unit-rescaling invariance of `noisyMultiTracerMisfit` under `c • ·`. -/
theorem noisyMultiTracerMisfit_smul {n lTracers lRegions : ℕ} {lSub : Fin lRegions → ℕ}
    (V : Fin lRegions → ℝ) (Vsub : ∀ j, Fin (lSub j) → ℝ)
    (pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ)
    (obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ)
    {c : ℝ} (hc : 0 < c) (ω : EuclideanSpace ℝ (Fin n)) :
    noisyMultiTracerMisfit V Vsub (c • pred) (c • obs) (c • noise) ω =
      noisyMultiTracerMisfit V Vsub pred obs noise ω :=
  noisyMultiTracerMisfit_tracer_smul V Vsub pred obs noise (fun _ ↦ hc) ω

/-- Exact-fit characterization of `noisyMultiTracerMisfit` under positive regional and subregional
volumes (`[NeZero lRegions]`) and positive regional weighted observation means. -/
theorem noisyMultiTracerMisfit_eq_zero_iff {n lTracers lRegions : ℕ} [NeZero lRegions]
    {lSub : Fin lRegions → ℕ} {V : Fin lRegions → ℝ} {Vsub : ∀ j, Fin (lSub j) → ℝ}
    {pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ}
    {obs noise : Fin lTracers → ∀ j, Fin (lSub j) → ℝ}
    (hV : ∀ j : Fin lRegions, 0 < V j) (hVsub : ∀ j (i : Fin (lSub j)), 0 < Vsub j i)
    (hObs : ∀ q j, 0 < ∑ i : Fin (lSub j), obs q j i * subregionVolumeWeight (Vsub j) (V j) i)
    (ω : EuclideanSpace ℝ (Fin n)) :
    noisyMultiTracerMisfit V Vsub pred obs noise ω = 0 ↔
      ∀ q j i, pred q j i ω = obs q j i + noise q j i := by
  have hVsum : 0 < ∑ j' : Fin lRegions, V j' :=
    Finset.sum_pos (fun j _ ↦ hV j) Finset.univ_nonempty
  rw [noisyMultiTracerMisfit_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  constructor
  · intro h q j i
    have hq := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp
      (h q (Finset.mem_univ q)) j (Finset.mem_univ j)
    rw [noisyWeightedRegionalResidual_sq hVsum hV (fun j' i' ↦ (hVsub j' i').le)] at hq
    have hreg_pos : 0 < regionVolumeWeight V j := by
      rw [regionVolumeWeight_apply]; exact div_pos (hV j) hVsum
    have hquot := (mul_eq_zero.mp hq).resolve_left hreg_pos.ne'
    have hden_ne :
        (∑ i' : Fin (lSub j), obs q j i' * subregionVolumeWeight (Vsub j) (V j) i') ^ 2 ≠ 0 :=
      pow_ne_zero 2 (hObs q j).ne'
    have hnum := (div_eq_zero_iff.mp hquot).resolve_right hden_ne
    have hterm_nn : ∀ i' ∈ (Finset.univ : Finset (Fin (lSub j))),
        0 ≤ (pred q j i' ω - (obs q j i' + noise q j i')) ^ 2 *
          subregionVolumeWeight (Vsub j) (V j) i' := fun i' _ ↦
      mul_nonneg (sq_nonneg _)
        (by rw [subregionVolumeWeight_apply]; exact (div_pos (hVsub j i') (hV j)).le)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hnum i (Finset.mem_univ i)
    have hsub_pos : 0 < subregionVolumeWeight (Vsub j) (V j) i := by
      rw [subregionVolumeWeight_apply]; exact div_pos (hVsub j i) (hV j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_right hsub_pos.ne'))
  · intro h q _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [noisyWeightedRegionalResidual_sq hVsum hV (fun j' i' ↦ (hVsub j' i').le)]
    have hnum : (∑ i : Fin (lSub j), (pred q j i ω - (obs q j i + noise q j i)) ^ 2 *
        subregionVolumeWeight (Vsub j) (V j) i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [h q j i]
    rw [hnum, zero_div, mul_zero]

/-- Exact-fit characterization of `multiTracerMisfit` under positive regional and subregional
volumes (`[NeZero lRegions]`) and positive regional weighted observation means. -/
theorem multiTracerMisfit_eq_zero_iff {n lTracers lRegions : ℕ} [NeZero lRegions]
    {lSub : Fin lRegions → ℕ} {V : Fin lRegions → ℝ} {Vsub : ∀ j, Fin (lSub j) → ℝ}
    {pred : Fin lTracers → ∀ j, Fin (lSub j) → EuclideanSpace ℝ (Fin n) → ℝ}
    {obs : Fin lTracers → ∀ j, Fin (lSub j) → ℝ}
    (hV : ∀ j : Fin lRegions, 0 < V j) (hVsub : ∀ j (i : Fin (lSub j)), 0 < Vsub j i)
    (hObs : ∀ q j, 0 < ∑ i : Fin (lSub j), obs q j i * subregionVolumeWeight (Vsub j) (V j) i)
    (ω : EuclideanSpace ℝ (Fin n)) :
    multiTracerMisfit V Vsub pred obs ω = 0 ↔ ∀ q j i, pred q j i ω = obs q j i := by
  rw [← noisyMultiTracerMisfit_zero_noise, noisyMultiTracerMisfit_eq_zero_iff hV hVsub hObs ω]
  simp

/-- Counterexample witnessing that under nonzero observational noise (`noise = 1`), the noisy
tracer residual `noisyTracerResidual` vanishes at an exact noisy fit `pred ω = obs + noise`
whereas the noiseless `tracerResidual` evaluates to `1 ≠ 0`. -/
theorem noisyTracerResidual_ne_tracerResidual_witness :
    let V : Fin 1 → ℝ := fun _ ↦ 1
    let Vsub : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let pred : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ω ↦ ω 0
    let obs : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let noise : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let ω : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    noisyTracerResidual V Vsub pred obs noise ω = 0 ∧
      tracerResidual V Vsub pred obs ω = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [noisyTracerResidual_apply, noisyWeightedRegionalResidual_apply,
      noisyPointwiseTracerMisfit_apply]
    norm_num
  · simp only [tracerResidual_apply, weightedRegionalResidual_apply, pointwiseTracerMisfit_apply,
      regionVolumeWeight_apply, subregionVolumeWeight_apply]
    norm_num

/-- Non-degenerate multi-tracer, multi-region witness with `lTracers = 2` tracers,
`lRegions = 2` regions, `lSub = ![2, 2]` subregions per region, and distinct positive volumes
`V = ![2, 3]` and `Vsub`, witnessing exact zero misfit at a matching parameter vector `ωStar`,
strictly positive misfit at a perturbed parameter vector `ωBad`, and invariance under independent
positive tracer unit-rescaling `c = ![10, 0.01]`. -/
theorem multiTracerMisfit_nondegenerate_witness :
    let lSub : Fin 2 → ℕ := ![2, 2]
    let V : Fin 2 → ℝ := ![2, 3]
    let Vsub : ∀ j : Fin 2, Fin (lSub j) → ℝ
      | 0 => ![1 / 2, 3 / 2]
      | 1 => ![1, 2]
    let pred : Fin 2 → ∀ j : Fin 2, Fin (lSub j) → EuclideanSpace ℝ (Fin 2) → ℝ
      | 0 => fun j i ω ↦ ω 0 + (j : ℝ) + (i : ℝ)
      | 1 => fun j i ω ↦ ω 1 + 2 * (j : ℝ) + (i : ℝ)
    let obs : Fin 2 → ∀ j : Fin 2, Fin (lSub j) → ℝ
      | 0 => fun j i ↦ 4 + (j : ℝ) + (i : ℝ)
      | 1 => fun j i ↦ 20 + 2 * (j : ℝ) + (i : ℝ)
    let ωStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 20]
    let ωBad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 20]
    let c : Fin 2 → ℝ := ![10, 0.01]
    multiTracerMisfit V Vsub pred obs ωStar = 0 ∧
      0 < multiTracerMisfit V Vsub pred obs ωBad ∧
      (∀ ω, multiTracerMisfit V Vsub (fun q ↦ c q • pred q) (fun q ↦ c q • obs q) ω =
        multiTracerMisfit V Vsub pred obs ω) := by
  intro lSub V Vsub pred obs ωStar ωBad c
  have hV : ∀ j : Fin 2, 0 < V j := fun j ↦ by fin_cases j <;> norm_num [V]
  have hVsub : ∀ j (i : Fin (lSub j)), 0 < Vsub j i := by
    intro j
    fin_cases j <;> simp [lSub, Vsub, Fin.forall_fin_two]
  have hObs : ∀ q j,
      0 < ∑ i : Fin (lSub j), obs q j i * subregionVolumeWeight (Vsub j) (V j) i := by
    intro q j
    refine Finset.sum_pos (fun i _ ↦ mul_pos ?_ ?_)
      ⟨⟨0, by fin_cases j <;> decide⟩, Finset.mem_univ _⟩
    · fin_cases q <;> dsimp [obs] <;> positivity
    · rw [subregionVolumeWeight_apply]
      exact div_pos (hVsub j i) (hV j)
  refine ⟨?_, ?_, ?_⟩
  · refine (multiTracerMisfit_eq_zero_iff hV hVsub hObs ωStar).mpr fun q j i ↦ ?_
    fin_cases q <;> fin_cases j <;> fin_cases i <;> simp [pred, obs, ωStar]
  · refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun hzero ↦ ?_)
    have hfit :=
      (multiTracerMisfit_eq_zero_iff hV hVsub hObs ωBad).mp hzero.symm 0 0 ⟨0, by decide⟩
    simp [pred, obs, ωBad] at hfit
  · intro ω
    have hc : ∀ q : Fin 2, 0 < c q := fun q ↦ by fin_cases q <;> norm_num [c]
    have hsmul := noisyMultiTracerMisfit_tracer_smul
      V Vsub pred obs (fun _ _ _ ↦ 0) hc ω
    simpa [noisyMultiTracerMisfit_zero_noise] using hsmul

end Papers.arxiv_2603_15580

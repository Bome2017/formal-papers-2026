module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Stanley Osher, "Scalable
   Fixed-Point Framework for High-Dimensional Hamilton-Jacobi Equations", arXiv:2602.05124,
   https://arxiv.org/abs/2602.05124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProductMeasure

/-!
# Multi-Initialization Fixed-Point Solver and Probabilistic Completeness

Formalizes Section 2.3 and Theorem 2.4 of Yesom Park and Stanley Osher,
*Scalable Fixed-Point Framework for High-Dimensional Hamilton--Jacobi Equations*
(`arXiv:2602.05124v1`):

1. **Candidate iteration and minimum-energy selection**: Picard orbits `multiInitIter`, finite
   minimum-energy selector `multiInitSelect`, global-minimizer transfer, and limit convergence.
2. **Local contractions and forward-invariant basins**: `IsLocalContractionAt` and
   `IsForwardInvariantContractionOn`, linear convergence, invariant-ball extraction, positive
   Lebesgue volume on `EuclideanSpace ℝ (Fin d)`, and nontrivial witnesses.
3. **Counterexample to literal Theorem 2.4 (`\label{thm:prob_complete}`)**: continuous piecewise
   affine `counterexampleG` on `ℝ¹` with unique fixed point `0`, `(1 / 2)`-contraction neighborhood
   `counterexampleBasin = (-1, 10)`, and uniform density on `counterexampleOmega = [8, 9]`, where
   every sample orbit escapes `(-1, 10)` at step `1` and convergence has measure `0`, plus
   `counterexample_finite_N_product_formula` refuting line 754's finite-`N` product formula.
4. **Sharp repaired probabilistic completeness**: Borel support completeness
   `probabilistic_completeness_of_mem_support` via `Measure.infinitePi` and the union bound,
   Euclidean interior-support completeness `probabilistic_completeness_withDensity_interior`,
   forward-invariant basin completeness `probabilistic_completeness_forwardInvariant`, uniform
   `probabilistic_completeness_uniformHypercube`, non-vacuity witness
   `witness_probabilistic_completeness_euclidean`, and optimal energy recovery.

## Main declarations

- Section 1: `Papers.arxiv_2602_05124.multiInitIter`,
  `Papers.arxiv_2602_05124.multiInitSelect`,
  `Papers.arxiv_2602_05124.energy_multiInitSelect_le`,
  `Papers.arxiv_2602_05124.isMinOn_multiInitSelect_of_isMinOn`,
  `Papers.arxiv_2602_05124.tendsto_energy_multiInitSelect_of_tendsto`.
- Section 2: `Papers.arxiv_2602_05124.IsForwardInvariantContractionOn`,
  `Papers.arxiv_2602_05124.IsLocalContractionAt`,
  `Papers.arxiv_2602_05124.IsLocalContractionAt.exists_ball_mapsTo_and_tendsto`,
  `Papers.arxiv_2602_05124.volume_pos_of_isLocalContractionAt`.
- Section 3: `Papers.arxiv_2602_05124.counterexampleG`,
  `Papers.arxiv_2602_05124.counterexampleBasin`,
  `Papers.arxiv_2602_05124.counterexampleOmega`,
  `Papers.arxiv_2602_05124.counterexampleSampleMeasure`,
  `Papers.arxiv_2602_05124.counterexample_unrepaired_probabilistic_completeness`,
  `Papers.arxiv_2602_05124.counterexample_finite_N_product_formula`.
- Section 4: `Papers.arxiv_2602_05124.probabilistic_completeness_of_mem_support`,
  `Papers.arxiv_2602_05124.probabilistic_completeness_withDensity_interior`,
  `Papers.arxiv_2602_05124.probabilistic_completeness_forwardInvariant`,
  `Papers.arxiv_2602_05124.hypercube`, `Papers.arxiv_2602_05124.uniformHypercubeMeasure`,
  `Papers.arxiv_2602_05124.probabilistic_completeness_uniformHypercube`,
  `Papers.arxiv_2602_05124.witness_probabilistic_completeness_euclidean`,
  `Papers.arxiv_2602_05124.ae_exists_optimal_fixedPoint_withDensity_interior`,
  `Papers.arxiv_2602_05124.ae_tendsto_energy_multiInitSelect_withDensity_interior`.

## Source correspondence

- `main.tex`:
  - `sec:multi_initialization` (Section 2.3, Steps 1--4, lines 663--703):
    `multiInitIter`, `multiInitSelect`, `energy_multiInitSelect_le`,
    `isMinOn_multiInitSelect_of_isMinOn`, `hypercube`, `uniformHypercubeMeasure`.
  - `thm:prob_complete` (Theorem 2.4 and proof, lines 704--776):
    `IsLocalContractionAt`, `IsForwardInvariantContractionOn`, `volume_pos_of_isLocalContractionAt`,
    `counterexample_unrepaired_probabilistic_completeness`,
    `counterexample_finite_N_product_formula`, `probabilistic_completeness_of_mem_support`,
    `probabilistic_completeness_withDensity_interior`,
    `probabilistic_completeness_forwardInvariant`, `probabilistic_completeness_uniformHypercube`,
    `witness_probabilistic_completeness_euclidean`,
    `ae_tendsto_energy_multiInitSelect_withDensity_interior`.

## Formalization notes

Theorem 2.4 (`thm:prob_complete`, `main.tex`, lines 704--737)
fails as literally stated for two distinct reasons, and line 754 of its proof also assumes false
finite-`N` independence across disjoint basins (`ℙ_N = ∏_i (1 - (1 - p_i)^N)`):

1. **Support-coverage and open-basin escape gaps**: `ρ` supported on compact `Ω` with `μ(Ω) > 0`
   need not charge `B_i` when `B_i ∩ Ω = ∅`; moreover, even when `Ω ⊆ B_1` and `p_1 = 1`, an open
   `κ_1`-Lipschitz neighborhood `B_1` need not be forward-invariant (`counterexampleG` on `ℝ¹`,
   `B_1 = (-1, 10)`, `Ω = [8, 9]`, where convergence has probability `0`), and line 754's finite-`N`
   product formula fails for `M = 2, N = 1` (`counterexample_finite_N_product_formula`).
2. **Sharp repairs (Section 4)**: `probabilistic_completeness_of_mem_support` repairs completeness
   via `yStar i ∈ μ.support` and the union bound on `Measure.infinitePi`;
   `probabilistic_completeness_withDensity_interior` repairs Lebesgue-density sampling under
   `yStar i ∈ interior Ω` and `0 < ρ` a.e. on `Ω`; and `probabilistic_completeness_forwardInvariant`
   proves completeness when `B i ⊆ Ω` is measurable, forward-invariant, and has `0 < volume (B i)`.
-/

public section

namespace Papers.arxiv_2602_05124

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Multi-Initialization Candidate Iteration and Minimum-Energy Selection -/

/-- Parallel Picard fixed-point iteration from an indexed family of initializations `y₀ : ι → X`,
producing the `k`-th iterate `G^[k] (y₀ i)` for candidate `i`. -/
def multiInitIter {X ι : Type*} (G : X → X) (y₀ : ι → X) (i : ι) (k : ℕ) : X := G^[k] (y₀ i)

theorem multiInitIter_def {X ι : Type*} (G : X → X) (y₀ : ι → X) (i : ι) (k : ℕ) :
    multiInitIter G y₀ i k = G^[k] (y₀ i) := by
  unfold multiInitIter; rfl

@[simp, grind =]
theorem multiInitIter_zero {X ι : Type*} (G : X → X) (y₀ : ι → X) (i : ι) :
    multiInitIter G y₀ i 0 = y₀ i := by
  rw [multiInitIter_def]; rfl

@[simp, grind =]
theorem multiInitIter_succ {X ι : Type*} (G : X → X) (y₀ : ι → X) (i : ι) (k : ℕ) :
    multiInitIter G y₀ i (k + 1) = G (multiInitIter G y₀ i k) := by
  rw [multiInitIter_def, multiInitIter_def, Function.iterate_succ_apply']

/-- If the `i`-th initialization is already a fixed point of `G`, its Picard orbit is constant. -/
theorem multiInitIter_eq_of_fixedPoint {X ι : Type*} {G : X → X} {y₀ : ι → X} {i : ι}
    (hfix : G (y₀ i) = y₀ i) (k : ℕ) : multiInitIter G y₀ i k = y₀ i := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, hfix]

section MinimumEnergySelection

variable {X α : Type*} [LinearOrder α] {N : ℕ}

/-- Minimum-energy candidate selected from `cand : Fin (N + 1) → X` under `E_obj : X → α`. -/
noncomputable def multiInitSelect (E_obj : X → α) (cand : Fin (N + 1) → X) : X :=
  cand (Finset.exists_min_image Finset.univ (fun j ↦ E_obj (cand j)) Finset.univ_nonempty).choose

theorem multiInitSelect_def (E_obj : X → α) (cand : Fin (N + 1) → X) :
    multiInitSelect E_obj cand =
      cand (Finset.exists_min_image Finset.univ (fun j ↦ E_obj (cand j))
        Finset.univ_nonempty).choose := by
  unfold multiInitSelect; rfl

/-- The selected candidate `multiInitSelect E_obj cand` belongs to `Set.range cand`. -/
theorem multiInitSelect_mem_range (E_obj : X → α) (cand : Fin (N + 1) → X) :
    multiInitSelect E_obj cand ∈ Set.range cand := ⟨_, rfl⟩

@[simp]
theorem multiInitSelect_const (E_obj : X → α) (y : X) :
    multiInitSelect E_obj (fun _ : Fin (N + 1) ↦ y) = y := by
  rw [multiInitSelect_def]

/-- Pointwise optimality of `multiInitSelect` across all `N + 1` candidates. -/
theorem energy_multiInitSelect_le (E_obj : X → α) (cand : Fin (N + 1) → X) (j : Fin (N + 1)) :
    E_obj (multiInitSelect E_obj cand) ≤ E_obj (cand j) := by
  rw [multiInitSelect_def]
  exact (Finset.exists_min_image Finset.univ (fun m ↦ E_obj (cand m))
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- If a global minimizer `yOpt` of `E_obj` appears among `cand`, then `multiInitSelect E_obj cand`
attains the global minimum energy `E_obj yOpt`. -/
theorem energy_multiInitSelect_eq_of_isMinOn {E_obj : X → α} {cand : Fin (N + 1) → X} {yOpt : X}
    (hOpt : IsMinOn E_obj Set.univ yOpt) (hMem : ∃ j : Fin (N + 1), cand j = yOpt) :
    E_obj (multiInitSelect E_obj cand) = E_obj yOpt := by
  rcases hMem with ⟨j, rfl⟩
  exact le_antisymm (energy_multiInitSelect_le E_obj cand j) (hOpt (mem_univ _))

/-- If a global minimizer `yOpt` of `E_obj` appears among `cand`, then `multiInitSelect E_obj cand`
is itself a global minimizer of `E_obj` on `Set.univ`. -/
theorem isMinOn_multiInitSelect_of_isMinOn {E_obj : X → α} {cand : Fin (N + 1) → X} {yOpt : X}
    (hOpt : IsMinOn E_obj Set.univ yOpt) (hMem : ∃ j : Fin (N + 1), cand j = yOpt) :
    IsMinOn E_obj Set.univ (multiInitSelect E_obj cand) := fun x hx ↦ by
  rw [energy_multiInitSelect_eq_of_isMinOn hOpt hMem]; exact hOpt hx

end MinimumEnergySelection

/-- If `yOpt` globally minimizes `E_obj : X → α`, `E_obj` is continuous at `yOpt`, and at least one
initialization `j₀` has Picard iterates converging to `yOpt`, then the objective value at the
selected candidate converges to `E_obj yOpt` as `k → ∞`. -/
theorem tendsto_energy_multiInitSelect_of_tendsto {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {N : ℕ}
    {G : X → X} {E_obj : X → α} {y₀ : Fin (N + 1) → X} {yOpt : X}
    (hOpt : IsMinOn E_obj Set.univ yOpt) (hCont : ContinuousAt E_obj yOpt)
    (hHit : ∃ j : Fin (N + 1), Tendsto (fun k ↦ multiInitIter G y₀ j k) atTop (𝓝 yOpt)) :
    Tendsto (fun k ↦ E_obj (multiInitSelect E_obj (fun j ↦ multiInitIter G y₀ j k)))
      atTop (𝓝 (E_obj yOpt)) := by
  rcases hHit with ⟨j₀, hj₀⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCont.tendsto.comp hj₀)
    (fun _ ↦ hOpt (mem_univ _))
    (fun k ↦ energy_multiInitSelect_le E_obj (fun j ↦ multiInitIter G y₀ j k) j₀)

/-! ### 2. Local Contraction Neighborhoods and Forward-Invariant Basins -/

section LocalContractions

variable {X : Type*} [MetricSpace X]

/-- `G` is a forward-invariant `κ`-contraction on `B` centered at `yStar` if `G yStar = yStar`,
`Set.MapsTo G B B`, `yStar ∈ B`, `κ ∈ [0, 1)`, and `G` is `κ`-Lipschitz on `B`. -/
def IsForwardInvariantContractionOn (G : X → X) (yStar : X) (B : Set X) (κ : ℝ) : Prop :=
  G yStar = yStar ∧ Set.MapsTo G B B ∧ yStar ∈ B ∧ 0 ≤ κ ∧ κ < 1 ∧
    ∀ y ∈ B, ∀ z ∈ B, dist (G y) (G z) ≤ κ * dist y z

theorem isForwardInvariantContractionOn_def (G : X → X) (yStar : X) (B : Set X) (κ : ℝ) :
    IsForwardInvariantContractionOn G yStar B κ =
      (G yStar = yStar ∧ Set.MapsTo G B B ∧ yStar ∈ B ∧ 0 ≤ κ ∧ κ < 1 ∧
        ∀ y ∈ B, ∀ z ∈ B, dist (G y) (G z) ≤ κ * dist y z) := by
  unfold IsForwardInvariantContractionOn; rfl

@[simp, grind =]
theorem isForwardInvariantContractionOn_iff {G : X → X} {yStar : X} {B : Set X} {κ : ℝ} :
    IsForwardInvariantContractionOn G yStar B κ ↔
      G yStar = yStar ∧ Set.MapsTo G B B ∧ yStar ∈ B ∧ 0 ≤ κ ∧ κ < 1 ∧
        ∀ y ∈ B, ∀ z ∈ B, dist (G y) (G z) ≤ κ * dist y z := by
  rw [isForwardInvariantContractionOn_def]

/-- Every Picard iterate starting in a forward-invariant basin `B` stays in `B`. -/
theorem IsForwardInvariantContractionOn.iterate_mem {G : X → X} {yStar : X} {B : Set X} {κ : ℝ}
    (h : IsForwardInvariantContractionOn G yStar B κ) {y₀ : X} (hy₀ : y₀ ∈ B) (k : ℕ) :
    G^[k] y₀ ∈ B := by
  rw [isForwardInvariantContractionOn_iff] at h
  induction k with
  | zero => exact hy₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.2.1 ih

/-- Linear contraction bound `dist (G^[k] y₀) yStar ≤ κ ^ k * dist y₀ yStar` for every `y₀ ∈ B`
in a forward-invariant contraction basin. -/
theorem IsForwardInvariantContractionOn.dist_iterate_le {G : X → X} {yStar : X} {B : Set X}
    {κ : ℝ} (h : IsForwardInvariantContractionOn G yStar B κ) {y₀ : X} (hy₀ : y₀ ∈ B) (k : ℕ) :
    dist (G^[k] y₀) yStar ≤ κ ^ k * dist y₀ yStar := by
  have hmem : ∀ m : ℕ, G^[m] y₀ ∈ B := fun m ↦ h.iterate_mem hy₀ m
  rw [isForwardInvariantContractionOn_iff] at h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc
      dist (G (G^[k] y₀)) yStar = dist (G (G^[k] y₀)) (G yStar) := by rw [h.1]
      _ ≤ κ * dist (G^[k] y₀) yStar := h.2.2.2.2.2 _ (hmem k) _ h.2.2.1
      _ ≤ κ * (κ ^ k * dist y₀ yStar) := mul_le_mul_of_nonneg_left ih h.2.2.2.1

/-- Picard iteration from every `y₀ ∈ B` in a forward-invariant contraction basin converges to
`yStar`. -/
theorem IsForwardInvariantContractionOn.tendsto_iterate {G : X → X} {yStar : X} {B : Set X}
    {κ : ℝ} (h : IsForwardInvariantContractionOn G yStar B κ) {y₀ : X} (hy₀ : y₀ ∈ B) :
    Tendsto (fun k ↦ G^[k] y₀) atTop (𝓝 yStar) := by
  have hdist := h.dist_iterate_le hy₀
  rw [isForwardInvariantContractionOn_iff] at h
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ κ ^ k * dist y₀ yStar) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.2.2.2.1 h.2.2.2.2.1).mul_const (dist y₀ yStar)
  exact squeeze_zero (fun _ ↦ dist_nonneg) hdist hzero

/-- `yStar` is the unique fixed point of `G` inside a forward-invariant contraction basin `B`. -/
theorem IsForwardInvariantContractionOn.eq_of_fixedPoint_mem {G : X → X} {yStar : X} {B : Set X}
    {κ : ℝ} (h : IsForwardInvariantContractionOn G yStar B κ) {z : X} (hzB : z ∈ B)
    (hz : G z = z) : z = yStar := by
  rw [isForwardInvariantContractionOn_iff] at h
  have hle : dist z yStar ≤ κ * dist z yStar := by
    calc
      dist z yStar = dist (G z) (G yStar) := by rw [hz, h.1]
      _ ≤ κ * dist z yStar := h.2.2.2.2.2 z hzB yStar h.2.2.1
  exact dist_le_zero.mp (by nlinarith [h.2.2.2.2.1, dist_nonneg (x := z) (y := yStar)])

/-- `G` is a local `κ`-contraction at the fixed point `yStar` on an open neighborhood `B` if
`G yStar = yStar`, `IsOpen B`, `yStar ∈ B`, `κ ∈ [0, 1)`, and `G` is `κ`-Lipschitz on `B`. -/
def IsLocalContractionAt (G : X → X) (yStar : X) (B : Set X) (κ : ℝ) : Prop :=
  G yStar = yStar ∧ IsOpen B ∧ yStar ∈ B ∧ 0 ≤ κ ∧ κ < 1 ∧
    ∀ y ∈ B, ∀ z ∈ B, dist (G y) (G z) ≤ κ * dist y z

theorem isLocalContractionAt_def (G : X → X) (yStar : X) (B : Set X) (κ : ℝ) :
    IsLocalContractionAt G yStar B κ =
      (G yStar = yStar ∧ IsOpen B ∧ yStar ∈ B ∧ 0 ≤ κ ∧ κ < 1 ∧
        ∀ y ∈ B, ∀ z ∈ B, dist (G y) (G z) ≤ κ * dist y z) := by
  unfold IsLocalContractionAt; rfl

@[simp, grind =]
theorem isLocalContractionAt_iff {G : X → X} {yStar : X} {B : Set X} {κ : ℝ} :
    IsLocalContractionAt G yStar B κ ↔
      G yStar = yStar ∧ IsOpen B ∧ yStar ∈ B ∧ 0 ≤ κ ∧ κ < 1 ∧
        ∀ y ∈ B, ∀ z ∈ B, dist (G y) (G z) ≤ κ * dist y z := by
  rw [isLocalContractionAt_def]

/-- Every open ball `Metric.ball yStar r ⊆ B` (`0 < r`) inside a local contraction neighborhood `B`
is forward-invariant under `G` and satisfies `IsForwardInvariantContractionOn`. -/
theorem IsLocalContractionAt.isForwardInvariantContractionOn_ball {G : X → X} {yStar : X}
    {B : Set X} {κ r : ℝ} (h : IsLocalContractionAt G yStar B κ) (hr : 0 < r)
    (hsub : Metric.ball yStar r ⊆ B) :
    IsForwardInvariantContractionOn G yStar (Metric.ball yStar r) κ := by
  rw [isLocalContractionAt_iff] at h
  rcases h with ⟨hfix, _, hmem, hκ0, hκ1, hlip⟩
  rw [isForwardInvariantContractionOn_iff]
  refine ⟨hfix, fun y hy ↦ ?_, Metric.mem_ball_self hr, hκ0, hκ1,
    fun y hy z hz ↦ hlip y (hsub hy) z (hsub hz)⟩
  rw [Metric.mem_ball] at hy ⊢
  calc
    dist (G y) yStar = dist (G y) (G yStar) := by rw [hfix]
    _ ≤ κ * dist y yStar := hlip y (hsub hy) yStar hmem
    _ ≤ 1 * dist y yStar := mul_le_mul_of_nonneg_right hκ1.le dist_nonneg
    _ < r := by simpa using hy

/-- Every `IsLocalContractionAt G yStar B κ` neighborhood contains a forward-invariant open metric
ball `Metric.ball yStar r ⊆ B` (`0 < r`) on which every initialization converges linearly to
`yStar`. -/
theorem IsLocalContractionAt.exists_ball_mapsTo_and_tendsto {G : X → X} {yStar : X} {B : Set X}
    {κ : ℝ} (h : IsLocalContractionAt G yStar B κ) :
    ∃ r > 0, Metric.ball yStar r ⊆ B ∧
      Set.MapsTo G (Metric.ball yStar r) (Metric.ball yStar r) ∧
      ∀ y₀ ∈ Metric.ball yStar r,
        (∀ k : ℕ, dist (G^[k] y₀) yStar ≤ κ ^ k * dist y₀ yStar) ∧
          Tendsto (fun k ↦ G^[k] y₀) atTop (𝓝 yStar) := by
  have hOpen : IsOpen B := (isLocalContractionAt_iff.mp h).2.1
  have hMem : yStar ∈ B := (isLocalContractionAt_iff.mp h).2.2.1
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hOpen yStar hMem
  have hInv := h.isForwardInvariantContractionOn_ball hr hsub
  have hMaps : Set.MapsTo G (Metric.ball yStar r) (Metric.ball yStar r) :=
    (isForwardInvariantContractionOn_iff.mp hInv).2.1
  exact ⟨r, hr, hsub, hMaps,
    fun y₀ hy₀ ↦ ⟨hInv.dist_iterate_le hy₀, hInv.tendsto_iterate hy₀⟩⟩

end LocalContractions

section EuclideanContractionVolumeAndWitnesses

/-- On `EuclideanSpace ℝ (Fin d)`, any local contraction neighborhood `B` has strictly positive
Lebesgue measure `volume B`. -/
theorem volume_pos_of_isLocalContractionAt {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d)} {B : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (h : IsLocalContractionAt G yStar B κ) : 0 < volume B := by
  rw [isLocalContractionAt_iff] at h
  exact h.2.1.measure_pos volume ⟨yStar, h.2.2.1⟩

/-- Positive witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 1)` satisfying
`IsLocalContractionAt`. -/
theorem exists_isLocalContractionAt_euclidean :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (yStar : EuclideanSpace ℝ (Fin 1)) (B : Set (EuclideanSpace ℝ (Fin 1))) (κ : ℝ),
      IsLocalContractionAt G yStar B κ := by
  refine ⟨fun y ↦ (1 / 2 : ℝ) • y, 0, Set.univ, 1 / 2, ?_⟩
  rw [isLocalContractionAt_iff]
  refine ⟨by simp, isOpen_univ, mem_univ 0, by norm_num, by norm_num, fun y _ z _ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Negative witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 1)`: the expanding map
`y ↦ (2 : ℝ) • y` is not a local contraction at `0` on any neighborhood `B` for any `κ`. -/
theorem exists_not_isLocalContractionAt_euclidean :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (yStar : EuclideanSpace ℝ (Fin 1)),
      ∀ (B : Set (EuclideanSpace ℝ (Fin 1))) (κ : ℝ), ¬ IsLocalContractionAt G yStar B κ := by
  refine ⟨fun y ↦ (2 : ℝ) • y, 0, fun B κ h ↦ ?_⟩
  rw [isLocalContractionAt_iff] at h
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h.2.1 0 h.2.2.1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v : EuclideanSpace ℝ (Fin 1) := (r / 2) • e₀
  have hv_norm : ‖v‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, he₀, mul_one]
  have hvB : v ∈ B :=
    hsub (by simpa [Metric.mem_ball, dist_zero_right, hv_norm] using half_lt_self hr)
  have hdist := h.2.2.2.2.2 v hvB 0 h.2.2.1
  simp only [smul_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two,
    hv_norm] at hdist
  nlinarith [h.2.2.2.2.1]

/-- Positive witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 1)` satisfying
`IsForwardInvariantContractionOn`. -/
theorem exists_isForwardInvariantContractionOn_euclidean :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (yStar : EuclideanSpace ℝ (Fin 1)) (B : Set (EuclideanSpace ℝ (Fin 1))) (κ : ℝ),
      IsForwardInvariantContractionOn G yStar B κ := by
  refine ⟨fun y ↦ (1 / 2 : ℝ) • y, 0, Set.univ, 1 / 2, ?_⟩
  rw [isForwardInvariantContractionOn_iff]
  refine ⟨by simp, mapsTo_univ _ _, mem_univ 0, by norm_num, by norm_num, fun y _ z _ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Negative witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 1)` failing
`IsForwardInvariantContractionOn`. -/
theorem exists_not_isForwardInvariantContractionOn_euclidean :
    ∃ (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (yStar : EuclideanSpace ℝ (Fin 1)) (B : Set (EuclideanSpace ℝ (Fin 1))) (κ : ℝ),
      ¬ IsForwardInvariantContractionOn G yStar B κ := by
  refine ⟨fun y ↦ (2 : ℝ) • y, 0, Set.univ, 1 / 2, fun h ↦ ?_⟩
  rw [isForwardInvariantContractionOn_iff] at h
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdist := h.2.2.2.2.2 e₀ (mem_univ _) 0 (mem_univ 0)
  simp only [smul_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two, he₀] at hdist
  norm_num at hdist

end EuclideanContractionVolumeAndWitnesses

/-! ### 3. Compiling Counterexample to Unrepaired Probabilistic Completeness -/

section Counterexample

private theorem isCompact_euclidean_box {d : ℕ} (a b : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ∀ c : Fin d, a ≤ y c ∧ y c ≤ b} := by
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc a b)
  have hEq : {y : EuclideanSpace ℝ (Fin d) | ∀ c : Fin d, a ≤ y c ∧ y c ≤ b} =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' box := by
    ext y
    exact ⟨fun hy ↦ ⟨(EuclideanSpace.equiv (Fin d) ℝ) y, fun c _ ↦ hy c, by simp⟩,
      fun ⟨f, hf, hfy⟩ c ↦ hfy ▸ hf c (mem_univ c)⟩
  rw [hEq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private theorem volume_euclidean_box (d : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ c : Fin d, a ≤ y c ∧ y c ≤ b} =
      ENNReal.ofReal ((b - a) ^ d) := by
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc a b)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : {y : EuclideanSpace ℝ (Fin d) | ∀ c : Fin d, a ≤ y c ∧ y c ≤ b} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' box := by
    ext y; simp only [mem_ofPred, mem_preimage, box, mem_univ_pi, mem_Icc]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hbox_meas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

private theorem dist_fin_one (y z : EuclideanSpace ℝ (Fin 1)) : dist y z = |y 0 - z 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]

private theorem ext_fin_one {y z : EuclideanSpace ℝ (Fin 1)} (h : y 0 = z 0) : y = z := by
  ext i; fin_cases i; exact h

/-- Continuous 1D piecewise-affine map refuting the unrepaired probabilistic completeness claim:
`G(y) = -(1 / 2) y` on `[-1, ∞)` and `G(y) = 1 / 2 - (5 / 2)(y + 1)` on `(-∞, -1)`. -/
noncomputable def counterexampleG (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm
    (fun _ ↦ if -1 ≤ y 0 then -(1 / 2 : ℝ) * y 0 else 1 / 2 - (5 / 2 : ℝ) * (y 0 + 1))

theorem counterexampleG_def (y : EuclideanSpace ℝ (Fin 1)) :
    counterexampleG y =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun _ ↦ if -1 ≤ y 0 then -(1 / 2 : ℝ) * y 0 else 1 / 2 - (5 / 2 : ℝ) * (y 0 + 1)) := by
  unfold counterexampleG; rfl

@[simp, grind =]
theorem counterexampleG_apply_zero (y : EuclideanSpace ℝ (Fin 1)) :
    counterexampleG y 0 =
      if -1 ≤ y 0 then -(1 / 2 : ℝ) * y 0 else 1 / 2 - (5 / 2 : ℝ) * (y 0 + 1) := by
  rw [counterexampleG_def]; rfl

/-- Asymmetric open `(1 / 2)`-contraction neighborhood `(-1, 10)` around `0`. -/
def counterexampleBasin : Set (EuclideanSpace ℝ (Fin 1)) := {y | -1 < y 0 ∧ y 0 < 10}

theorem counterexampleBasin_def :
    counterexampleBasin = {y : EuclideanSpace ℝ (Fin 1) | -1 < y 0 ∧ y 0 < 10} := by
  unfold counterexampleBasin; rfl

@[simp, grind =]
theorem mem_counterexampleBasin_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ counterexampleBasin ↔ -1 < y 0 ∧ y 0 < 10 := by
  rw [counterexampleBasin_def]; rfl

/-- Compact sampling support `[8, 9] ⊆ (-1, 10)` escaping `counterexampleBasin` in one step. -/
def counterexampleOmega : Set (EuclideanSpace ℝ (Fin 1)) := {y | 8 ≤ y 0 ∧ y 0 ≤ 9}

theorem counterexampleOmega_def :
    counterexampleOmega = {y : EuclideanSpace ℝ (Fin 1) | 8 ≤ y 0 ∧ y 0 ≤ 9} := by
  unfold counterexampleOmega; rfl

@[simp, grind =]
theorem mem_counterexampleOmega_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ counterexampleOmega ↔ 8 ≤ y 0 ∧ y 0 ≤ 9 := by
  rw [counterexampleOmega_def]; rfl

/-- Uniform indicator probability density `1_{[8, 9]}` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def counterexampleDensity (y : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  counterexampleOmega.indicator 1 y

theorem counterexampleDensity_def (y : EuclideanSpace ℝ (Fin 1)) :
    counterexampleDensity y = counterexampleOmega.indicator 1 y := by
  unfold counterexampleDensity; rfl

@[simp, grind =]
theorem counterexampleDensity_apply (y : EuclideanSpace ℝ (Fin 1)) :
    counterexampleDensity y = if 8 ≤ y 0 ∧ y 0 ≤ 9 then 1 else 0 := by
  by_cases h : 8 ≤ y 0 ∧ y 0 ≤ 9 <;>
    simp [counterexampleDensity_def, mem_counterexampleOmega_iff, h]

/-- Sampling probability measure `volume.withDensity counterexampleDensity` on `ℝ¹`. -/
noncomputable def counterexampleSampleMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity counterexampleDensity

theorem counterexampleSampleMeasure_def :
    counterexampleSampleMeasure = volume.withDensity counterexampleDensity := by
  unfold counterexampleSampleMeasure; rfl

/-- `counterexampleG` is continuous on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_counterexampleG : Continuous counterexampleG := by
  have hEq : counterexampleG = fun y : EuclideanSpace ℝ (Fin 1) ↦
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun _ ↦ max (-(1 / 2 : ℝ) * y 0) (1 / 2 - (5 / 2 : ℝ) * (y 0 + 1))) := by
    ext y i; fin_cases i
    change counterexampleG y 0 = max (-(1 / 2 : ℝ) * y 0) (1 / 2 - (5 / 2 : ℝ) * (y 0 + 1))
    rw [counterexampleG_apply_zero]; split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ ?_)
  have hproj : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  exact (continuous_const.mul hproj).max
    (continuous_const.sub (continuous_const.mul (hproj.add continuous_const)))

/-- `0` is the unique fixed point of `counterexampleG` on `EuclideanSpace ℝ (Fin 1)`. -/
@[simp]
theorem counterexampleG_fixedPoint_iff {y : EuclideanSpace ℝ (Fin 1)} :
    counterexampleG y = y ↔ y = 0 := by
  refine ⟨fun h ↦ ext_fin_one ?_, fun h ↦ by subst h; exact ext_fin_one (by simp)⟩
  have h0 : counterexampleG y 0 = y 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
  rw [counterexampleG_apply_zero] at h0; split_ifs at h0 with hge
  · simpa using (by linarith : y 0 = 0)
  · linarith

/-- `counterexampleG` satisfies `IsLocalContractionAt` at `0` on `counterexampleBasin = (-1, 10)`
with contraction factor `1 / 2`. -/
theorem isLocalContractionAt_counterexampleG :
    IsLocalContractionAt counterexampleG 0 counterexampleBasin (1 / 2) := by
  refine ⟨counterexampleG_fixedPoint_iff.mpr rfl, ?_, by simp, by norm_num, by norm_num, ?_⟩
  · change IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo (-1) 10)
    exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  · intro y hy z hz
    have hy0 : -1 ≤ y 0 := hy.1.le
    have hz0 : -1 ≤ z 0 := hz.1.le
    rw [dist_fin_one, dist_fin_one, counterexampleG_apply_zero, counterexampleG_apply_zero]
    simp only [hy0, hz0, ↓reduceIte]
    have hsub : -(1 / 2 : ℝ) * y 0 - -(1 / 2 : ℝ) * z 0 = -(1 / 2 : ℝ) * (y 0 - z 0) := by ring
    rw [hsub, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    linarith [abs_nonneg (y 0 - z 0)]

/-- `counterexampleBasin` is not forward-invariant under `counterexampleG`, separating
`IsLocalContractionAt` from `IsForwardInvariantContractionOn`. -/
theorem not_isForwardInvariantContractionOn_counterexampleG :
    ¬ IsForwardInvariantContractionOn counterexampleG 0 counterexampleBasin (1 / 2) := by
  intro h
  let y₈ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 8)
  have hval : y₈ 0 = 8 := rfl
  have hy₈ : y₈ ∈ counterexampleBasin := by rw [mem_counterexampleBasin_iff, hval]; norm_num
  have hGy₈ := h.2.1 hy₈
  rw [mem_counterexampleBasin_iff, counterexampleG_apply_zero, hval] at hGy₈
  norm_num at hGy₈

/-- `counterexampleBasin` has strictly positive Lebesgue volume. -/
theorem volume_counterexampleBasin_pos : 0 < volume counterexampleBasin :=
  volume_pos_of_isLocalContractionAt isLocalContractionAt_counterexampleG

/-- `counterexampleOmega = [8, 9]` is contained in `counterexampleBasin = (-1, 10)`. -/
theorem counterexampleOmega_subset_basin : counterexampleOmega ⊆ counterexampleBasin :=
  fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- `counterexampleOmega = [8, 9]` is compact in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_counterexampleOmega : IsCompact counterexampleOmega := by
  have hEq : counterexampleOmega =
      {y : EuclideanSpace ℝ (Fin 1) | ∀ c : Fin 1, 8 ≤ y c ∧ y c ≤ 9} := by
    ext y; simp [Fin.forall_fin_one]
  rw [hEq]; exact isCompact_euclidean_box 8 9

/-- `counterexampleOmega` has Lebesgue volume `1`. -/
theorem volume_counterexampleOmega : volume counterexampleOmega = 1 := by
  have hEq : counterexampleOmega =
      {y : EuclideanSpace ℝ (Fin 1) | ∀ c : Fin 1, (8 : ℝ) ≤ y c ∧ y c ≤ 9} := by
    ext y; simp [Fin.forall_fin_one]
  rw [hEq, volume_euclidean_box 1 (by norm_num)]; norm_num

/-- `counterexampleOmega` has strictly positive Lebesgue volume. -/
theorem volume_counterexampleOmega_pos : 0 < volume counterexampleOmega := by
  simp [volume_counterexampleOmega]

/-- `counterexampleSampleMeasure` equals `volume.restrict counterexampleOmega`. -/
theorem counterexampleSampleMeasure_eq_restrict :
    counterexampleSampleMeasure = volume.restrict counterexampleOmega := by
  have hdens : counterexampleDensity = counterexampleOmega.indicator 1 := rfl
  rw [counterexampleSampleMeasure_def, hdens,
    withDensity_indicator isCompact_counterexampleOmega.isClosed.measurableSet, withDensity_one]

/-- `counterexampleSampleMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isProbabilityMeasure_counterexampleSampleMeasure :
    IsProbabilityMeasure counterexampleSampleMeasure := ⟨by
  rw [counterexampleSampleMeasure_eq_restrict, Measure.restrict_apply_univ,
    volume_counterexampleOmega]⟩

/-- `counterexampleSampleMeasure` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem counterexampleSampleMeasure_absolutelyContinuous :
    counterexampleSampleMeasure ≪ volume :=
  withDensity_absolutelyContinuous volume counterexampleDensity

/-- `counterexampleSampleMeasure` assigns zero mass to `counterexampleOmegaᶜ`. -/
theorem counterexampleSampleMeasure_compl_omega :
    counterexampleSampleMeasure counterexampleOmegaᶜ = 0 := by
  rw [counterexampleSampleMeasure_eq_restrict,
    Measure.restrict_apply isCompact_counterexampleOmega.isClosed.isOpen_compl.measurableSet,
    compl_inter_self, measure_empty]

private theorem two_step_ge_eight {y : EuclideanSpace ℝ (Fin 1)} (hy : 8 ≤ y 0) :
    8 ≤ (counterexampleG (counterexampleG y)) 0 := by
  have hge : -1 ≤ y 0 := by linarith
  have hy1 : counterexampleG y 0 = -(1 / 2 : ℝ) * y 0 := by
    rw [counterexampleG_apply_zero]; simp only [hge, ↓reduceIte]
  rw [counterexampleG_apply_zero]; split_ifs with hc
  · linarith
  · rw [hy1]; linarith

/-- Every even Picard iterate starting from `8 ≤ y₀ 0` satisfies
`8 ≤ (counterexampleG^[2 * k] y₀) 0`. -/
theorem eight_le_even_iterate_counterexampleG {y₀ : EuclideanSpace ℝ (Fin 1)} (hy₀ : 8 ≤ y₀ 0)
    (k : ℕ) : 8 ≤ (counterexampleG^[2 * k] y₀) 0 := by
  induction k with
  | zero => simpa using hy₀
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact two_step_ge_eight ih

/-- For every `y₀ ∈ counterexampleOmega`, the Picard iterates `counterexampleG^[k] y₀` do not
converge to the unique fixed point `0`. -/
theorem not_tendsto_counterexampleG_of_mem_omega {y₀ : EuclideanSpace ℝ (Fin 1)}
    (hy₀ : y₀ ∈ counterexampleOmega) : ¬ Tendsto (fun k ↦ counterexampleG^[k] y₀) atTop (𝓝 0) := by
  intro hTendsto
  have hproj : Tendsto (fun k ↦ (counterexampleG^[k] y₀) 0) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto 0).comp hTendsto
  have heven_idx : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id
  linarith [ge_of_tendsto' (hproj.comp heven_idx) (eight_le_even_iterate_counterexampleG hy₀.1)]

/-- Under i.i.d. sampling from `counterexampleSampleMeasure`, the event that some initialization in
`ℕ` converges to `0` under `counterexampleG` has measure `0`. -/
theorem counterexample_measure_infinite_eq_zero :
    Measure.infinitePi (fun _ : ℕ ↦ counterexampleSampleMeasure)
      {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
        ∃ j : ℕ, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} = 0 := by
  have := isProbabilityMeasure_counterexampleSampleMeasure
  have hsub : {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
      ∃ j : ℕ, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} ⊆
      ⋃ j : ℕ, (Function.eval j) ⁻¹' counterexampleOmegaᶜ :=
    fun ω ⟨j, hj⟩ ↦ mem_iUnion.mpr ⟨j, fun hmem ↦ not_tendsto_counterexampleG_of_mem_omega hmem hj⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ counterexampleSampleMeasure) j
  rw [hmp.measure_preimage
    isCompact_counterexampleOmega.isClosed.isOpen_compl.measurableSet.nullMeasurableSet]
  exact counterexampleSampleMeasure_compl_omega

/-- Under i.i.d. sampling from `counterexampleSampleMeasure`, for every finite sample count `N`,
the probability that at least one of the first `N` samples converges to `0` is `0`. -/
theorem counterexample_measure_finite_eq_zero (N : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ counterexampleSampleMeasure)
      {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
        ∃ j < N, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} = 0 := by
  have hsub : {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
      ∃ j < N, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} ⊆
      {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
        ∃ j : ℕ, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} :=
    fun _ ⟨j, _, hj⟩ ↦ ⟨j, hj⟩
  exact measure_mono_null hsub counterexample_measure_infinite_eq_zero

/-- Complete compiling counterexample to the literal statement of probabilistic completeness: all
original hypotheses hold on `EuclideanSpace ℝ (Fin 1)` with `0` as the unique global fixed point,
yet convergence occurs with probability `0` both at every finite `N` and over all `ℕ`. -/
theorem counterexample_unrepaired_probabilistic_completeness :
    Continuous counterexampleG ∧
    (∀ y : EuclideanSpace ℝ (Fin 1), counterexampleG y = y ↔ y = 0) ∧
    IsLocalContractionAt counterexampleG 0 counterexampleBasin (1 / 2) ∧
    0 < volume counterexampleBasin ∧ IsCompact counterexampleOmega ∧
    0 < volume counterexampleOmega ∧ counterexampleOmega ⊆ counterexampleBasin ∧
    IsProbabilityMeasure counterexampleSampleMeasure ∧ (counterexampleSampleMeasure ≪ volume) ∧
    counterexampleSampleMeasure counterexampleOmegaᶜ = 0 ∧
    (∀ N : ℕ, Measure.infinitePi (fun _ : ℕ ↦ counterexampleSampleMeasure)
      {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
        ∃ j < N, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} = 0) ∧
    Measure.infinitePi (fun _ : ℕ ↦ counterexampleSampleMeasure)
      {ω : ℕ → EuclideanSpace ℝ (Fin 1) |
        ∃ j : ℕ, Tendsto (fun k ↦ counterexampleG^[k] (ω j)) atTop (𝓝 0)} = 0 :=
  ⟨continuous_counterexampleG, fun _ ↦ counterexampleG_fixedPoint_iff,
    isLocalContractionAt_counterexampleG, volume_counterexampleBasin_pos,
    isCompact_counterexampleOmega, volume_counterexampleOmega_pos,
    counterexampleOmega_subset_basin, isProbabilityMeasure_counterexampleSampleMeasure,
    counterexampleSampleMeasure_absolutelyContinuous, counterexampleSampleMeasure_compl_omega,
    counterexample_measure_finite_eq_zero, counterexample_measure_infinite_eq_zero⟩

end Counterexample

/-! ### 4. Sharp Repaired Probabilistic Completeness Theorems -/

section RepairedCompletenessCore

private theorem ennreal_tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem iid_hitting_completeness {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {M : ℕ} {S T : Fin M → Set X}
    (hS_meas : ∀ i : Fin M, MeasurableSet (S i)) (hS_pos : ∀ i : Fin M, 0 < μ (S i))
    (hST : ∀ i : Fin M, S i ⊆ T i) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ)
        {ω : ℕ → X | ∀ i : Fin M, ∃ j < N, ω j ∈ T i}) atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ∀ i : Fin M, ∃ j : ℕ, ω j ∈ T i) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hmiss_eq : ∀ (i : Fin M) (N : ℕ),
      P {ω : ℕ → X | ∀ j < N, ω j ∉ S i} = (μ (S i)ᶜ) ^ N := fun i N ↦ by
    have hset : {ω : ℕ → X | ∀ j < N, ω j ∉ S i} =
        Set.pi (Finset.range N) (fun _ : ℕ ↦ (S i)ᶜ) := by ext ω; simp [Set.mem_pi]
    rw [hset, Measure.infinitePi_pi (fun _ : ℕ ↦ μ) (fun _ _ ↦ (hS_meas i).compl)]; simp
  have hpow_zero : ∀ i : Fin M, Tendsto (fun N : ℕ ↦ (μ (S i)ᶜ) ^ N) atTop (𝓝 0) := fun i ↦ by
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [prob_compl_eq_one_sub (hS_meas i)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hS_pos i).ne'
  constructor
  · have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ i : Fin M, (μ (S i)ᶜ) ^ N) atTop (𝓝 0) :=
      ennreal_tendsto_finset_sum_zero Finset.univ fun i _ ↦ hpow_zero i
    have hsub_one :
        Tendsto (fun N : ℕ ↦ (1 : ℝ≥0∞) - ∑ i : Fin M, (μ (S i)ᶜ) ^ N) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0).comp hsum_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_one tendsto_const_nhds
      (fun N ↦ ?_) (fun _ ↦ prob_le_one)
    let A : Set (ℕ → X) := {ω : ℕ → X | ∀ i : Fin M, ∃ j < N, ω j ∈ S i}
    have hA_compl : Aᶜ = ⋃ i : Fin M, {ω : ℕ → X | ∀ j < N, ω j ∉ S i} := by ext ω; simp [A]
    have hA_compl_meas : MeasurableSet Aᶜ := by
      rw [hA_compl]; refine MeasurableSet.iUnion fun i ↦ ?_
      have hpi : {ω : ℕ → X | ∀ j < N, ω j ∉ S i} =
          Set.pi (Finset.range N) (fun _ : ℕ ↦ (S i)ᶜ) := by ext ω; simp [Set.mem_pi]
      rw [hpi]; exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ (hS_meas i).compl
    have hPA : P A = 1 - P Aᶜ := by simpa [compl_compl] using prob_compl_eq_one_sub hA_compl_meas
    have hPA_compl_le : P Aᶜ ≤ ∑ i : Fin M, (μ (S i)ᶜ) ^ N := by
      rw [hA_compl]; exact (measure_iUnion_fintype_le P _).trans
        (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hmiss_eq i N))
    have hAT : A ⊆ {ω : ℕ → X | ∀ i : Fin M, ∃ j < N, ω j ∈ T i} :=
      fun ω hω i ↦ let ⟨j, hjN, hjS⟩ := hω i; ⟨j, hjN, hST i hjS⟩
    exact (tsub_le_tsub_left hPA_compl_le 1).trans (hPA.symm.le.trans (measure_mono hAT))
  · have hae_S : ∀ᵐ ω ∂P, ∀ i : Fin M, ∃ j : ℕ, ω j ∈ S i := by
      rw [ae_all_iff]; intro i; rw [ae_iff]
      have hcompl : {ω : ℕ → X | ¬ ∃ j : ℕ, ω j ∈ S i} = {ω : ℕ → X | ∀ j : ℕ, ω j ∉ S i} := by
        ext ω; simp
      rw [hcompl, ← nonpos_iff_eq_zero]
      refine ge_of_tendsto' (hpow_zero i) fun N ↦ ?_
      rw [← hmiss_eq i N]; exact measure_mono fun ω hω j _ ↦ hω j
    exact hae_S.mono fun ω hω i ↦ let ⟨j, hj⟩ := hω i; ⟨j, hST i hj⟩

private theorem withDensity_pos_of_subset {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ρ : α → ℝ≥0∞} {S Ω : Set α} (hS_meas : MeasurableSet S) (hS_pos : 0 < ν S)
    (hSΩ : S ⊆ Ω) (hρ_meas : AEMeasurable ρ (ν.restrict Ω))
    (hρ_pos : ∀ᵐ y ∂(ν.restrict Ω), 0 < ρ y) : 0 < (ν.withDensity ρ) S := by
  rw [pos_iff_ne_zero]; intro hzero
  have hle : ν.restrict S ≤ ν.restrict Ω := Measure.restrict_mono hSΩ le_rfl
  rw [withDensity_apply ρ hS_meas, lintegral_eq_zero_iff' (hρ_meas.mono_measure hle)] at hzero
  have hρS_pos : ∀ᵐ y ∂(ν.restrict S), 0 < ρ y := ae_mono hle hρ_pos
  have hfalse : ∀ᵐ _ ∂(ν.restrict S), False :=
    (hρS_pos.and hzero).mono fun _ ⟨hpos, heq⟩ ↦ hpos.ne' heq
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  exact hS_pos.ne' hfalse

private theorem ae_exists_optimal_of_ae_all {X α : Type*} [MeasurableSpace X] [LinearOrder α]
    {P : Measure (ℕ → X)} {M : ℕ} (hM : 0 < M) {G : X → X} [TopologicalSpace X]
    {yStar : Fin M → X} (E_obj : X → α)
    (hAll : ∀ᵐ ω ∂P, ∀ i : Fin M, ∃ j : ℕ, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, ∃ i : Fin M,
      Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i)) ∧
        ∀ m : Fin M, E_obj (yStar i) ≤ E_obj (yStar m) := by
  obtain ⟨iOpt, -, hiOpt⟩ := Finset.exists_min_image Finset.univ (fun i ↦ E_obj (yStar i))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact hAll.mono fun ω hω ↦
    let ⟨j, hj⟩ := hω iOpt; ⟨j, iOpt, hj, fun m ↦ hiOpt m (Finset.mem_univ m)⟩

end RepairedCompletenessCore

section GeneralSupportCompleteness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {M : ℕ}
  {G : X → X} {yStar : Fin M → X} {B : Fin M → Set X} {κ : Fin M → ℝ}

/-- Probabilistic completeness of multi-initialization on any Borel metric space: if each fixed
point `yStar i` admits a local contraction neighborhood `B i` and belongs to `Measure.support μ`
for an i.i.d. sampling probability measure `μ`, then as `N → ∞` the probability that all `M` fixed
points are reached approaches `1`, and almost surely every `yStar i` is reached by at least one
initialization `ω j`. -/
theorem probabilistic_completeness_of_mem_support
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hSupp : ∀ i : Fin M, yStar i ∈ μ.support) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ)
        {ω : ℕ → X | ∀ i : Fin M, ∃ j < N, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))})
        atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
        ∀ i : Fin M, ∃ j : ℕ, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))) := by
  let r : Fin M → ℝ := fun i ↦ (hContr i).exists_ball_mapsTo_and_tendsto.choose
  have hr : ∀ i : Fin M, 0 < r i ∧
      ∀ y₀ ∈ Metric.ball (yStar i) (r i), Tendsto (fun k ↦ G^[k] y₀) atTop (𝓝 (yStar i)) :=
    fun i ↦ let hs := (hContr i).exists_ball_mapsTo_and_tendsto.choose_spec
      ⟨hs.1, fun y₀ hy₀ ↦ (hs.2.2.2 y₀ hy₀).2⟩
  exact iid_hitting_completeness (S := fun i ↦ Metric.ball (yStar i) (r i))
    (T := fun i ↦ {y₀ : X | Tendsto (fun k ↦ G^[k] y₀) atTop (𝓝 (yStar i))})
    (fun _ ↦ Metric.isOpen_ball.measurableSet)
    (fun i ↦ (Measure.mem_support_iff_forall (yStar i)).mp (hSupp i) _
      (Metric.ball_mem_nhds (yStar i) (hr i).1))
    (fun i y₀ hy₀ ↦ (hr i).2 y₀ hy₀)

/-- Almost-sure optimal fixed-point recovery on a Borel metric space when `0 < M` and every fixed
point `yStar i` belongs to `μ.support`. -/
theorem ae_exists_optimal_fixedPoint_of_mem_support {α : Type*} [LinearOrder α]
    (hM : 0 < M) (E_obj : X → α)
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hSupp : ∀ i : Fin M, yStar i ∈ μ.support) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ∃ j : ℕ, ∃ i : Fin M,
      Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i)) ∧
        ∀ m : Fin M, E_obj (yStar i) ≤ E_obj (yStar m) :=
  ae_exists_optimal_of_ae_all hM E_obj (probabilistic_completeness_of_mem_support hContr hSupp).2

end GeneralSupportCompleteness

section EuclideanDensityCompleteness

variable {d M : ℕ} {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {yStar : Fin M → EuclideanSpace ℝ (Fin d)}
  {B : Fin M → Set (EuclideanSpace ℝ (Fin d))} {κ : Fin M → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (ρ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
  [IsProbabilityMeasure (volume.withDensity ρ)]

/-- Repaired probabilistic completeness on `EuclideanSpace ℝ (Fin d)` for Lebesgue-density sampling
`volume.withDensity ρ`: if each fixed point `yStar i` admits a local contraction neighborhood
`B i`, lies in `interior Ω`, and `ρ` is a.e. measurable and strictly positive a.e. on `Ω`, then
both finite-`N` convergence probability approaches `1` and infinite-sample completeness holds
almost surely. -/
theorem probabilistic_completeness_withDensity_interior
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hInt : ∀ i : Fin M, yStar i ∈ interior Ω)
    (hρ_meas : AEMeasurable ρ (volume.restrict Ω))
    (hρ_pos : ∀ᵐ y ∂(volume.restrict Ω), 0 < ρ y) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ volume.withDensity ρ)
        {ω : ℕ → EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin M, ∃ j < N, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))})
        atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ volume.withDensity ρ),
        ∀ i : Fin M, ∃ j : ℕ, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))) := by
  refine probabilistic_completeness_of_mem_support hContr fun i ↦ ?_
  rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU
  have hW_open : IsOpen (V ∩ interior Ω) := hV_open.inter isOpen_interior
  have hW_pos : 0 < volume (V ∩ interior Ω) := hW_open.measure_pos volume ⟨yStar i, hyV, hInt i⟩
  exact (withDensity_pos_of_subset hW_open.measurableSet hW_pos
    (inter_subset_right.trans interior_subset) hρ_meas hρ_pos).trans_le
    (measure_mono (inter_subset_left.trans hVU))

/-- Repaired probabilistic completeness on `EuclideanSpace ℝ (Fin d)` for forward-invariant
measurable contraction basins `B i ⊆ Ω` of positive Lebesgue volume `0 < volume (B i)` under
density sampling `volume.withDensity ρ` with `0 < ρ` a.e. on `Ω`. -/
theorem probabilistic_completeness_forwardInvariant
    (hContr : ∀ i : Fin M, IsForwardInvariantContractionOn G (yStar i) (B i) (κ i))
    (hB_meas : ∀ i : Fin M, MeasurableSet (B i)) (hB_vol : ∀ i : Fin M, 0 < volume (B i))
    (hBΩ : ∀ i : Fin M, B i ⊆ Ω) (hρ_meas : AEMeasurable ρ (volume.restrict Ω))
    (hρ_pos : ∀ᵐ y ∂(volume.restrict Ω), 0 < ρ y) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ volume.withDensity ρ)
        {ω : ℕ → EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin M, ∃ j < N, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))})
        atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ volume.withDensity ρ),
        ∀ i : Fin M, ∃ j : ℕ, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))) :=
  iid_hitting_completeness (μ := volume.withDensity ρ) (S := B)
    (T := fun i ↦ {y₀ : EuclideanSpace ℝ (Fin d) |
      Tendsto (fun k ↦ G^[k] y₀) atTop (𝓝 (yStar i))})
    hB_meas (fun i ↦ withDensity_pos_of_subset (hB_meas i) (hB_vol i) (hBΩ i) hρ_meas hρ_pos)
    (fun i _ hy₀ ↦ (hContr i).tendsto_iterate hy₀)

/-- Almost-sure optimal fixed-point recovery on `EuclideanSpace ℝ (Fin d)` under Lebesgue-density
sampling `volume.withDensity ρ` when `0 < M` and each `yStar i ∈ interior Ω`. -/
theorem ae_exists_optimal_fixedPoint_withDensity_interior {α : Type*} [LinearOrder α]
    (hM : 0 < M) (E_obj : EuclideanSpace ℝ (Fin d) → α)
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hInt : ∀ i : Fin M, yStar i ∈ interior Ω)
    (hρ_meas : AEMeasurable ρ (volume.restrict Ω))
    (hρ_pos : ∀ᵐ y ∂(volume.restrict Ω), 0 < ρ y) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ volume.withDensity ρ), ∃ j : ℕ, ∃ i : Fin M,
      Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i)) ∧
        ∀ m : Fin M, E_obj (yStar i) ≤ E_obj (yStar m) :=
  ae_exists_optimal_of_ae_all hM E_obj
    (probabilistic_completeness_withDensity_interior ρ hContr hInt hρ_meas hρ_pos).2

/-- End-to-end almost-sure optimal energy recovery for `multiInitSelect`: if a global minimizer
`yOpt` of `E_obj` appears among the locally contracting fixed points `yStar i ∈ interior Ω` and
`E_obj` is continuous at `yOpt`, then almost surely there exists `N₀` such that for all `N ≥ N₀`,
the objective value at `multiInitSelect` over the first `N + 1` Picard trajectories converges to
`E_obj yOpt` as `k → ∞`. -/
theorem ae_tendsto_energy_multiInitSelect_withDensity_interior {α : Type*}
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {E_obj : EuclideanSpace ℝ (Fin d) → α} {yOpt : EuclideanSpace ℝ (Fin d)}
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hInt : ∀ i : Fin M, yStar i ∈ interior Ω)
    (hρ_meas : AEMeasurable ρ (volume.restrict Ω))
    (hρ_pos : ∀ᵐ y ∂(volume.restrict Ω), 0 < ρ y)
    (hOpt : IsMinOn E_obj Set.univ yOpt) (hCont : ContinuousAt E_obj yOpt)
    (hMem : ∃ i : Fin M, yStar i = yOpt) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ volume.withDensity ρ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Tendsto (fun k ↦ E_obj (multiInitSelect E_obj
        (fun j : Fin (N + 1) ↦ multiInitIter G (fun m : Fin (N + 1) ↦ ω m) j k)))
        atTop (𝓝 (E_obj yOpt)) := by
  rcases hMem with ⟨i₀, rfl⟩
  refine (probabilistic_completeness_withDensity_interior ρ hContr hInt hρ_meas hρ_pos).2.mono
    fun ω hω ↦ ?_
  obtain ⟨j₀, hj₀⟩ := hω i₀
  exact ⟨j₀, fun N hN ↦ tendsto_energy_multiInitSelect_of_tendsto hOpt hCont
    ⟨⟨j₀, Nat.lt_succ_of_le hN⟩, hj₀⟩⟩

end EuclideanDensityCompleteness

section UniformHypercube

/-- Closed coordinate hypercube `[-α, α]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def hypercube (d : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ c : Fin d, -α ≤ y c ∧ y c ≤ α}

theorem hypercube_def (d : ℕ) (α : ℝ) :
    hypercube d α = {y : EuclideanSpace ℝ (Fin d) | ∀ c : Fin d, -α ≤ y c ∧ y c ≤ α} := by
  unfold hypercube; rfl

@[simp, grind =]
theorem mem_hypercube_iff {d : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ hypercube d α ↔ ∀ c : Fin d, -α ≤ y c ∧ y c ≤ α := by rw [hypercube_def]; rfl

/-- `hypercube d α` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_hypercube (d : ℕ) (α : ℝ) : IsCompact (hypercube d α) :=
  isCompact_euclidean_box (-α) α

/-- `hypercube d α` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_hypercube (d : ℕ) (α : ℝ) : IsClosed (hypercube d α) :=
  (isCompact_hypercube d α).isClosed

/-- Exact Lebesgue volume `(2 * α) ^ d` of `hypercube d α` for `0 ≤ α`. -/
theorem volume_hypercube (d : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    volume (hypercube d α) = ENNReal.ofReal ((2 * α) ^ d) := by
  rw [hypercube_def, volume_euclidean_box d (by linarith : -α ≤ α), sub_neg_eq_add, ← two_mul]

/-- Every point strictly inside `(-α, α)^d` belongs to `interior (hypercube d α)`. -/
theorem mem_interior_hypercube_of_lt {d : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ c : Fin d, -α < y c ∧ y c < α) : y ∈ interior (hypercube d α) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ c : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) c) ⁻¹' Set.Ioo (-α) α
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun c ↦ isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) c).continuous
  have hU_sub : U ⊆ hypercube d α := fun z hz c ↦
    let hzc := mem_iInter.mp hz c; ⟨hzc.1.le, hzc.2.le⟩
  exact interior_maximal hU_sub hU_open (mem_iInter.mpr hy)

/-- Normalized uniform probability density on `hypercube d α`. -/
noncomputable def uniformHypercubeDensity (d : ℕ) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (hypercube d α).indicator (fun _ ↦ (volume (hypercube d α))⁻¹) y

theorem uniformHypercubeDensity_def (d : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    uniformHypercubeDensity d α y =
      (hypercube d α).indicator (fun _ ↦ (volume (hypercube d α))⁻¹) y := by
  unfold uniformHypercubeDensity; rfl

@[simp, grind =]
theorem uniformHypercubeDensity_of_mem {d : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ hypercube d α) : uniformHypercubeDensity d α y = (volume (hypercube d α))⁻¹ := by
  rw [uniformHypercubeDensity_def, Set.indicator_of_mem hy]

@[simp, grind =]
theorem uniformHypercubeDensity_of_notMem {d : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ hypercube d α) : uniformHypercubeDensity d α y = 0 := by
  rw [uniformHypercubeDensity_def, Set.indicator_of_notMem hy]

/-- Uniform probability measure `volume.withDensity (uniformHypercubeDensity d α)` on
`hypercube d α`. -/
noncomputable def uniformHypercubeMeasure (d : ℕ) (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (uniformHypercubeDensity d α)

theorem uniformHypercubeMeasure_def (d : ℕ) (α : ℝ) :
    uniformHypercubeMeasure d α = volume.withDensity (uniformHypercubeDensity d α) := by
  unfold uniformHypercubeMeasure; rfl

/-- For `0 < α`, `uniformHypercubeMeasure d α` is a probability measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_uniformHypercubeMeasure (d : ℕ) {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (uniformHypercubeMeasure d α) := by
  constructor
  have hdens : uniformHypercubeDensity d α =
      (hypercube d α).indicator (fun _ ↦ (volume (hypercube d α))⁻¹) := rfl
  rw [uniformHypercubeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    hdens, lintegral_indicator (isClosed_hypercube d α).measurableSet, setLIntegral_const]
  have hvol : volume (hypercube d α) = ENNReal.ofReal ((2 * α) ^ d) := volume_hypercube d hα.le
  have hne0 : volume (hypercube d α) ≠ 0 := by
    rw [hvol]; exact (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) d)).ne'
  have hnetop : volume (hypercube d α) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  exact ENNReal.inv_mul_cancel hne0 hnetop

section UniformHypercubeTheorems

variable {d M : ℕ} {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {yStar : Fin M → EuclideanSpace ℝ (Fin d)}
  {B : Fin M → Set (EuclideanSpace ℝ (Fin d))} {κ : Fin M → ℝ} {α : ℝ}

/-- Probabilistic completeness for uniform random initializations on `[-α, α]^d` (`0 < α`) when all
fixed points `yStar i` lie strictly inside `(-α, α)^d`. -/
theorem probabilistic_completeness_uniformHypercube (hα : 0 < α)
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hBox : ∀ i : Fin M, ∀ c : Fin d, -α < yStar i c ∧ yStar i c < α) :
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α)
        {ω : ℕ → EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin M, ∃ j < N, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))})
        atTop (𝓝 1) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α),
        ∀ i : Fin M, ∃ j : ℕ, Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i))) := by
  have : IsProbabilityMeasure (volume.withDensity (uniformHypercubeDensity d α)) :=
    isProbabilityMeasure_uniformHypercubeMeasure d hα
  have hMeas : Measurable (uniformHypercubeDensity d α) :=
    measurable_const.indicator (isClosed_hypercube d α).measurableSet
  have hnetop : volume (hypercube d α) ≠ ⊤ := by
    rw [volume_hypercube d hα.le]; exact ENNReal.ofReal_ne_top
  have hPos : ∀ᵐ y ∂(volume.restrict (hypercube d α)), 0 < uniformHypercubeDensity d α y := by
    filter_upwards [ae_restrict_mem (isClosed_hypercube d α).measurableSet] with y hy
    rw [uniformHypercubeDensity_of_mem hy]; exact ENNReal.inv_pos.mpr hnetop
  exact probabilistic_completeness_withDensity_interior (uniformHypercubeDensity d α) hContr
    (fun i ↦ mem_interior_hypercube_of_lt (hBox i)) hMeas.aemeasurable hPos

/-- Almost-sure optimal fixed-point recovery under uniform hypercube initialization on `[-α, α]^d`
(`0 < α`, `0 < M`) when every fixed point lies strictly inside `(-α, α)^d`. -/
theorem ae_exists_optimal_fixedPoint_uniformHypercube {β : Type*} [LinearOrder β]
    (hM : 0 < M) (hα : 0 < α) (E_obj : EuclideanSpace ℝ (Fin d) → β)
    (hContr : ∀ i : Fin M, IsLocalContractionAt G (yStar i) (B i) (κ i))
    (hBox : ∀ i : Fin M, ∀ c : Fin d, -α < yStar i c ∧ yStar i c < α) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ uniformHypercubeMeasure d α), ∃ j : ℕ, ∃ i : Fin M,
      Tendsto (fun k ↦ G^[k] (ω j)) atTop (𝓝 (yStar i)) ∧
        ∀ m : Fin M, E_obj (yStar i) ≤ E_obj (yStar m) :=
  ae_exists_optimal_of_ae_all hM E_obj
    (probabilistic_completeness_uniformHypercube hα hContr hBox).2

end UniformHypercubeTheorems

/-- Counterexample refuting line 754's finite-`N` product formula
`ℙ_N = ∏_{i=1}^M (1 - (1 - p_i)^N)` for disjoint basins under a shared sample of size `N`:
for the uniform probability measure `μ` on `[-1, 1] ⊆ EuclideanSpace ℝ (Fin 1)` and the two
disjoint open basins `B 0 = (-1, 0)` and `B 1 = (0, 1)` of mass `1 / 2` each, at `N = 1` the
joint coverage event `{ω | ∀ i : Fin 2, ∃ j < 1, ω j ∈ B i}` is empty (hence has probability
`0`), whereas `∏ i : Fin 2, (1 - (1 - μ (B i)) ^ 1) = 1 / 4 > 0`. -/
theorem counterexample_finite_N_product_formula :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (B : Fin 2 → Set (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ Disjoint (B 0) (B 1) ∧
      (∀ i : Fin 2, MeasurableSet (B i) ∧ 0 < μ (B i)) ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ)
        {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 2, ∃ j < 1, ω j ∈ B i} = 0 ∧
      0 < ∏ i : Fin 2, (1 - (1 - μ (B i)) ^ 1) ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ)
        {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 2, ∃ j < 1, ω j ∈ B i} ≠
        ∏ i : Fin 2, (1 - (1 - μ (B i)) ^ 1) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := uniformHypercubeMeasure 1 1
  let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun i ↦
    if i = 0 then {y | -1 < y 0 ∧ y 0 < 0} else {y | 0 < y 0 ∧ y 0 < 1}
  have hB0 : IsOpen (B 0) :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hB1 : IsOpen (B 1) :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hPosΩ : ∀ᵐ y ∂(volume.restrict (hypercube 1 1)), 0 < uniformHypercubeDensity 1 1 y := by
    filter_upwards [ae_restrict_mem (isClosed_hypercube 1 1).measurableSet] with y hy
    rw [uniformHypercubeDensity_of_mem hy]
    exact ENNReal.inv_pos.mpr (by rw [volume_hypercube 1 zero_le_one]; exact ENNReal.ofReal_ne_top)
  have hMeasΩ : AEMeasurable (uniformHypercubeDensity 1 1) (volume.restrict (hypercube 1 1)) :=
    (measurable_const.indicator (isClosed_hypercube 1 1).measurableSet).aemeasurable
  have hB_pos : ∀ i : Fin 2, 0 < μ (B i) := fun i ↦ by
    dsimp only [μ]; rw [uniformHypercubeMeasure_def]; fin_cases i <;> dsimp
    · exact withDensity_pos_of_subset (Ω := hypercube 1 1) hB0.measurableSet
        (hB0.measure_pos volume ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ -1 / 2),
          by simp [B]; norm_num⟩)
        (fun y hy c ↦ by
          fin_cases c; dsimp; change -1 < y 0 ∧ y 0 < 0 at hy; exact ⟨hy.1.le, by linarith⟩)
        hMeasΩ hPosΩ
    · exact withDensity_pos_of_subset (Ω := hypercube 1 1) hB1.measurableSet
        (hB1.measure_pos volume ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1 / 2),
          by simp [B]; norm_num⟩)
        (fun y hy c ↦ by
          fin_cases c; dsimp; change 0 < y 0 ∧ y 0 < 1 at hy; exact ⟨by linarith, hy.2.le⟩)
        hMeasΩ hPosΩ
  have hDisj : Disjoint (B 0) (B 1) := Set.disjoint_left.mpr fun y hy0 hy1 ↦ by
    change -1 < y 0 ∧ y 0 < 0 at hy0; change 0 < y 0 ∧ y 0 < 1 at hy1; linarith
  have hEmpty : {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 2, ∃ j < 1, ω j ∈ B i} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_exists,
      not_and]
    by_contra h; push Not at h; obtain ⟨j0, hj0, h0⟩ := h 0; obtain ⟨j1, hj1, h1⟩ := h 1
    rcases Nat.lt_one_iff.mp hj0 with rfl; rcases Nat.lt_one_iff.mp hj1 with rfl
    exact (Set.disjoint_left.mp hDisj) h0 h1
  have hProd : 0 < ∏ i : Fin 2, (1 - (1 - μ (B i)) ^ 1) := by
    rw [Fin.prod_univ_two]; simp only [pow_one]
    exact ENNReal.mul_pos
      (tsub_pos_of_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hB_pos 0).ne')).ne'
      (tsub_pos_of_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hB_pos 1).ne')).ne'
  refine ⟨μ, B, isProbabilityMeasure_uniformHypercubeMeasure 1 one_pos, hDisj,
    fun i ↦ ⟨by fin_cases i <;> [exact hB0.measurableSet; exact hB1.measurableSet], hB_pos i⟩,
    by rw [hEmpty, measure_empty], hProd, by rw [hEmpty, measure_empty]; exact hProd.ne⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` verifying the joint hypotheses of both
`probabilistic_completeness_withDensity_interior` and `probabilistic_completeness_forwardInvariant`
for `G y = (1 / 2) • y`, `yStar 0 = 0`, `B 0 = Metric.ball 0 1`, `Ω = hypercube 1 1`, and
`ρ = uniformHypercubeDensity 1 1`. -/
theorem witness_probabilistic_completeness_euclidean :
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ (1 / 2 : ℝ) • y
    let yStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let B : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.ball 0 1
    let κ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := uniformHypercubeDensity 1 1
    IsProbabilityMeasure (volume.withDensity ρ) ∧
      (∀ i : Fin 1, IsLocalContractionAt G (yStar i) (B i) (κ i)) ∧
      (∀ i : Fin 1, IsForwardInvariantContractionOn G (yStar i) (B i) (κ i)) ∧
      (∀ i : Fin 1, yStar i ∈ interior Ω) ∧
      (∀ i : Fin 1, MeasurableSet (B i) ∧ 0 < volume (B i) ∧ B i ⊆ Ω) ∧
      AEMeasurable ρ (volume.restrict Ω) ∧ (∀ᵐ y ∂(volume.restrict Ω), 0 < ρ y) := by
  intro G yStar B κ Ω ρ
  have hProb : IsProbabilityMeasure (volume.withDensity ρ) := by
    simpa [ρ, uniformHypercubeMeasure_def] using
      isProbabilityMeasure_uniformHypercubeMeasure 1 one_pos
  have hLoc : IsLocalContractionAt G 0 (Metric.ball 0 1) (1 / 2) := by
    rw [isLocalContractionAt_iff]
    refine ⟨by simp [G], Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      by norm_num, by norm_num, fun y _ z _ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hBΩ : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ Ω := fun y hy c ↦ by
    fin_cases c; rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_lt] at hy
    exact ⟨hy.1.le, hy.2.le⟩
  have hInt : ∀ i : Fin 1, yStar i ∈ interior Ω := fun _ ↦ by
    dsimp only [yStar]; exact mem_interior_hypercube_of_lt fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hPos : ∀ᵐ y ∂(volume.restrict Ω), 0 < ρ y := by
    filter_upwards [ae_restrict_mem (isClosed_hypercube 1 1).measurableSet] with y hy
    dsimp only [ρ]; rw [uniformHypercubeDensity_of_mem hy]
    exact ENNReal.inv_pos.mpr (by rw [volume_hypercube 1 zero_le_one]; exact ENNReal.ofReal_ne_top)
  exact ⟨hProb, fun _ ↦ hLoc, fun _ ↦ hLoc.isForwardInvariantContractionOn_ball one_pos subset_rfl,
    hInt, fun _ ↦ ⟨Metric.isOpen_ball.measurableSet,
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩, hBΩ⟩,
    (measurable_const.indicator (isClosed_hypercube 1 1).measurableSet).aemeasurable, hPos⟩

end UniformHypercube
end Papers.arxiv_2602_05124

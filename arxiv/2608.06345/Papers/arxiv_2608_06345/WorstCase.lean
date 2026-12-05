module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Granha Jeronimo, Qizhao Huang,
   Lenny Liu, "Dimension-Free Polylogarithmic Quantum Shadow Tomography", arXiv:2608.06345,
   https://arxiv.org/abs/2608.06345. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06345.PosteriorLocalization
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Foundations.Quantum.Algebra.Measurement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Sion

/-!
# Worst-Case Uniformization, Trace-Distance Net, and Main Theorem

This module formalizes Section 5 ("From Finite Priors to Worst-Case Shadow Tomography") and
Theorem 1.2 (`thm:main`, "Dimension-free polylogarithmic shadow tomography") of
*Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`).

## Main definitions

* `Papers.arxiv_2608_06345.gridSize` and `Papers.arxiv_2608_06345.GridAlphabet`:
  the uniform `[0, 1]^M` grid `Z_ε = {0, 1/K, …, 1}^M` with `K = max 1 ⌈2 / ε⌉`
  (Section 5.1).
* `Papers.arxiv_2608_06345.gridRound` and `Papers.arxiv_2608_06345.coarseGrainedPOVM`:
  coordinatewise grid rounding and coarse-grained grid-output POVM
  (Eq. `eq:coarse-grained-grid-povm`).
* `Papers.arxiv_2608_06345.gridFailSet` and `Papers.arxiv_2608_06345.gridFailureProb`:
  the failure event `B_a(ρ)` and failure functional `f_{ρ, a}(N)` (Eq. `eq:failure-functional`).
* `Papers.arxiv_2608_06345.probSimplex`: the probability simplex `P(X)` over a finite set `X`.

## Main results

* `Papers.arxiv_2608_06345.finite_minimax` and `Papers.arxiv_2608_06345.finite_minimax_eq`:
  Lemma 5.1 (`lem:finite-minimax`), minimax equality and attainment of both extrema via
  Sion's minimax theorem.
* `Papers.arxiv_2608_06345.finite_state_uniformization`: Proposition 5.2
  (`prop:finite-uniformization`), existence of one prior-free grid-output POVM uniform over
  any finite family of states.
* `Papers.arxiv_2608_06345.trace_distance_stability`: Lemma 5.3
  (`lem:trace-distance-stability`), expectation stability, tensor-power trace-distance
  subadditivity, and measurement-law stability.
* `Papers.arxiv_2608_06345.exists_finite_traceDistance_net`: existence of a finite
  trace-distance `s`-net in the compact state space `D(ℋ)`.
* `Papers.arxiv_2608_06345.finite_net_lift`: Theorem 5.4 (`thm:finite-net-lift`), lifting
  uniform guarantees from a finite trace-distance net to all density matrices.
* `Papers.arxiv_2608_06345.dimension_free_polylog_shadow_tomography`: Theorem 1.2
  (`thm:main`), dimension-free polylogarithmic shadow tomography with explicit universal
  constant `C = 49152`.
-/

public section

universe u v

namespace Papers.arxiv_2608_06345

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker

/-! ### Section 5.1: Common Finite Decoder and Grid Post-Processing -/

section CommonDecoder

/-- Grid resolution `K = max 1 ⌈2 / ε⌉` for the uniform `[0, 1]^M` grid `Z_ε`. -/
noncomputable def gridSize (ε : ℝ) : ℕ :=
  max 1 ⌈2 / ε⌉₊

/-- The finite grid outcome alphabet `Z_ε = {0, 1/K, …, 1}^M`, indexed by `Fin M → Fin (K + 1)`. -/
abbrev GridAlphabet (M K : ℕ) : Type :=
  Fin M → Fin (K + 1)

/-- The decoded real coordinate `z_j / K ∈ [0, 1]` of a grid point `z : GridAlphabet M K`. -/
@[expose] noncomputable def gridVal (K : ℕ) {M : ℕ} (z : GridAlphabet M K) (j : Fin M) : ℝ :=
  (z j : ℝ) / (K : ℝ)

/-- `gridSize ε` is at least `1`. -/
theorem one_le_gridSize (ε : ℝ) : 1 ≤ gridSize ε :=
  le_max_left 1 _

/-- For `1 ≤ K`, every decoded grid coordinate lies in `[0, 1]`. -/
theorem gridVal_mem_Icc {K M : ℕ} (hK : 1 ≤ K) (z : GridAlphabet M K) (j : Fin M) :
    gridVal K z j ∈ Set.Icc (0 : ℝ) 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hle : (z j : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ (z j).2
  exact ⟨div_nonneg (Nat.cast_nonneg _) hKpos.le, (div_le_one hKpos).mpr hle⟩

/-- Nearest-grid-point rounding of a scalar `t ∈ ℝ` into `Fin (K + 1)`. -/
noncomputable def gridRoundCoord (K : ℕ) (t : ℝ) : Fin (K + 1) :=
  ⟨min K (Nat.floor (max 0 (t * (K : ℝ)) + 1 / 2)), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Coordinatewise rounding map `R_ε : [0, 1]^M → Z_ε`. -/
noncomputable def gridRound (K : ℕ) {M : ℕ} (v : Fin M → ℝ) : GridAlphabet M K :=
  fun j ↦ gridRoundCoord K (v j)

/-- Rounding a scalar `t ∈ [0, 1]` to the uniform `1 / K`-grid has error at most `1 / (2 K)`. -/
theorem gridRoundCoord_error {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |((gridRoundCoord K t : ℕ) : ℝ) / (K : ℝ) - t| ≤ 1 / (2 * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ t * (K : ℝ) := mul_nonneg ht.1 hKpos.le
  have hxK : t * (K : ℝ) ≤ (K : ℝ) := by
    have := mul_le_mul_of_nonneg_right ht.2 hKpos.le
    simpa only [one_mul] using this
  have hmax : max 0 (t * (K : ℝ)) = t * (K : ℝ) := max_eq_right hx0
  have hfl_lt : Nat.floor (t * (K : ℝ) + 1 / 2) < K + 1 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  have hfl_le : Nat.floor (t * (K : ℝ) + 1 / 2) ≤ K := Nat.le_of_lt_succ hfl_lt
  have hval : ((gridRoundCoord K t : ℕ) : ℝ) = (Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) := by
    simp only [gridRoundCoord, hmax, min_eq_right hfl_le]
  rw [hval]
  have hlow : t * (K : ℝ) + 1 / 2 < (Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hhi : (Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) ≤ t * (K : ℝ) + 1 / 2 :=
    Nat.floor_le (by linarith)
  have habs : |(Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) - t * (K : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hrew : (Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) / (K : ℝ) - t =
      ((Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) - t * (K : ℝ)) / (K : ℝ) := by
    field_simp [hKpos.ne']
  rw [hrew, abs_div, abs_of_pos hKpos]
  calc |(Nat.floor (t * (K : ℝ) + 1 / 2) : ℝ) - t * (K : ℝ)| / (K : ℝ)
      ≤ (1 / 2) / (K : ℝ) := div_le_div_of_nonneg_right habs hKpos.le
    _ = 1 / (2 * (K : ℝ)) := by ring

/-- For `K = gridSize ε` (`0 < ε`), coordinatewise rounding has error at most `ε / 4`. -/
theorem gridRound_error {M : ℕ} {ε : ℝ} (hε : 0 < ε) {v : Fin M → ℝ}
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) (j : Fin M) :
    |gridVal (gridSize ε) (gridRound (gridSize ε) v) j - v j| ≤ ε / 4 := by
  have hK1 : 1 ≤ gridSize ε := one_le_gridSize ε
  have hKpos : (0 : ℝ) < gridSize ε := Nat.cast_pos.mpr (by omega)
  have hKge : 2 / ε ≤ (gridSize ε : ℝ) := by
    calc 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (gridSize ε : ℝ) := by exact_mod_cast le_max_right 1 ⌈2 / ε⌉₊
  have herr := gridRoundCoord_error hK1 (hv j)
  refine herr.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_right hKge hε.le
  rw [div_mul_cancel₀ 2 hε.ne'] at hmul
  linarith

/-- View a `GridAlphabet M K`-outcome POVM as a `ShadowStrategy` with the identity grid decoder. -/
noncomputable def gridStrategy {ι : Type*} [Fintype ι] [DecidableEq ι] {M T : ℕ}
    (K : ℕ) (hK : 1 ≤ K) (N : POVM (GridAlphabet M K) (Fin T → ι)) :
    ShadowStrategy ι M T (GridAlphabet M K) where
  measurement := N
  decoder := gridVal K
  decoder_mem_Icc := gridVal_mem_Icc hK

/-- The coarse-grained grid-output POVM `N_z = ∑_{y : R_K(ϑ(ρ_y)) = z} M_y`
(Eq. `eq:coarse-grained-grid-povm`). -/
noncomputable def coarseGrainedPOVM {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {M T : ℕ} (P : POVM X (Fin T → ι)) (O : Fin M → Matrix ι ι ℂ)
    (ρ : X → Matrix ι ι ℂ) (K : ℕ) : POVM (GridAlphabet M K) (Fin T → ι) :=
  P.map (fun y ↦ gridRound K (expectVec O (ρ y)))

/-- The failure set `B_a(ρ) = {z ∈ Z_K : ‖z - ϑ(ρ)‖_∞ > a}` of grid outputs failing at `ρ`. -/
noncomputable def gridFailSet {ι : Type*} [Fintype ι] {M : ℕ}
    (O : Fin M → Matrix ι ι ℂ) (K : ℕ) (a : ℝ) (ρ : Matrix ι ι ℂ) :
    Finset (GridAlphabet M K) :=
  have := Classical.decPred (fun z : GridAlphabet M K ↦
    ∃ j : Fin M, a < |gridVal K z j - expectVal (O j) ρ|)
  Finset.univ.filter (fun z : GridAlphabet M K ↦
    ∃ j : Fin M, a < |gridVal K z j - expectVal (O j) ρ|)

/-- Membership characterization of `gridFailSet`. -/
theorem mem_gridFailSet {ι : Type*} [Fintype ι] {M : ℕ}
    (O : Fin M → Matrix ι ι ℂ) (K : ℕ) (a : ℝ) (ρ : Matrix ι ι ℂ) (z : GridAlphabet M K) :
    z ∈ gridFailSet O K a ρ ↔ ∃ j : Fin M, a < |gridVal K z j - expectVal (O j) ρ| := by
  classical
  simp [gridFailSet]

/-- The failure probability functional `f_{ρ, a}(N) = ∑_{z ∈ B_a(ρ)} Tr(N_z ρ^{⊗ T})`
(Eq. `eq:failure-functional`). -/
noncomputable def gridFailureProb {ι : Type*} [Fintype ι] [DecidableEq ι] {M T : ℕ}
    (O : Fin M → Matrix ι ι ℂ) (K : ℕ) (a : ℝ) (ρ : Matrix ι ι ℂ)
    (N : POVM (GridAlphabet M K) (Fin T → ι)) : ℝ :=
  ∑ z ∈ gridFailSet O K a ρ, N.densityProb (tensorPow T ρ) z

/-- `gridFailureProb` coincides with `(gridStrategy K hK N).failureProb`. -/
theorem gridStrategy_failureProb {ι : Type*} [Fintype ι] [DecidableEq ι] {M T : ℕ}
    (K : ℕ) (hK : 1 ≤ K) (N : POVM (GridAlphabet M K) (Fin T → ι))
    (O : Fin M → Matrix ι ι ℂ) (a : ℝ) (ρ : Matrix ι ι ℂ) :
    (gridStrategy K hK N).failureProb O a ρ = gridFailureProb O K a ρ N := by
  classical
  rw [ShadowStrategy.failureProb_eq, gridFailureProb, gridStrategy]
  refine Finset.sum_congr ?_ fun z _ ↦ rfl
  ext z
  simp [mem_gridFailSet]

/-- Eq. `eq:rounded-failure-inclusion`: coarse-graining a POVM `P` onto the `ε`-grid has
`ε`-failure probability at most the `(ε / 2)`-failure probability of `P` itself. -/
theorem coarseGrainedPOVM_failureProb_le {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {M T : ℕ} (P : POVM X (Fin T → ι)) (O : Fin M → Matrix ι ι ℂ)
    (hO : ∀ j, IsObservable (O j)) (ρ : X → Matrix ι ι ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    {ε : ℝ} (hε : 0 < ε) (x : X) :
    gridFailureProb O (gridSize ε) ε (ρ x) (coarseGrainedPOVM P O ρ (gridSize ε)) ≤
      (have := Classical.decPred (fun y : X ↦
          ∃ j : Fin M, ε / 2 < |expectVal (O j) (ρ x) - expectVal (O j) (ρ y)|)
        ∑ y : X with (∃ j : Fin M, ε / 2 < |expectVal (O j) (ρ x) - expectVal (O j) (ρ y)|),
          P.densityProb (tensorPow T (ρ x)) y) := by
  classical
  set K := gridSize ε
  let f : X → GridAlphabet M K := fun y ↦ gridRound K (expectVec O (ρ y))
  have hmap_prob : ∀ z : GridAlphabet M K,
      (coarseGrainedPOVM P O ρ K).densityProb (tensorPow T (ρ x)) z =
        ∑ y : X with f y = z, P.densityProb (tensorPow T (ρ x)) y := by
    intro z
    rw [POVM.densityProb, coarseGrainedPOVM, POVM.map_effect, Finset.sum_mul, trace_sum,
      Complex.re_sum]
    rfl
  rw [gridFailureProb]
  simp_rw [hmap_prob]
  have hfiber :
      ∑ z ∈ gridFailSet O K ε (ρ x), ∑ y : X with f y = z,
        P.densityProb (tensorPow T (ρ x)) y =
      ∑ y : X with f y ∈ gridFailSet O K ε (ρ x),
        P.densityProb (tensorPow T (ρ x)) y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := gridFailSet O K ε (ρ x))
      (s := Finset.univ.filter (fun y : X ↦ f y ∈ gridFailSet O K ε (ρ x)))
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)]
    refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr ?_ fun y _ ↦ rfl
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hyz ↦ ⟨hyz ▸ hz, hyz⟩, fun ⟨_, hyz⟩ ↦ hyz⟩
  rw [hfiber]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ ↦
    P.densityProb_nonneg (isDensityMatrix_tensorPow T (hρ x)).posSemidef y)
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gridFailSet] at hy ⊢
  obtain ⟨j, hj⟩ := hy
  refine ⟨j, ?_⟩
  have hround : |gridVal K (f y) j - expectVal (O j) (ρ y)| ≤ ε / 4 :=
    gridRound_error hε (fun k ↦ expectVal_mem_Icc (hO k) (hρ y)) j
  have htri : |gridVal K (f y) j - expectVal (O j) (ρ x)| ≤
      |gridVal K (f y) j - expectVal (O j) (ρ y)| +
      |expectVal (O j) (ρ y) - expectVal (O j) (ρ x)| := by
    have h := abs_add_le (gridVal K (f y) j - expectVal (O j) (ρ y))
      (expectVal (O j) (ρ y) - expectVal (O j) (ρ x))
    simpa only [sub_add_sub_cancel] using h
  rw [abs_sub_comm (expectVal (O j) (ρ x)) (expectVal (O j) (ρ y))]
  linarith

end CommonDecoder

/-! ### Section 5.2: Finite-State Minimax and Uniformization -/

section FiniteMinimax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability simplex `P(X) = {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}`. -/
def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

/-- The probability simplex `P(X)` is convex over `ℝ`. -/
private theorem convex_probSimplex (X : Type*) [Fintype X] : Convex ℝ (probSimplex X) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp₁.1 x)) (mul_nonneg hb (hp₂.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp₁.2, hp₂.2, mul_one, hab]

/-- The probability simplex `P(X)` is compact. -/
private theorem isCompact_probSimplex (X : Type*) [Fintype X] : IsCompact (probSimplex X) := by
  have hclosed : IsClosed (probSimplex X) := by
    change IsClosed ({p : X → ℝ | ∀ x, 0 ≤ p x} ∩ {p : X → ℝ | ∑ x, p x = 1})
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun p hp x _ ↦ ?_
  refine ⟨hp.1 x, ?_⟩
  calc p x ≤ ∑ y : X, p y := Finset.single_le_sum (fun y _ ↦ hp.1 y) (Finset.mem_univ x)
    _ = 1 := hp.2

/-- The feasible set `L_T(Z)` of `Z`-outcome POVMs on `ℂ^{Fin T → ι}` as a subset of
`Z → Matrix (Fin T → ι) (Fin T → ι) ℂ`. -/
private def povmFeasibleSet (Z : Type*) [Fintype Z] (κ : Type*) [DecidableEq κ] :
    Set (Z → Matrix κ κ ℂ) :=
  {E | (∀ z, 0 ≤ E z) ∧ ∑ z, E z = 1}

/-- The feasible POVM set `L_T(Z)` is convex over `ℝ`. -/
private theorem convex_povmFeasibleSet (Z : Type*) [Fintype Z] (κ : Type*)
    [DecidableEq κ] : Convex ℝ (povmFeasibleSet Z κ) := by
  intro E₁ hE₁ E₂ hE₂ a b ha hb hab
  refine ⟨fun z ↦ ?_, ?_⟩
  · exact (((hE₁.1 z).posSemidef.smul ha).add ((hE₂.1 z).posSemidef.smul hb)).nonneg
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      hE₁.2, hE₂.2, ← add_smul, hab, one_smul]

/-- The feasible POVM set `L_T(Z)` is compact. -/
private theorem isCompact_povmFeasibleSet (Z : Type*) [Fintype Z] (κ : Type*) [Finite κ]
    [DecidableEq κ] : IsCompact (povmFeasibleSet Z κ) := by
  have : Fintype κ := Fintype.ofFinite κ
  have hclosed : IsClosed (povmFeasibleSet Z κ) := by
    change IsClosed ({E : Z → Matrix κ κ ℂ | ∀ z, 0 ≤ E z} ∩
      {E : Z → Matrix κ κ ℂ | ∑ z, E z = 1})
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_univ_pi fun _ : Z ↦
    isCompact_closedBall (0 : Matrix κ κ ℂ) 1).of_isClosed_subset hclosed fun E hE z _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, CStarAlgebra.norm_le_one_iff_of_nonneg _ (hE.1 z)]
  exact (⟨E, fun w ↦ (hE.1 w).posSemidef, hE.2⟩ : POVM Z κ).toMeasurement.effect_le_one z

/-- The feasible POVM set `L_T(Z)` is nonempty when `Z` is nonempty. -/
private theorem nonempty_povmFeasibleSet (Z : Type*) [Fintype Z] [Nonempty Z]
    (κ : Type*) [Finite κ] [DecidableEq κ] : (povmFeasibleSet Z κ).Nonempty := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let z₀ : Z := Classical.choice inferInstance
  exact ⟨(POVM.const z₀).effect, fun z ↦ ((POVM.const z₀).posSemidef z).nonneg,
    (POVM.const z₀).sum_effect⟩

/-- Lemma 5.1 (`lem:finite-minimax`): for any finite nonempty family of states `ρ : X → D(ℋ)`,
the finite-state minimax game admits a saddle point `(N*, p*)`, so both extrema are attained
and coincide. -/
theorem finite_minimax {X : Type*} [Fintype X] [Nonempty X] {M : ℕ}
    (ρ : X → Matrix ι ι ℂ) (O : Fin M → Matrix ι ι ℂ) (T K : ℕ) (a : ℝ) :
    ∃ (Nstar : POVM (GridAlphabet M K) (Fin T → ι)) (pstar : X → ℝ),
      pstar ∈ probSimplex X ∧
      (∀ N : POVM (GridAlphabet M K) (Fin T → ι),
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) Nstar) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) N)) ∧
      (∀ p ∈ probSimplex X,
        ∑ x : X, p x * gridFailureProb O K a (ρ x) Nstar ≤
        ∑ x : X, pstar x * gridFailureProb O K a (ρ x) Nstar) ∧
      (∀ N : POVM (GridAlphabet M K) (Fin T → ι),
        ∑ x : X, pstar x * gridFailureProb O K a (ρ x) Nstar ≤
        ∑ x : X, pstar x * gridFailureProb O K a (ρ x) N) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) Nstar) =
        ∑ x : X, pstar x * gridFailureProb O K a (ρ x) Nstar := by
  classical
  let Z := GridAlphabet M K
  let κ := Fin T → ι
  let Xset : Set (Z → Matrix κ κ ℂ) := povmFeasibleSet Z κ
  let Yset : Set (X → ℝ) := probSimplex X
  let fmat : X → (Z → Matrix κ κ ℂ) → ℝ := fun x E ↦
    ∑ z ∈ gridFailSet O K a (ρ x), (E z * tensorPow T (ρ x)).trace.re
  let J : (Z → Matrix κ κ ℂ) → (X → ℝ) → ℝ := fun E p ↦ ∑ x : X, p x * fmat x E
  have hXne : Xset.Nonempty := nonempty_povmFeasibleSet Z κ
  have hXconv : Convex ℝ Xset := convex_povmFeasibleSet Z κ
  have hXcomp : IsCompact Xset := isCompact_povmFeasibleSet Z κ
  have hYne : Yset.Nonempty := by
    let x₀ : X := Classical.choice inferInstance
    refine ⟨Pi.single x₀ 1, fun x ↦ ?_, by simp⟩
    by_cases hx : x = x₀
    · simp [hx]
    · simp [hx]
  have hYconv : Convex ℝ Yset := convex_probSimplex X
  have hYcomp : IsCompact Yset := isCompact_probSimplex X
  have hfmat_affine : ∀ (x : X) (E₁ E₂ : Z → Matrix κ κ ℂ) (c₁ c₂ : ℝ),
      fmat x (c₁ • E₁ + c₂ • E₂) = c₁ * fmat x E₁ + c₂ * fmat x E₂ := by
    intro x E₁ E₂ c₁ c₂
    simp only [fmat, Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul, trace_add,
      trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hJ_lsc : ∀ p ∈ Yset, LowerSemicontinuousOn (fun E ↦ J E p) Xset := by
    intro p _
    have hc : Continuous (fun E ↦ J E p) := by
      unfold J fmat Matrix.trace
      fun_prop
    exact hc.continuousOn.lowerSemicontinuousOn
  have hJ_qconv : ∀ p ∈ Yset, QuasiconvexOn ℝ Xset (fun E ↦ J E p) := by
    intro p _
    have hconv : ConvexOn ℝ Xset (fun E ↦ J E p) := by
      refine ⟨hXconv, fun E₁ _ E₂ _ c₁ c₂ _ _ _ ↦ ?_⟩
      simp only [J, hfmat_affine, mul_add, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
      refine le_of_eq ?_
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
    exact hconv.quasiconvexOn
  have hJ_usc : ∀ E ∈ Xset, UpperSemicontinuousOn (fun p ↦ J E p) Yset := by
    intro E _
    have hc : Continuous (fun p ↦ J E p) := by
      unfold J
      fun_prop
    exact hc.continuousOn.upperSemicontinuousOn
  have hJ_qconc : ∀ E ∈ Xset, QuasiconcaveOn ℝ Yset (fun p ↦ J E p) := by
    intro E _
    have hconc : ConcaveOn ℝ Yset (fun p ↦ J E p) := by
      refine ⟨hYconv, fun p₁ _ p₂ _ c₁ c₂ _ _ _ ↦ ?_⟩
      simp only [J, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine le_of_eq ?_
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
    exact hconc.quasiconcaveOn
  obtain ⟨Estar, hEstar, pstar, hpstar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hXne hXconv hXcomp hJ_lsc hJ_qconv
      hYconv hYne hYcomp hJ_usc hJ_qconc
  let Nstar : POVM Z κ := ⟨Estar, fun z ↦ (hEstar.1 z).posSemidef, hEstar.2⟩
  have hJ_eq : ∀ (N : POVM Z κ) (p : X → ℝ),
      J N.effect p = ∑ x : X, p x * gridFailureProb O K a (ρ x) N := fun N p ↦ by
    rfl
  have hNmem : ∀ N : POVM Z κ, N.effect ∈ Xset := fun N ↦
    ⟨fun z ↦ (N.posSemidef z).nonneg, N.sum_effect⟩
  have hmax_le_sup : ∀ (N : POVM Z κ) (p : X → ℝ), p ∈ Yset →
      J N.effect p ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) N) := by
    intro N p hp
    rw [hJ_eq]
    calc ∑ x : X, p x * gridFailureProb O K a (ρ x) N
        ≤ ∑ x : X, p x *
            Finset.univ.sup' Finset.univ_nonempty (fun y ↦ gridFailureProb O K a (ρ y) N) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun y ↦ gridFailureProb O K a (ρ y) N) (Finset.mem_univ x)) (hp.1 x)
      _ = (∑ x : X, p x) *
            Finset.univ.sup' Finset.univ_nonempty (fun y ↦ gridFailureProb O K a (ρ y) N) := by
          rw [← Finset.sum_mul]
      _ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ gridFailureProb O K a (ρ y) N) := by
          rw [hp.2, one_mul]
  have hsup_le_star :
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) Nstar) ≤
        J Estar pstar := by
    rw [Finset.sup'_le_iff]
    intro x _
    have hdirac : (Pi.single x (1 : ℝ) : X → ℝ) ∈ Yset := by
      refine ⟨fun y ↦ ?_, by simp⟩
      by_cases hy : y = x
      · simp [hy]
      · simp [hy]
    have hle : J Estar (Pi.single x 1) ≤ J Estar pstar :=
      hsaddle Estar hEstar (Pi.single x 1) hdirac
    have hval : J Estar (Pi.single x 1) = gridFailureProb O K a (ρ x) Nstar := by
      simp only [J, fmat, gridFailureProb, POVM.densityProb, Nstar]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Pi.single_eq_of_ne hy]
      · intro habs; exact absurd (Finset.mem_univ x) habs
    rwa [← hval]
  have hval_eq :
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) Nstar) =
        ∑ x : X, pstar x * gridFailureProb O K a (ρ x) Nstar :=
    le_antisymm hsup_le_star (hmax_le_sup Nstar pstar hpstar)
  refine ⟨Nstar, pstar, hpstar, ?_, ?_, ?_, hval_eq⟩
  · intro N
    calc Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) Nstar)
        = J Estar pstar := hval_eq
      _ ≤ J N.effect pstar := hsaddle N.effect (hNmem N) pstar hpstar
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) N) :=
          hmax_le_sup N pstar hpstar
  · intro p hp
    exact hsaddle Estar hEstar p hp
  · intro N
    exact hsaddle N.effect (hNmem N) pstar hpstar

/-- Explicit `⨅ / ⨆` minimax identity form of Lemma 5.1 (`eq:finite-minimax-identity`). -/
theorem finite_minimax_eq {X : Type*} [Fintype X] [Nonempty X] {M : ℕ}
    (ρ : X → Matrix ι ι ℂ) (O : Fin M → Matrix ι ι ℂ) (T K : ℕ) (a : ℝ) :
    (⨅ N : POVM (GridAlphabet M K) (Fin T → ι),
        Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) N)) =
      ⨆ p : {p : X → ℝ // p ∈ probSimplex X},
        ⨅ N : POVM (GridAlphabet M K) (Fin T → ι),
          ∑ x : X, p.1 x * gridFailureProb O K a (ρ x) N := by
  obtain ⟨Nstar, pstar, hpstar, hmin, hmax_p, hmin_N, heq⟩ := finite_minimax ρ O T K a
  have : Nonempty (POVM (GridAlphabet M K) (Fin T → ι)) := ⟨Nstar⟩
  have : Nonempty {p : X → ℝ // p ∈ probSimplex X} := ⟨⟨pstar, hpstar⟩⟩
  let v := ∑ x : X, pstar x * gridFailureProb O K a (ρ x) Nstar
  have h1 : (⨅ N : POVM (GridAlphabet M K) (Fin T → ι),
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K a (ρ x) N)) = v := by
    refine le_antisymm ?_ ?_
    · exact (ciInf_le ⟨v, Set.forall_mem_range.mpr fun N ↦ heq.symm.le.trans (hmin N)⟩
        Nstar).trans_eq heq
    · exact le_ciInf fun N ↦ heq.symm.le.trans (hmin N)
  have h2 : (⨆ p : {p : X → ℝ // p ∈ probSimplex X},
      ⨅ N : POVM (GridAlphabet M K) (Fin T → ι),
        ∑ x : X, p.1 x * gridFailureProb O K a (ρ x) N) = v := by
    have hbdd_inner : ∀ p : {p : X → ℝ // p ∈ probSimplex X},
        BddBelow (Set.range (fun N : POVM (GridAlphabet M K) (Fin T → ι) ↦
          ∑ x : X, p.1 x * gridFailureProb O K a (ρ x) N)) := by
      intro p
      let Z := GridAlphabet M K
      let κ := Fin T → ι
      have hcomp := isCompact_povmFeasibleSet Z κ
      have hne := nonempty_povmFeasibleSet Z κ
      have hcont : Continuous (fun E : Z → Matrix κ κ ℂ ↦
          ∑ x : X, p.1 x * ∑ z ∈ gridFailSet O K a (ρ x), (E z * tensorPow T (ρ x)).trace.re) := by
        unfold Matrix.trace
        fun_prop
      obtain ⟨E₀, _, hE₀⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
      refine ⟨∑ x : X, p.1 x * ∑ z ∈ gridFailSet O K a (ρ x),
          (E₀ z * tensorPow T (ρ x)).trace.re, Set.forall_mem_range.mpr fun N ↦ ?_⟩
      exact hE₀ ⟨fun z ↦ (N.posSemidef z).nonneg, N.sum_effect⟩
    have hle_v : ∀ p : {p : X → ℝ // p ∈ probSimplex X},
        (⨅ N : POVM (GridAlphabet M K) (Fin T → ι),
          ∑ x : X, p.1 x * gridFailureProb O K a (ρ x) N) ≤ v := fun p ↦
      (ciInf_le (hbdd_inner p) Nstar).trans (hmax_p p.1 p.2)
    have hge_v : v ≤ ⨅ N : POVM (GridAlphabet M K) (Fin T → ι),
        ∑ x : X, pstar x * gridFailureProb O K a (ρ x) N :=
      le_ciInf hmin_N
    refine le_antisymm ?_ ?_
    · exact ciSup_le hle_v
    · exact hge_v.trans (le_ciSup ⟨v, Set.forall_mem_range.mpr hle_v⟩ ⟨pstar, hpstar⟩)
  rw [h1, h2]

/-- Proposition 5.2 (`prop:finite-uniformization`): for any finite nonempty family of density
matrices `ρ : X → D(ℋ)`, accuracy `ε ∈ (0, 1]`, and failure probability `β ∈ (0, 1)`, there is
one prior-free grid-output POVM `N` on `T = r * n ≤ (768 / ε²) L_β⁴ / (log L_β)³` copies
achieving failure probability at most `β` on every `ρ x`. -/
theorem finite_state_uniformization {X : Type*} [Finite X] [Nonempty X]
    (ρ : X → Matrix ι ι ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    {M : ℕ} (hM : 1 ≤ M) (O : Fin M → Matrix ι ι ℂ) (hO : ∀ j, IsObservable (O j))
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let r := highConfRounds (β / M)
    let n := highConfBlockSize (ε / 2) (β / M)
    let T := r * n
    let K := gridSize ε
    let Lβ := Real.log (16 * (M : ℝ) / β)
    1 ≤ T ∧
    (∃ N : POVM (GridAlphabet M K) (Fin T → ι),
      ∀ x : X, gridFailureProb O K ε (ρ x) N ≤ β) ∧
    (T : ℝ) ≤ (768 / ε ^ 2) * Lβ ^ 4 / (Real.log Lβ) ^ 3 := by
  classical
  let _ := Fintype.ofFinite X
  intro r n T K Lβ
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hτ0 : 0 < β / M := div_pos hβ0 hMpos
  have hτ1 : β / M < 1 := (div_lt_one hMpos).mpr (by linarith)
  have hε2_0 : 0 < ε / 2 := half_pos hε0
  have hε2_1 : ε / 2 ≤ 1 := by linarith
  have hr1 : 1 ≤ r := one_le_highConfRounds hτ0 hτ1
  have hn1 : 1 ≤ n := one_le_highConfBlockSize hε2_0 hτ0 hτ1
  have hT1 : 1 ≤ T := Nat.mul_pos hr1 hn1
  have hTbound : (T : ℝ) ≤ (768 / ε ^ 2) * Lβ ^ 4 / (Real.log Lβ) ^ 3 := by
    have h := highConf_copy_bound hM hε2_0 hε2_1 hβ0 hβ1
    refine h.trans_eq ?_
    field_simp [hε0.ne']
    ring
  obtain ⟨Nstar, pstar, hpstar, _, _, hmin_N, heq⟩ := finite_minimax ρ O T K ε
  refine ⟨hT1, ⟨Nstar, ?_⟩, hTbound⟩
  let E : FiniteEnsemble X ι :=
    { weight := pstar
      state := ρ
      weight_nonneg := hpstar.1
      sum_weight := hpstar.2
      isDensityMatrix := hρ }
  let Np : POVM (GridAlphabet M K) (Fin T → ι) :=
    coarseGrainedPOVM (flattenedSequentialPGM E n r hr1) O ρ K
  have hNp_bayes : ∑ x : X, pstar x * gridFailureProb O K ε (ρ x) Np ≤ β := by
    have hstep1 :
        ∑ x : X, pstar x * gridFailureProb O K ε (ρ x) Np ≤
        ∑ x : X, pstar x *
          (∑ y : X with (∃ j : Fin M, ε / 2 < |expectVal (O j) (ρ x) - expectVal (O j) (ρ y)|),
            (flattenedSequentialPGM E n r hr1).densityProb (tensorPow T (ρ x)) y) := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hpstar.1 x)
      refine (coarseGrainedPOVM_failureProb_le (flattenedSequentialPGM E n r hr1)
        O hO ρ hρ hε0 x).trans_eq ?_
      refine Finset.sum_congr ?_ fun y _ ↦ rfl
      ext y; simp
    have hstep2 :
        ∑ x : X, pstar x *
          (∑ y : X with (∃ j : Fin M, ε / 2 < |expectVal (O j) (ρ x) - expectVal (O j) (ρ y)|),
            (flattenedSequentialPGM E n r hr1).densityProb (tensorPow T (ρ x)) y) =
        ∑ xy : X × X with
          (∃ j : Fin M, ε / 2 < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|),
          E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 := by
      have hflat : ∀ x y : X,
          (flattenedSequentialPGM E n r hr1).densityProb (tensorPow T (ρ x)) y =
            seqFinalProb E n r hr1 x y := fun x y ↦
        flattenedSequentialPGM_densityProb E n r hr1 x y
      simp_rw [hflat, Finset.mul_sum, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
    have hcor := (simultaneous_finite_prior_concentration E hM O hO hε2_0 hε2_1 hβ0 hβ1).1
    have hcor' :
        ∑ xy : X × X with
          (∃ j : Fin M, ε / 2 < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|),
          E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 ≤ β := by
      refine (Finset.sum_congr ?_ fun xy _ ↦ rfl).trans_le hcor
      ext xy; simp
    exact (hstep1.trans_eq hstep2).trans hcor'
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ gridFailureProb O K ε (ρ x) Nstar) ≤ β := by
    rw [heq]
    exact (hmin_N Np).trans hNp_bayes
  intro x
  exact (Finset.le_sup' (fun y ↦ gridFailureProb O K ε (ρ y) Nstar) (Finset.mem_univ x)).trans
    hsup_le

end FiniteMinimax

/-! ### Section 5.3: Trace-Distance Stability, Compactness Net, and Finite-Net Lift -/

section TraceDistanceNet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplicativity of the trace norm under Kronecker product:
`‖A ⊗ₖ B‖₁ = ‖A‖₁ ‖B‖₁`. -/
theorem traceNorm_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  let HA := CFC.sqrt (Aᴴ * A)
  let HB := CFC.sqrt (Bᴴ * B)
  have hHA : HA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHB : HB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = HA ⊗ₖ HB := by
    apply CFC.sqrt_unique _ (hHA.kronecker hHB).nonneg
    rw [← Matrix.mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg,
      Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  rw [Matrix.traceNorm, Matrix.traceNorm, Matrix.traceNorm, hsqrt, Matrix.trace_kronecker]
  have hAreal : HA.trace = (HA.trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hHA.trace_nonneg).2.symm
  have hBreal : HB.trace = (HB.trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hHB.trace_nonneg).2.symm
  rw [hAreal, hBreal, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]

/-- The trace norm of any density matrix equals `1`. -/
theorem traceNorm_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  have hsqrt : CFC.sqrt (ρᴴ * ρ) = ρ := by
    apply CFC.sqrt_unique _ hρ.posSemidef.nonneg
    rw [hρ.posSemidef.isHermitian.eq]
  rw [Matrix.traceNorm, hsqrt, hρ.trace_eq_one, Complex.one_re]

/-- Reindexing a square matrix by an equivalence preserves the trace norm. -/
theorem traceNorm_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  let V : Matrix n m ℂ := fun i j ↦ if e j = i then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ i : n, Vᴴ j₁ i * V i j₂ =
        star (if e j₁ = i then (1 : ℂ) else 0) * (if e j₂ = i then 1 else 0) := fun i ↦ by
      rw [conjTranspose_apply]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (e j₁)]
    · by_cases h : j₁ = j₂
      · subst h; simp
      · have hne : e j₂ ≠ e j₁ := fun heq ↦ h (e.injective heq).symm
        simp [h, hne]
    · intro i _ hi
      have hne : e j₁ ≠ i := fun heq ↦ hi heq.symm
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hconj : V * A * Vᴴ = Matrix.reindex e e A := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.reindex_apply, submatrix_apply]
    have hmul_entry : ∀ j₂ : m, (V * A) i₁ j₂ = A (e.symm i₁) j₂ := by
      intro j₂
      rw [Matrix.mul_apply]
      simp only [V]
      rw [Finset.sum_eq_single (e.symm i₁)]
      · simp
      · intro j₁ _ hj₁
        have hne : e j₁ ≠ i₁ := fun heq ↦ hj₁ (e.injective (by simpa using heq))
        simp [hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    simp_rw [hmul_entry, conjTranspose_apply]
    simp only [V]
    rw [Finset.sum_eq_single (e.symm i₂)]
    · simp
    · intro j₂ _ hj₂
      have hne : e j₂ ≠ i₂ := fun heq ↦ hj₂ (e.injective (by simpa using heq))
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [← hconj]
  exact Matrix.traceNorm_isometry_conj hV A

omit [Fintype ι] [DecidableEq ι] in
/-- Reindexing `tensorPow (T + 1) A` along `(Fin.consEquiv _).symm` yields
`A ⊗ₖ tensorPow T A`. -/
private theorem reindex_tensorPow_succ (T : ℕ) (A : Matrix ι ι ℂ) :
    Matrix.reindex (Fin.consEquiv (fun _ : Fin (T + 1) ↦ ι)).symm
      (Fin.consEquiv (fun _ : Fin (T + 1) ↦ ι)).symm (tensorPow (T + 1) A) =
      A ⊗ₖ tensorPow T A := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_symm, tensorPow_apply,
    Matrix.kroneckerMap_apply, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
    Fin.cons_succ]

/-- Tensor-power subadditivity of trace distance:
`d_tr(ρ^{⊗ T}, σ^{⊗ T}) ≤ T * d_tr(ρ, σ)` (Eq. `eq:tensor-trace-stability`). -/
theorem traceDistance_tensorPow_le (T : ℕ) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance (tensorPow T ρ) (tensorPow T σ) ≤ (T : ℝ) * traceDistance ρ σ := by
  induction T with
  | zero =>
    have heq : tensorPow 0 ρ = tensorPow 0 σ := by
      ext u v; simp [tensorPow_apply]
    rw [heq, traceDistance_self, Nat.cast_zero, zero_mul]
  | succ T ih =>
    let e := (Fin.consEquiv (fun _ : Fin (T + 1) ↦ ι)).symm
    have hreindex :
        (tensorPow (T + 1) ρ - tensorPow (T + 1) σ).traceNorm =
          (ρ ⊗ₖ tensorPow T ρ - σ ⊗ₖ tensorPow T σ).traceNorm := by
      rw [← traceNorm_reindex e, Matrix.reindex_apply, Matrix.submatrix_sub]
      change (Matrix.reindex e e (tensorPow (T + 1) ρ) -
        Matrix.reindex e e (tensorPow (T + 1) σ)).traceNorm = _
      rw [reindex_tensorPow_succ, reindex_tensorPow_succ]
    have hsplit :
        ρ ⊗ₖ tensorPow T ρ - σ ⊗ₖ tensorPow T σ =
          (ρ - σ) ⊗ₖ tensorPow T ρ + σ ⊗ₖ (tensorPow T ρ - tensorPow T σ) := by
      ext ⟨a, u⟩ ⟨b, v⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
      ring
    have hnorm :
        (tensorPow (T + 1) ρ - tensorPow (T + 1) σ).traceNorm ≤
          (ρ - σ).traceNorm + (tensorPow T ρ - tensorPow T σ).traceNorm := by
      rw [hreindex, hsplit]
      refine (Matrix.traceNorm_add_le _ _).trans ?_
      rw [traceNorm_kronecker, traceNorm_kronecker,
        traceNorm_of_isDensityMatrix (isDensityMatrix_tensorPow T hρ),
        traceNorm_of_isDensityMatrix hσ, mul_one, one_mul]
    rw [traceDistance, traceDistance, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hih : (tensorPow T ρ - tensorPow T σ).traceNorm / 2 ≤ (T : ℝ) * ((ρ - σ).traceNorm / 2) :=
      ih
    linarith

/-- Lemma 5.3 (`lem:trace-distance-stability`): if `d_tr(ρ, σ) ≤ s`, then
1. `|Tr(E_j ρ) - Tr(E_j σ)| ≤ s` for every observable `E_j` (Eq. `eq:effect-trace-stability`),
2. `d_tr(ρ^{⊗ T}, σ^{⊗ T}) ≤ T s` for all `T` (Eq. `eq:tensor-trace-stability`), and
3. `|ℙ_ρ^N[A] - ℙ_σ^N[A]| ≤ T s` for every `T`-copy POVM `N` and event `A`
   (Eq. `eq:measurement-law-stability`). -/
theorem trace_distance_stability {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {s : ℝ}
    (hdist : traceDistance ρ σ ≤ s) :
    (∀ {E : Matrix ι ι ℂ}, IsObservable E → |expectVal E ρ - expectVal E σ| ≤ s) ∧
    (∀ T : ℕ, traceDistance (tensorPow T ρ) (tensorPow T σ) ≤ (T : ℝ) * s) ∧
    (∀ (T : ℕ) {Z : Type v} [Fintype Z] (N : POVM Z (Fin T → ι)) (A : Finset Z),
      |(∑ z ∈ A, N.densityProb (tensorPow T ρ) z) -
        ∑ z ∈ A, N.densityProb (tensorPow T σ) z| ≤ (T : ℝ) * s) := by
  have h1 : ∀ {E : Matrix ι ι ℂ}, IsObservable E → |expectVal E ρ - expectVal E σ| ≤ s := by
    intro E hE
    have h := POVM.abs_sum_densityProb_sub_le_traceDistance (observablePOVM hE) {true} hρ hσ
    simp only [Finset.sum_singleton, POVM.densityProb, observablePOVM_effect, ↓reduceIte] at h
    exact h.trans hdist
  have h2 : ∀ T : ℕ, traceDistance (tensorPow T ρ) (tensorPow T σ) ≤ (T : ℝ) * s := fun T ↦
    (traceDistance_tensorPow_le T hρ hσ).trans
      (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg T))
  have h3 : ∀ (T : ℕ) {Z : Type v} [Fintype Z] (N : POVM Z (Fin T → ι)) (A : Finset Z),
      |(∑ z ∈ A, N.densityProb (tensorPow T ρ) z) -
        ∑ z ∈ A, N.densityProb (tensorPow T σ) z| ≤ (T : ℝ) * s := fun T _ _ N A ↦
    (POVM.abs_sum_densityProb_sub_le_traceDistance N A
      (isDensityMatrix_tensorPow T hρ) (isDensityMatrix_tensorPow T hσ)).trans (h2 T)
  exact ⟨h1, h2, h3⟩

/-- Every density matrix satisfies `ρ ≤ 1` in the Loewner order. -/
private theorem densityMatrix_le_one {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : ρ ≤ 1 := by
  have hH := hρ.posSemidef.isHermitian
  let U := hH.eigenvectorUnitary
  have hU1 : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have hU2 : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hspec : ρ = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rfl
  have htr : ∑ i : ι, hH.eigenvalues i = 1 := by
    have htrC : (∑ i : ι, (hH.eigenvalues i : ℂ)) = 1 := by
      calc (∑ i : ι, (hH.eigenvalues i : ℂ))
          = (diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace := (trace_diagonal _).symm
        _ = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) *
              diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace := by rw [hU2, Matrix.one_mul]
        _ = ((U : Matrix ι ι ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
              (U : Matrix ι ι ℂ)ᴴ).trace := by
            rw [Matrix.mul_assoc, trace_mul_comm (U : Matrix ι ι ℂ)ᴴ]
        _ = ρ.trace := by rw [← hspec]
        _ = 1 := hρ.trace_eq_one
    have hre := congrArg Complex.re htrC
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre
  have hle1 : ∀ i : ι, hH.eigenvalues i ≤ 1 := by
    intro i
    calc hH.eigenvalues i
        ≤ ∑ j : ι, hH.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
      _ = 1 := htr
  have hD : (diagonal (fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    rw [Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; linarith [hle1 i], rfl⟩
  have hsub : 1 - ρ = (U : Matrix ι ι ℂ) *
      diagonal (fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    have h1 : (1 : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * 1 * (U : Matrix ι ι ℂ)ᴴ := by
      rw [Matrix.mul_one, hU1]
    calc 1 - ρ
        = (U : Matrix ι ι ℂ) * 1 * (U : Matrix ι ι ℂ)ᴴ -
            (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
              (U : Matrix ι ι ℂ)ᴴ := by
          conv_lhs => rw [h1, hspec]
      _ = (U : Matrix ι ι ℂ) * (1 - diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) *
            (U : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ := by
          congr 2
          ext i j
          simp only [Matrix.sub_apply, Matrix.one_apply, diagonal_apply]
          split_ifs <;> simp
  exact sub_nonneg.mp (by rw [hsub]; exact (hD.mul_mul_conjTranspose_same _).nonneg)

/-- The trace norm is bounded by the entrywise `ℓ¹`-norm. -/
private theorem traceNorm_le_sum_norm (Δ : Matrix ι ι ℂ) :
    Δ.traceNorm ≤ ∑ i : ι, ∑ k : ι, ‖Δ k i‖ := by
  obtain ⟨U, hU, htr, _⟩ := Matrix.traceNorm_eq_max_re_trace Δ
  have hUentry : ∀ k i : ι, ‖U k i‖ ≤ 1 := by
    intro k i
    have hUU : (Uᴴ * U) i i = 1 := by
      rw [← star_eq_conjTranspose, (mem_unitaryGroup_iff').mp hU, Matrix.one_apply_eq]
    have hsum : ∑ j : ι, ‖U j i‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hUU
      simp only [Matrix.mul_apply, conjTranspose_apply, Complex.one_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsq : ‖U k i‖ ^ 2 ≤ 1 := by
      calc ‖U k i‖ ^ 2 ≤ ∑ j : ι, ‖U j i‖ ^ 2 :=
            Finset.single_le_sum (f := fun j ↦ ‖U j i‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
        _ = 1 := hsum
    nlinarith [norm_nonneg (U k i)]
  rw [← htr]
  calc (Uᴴ * Δ).trace.re
      ≤ ‖(Uᴴ * Δ).trace‖ := Complex.re_le_norm _
    _ = ‖∑ i : ι, ∑ k : ι, star (U k i) * Δ k i‖ := by
        simp [Matrix.trace, diag_apply, Matrix.mul_apply]
    _ ≤ ∑ i : ι, ‖∑ k : ι, star (U k i) * Δ k i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ k : ι, ‖star (U k i) * Δ k i‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ k : ι, ‖Δ k i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_star]
        calc ‖U k i‖ * ‖Δ k i‖ ≤ 1 * ‖Δ k i‖ :=
              mul_le_mul_of_nonneg_right (hUentry k i) (norm_nonneg _)
          _ = ‖Δ k i‖ := one_mul _

/-- For fixed `σ`, the trace distance `ρ ↦ d_tr(ρ, σ)` is continuous on `Matrix ι ι ℂ`. -/
theorem continuous_traceDistance_left (σ : Matrix ι ι ℂ) :
    Continuous (fun ρ : Matrix ι ι ℂ ↦ traceDistance ρ σ) := by
  have hcont0 : ContinuousAt (fun Δ : Matrix ι ι ℂ ↦ Δ.traceNorm) 0 := by
    rw [ContinuousAt, Matrix.traceNorm_zero]
    have hupper : Filter.Tendsto (fun Δ : Matrix ι ι ℂ ↦ ∑ i : ι, ∑ k : ι, ‖Δ k i‖)
        (nhds 0) (nhds 0) := by
      have hc : Continuous (fun Δ : Matrix ι ι ℂ ↦ ∑ i : ι, ∑ k : ι, ‖Δ k i‖) := by
        fun_prop
      have h0 : (∑ i : ι, ∑ k : ι, ‖(0 : Matrix ι ι ℂ) k i‖) = 0 := by simp
      rw [← h0]
      exact hc.continuousAt
    exact squeeze_zero (fun Δ ↦ Matrix.traceNorm_nonneg Δ) traceNorm_le_sum_norm hupper
  rw [continuous_iff_continuousAt]
  intro ρ₀
  rw [Metric.continuousAt_iff] at hcont0 ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hcont0 (2 * ε) (by linarith)
  refine ⟨δ, hδ, fun {ρ} hρ ↦ ?_⟩
  have hdiff : dist (ρ - ρ₀) 0 < δ := by simpa [dist_eq_norm] using hρ
  have htn := hball hdiff
  rw [Matrix.traceNorm_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (Matrix.traceNorm_nonneg _)] at htn
  have hlip : |traceDistance ρ σ - traceDistance ρ₀ σ| ≤ traceDistance ρ ρ₀ := by
    rw [abs_le]
    constructor
    · linarith [traceDistance_triangle ρ₀ ρ σ, traceDistance_comm ρ ρ₀]
    · linarith [traceDistance_triangle ρ ρ₀ σ]
  rw [Real.dist_eq]
  have htd : traceDistance ρ ρ₀ < ε := by
    rw [traceDistance]
    linarith
  exact hlip.trans_lt htd

/-- Compactness of the finite-dimensional state space `D(ℋ)` yields a finite nonempty
trace-distance `s`-net for every `s > 0` when `ι` is nonempty. -/
theorem exists_finite_traceDistance_net [Nonempty ι] {s : ℝ} (hs : 0 < s) :
    ∃ F : Finset (Matrix ι ι ℂ),
      F.Nonempty ∧
      (∀ σ ∈ F, IsDensityMatrix σ) ∧
      (∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → ∃ σ ∈ F, traceDistance ρ σ ≤ s) := by
  classical
  let D : Set (Matrix ι ι ℂ) := {ρ | IsDensityMatrix ρ}
  have hDclosed : IsClosed D := by
    have heq : D = {ρ : Matrix ι ι ℂ | 0 ≤ ρ} ∩ {ρ : Matrix ι ι ℂ | ρ.trace = 1} := by
      ext ρ
      simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h.posSemidef.nonneg, h.trace_eq_one⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Matrix.nonneg_iff_posSemidef.mp h1, h2⟩⟩
    rw [heq]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (by unfold Matrix.trace; fun_prop) continuous_const)
  have hDcomp : IsCompact D := by
    refine (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset hDclosed fun ρ hρ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right,
      CStarAlgebra.norm_le_one_iff_of_nonneg ρ hρ.posSemidef.nonneg]
    exact densityMatrix_le_one hρ
  have hDne : D.Nonempty := by
    let i₀ : ι := Classical.choice inferInstance
    let ρ₀ : Matrix ι ι ℂ := single i₀ i₀ 1
    refine ⟨ρ₀, ?_, ?_⟩
    · have hfac : ρ₀ = ρ₀ᴴ * ρ₀ := by
        ext a b
        rw [Matrix.mul_apply]
        have hterm : ∀ j : ι, ρ₀ᴴ a j * ρ₀ j b =
            star (single i₀ i₀ (1 : ℂ) j a) * single i₀ i₀ (1 : ℂ) j b := fun j ↦ by
          rw [conjTranspose_apply]
        simp_rw [hterm]
        rw [Finset.sum_eq_single i₀]
        · simp only [ρ₀, single, of_apply]
          by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [ha, hb]
        · intro j _ hj
          have hne : i₀ ≠ j := hj.symm
          simp [single, hne]
        · intro habs; exact absurd (Finset.mem_univ i₀) habs
      rw [hfac]
      exact posSemidef_conjTranspose_mul_self _
    · simp [ρ₀, Matrix.trace, single]
  let U : Matrix ι ι ℂ → Set (Matrix ι ι ℂ) := fun σ ↦ {ρ | traceDistance ρ σ < s}
  have hUopen : ∀ σ ∈ D, IsOpen (U σ) := fun σ _ ↦
    isOpen_lt (continuous_traceDistance_left σ) continuous_const
  have hcover : D ⊆ ⋃ σ ∈ D, U σ := by
    intro ρ hρ
    exact Set.mem_biUnion hρ (by simp only [U, Set.mem_ofPred_eq, traceDistance_self, hs])
  obtain ⟨Fset, hFD, hFfin, hFcov⟩ := hDcomp.elim_finite_subcover_image hUopen hcover
  let F : Finset (Matrix ι ι ℂ) := hFfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨ρ₀, hρ₀⟩ := hDne
    obtain ⟨σ, hσF, _⟩ := Set.mem_iUnion₂.mp (hFcov hρ₀)
    exact ⟨σ, (Set.Finite.mem_toFinset hFfin).mpr hσF⟩
  refine ⟨F, hFne, fun σ hσ ↦ hFD ((Set.Finite.mem_toFinset hFfin).mp hσ), fun ρ hρ ↦ ?_⟩
  obtain ⟨σ, hσF, hlt⟩ := Set.mem_iUnion₂.mp (hFcov hρ)
  exact ⟨σ, (Set.Finite.mem_toFinset hFfin).mpr hσF, le_of_lt hlt⟩

/-- Theorem 5.4 (`thm:finite-net-lift`): if a `Z_ε₁`-outcome POVM `N` has `ε₁`-failure
probability at most `β` on a finite trace-distance `s`-net `F`, with `s ≤ ε - ε₁` and
`T * s ≤ δ - β`, then `N` achieves `ε`-failure probability at most `δ` on every density matrix. -/
theorem finite_net_lift {M T K : ℕ} (O : Fin M → Matrix ι ι ℂ) (hO : ∀ j, IsObservable (O j))
    {ε₁ ε β δ s : ℝ} (hs1 : s ≤ ε - ε₁) (hs2 : (T : ℝ) * s ≤ δ - β)
    (F : Finset (Matrix ι ι ℂ)) (hF_dm : ∀ σ ∈ F, IsDensityMatrix σ)
    (hF_net : ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → ∃ σ ∈ F, traceDistance ρ σ ≤ s)
    (N : POVM (GridAlphabet M K) (Fin T → ι))
    (hN : ∀ σ ∈ F, gridFailureProb O K ε₁ σ N ≤ β) :
    ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → gridFailureProb O K ε ρ N ≤ δ := by
  intro ρ hρ
  obtain ⟨σ, hσF, hdist⟩ := hF_net ρ hρ
  have hσ := hF_dm σ hσF
  have hstab := trace_distance_stability.{0, _} hρ hσ hdist
  have hsub : gridFailSet O K ε ρ ⊆ gridFailSet O K ε₁ σ := by
    intro z hz
    rw [mem_gridFailSet] at hz ⊢
    obtain ⟨j, hj⟩ := hz
    refine ⟨j, ?_⟩
    have heff := hstab.1 (hO j)
    have htri : |gridVal K z j - expectVal (O j) ρ| ≤
        |gridVal K z j - expectVal (O j) σ| + |expectVal (O j) σ - expectVal (O j) ρ| := by
      have h := abs_add_le (gridVal K z j - expectVal (O j) σ)
        (expectVal (O j) σ - expectVal (O j) ρ)
      simpa only [sub_add_sub_cancel] using h
    rw [abs_sub_comm (expectVal (O j) σ) (expectVal (O j) ρ)] at htri
    linarith
  have hstep1 : gridFailureProb O K ε ρ N ≤
      ∑ z ∈ gridFailSet O K ε₁ σ, N.densityProb (tensorPow T ρ) z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
      N.densityProb_nonneg (isDensityMatrix_tensorPow T hρ).posSemidef z
  have hstep2 :
      (∑ z ∈ gridFailSet O K ε₁ σ, N.densityProb (tensorPow T ρ) z) -
        (∑ z ∈ gridFailSet O K ε₁ σ, N.densityProb (tensorPow T σ) z) ≤ (T : ℝ) * s :=
    (le_abs_self _).trans (hstab.2.2 T N (gridFailSet O K ε₁ σ))
  have hstep3 : ∑ z ∈ gridFailSet O K ε₁ σ, N.densityProb (tensorPow T σ) z ≤ β := hN σ hσF
  linarith

end TraceDistanceNet

/-! ### Theorem 1.2: Dimension-Free Polylogarithmic Shadow Tomography -/

section MainTheorem

/-- Theorem 1.2 (`thm:main`, "Dimension-free polylogarithmic shadow tomography"):
there exists a universal constant `C > 0` (explicitly `C = 49152`), independent of the
Hilbert-space dimension `|ι|`, such that for every finite-dimensional space `ℂ^ι`, every `M ≥ 1`,
every list of observables `O_1, …, O_M` with `0 ≼ O_j ≼ I`, and all `ε ∈ (0, 1]` and `δ ∈ (0, 1)`,
there is a collective `T`-copy shadow-tomography strategy achieving accuracy `ε` and failure
probability at most `δ` across all density matrices on `ℂ^ι` using
`T ≤ (C / ε²) L⁴ / (log L)³` copies, where `L = log(16 M / δ)`. -/
theorem dimension_free_polylog_shadow_tomography :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        {M : ℕ}, 1 ≤ M → ∀ (O : Fin M → Matrix ι ι ℂ), (∀ j, IsObservable (O j)) →
        ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        let L := Real.log (16 * (M : ℝ) / δ)
        ∃ (T : ℕ) (Z : Type) (_ : Fintype Z) (S : ShadowStrategy ι M T Z),
          1 ≤ T ∧
          S.HasGuarantee O ε δ ∧
          (T : ℝ) ≤ (C / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by
  refine ⟨49152, by norm_num, ?_⟩
  intro ι _ _ M hM O hO ε δ hε0 hε1 hδ0 hδ1 L
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL_gt_exp : Real.exp 1 < L := by
    have h16_lt : (16 : ℝ) < 16 * (M : ℝ) / δ := by
      rw [lt_div_iff₀ hδ0]
      nlinarith
    have hlog16 : Real.exp 1 < Real.log 16 := by
      have hlog := Real.log_lt_log (Real.exp_pos _) exp_exp_one_lt_sixteen
      rwa [Real.log_exp] at hlog
    exact hlog16.trans (Real.log_lt_log (by norm_num) h16_lt)
  have hLpos : 0 < L := lt_trans (Real.exp_pos 1) hL_gt_exp
  have hlogL_gt1 : 1 < Real.log L := by
    have h := Real.log_lt_log (Real.exp_pos 1) hL_gt_exp
    rwa [Real.log_exp] at h
  have hlogL_pos : 0 < Real.log L := by linarith
  by_cases hι : Nonempty ι
  · let ε₁ := ε / 2
    let β := δ / 2
    have hε1_0 : 0 < ε₁ := half_pos hε0
    have hε1_1 : ε₁ ≤ 1 := by dsimp only [ε₁]; linarith
    have hβ0 : 0 < β := half_pos hδ0
    have hβ1 : β < 1 := by dsimp only [β]; linarith
    let r := highConfRounds (β / M)
    let n := highConfBlockSize (ε₁ / 2) (β / M)
    let T := r * n
    let K := gridSize ε₁
    let Lβ := Real.log (16 * (M : ℝ) / β)
    have hTpos_nat : 1 ≤ T :=
      Nat.mul_pos (one_le_highConfRounds (div_pos hβ0 hMpos)
        ((div_lt_one hMpos).mpr (by linarith)))
        (one_le_highConfBlockSize (half_pos hε1_0) (div_pos hβ0 hMpos)
          ((div_lt_one hMpos).mpr (by linarith)))
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    let s := min (ε - ε₁) ((δ - β) / (T : ℝ))
    have hs_pos : 0 < s := lt_min (by dsimp only [ε₁]; linarith)
      (div_pos (by dsimp only [β]; linarith) hTpos)
    have hs1 : s ≤ ε - ε₁ := min_le_left _ _
    have hs2 : (T : ℝ) * s ≤ δ - β := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (ε - ε₁) ((δ - β) / (T : ℝ))) hTpos.le
      rwa [mul_div_cancel₀ _ hTpos.ne'] at h
    obtain ⟨F, hFne, hFdm, hFnet⟩ := exists_finite_traceDistance_net (ι := ι) hs_pos
    have : Nonempty {σ // σ ∈ F} := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
    obtain ⟨hT1, ⟨N, hN⟩, hTboundβ⟩ := finite_state_uniformization
      (fun x : {σ // σ ∈ F} ↦ x.1) (fun x ↦ hFdm x.1 x.2) hM O hO hε1_0 hε1_1 hβ0 hβ1
    have hlift : ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → gridFailureProb O K ε ρ N ≤ δ :=
      finite_net_lift O hO hs1 hs2 F hFdm hFnet N fun σ hσ ↦ hN ⟨σ, hσ⟩
    have hLβ_eq : Lβ = L + Real.log 2 := by
      dsimp only [Lβ, L, β]
      have hrew : 16 * (M : ℝ) / (δ / 2) = 16 * (M : ℝ) / δ * 2 := by
        field_simp [hδ0.ne']
      rw [hrew, Real.log_mul (by positivity) (by norm_num)]
    have hlog2_lt_L : Real.log 2 < L := by
      have hlog2 : Real.log 2 < 1 := by
        have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) < Real.exp 1 by
          linarith [Real.exp_one_gt_d9])
        rwa [Real.log_exp] at h
      linarith [Real.exp_one_gt_d9]
    have hL_le_Lβ : L ≤ Lβ := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    have hLβ_le_2L : Lβ ≤ 2 * L := by linarith
    have hlogL_le : Real.log L ≤ Real.log Lβ := Real.log_le_log hLpos hL_le_Lβ
    have hlogLβ_pos : 0 < Real.log Lβ := hlogL_pos.trans_le hlogL_le
    have hTfinal : (T : ℝ) ≤ (49152 / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by
      refine hTboundβ.trans ?_
      have hε_eq : 768 / ε₁ ^ 2 = 3072 / ε ^ 2 := by
        dsimp only [ε₁]
        field_simp [hε0.ne']
        ring
      rw [hε_eq]
      have hpow4 : Lβ ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by linarith) hLβ_le_2L 4
      have hpow3 : (Real.log L) ^ 3 ≤ (Real.log Lβ) ^ 3 :=
        pow_le_pow_left₀ hlogL_pos.le hlogL_le 3
      calc (3072 / ε ^ 2) * Lβ ^ 4 / (Real.log Lβ) ^ 3
          ≤ (3072 / ε ^ 2) * (2 * L) ^ 4 / (Real.log Lβ) ^ 3 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow4 (by positivity)) (pow_pos hlogLβ_pos 3).le
        _ ≤ (3072 / ε ^ 2) * (2 * L) ^ 4 / (Real.log L) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hlogL_pos 3) hpow3
        _ = (49152 / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by ring
    refine ⟨T, GridAlphabet M K, inferInstance, gridStrategy K (one_le_gridSize ε₁) N, hT1, ?_,
      hTfinal⟩
    rw [ShadowStrategy.hasGuarantee_iff]
    intro ρ hρ
    rw [gridStrategy_failureProb]
    exact hlift ρ hρ
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
    let S : ShadowStrategy ι M 1 Unit :=
      { measurement := POVM.const ()
        decoder := fun _ _ ↦ 0
        decoder_mem_Icc := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩ }
    have h1le : (1 : ℝ) ≤ (49152 / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by
      have hratio : 1 ≤ L / Real.log L := by
        rw [one_le_div hlogL_pos]
        linarith [Real.log_le_sub_one_of_pos hLpos]
      have hratio3 : 1 ≤ (L / Real.log L) ^ 3 := one_le_pow₀ hratio
      have hL3 : (Real.log L) ^ 3 ≤ L ^ 3 := by
        rw [div_pow, one_le_div (pow_pos hlogL_pos 3)] at hratio3
        exact hratio3
      have hL4 : (Real.log L) ^ 3 ≤ L ^ 4 := by
        have hL1 : 1 ≤ L := by linarith [Real.exp_one_gt_d9]
        nlinarith [pow_nonneg hLpos.le 3]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hc : (1 : ℝ) ≤ 49152 / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε0)]
        linarith
      rw [mul_div_assoc]
      exact one_le_mul_of_one_le_of_one_le hc ((one_le_div (pow_pos hlogL_pos 3)).mpr hL4)
    refine ⟨1, Unit, inferInstance, S, le_rfl, ?_, by simpa using h1le⟩
    rw [ShadowStrategy.hasGuarantee_iff]
    intro ρ hρ
    exfalso
    have htr := hρ.trace_eq_one
    have h0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [h0] at htr
    exact zero_ne_one htr

end MainTheorem

/-! ### Non-Degenerate Qubit Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The 2D qubit pure state `|0⟩⟨0|`. -/
noncomputable def qubitZeroState : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, 0]

/-- The 2D qubit pure state `|+⟩⟨+|`. -/
noncomputable def qubitPlusState : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]

/-- `|0⟩⟨0|` is a genuine density matrix on `ℂ²`. -/
theorem isDensityMatrix_qubitZeroState : IsDensityMatrix qubitZeroState := by
  refine ⟨?_, ?_⟩
  · have hfac : qubitZeroState = qubitZeroStateᴴ * qubitZeroState := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitZeroState, Matrix.mul_apply]
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self _
  · simp [qubitZeroState, Matrix.trace, Fin.sum_univ_two]

/-- `|+⟩⟨+|` is a genuine density matrix on `ℂ²`. -/
theorem isDensityMatrix_qubitPlusState : IsDensityMatrix qubitPlusState := by
  refine ⟨?_, ?_⟩
  · have hfac : qubitPlusState = qubitPlusStateᴴ * qubitPlusState := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [qubitPlusState, Matrix.mul_apply, map_ofNat] <;> norm_num
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self _
  · simp [qubitPlusState, Matrix.trace, Fin.sum_univ_two]
    norm_num

/-- Both `|0⟩⟨0|` and `|+⟩⟨+|` are genuine non-commuting observables (`0 ≼ E ≼ I`). -/
theorem qubit_observables_nonvacuous :
    IsObservable qubitZeroState ∧
    IsObservable qubitPlusState ∧
    qubitZeroState * qubitPlusState ≠ qubitPlusState * qubitZeroState := by
  have h0 : IsObservable qubitZeroState := by
    refine ⟨isDensityMatrix_qubitZeroState.posSemidef, ?_⟩
    have hfac : 1 - qubitZeroState = (1 - qubitZeroState)ᴴ * (1 - qubitZeroState) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitZeroState, Matrix.mul_apply]
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self _
  have hp : IsObservable qubitPlusState := by
    refine ⟨isDensityMatrix_qubitPlusState.posSemidef, ?_⟩
    have hfac : 1 - qubitPlusState = (1 - qubitPlusState)ᴴ * (1 - qubitPlusState) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [qubitPlusState, Matrix.mul_apply, map_ofNat] <;> norm_num
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self _
  refine ⟨h0, hp, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [qubitZeroState, qubitPlusState, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-degenerate 2-state uniform qubit ensemble witnessing joint satisfiability of all
finite-ensemble hypotheses (`FiniteEnsemble`, `IsObservable`, `IsDensityMatrix`). -/
noncomputable def qubitUniformEnsemble : FiniteEnsemble (Fin 2) (Fin 2) where
  weight _ := 1 / 2
  state i := if i = 0 then qubitZeroState else qubitPlusState
  weight_nonneg _ := by norm_num
  sum_weight := by simp
  isDensityMatrix i := by
    fin_cases i
    · simpa using isDensityMatrix_qubitZeroState
    · simpa using isDensityMatrix_qubitPlusState

/-- Non-degenerate instantiation of Theorem 1.2 (`dimension_free_polylog_shadow_tomography`)
on the 2D qubit space with the two non-commuting observables `|0⟩⟨0|` and `|+⟩⟨+|`. -/
theorem main_theorem_qubit_witness :
    ∃ (T : ℕ) (Z : Type) (_ : Fintype Z) (S : ShadowStrategy (Fin 2) 2 T Z),
      1 ≤ T ∧
      S.HasGuarantee (fun j : Fin 2 ↦ if j = 0 then qubitZeroState else qubitPlusState)
        (1 / 2) (1 / 2) := by
  obtain ⟨_, _, hmain⟩ := dimension_free_polylog_shadow_tomography.{0}
  have hobs : ∀ j : Fin 2,
      IsObservable (if j = 0 then qubitZeroState else qubitPlusState) := by
    intro j
    fin_cases j
    · simpa using qubit_observables_nonvacuous.1
    · simpa using qubit_observables_nonvacuous.2.1
  obtain ⟨T, Z, hZ, S, hT1, hG, _⟩ :=
    hmain (by decide : 1 ≤ 2) _ hobs (ε := 1 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨T, Z, hZ, S, hT1, hG⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_06345

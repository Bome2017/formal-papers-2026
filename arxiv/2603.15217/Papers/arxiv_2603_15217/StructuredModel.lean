module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.NumericalAnalysis.FiniteDifference.CompartmentalChain

import Mathlib.Topology.Compactness.Compact

/-!
# Section 3 (Part I): General Discrete Structured Population ODE Model

Formalization of the general discrete structured population ODE system from Section 3 of
Agostinelli, Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`):

1. **Vector field and compartmental-chain bridge**: defines the coupled vector field
   `structuredPopField` on `EuclideanSpace ℝ (Fin (N + 1))` with forward transition rates
   `N * kPlus n t`, backward transition rates `N * kMinus n t`, removal rates `beta n t`, and
   endpoint recruitment rates `f t` (at `0`) and `g t` (at `N`), bridges it to
   `NumericalAnalysis.chainAdvDiffOp` (`structuredPopField_eq_chainAdvDiffOp`), and establishes
   exact cancellation of internal fluxes (`sum_structuredPopField`).
2. **Global well-posedness, positivity, and mass balance**: defines the solution predicate
   `IsDiscreteStructuredSol` on `[0, T]` and proves global existence and uniqueness
   (`existsUnique_discreteStructuredSol`), componentwise nonnegativity preservation
   (`discreteStructuredSol_nonneg`), the total-mass balance ODE
   (`hasDerivAt_totalMass_discreteStructuredSol`), and closed-system mass conservation
   (`totalMass_conserved_of_closed`).

## Main declarations

* `structuredPopField`, `structuredPopField_def`, `structuredPopField_apply`,
  `structuredPopField_zero_eq`, `structuredPopField_zero`, `structuredPopField_interior`,
  `structuredPopField_last`, `structuredPopField_eq_chainAdvDiffOp`, `sum_structuredPopField`.
* `IsDiscreteStructuredSol`, `isDiscreteStructuredSol_def`, `isDiscreteStructuredSol_iff`,
  `existsUnique_discreteStructuredSol`, `discreteStructuredSol_nonneg`,
  `hasDerivAt_totalMass_discreteStructuredSol`, `totalMass_conserved_of_closed`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Section 3):
  - `\label{eq:dimensional_structured_model}` (`\label{eq:m0_ODE}`, `\label{eq:ml_ODE}`,
    `\label{eq:mlmax_ODE}`), `\label{eq:discrete ICs}`: `structuredPopField`,
    `structuredPopField_zero`, `structuredPopField_interior`, `structuredPopField_last`,
    `structuredPopField_eq_chainAdvDiffOp`, `sum_structuredPopField`, `IsDiscreteStructuredSol`,
    `existsUnique_discreteStructuredSol`, `discreteStructuredSol_nonneg`,
    `hasDerivAt_totalMass_discreteStructuredSol`, `totalMass_conserved_of_closed`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped Nat NNReal Topology

/-! ## 1. General Discrete Structured Population ODE System -/

section GeneralDiscreteModel

/-- Coupled ODE vector field on `EuclideanSpace ℝ (Fin (N + 1))` for the discrete structured
population model with forward transition rates `N * kPlus n t`, backward transition rates
`N * kMinus n t`, removal rates `beta n t`, and endpoint recruitment rates `f t` (at `0`) and
`g t` (at `N`). -/
noncomputable def structuredPopField (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun n : Fin (N + 1) ↦
    (if n.val = 0 then f t else 0) +
    (if n.val = N then g t else 0) +
    (if h0 : 0 < n.val then
      (N : ℝ) * kPlus (n.val - 1) t * u ⟨n.val - 1, by omega⟩ else 0) -
    (if n.val < N then (N : ℝ) * kPlus n.val t * u n else 0) +
    (if hN : n.val < N then
      (N : ℝ) * kMinus (n.val + 1) t * u ⟨n.val + 1, by omega⟩ else 0) -
    (if 0 < n.val then (N : ℝ) * kMinus n.val t * u n else 0) -
    beta n.val t * u n

/-- Definitional expansion of `structuredPopField`. -/
theorem structuredPopField_def (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    structuredPopField N kPlus kMinus beta f g t u =
      WithLp.toLp 2 fun n : Fin (N + 1) ↦
        (if n.val = 0 then f t else 0) +
        (if n.val = N then g t else 0) +
        (if h0 : 0 < n.val then
          (N : ℝ) * kPlus (n.val - 1) t * u ⟨n.val - 1, by omega⟩ else 0) -
        (if n.val < N then (N : ℝ) * kPlus n.val t * u n else 0) +
        (if hN : n.val < N then
          (N : ℝ) * kMinus (n.val + 1) t * u ⟨n.val + 1, by omega⟩ else 0) -
        (if 0 < n.val then (N : ℝ) * kMinus n.val t * u n else 0) -
        beta n.val t * u n := by rfl

/-- Coordinatewise evaluation of `structuredPopField`. -/
theorem structuredPopField_apply (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) (n : Fin (N + 1)) :
    structuredPopField N kPlus kMinus beta f g t u n =
      (if n.val = 0 then f t else 0) +
      (if n.val = N then g t else 0) +
      (if h0 : 0 < n.val then
        (N : ℝ) * kPlus (n.val - 1) t * u ⟨n.val - 1, by omega⟩ else 0) -
      (if n.val < N then (N : ℝ) * kPlus n.val t * u n else 0) +
      (if hN : n.val < N then
        (N : ℝ) * kMinus (n.val + 1) t * u ⟨n.val + 1, by omega⟩ else 0) -
      (if 0 < n.val then (N : ℝ) * kMinus n.val t * u n else 0) -
      beta n.val t * u n := by rfl

/-- Evaluation of `structuredPopField` on a single-class system (`N = 0`). -/
@[simp, grind =]
theorem structuredPopField_zero_eq (kPlus kMinus beta : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    structuredPopField 0 kPlus kMinus beta f g t u 0 =
      f t + g t - beta 0 t * u 0 := by
  simp [structuredPopField_apply]

/-- Evaluation of `structuredPopField` at the left boundary class `0` when `0 < N`. -/
@[simp, grind =]
theorem structuredPopField_zero {N : ℕ} (hN : 0 < N) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    structuredPopField N kPlus kMinus beta f g t u 0 =
      f t - (N : ℝ) * kPlus 0 t * u 0 + (N : ℝ) * kMinus 1 t * u ⟨1, by omega⟩ -
        beta 0 t * u 0 := by
  simp [structuredPopField_apply, hN, hN.ne]

/-- Evaluation of `structuredPopField` at an interior structure class `0 < n.val < N`. -/
@[simp, grind =]
theorem structuredPopField_interior {N : ℕ} {n : Fin (N + 1)} (h0 : 0 < n.val)
    (hN : n.val < N) (kPlus kMinus beta : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    structuredPopField N kPlus kMinus beta f g t u n =
      (N : ℝ) * (kPlus (n.val - 1) t * u ⟨n.val - 1, by omega⟩ - kPlus n.val t * u n) +
        (N : ℝ) * (kMinus (n.val + 1) t * u ⟨n.val + 1, by omega⟩ - kMinus n.val t * u n) -
        beta n.val t * u n := by
  rw [structuredPopField_apply, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left h0, ite_eq_left hN, dite_eq_left hN, ite_eq_left h0]
  ring

/-- Evaluation of `structuredPopField` at the right boundary class `Fin.last N` when `0 < N`. -/
@[simp, grind =]
theorem structuredPopField_last {N : ℕ} (hN : 0 < N) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    structuredPopField N kPlus kMinus beta f g t u (Fin.last N) =
      g t + (N : ℝ) * kPlus (N - 1) t * u ⟨N - 1, by omega⟩ -
        (N : ℝ) * kMinus N t * u (Fin.last N) - beta N t * u (Fin.last N) := by
  rw [structuredPopField_apply, ite_eq_right (by simp [hN.ne']),
    ite_eq_left (by simp), dite_eq_left (by simp [hN]), ite_eq_right (by simp),
    dite_eq_right (by simp), ite_eq_left (by simp [hN])]
  simp only [Fin.val_last]
  ring

/-- Coordinate bridge expressing `structuredPopField` in terms of
`NumericalAnalysis.chainAdvDiffOp` plus endpoint recruitment fluxes. -/
theorem structuredPopField_eq_chainAdvDiffOp (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) (n : Fin (N + 1)) :
    structuredPopField N kPlus kMinus beta f g t u n =
      NumericalAnalysis.chainAdvDiffOp N
        (fun m ↦ (N : ℝ) * kPlus m.val t)
        (fun m ↦ (N : ℝ) * kMinus m.val t)
        (fun m ↦ beta m.val t) u n +
      (if n.val = 0 then f t else 0) +
      (if n.val = N then g t else 0) := by
  rw [structuredPopField_apply, NumericalAnalysis.chainAdvDiffOp_def]
  ring

/-- Coordinate sum of `structuredPopField`, showing exact cancellation of all internal
nearest-neighbour fluxes. -/
theorem sum_structuredPopField (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (N + 1))) :
    ∑ n : Fin (N + 1), structuredPopField N kPlus kMinus beta f g t u n =
      f t + g t - ∑ n : Fin (N + 1), beta n.val t * u n := by
  simp_rw [structuredPopField_eq_chainAdvDiffOp, Finset.sum_add_distrib,
    NumericalAnalysis.sum_chainAdvDiffOp]
  have hf : (∑ n : Fin (N + 1), if n.val = 0 then f t else 0) = f t := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · simp
  have hg : (∑ n : Fin (N + 1), if n.val = N then g t else 0) = g t := by
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp
    · intro b _ hb
      have hbN : b.val ≠ N := fun h ↦ hb (Fin.ext (by simpa using h))
      simp [hbN]
    · simp
  rw [hf, hg]
  ring

/-- Solution predicate on `[0, T]` for the discrete structured population ODE initial-value
problem with transition rates `kPlus`, `kMinus`, removal rate `beta`, endpoint recruitment rates
`f`, `g`, and initial profile `U`. -/
def IsDiscreteStructuredSol (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (U : ℕ → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin (N + 1))) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    (∀ n : Fin (N + 1), u 0 n = U n.val) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt u (structuredPopField N kPlus kMinus beta f g t (u t)) t

/-- Definitional expansion of `IsDiscreteStructuredSol`. -/
theorem isDiscreteStructuredSol_def (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (U : ℕ → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin (N + 1))) :
    IsDiscreteStructuredSol N kPlus kMinus beta f g U T u =
      (ContinuousOn u (Icc 0 T) ∧
        (∀ n : Fin (N + 1), u 0 n = U n.val) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt u (structuredPopField N kPlus kMinus beta f g t (u t)) t) := by
  rfl

/-- Characterization of `IsDiscreteStructuredSol`. -/
@[simp, grind =]
theorem isDiscreteStructuredSol_iff (N : ℕ) (kPlus kMinus beta : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (U : ℕ → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin (N + 1))) :
    IsDiscreteStructuredSol N kPlus kMinus beta f g U T u ↔
      ContinuousOn u (Icc 0 T) ∧
        (∀ n : Fin (N + 1), u 0 n = U n.val) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt u (structuredPopField N kPlus kMinus beta f g t (u t)) t := by
  rfl

private lemma continuousOn_structuredPopField {N : ℕ} {T : ℝ}
    {kPlus kMinus beta : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hkPlus : ∀ n ≤ N, ContinuousOn (kPlus n) (Icc 0 T))
    (hkMinus : ∀ n ≤ N, ContinuousOn (kMinus n) (Icc 0 T))
    (hbeta : ∀ n ≤ N, ContinuousOn (beta n) (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    ContinuousOn (fun t ↦ structuredPopField N kPlus kMinus beta f g t u) (Icc 0 T) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) ↦ ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro n
  have hn_le : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
  have hf_if : ContinuousOn (fun t ↦ if n.val = 0 then f t else 0) (Icc 0 T) := by
    by_cases h : n.val = 0
    · simp only [ite_eq_left h]; exact hf
    · simp only [ite_eq_right h]; exact continuousOn_const
  have hg_if : ContinuousOn (fun t ↦ if n.val = N then g t else 0) (Icc 0 T) := by
    by_cases h : n.val = N
    · simp only [ite_eq_left h]; exact hg
    · simp only [ite_eq_right h]; exact continuousOn_const
  have hkPp : ContinuousOn (fun t ↦ if h0 : 0 < n.val then
      (N : ℝ) * kPlus (n.val - 1) t * u ⟨n.val - 1, by omega⟩ else 0) (Icc 0 T) := by
    by_cases h : 0 < n.val
    · simp only [dite_eq_left h]
      exact (continuousOn_const.mul (hkPlus _ (by omega))).mul continuousOn_const
    · simp only [dite_eq_right h]; exact continuousOn_const
  have hkPn : ContinuousOn
      (fun t ↦ if n.val < N then (N : ℝ) * kPlus n.val t * u n else 0) (Icc 0 T) := by
    by_cases h : n.val < N
    · simp only [ite_eq_left h]
      exact (continuousOn_const.mul (hkPlus _ hn_le)).mul continuousOn_const
    · simp only [ite_eq_right h]; exact continuousOn_const
  have hkMs : ContinuousOn (fun t ↦ if hN : n.val < N then
      (N : ℝ) * kMinus (n.val + 1) t * u ⟨n.val + 1, by omega⟩ else 0) (Icc 0 T) := by
    by_cases h : n.val < N
    · simp only [dite_eq_left h]
      exact (continuousOn_const.mul (hkMinus _ (by omega))).mul continuousOn_const
    · simp only [dite_eq_right h]; exact continuousOn_const
  have hkMn : ContinuousOn
      (fun t ↦ if 0 < n.val then (N : ℝ) * kMinus n.val t * u n else 0) (Icc 0 T) := by
    by_cases h : 0 < n.val
    · simp only [ite_eq_left h]
      exact (continuousOn_const.mul (hkMinus _ hn_le)).mul continuousOn_const
    · simp only [ite_eq_right h]; exact continuousOn_const
  have hb_n : ContinuousOn (fun t ↦ beta n.val t * u n) (Icc 0 T) :=
    (hbeta n.val hn_le).mul continuousOn_const
  fun_prop

private lemma exists_lipschitz_structuredPopField_pos {N : ℕ} (hN : 1 ≤ N) {T : ℝ}
    {kPlus kMinus beta : ℕ → ℝ → ℝ} (f g : ℝ → ℝ)
    (hkPlus : ∀ n ≤ N, ContinuousOn (kPlus n) (Icc 0 T))
    (hkMinus : ∀ n ≤ N, ContinuousOn (kMinus n) (Icc 0 T))
    (hbeta : ∀ n ≤ N, ContinuousOn (beta n) (Icc 0 T)) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzWith L (structuredPopField N kPlus kMinus beta f g t) := by
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ m : Fin (N + 1),
      |kPlus m.val t| ≤ M ∧ |kMinus m.val t| ≤ M ∧ |beta m.val t| ≤ M := by
    have hP : ∀ m : Fin (N + 1), ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖kPlus m.val t‖ ≤ C := fun m ↦
      isCompact_Icc.exists_bound_of_continuousOn (hkPlus m.val (Nat.lt_succ_iff.mp m.isLt))
    have hM : ∀ m : Fin (N + 1), ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖kMinus m.val t‖ ≤ C := fun m ↦
      isCompact_Icc.exists_bound_of_continuousOn (hkMinus m.val (Nat.lt_succ_iff.mp m.isLt))
    have hB : ∀ m : Fin (N + 1), ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖beta m.val t‖ ≤ C := fun m ↦
      isCompact_Icc.exists_bound_of_continuousOn (hbeta m.val (Nat.lt_succ_iff.mp m.isLt))
    choose CP hCP using hP
    choose CM hCM using hM
    choose CB hCB using hB
    let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty
      fun m : Fin (N + 1) ↦ max (CP m) (max (CM m) (CB m)))
    refine ⟨M, le_max_left _ _, fun t ht m ↦ ?_⟩
    have hm_le : max (CP m) (max (CM m) (CB m)) ≤ M :=
      (Finset.le_sup' (fun k : Fin (N + 1) ↦ max (CP k) (max (CM k) (CB k)))
        (Finset.mem_univ m)).trans (le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · exact (Real.norm_eq_abs _ ▸ hCP m t ht).trans ((le_max_left _ _).trans hm_le)
    · exact (Real.norm_eq_abs _ ▸ hCM m t ht).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans hm_le)
    · exact (Real.norm_eq_abs _ ▸ hCB m t ht).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hm_le)
  obtain ⟨M, hM0, hM⟩ := hbound
  let K : ℝ := 4 * (N : ℝ) * M + M
  have hK0 : 0 ≤ K := by positivity
  let L : ℝ≥0 := ⟨(N + 1 : ℝ) * K, by positivity⟩
  refine ⟨L, fun t ht ↦ LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ n : Fin (N + 1),
      |(structuredPopField N kPlus kMinus beta f g t y -
        structuredPopField N kPlus kMinus beta f g t z) n| ≤ K * ‖y - z‖ := by
    intro n
    have hdiff : (structuredPopField N kPlus kMinus beta f g t y -
        structuredPopField N kPlus kMinus beta f g t z) n =
        (if h0 : 0 < n.val then
          (N : ℝ) * kPlus (n.val - 1) t * (y ⟨n.val - 1, by omega⟩ - z ⟨n.val - 1, by omega⟩)
        else 0) -
        (if n.val < N then (N : ℝ) * kPlus n.val t * (y n - z n) else 0) +
        (if hN : n.val < N then
          (N : ℝ) * kMinus (n.val + 1) t * (y ⟨n.val + 1, by omega⟩ - z ⟨n.val + 1, by omega⟩)
        else 0) -
        (if 0 < n.val then (N : ℝ) * kMinus n.val t * (y n - z n) else 0) -
        beta n.val t * (y n - z n) := by
      rw [PiLp.sub_apply, structuredPopField_apply, structuredPopField_apply]
      split_ifs <;> ring
    rw [hdiff]
    have hyn : |y n - z n| ≤ ‖y - z‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) n
    have hb_n : |beta n.val t * (y n - z n)| ≤ M * ‖y - z‖ := by
      rw [abs_mul]
      exact mul_le_mul (hM t ht n).2.2 hyn (abs_nonneg _) hM0
    have hP_n : |if n.val < N then (N : ℝ) * kPlus n.val t * (y n - z n) else 0| ≤
        (N : ℝ) * M * ‖y - z‖ := by
      split_ifs
      · rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul (hM t ht n).1 hyn (abs_nonneg _) hM0)
          (Nat.cast_nonneg N)).trans_eq (mul_assoc _ _ _).symm
      · rw [abs_zero]; positivity
    have hM_n : |if 0 < n.val then (N : ℝ) * kMinus n.val t * (y n - z n) else 0| ≤
        (N : ℝ) * M * ‖y - z‖ := by
      split_ifs
      · rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul (hM t ht n).2.1 hyn (abs_nonneg _) hM0)
          (Nat.cast_nonneg N)).trans_eq (mul_assoc _ _ _).symm
      · rw [abs_zero]; positivity
    have hP_pred : |if h0 : 0 < n.val then
        (N : ℝ) * kPlus (n.val - 1) t * (y ⟨n.val - 1, by omega⟩ - z ⟨n.val - 1, by omega⟩)
        else 0| ≤ (N : ℝ) * M * ‖y - z‖ := by
      split_ifs with h0
      · let m : Fin (N + 1) := ⟨n.val - 1, by omega⟩
        have hym : |y m - z m| ≤ ‖y - z‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) m
        rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul (hM t ht m).1 hym (abs_nonneg _) hM0)
          (Nat.cast_nonneg N)).trans_eq (mul_assoc _ _ _).symm
      · rw [abs_zero]; positivity
    have hM_succ : |if hN : n.val < N then
        (N : ℝ) * kMinus (n.val + 1) t * (y ⟨n.val + 1, by omega⟩ - z ⟨n.val + 1, by omega⟩)
        else 0| ≤ (N : ℝ) * M * ‖y - z‖ := by
      split_ifs with hN
      · let m : Fin (N + 1) := ⟨n.val + 1, by omega⟩
        have hym : |y m - z m| ≤ ‖y - z‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) m
        rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul (hM t ht m).2.1 hym (abs_nonneg _) hM0)
          (Nat.cast_nonneg N)).trans_eq (mul_assoc _ _ _).symm
      · rw [abs_zero]; positivity
    have htri1 : ∀ a b c d e : ℝ, |a - b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b + c - d - e|
        _ ≤ |a - b + c - d| + |e| := abs_sub _ _
        _ ≤ (|a - b + c| + |d|) + |e| := by gcongr; exact abs_sub _ _
        _ ≤ ((|a - b| + |c|) + |d|) + |e| := by gcongr; exact abs_add_le _ _
        _ ≤ ((|a| + |b| + |c|) + |d|) + |e| := by gcongr; exact abs_sub _ _
        _ = |a| + |b| + |c| + |d| + |e| := by ring
    calc |(if h0 : 0 < n.val then
            (N : ℝ) * kPlus (n.val - 1) t * (y ⟨n.val - 1, by omega⟩ - z ⟨n.val - 1, by omega⟩)
          else 0) -
          (if n.val < N then (N : ℝ) * kPlus n.val t * (y n - z n) else 0) +
          (if hN : n.val < N then
            (N : ℝ) * kMinus (n.val + 1) t * (y ⟨n.val + 1, by omega⟩ - z ⟨n.val + 1, by omega⟩)
          else 0) -
          (if 0 < n.val then (N : ℝ) * kMinus n.val t * (y n - z n) else 0) -
          beta n.val t * (y n - z n)|
      _ ≤ _ := htri1 _ _ _ _ _
      _ ≤ (N : ℝ) * M * ‖y - z‖ + (N : ℝ) * M * ‖y - z‖ +
            (N : ℝ) * M * ‖y - z‖ + (N : ℝ) * M * ‖y - z‖ + M * ‖y - z‖ := by
          gcongr
      _ = K * ‖y - z‖ := by dsimp [K]; ring
  have h1N : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.le_add_right_of_le hN
  calc ∑ n : Fin (N + 1),
        ((structuredPopField N kPlus kMinus beta f g t y -
          structuredPopField N kPlus kMinus beta f g t z) n) ^ 2
    _ = ∑ n : Fin (N + 1),
        |(structuredPopField N kPlus kMinus beta f g t y -
          structuredPopField N kPlus kMinus beta f g t z) n| ^ 2 := by
        refine Finset.sum_congr rfl fun n _ ↦ (sq_abs _).symm
    _ ≤ ∑ _ : Fin (N + 1), (K * ‖y - z‖) ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact sq_le_sq' (by linarith [abs_nonneg ((structuredPopField N kPlus kMinus beta f g t y -
          structuredPopField N kPlus kMinus beta f g t z) n), hcoord n]) (hcoord n)
    _ = (N + 1 : ℝ) * (K * ‖y - z‖) ^ 2 := by simp
    _ ≤ (N + 1 : ℝ) ^ 2 * (K * ‖y - z‖) ^ 2 := by
        gcongr
        exact le_self_pow₀ h1N two_ne_zero
    _ = ((L : ℝ) * ‖y - z‖) ^ 2 := by
        rw [show (L : ℝ) = (N + 1 : ℝ) * K from rfl]
        ring

private lemma exists_lipschitz_structuredPopField {N : ℕ} {T : ℝ}
    {kPlus kMinus beta : ℕ → ℝ → ℝ} (f g : ℝ → ℝ)
    (hkPlus : ∀ n ≤ N, ContinuousOn (kPlus n) (Icc 0 T))
    (hkMinus : ∀ n ≤ N, ContinuousOn (kMinus n) (Icc 0 T))
    (hbeta : ∀ n ≤ N, ContinuousOn (beta n) (Icc 0 T)) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzWith L (structuredPopField N kPlus kMinus beta f g t) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hbeta 0 le_rfl)
    let L : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
    refine ⟨L, fun t ht ↦ LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply,
      structuredPopField_zero_eq, structuredPopField_zero_eq, ← sq_abs]
    refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mpr ?_
    have hy0 : |y 0 - z 0| ≤ ‖y - z‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
    rw [show (f t + g t - beta 0 t * y 0) - (f t + g t - beta 0 t * z 0) =
        -beta 0 t * (y 0 - z 0) by ring, abs_mul, abs_neg]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_right _ _))
      hy0 (abs_nonneg _) L.2
  · exact exists_lipschitz_structuredPopField_pos hN f g hkPlus hkMinus hbeta

/-- Global existence and uniqueness on `[0, T]` for the discrete structured population ODE
initial-value problem when `N ≥ 1`, `0 ≤ T`, and the rate and recruitment functions are
continuous on `[0, T]`. -/
theorem existsUnique_discreteStructuredSol (N : ℕ) (hN : 1 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    (kPlus kMinus beta : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (U : ℕ → ℝ)
    (hkPlus : ∀ n ≤ N, ContinuousOn (kPlus n) (Icc 0 T))
    (hkMinus : ∀ n ≤ N, ContinuousOn (kMinus n) (Icc 0 T))
    (hbeta : ∀ n ≤ N, ContinuousOn (beta n) (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin (N + 1)),
      IsDiscreteStructuredSol N kPlus kMinus beta f g U T u ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin (N + 1)),
        IsDiscreteStructuredSol N kPlus kMinus beta f g U T v → EqOn v u (Icc 0 T) := by
  obtain ⟨L, hv_lip⟩ := exists_lipschitz_structuredPopField_pos hN f g hkPlus hkMinus hbeta
  let u₀ : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 fun n : Fin (N + 1) ↦ U n.val
  obtain ⟨u, hu_cont, hu_0, _, hu_dIoo, -, hu_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hT
      (continuousOn_structuredPopField hkPlus hkMinus hbeta hf hg) hv_lip u₀
  have hu_init : ∀ n : Fin (N + 1), u 0 n = U n.val := fun n ↦ by
    rw [hu_0]
  refine ⟨u, ⟨hu_cont, hu_init, hu_dIoo⟩, fun v hv ↦ ?_⟩
  have hv_0 : v 0 = u₀ := by ext n; exact hv.2.1 n
  exact hu_uniq v hv.1 hv_0 hv.2.2

/-- Componentwise nonnegativity preservation for solutions to the discrete structured population
ODE system when the initial profile, transition rates, and endpoint recruitment rates are
nonnegative. -/
theorem discreteStructuredSol_nonneg (N : ℕ) {T : ℝ}
    (kPlus kMinus beta : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (U : ℕ → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    (hu : IsDiscreteStructuredSol N kPlus kMinus beta f g U T u)
    (hkPlus_cont : ∀ n ≤ N, ContinuousOn (kPlus n) (Icc 0 T))
    (hkMinus_cont : ∀ n ≤ N, ContinuousOn (kMinus n) (Icc 0 T))
    (hbeta_cont : ∀ n ≤ N, ContinuousOn (beta n) (Icc 0 T))
    (hU : ∀ n ≤ N, 0 ≤ U n)
    (hkPlus : ∀ t ∈ Ioo 0 T, ∀ n ≤ N, 0 ≤ kPlus n t)
    (hkMinus : ∀ t ∈ Ioo 0 T, ∀ n ≤ N, 0 ≤ kMinus n t)
    (hf : ∀ t ∈ Ioo 0 T, 0 ≤ f t)
    (hg : ∀ t ∈ Ioo 0 T, 0 ≤ g t) :
    ∀ t ∈ Icc 0 T, ∀ n : Fin (N + 1), 0 ≤ u t n := by
  intro t ht
  obtain ⟨L, hv_lip⟩ :=
    exists_lipschitz_structuredPopField f g hkPlus_cont hkMinus_cont hbeta_cont
  have hu0 : u 0 ∈ ODE.nonnegOrthant (Fin (N + 1)) := by
    rw [ODE.mem_nonnegOrthant_iff]
    intro n
    rw [hu.2.1 n]
    exact hU n.val (Nat.lt_succ_iff.mp n.isLt)
  have hv_inward : ∀ s ∈ Ioo 0 T, ∀ y ∈ ODE.nonnegOrthant (Fin (N + 1)), ∀ n : Fin (N + 1),
      y n = 0 → 0 ≤ structuredPopField N kPlus kMinus beta f g s y n := by
    intro s hs y hy n hyn
    rw [ODE.mem_nonnegOrthant_iff] at hy
    rw [structuredPopField_apply, hyn]
    have t1 : 0 ≤ if n.val = 0 then f s else 0 := by
      split_ifs
      · exact hf s hs
      · exact le_rfl
    have t2 : 0 ≤ if n.val = N then g s else 0 := by
      split_ifs
      · exact hg s hs
      · exact le_rfl
    have t3 : 0 ≤ if h0 : 0 < n.val then
        (N : ℝ) * kPlus (n.val - 1) s * y ⟨n.val - 1, by omega⟩ else 0 := by
      split_ifs with h0
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (hkPlus s hs (n.val - 1) (by omega)))
          (hy _)
      · exact le_rfl
    have t4 : (if n.val < N then (N : ℝ) * kPlus n.val s * (0 : ℝ) else 0) = 0 := by
      split_ifs <;> simp
    have t5 : 0 ≤ if hN : n.val < N then
        (N : ℝ) * kMinus (n.val + 1) s * y ⟨n.val + 1, by omega⟩ else 0 := by
      split_ifs with hN
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (hkMinus s hs (n.val + 1) (by omega)))
          (hy _)
      · exact le_rfl
    have t6 : (if 0 < n.val then (N : ℝ) * kMinus n.val s * (0 : ℝ) else 0) = 0 := by
      split_ifs <;> simp
    linarith
  exact ODE.mem_nonnegOrthant_of_inward hu.1 hu.2.2 hu0
    (fun s hs y z ↦ (hv_lip s (Ioo_subset_Icc_self hs)).norm_sub_le y z)
    hv_inward t ht

/-- Derivative of the total population mass `∑ n, u t n` along any solution `u` on `(0, T)`. -/
theorem hasDerivAt_totalMass_discreteStructuredSol {N : ℕ}
    {kPlus kMinus beta : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {U : ℕ → ℝ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    (hu : IsDiscreteStructuredSol N kPlus kMinus beta f g U T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ∑ n : Fin (N + 1), u s n)
      (f t + g t - ∑ n : Fin (N + 1), beta n.val t * u t n) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ n : Fin (N + 1), u s n)
      (∑ n : Fin (N + 1), structuredPopField N kPlus kMinus beta f g t (u t) n) t :=
    HasDerivAt.fun_sum fun n _ ↦ by
      change HasDerivAt (EuclideanSpace.proj n ∘ u)
        (EuclideanSpace.proj n (structuredPopField N kPlus kMinus beta f g t (u t))) t
      exact (EuclideanSpace.proj n).hasFDerivAt.comp_hasDerivAt t (hu.2.2 t ht)
  rwa [sum_structuredPopField] at hsum

/-- Conservation of total population mass on `[0, T]` when endpoint recruitment rates and
removal rates vanish (`f = 0`, `g = 0`, `beta = 0`). -/
theorem totalMass_conserved_of_closed {N : ℕ}
    {kPlus kMinus beta : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {U : ℕ → ℝ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    (hu : IsDiscreteStructuredSol N kPlus kMinus beta f g U T u)
    (hf : ∀ t ∈ Ioo 0 T, f t = 0) (hg : ∀ t ∈ Ioo 0 T, g t = 0)
    (hbeta : ∀ t ∈ Ioo 0 T, ∀ n ≤ N, beta n t = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ n : Fin (N + 1), u t n = ∑ n : Fin (N + 1), U n.val := by
  have hcons : ∑ n : Fin (N + 1), u t n = ∑ n : Fin (N + 1), u 0 n := by
    refine ODE.sum_eq_const_of_sum_deriv_eq_zero hu.1 hu.2.2 (fun s hs ↦ ?_) t ht
    rw [sum_structuredPopField, hf s hs, hg s hs]
    have hzero : ∑ n : Fin (N + 1), beta n.val s * u s n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        rw [hbeta s hs n.val (Nat.lt_succ_iff.mp n.isLt), zero_mul]
    rw [hzero, add_zero, sub_zero]
  refine hcons.trans (Finset.sum_congr rfl fun n _ ↦ hu.2.1 n)

end GeneralDiscreteModel

end Papers.arxiv_2603_15217

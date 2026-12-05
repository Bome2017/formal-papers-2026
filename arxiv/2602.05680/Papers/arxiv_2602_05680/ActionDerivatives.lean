module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.PeriodicOrbits

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Family Derivatives, Action Derivatives, and PDE Parameter Derivatives (Appendix A)

Formalizes mixed `(k, z)` partial derivatives `familyMixedDeriv` for smooth families of
`2π`-periodic functions, the explicit first, second, and third `k`-derivatives of
`periodicAction` (`actionDeriv1`, `actionDeriv2`, `actionDeriv3`, equations `(A-2)`–`(A-4)` and
`(C-2)` of arXiv:2602.05680) with their `HasDerivAt` chain on `C⁶` families, and the `k`-parameter
derivatives of the rescaled fourth-order ODE (`pdeParamDeriv1`–`pdeParamDeriv4`, `xi3Forcing`,
`xi3DerivResidual`) linking `O(ε²)`/`O(ε³)` Fredholm solvability to `A_k` and `A_{kk}`. All
results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 0. Mixed Partial Derivatives on Smooth Families -/

section FamilyMixedDerivatives

/-- Mixed partial derivative `∂_z^m ∂_k^n û(k, z)` of a family `û : ℝ → ℝ → ℝ`. -/
noncomputable def familyMixedDeriv (û : ℝ → ℝ → ℝ) (n m : ℕ) (k z : ℝ) : ℝ :=
  iteratedDeriv m (fun z' ↦ partialFst^[n] (Function.uncurry û) (k, z')) z

theorem familyMixedDeriv_def (û : ℝ → ℝ → ℝ) (n m : ℕ) :
    familyMixedDeriv û n m = fun k z ↦
      iteratedDeriv m (fun z' ↦ partialFst^[n] (Function.uncurry û) (k, z')) z := by rfl

@[simp] theorem familyMixedDeriv_apply (û : ℝ → ℝ → ℝ) (n m : ℕ) (k z : ℝ) :
    familyMixedDeriv û n m k z =
      iteratedDeriv m (fun z' ↦ partialFst^[n] (Function.uncurry û) (k, z')) z := by rfl

theorem familyMixedDeriv_zero_fst (û : ℝ → ℝ → ℝ) (m : ℕ) (k z : ℝ) :
    familyMixedDeriv û 0 m k z = iteratedDeriv m (û k) z := by
  simp

theorem familyMixedDeriv_zero_snd (û : ℝ → ℝ → ℝ) (n : ℕ) (k z : ℝ) :
    familyMixedDeriv û n 0 k z = partialFst^[n] (Function.uncurry û) (k, z) := by
  simp

theorem familyMixedDeriv_one_zero (û : ℝ → ℝ → ℝ) (k z : ℝ) :
    familyMixedDeriv û 1 0 k z = partialFst (Function.uncurry û) (k, z) := by
  simp

theorem familyMixedDeriv_zero_one (û : ℝ → ℝ → ℝ) (k z : ℝ) :
    familyMixedDeriv û 0 1 k z = deriv (û k) z := by
  simp [iteratedDeriv_one]

theorem familyMixedDeriv_succ_snd (û : ℝ → ℝ → ℝ) (n m : ℕ) (k z : ℝ) :
    familyMixedDeriv û n (m + 1) k z = deriv (familyMixedDeriv û n m k) z := by
  simp only [familyMixedDeriv_def]
  rw [iteratedDeriv_succ]

theorem familyMixedDeriv_eq_partialSnd_partialFst (û : ℝ → ℝ → ℝ) (n m : ℕ) (k z : ℝ) :
    familyMixedDeriv û n m k z =
      partialSnd^[m] (partialFst^[n] (Function.uncurry û)) (k, z) := by
  have h := partialSnd_iterate_uncurry
    (fun k' z' ↦ partialFst^[n] (Function.uncurry û) (k', z')) m k z
  exact h.symm

private lemma familyMixedDeriv_deriv_iteratedDeriv {n m r : ℕ} (û : ℝ → ℝ → ℝ) (k z : ℝ) :
    iteratedDeriv r (familyMixedDeriv û n m k) z = familyMixedDeriv û n (m + r) k z := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ',
      show deriv (familyMixedDeriv û n m k) = familyMixedDeriv û n (m + 1) k from
        funext fun w ↦ (familyMixedDeriv_succ_snd û n m k w).symm,
      ih, show m + 1 + r = m + (r + 1) by omega]

theorem contDiffOn_familyMixedDeriv {N r n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hord : r + n + m ≤ N) :
    ContDiffOn ℝ r (fun p : ℝ × ℝ ↦ familyMixedDeriv û n m p.1 p.2) (I ×ˢ Set.univ) := by
  have hΩ : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have h1 : ContDiffOn ℝ (r + m : ℕ) (partialFst^[n] (Function.uncurry û)) (I ×ˢ Set.univ) :=
    contDiffOn_partialFst_iterate (n := r + m) (m := N) n hΩ hu (by omega)
  have h2 : ContDiffOn ℝ r (partialSnd^[m] (partialFst^[n] (Function.uncurry û)))
      (I ×ˢ Set.univ) :=
    contDiffOn_partialSnd_iterate (n := r) (m := r + m) m hΩ h1 (by omega)
  exact h2.congr fun p _ ↦ familyMixedDeriv_eq_partialSnd_partialFst û n m p.1 p.2

theorem contDiff_familyMixedDeriv_slice {N n m : ℕ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ}
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    {r : ℕ} (hord : r + n + m ≤ N) :
    ContDiff ℝ r (familyMixedDeriv û n m k) :=
  contDiff_slice_fst hk (contDiffOn_familyMixedDeriv hI hu hord)

theorem hasDerivAt_familyMixedDeriv_fst {N n m : ℕ} {I : Set ℝ} (hI : IsOpen I) {k z : ℝ}
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hord : n + m + 1 ≤ N) :
    HasDerivAt (fun k' ↦ familyMixedDeriv û n m k' z)
      (familyMixedDeriv û (n + 1) m k z) k := by
  have hΩ : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have hcd := contDiffOn_familyMixedDeriv (r := 1) (n := n) (m := m) hI hu (by omega)
  have hd := (contDiffOn_differentiableAt_fst hcd hΩ le_rfl (p := (k, z))
    ⟨hk, Set.mem_univ z⟩).hasDerivAt
  refine hd.congr_deriv ?_
  have hfn : (fun p : ℝ × ℝ ↦ familyMixedDeriv û n m p.1 p.2) =
      partialSnd^[m] (partialFst^[n] (Function.uncurry û)) :=
    funext fun p ↦ familyMixedDeriv_eq_partialSnd_partialFst û n m p.1 p.2
  have hpn : ContDiffOn ℝ (m + 1 : ℕ) (partialFst^[n] (Function.uncurry û)) (I ×ˢ Set.univ) :=
    contDiffOn_partialFst_iterate (n := m + 1) (m := N) n hΩ hu (by omega)
  change partialFst (fun p : ℝ × ℝ ↦ familyMixedDeriv û n m p.1 p.2) (k, z) = _
  rw [hfn, partialFst_partialSnd_iterate_eq hI m hpn hk (z := z)]
  simp only [familyMixedDeriv_def, Function.iterate_succ_apply']

theorem hasDerivAt_familyMixedDeriv_snd {N n m : ℕ} {I : Set ℝ} (hI : IsOpen I) {k z : ℝ}
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hord : n + m + 1 ≤ N) :
    HasDerivAt (familyMixedDeriv û n m k) (familyMixedDeriv û n (m + 1) k z) z := by
  have hcd := contDiff_familyMixedDeriv_slice (n := n) (m := m) hI hk hu (r := 1) (by omega)
  rw [familyMixedDeriv_succ_snd]
  exact (hcd.differentiable one_ne_zero z).hasDerivAt

theorem familyMixedDeriv_periodic {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {û : ℝ → ℝ → ℝ}
    (hper : ∀ k' ∈ I, Function.Periodic (û k') T) (n m : ℕ) {k : ℝ} (hk : k ∈ I) :
    Function.Periodic (familyMixedDeriv û n m k) T :=
  periodic_iteratedDeriv (partialFst_iterate_periodic_of_periodic hI hper n hk) m

/-- Packages `z ↦ familyMixedDeriv û n 0 k z` as a `SmoothPeriodic` element. -/
noncomputable def smoothPeriodicParamIter {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (n : ℕ) : SmoothPeriodic :=
  ⟨familyMixedDeriv û n 0 k, mem_smoothPeriodic.mpr
    ⟨contDiff_infty.2 fun r ↦
        contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp)) (r := r) le_rfl,
      familyMixedDeriv_periodic hI hper n 0 hk⟩⟩

@[simp] theorem smoothPeriodicParamIter_apply {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (n : ℕ) (z : ℝ) :
    (smoothPeriodicParamIter hI hk hu hper n).1 z = familyMixedDeriv û n 0 k z := by rfl

theorem periodicIteratedDerivOp_smoothPeriodicParamIter {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (n m : ℕ) (z : ℝ) :
    (periodicIteratedDerivOp m (smoothPeriodicParamIter hI hk hu hper n)).1 z =
      familyMixedDeriv û n m k z := by
  rw [periodicIteratedDerivOp_apply]
  change iteratedDeriv m (familyMixedDeriv û n 0 k) z = _
  simp only [familyMixedDeriv_def, iteratedDeriv_zero]

theorem smoothPeriodicParamIter_zero {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) :
    smoothPeriodicParamIter hI hk hu hper 0 = smoothPeriodicSlice hk hu hper := by
  ext z; simp

theorem smoothPeriodicParamIter_one {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) :
    smoothPeriodicParamIter hI hk hu hper 1 = smoothPeriodicParamDeriv hI hk hu hper := by
  ext z; simp

end FamilyMixedDerivatives

/-! ### 1. Appendix A: Higher `k`-Derivatives of the Action (`(A-2)`–`(A-4)`) -/

section AppendixAActionDerivatives

/-- First `k`-derivative of the periodic action (`(A-2)`). -/
noncomputable def actionDeriv1 (σ k : ℝ) (û : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (σ * familyMixedDeriv û 0 1 k z ^ 2 +
      2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z -
      6 * k ^ 2 * familyMixedDeriv û 0 2 k z ^ 2 -
      4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z)

theorem actionDeriv1_def (σ k : ℝ) (û : ℝ → ℝ → ℝ) :
    actionDeriv1 σ k û = (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (σ * familyMixedDeriv û 0 1 k z ^ 2 +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z -
        6 * k ^ 2 * familyMixedDeriv û 0 2 k z ^ 2 -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z) := by rfl

@[simp] theorem actionDeriv1_apply (σ k : ℝ) (û : ℝ → ℝ → ℝ) :
    actionDeriv1 σ k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (σ * familyMixedDeriv û 0 1 k z ^ 2 +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z -
        6 * k ^ 2 * familyMixedDeriv û 0 2 k z ^ 2 -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z) := by
  rw [actionDeriv1_def, one_div, mul_inv_rev]

/-- Second `k`-derivative of the periodic action (`(A-3)`). -/
noncomputable def actionDeriv2 (σ k : ℝ) (û : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (4 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z +
      2 * σ * k * familyMixedDeriv û 1 1 k z ^ 2 +
      2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z -
      12 * k * familyMixedDeriv û 0 2 k z ^ 2 -
      24 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
      4 * k ^ 3 * familyMixedDeriv û 1 2 k z ^ 2 -
      4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z)

theorem actionDeriv2_def (σ k : ℝ) (û : ℝ → ℝ → ℝ) :
    actionDeriv2 σ k û = (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (4 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z +
        2 * σ * k * familyMixedDeriv û 1 1 k z ^ 2 +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z -
        12 * k * familyMixedDeriv û 0 2 k z ^ 2 -
        24 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
        4 * k ^ 3 * familyMixedDeriv û 1 2 k z ^ 2 -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z) := by rfl

@[simp] theorem actionDeriv2_apply (σ k : ℝ) (û : ℝ → ℝ → ℝ) :
    actionDeriv2 σ k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (4 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z +
        2 * σ * k * familyMixedDeriv û 1 1 k z ^ 2 +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z -
        12 * k * familyMixedDeriv û 0 2 k z ^ 2 -
        24 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
        4 * k ^ 3 * familyMixedDeriv û 1 2 k z ^ 2 -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z) := by
  rw [actionDeriv2_def, one_div, mul_inv_rev]

/-- Third `k`-derivative of the periodic action (`(A-4)` / `(C-2)`). -/
noncomputable def actionDeriv3 (σ k : ℝ) (û : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (6 * σ * familyMixedDeriv û 1 1 k z ^ 2 +
      6 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z +
      6 * σ * k * familyMixedDeriv û 1 1 k z * familyMixedDeriv û 2 1 k z +
      2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 3 1 k z -
      12 * familyMixedDeriv û 0 2 k z ^ 2 -
      72 * k * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
      36 * k ^ 2 * familyMixedDeriv û 1 2 k z ^ 2 -
      36 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z -
      12 * k ^ 3 * familyMixedDeriv û 2 2 k z * familyMixedDeriv û 1 2 k z -
      4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 3 2 k z)

theorem actionDeriv3_def (σ k : ℝ) (û : ℝ → ℝ → ℝ) :
    actionDeriv3 σ k û = (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (6 * σ * familyMixedDeriv û 1 1 k z ^ 2 +
        6 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z +
        6 * σ * k * familyMixedDeriv û 1 1 k z * familyMixedDeriv û 2 1 k z +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 3 1 k z -
        12 * familyMixedDeriv û 0 2 k z ^ 2 -
        72 * k * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
        36 * k ^ 2 * familyMixedDeriv û 1 2 k z ^ 2 -
        36 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z -
        12 * k ^ 3 * familyMixedDeriv û 2 2 k z * familyMixedDeriv û 1 2 k z -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 3 2 k z) := by rfl

@[simp] theorem actionDeriv3_apply (σ k : ℝ) (û : ℝ → ℝ → ℝ) :
    actionDeriv3 σ k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (6 * σ * familyMixedDeriv û 1 1 k z ^ 2 +
        6 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z +
        6 * σ * k * familyMixedDeriv û 1 1 k z * familyMixedDeriv û 2 1 k z +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 3 1 k z -
        12 * familyMixedDeriv û 0 2 k z ^ 2 -
        72 * k * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
        36 * k ^ 2 * familyMixedDeriv û 1 2 k z ^ 2 -
        36 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z -
        12 * k ^ 3 * familyMixedDeriv û 2 2 k z * familyMixedDeriv û 1 2 k z -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 3 2 k z) := by
  rw [actionDeriv3_def, one_div, mul_inv_rev]

private lemma intervalIntegrable_mixed_prod {N n₁ m₁ n₂ m₂ : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (h1 : n₁ + m₁ ≤ N) (h2 : n₂ + m₂ ≤ N) :
    IntervalIntegrable (fun z ↦ familyMixedDeriv û n₁ m₁ k z * familyMixedDeriv û n₂ m₂ k z)
      volume 0 (2 * Real.pi) :=
  ((contDiff_familyMixedDeriv_slice hI hk hu (r := 0) (by omega)).continuous.mul
    (contDiff_familyMixedDeriv_slice hI hk hu (r := 0) (by omega)).continuous
    ).intervalIntegrable _ _

/-- Inner-product representation of `actionDeriv1` (`(A-2)`). -/
theorem actionDeriv1_eq_periodicInnerProd {N : ℕ} {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hN : 3 ≤ N) :
    actionDeriv1 σ k û =
      σ * periodicInnerProd (familyMixedDeriv û 0 1 k) (familyMixedDeriv û 0 1 k) +
      2 * σ * k * periodicInnerProd (familyMixedDeriv û 0 1 k) (familyMixedDeriv û 1 1 k) -
      6 * k ^ 2 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 0 2 k) -
      4 * k ^ 3 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 1 2 k) := by
  have i1 := (intervalIntegrable_mixed_prod hI hk hu (n₁ := 0) (m₁ := 1) (n₂ := 0) (m₂ := 1)
    (by omega) (by omega)).const_mul σ
  have i2 := (intervalIntegrable_mixed_prod hI hk hu (n₁ := 0) (m₁ := 1) (n₂ := 1) (m₂ := 1)
    (by omega) (by omega)).const_mul (2 * σ * k)
  have i3 := (intervalIntegrable_mixed_prod hI hk hu (n₁ := 0) (m₁ := 2) (n₂ := 0) (m₂ := 2)
    (by omega) (by omega)).const_mul (6 * k ^ 2)
  have i4 := (intervalIntegrable_mixed_prod hI hk hu (n₁ := 0) (m₁ := 2) (n₂ := 1) (m₂ := 2)
    (by omega) (by omega)).const_mul (4 * k ^ 3)
  simp only [actionDeriv1_apply, periodicInnerProd_apply]
  have heq : (fun z ↦ σ * familyMixedDeriv û 0 1 k z ^ 2 +
      2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z -
      6 * k ^ 2 * familyMixedDeriv û 0 2 k z ^ 2 -
      4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z) =
      fun z ↦ (σ * (familyMixedDeriv û 0 1 k z * familyMixedDeriv û 0 1 k z) +
        2 * σ * k * (familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z) -
        6 * k ^ 2 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 0 2 k z)) -
        4 * k ^ 3 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z) :=
    funext fun z ↦ by ring
  rw [heq, intervalIntegral.integral_sub ((i1.add i2).sub i3) i4,
    intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Inner-product representation of `actionDeriv2` (`(A-3)`). -/
theorem actionDeriv2_eq_periodicInnerProd {N : ℕ} {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hN : 4 ≤ N) :
    actionDeriv2 σ k û =
      4 * σ * periodicInnerProd (familyMixedDeriv û 0 1 k) (familyMixedDeriv û 1 1 k) +
      2 * σ * k * periodicInnerProd (familyMixedDeriv û 1 1 k) (familyMixedDeriv û 1 1 k) +
      2 * σ * k * periodicInnerProd (familyMixedDeriv û 0 1 k) (familyMixedDeriv û 2 1 k) -
      12 * k * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 0 2 k) -
      24 * k ^ 2 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 1 2 k) -
      4 * k ^ 3 * periodicInnerProd (familyMixedDeriv û 1 2 k) (familyMixedDeriv û 1 2 k) -
      4 * k ^ 3 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 2 2 k) := by
  let ii (n₁ m₁ n₂ m₂ : ℕ) (h1 : n₁ + m₁ ≤ N) (h2 : n₂ + m₂ ≤ N) (c : ℝ) :
      IntervalIntegrable (fun z ↦ c * (familyMixedDeriv û n₁ m₁ k z *
        familyMixedDeriv û n₂ m₂ k z)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_mixed_prod hI hk hu h1 h2).const_mul c
  have i1 := ii 0 1 1 1 (by omega) (by omega) (4 * σ)
  have i2 := ii 1 1 1 1 (by omega) (by omega) (2 * σ * k)
  have i3 := ii 0 1 2 1 (by omega) (by omega) (2 * σ * k)
  have i4 := ii 0 2 0 2 (by omega) (by omega) (12 * k)
  have i5 := ii 0 2 1 2 (by omega) (by omega) (24 * k ^ 2)
  have i6 := ii 1 2 1 2 (by omega) (by omega) (4 * k ^ 3)
  have i7 := ii 0 2 2 2 (by omega) (by omega) (4 * k ^ 3)
  simp only [actionDeriv2_apply, periodicInnerProd_apply]
  have heq : (fun z ↦ 4 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z +
      2 * σ * k * familyMixedDeriv û 1 1 k z ^ 2 +
      2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z -
      12 * k * familyMixedDeriv û 0 2 k z ^ 2 -
      24 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
      4 * k ^ 3 * familyMixedDeriv û 1 2 k z ^ 2 -
      4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z) =
      fun z ↦ (((((4 * σ * (familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z) +
        2 * σ * k * (familyMixedDeriv û 1 1 k z * familyMixedDeriv û 1 1 k z)) +
        2 * σ * k * (familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z)) -
        12 * k * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 0 2 k z)) -
        24 * k ^ 2 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z)) -
        4 * k ^ 3 * (familyMixedDeriv û 1 2 k z * familyMixedDeriv û 1 2 k z)) -
        4 * k ^ 3 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z) :=
    funext fun z ↦ by ring
  rw [heq, intervalIntegral.integral_sub (((((i1.add i2).add i3).sub i4).sub i5).sub i6) i7,
    intervalIntegral.integral_sub ((((i1.add i2).add i3).sub i4).sub i5) i6,
    intervalIntegral.integral_sub (((i1.add i2).add i3).sub i4) i5,
    intervalIntegral.integral_sub ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  simp_rw [intervalIntegral.integral_const_mul]; ring

/-- Inner-product representation of `actionDeriv3` (`(C-2)`). -/
theorem actionDeriv3_eq_periodicInnerProd {N : ℕ} {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hN : 5 ≤ N) :
    actionDeriv3 σ k û =
      6 * σ * periodicInnerProd (familyMixedDeriv û 1 1 k) (familyMixedDeriv û 1 1 k) +
      6 * σ * periodicInnerProd (familyMixedDeriv û 0 1 k) (familyMixedDeriv û 2 1 k) +
      6 * σ * k * periodicInnerProd (familyMixedDeriv û 1 1 k) (familyMixedDeriv û 2 1 k) +
      2 * σ * k * periodicInnerProd (familyMixedDeriv û 0 1 k) (familyMixedDeriv û 3 1 k) -
      12 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 0 2 k) -
      72 * k * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 1 2 k) -
      36 * k ^ 2 * periodicInnerProd (familyMixedDeriv û 1 2 k) (familyMixedDeriv û 1 2 k) -
      36 * k ^ 2 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 2 2 k) -
      12 * k ^ 3 * periodicInnerProd (familyMixedDeriv û 2 2 k) (familyMixedDeriv û 1 2 k) -
      4 * k ^ 3 * periodicInnerProd (familyMixedDeriv û 0 2 k) (familyMixedDeriv û 3 2 k) := by
  let ii (n₁ m₁ n₂ m₂ : ℕ) (h1 : n₁ + m₁ ≤ N) (h2 : n₂ + m₂ ≤ N) (c : ℝ) :
      IntervalIntegrable (fun z ↦ c * (familyMixedDeriv û n₁ m₁ k z *
        familyMixedDeriv û n₂ m₂ k z)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_mixed_prod hI hk hu h1 h2).const_mul c
  have i1 := ii 1 1 1 1 (by omega) (by omega) (6 * σ)
  have i2 := ii 0 1 2 1 (by omega) (by omega) (6 * σ)
  have i3 := ii 1 1 2 1 (by omega) (by omega) (6 * σ * k)
  have i4 := ii 0 1 3 1 (by omega) (by omega) (2 * σ * k)
  have i5 := ii 0 2 0 2 (by omega) (by omega) (12 : ℝ)
  have i6 := ii 0 2 1 2 (by omega) (by omega) (72 * k)
  have i7 := ii 1 2 1 2 (by omega) (by omega) (36 * k ^ 2)
  have i8 := ii 0 2 2 2 (by omega) (by omega) (36 * k ^ 2)
  have i9 := ii 2 2 1 2 (by omega) (by omega) (12 * k ^ 3)
  have i10 := ii 0 2 3 2 (by omega) (by omega) (4 * k ^ 3)
  simp only [actionDeriv3_apply, periodicInnerProd_apply]
  have heq : (fun z ↦ 6 * σ * familyMixedDeriv û 1 1 k z ^ 2 +
      6 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z +
      6 * σ * k * familyMixedDeriv û 1 1 k z * familyMixedDeriv û 2 1 k z +
      2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 3 1 k z -
      12 * familyMixedDeriv û 0 2 k z ^ 2 -
      72 * k * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
      36 * k ^ 2 * familyMixedDeriv û 1 2 k z ^ 2 -
      36 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z -
      12 * k ^ 3 * familyMixedDeriv û 2 2 k z * familyMixedDeriv û 1 2 k z -
      4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 3 2 k z) =
      fun z ↦ ((((((((6 * σ * (familyMixedDeriv û 1 1 k z * familyMixedDeriv û 1 1 k z) +
        6 * σ * (familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z)) +
        6 * σ * k * (familyMixedDeriv û 1 1 k z * familyMixedDeriv û 2 1 k z)) +
        2 * σ * k * (familyMixedDeriv û 0 1 k z * familyMixedDeriv û 3 1 k z)) -
        12 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 0 2 k z)) -
        72 * k * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z)) -
        36 * k ^ 2 * (familyMixedDeriv û 1 2 k z * familyMixedDeriv û 1 2 k z)) -
        36 * k ^ 2 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z)) -
        12 * k ^ 3 * (familyMixedDeriv û 2 2 k z * familyMixedDeriv û 1 2 k z)) -
        4 * k ^ 3 * (familyMixedDeriv û 0 2 k z * familyMixedDeriv û 3 2 k z) :=
    funext fun z ↦ by ring
  rw [heq,
    intervalIntegral.integral_sub
      ((((((((i1.add i2).add i3).add i4).sub i5).sub i6).sub i7).sub i8).sub i9) i10,
    intervalIntegral.integral_sub
      (((((((i1.add i2).add i3).add i4).sub i5).sub i6).sub i7).sub i8) i9,
    intervalIntegral.integral_sub
      ((((((i1.add i2).add i3).add i4).sub i5).sub i6).sub i7) i8,
    intervalIntegral.integral_sub (((((i1.add i2).add i3).add i4).sub i5).sub i6) i7,
    intervalIntegral.integral_sub ((((i1.add i2).add i3).add i4).sub i5) i6,
    intervalIntegral.integral_sub (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  simp_rw [intervalIntegral.integral_const_mul]; ring

/-- Differentiating `periodicAction` with respect to `k` yields `actionDeriv1`. -/
theorem hasDerivAt_periodicAction_eq_actionDeriv1 {N : ℕ} {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hN : 3 ≤ N) :
    HasDerivAt (fun k' ↦ periodicAction σ k' (û k')) (actionDeriv1 σ k û) k := by
  let G : ℝ × ℝ → ℝ := fun p ↦ σ * p.1 * familyMixedDeriv û 0 1 p.1 p.2 ^ 2 -
    2 * p.1 ^ 3 * familyMixedDeriv û 0 2 p.1 p.2 ^ 2
  have h01 := contDiffOn_familyMixedDeriv (r := 1) (n := 0) (m := 1) hI hu (by omega)
  have h02 := contDiffOn_familyMixedDeriv (r := 1) (n := 0) (m := 2) hI hu (by omega)
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    (((contDiffOn_const.mul contDiffOn_fst).mul (h01.pow 2)).sub
      ((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul (h02.pow 2)))
  have hGeq : (fun k' ↦ periodicAction σ k' (û k')) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) :=
    funext fun k' ↦ by
      rw [periodicAction_def]
      exact congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ by
        simp [G])
  rw [hGeq]
  refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  rw [actionDeriv1_def]
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
  have d01 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 0) (m := 1) (by omega) (z := z)
  have d02 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 0) (m := 2) (by omega) (z := z)
  have hd : HasDerivAt (fun x ↦ G (x, z))
      (σ * familyMixedDeriv û 0 1 k z ^ 2 +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z -
        6 * k ^ 2 * familyMixedDeriv û 0 2 k z ^ 2 -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z) k := by
    have h1 := ((hasDerivAt_id k).const_mul σ).fun_mul (d01.fun_pow 2)
    have h2 := (((hasDerivAt_id k).fun_pow 3).const_mul (2 : ℝ)).fun_mul (d02.fun_pow 2)
    refine (h1.fun_sub h2).congr_deriv ?_; simp only [id_eq]; ring
  change _ = partialFst G (k, z)
  rw [partialFst_def G (k, z), hd.deriv]

/-- Differentiating `actionDeriv1` with respect to `k` yields `actionDeriv2`. -/
theorem hasDerivAt_actionDeriv1_eq_actionDeriv2 {N : ℕ} {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hN : 4 ≤ N) :
    HasDerivAt (fun k' ↦ actionDeriv1 σ k' û) (actionDeriv2 σ k û) k := by
  let G : ℝ × ℝ → ℝ := fun p ↦ σ * familyMixedDeriv û 0 1 p.1 p.2 ^ 2 +
    2 * σ * p.1 * familyMixedDeriv û 0 1 p.1 p.2 * familyMixedDeriv û 1 1 p.1 p.2 -
    6 * p.1 ^ 2 * familyMixedDeriv û 0 2 p.1 p.2 ^ 2 -
    4 * p.1 ^ 3 * familyMixedDeriv û 0 2 p.1 p.2 * familyMixedDeriv û 1 2 p.1 p.2
  have h01 := contDiffOn_familyMixedDeriv (r := 1) (n := 0) (m := 1) hI hu (by omega)
  have h11 := contDiffOn_familyMixedDeriv (r := 1) (n := 1) (m := 1) hI hu (by omega)
  have h02 := contDiffOn_familyMixedDeriv (r := 1) (n := 0) (m := 2) hI hu (by omega)
  have h12 := contDiffOn_familyMixedDeriv (r := 1) (n := 1) (m := 2) hI hu (by omega)
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    ((((contDiffOn_const.mul (h01.pow 2)).add
      ((((contDiffOn_const.mul contDiffOn_fst).mul h01)).mul h11)).sub
      ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul (h02.pow 2))).sub
      ((((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul h02)).mul h12))
  have hGeq : (fun k' ↦ actionDeriv1 σ k' û) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) :=
    funext fun k' ↦ actionDeriv1_def σ k' û
  rw [hGeq]
  refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  rw [actionDeriv2_def]
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
  have d01 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 0) (m := 1) (by omega) (z := z)
  have d11 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 1) (m := 1) (by omega) (z := z)
  have d02 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 0) (m := 2) (by omega) (z := z)
  have d12 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 1) (m := 2) (by omega) (z := z)
  have hd : HasDerivAt (fun x ↦ G (x, z))
      (4 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 1 1 k z +
        2 * σ * k * familyMixedDeriv û 1 1 k z ^ 2 +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z -
        12 * k * familyMixedDeriv û 0 2 k z ^ 2 -
        24 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
        4 * k ^ 3 * familyMixedDeriv û 1 2 k z ^ 2 -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z) k := by
    have h1 := (d01.fun_pow 2).const_mul σ
    have h2 := (((hasDerivAt_id k).const_mul (2 * σ)).fun_mul d01).fun_mul d11
    have h3 := (((hasDerivAt_id k).fun_pow 2).const_mul (6 : ℝ)).fun_mul (d02.fun_pow 2)
    have h4 := (((hasDerivAt_id k).fun_pow 3).const_mul (4 : ℝ)).fun_mul d02 |>.fun_mul d12
    refine (((h1.fun_add h2).fun_sub h3).fun_sub h4).congr_deriv ?_; simp only [id_eq]; ring
  change _ = partialFst G (k, z)
  rw [partialFst_def G (k, z), hd.deriv]

/-- Differentiating `actionDeriv2` with respect to `k` yields `actionDeriv3`. -/
theorem hasDerivAt_actionDeriv2_eq_actionDeriv3 {N : ℕ} {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hN : 5 ≤ N) :
    HasDerivAt (fun k' ↦ actionDeriv2 σ k' û) (actionDeriv3 σ k û) k := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    4 * σ * familyMixedDeriv û 0 1 p.1 p.2 * familyMixedDeriv û 1 1 p.1 p.2 +
      2 * σ * p.1 * familyMixedDeriv û 1 1 p.1 p.2 ^ 2 +
      2 * σ * p.1 * familyMixedDeriv û 0 1 p.1 p.2 * familyMixedDeriv û 2 1 p.1 p.2 -
      12 * p.1 * familyMixedDeriv û 0 2 p.1 p.2 ^ 2 -
      24 * p.1 ^ 2 * familyMixedDeriv û 0 2 p.1 p.2 * familyMixedDeriv û 1 2 p.1 p.2 -
      4 * p.1 ^ 3 * familyMixedDeriv û 1 2 p.1 p.2 ^ 2 -
      4 * p.1 ^ 3 * familyMixedDeriv û 0 2 p.1 p.2 * familyMixedDeriv û 2 2 p.1 p.2
  have h01 := contDiffOn_familyMixedDeriv (r := 1) (n := 0) (m := 1) hI hu (by omega)
  have h11 := contDiffOn_familyMixedDeriv (r := 1) (n := 1) (m := 1) hI hu (by omega)
  have h21 := contDiffOn_familyMixedDeriv (r := 1) (n := 2) (m := 1) hI hu (by omega)
  have h02 := contDiffOn_familyMixedDeriv (r := 1) (n := 0) (m := 2) hI hu (by omega)
  have h12 := contDiffOn_familyMixedDeriv (r := 1) (n := 1) (m := 2) hI hu (by omega)
  have h22 := contDiffOn_familyMixedDeriv (r := 1) (n := 2) (m := 2) hI hu (by omega)
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    ((((((((contDiffOn_const.mul h01).mul h11).add
      ((contDiffOn_const.mul contDiffOn_fst).mul (h11.pow 2))).add
      (((contDiffOn_const.mul contDiffOn_fst).mul h01).mul h21)).sub
      ((contDiffOn_const.mul contDiffOn_fst).mul (h02.pow 2))).sub
      (((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul h02).mul h12)).sub
      ((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul (h12.pow 2))).sub
      (((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul h02).mul h22))
  have hGeq : (fun k' ↦ actionDeriv2 σ k' û) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) :=
    funext fun k' ↦ actionDeriv2_def σ k' û
  rw [hGeq]
  refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  rw [actionDeriv3_def]
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
  have d01 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 0) (m := 1) (by omega) (z := z)
  have d11 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 1) (m := 1) (by omega) (z := z)
  have d21 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 2) (m := 1) (by omega) (z := z)
  have d02 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 0) (m := 2) (by omega) (z := z)
  have d12 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 1) (m := 2) (by omega) (z := z)
  have d22 := hasDerivAt_familyMixedDeriv_fst hI hk hu (n := 2) (m := 2) (by omega) (z := z)
  have hd : HasDerivAt (fun x ↦ G (x, z))
      (6 * σ * familyMixedDeriv û 1 1 k z ^ 2 +
        6 * σ * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 2 1 k z +
        6 * σ * k * familyMixedDeriv û 1 1 k z * familyMixedDeriv û 2 1 k z +
        2 * σ * k * familyMixedDeriv û 0 1 k z * familyMixedDeriv û 3 1 k z -
        12 * familyMixedDeriv û 0 2 k z ^ 2 -
        72 * k * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 1 2 k z -
        36 * k ^ 2 * familyMixedDeriv û 1 2 k z ^ 2 -
        36 * k ^ 2 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 2 2 k z -
        12 * k ^ 3 * familyMixedDeriv û 2 2 k z * familyMixedDeriv û 1 2 k z -
        4 * k ^ 3 * familyMixedDeriv û 0 2 k z * familyMixedDeriv û 3 2 k z) k := by
    have h1 := (d01.const_mul (4 * σ)).fun_mul d11
    have h2 := ((hasDerivAt_id k).const_mul (2 * σ)).fun_mul (d11.fun_pow 2)
    have h3 := (((hasDerivAt_id k).const_mul (2 * σ)).fun_mul d01).fun_mul d21
    have h4 := ((hasDerivAt_id k).const_mul (12 : ℝ)).fun_mul (d02.fun_pow 2)
    have h5 := (((hasDerivAt_id k).fun_pow 2).const_mul (24 : ℝ)).fun_mul d02 |>.fun_mul d12
    have h6 := (((hasDerivAt_id k).fun_pow 3).const_mul (4 : ℝ)).fun_mul (d12.fun_pow 2)
    have h7 := (((hasDerivAt_id k).fun_pow 3).const_mul (4 : ℝ)).fun_mul d02 |>.fun_mul d22
    refine ((((((h1.fun_add h2).fun_add h3).fun_sub h4).fun_sub h5).fun_sub h6).fun_sub
      h7).congr_deriv ?_
    simp only [id_eq]; ring
  change _ = partialFst G (k, z)
  rw [partialFst_def G (k, z), hd.deriv]

/-- Full `HasDerivAt` and `iteratedDeriv` chain `A → A_k → A_{kk} → A_{kkk}` for `C⁶`
families `û` on `I ×ˢ Set.univ`. -/
theorem actionDeriv_chain {σ k : ℝ} {I : Set ℝ} (hI : IsOpen I) (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 6 (Function.uncurry û) (I ×ˢ Set.univ)) :
    HasDerivAt (fun k' ↦ periodicAction σ k' (û k')) (actionDeriv1 σ k û) k ∧
    HasDerivAt (fun k' ↦ actionDeriv1 σ k' û) (actionDeriv2 σ k û) k ∧
    HasDerivAt (fun k' ↦ actionDeriv2 σ k' û) (actionDeriv3 σ k û) k ∧
    iteratedDeriv 1 (fun k' ↦ periodicAction σ k' (û k')) k = actionDeriv1 σ k û ∧
    iteratedDeriv 2 (fun k' ↦ periodicAction σ k' (û k')) k = actionDeriv2 σ k û ∧
    iteratedDeriv 3 (fun k' ↦ periodicAction σ k' (û k')) k = actionDeriv3 σ k û := by
  have hd1 : ∀ k' ∈ I, HasDerivAt (fun s ↦ periodicAction σ s (û s)) (actionDeriv1 σ k' û) k' :=
    fun k' hk' ↦ hasDerivAt_periodicAction_eq_actionDeriv1 hI hk' hu (by norm_num)
  have hd2 : ∀ k' ∈ I, HasDerivAt (fun s ↦ actionDeriv1 σ s û) (actionDeriv2 σ k' û) k' :=
    fun k' hk' ↦ hasDerivAt_actionDeriv1_eq_actionDeriv2 hI hk' hu (by norm_num)
  have hd3 := hasDerivAt_actionDeriv2_eq_actionDeriv3 (σ := σ) hI hk hu (by norm_num)
  have heq1 : deriv (fun s ↦ periodicAction σ s (û s)) =ᶠ[𝓝 k] fun s ↦ actionDeriv1 σ s û := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact (hd1 k' hk').deriv
  have heq2 : iteratedDeriv 2 (fun s ↦ periodicAction σ s (û s)) =ᶠ[𝓝 k]
      fun s ↦ actionDeriv2 σ s û := by
    have hev : deriv (deriv (fun s ↦ periodicAction σ s (û s))) =ᶠ[𝓝 k]
        fun s ↦ actionDeriv2 σ s û := by
      filter_upwards [hI.mem_nhds hk, heq1.eventuallyEq_nhds] with k' hk' h1k
      rw [h1k.deriv_eq]
      exact (hd2 k' hk').deriv
    filter_upwards [hev] with k' hk'
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hk'
  refine ⟨hd1 k hk, hd2 k hk, hd3, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact (hd1 k hk).deriv
  · exact heq2.eq_of_nhds
  · rw [iteratedDeriv_succ, heq2.deriv_eq]; exact hd3.deriv

end AppendixAActionDerivatives

/-! ### 2. Periodic IBP Shorthands and PDE Parameter Derivatives (`O(ε⁰)`–`O(ε⁴)`) -/

section PDEParamDerivatives

/-- Negation on the left of `periodicInnerProd`. -/
theorem periodicInnerProd_neg_left (a b : ℝ → ℝ) :
    periodicInnerProd (fun z ↦ -a z) b = -periodicInnerProd a b := by
  simp

/-- Negation on the right of `periodicInnerProd`. -/
theorem periodicInnerProd_neg_right (a b : ℝ → ℝ) :
    periodicInnerProd a (fun z ↦ -b z) = -periodicInnerProd a b := by
  simp

/-- Left subtraction in `periodicInnerProd`. -/
theorem periodicInnerProd_sub_left {a b c : ℝ → ℝ}
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi))
    (hbc : IntervalIntegrable (fun z ↦ b z * c z) volume 0 (2 * Real.pi)) :
    periodicInnerProd (fun z ↦ a z - b z) c =
      periodicInnerProd a c - periodicInnerProd b c := by
  have heq : (fun z ↦ a z - b z) = fun z ↦ a z + -b z := funext fun z ↦ sub_eq_add_neg _ _
  have hbc' : IntervalIntegrable (fun z ↦ -b z * c z) volume 0 (2 * Real.pi) := by
    convert hbc.neg using 1; ext z; simp [neg_mul]
  rw [heq, periodicInnerProd_add_left hac hbc', periodicInnerProd_neg_left, sub_eq_add_neg]

/-- Right subtraction in `periodicInnerProd`. -/
theorem periodicInnerProd_sub_right {a b c : ℝ → ℝ}
    (hab : IntervalIntegrable (fun z ↦ a z * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi)) :
    periodicInnerProd a (fun z ↦ b z - c z) =
      periodicInnerProd a b - periodicInnerProd a c := by
  have heq : (fun z ↦ b z - c z) = fun z ↦ b z + -c z := funext fun z ↦ sub_eq_add_neg _ _
  have hac' : IntervalIntegrable (fun z ↦ a z * -c z) volume 0 (2 * Real.pi) := by
    convert hac.neg using 1; ext z; simp [mul_neg]
  rw [heq, periodicInnerProd_add_right hab hac', periodicInnerProd_neg_right, sub_eq_add_neg]

/-- First-order integration by parts shifting `deriv` from right to left. -/
theorem periodicInnerProd_deriv_right {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hf1 : ContDiff ℝ 1 f) (hg1 : ContDiff ℝ 1 g) :
    periodicInnerProd f (deriv g) = -periodicInnerProd (deriv f) g := by
  linarith [periodicInnerProd_deriv_left hf hg hf1 hg1]

/-- Orthogonality `⟪f, deriv f⟫ = 0` for `C¹` `2π`-periodic functions. -/
theorem periodicInnerProd_self_deriv_eq_zero {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hf1 : ContDiff ℝ 1 f) :
    periodicInnerProd f (deriv f) = 0 := by
  have h1 := periodicInnerProd_deriv_left hf hf hf1 hf1
  rw [periodicInnerProd_comm] at h1; linarith

/-- Orthogonality `⟪f, iteratedDeriv 3 f⟫ = 0` for `C³` `2π`-periodic functions. -/
theorem periodicInnerProd_self_iteratedDeriv3_eq_zero {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hf3 : ContDiff ℝ 3 f) :
    periodicInnerProd f (iteratedDeriv 3 f) = 0 := by
  have h1 := periodicInnerProd_iteratedDeriv3_left hf hf hf3 hf3
  rw [periodicInnerProd_comm] at h1; linarith

/-- Orthogonality `⟪deriv f, iteratedDeriv 2 f⟫ = 0` for `C²` `2π`-periodic functions. -/
theorem periodicInnerProd_deriv_iteratedDeriv2_eq_zero {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hf2 : ContDiff ℝ 2 f) :
    periodicInnerProd (deriv f) (iteratedDeriv 2 f) = 0 := by
  have h1 : ContDiff ℝ 1 (deriv f) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_of_le (k := 1) (m := 1) hf2
  have hp1 : Function.Periodic (deriv f) (2 * Real.pi) := by
    simpa [iteratedDeriv_one] using periodic_iteratedDeriv hf 1
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    periodicInnerProd_self_deriv_eq_zero hp1 h1

/-- Integration by parts shifting a `z`-derivative between `familyMixedDeriv` slots. -/
theorem periodicInnerProd_familyMixedDeriv_deriv_right {N n₁ m₁ n₂ m₂ : ℕ} {I : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (h1 : n₁ + m₁ + 1 ≤ N) (h2 : n₂ + m₂ + 1 ≤ N) :
    periodicInnerProd (familyMixedDeriv û n₁ m₁ k) (familyMixedDeriv û n₂ (m₂ + 1) k) =
      -periodicInnerProd (familyMixedDeriv û n₁ (m₁ + 1) k) (familyMixedDeriv û n₂ m₂ k) := by
  have hc1 := contDiff_familyMixedDeriv_slice hI hk hu (r := 1) (n := n₁) (m := m₁) (by omega)
  have hc2 := contDiff_familyMixedDeriv_slice hI hk hu (r := 1) (n := n₂) (m := m₂) (by omega)
  have hp1 := familyMixedDeriv_periodic hI hper n₁ m₁ hk
  have hp2 := familyMixedDeriv_periodic hI hper n₂ m₂ hk
  have hL : familyMixedDeriv û n₁ (m₁ + 1) k = deriv (familyMixedDeriv û n₁ m₁ k) :=
    funext fun z ↦ familyMixedDeriv_succ_snd û n₁ m₁ k z
  have hR : familyMixedDeriv û n₂ (m₂ + 1) k = deriv (familyMixedDeriv û n₂ m₂ k) :=
    funext fun z ↦ familyMixedDeriv_succ_snd û n₂ m₂ k z
  rw [hL, hR]
  exact periodicInnerProd_deriv_right hp1 hp2 hc1 hc2

/-- Linearized operator `L(0) v = k₀⁴ v_{4z} + σ k₀² v_{2z} + V''(û₀) v`. -/
noncomputable def rescaledLinOp (σ k₀ : ℝ) (V'' : ℝ → ℝ) (û₀ v : ℝ → ℝ) (z : ℝ) : ℝ :=
  k₀ ^ 4 * iteratedDeriv 4 v z + σ * k₀ ^ 2 * iteratedDeriv 2 v z + V'' (û₀ z) * v z

theorem rescaledLinOp_def (σ k₀ : ℝ) (V'' : ℝ → ℝ) (û₀ v : ℝ → ℝ) :
    rescaledLinOp σ k₀ V'' û₀ v = fun z ↦
      k₀ ^ 4 * iteratedDeriv 4 v z + σ * k₀ ^ 2 * iteratedDeriv 2 v z +
        V'' (û₀ z) * v z := by rfl

@[simp] theorem rescaledLinOp_apply (σ k₀ : ℝ) (V'' : ℝ → ℝ) (û₀ v : ℝ → ℝ) (z : ℝ) :
    rescaledLinOp σ k₀ V'' û₀ v z =
      k₀ ^ 4 * iteratedDeriv 4 v z + σ * k₀ ^ 2 * iteratedDeriv 2 v z +
        V'' (û₀ z) * v z := by rfl

theorem rescaledLinOp_eq_floquetPencilCoeff {σ k₀ : ℝ} {V'' : ℝ → ℝ} {û₀ : ℝ → ℝ}
    {Vpp v : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û₀ z)) (z : ℝ) :
    rescaledLinOp σ k₀ V'' û₀ v.1 z = (floquetPencilCoeff σ k₀ Vpp 0 v).1 z := by
  rw [rescaledLinOp_apply, floquetPencilCoeff_zero_apply, hVpp z]

/-- Self-adjointness of `rescaledLinOp` wrt `periodicInnerProd` for `C⁴` `2π`-periodic inputs. -/
theorem periodicInnerProd_rescaledLinOp_comm {σ k₀ : ℝ} {V'' û₀ f g : ℝ → ℝ}
    (hfper : Function.Periodic f (2 * Real.pi)) (hgper : Function.Periodic g (2 * Real.pi))
    (hf4 : ContDiff ℝ 4 f) (hg4 : ContDiff ℝ 4 g) (hVpp : Continuous fun z ↦ V'' (û₀ z)) :
    periodicInnerProd (rescaledLinOp σ k₀ V'' û₀ f) g =
      periodicInnerProd f (rescaledLinOp σ k₀ V'' û₀ g) := by
  have cf0 := hf4.continuous; have cg0 := hg4.continuous
  have cf2 := hf4.continuous_iteratedDeriv 2 (by norm_num)
  have cg2 := hg4.continuous_iteratedDeriv 2 (by norm_num)
  have cf4 := hf4.continuous_iteratedDeriv 4 le_rfl
  have cg4 := hg4.continuous_iteratedDeriv 4 le_rfl
  have hi4L : IntervalIntegrable (fun z ↦ (k₀ ^ 4 * iteratedDeriv 4 f z) * g z) volume 0
      (2 * Real.pi) := ((continuous_const.mul cf4).mul cg0).intervalIntegrable _ _
  have hi2L : IntervalIntegrable (fun z ↦ (σ * k₀ ^ 2 * iteratedDeriv 2 f z) * g z) volume 0
      (2 * Real.pi) := ((continuous_const.mul cf2).mul cg0).intervalIntegrable _ _
  have hi42L : IntervalIntegrable (fun z ↦ (k₀ ^ 4 * iteratedDeriv 4 f z +
      σ * k₀ ^ 2 * iteratedDeriv 2 f z) * g z) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul cf4).add (continuous_const.mul cf2)).mul cg0).intervalIntegrable _ _
  have hi0L : IntervalIntegrable (fun z ↦ (V'' (û₀ z) * f z) * g z) volume 0 (2 * Real.pi) :=
    ((hVpp.mul cf0).mul cg0).intervalIntegrable _ _
  have hi4R : IntervalIntegrable (fun z ↦ f z * (k₀ ^ 4 * iteratedDeriv 4 g z)) volume 0
      (2 * Real.pi) := (cf0.mul (continuous_const.mul cg4)).intervalIntegrable _ _
  have hi2R : IntervalIntegrable (fun z ↦ f z * (σ * k₀ ^ 2 * iteratedDeriv 2 g z)) volume 0
      (2 * Real.pi) := (cf0.mul (continuous_const.mul cg2)).intervalIntegrable _ _
  have hi42R : IntervalIntegrable (fun z ↦ f z * (k₀ ^ 4 * iteratedDeriv 4 g z +
      σ * k₀ ^ 2 * iteratedDeriv 2 g z)) volume 0 (2 * Real.pi) :=
    (cf0.mul ((continuous_const.mul cg4).add (continuous_const.mul cg2))).intervalIntegrable _ _
  have hi0R : IntervalIntegrable (fun z ↦ f z * (V'' (û₀ z) * g z)) volume 0 (2 * Real.pi) :=
    (cf0.mul (hVpp.mul cg0)).intervalIntegrable _ _
  simp only [rescaledLinOp_def]
  rw [periodicInnerProd_add_left hi42L hi0L, periodicInnerProd_add_left hi4L hi2L,
    periodicInnerProd_add_right hi42R hi0R, periodicInnerProd_add_right hi4R hi2R,
    periodicInnerProd_smul_left, periodicInnerProd_smul_left,
    periodicInnerProd_smul_right, periodicInnerProd_smul_right,
    periodicInnerProd_iteratedDeriv4_left hfper hgper hf4 hg4,
    periodicInnerProd_iteratedDeriv2_left hfper hgper (hf4.of_le (by norm_num))
      (hg4.of_le (by norm_num))]
  have hmul : periodicInnerProd (fun z ↦ V'' (û₀ z) * f z) g =
      periodicInnerProd f (fun z ↦ V'' (û₀ z) * g z) := by
    simp only [periodicInnerProd_apply]
    exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ by ring)
  rw [hmul]

/-- Differentiating `rescaledFourthOrderResidual σ V' k₀ û₀ = 0` in `z` gives `L(0) û_z = 0`. -/
theorem rescaledLinOp_deriv_eq_zero {σ k₀ : ℝ} {V' V'' : ℝ → ℝ} {û₀ : ℝ → ℝ}
    (hû : ContDiff ℝ 5 û₀) (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k₀ û₀ z = 0) (z : ℝ) :
    rescaledLinOp σ k₀ V'' û₀ (deriv û₀) z = 0 := by
  have hd0 : HasDerivAt û₀ (deriv û₀ z) z := (hû.differentiable (by norm_num) z).hasDerivAt
  have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 5) (hû.contDiffAt (x := z)) (by omega)
  have hd4 := hasDerivAt_iteratedDeriv_of_lt (k := 4) (n := 5) (hû.contDiffAt (x := z)) (by omega)
  have hdres : HasDerivAt (rescaledFourthOrderResidual σ V' k₀ û₀)
      (k₀ ^ 4 * iteratedDeriv 5 û₀ z + σ * k₀ ^ 2 * iteratedDeriv 3 û₀ z +
        V'' (û₀ z) * deriv û₀ z) z := by
    have h1 := ((hd4.const_mul (k₀ ^ 4)).add (hd2.const_mul (σ * k₀ ^ 2))).add
      ((hV' (û₀ z)).comp z hd0)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [rescaledFourthOrderResidual_apply]; rfl
  have hzero : deriv (rescaledFourthOrderResidual σ V' k₀ û₀) z = 0 := by
    rw [show rescaledFourthOrderResidual σ V' k₀ û₀ = fun _ ↦ (0 : ℝ) from funext hres,
      deriv_const]
  rw [rescaledLinOp_apply,
    show iteratedDeriv 4 (deriv û₀) z = iteratedDeriv 5 û₀ z from
      congrFun (iteratedDeriv_succ' (n := 4) (f := û₀)).symm z,
    show iteratedDeriv 2 (deriv û₀) z = iteratedDeriv 3 û₀ z from
      congrFun (iteratedDeriv_succ' (n := 2) (f := û₀)).symm z]
  exact hdres.deriv.symm.trans hzero

/-- First `k`-derivative of `rescaledFourthOrderResidual` (`∂_k(PDE₀)`). -/
noncomputable def pdeParamDeriv1 (σ k₀ : ℝ) (V'' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 0 k₀) z +
    4 * k₀ ^ 3 * familyMixedDeriv û 0 4 k₀ z + 2 * σ * k₀ * familyMixedDeriv û 0 2 k₀ z

theorem pdeParamDeriv1_def (σ k₀ : ℝ) (V'' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) :
    pdeParamDeriv1 σ k₀ V'' û = fun z ↦
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 0 k₀) z +
        4 * k₀ ^ 3 * familyMixedDeriv û 0 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 0 2 k₀ z := by rfl

@[simp] theorem pdeParamDeriv1_apply (σ k₀ : ℝ) (V'' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) :
    pdeParamDeriv1 σ k₀ V'' û z =
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 0 k₀) z +
        4 * k₀ ^ 3 * familyMixedDeriv û 0 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 0 2 k₀ z := by rfl

/-- Second `k`-derivative of `rescaledFourthOrderResidual` (`∂_k²(PDE₀)`). -/
noncomputable def pdeParamDeriv2 (σ k₀ : ℝ) (V'' V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀) z +
    8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z + 4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
    12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
    V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2

theorem pdeParamDeriv2_def (σ k₀ : ℝ) (V'' V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) :
    pdeParamDeriv2 σ k₀ V'' V''' û = fun z ↦
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀) z +
        8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z + 4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 := by rfl

@[simp] theorem pdeParamDeriv2_apply (σ k₀ : ℝ) (V'' V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) :
    pdeParamDeriv2 σ k₀ V'' V''' û z =
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀) z +
        8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z + 4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 := by rfl

/-- Third `k`-derivative of `rescaledFourthOrderResidual` (`∂_k³(PDE₀)`). -/
noncomputable def pdeParamDeriv3 (σ k₀ : ℝ) (V'' V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (z : ℝ) : ℝ :=
  rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 3 0 k₀) z +
    12 * k₀ ^ 3 * familyMixedDeriv û 2 4 k₀ z + 6 * σ * k₀ * familyMixedDeriv û 2 2 k₀ z +
    36 * k₀ ^ 2 * familyMixedDeriv û 1 4 k₀ z + 6 * σ * familyMixedDeriv û 1 2 k₀ z +
    24 * k₀ * familyMixedDeriv û 0 4 k₀ z +
    3 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 2 0 k₀ z +
    V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 3

theorem pdeParamDeriv3_def (σ k₀ : ℝ) (V'' V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) :
    pdeParamDeriv3 σ k₀ V'' V''' V'''' û = fun z ↦
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 3 0 k₀) z +
        12 * k₀ ^ 3 * familyMixedDeriv û 2 4 k₀ z + 6 * σ * k₀ * familyMixedDeriv û 2 2 k₀ z +
        36 * k₀ ^ 2 * familyMixedDeriv û 1 4 k₀ z + 6 * σ * familyMixedDeriv û 1 2 k₀ z +
        24 * k₀ * familyMixedDeriv û 0 4 k₀ z +
        3 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 2 0 k₀ z +
        V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 3 := by rfl

@[simp] theorem pdeParamDeriv3_apply (σ k₀ : ℝ) (V'' V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (z : ℝ) :
    pdeParamDeriv3 σ k₀ V'' V''' V'''' û z =
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 3 0 k₀) z +
        12 * k₀ ^ 3 * familyMixedDeriv û 2 4 k₀ z + 6 * σ * k₀ * familyMixedDeriv û 2 2 k₀ z +
        36 * k₀ ^ 2 * familyMixedDeriv û 1 4 k₀ z + 6 * σ * familyMixedDeriv û 1 2 k₀ z +
        24 * k₀ * familyMixedDeriv û 0 4 k₀ z +
        3 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 2 0 k₀ z +
        V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 3 := by rfl

/-- Fourth `k`-derivative of `rescaledFourthOrderResidual` (`∂_k⁴(PDE₀)`). -/
noncomputable def pdeParamDeriv4 (σ k₀ : ℝ) (V'' V''' V'''' V''''' : ℝ → ℝ)
    (û : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 4 0 k₀) z +
    16 * k₀ ^ 3 * familyMixedDeriv û 3 4 k₀ z + 8 * σ * k₀ * familyMixedDeriv û 3 2 k₀ z +
    72 * k₀ ^ 2 * familyMixedDeriv û 2 4 k₀ z + 12 * σ * familyMixedDeriv û 2 2 k₀ z +
    96 * k₀ * familyMixedDeriv û 1 4 k₀ z + 24 * familyMixedDeriv û 0 4 k₀ z +
    V''' (û k₀ z) * (4 * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 3 0 k₀ z +
      3 * familyMixedDeriv û 2 0 k₀ z ^ 2) +
    6 * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 2 0 k₀ z +
    V''''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 4

theorem pdeParamDeriv4_def (σ k₀ : ℝ) (V'' V''' V'''' V''''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) :
    pdeParamDeriv4 σ k₀ V'' V''' V'''' V''''' û = fun z ↦
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 4 0 k₀) z +
        16 * k₀ ^ 3 * familyMixedDeriv û 3 4 k₀ z + 8 * σ * k₀ * familyMixedDeriv û 3 2 k₀ z +
        72 * k₀ ^ 2 * familyMixedDeriv û 2 4 k₀ z + 12 * σ * familyMixedDeriv û 2 2 k₀ z +
        96 * k₀ * familyMixedDeriv û 1 4 k₀ z + 24 * familyMixedDeriv û 0 4 k₀ z +
        V''' (û k₀ z) * (4 * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 3 0 k₀ z +
          3 * familyMixedDeriv û 2 0 k₀ z ^ 2) +
        6 * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 2 0 k₀ z +
        V''''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 4 := by rfl

@[simp] theorem pdeParamDeriv4_apply (σ k₀ : ℝ) (V'' V''' V'''' V''''' : ℝ → ℝ)
    (û : ℝ → ℝ → ℝ) (z : ℝ) :
    pdeParamDeriv4 σ k₀ V'' V''' V'''' V''''' û z =
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 4 0 k₀) z +
        16 * k₀ ^ 3 * familyMixedDeriv û 3 4 k₀ z + 8 * σ * k₀ * familyMixedDeriv û 3 2 k₀ z +
        72 * k₀ ^ 2 * familyMixedDeriv û 2 4 k₀ z + 12 * σ * familyMixedDeriv û 2 2 k₀ z +
        96 * k₀ * familyMixedDeriv û 1 4 k₀ z + 24 * familyMixedDeriv û 0 4 k₀ z +
        V''' (û k₀ z) * (4 * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 3 0 k₀ z +
          3 * familyMixedDeriv û 2 0 k₀ z ^ 2) +
        6 * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 2 0 k₀ z +
        V''''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 4 := by rfl

/-- Along a family of solutions of `(3.2)` on `I`, `pdeParamDeriv1 = 0`. -/
theorem pdeParamDeriv1_eq_zero {σ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z : ℝ) :
    pdeParamDeriv1 σ k V'' û z = 0 := by
  let dk (n m : ℕ) := hasDerivAt_familyMixedDeriv_fst (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  have d00 : HasDerivAt (fun k' ↦ û k' z) (familyMixedDeriv û 1 0 k z) k := by
    simpa [familyMixedDeriv_def] using dk 0 0
  have hd := ((((hasDerivAt_id k).fun_pow 4).fun_mul (dk 0 4)).fun_add
    ((((hasDerivAt_id k).fun_pow 2).const_mul σ).fun_mul (dk 0 2))).fun_add
    ((hV1 (û k z)).comp k d00)
  have hd' : HasDerivAt (fun k' ↦ rescaledFourthOrderResidual σ V' k' (û k') z)
      (pdeParamDeriv1 σ k V'' û z) k := by
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦ ?_)).congr_deriv ?_
    · simp only [id_eq, Function.comp_apply, rescaledFourthOrderResidual_apply,
        familyMixedDeriv_zero_fst]
    · simp only [id_eq, pdeParamDeriv1_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
      ring
  have hev : (fun k' ↦ rescaledFourthOrderResidual σ V' k' (û k') z) =ᶠ[𝓝 k] fun _ ↦ 0 := by
    filter_upwards [hI.mem_nhds hk] with k' hk'; exact hres k' hk' z
  rw [← hd'.deriv, hev.deriv_eq, deriv_const]

/-- Along a family of solutions of `(3.2)` on `I`, `pdeParamDeriv2 = 0`. -/
theorem pdeParamDeriv2_eq_zero {σ : ℝ} {V' V'' V''' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z : ℝ) :
    pdeParamDeriv2 σ k V'' V''' û z = 0 := by
  let dk (n m : ℕ) := hasDerivAt_familyMixedDeriv_fst (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  have d00 : HasDerivAt (fun k' ↦ û k' z) (familyMixedDeriv û 1 0 k z) k := by
    simpa [familyMixedDeriv_def] using dk 0 0
  have hd := ((((((hasDerivAt_id k).fun_pow 4).fun_mul (dk 1 4)).fun_add
    ((((hasDerivAt_id k).fun_pow 2).const_mul σ).fun_mul (dk 1 2))).fun_add
    (((hV2 (û k z)).comp k d00).fun_mul (dk 1 0))).fun_add
    ((((hasDerivAt_id k).fun_pow 3).const_mul (4 : ℝ)).fun_mul (dk 0 4))).fun_add
    (((hasDerivAt_id k).const_mul (2 * σ)).fun_mul (dk 0 2))
  have hd' : HasDerivAt (fun k' ↦ pdeParamDeriv1 σ k' V'' û z)
      (pdeParamDeriv2 σ k V'' V''' û z) k := by
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦ ?_)).congr_deriv ?_
    · simp only [id_eq, Function.comp_apply, pdeParamDeriv1_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
    · simp only [id_eq, Function.comp_apply, pdeParamDeriv2_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
      ring
  have hev : (fun k' ↦ pdeParamDeriv1 σ k' V'' û z) =ᶠ[𝓝 k] fun _ ↦ 0 := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact pdeParamDeriv1_eq_zero hI hk' hu hV1 hres z
  rw [← hd'.deriv, hev.deriv_eq, deriv_const]

/-- Along a family of solutions of `(3.2)` on `I`, `pdeParamDeriv3 = 0`. -/
theorem pdeParamDeriv3_eq_zero {σ : ℝ} {V' V'' V''' V'''' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z : ℝ) :
    pdeParamDeriv3 σ k V'' V''' V'''' û z = 0 := by
  let dk (n m : ℕ) := hasDerivAt_familyMixedDeriv_fst (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  have d00 : HasDerivAt (fun k' ↦ û k' z) (familyMixedDeriv û 1 0 k z) k := by
    simpa [familyMixedDeriv_def] using dk 0 0
  have hd1 := (((((hasDerivAt_id k).fun_pow 4).fun_mul (dk 2 4)).fun_add
    ((((hasDerivAt_id k).fun_pow 2).const_mul σ).fun_mul (dk 2 2))).fun_add
    (((hV2 (û k z)).comp k d00).fun_mul (dk 2 0))).fun_add
    ((((hasDerivAt_id k).fun_pow 3).const_mul (8 : ℝ)).fun_mul (dk 1 4))
  have hd2 := (((hd1.fun_add (((hasDerivAt_id k).const_mul (4 * σ)).fun_mul (dk 1 2))).fun_add
    ((((hasDerivAt_id k).fun_pow 2).const_mul (12 : ℝ)).fun_mul (dk 0 4))).fun_add
    ((dk 0 2).const_mul (2 * σ))).fun_add
    (((hV3 (û k z)).comp k d00).fun_mul ((dk 1 0).fun_pow 2))
  have hd' : HasDerivAt (fun k' ↦ pdeParamDeriv2 σ k' V'' V''' û z)
      (pdeParamDeriv3 σ k V'' V''' V'''' û z) k := by
    refine (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦ ?_)).congr_deriv ?_
    · simp only [id_eq, Function.comp_apply, pdeParamDeriv2_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
    · simp only [id_eq, Function.comp_apply, pdeParamDeriv3_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]; ring
  have hev : (fun k' ↦ pdeParamDeriv2 σ k' V'' V''' û z) =ᶠ[𝓝 k] fun _ ↦ 0 := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact pdeParamDeriv2_eq_zero hI hk' hu hV1 hV2 hres z
  rw [← hd'.deriv, hev.deriv_eq, deriv_const]

/-- Along a family of solutions of `(3.2)` on `I`, `pdeParamDeriv4 = 0`. -/
theorem pdeParamDeriv4_eq_zero {σ : ℝ} {V' V'' V''' V'''' V''''' : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z : ℝ) :
    pdeParamDeriv4 σ k V'' V''' V'''' V''''' û z = 0 := by
  let dk (n m : ℕ) := hasDerivAt_familyMixedDeriv_fst (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  have d00 : HasDerivAt (fun k' ↦ û k' z) (familyMixedDeriv û 1 0 k z) k := by
    simpa [familyMixedDeriv_def] using dk 0 0
  have hd1 := (((((hasDerivAt_id k).fun_pow 4).fun_mul (dk 3 4)).fun_add
    ((((hasDerivAt_id k).fun_pow 2).const_mul σ).fun_mul (dk 3 2))).fun_add
    (((hV2 (û k z)).comp k d00).fun_mul (dk 3 0))).fun_add
    ((((hasDerivAt_id k).fun_pow 3).const_mul (12 : ℝ)).fun_mul (dk 2 4))
  have hd2 := ((hd1.fun_add (((hasDerivAt_id k).const_mul (6 * σ)).fun_mul (dk 2 2))).fun_add
    ((((hasDerivAt_id k).fun_pow 2).const_mul (36 : ℝ)).fun_mul (dk 1 4))).fun_add
    ((dk 1 2).const_mul (6 * σ))
  have hd := ((hd2.fun_add (((hasDerivAt_id k).const_mul (24 : ℝ)).fun_mul (dk 0 4))).fun_add
    (((((hV3 (û k z)).comp k d00).const_mul (3 : ℝ)).fun_mul (dk 1 0)).fun_mul
      (dk 2 0))).fun_add (((hV4 (û k z)).comp k d00).fun_mul ((dk 1 0).fun_pow 3))
  have hd' : HasDerivAt (fun k' ↦ pdeParamDeriv3 σ k' V'' V''' V'''' û z)
      (pdeParamDeriv4 σ k V'' V''' V'''' V''''' û z) k := by
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦ ?_)).congr_deriv ?_
    · simp only [id_eq, Function.comp_apply, pdeParamDeriv3_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
    · simp only [id_eq, Function.comp_apply, pdeParamDeriv4_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]; ring
  have hev : (fun k' ↦ pdeParamDeriv3 σ k' V'' V''' V'''' û z) =ᶠ[𝓝 k] fun _ ↦ 0 := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact pdeParamDeriv3_eq_zero hI hk' hu hV1 hV2 hV3 hres z
  rw [← hd'.deriv, hev.deriv_eq, deriv_const]

/-- Differentiating `pdeParamDeriv1 = 0` in `z` yields `∂_k(L(0) û_z) = 0`. -/
theorem pdeParamDeriv1_derivZ_eq_zero {σ : ℝ} {V' V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z : ℝ) :
    rescaledLinOp σ k V'' (û k) (familyMixedDeriv û 1 1 k) z +
      4 * k ^ 3 * familyMixedDeriv û 0 5 k z + 2 * σ * k * familyMixedDeriv û 0 3 k z +
      V''' (û k z) * familyMixedDeriv û 1 0 k z * familyMixedDeriv û 0 1 k z = 0 := by
  let dz (n m : ℕ) := hasDerivAt_familyMixedDeriv_snd (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  have d00 : HasDerivAt (û k) (familyMixedDeriv û 0 1 k z) z := by
    simpa [familyMixedDeriv_def] using dz 0 0
  have hd := ((((dz 1 4).const_mul (k ^ 4)).fun_add ((dz 1 2).const_mul (σ * k ^ 2))).fun_add
    (((hV2 (û k z)).comp z d00).fun_mul (dz 1 0))).fun_add
    (((dz 0 4).const_mul (4 * k ^ 3)).fun_add ((dz 0 2).const_mul (2 * σ * k)))
  have hd' : HasDerivAt (pdeParamDeriv1 σ k V'' û)
      (rescaledLinOp σ k V'' (û k) (familyMixedDeriv û 1 1 k) z +
        4 * k ^ 3 * familyMixedDeriv û 0 5 k z + 2 * σ * k * familyMixedDeriv û 0 3 k z +
        V''' (û k z) * familyMixedDeriv û 1 0 k z * familyMixedDeriv û 0 1 k z) z := by
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, pdeParamDeriv1_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
      ring
    · simp only [Function.comp_apply, rescaledLinOp_apply, familyMixedDeriv_deriv_iteratedDeriv]
      ring
  have hzero : deriv (pdeParamDeriv1 σ k V'' û) z = 0 := by
    rw [show pdeParamDeriv1 σ k V'' û = fun _ ↦ 0 from
      funext (pdeParamDeriv1_eq_zero hI hk hu hV1 hres), deriv_const]
  exact hd'.deriv.symm.trans hzero

/-- Differentiating `pdeParamDeriv2 = 0` in `z` yields `∂_k²(L(0) û_z) = 0`. -/
theorem pdeParamDeriv2_derivZ_eq_zero {σ : ℝ} {V' V'' V''' V'''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z : ℝ) :
    rescaledLinOp σ k V'' (û k) (familyMixedDeriv û 2 1 k) z +
      8 * k ^ 3 * familyMixedDeriv û 1 5 k z + 4 * σ * k * familyMixedDeriv û 1 3 k z +
      12 * k ^ 2 * familyMixedDeriv û 0 5 k z + 2 * σ * familyMixedDeriv û 0 3 k z +
      V'''' (û k z) * familyMixedDeriv û 1 0 k z ^ 2 * familyMixedDeriv û 0 1 k z +
      V''' (û k z) * familyMixedDeriv û 2 0 k z * familyMixedDeriv û 0 1 k z +
      2 * V''' (û k z) * familyMixedDeriv û 1 0 k z * familyMixedDeriv û 1 1 k z = 0 := by
  let dz (n m : ℕ) := hasDerivAt_familyMixedDeriv_snd (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  have d00 : HasDerivAt (û k) (familyMixedDeriv û 0 1 k z) z := by
    simpa [familyMixedDeriv_def] using dz 0 0
  have hd := (((((dz 2 4).const_mul (k ^ 4)).fun_add ((dz 2 2).const_mul (σ * k ^ 2))).fun_add
    (((hV2 (û k z)).comp z d00).fun_mul (dz 2 0))).fun_add
    (((dz 1 4).const_mul (8 * k ^ 3)).fun_add ((dz 1 2).const_mul (4 * σ * k)))).fun_add
    (((dz 0 4).const_mul (12 * k ^ 2)).fun_add ((dz 0 2).const_mul (2 * σ))) |>.fun_add
    (((hV3 (û k z)).comp z d00).fun_mul ((dz 1 0).fun_pow 2))
  have hd' : HasDerivAt (pdeParamDeriv2 σ k V'' V''' û)
      (rescaledLinOp σ k V'' (û k) (familyMixedDeriv û 2 1 k) z +
        8 * k ^ 3 * familyMixedDeriv û 1 5 k z + 4 * σ * k * familyMixedDeriv û 1 3 k z +
        12 * k ^ 2 * familyMixedDeriv û 0 5 k z + 2 * σ * familyMixedDeriv û 0 3 k z +
        V'''' (û k z) * familyMixedDeriv û 1 0 k z ^ 2 * familyMixedDeriv û 0 1 k z +
        V''' (û k z) * familyMixedDeriv û 2 0 k z * familyMixedDeriv û 0 1 k z +
        2 * V''' (û k z) * familyMixedDeriv û 1 0 k z * familyMixedDeriv û 1 1 k z) z := by
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, pdeParamDeriv2_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv]
      ring
    · simp only [Function.comp_apply, rescaledLinOp_apply, familyMixedDeriv_deriv_iteratedDeriv]
      ring
  have hzero : deriv (pdeParamDeriv2 σ k V'' V''' û) z = 0 := by
    rw [show pdeParamDeriv2 σ k V'' V''' û = fun _ ↦ 0 from
      funext (pdeParamDeriv2_eq_zero hI hk hu hV1 hV2 hres), deriv_const]
  exact hd'.deriv.symm.trans hzero

/-- Right-hand forcing `rhs_{ξ₃} = -(M₁ û_k + M₂ û_z)` of the `O(ε²)` / `ξ₃` equation. -/
noncomputable def xi3Forcing (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  -(4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z + 6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z +
    2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z + σ * familyMixedDeriv û 0 1 k₀ z)

theorem xi3Forcing_def (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) :
    xi3Forcing σ k₀ û = fun z ↦
      -(4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z + 6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z + σ * familyMixedDeriv û 0 1 k₀ z) := by rfl

@[simp] theorem xi3Forcing_apply (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) :
    xi3Forcing σ k₀ û z =
      -(4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z + 6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z + σ * familyMixedDeriv û 0 1 k₀ z) := by rfl

/-- Parameter derivative `∂_k(rhs_{ξ₃})` appearing in the `O(ε³)` / `(ξ₃)_k` equation. -/
noncomputable def xi3ForcingParamDeriv (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  -(4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z + 18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z +
    12 * k₀ * familyMixedDeriv û 0 3 k₀ z + 2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z +
    3 * σ * familyMixedDeriv û 1 1 k₀ z)

theorem xi3ForcingParamDeriv_def (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) :
    xi3ForcingParamDeriv σ k₀ û = fun z ↦
      -(4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z + 18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z +
        12 * k₀ * familyMixedDeriv û 0 3 k₀ z + 2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z +
        3 * σ * familyMixedDeriv û 1 1 k₀ z) := by rfl

@[simp] theorem xi3ForcingParamDeriv_apply (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (z : ℝ) :
    xi3ForcingParamDeriv σ k₀ û z =
      -(4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z + 18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z +
        12 * k₀ * familyMixedDeriv û 0 3 k₀ z + 2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z +
        3 * σ * familyMixedDeriv û 1 1 k₀ z) := by rfl

/-- Residual of the `k`-differentiated `ξ₃` equation `∂_k(L(0) ξ₃ - rhs_{ξ₃})`. -/
noncomputable def xi3DerivResidual (σ k₀ : ℝ) (V'' V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) (z : ℝ) : ℝ :=
  rescaledLinOp σ k₀ V'' (û k₀) ξ₃k z + 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃ z +
    2 * σ * k₀ * iteratedDeriv 2 ξ₃ z + V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃ z -
    xi3ForcingParamDeriv σ k₀ û z

theorem xi3DerivResidual_def (σ k₀ : ℝ) (V'' V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) :
    xi3DerivResidual σ k₀ V'' V''' û ξ₃ ξ₃k = fun z ↦
      rescaledLinOp σ k₀ V'' (û k₀) ξ₃k z + 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃ z +
        2 * σ * k₀ * iteratedDeriv 2 ξ₃ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃ z -
        xi3ForcingParamDeriv σ k₀ û z := by rfl

@[simp] theorem xi3DerivResidual_apply (σ k₀ : ℝ) (V'' V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) (z : ℝ) :
    xi3DerivResidual σ k₀ V'' V''' û ξ₃ ξ₃k z =
      rescaledLinOp σ k₀ V'' (û k₀) ξ₃k z + 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃ z +
        2 * σ * k₀ * iteratedDeriv 2 ξ₃ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃ z -
        xi3ForcingParamDeriv σ k₀ û z := by rfl

private lemma ii_prod {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun z ↦ f z * g z) volume 0 (2 * Real.pi) :=
  (hf.mul hg).intervalIntegrable _ _

private lemma ii_mul_const {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun z ↦ f z * (c * g z)) volume 0 (2 * Real.pi) :=
  (hf.mul (continuous_const.mul hg)).intervalIntegrable _ _

private lemma ii_const_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun z ↦ (c * f z) * g z) volume 0 (2 * Real.pi) :=
  ((continuous_const.mul hf).mul hg).intervalIntegrable _ _

private lemma ii_mul_add {a b c : ℝ → ℝ}
    (hab : IntervalIntegrable (fun z ↦ a z * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun z ↦ a z * (b z + c z)) volume 0 (2 * Real.pi) := by
  rw [show (fun z ↦ a z * (b z + c z)) = fun z ↦ a z * b z + a z * c z from
    funext fun z ↦ mul_add _ _ _]
  exact hab.add hac

/-- The `O(ε²)` Fredholm pairing `⟪û_z, -rhs_{ξ₃}⟫` equals `actionDeriv1`. -/
theorem periodicInnerProd_uz_neg_xi3Forcing_eq_actionDeriv1 {N : ℕ} {σ k₀ : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ N (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) (hN : 5 ≤ N) :
    periodicInnerProd (deriv (û k₀)) (fun z ↦ -xi3Forcing σ k₀ û z) = actionDeriv1 σ k₀ û := by
  have c01 := (contDiff_familyMixedDeriv_slice hI hk hu (r := 0) (n := 0) (m := 1)
    (by omega)).continuous
  have c11 := (contDiff_familyMixedDeriv_slice hI hk hu (r := 0) (n := 1) (m := 1)
    (by omega)).continuous
  have c03 := (contDiff_familyMixedDeriv_slice hI hk hu (r := 0) (n := 0) (m := 3)
    (by omega)).continuous
  have c13 := (contDiff_familyMixedDeriv_slice hI hk hu (r := 0) (n := 1) (m := 3)
    (by omega)).continuous
  have i1 := ii_mul_const c01 c13 (4 * k₀ ^ 3)
  have i2 := ii_mul_const c01 c03 (6 * k₀ ^ 2)
  have i3 := ii_mul_const c01 c11 (2 * σ * k₀)
  have i4 := ii_mul_const c01 c01 σ
  have hfn : (fun z ↦ -xi3Forcing σ k₀ û z) = fun z ↦
      ((4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z + 6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z) +
        2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z) + σ * familyMixedDeriv û 0 1 k₀ z :=
    funext fun z ↦ by simp only [xi3Forcing_apply]; ring
  rw [show deriv (û k₀) = familyMixedDeriv û 0 1 k₀ from
      funext fun z ↦ (familyMixedDeriv_zero_one û k₀ z).symm, hfn,
    periodicInnerProd_add_right (ii_mul_add (ii_mul_add i1 i2) i3) i4,
    periodicInnerProd_add_right (ii_mul_add i1 i2) i3, periodicInnerProd_add_right i1 i2,
    periodicInnerProd_smul_right, periodicInnerProd_smul_right,
    periodicInnerProd_smul_right, periodicInnerProd_smul_right,
    periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 0) (m₁ := 1) (n₂ := 1) (m₂ := 2)
      hI hk hu hper (by omega) (by omega),
    periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 0) (m₁ := 1) (n₂ := 0) (m₂ := 2)
      hI hk hu hper (by omega) (by omega),
    actionDeriv1_eq_periodicInnerProd hI hk hu (by omega)]
  ring

/-- The `O(ε³)` pairing `⟪û_z, xi3DerivResidual⟫` equals `actionDeriv2` whenever
`L(0) ξ₃ = rhs_{ξ₃}`. -/
theorem periodicInnerProd_uz_xi3DerivResidual_eq_actionDeriv2 {σ k₀ : ℝ}
    {V' V'' V''' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {ξ₃ ξ₃k : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z) :
    periodicInnerProd (deriv (û k₀)) (xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1) =
      actionDeriv2 σ k₀ û := by
  let sl (n m r : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := r) (n := n) (m := m) le_rfl
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk hu
  have hVppC : Continuous fun z ↦ V'' (û k₀ z) :=
    (continuous_iff_continuousAt.2 fun y ↦ (hV2 y).continuousAt).comp hu0.continuous
  have hL11C : Continuous (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀)) :=
    ((continuous_const.mul ((sl 1 1 4).continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul ((sl 1 1 4).continuous_iteratedDeriv 2 (by norm_num)))).add
      (hVppC.mul (sl 1 1 4).continuous)
  have hξ₃4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξ₃k4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hLξkC : Continuous (rescaledLinOp σ k₀ V'' (û k₀) ξ₃k.1) :=
    ((continuous_const.mul (hξ₃k4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξ₃k4.continuous_iteratedDeriv 2 (by norm_num)))).add
      (hVppC.mul hξ₃k4.continuous)
  have c01 := (sl 0 1 0).continuous; have c11 := (sl 1 1 0).continuous
  have c21 := (sl 2 1 0).continuous; have c03 := (sl 0 3 0).continuous
  have c13 := (sl 1 3 0).continuous; have c23 := (sl 2 3 0).continuous
  have c05 := (sl 0 5 0).continuous
  have hsplit : periodicInnerProd (deriv (û k₀))
        (xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1) =
      periodicInnerProd (familyMixedDeriv û 0 1 k₀) (rescaledLinOp σ k₀ V'' (û k₀) ξ₃k.1) +
      4 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (iteratedDeriv 4 ξ₃.1) +
      2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (iteratedDeriv 2 ξ₃.1) -
      periodicInnerProd (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀)) ξ₃.1 -
      4 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 0 5 k₀) ξ₃.1 -
      2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 0 3 k₀) ξ₃.1 +
      periodicInnerProd (familyMixedDeriv û 0 1 k₀) (fun z ↦ -xi3ForcingParamDeriv σ k₀ û z) := by
    have iL := ii_prod c01 hLξkC
    have i4 := ii_mul_const c01 (hξ₃4.continuous_iteratedDeriv 4 le_rfl) (4 * k₀ ^ 3)
    have i2 := ii_mul_const c01 (hξ₃4.continuous_iteratedDeriv 2 (by norm_num)) (2 * σ * k₀)
    have iL11 := ii_prod hL11C hξ₃4.continuous
    have i05 := ii_const_mul c05 hξ₃4.continuous (4 * k₀ ^ 3)
    have i03 := ii_const_mul c03 hξ₃4.continuous (2 * σ * k₀)
    have iP : IntervalIntegrable (fun z ↦ familyMixedDeriv û 0 1 k₀ z *
        (-xi3ForcingParamDeriv σ k₀ û z)) volume 0 (2 * Real.pi) := by
      refine (c01.mul ?_).intervalIntegrable _ _
      simp only [xi3ForcingParamDeriv_def, neg_neg]
      exact ((((continuous_const.mul c23).add (continuous_const.mul c13)).add
        (continuous_const.mul c03)).add (continuous_const.mul c21)).add
        (continuous_const.mul c11)
    have hpt : (fun z ↦ deriv (û k₀) z * xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z) =
        fun z ↦ (((((familyMixedDeriv û 0 1 k₀ z * rescaledLinOp σ k₀ V'' (û k₀) ξ₃k.1 z +
          familyMixedDeriv û 0 1 k₀ z * (4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z)) +
          familyMixedDeriv û 0 1 k₀ z * (2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z)) -
          rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀) z * ξ₃.1 z) -
          (4 * k₀ ^ 3 * familyMixedDeriv û 0 5 k₀ z) * ξ₃.1 z) -
          (2 * σ * k₀ * familyMixedDeriv û 0 3 k₀ z) * ξ₃.1 z) +
          familyMixedDeriv û 0 1 k₀ z * (-xi3ForcingParamDeriv σ k₀ û z) := by
      funext z; have h0 := pdeParamDeriv1_derivZ_eq_zero hI hk hu hV1 hV2 hres z
      rw [show deriv (û k₀) z = familyMixedDeriv û 0 1 k₀ z from
        (familyMixedDeriv_zero_one û k₀ z).symm, xi3DerivResidual_apply]
      linear_combination ξ₃.1 z * h0
    simp only [periodicInnerProd_apply]
    rw [hpt, intervalIntegral.integral_add (((((iL.add i4).add i2).sub iL11).sub i05).sub i03) iP,
      intervalIntegral.integral_sub ((((iL.add i4).add i2).sub iL11).sub i05) i03,
      intervalIntegral.integral_sub (((iL.add i4).add i2).sub iL11) i05,
      intervalIntegral.integral_sub ((iL.add i4).add i2) iL11,
      intervalIntegral.integral_add (iL.add i4) i2, intervalIntegral.integral_add iL i4]
    simp only [mul_left_comm (familyMixedDeriv û 0 1 k₀ _), mul_assoc,
      intervalIntegral.integral_const_mul]; ring
  have hL0 : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
      (rescaledLinOp σ k₀ V'' (û k₀) ξ₃k.1) = 0 := by
    have hL0u : rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 0 1 k₀) = fun _ ↦ 0 :=
      funext fun z ↦ by
        rw [show familyMixedDeriv û 0 1 k₀ = deriv (û k₀) from
          funext fun w ↦ familyMixedDeriv_zero_one û k₀ w]
        exact rescaledLinOp_deriv_eq_zero (hu0.of_le (by simp)) hV1 (hres k₀ hk) z
    rw [← periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 0 1 hk)
      (smoothPeriodic_periodic ξ₃k) (sl 0 1 4) hξ₃k4 hVppC, hL0u]
    simp [periodicInnerProd_apply]
  have hibp4 : periodicInnerProd (familyMixedDeriv û 0 1 k₀) (iteratedDeriv 4 ξ₃.1) =
      periodicInnerProd (familyMixedDeriv û 0 5 k₀) ξ₃.1 := by
    rw [← periodicInnerProd_iteratedDeriv4_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₃) (sl 0 1 4) hξ₃4,
      show iteratedDeriv 4 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 5 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv û k₀ z]
  have hibp2 : periodicInnerProd (familyMixedDeriv û 0 1 k₀) (iteratedDeriv 2 ξ₃.1) =
      periodicInnerProd (familyMixedDeriv û 0 3 k₀) ξ₃.1 := by
    rw [← periodicInnerProd_iteratedDeriv2_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 0 1 4).of_le (by norm_num))
        (hξ₃4.of_le (by norm_num)),
      show iteratedDeriv 2 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 3 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv û k₀ z]
  have hL11 : periodicInnerProd (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀)) ξ₃.1 =
      periodicInnerProd (familyMixedDeriv û 1 1 k₀) (xi3Forcing σ k₀ û) := by
    rw [periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 1 1 hk)
      (smoothPeriodic_periodic ξ₃) (sl 1 1 4) hξ₃4 hVppC,
      show rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 = xi3Forcing σ k₀ û from funext hξ₃]
  have hu5 : ContDiffOn ℝ (5 : ℕ) (Function.uncurry û) (I ×ˢ Set.univ) := hu.of_le (by simp)
  have hF1 : -periodicInnerProd (familyMixedDeriv û 1 1 k₀) (xi3Forcing σ k₀ û) =
      4 * k₀ ^ 3 * (-periodicInnerProd (familyMixedDeriv û 1 2 k₀) (familyMixedDeriv û 1 2 k₀)) +
      6 * k₀ ^ 2 * (-periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 1 2 k₀)) +
      2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 1 1 k₀) (familyMixedDeriv û 1 1 k₀) +
      σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 1 k₀) := by
    have k1 := ii_mul_const c11 c13 (4 * k₀ ^ 3); have k2 := ii_mul_const c11 c03 (6 * k₀ ^ 2)
    have k3 := ii_mul_const c11 c11 (2 * σ * k₀); have k4 := ii_mul_const c11 c01 σ
    rw [← periodicInnerProd_neg_right,
      show (fun z ↦ -xi3Forcing σ k₀ û z) = fun z ↦
        ((4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z + 6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z) +
          2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z) + σ * familyMixedDeriv û 0 1 k₀ z from
        funext fun z ↦ by simp only [xi3Forcing_apply]; ring,
      periodicInnerProd_add_right (ii_mul_add (ii_mul_add k1 k2) k3) k4,
      periodicInnerProd_add_right (ii_mul_add k1 k2) k3, periodicInnerProd_add_right k1 k2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 1) (m₁ := 1) (n₂ := 1) (m₂ := 2)
        hI hk hu5 hper (by omega) (by omega),
      periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 1) (m₁ := 1) (n₂ := 0) (m₂ := 2)
        hI hk hu5 hper (by omega) (by omega),
      periodicInnerProd_comm (familyMixedDeriv û 1 2 k₀) (familyMixedDeriv û 0 2 k₀),
      periodicInnerProd_comm (familyMixedDeriv û 1 1 k₀) (familyMixedDeriv û 0 1 k₀)]
  have hP1 : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ -xi3ForcingParamDeriv σ k₀ û z) =
      4 * k₀ ^ 3 * (-periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 2 2 k₀)) +
      18 * k₀ ^ 2 * (-periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 1 2 k₀)) +
      12 * k₀ * (-periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 0 2 k₀)) +
      2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 1 k₀) +
      3 * σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 1 k₀) := by
    have m1 := ii_mul_const c01 c23 (4 * k₀ ^ 3); have m2 := ii_mul_const c01 c13 (18 * k₀ ^ 2)
    have m3 := ii_mul_const c01 c03 (12 * k₀); have m4 := ii_mul_const c01 c21 (2 * σ * k₀)
    have m5 := ii_mul_const c01 c11 (3 * σ)
    rw [show (fun z ↦ -xi3ForcingParamDeriv σ k₀ û z) = fun z ↦
        (((4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z +
          18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z) +
          12 * k₀ * familyMixedDeriv û 0 3 k₀ z) +
          2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z) +
          3 * σ * familyMixedDeriv û 1 1 k₀ z from
        funext fun z ↦ by simp only [xi3ForcingParamDeriv_apply]; ring,
      periodicInnerProd_add_right (ii_mul_add (ii_mul_add (ii_mul_add m1 m2) m3) m4) m5,
      periodicInnerProd_add_right (ii_mul_add (ii_mul_add m1 m2) m3) m4,
      periodicInnerProd_add_right (ii_mul_add m1 m2) m3, periodicInnerProd_add_right m1 m2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 0) (m₁ := 1) (n₂ := 2) (m₂ := 2)
        hI hk hu5 hper (by omega) (by omega),
      periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 0) (m₁ := 1) (n₂ := 1) (m₂ := 2)
        hI hk hu5 hper (by omega) (by omega),
      periodicInnerProd_familyMixedDeriv_deriv_right (n₁ := 0) (m₁ := 1) (n₂ := 0) (m₂ := 2)
        hI hk hu5 hper (by omega) (by omega)]
  rw [hsplit, hL0, hibp4, hibp2, hL11, hP1,
    actionDeriv2_eq_periodicInnerProd hI hk hu5 (by omega)]
  linear_combination hF1

/-- Fredholm solvability of the `O(ε³)` `(ξ₃)_k` equation (`xi3DerivResidual = 0`) holds
iff `actionDeriv2 = 0`. -/
theorem xi3Deriv_solvable_iff_actionDeriv2_eq_zero {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) (hk0 : k₀ ≠ 0) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ContDiff ℝ ∞ V''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)})
    (huz : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    {ξ₃ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z) :
    (∃ ξ₃k : SmoothPeriodic, ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) ↔
      actionDeriv2 σ k₀ û = 0 := by
  let sl (n m : ℕ) : ContDiff ℝ ∞ (familyMixedDeriv û n m k₀) := contDiff_infty.2 fun r ↦
    contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp)) (r := r) (n := n) (m := m) le_rfl
  let rhsFun : ℝ → ℝ := fun z ↦ -(4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z +
    2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z +
    V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z - xi3ForcingParamDeriv σ k₀ û z)
  have hrhs_cd : ContDiff ℝ ∞ rhsFun := by
    have c4 : ContDiff ℝ ∞ (iteratedDeriv 4 ξ₃.1) := contDiff_infty.2 fun n ↦
      contDiff_iteratedDeriv_of_le (k := 4) (m := n) (smoothPeriodic_contDiff_nat ξ₃ (n + 4))
    have c2 : ContDiff ℝ ∞ (iteratedDeriv 2 ξ₃.1) := contDiff_infty.2 fun n ↦
      contDiff_iteratedDeriv_of_le (k := 2) (m := n) (smoothPeriodic_contDiff_nat ξ₃ (n + 2))
    have cP : ContDiff ℝ ∞ (xi3ForcingParamDeriv σ k₀ û) := by
      simp only [xi3ForcingParamDeriv_def]
      exact (((((contDiff_const.mul (sl 2 3)).add (contDiff_const.mul (sl 1 3))).add
        (contDiff_const.mul (sl 0 3))).add (contDiff_const.mul (sl 2 1))).add
        (contDiff_const.mul (sl 1 1))).neg
    exact ((((contDiff_const.mul c4).add (contDiff_const.mul c2)).add
      (((hV3.comp (contDiff_slice_fst hk hu)).mul (sl 1 0)).mul
        (smoothPeriodic_contDiff ξ₃))).sub cP).neg
  have hrhs_per : Function.Periodic rhsFun (2 * Real.pi) := fun z ↦ by
    have pξ := smoothPeriodic_periodic ξ₃
    simp only [rhsFun, xi3ForcingParamDeriv_apply]
    rw [periodic_iteratedDeriv pξ 4 z, periodic_iteratedDeriv pξ 2 z, hper k₀ hk z,
      familyMixedDeriv_periodic hI hper 1 0 hk z, pξ z,
      familyMixedDeriv_periodic hI hper 2 3 hk z, familyMixedDeriv_periodic hI hper 1 3 hk z,
      familyMixedDeriv_periodic hI hper 0 3 hk z, familyMixedDeriv_periodic hI hper 2 1 hk z,
      familyMixedDeriv_periodic hI hper 1 1 hk z]
  let rhs : SmoothPeriodic := ⟨rhsFun, mem_smoothPeriodic.mpr ⟨hrhs_cd, hrhs_per⟩⟩
  have hiff : (∃ ξ₃k : SmoothPeriodic, ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) ↔
      rhs ∈ LinearMap.range (floquetPencilCoeff σ k₀ Vpp 0) := by
    constructor
    · rintro ⟨ξ₃k, hξ⟩; refine ⟨ξ₃k, ?_⟩; ext z; have h0 := hξ z
      rw [xi3DerivResidual_apply, rescaledLinOp_eq_floquetPencilCoeff hVpp] at h0
      dsimp only [rhs, rhsFun]; linarith
    · rintro ⟨ξ₃k, hξ⟩; refine ⟨ξ₃k, fun z ↦ ?_⟩
      have h0 := congrFun (congrArg Subtype.val hξ) z; dsimp only [rhs, rhsFun] at h0
      rw [xi3DerivResidual_apply, rescaledLinOp_eq_floquetPencilCoeff hVpp]; linarith
  rw [hiff, fredholm_alternative_fourthOrderPeriodic hk0 huz hker rhs, periodicBilinForm_apply]
  have hzero := periodicInnerProd_uz_xi3DerivResidual_eq_actionDeriv2 hI hk hu hV1 hV2 hper hres
    (ξ₃k := 0) hξ₃
  have hrhs_eq : xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 (0 : SmoothPeriodic).1 =
      fun z ↦ -rhs.1 z := funext fun z ↦ by
    have hz4 : iteratedDeriv 4 (0 : ℝ → ℝ) z = 0 := by
      rw [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, iteratedDeriv_const]; simp
    have hz2 : iteratedDeriv 2 (0 : ℝ → ℝ) z = 0 := by
      rw [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, iteratedDeriv_const]; simp
    simp only [xi3DerivResidual_apply, rescaledLinOp_apply, ZeroMemClass.coe_zero, Pi.zero_apply,
      hz4, hz2, mul_zero, add_zero, rhs, rhsFun]; ring
  rw [hrhs_eq, periodicInnerProd_neg_right] at hzero
  have hpair : periodicInnerProd (periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 rhs.1 =
      -actionDeriv2 σ k₀ û := by
    have heq : (periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 = deriv (û k₀) :=
      funext fun z ↦ by
        rw [periodicDerivOp_apply]
        exact congrArg (deriv · z) (funext (smoothPeriodicSlice_apply hk hu hper))
    rw [heq]; linarith
  rw [hpair, neg_eq_zero]

/-- Differentiating a smooth `k`-dependent solution family `ξ₃` of `L(0) ξ₃ = rhs_{ξ₃}` in `k`
yields a solution `ξ₃k = ∂_k ξ₃` of `xi3DerivResidual = 0`. -/
theorem smoothParamDeriv_solves_xi3Deriv {σ k₀ : ℝ} {V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û ξ₃ : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hξ₃_cd : ContDiffOn ℝ ∞ (Function.uncurry ξ₃) (I ×ˢ Set.univ))
    (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hξ₃_per : ∀ k' ∈ I, Function.Periodic (ξ₃ k') (2 * Real.pi))
    (hξ₃_sol : ∀ k' ∈ I, ∀ z, rescaledLinOp σ k' V'' (û k') (ξ₃ k') z = xi3Forcing σ k' û z)
    (z : ℝ) :
    xi3DerivResidual σ k₀ V'' V''' û (ξ₃ k₀)
      (smoothPeriodicParamDeriv hI hk hξ₃_cd hξ₃_per).1 z = 0 := by
  let dku (n m : ℕ) := hasDerivAt_familyMixedDeriv_fst (n := n) (m := m) hI hk
    (hu.of_le (by simp)) le_rfl (z := z)
  let dkξ (n m : ℕ) := hasDerivAt_familyMixedDeriv_fst (n := n) (m := m) hI hk
    (hξ₃_cd.of_le (by simp)) le_rfl (z := z)
  have du0 : HasDerivAt (fun k' ↦ û k' z) (familyMixedDeriv û 1 0 k₀ z) k₀ := by
    simpa [familyMixedDeriv_def] using dku 0 0
  have dξ0 : HasDerivAt (fun k' ↦ ξ₃ k' z) (familyMixedDeriv ξ₃ 1 0 k₀ z) k₀ := by
    simpa [familyMixedDeriv_def] using dkξ 0 0
  have hdL := ((((hasDerivAt_id k₀).fun_pow 4).fun_mul (dkξ 0 4)).fun_add
    ((((hasDerivAt_id k₀).fun_pow 2).const_mul σ).fun_mul (dkξ 0 2))).fun_add
    (((hV2 (û k₀ z)).comp k₀ du0).fun_mul dξ0)
  have hdL' : HasDerivAt (fun k' ↦ rescaledLinOp σ k' V'' (û k') (ξ₃ k') z)
      (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv ξ₃ 1 0 k₀) z +
        4 * k₀ ^ 3 * iteratedDeriv 4 (ξ₃ k₀) z + 2 * σ * k₀ * iteratedDeriv 2 (ξ₃ k₀) z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃ k₀ z) k₀ := by
    refine (hdL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦ ?_)).congr_deriv ?_
    · simp only [id_eq, Function.comp_apply, rescaledLinOp_apply, familyMixedDeriv_zero_fst]
    · simp only [id_eq, Function.comp_apply, rescaledLinOp_apply,
        familyMixedDeriv_deriv_iteratedDeriv, familyMixedDeriv_zero_fst]; ring
  have hdR : HasDerivAt (fun k' ↦ xi3Forcing σ k' û z) (xi3ForcingParamDeriv σ k₀ û z) k₀ := by
    have h1 := (((hasDerivAt_id k₀).fun_pow 3).const_mul (4 : ℝ)).fun_mul (dku 1 3)
    have h2 := (((hasDerivAt_id k₀).fun_pow 2).const_mul (6 : ℝ)).fun_mul (dku 0 3)
    have h3 := ((hasDerivAt_id k₀).const_mul (2 * σ)).fun_mul (dku 1 1)
    have h4 := (dku 0 1).const_mul σ
    refine (((h1.fun_add h2).fun_add h3).fun_add h4).neg.congr_deriv ?_
    simp only [id_eq, xi3ForcingParamDeriv_apply]; ring
  have hev : (fun k' ↦ rescaledLinOp σ k' V'' (û k') (ξ₃ k') z - xi3Forcing σ k' û z) =ᶠ[𝓝 k₀]
      fun _ ↦ 0 := by
    filter_upwards [hI.mem_nhds hk] with k' hk'; exact sub_eq_zero.mpr (hξ₃_sol k' hk' z)
  have hz : deriv (fun k' ↦ rescaledLinOp σ k' V'' (û k') (ξ₃ k') z -
      xi3Forcing σ k' û z) k₀ = 0 := by rw [hev.deriv_eq, deriv_const]
  rw [← hz, (hdL'.fun_sub hdR).deriv]; simp only [xi3DerivResidual_apply]
  have eeq : (smoothPeriodicParamDeriv hI hk hξ₃_cd hξ₃_per).1 = familyMixedDeriv ξ₃ 1 0 k₀ :=
    funext fun w ↦ by
      simp only [smoothPeriodicParamDeriv_apply, familyMixedDeriv_def, iteratedDeriv_zero,
        Function.iterate_one]
  rw [eeq]

end PDEParamDerivatives

end Papers.arxiv_2602_05680

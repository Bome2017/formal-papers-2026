module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_06897.Gramians

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Performance Metrics and First-Order Effects of Nodal Impulse Inputs

This module formalizes the continuous- and discrete-time infinite- and finite-horizon edge-flow
performance metrics from Section II and the first-order nodal impulse analysis from Section III-A
of Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks" (`arXiv:2609.06897`).

## Main declarations

- Section II metrics: `contInfH2NormSq`, `contInfHInfGain`, `contFiniteJ2`, `discFiniteJ2`,
  `contFiniteJInfFlow`, `discFiniteJInfFlow`, their nonnegativity lemmas,
  `exists_mem_Icc_abs_eq_sSup_of_continuousOn`, `edgeFlowVec_contImpulseState_apply`, and
  `edgeFlowVec_discImpulseState_apply`.
- Theorem 2: `hasDerivAt_contImpulseState_input`, `deriv_contImpulseState_input`,
  `hasDerivAt_contImpulseFlow_input`, `deriv_contImpulseFlow_input`,
  `integral_sq_deriv_contImpulseState`, `integral_sq_deriv_contImpulseFlow`,
  `integrableOn_sq_deriv_contImpulseState`, `integral_Ioi_sq_deriv_contImpulseState`,
  `integrableOn_sq_deriv_contImpulseFlow`, `integral_Ioi_sq_deriv_contImpulseFlow`,
  `hasDerivAt_discImpulseState_input`, `deriv_discImpulseState_input`,
  `hasDerivAt_discImpulseFlow_input`, `deriv_discImpulseFlow_input`,
  `sum_sq_deriv_discImpulseState`, `sum_sq_deriv_discImpulseFlow`,
  `summable_sq_deriv_discImpulseState`, `tsum_sq_deriv_discImpulseState`,
  `summable_sq_deriv_discImpulseFlow`, `tsum_sq_deriv_discImpulseFlow`.
- Corollary 3: `rel_integral_sq_deriv_contImpulseFlow`, `rel_sum_sq_deriv_discImpulseFlow`,
  `rel_integral_Ioi_sq_deriv_contImpulseFlow`, `rel_tsum_sq_deriv_discImpulseFlow`.
- Theorem 4: `cont_J2_impulse_eq`, `cont_J2_eq_Jinf_impulse`, `disc_J2_impulse_eq`,
  `disc_J2_eq_Jinf_impulse`, `cont_J2_vec_impulse_eq`, `cont_J2_vec_eq_Jinf_impulse`,
  `disc_J2_vec_impulse_eq`, `disc_J2_vec_eq_Jinf_impulse`, `contInfH2NormSq_impulse_eq`,
  `contInfH2NormSq_eq_Hinf_impulse`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2609.06897`):
- `\label{performance-metrics-inf}`, `\label{performance-metrics}`: `contInfH2NormSq`,
  `contInfHInfGain`, `contFiniteJ2`, `discFiniteJ2`, `contFiniteJInfFlow`, `discFiniteJInfFlow`.
- `\label{thm-first-order-effects-impulse}`: `integral_sq_deriv_contImpulseState`,
  `integral_sq_deriv_contImpulseFlow`, `integral_Ioi_sq_deriv_contImpulseState`,
  `integral_Ioi_sq_deriv_contImpulseFlow`, `sum_sq_deriv_discImpulseState`,
  `sum_sq_deriv_discImpulseFlow`, `tsum_sq_deriv_discImpulseState`,
  `tsum_sq_deriv_discImpulseFlow`.
- `\label{corollary-first-order-effects}`: `rel_integral_sq_deriv_contImpulseFlow`,
  `rel_sum_sq_deriv_discImpulseFlow`, `rel_integral_Ioi_sq_deriv_contImpulseFlow`,
  `rel_tsum_sq_deriv_discImpulseFlow`.
- `\label{h2-hinf-1}`: `cont_J2_impulse_eq`, `cont_J2_eq_Jinf_impulse`, `disc_J2_impulse_eq`,
  `disc_J2_eq_Jinf_impulse`, `cont_J2_vec_impulse_eq`, `cont_J2_vec_eq_Jinf_impulse`,
  `disc_J2_vec_impulse_eq`, `disc_J2_vec_eq_Jinf_impulse`, `contInfH2NormSq_impulse_eq`,
  `contInfH2NormSq_eq_Hinf_impulse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06897

open Filter MeasureTheory
open scoped Matrix Topology Matrix.Norms.L2Operator

/-! ### Section II: Performance metrics and stacked impulse flows -/

section PerformanceMetrics

/-- Infinite-horizon continuous-time squared $\mathcal{H}_2$ metric
$\int_0^\infty y(t)^\top y(t)\,\mathrm{d}t$. -/
noncomputable def contInfH2NormSq {e : Type*} [Fintype e] (y : ℝ → e → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), y t ⬝ᵥ y t

/-- Definitional unfolding of `contInfH2NormSq`. -/
theorem contInfH2NormSq_def {e : Type*} [Fintype e] (y : ℝ → e → ℝ) :
    contInfH2NormSq y = ∫ t in Set.Ioi (0 : ℝ), y t ⬝ᵥ y t := by rfl

/-- Nonnegativity of `contInfH2NormSq`. -/
theorem contInfH2NormSq_nonneg {e : Type*} [Fintype e] (y : ℝ → e → ℝ) :
    0 ≤ contInfH2NormSq y := by
  rw [contInfH2NormSq_def]
  exact integral_nonneg fun t ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (y t l)

/-- Infinite-horizon continuous-time squared $\mathcal{H}_\infty$ gain
$\sup_{u \in L_2(0,\infty),\, \|u\|_2 > 0} \|Y u\|_2^2 / \|u\|_2^2$. -/
noncomputable def contInfHInfGain {e : Type*} [Fintype e] (Y : (ℝ → ℝ) → ℝ → e → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ u : ℝ → ℝ, IntegrableOn (fun t ↦ (u t) ^ 2) (Set.Ioi 0) ∧
    0 < ∫ t in Set.Ioi (0 : ℝ), (u t) ^ 2 ∧
    r = contInfH2NormSq (Y u) / ∫ t in Set.Ioi (0 : ℝ), (u t) ^ 2 }

/-- Definitional unfolding of `contInfHInfGain`. -/
theorem contInfHInfGain_def {e : Type*} [Fintype e] (Y : (ℝ → ℝ) → ℝ → e → ℝ) :
    contInfHInfGain Y =
      sSup { r : ℝ | ∃ u : ℝ → ℝ, IntegrableOn (fun t ↦ (u t) ^ 2) (Set.Ioi 0) ∧
        0 < ∫ t in Set.Ioi (0 : ℝ), (u t) ^ 2 ∧
        r = contInfH2NormSq (Y u) / ∫ t in Set.Ioi (0 : ℝ), (u t) ^ 2 } := by rfl

/-- Nonnegativity of `contInfHInfGain`. -/
theorem contInfHInfGain_nonneg {e : Type*} [Fintype e] (Y : (ℝ → ℝ) → ℝ → e → ℝ) :
    0 ≤ contInfHInfGain Y := by
  rw [contInfHInfGain_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨u, _, hu_pos, rfl⟩
  exact div_nonneg (contInfH2NormSq_nonneg (Y u)) hu_pos.le

/-- Finite-horizon continuous-time $\mathcal{J}_2^f$ metric
$\int_0^T y(t)^\top y(t)\,\mathrm{d}t$. -/
noncomputable def contFiniteJ2 {e : Type*} [Fintype e] (y : ℝ → e → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, y t ⬝ᵥ y t

/-- Definitional unfolding of `contFiniteJ2`. -/
theorem contFiniteJ2_def {e : Type*} [Fintype e] (y : ℝ → e → ℝ) (T : ℝ) :
    contFiniteJ2 y T = ∫ t in (0 : ℝ)..T, y t ⬝ᵥ y t := by rfl

/-- Nonnegativity of `contFiniteJ2` when `0 ≤ T`. -/
theorem contFiniteJ2_nonneg {e : Type*} [Fintype e] (y : ℝ → e → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ contFiniteJ2 y T := by
  rw [contFiniteJ2_def]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦
    Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (y t l)

/-- Finite-horizon discrete-time $\mathcal{J}_2^f$ metric $\sum_{t=0}^T y(t)^\top y(t)$. -/
def discFiniteJ2 {e : Type*} [Fintype e] (y : ℕ → e → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 0 T, y t ⬝ᵥ y t

/-- Definitional unfolding of `discFiniteJ2`. -/
theorem discFiniteJ2_def {e : Type*} [Fintype e] (y : ℕ → e → ℝ) (T : ℕ) :
    discFiniteJ2 y T = ∑ t ∈ Finset.Icc 0 T, y t ⬝ᵥ y t := by rfl

/-- Nonnegativity of `discFiniteJ2`. -/
theorem discFiniteJ2_nonneg {e : Type*} [Fintype e] (y : ℕ → e → ℝ) (T : ℕ) :
    0 ≤ discFiniteJ2 y T := by
  rw [discFiniteJ2_def]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (y t l)

/-- Finite-horizon continuous-time $\mathcal{J}_\infty^f$ flow metric
$\sum_l \sup_{t \in [0, T]} |y_l(t)|$. -/
noncomputable def contFiniteJInfFlow {e : Type*} [Fintype e] (y : ℝ → e → ℝ) (T : ℝ) : ℝ :=
  ∑ l : e, sSup ((fun t : ℝ ↦ |y t l|) '' Set.Icc 0 T)

/-- Definitional unfolding of `contFiniteJInfFlow`. -/
theorem contFiniteJInfFlow_def {e : Type*} [Fintype e] (y : ℝ → e → ℝ) (T : ℝ) :
    contFiniteJInfFlow y T = ∑ l : e, sSup ((fun t : ℝ ↦ |y t l|) '' Set.Icc 0 T) := by rfl

/-- Nonnegativity of `contFiniteJInfFlow`. -/
theorem contFiniteJInfFlow_nonneg {e : Type*} [Fintype e] (y : ℝ → e → ℝ) (T : ℝ) :
    0 ≤ contFiniteJInfFlow y T := by
  rw [contFiniteJInfFlow_def]
  refine Finset.sum_nonneg fun l _ ↦ Real.sSup_nonneg ?_
  rintro r ⟨t, _, rfl⟩; exact abs_nonneg _

/-- When `0 ≤ T` and each flow coordinate is continuous on `[0, T]`, each supremum term in
`contFiniteJInfFlow` is attained at some time `t ∈ Set.Icc 0 T`. -/
theorem exists_mem_Icc_abs_eq_sSup_of_continuousOn {e : Type*} {y : ℝ → e → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hy : ∀ l : e, ContinuousOn (fun t ↦ y t l) (Set.Icc 0 T)) (l : e) :
    ∃ t ∈ Set.Icc 0 T, |y t l| = sSup ((fun s : ℝ ↦ |y s l|) '' Set.Icc 0 T) := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := Set.nonempty_Icc.mpr hT
  have hcont : ContinuousOn (fun t : ℝ ↦ |y t l|) (Set.Icc 0 T) := (hy l).abs
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  exact ⟨t, ht, le_antisymm (le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨t, ht, rfl⟩)
    (csSup_le (hne.image _) fun r ⟨s, hs, hrs⟩ ↦ hrs ▸ hmax hs)⟩

/-- Finite-horizon discrete-time $\mathcal{J}_\infty^f$ flow metric
$\sum_l \max_{t \in \{0, \dots, T\}} |y_l(t)|$. -/
def discFiniteJInfFlow {e : Type*} [Fintype e] (y : ℕ → e → ℝ) (T : ℕ) : ℝ :=
  ∑ l : e, (Finset.Icc 0 T).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le T)) (fun t ↦ |y t l|)

/-- Definitional unfolding of `discFiniteJInfFlow`. -/
theorem discFiniteJInfFlow_def {e : Type*} [Fintype e] (y : ℕ → e → ℝ) (T : ℕ) :
    discFiniteJInfFlow y T =
      ∑ l : e,
        (Finset.Icc 0 T).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le T)) (fun t ↦ |y t l|) := by
  rfl

/-- Nonnegativity of `discFiniteJInfFlow`. -/
theorem discFiniteJInfFlow_nonneg {e : Type*} [Fintype e] (y : ℕ → e → ℝ) (T : ℕ) :
    0 ≤ discFiniteJInfFlow y T := by
  rw [discFiniteJInfFlow_def]
  refine Finset.sum_nonneg fun l _ ↦ le_trans (abs_nonneg (y 0 l)) ?_
  exact Finset.le_sup' (fun t ↦ |y t l|) (Finset.left_mem_Icc.mpr (Nat.zero_le T))

/-- Coordinate identification of `edgeFlowVec` on `contImpulseState` with `contImpulseFlow`. -/
theorem edgeFlowVec_contImpulseState_apply {n e : Type*} [Fintype n] [DecidableEq n]
    (edges : e → n × n) (α : e → ℝ) (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u t : ℝ) (l : e) :
    edgeFlowVec edges α (contImpulseState A k x₀ u t) l =
      contImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ u t := by
  rw [edgeFlowVec_apply, contImpulseFlow_def]

/-- Coordinate identification of `edgeFlowVec` on `discImpulseState` with `discImpulseFlow`. -/
theorem edgeFlowVec_discImpulseState_apply {n e : Type*} [Fintype n] [DecidableEq n]
    (edges : e → n × n) (α : e → ℝ) (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u : ℝ) (t : ℕ) (l : e) :
    edgeFlowVec edges α (discImpulseState A k x₀ u t) l =
      discImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ u t := by
  rw [edgeFlowVec_apply, discImpulseFlow_def]

end PerformanceMetrics

/-! ### Internal helpers -/

section Helpers

private lemma hasDerivAt_affine (a b u : ℝ) : HasDerivAt (fun x : ℝ ↦ a + b * x) b u := by
  simpa using (hasDerivAt_const u a).fun_add ((hasDerivAt_id u).const_mul b)

private lemma continuous_exp_smul_imp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_exp_smul_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i k : n) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) i k :=
  ((continuous_apply k).comp (continuous_apply i : Continuous fun M : Matrix n n ℝ ↦ M i)).comp
    (continuous_exp_smul_imp A)

private lemma sum_Icc_zero_sq_split (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 0 T, (if t = 0 then (0 : ℝ) else f (t - 1)) ^ 2 =
      ∑ p ∈ Finset.range T, f p ^ 2 := by
  have hsplit : Finset.Icc 0 T = insert 0 (Finset.Ico 1 (T + 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have heq : ∑ t ∈ Finset.Ico 1 (T + 1), (if t = 0 then (0 : ℝ) else f (t - 1)) ^ 2 =
      ∑ t ∈ Finset.Ico 1 (T + 1), f (t - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by have := (Finset.mem_Ico.mp ht).1; omega
    simp [ht0]
  rw [heq, Finset.sum_Ico_eq_sum_range]; simp

private def entryEvalCLM {n : Type*} (i j : n) : Matrix n n ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma summable_pow_entry_mul_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (k i j : n) :
    Summable (fun p : ℕ ↦ (A ^ p) i k * (A ^ p) j k) := by
  let Q : Matrix n n ℝ := Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1)
  refine ((entryEvalCLM i j).summable (hA.transpose.summable_steinSeries Q)).congr fun p ↦ ?_
  change ((Aᵀᵀ ^ p) * Q * (Aᵀ ^ p)) i j = (A ^ p) i k * (A ^ p) j k
  rw [Matrix.transpose_transpose, ← Matrix.transpose_pow]
  simp [Q, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, -Matrix.transpose_pow]

end Helpers

/-! ### Theorem 2: First-order effects of impulse inputs on states and edge flows -/

section Theorem2Impulse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact derivative of `contImpulseState A k x₀ u t i` with respect to `u` equals
$(e^{tA})_{ik}$. -/
theorem hasDerivAt_contImpulseState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u t : ℝ) (i : n) :
    HasDerivAt (fun w : ℝ ↦ contImpulseState A k x₀ w t i) (NormedSpace.exp (t • A) i k) u := by
  have heq : (fun w : ℝ ↦ contImpulseState A k x₀ w t i) =
      fun w : ℝ ↦ (NormedSpace.exp (t • A) *ᵥ x₀) i + NormedSpace.exp (t • A) i k * w := by
    funext w
    rw [contImpulseState_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]
  rw [heq]; exact hasDerivAt_affine _ _ u

/-- Value of `deriv (fun w ↦ contImpulseState A k x₀ w t i) u`. -/
@[simp]
theorem deriv_contImpulseState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u t : ℝ) (i : n) :
    deriv (fun w : ℝ ↦ contImpulseState A k x₀ w t i) u = NormedSpace.exp (t • A) i k :=
  (hasDerivAt_contImpulseState_input A k x₀ u t i).deriv

/-- Exact derivative of `contImpulseFlow A α i j k x₀ u t` with respect to `u` equals
$\alpha ((e^{tA})_{ik} - (e^{tA})_{jk})$. -/
theorem hasDerivAt_contImpulseFlow_input (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ)
    (u t : ℝ) :
    HasDerivAt (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t)
      (α * (NormedSpace.exp (t • A) i k - NormedSpace.exp (t • A) j k)) u := by
  have hi := hasDerivAt_contImpulseState_input A k x₀ u t i
  have hj := hasDerivAt_contImpulseState_input A k x₀ u t j
  refine ((hi.fun_sub hj).const_mul α).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [contImpulseFlow_def, edgeFlow_def]

/-- Value of `deriv (fun w ↦ contImpulseFlow A α i j k x₀ w t) u`. -/
@[simp]
theorem deriv_contImpulseFlow_input (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ)
    (u t : ℝ) :
    deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u =
      α * (NormedSpace.exp (t • A) i k - NormedSpace.exp (t • A) j k) :=
  (hasDerivAt_contImpulseFlow_input A α i j k x₀ u t).deriv

private lemma sq_deriv_contImpulseFlow_eq (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (u : ℝ) :
    (fun t : ℝ ↦ (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u) ^ 2) =
      fun t : ℝ ↦ α ^ 2 * ((NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) i k +
        NormedSpace.exp (t • A) j k * NormedSpace.exp (t • A) j k) -
        2 * (NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k)) := by
  funext t; rw [deriv_contImpulseFlow_input]; ring

/-- Continuous-time first-order effect of a nodal impulse at $k$ on state $x_i$ over $[0, T]$
equals $(\mathcal{P}_T^k)_{ii}$. -/
theorem integral_sq_deriv_contImpulseState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u T : ℝ) (i : n) :
    ∫ t in (0 : ℝ)..T, (deriv (fun w : ℝ ↦ contImpulseState A k x₀ w t i) u) ^ 2 =
      contGramian A k T i i := by
  simp_rw [deriv_contImpulseState_input, sq, contGramian_apply]

/-- Continuous-time first-order effect of a nodal impulse at $k$ on edge flow $F_{ij}$ over
$[0, T]$ equals $\alpha^2 ((\mathcal{P}_T^k)_{ii} + (\mathcal{P}_T^k)_{jj} -
2 (\mathcal{P}_T^k)_{ij})$. -/
theorem integral_sq_deriv_contImpulseFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (u T : ℝ) :
    ∫ t in (0 : ℝ)..T, (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      α ^ 2 * (contGramian A k T i i + contGramian A k T j j - 2 * contGramian A k T i j) := by
  have hii : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) i k) volume 0 T :=
    ((continuous_exp_smul_entry A i k).mul
      (continuous_exp_smul_entry A i k)).intervalIntegrable 0 T
  have hjj : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp (t • A) j k * NormedSpace.exp (t • A) j k) volume 0 T :=
    ((continuous_exp_smul_entry A j k).mul
      (continuous_exp_smul_entry A j k)).intervalIntegrable 0 T
  have hij : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k)) volume 0 T :=
    (((continuous_exp_smul_entry A i k).mul
      (continuous_exp_smul_entry A j k)).const_mul 2).intervalIntegrable 0 T
  rw [sq_deriv_contImpulseFlow_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hii.add hjj) hij, intervalIntegral.integral_add hii hjj,
    intervalIntegral.integral_const_mul, contGramian_apply, contGramian_apply, contGramian_apply]

/-- Integrability on `(0, ∞)` of the squared input derivative of `contImpulseState` under
Hurwitz stability. -/
theorem integrableOn_sq_deriv_contImpulseState {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (k : n) (x₀ : n → ℝ) (u : ℝ) (i : n) :
    IntegrableOn (fun t : ℝ ↦ (deriv (fun w : ℝ ↦ contImpulseState A k x₀ w t i) u) ^ 2)
      (Set.Ioi 0) := by
  simp_rw [deriv_contImpulseState_input, sq]
  exact integrableOn_exp_entry_mul_of_isHurwitzStable hA k i i

/-- Infinite-horizon continuous-time first-order effect of a nodal impulse at $k$ on state $x_i$
for Hurwitz-stable $A$ equals $(\mathcal{W}^k)_{ii}$. -/
theorem integral_Ioi_sq_deriv_contImpulseState {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (k : n) (x₀ : n → ℝ) (u : ℝ) (i : n) :
    ∫ t in Set.Ioi (0 : ℝ), (deriv (fun w : ℝ ↦ contImpulseState A k x₀ w t i) u) ^ 2 =
      contInfGramian A k i i := by
  simp_rw [deriv_contImpulseState_input, sq, contInfGramian_apply hA]

/-- Integrability on `(0, ∞)` of the squared input derivative of `contImpulseFlow` under
Hurwitz stability. -/
theorem integrableOn_sq_deriv_contImpulseFlow {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u) ^ 2)
      (Set.Ioi 0) := by
  have hii := integrableOn_exp_entry_mul_of_isHurwitzStable hA k i i
  have hjj := integrableOn_exp_entry_mul_of_isHurwitzStable hA k j j
  have hij := (integrableOn_exp_entry_mul_of_isHurwitzStable hA k i j).const_mul 2
  rw [sq_deriv_contImpulseFlow_eq]; exact ((hii.add hjj).sub hij).const_mul (α ^ 2)

/-- Infinite-horizon continuous-time first-order effect of a nodal impulse at $k$ on edge flow
$F_{ij}$ for Hurwitz-stable $A$ equals
$\alpha^2 ((\mathcal{W}^k)_{ii} + (\mathcal{W}^k)_{jj} - 2 (\mathcal{W}^k)_{ij})$. -/
theorem integral_Ioi_sq_deriv_contImpulseFlow {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      α ^ 2 * (contInfGramian A k i i + contInfGramian A k j j - 2 * contInfGramian A k i j) := by
  have hii := integrableOn_exp_entry_mul_of_isHurwitzStable hA k i i
  have hjj := integrableOn_exp_entry_mul_of_isHurwitzStable hA k j j
  have hsum : IntegrableOn (fun t : ℝ ↦
      NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) i k +
        NormedSpace.exp (t • A) j k * NormedSpace.exp (t • A) j k) (Set.Ioi 0) := hii.add hjj
  have hij : IntegrableOn
      (fun t : ℝ ↦ 2 * (NormedSpace.exp (t • A) i k * NormedSpace.exp (t • A) j k))
      (Set.Ioi 0) := (integrableOn_exp_entry_mul_of_isHurwitzStable hA k i j).const_mul 2
  rw [sq_deriv_contImpulseFlow_eq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hsum hij, MeasureTheory.integral_add hii hjj,
    MeasureTheory.integral_const_mul, contInfGramian_apply hA, contInfGramian_apply hA,
    contInfGramian_apply hA]

/-- Exact derivative of `discImpulseState A k x₀ u t i` with respect to `u`. -/
theorem hasDerivAt_discImpulseState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u : ℝ) (t : ℕ) (i : n) :
    HasDerivAt (fun w : ℝ ↦ discImpulseState A k x₀ w t i)
      (if t = 0 then 0 else (A ^ (t - 1)) i k) u := by
  cases t with
  | zero =>
    have h0 : (fun w : ℝ ↦ discImpulseState A k x₀ w 0 i) = fun _ : ℝ ↦ x₀ i := by
      funext w; rw [discImpulseState_zero]
    rw [h0]; simpa using hasDerivAt_const u (x₀ i)
  | succ m =>
    have heq : (fun w : ℝ ↦ discImpulseState A k x₀ w (m + 1) i) =
        fun w : ℝ ↦ (A ^ m *ᵥ (A *ᵥ x₀)) i + (A ^ m) i k * w := by
      funext w
      rw [discImpulseState_succ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]
    rw [heq]; simpa using hasDerivAt_affine ((A ^ m *ᵥ (A *ᵥ x₀)) i) ((A ^ m) i k) u

/-- Value of `deriv (fun w ↦ discImpulseState A k x₀ w t i) u`. -/
@[simp]
theorem deriv_discImpulseState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u : ℝ) (t : ℕ) (i : n) :
    deriv (fun w : ℝ ↦ discImpulseState A k x₀ w t i) u =
      if t = 0 then 0 else (A ^ (t - 1)) i k :=
  (hasDerivAt_discImpulseState_input A k x₀ u t i).deriv

/-- Exact derivative of `discImpulseFlow A α i j k x₀ u t` with respect to `u`. -/
theorem hasDerivAt_discImpulseFlow_input (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ)
    (u : ℝ) (t : ℕ) :
    HasDerivAt (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t)
      (if t = 0 then 0 else α * ((A ^ (t - 1)) i k - (A ^ (t - 1)) j k)) u := by
  have hi := hasDerivAt_discImpulseState_input A k x₀ u t i
  have hj := hasDerivAt_discImpulseState_input A k x₀ u t j
  have hconc : HasDerivAt (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t)
      (α * ((if t = 0 then 0 else (A ^ (t - 1)) i k) -
        (if t = 0 then 0 else (A ^ (t - 1)) j k))) u := by
    refine ((hi.fun_sub hj).const_mul α).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun w ↦ by
      dsimp only; rw [discImpulseFlow_def, edgeFlow_def]
  refine hconc.congr_deriv ?_; split_ifs <;> ring

/-- Value of `deriv (fun w ↦ discImpulseFlow A α i j k x₀ w t) u`. -/
@[simp]
theorem deriv_discImpulseFlow_input (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ)
    (u : ℝ) (t : ℕ) :
    deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t) u =
      if t = 0 then 0 else α * ((A ^ (t - 1)) i k - (A ^ (t - 1)) j k) :=
  (hasDerivAt_discImpulseFlow_input A α i j k x₀ u t).deriv

private lemma sq_deriv_discImpulseState_succ_eq (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u : ℝ) (i : n) :
    (fun p : ℕ ↦ (deriv (fun w : ℝ ↦ discImpulseState A k x₀ w (p + 1) i) u) ^ 2) =
      fun p : ℕ ↦ (A ^ p) i k * (A ^ p) i k := by
  funext p; rw [deriv_discImpulseState_input]; simp [sq]

private lemma sq_deriv_discImpulseFlow_succ_eq (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (u : ℝ) :
    (fun p : ℕ ↦ (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w (p + 1)) u) ^ 2) =
      fun p : ℕ ↦ α ^ 2 * ((A ^ p) i k * (A ^ p) i k + (A ^ p) j k * (A ^ p) j k -
        2 * ((A ^ p) i k * (A ^ p) j k)) := by
  funext p; rw [deriv_discImpulseFlow_input]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; ring

/-- Discrete-time first-order effect of a nodal impulse at $k$ on state $x_i$ over
$t \in \{0, \dots, T\}$ equals $(\mathcal{P}_T^k)_{ii}$. -/
theorem sum_sq_deriv_discImpulseState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (u : ℝ) (T : ℕ) (i : n) :
    ∑ t ∈ Finset.Icc 0 T, (deriv (fun w : ℝ ↦ discImpulseState A k x₀ w t i) u) ^ 2 =
      discGramian A k T i i := by
  simp_rw [deriv_discImpulseState_input]
  rw [sum_Icc_zero_sq_split (fun p ↦ (A ^ p) i k) T, discGramian_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Discrete-time first-order effect of a nodal impulse at $k$ on edge flow $F_{ij}$ over
$t \in \{0, \dots, T\}$ equals $\alpha^2 ((\mathcal{P}_T^k)_{ii} + (\mathcal{P}_T^k)_{jj} -
2 (\mathcal{P}_T^k)_{ij})$. -/
theorem sum_sq_deriv_discImpulseFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (u : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 0 T, (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      α ^ 2 * (discGramian A k T i i + discGramian A k T j j - 2 * discGramian A k T i j) := by
  simp_rw [deriv_discImpulseFlow_input]
  rw [sum_Icc_zero_sq_split (fun p ↦ α * ((A ^ p) i k - (A ^ p) j k)) T]
  have hterm : ∀ p : ℕ, (α * ((A ^ p) i k - (A ^ p) j k)) ^ 2 =
      α ^ 2 * ((A ^ p) i k * (A ^ p) i k + (A ^ p) j k * (A ^ p) j k -
        2 * ((A ^ p) i k * (A ^ p) j k)) := fun p ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← discGramian_apply]

/-- Summability over `ℕ` of the squared input derivative of `discImpulseState` under Schur
stability. -/
theorem summable_sq_deriv_discImpulseState {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (k : n) (x₀ : n → ℝ) (u : ℝ) (i : n) :
    Summable (fun t : ℕ ↦ (deriv (fun w : ℝ ↦ discImpulseState A k x₀ w t i) u) ^ 2) := by
  rw [← summable_nat_add_iff 1, sq_deriv_discImpulseState_succ_eq]
  exact summable_pow_entry_mul_of_isSchurStable hA k i i

/-- Infinite-horizon discrete-time first-order effect of a nodal impulse at $k$ on state $x_i$
for Schur-stable $A$ equals $(\mathcal{W}^k)_{ii}$. -/
theorem tsum_sq_deriv_discImpulseState {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (k : n) (x₀ : n → ℝ) (u : ℝ) (i : n) :
    ∑' t : ℕ, (deriv (fun w : ℝ ↦ discImpulseState A k x₀ w t i) u) ^ 2 =
      discInfGramian A k i i := by
  rw [(summable_sq_deriv_discImpulseState hA k x₀ u i).tsum_eq_zero_add]
  have h0 : (deriv (fun w : ℝ ↦ discImpulseState A k x₀ w 0 i) u) ^ 2 = 0 := by simp
  rw [h0, zero_add, sq_deriv_discImpulseState_succ_eq, discInfGramian_apply hA]

/-- Summability over `ℕ` of the squared input derivative of `discImpulseFlow` under Schur
stability. -/
theorem summable_sq_deriv_discImpulseFlow {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    Summable (fun t : ℕ ↦ (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t) u) ^ 2) := by
  rw [← summable_nat_add_iff 1, sq_deriv_discImpulseFlow_succ_eq]
  have hii := summable_pow_entry_mul_of_isSchurStable hA k i i
  have hjj := summable_pow_entry_mul_of_isSchurStable hA k j j
  have hij := (summable_pow_entry_mul_of_isSchurStable hA k i j).mul_left 2
  exact ((hii.add hjj).sub hij).mul_left (α ^ 2)

/-- Infinite-horizon discrete-time first-order effect of a nodal impulse at $k$ on edge flow
$F_{ij}$ for Schur-stable $A$ equals
$\alpha^2 ((\mathcal{W}^k)_{ii} + (\mathcal{W}^k)_{jj} - 2 (\mathcal{W}^k)_{ij})$. -/
theorem tsum_sq_deriv_discImpulseFlow {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    ∑' t : ℕ, (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      α ^ 2 * (discInfGramian A k i i + discInfGramian A k j j - 2 * discInfGramian A k i j) := by
  have hii := summable_pow_entry_mul_of_isSchurStable hA k i i
  have hjj := summable_pow_entry_mul_of_isSchurStable hA k j j
  have hij := summable_pow_entry_mul_of_isSchurStable hA k i j
  rw [(summable_sq_deriv_discImpulseFlow hA α i j k x₀ u).tsum_eq_zero_add]
  have h0 : (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w 0) u) ^ 2 = 0 := by simp
  rw [h0, zero_add, sq_deriv_discImpulseFlow_succ_eq, tsum_mul_left,
    (hii.add hjj).tsum_sub (hij.mul_left 2), hii.tsum_add hjj, tsum_mul_left,
    discInfGramian_apply hA, discInfGramian_apply hA, discInfGramian_apply hA]

end Theorem2Impulse

/-! ### Corollary 3: Relative first-order effects of impulse inputs -/

section Corollary3

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time relative first-order impulse effect over $[0, T]$ for
$\overline{F}_{ij} \neq 0$. -/
theorem rel_integral_sq_deriv_contImpulseFlow (A : Matrix n n ℝ) (α Fbar : ℝ)
    (hFbar : Fbar ≠ 0) (i j k : n) (x₀ : n → ℝ) (u T : ℝ) :
    (1 / Fbar ^ 2) *
        ∫ t in (0 : ℝ)..T, (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      (α ^ 2 / Fbar ^ 2) *
        (contGramian A k T i i + contGramian A k T j j - 2 * contGramian A k T i j) := by
  have hF2 : Fbar ^ 2 ≠ 0 := pow_ne_zero 2 hFbar
  rw [integral_sq_deriv_contImpulseFlow]; field_simp [hF2]

/-- Discrete-time relative first-order impulse effect over $t \in \{0, \dots, T\}$ for
$\overline{F}_{ij} \neq 0$. -/
theorem rel_sum_sq_deriv_discImpulseFlow (A : Matrix n n ℝ) (α Fbar : ℝ)
    (hFbar : Fbar ≠ 0) (i j k : n) (x₀ : n → ℝ) (u : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 0 T,
        (1 / Fbar ^ 2) * (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      (α ^ 2 / Fbar ^ 2) *
        (discGramian A k T i i + discGramian A k T j j - 2 * discGramian A k T i j) := by
  have hF2 : Fbar ^ 2 ≠ 0 := pow_ne_zero 2 hFbar
  rw [← Finset.mul_sum, sum_sq_deriv_discImpulseFlow]; field_simp [hF2]

/-- Infinite-horizon continuous-time relative first-order impulse effect for Hurwitz-stable $A$
and $\overline{F}_{ij} \neq 0$. -/
theorem rel_integral_Ioi_sq_deriv_contImpulseFlow {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (α Fbar : ℝ) (hFbar : Fbar ≠ 0) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    (1 / Fbar ^ 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      (α ^ 2 / Fbar ^ 2) *
        (contInfGramian A k i i + contInfGramian A k j j - 2 * contInfGramian A k i j) := by
  have hF2 : Fbar ^ 2 ≠ 0 := pow_ne_zero 2 hFbar
  rw [integral_Ioi_sq_deriv_contImpulseFlow hA]; field_simp [hF2]

/-- Infinite-horizon discrete-time relative first-order impulse effect for Schur-stable $A$ and
$\overline{F}_{ij} \neq 0$. -/
theorem rel_tsum_sq_deriv_discImpulseFlow {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (α Fbar : ℝ) (hFbar : Fbar ≠ 0) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    ∑' t : ℕ,
        (1 / Fbar ^ 2) * (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k x₀ w t) u) ^ 2 =
      (α ^ 2 / Fbar ^ 2) *
        (discInfGramian A k i i + discInfGramian A k j j - 2 * discInfGramian A k i j) := by
  have hF2 : Fbar ^ 2 ≠ 0 := pow_ne_zero 2 hFbar
  rw [tsum_mul_left, tsum_sq_deriv_discImpulseFlow hA]; field_simp [hF2]

end Corollary3

/-! ### Theorem 4: Equivalence of J_2 / H_2 and J_∞ / H_∞ first-order impulse effects -/

section Theorem4

variable {n e : Type*} [Fintype n] [DecidableEq n]

private lemma sSup_ratio_sq_eq {f : ℝ → ℝ} (c : ℝ) (hf : ∀ u, f u = u ^ 2 * c) :
    sSup { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧ r = f u / u ^ 2 } = f 1 := by
  have hS : { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧ r = f u / u ^ 2 } = {c} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨1, one_ne_zero, by rw [hr, hf 1]; simp⟩⟩
    rintro ⟨u, hu, rfl⟩; have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu; rw [hf u]; field_simp [hu2]
  rw [hS, csSup_singleton, hf 1, one_pow, one_mul]

private lemma sq_contImpulseFlow_zero_init_fun (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (u : ℝ) :
    (fun t : ℝ ↦ (contImpulseFlow A α i j k 0 u t) ^ 2) =
      fun t : ℝ ↦ u ^ 2 * (deriv (fun w : ℝ ↦ contImpulseFlow A α i j k 0 w t) 0) ^ 2 := by
  funext t; rw [deriv_contImpulseFlow_input, contImpulseFlow_eq]
  simp only [zero_add, Matrix.mulVec_smul, sub_dotProduct, single_one_dotProduct,
    Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]; ring

private lemma continuous_sq_contImpulseFlow_zero_init (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (u : ℝ) : Continuous fun t : ℝ ↦ (contImpulseFlow A α i j k 0 u t) ^ 2 := by
  rw [sq_contImpulseFlow_zero_init_fun]; simp_rw [deriv_contImpulseFlow_input]
  exact continuous_const.mul ((continuous_const.mul
    ((continuous_exp_smul_entry A i k).sub (continuous_exp_smul_entry A j k))).pow 2)

/-- Continuous-time $\mathcal{J}_2$-norm of single-edge flow for $x_0 = 0$. -/
theorem cont_J2_impulse_eq (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (u T : ℝ) :
    ∫ t in (0 : ℝ)..T, (contImpulseFlow A α i j k 0 u t) ^ 2 =
      u ^ 2 * (α ^ 2 *
        (contGramian A k T i i + contGramian A k T j j - 2 * contGramian A k T i j)) := by
  rw [sq_contImpulseFlow_zero_init_fun, intervalIntegral.integral_const_mul,
    integral_sq_deriv_contImpulseFlow]

/-- Continuous-time equivalence of single-edge $\mathcal{J}_2$ and $\mathcal{J}_\infty$
first-order impulse effects for $x_0 = 0$. -/
theorem cont_J2_eq_Jinf_impulse (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (T : ℝ) :
    sSup { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧
        r = (∫ t in (0 : ℝ)..T, (contImpulseFlow A α i j k 0 u t) ^ 2) / u ^ 2 } =
      ∫ t in (0 : ℝ)..T, (contImpulseFlow A α i j k 0 1 t) ^ 2 :=
  sSup_ratio_sq_eq _ fun u ↦ cont_J2_impulse_eq A α i j k u T

/-- Discrete-time $\mathcal{J}_2$-norm of single-edge flow for $x_0 = 0$. -/
theorem disc_J2_impulse_eq (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (u : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 0 T, (discImpulseFlow A α i j k 0 u t) ^ 2 =
      u ^ 2 * (α ^ 2 *
        (discGramian A k T i i + discGramian A k T j j - 2 * discGramian A k T i j)) := by
  have heq : ∀ t ∈ Finset.Icc 0 T, (discImpulseFlow A α i j k 0 u t) ^ 2 =
      u ^ 2 * (deriv (fun w : ℝ ↦ discImpulseFlow A α i j k 0 w t) 0) ^ 2 := by
    intro t _; cases t with
    | zero => rw [discImpulseFlow_zero, edgeFlow_zero, deriv_discImpulseFlow_input]; simp
    | succ m =>
      rw [deriv_discImpulseFlow_input, discImpulseFlow_def, discImpulseState_succ, edgeFlow_def]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Matrix.mulVec_zero, zero_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        Pi.smul_apply, smul_eq_mul, Matrix.col_apply]; ring
  rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, sum_sq_deriv_discImpulseFlow]

/-- Discrete-time equivalence of single-edge $\mathcal{J}_2$ and $\mathcal{J}_\infty$
first-order impulse effects for $x_0 = 0$. -/
theorem disc_J2_eq_Jinf_impulse (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (T : ℕ) :
    sSup { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧
        r = (∑ t ∈ Finset.Icc 0 T, (discImpulseFlow A α i j k 0 u t) ^ 2) / u ^ 2 } =
      ∑ t ∈ Finset.Icc 0 T, (discImpulseFlow A α i j k 0 1 t) ^ 2 :=
  sSup_ratio_sq_eq _ fun u ↦ disc_J2_impulse_eq A α i j k u T

/-- Finite-horizon continuous-time $\mathcal{J}_2^f$ norm of `edgeFlowVec` under a nodal impulse
at $k$ with $x_0 = 0$. -/
theorem cont_J2_vec_impulse_eq [Fintype e] (edges : e → n × n) (α : e → ℝ)
    (A : Matrix n n ℝ) (k : n) (u T : ℝ) :
    contFiniteJ2 (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 u t)) T =
      u ^ 2 * ∑ l : e, (α l) ^ 2 *
        (contGramian A k T (edges l).1 (edges l).1 +
          contGramian A k T (edges l).2 (edges l).2 -
          2 * contGramian A k T (edges l).1 (edges l).2) := by
  rw [contFiniteJ2_def]
  have hdot : (fun t : ℝ ↦ edgeFlowVec edges α (contImpulseState A k 0 u t) ⬝ᵥ
      edgeFlowVec edges α (contImpulseState A k 0 u t)) =
      fun t : ℝ ↦ ∑ l : e, (contImpulseFlow A (α l) (edges l).1 (edges l).2 k 0 u t) ^ 2 := by
    funext t; simp only [dotProduct, edgeFlowVec_contImpulseState_apply, sq]
  rw [hdot, intervalIntegral.integral_finsetSum]
  · simp_rw [cont_J2_impulse_eq, ← Finset.mul_sum]
  · exact fun l _ ↦ (continuous_sq_contImpulseFlow_zero_init A (α l) (edges l).1 (edges l).2 k u
      ).intervalIntegrable 0 T

/-- Continuous-time equivalence of full-output $\mathcal{J}_2$ and $\mathcal{J}_\infty$
first-order impulse effects for $x_0 = 0$. -/
theorem cont_J2_vec_eq_Jinf_impulse [Fintype e] (edges : e → n × n) (α : e → ℝ)
    (A : Matrix n n ℝ) (k : n) (T : ℝ) :
    sSup { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧
        r = contFiniteJ2 (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 u t)) T /
          u ^ 2 } =
      contFiniteJ2 (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 1 t)) T :=
  sSup_ratio_sq_eq _ fun u ↦ cont_J2_vec_impulse_eq edges α A k u T

/-- Finite-horizon discrete-time $\mathcal{J}_2^f$ norm of `edgeFlowVec` under a nodal impulse
at $k$ with $x_0 = 0$. -/
theorem disc_J2_vec_impulse_eq [Fintype e] (edges : e → n × n) (α : e → ℝ)
    (A : Matrix n n ℝ) (k : n) (u : ℝ) (T : ℕ) :
    discFiniteJ2 (fun t ↦ edgeFlowVec edges α (discImpulseState A k 0 u t)) T =
      u ^ 2 * ∑ l : e, (α l) ^ 2 *
        (discGramian A k T (edges l).1 (edges l).1 +
          discGramian A k T (edges l).2 (edges l).2 -
          2 * discGramian A k T (edges l).1 (edges l).2) := by
  rw [discFiniteJ2_def]
  have hdot : ∑ t ∈ Finset.Icc 0 T, edgeFlowVec edges α (discImpulseState A k 0 u t) ⬝ᵥ
        edgeFlowVec edges α (discImpulseState A k 0 u t) =
      ∑ t ∈ Finset.Icc 0 T, ∑ l : e,
        (discImpulseFlow A (α l) (edges l).1 (edges l).2 k 0 u t) ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp only [dotProduct, edgeFlowVec_discImpulseState_apply, sq]
  rw [hdot, Finset.sum_comm]; simp_rw [disc_J2_impulse_eq, ← Finset.mul_sum]

/-- Discrete-time equivalence of full-output $\mathcal{J}_2$ and $\mathcal{J}_\infty$
first-order impulse effects for $x_0 = 0$. -/
theorem disc_J2_vec_eq_Jinf_impulse [Fintype e] (edges : e → n × n) (α : e → ℝ)
    (A : Matrix n n ℝ) (k : n) (T : ℕ) :
    sSup { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧
        r = discFiniteJ2 (fun t ↦ edgeFlowVec edges α (discImpulseState A k 0 u t)) T /
          u ^ 2 } =
      discFiniteJ2 (fun t ↦ edgeFlowVec edges α (discImpulseState A k 0 1 t)) T :=
  sSup_ratio_sq_eq _ fun u ↦ disc_J2_vec_impulse_eq edges α A k u T

/-- Infinite-horizon continuous-time $\mathcal{H}_2$ squared norm of `edgeFlowVec` under a nodal
impulse at $k$ for Hurwitz-stable $A$ and $x_0 = 0$. -/
theorem contInfH2NormSq_impulse_eq [Fintype e] (edges : e → n × n) (α : e → ℝ)
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (k : n) (u : ℝ) :
    contInfH2NormSq (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 u t)) =
      u ^ 2 * ∑ l : e, (α l) ^ 2 *
        (contInfGramian A k (edges l).1 (edges l).1 +
          contInfGramian A k (edges l).2 (edges l).2 -
          2 * contInfGramian A k (edges l).1 (edges l).2) := by
  rw [contInfH2NormSq_def]
  have hdot : (fun t : ℝ ↦ edgeFlowVec edges α (contImpulseState A k 0 u t) ⬝ᵥ
      edgeFlowVec edges α (contImpulseState A k 0 u t)) =
      fun t : ℝ ↦ ∑ l : e, (contImpulseFlow A (α l) (edges l).1 (edges l).2 k 0 u t) ^ 2 := by
    funext t; simp only [dotProduct, edgeFlowVec_contImpulseState_apply, sq]
  have hint : ∀ l ∈ (Finset.univ : Finset e),
      IntegrableOn (fun t : ℝ ↦ (contImpulseFlow A (α l) (edges l).1 (edges l).2 k 0 u t) ^ 2)
        (Set.Ioi 0) := fun l _ ↦ by
    rw [sq_contImpulseFlow_zero_init_fun]
    exact (integrableOn_sq_deriv_contImpulseFlow hA (α l) (edges l).1 (edges l).2 k 0 0).const_mul
      (u ^ 2)
  rw [hdot, MeasureTheory.integral_finsetSum Finset.univ hint]
  simp_rw [sq_contImpulseFlow_zero_init_fun, MeasureTheory.integral_const_mul,
    integral_Ioi_sq_deriv_contImpulseFlow hA, ← Finset.mul_sum]

/-- Infinite-horizon equivalence of full-output $\mathcal{H}_2$ and scalar-impulse worst-case
gain for Hurwitz-stable $A$ and $x_0 = 0$. -/
theorem contInfH2NormSq_eq_Hinf_impulse [Fintype e] (edges : e → n × n) (α : e → ℝ)
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (k : n) :
    sSup { r : ℝ | ∃ u : ℝ, u ≠ 0 ∧
        r = contInfH2NormSq (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 u t)) /
          u ^ 2 } =
      contInfH2NormSq (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 1 t)) :=
  sSup_ratio_sq_eq _ fun u ↦ contInfH2NormSq_impulse_eq edges α hA k u

end Theorem4

end Papers.arxiv_2609_06897

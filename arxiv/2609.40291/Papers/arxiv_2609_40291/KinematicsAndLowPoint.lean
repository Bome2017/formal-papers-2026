module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# HEFT Kinematics, Schwinger Integrals, and Four- and Five-Point Magnus Amplitudes

This module formalizes the kinematic setup, Schwinger proper-time integral identities, and
four- and five-point tree-level Magnus Compton amplitude calculations from Section 2 of
`arXiv:2609.40291v1`:

- Lorentz inner product `minkDot` with signature `(+,-,-,-)`, the heavy-mass effective theory
  (HEFT) kinematic configuration `HEFTKinematics` for `n` massless emissions from a massive scalar
  line, the kinematic invariants `D_i` and `c_{ij}`, momentum conservation `∑ i, D_i = 0`, and
  the propagator denominator identity `(p - ∑_{i < r} q_i)^2 - m^2 = -∑_{i < r} D_i -
  ∑_{i < r ≤ j} c_{ij}`.
- Proper-time Schwinger integral identities `schwingerZeroInt` and `schwingerLinearInt` proved
  via Lebesgue integration on `ℝ`, together with Heaviside step identities on distinct proper times.
- Exact finite-`ε` and classical `O(1)` evaluations of the four-point and five-point Magnus
  Compton amplitudes (`fourPoint_classical_eval`, `fivePoint_classical_eval`), cancellation of all
  hyperclassical terms (`O(ħ⁻¹)` at four points; `O(ħ⁻²)` and `O(ħ⁻¹)` at five points),
  discontinuity comparison between `iT_4` and `iN_4` paired against Schwartz test functions, and
  spanning-tree factorization at five points.

## Main declarations

- `Papers.«arxiv-2609.40291».minkDot`, `Papers.«arxiv-2609.40291».HEFTKinematics`,
  `Papers.«arxiv-2609.40291».HEFTKinematics.kinInvD`,
  `Papers.«arxiv-2609.40291».HEFTKinematics.kinInvC`,
  `Papers.«arxiv-2609.40291».HEFTKinematics.sum_kinInvD_eq_zero`,
  `Papers.«arxiv-2609.40291».HEFTKinematics.propDenom_eq`,
  `Papers.«arxiv-2609.40291».heftKinematicsWitness`.
- `Papers.«arxiv-2609.40291».heaviside`, `Papers.«arxiv-2609.40291».heaviside_triple_add`,
  `Papers.«arxiv-2609.40291».heaviside_triple_eq`,
  `Papers.«arxiv-2609.40291».schwingerZeroInt`, `Papers.«arxiv-2609.40291».schwingerLinearInt`.
- `Papers.«arxiv-2609.40291».fourPointFullSchwinger`,
  `Papers.«arxiv-2609.40291».fourPointFullSchwinger_zero_coupling`,
  `Papers.«arxiv-2609.40291».fourPointClassicalSchwinger`,
  `Papers.«arxiv-2609.40291».fourPoint_classical_eval`,
  `Papers.«arxiv-2609.40291».fourPoint_feynman_sub_magnus`,
  `Papers.«arxiv-2609.40291».tendsto_integral_fourPoint_feynman_sub_magnus`.
- `Papers.«arxiv-2609.40291».dressedThetaThree`,
  `Papers.«arxiv-2609.40291».dressedThetaThree_eq_causal_sum`,
  `Papers.«arxiv-2609.40291».sum_dressedThetaThree_eq_zero`,
  `Papers.«arxiv-2609.40291».sum_orderSign_dressedThetaThree_eq_zero`,
  `Papers.«arxiv-2609.40291».fivePoint_second_order_expansion`,
  `Papers.«arxiv-2609.40291».fivePoint_tree_sign_sum`,
  `Papers.«arxiv-2609.40291».fivePoint_tree_back_integration`,
  `Papers.«arxiv-2609.40291».fivePoint_classical_eval`,
  `Papers.«arxiv-2609.40291».fivePoint_classical_sum_trees_eval`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `sec:SchwingerMagnusAmplitudes` (`eq:invariants-1`,
  `eq:invariants-2`, `eq:invariant_relations`, `eq:Schw`, `eq:firstpropagator`, `eq:uncro`,
  `eq:cro`, `eq:com`, `eq:C4c`, `eq:cl4`, `eq:back-integration`, `eq:Murua-5-coeff`,
  `eq:path-theta-combo`, `eq:zeng-theta-identities`, `eq:leadinghyper5point`,
  `eq:fivepoint-classical-expanded`, `eq:fivepoint-tree-four`,
  `eq:FivePointCentralBackIntegrationB`, `eq:FivePointFixedCentralVertexB`) and Appendix
  `app:notation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open Complex MeasureTheory Filter Set
open scoped Topology BigOperators

/-! ### Minkowski inner product and HEFT kinematics -/

/-- Minkowski inner product on `ℝ⁴` with metric signature `(+,-,-,-)`. -/
def minkDot (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

lemma minkDot_def (u v : Fin 4 → ℝ) :
    minkDot u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by rfl

lemma minkDot_symm (u v : Fin 4 → ℝ) : minkDot u v = minkDot v u := by
  simp only [minkDot_def]; ring

@[simp] lemma minkDot_add_left (u v w : Fin 4 → ℝ) :
    minkDot (u + v) w = minkDot u w + minkDot v w := by simp only [minkDot_def, Pi.add_apply]; ring

@[simp] lemma minkDot_add_right (u v w : Fin 4 → ℝ) :
    minkDot u (v + w) = minkDot u v + minkDot u w := by simp only [minkDot_def, Pi.add_apply]; ring

@[simp] lemma minkDot_sub_left (u v w : Fin 4 → ℝ) :
    minkDot (u - v) w = minkDot u w - minkDot v w := by simp only [minkDot_def, Pi.sub_apply]; ring

@[simp] lemma minkDot_sub_right (u v w : Fin 4 → ℝ) :
    minkDot u (v - w) = minkDot u v - minkDot u w := by simp only [minkDot_def, Pi.sub_apply]; ring

@[simp] lemma minkDot_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkDot (c • u) v = c * minkDot u v := by
  simp only [minkDot_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma minkDot_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkDot u (c • v) = c * minkDot u v := by
  simp only [minkDot_def, Pi.smul_apply, smul_eq_mul]; ring

lemma minkDot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    minkDot (∑ i ∈ s, f i) v = ∑ i ∈ s, minkDot (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkDot_def]
  | insert a s ha ih => simp only [Finset.sum_insert ha, minkDot_add_left, ih]

lemma minkDot_sum_right {ι : Type*} (u : Fin 4 → ℝ) (s : Finset ι) (g : ι → Fin 4 → ℝ) :
    minkDot u (∑ j ∈ s, g j) = ∑ j ∈ s, minkDot u (g j) := by
  rw [minkDot_symm, minkDot_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ minkDot_symm (g j) u

/-- Heavy-mass effective theory (HEFT) kinematic configuration for the emission of `n` null
massless scalar quanta `q_i` from an on-shell massive scalar line of mass `m` with symmetric
background momentum `pBar`. -/
@[ext]
structure HEFTKinematics (n : ℕ) where
  /-- Symmetric average massive momentum `p̄`. -/
  pBar : Fin 4 → ℝ
  /-- Outgoing null momenta `q_i` of the `n` emitted massless scalars. -/
  q : Fin n → Fin 4 → ℝ
  /-- Mass `m` of the heavy scalar line. -/
  m : ℝ
  /-- Incoming massive momentum `p = p̄ + q / 2` satisfies `p^2 = m^2`. -/
  onShell :
    minkDot (pBar + (1 / 2 : ℝ) • ∑ i, q i) (pBar + (1 / 2 : ℝ) • ∑ i, q i) = m ^ 2
  /-- Orthogonality condition `p̄ · q = 0` defining the symmetric HEFT frame. -/
  orthog : minkDot pBar (∑ i, q i) = 0
  /-- Masslessness `q_i^2 = 0` of each emitted quantum. -/
  null_q : ∀ i, minkDot (q i) (q i) = 0
  /-- Positivity `p^0 - q_{1…r}^0 > 0` of the heavy energy along every internal propagator. -/
  energy_pos : ∀ r : ℕ, r ≤ n →
    0 < (pBar 0 + (1 / 2 : ℝ) * (∑ i, q i) 0 - ∑ i : Fin n, if (i : ℕ) < r then q i 0 else 0)

namespace HEFTKinematics

variable {n : ℕ} (K : HEFTKinematics n)

/-- Total emitted massless momentum `q = ∑ i, q_i`. -/
def qTot : Fin 4 → ℝ := ∑ i, K.q i

lemma qTot_def : K.qTot = ∑ i, K.q i := by rfl

/-- Incoming massive momentum `p = p̄ + q / 2`. -/
noncomputable def pIn : Fin 4 → ℝ := K.pBar + (1 / 2 : ℝ) • K.qTot

lemma pIn_def : K.pIn = K.pBar + (1 / 2 : ℝ) • K.qTot := by rfl

/-- Outgoing massive momentum `p' = p̄ - q / 2`. -/
noncomputable def pOut : Fin 4 → ℝ := K.pBar - (1 / 2 : ℝ) • K.qTot

lemma pOut_def : K.pOut = K.pBar - (1 / 2 : ℝ) • K.qTot := by rfl

lemma pIn_minkSq : minkDot K.pIn K.pIn = K.m ^ 2 := by exact K.onShell

lemma pOut_minkSq : minkDot K.pOut K.pOut = K.m ^ 2 := by
  have hin := K.onShell
  have horth := K.orthog
  simp only [pOut_def, qTot_def, minkDot_sub_left, minkDot_sub_right,
    minkDot_smul_left, minkDot_smul_right] at hin horth ⊢
  simp only [minkDot_add_left, minkDot_add_right, minkDot_smul_left,
    minkDot_smul_right, minkDot_symm (∑ i, K.q i) K.pBar, horth] at hin
  rw [minkDot_symm (∑ i, K.q i) K.pBar, horth]; linarith

/-- Heavy-light kinematic invariant `D_i = 2 p̄ · q_i`. -/
def kinInvD (i : Fin n) : ℝ := 2 * minkDot K.pBar (K.q i)

lemma kinInvD_def (i : Fin n) : K.kinInvD i = 2 * minkDot K.pBar (K.q i) := by rfl

/-- Massless-massless kinematic invariant `c_{ij} = q_i · q_j`. -/
def kinInvC (i j : Fin n) : ℝ := minkDot (K.q i) (K.q j)

lemma kinInvC_def (i j : Fin n) : K.kinInvC i j = minkDot (K.q i) (K.q j) := by rfl

lemma kinInvC_symm (i j : Fin n) : K.kinInvC i j = K.kinInvC j i :=
  minkDot_symm (K.q i) (K.q j)

@[simp] lemma kinInvC_self (i : Fin n) : K.kinInvC i i = 0 := K.null_q i

/-- Momentum conservation in HEFT variables: `∑ i, D_i = 0`. -/
theorem sum_kinInvD_eq_zero : ∑ i, K.kinInvD i = 0 := by
  simp only [kinInvD_def, ← Finset.mul_sum, ← minkDot_sum_right, K.orthog, mul_zero]

/-- Massive scalar propagator denominator identity along any prefix `r ≤ n` of emissions:
`(p - ∑_{i < r} q_i)^2 - m^2 = - ∑_{i < r} D_i - ∑_{i < r} ∑_{r ≤ j} c_{ij}`. -/
theorem propDenom_eq (r : ℕ) :
    minkDot (K.pIn - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.q i)
        (K.pIn - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.q i) - K.m ^ 2 =
      - (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.kinInvD i) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), K.kinInvC i j := by
  set sLt : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)
  set sGe : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ))
  set qLt : Fin 4 → ℝ := ∑ i ∈ sLt, K.q i
  set qGe : Fin 4 → ℝ := ∑ j ∈ sGe, K.q j
  have hsplit : K.qTot = qLt + qGe := by
    rw [qTot_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r)]
    congr 1
    refine Finset.sum_congr (by ext j; simp [sGe]) fun _ _ ↦ rfl
  have hp1 : K.pIn - qLt = K.pBar + (1 / 2 : ℝ) • (qGe - qLt) := by
    rw [pIn_def, hsplit, smul_add, smul_sub]
    ext μ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hp2 : K.pIn = K.pBar + (1 / 2 : ℝ) • (qGe + qLt) := by
    rw [pIn_def, hsplit, smul_add]
    ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff : minkDot (K.pIn - qLt) (K.pIn - qLt) - minkDot K.pIn K.pIn =
      - (2 * minkDot K.pBar qLt) - minkDot qLt qGe := by
    rw [hp1, hp2]
    simp only [minkDot_add_left, minkDot_add_right, minkDot_sub_left, minkDot_sub_right,
      minkDot_smul_left, minkDot_smul_right]
    rw [minkDot_symm qGe K.pBar, minkDot_symm qLt K.pBar, minkDot_symm qGe qLt]
    ring
  rw [← K.pIn_minkSq, hdiff]
  congr 1
  · congr 1
    simp only [qLt, minkDot_sum_right, Finset.mul_sum, kinInvD_def]
  · simp only [qLt, qGe, minkDot_sum_left, minkDot_sum_right, kinInvC_def]
    exact Finset.sum_comm

/-- Four-point specialization of the first massive propagator denominator:
`(p - q_0)^2 - m^2 = -D_0 - c_{01}`. -/
theorem propDenom_fourPoint_eq (K2 : HEFTKinematics 2) :
    minkDot (K2.pIn - K2.q 0) (K2.pIn - K2.q 0) - K2.m ^ 2 =
      - K2.kinInvD 0 - K2.kinInvC 0 1 := by
  have h := K2.propDenom_eq 1
  have hs0 : (Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 1)) = {0} := by
    ext i; fin_cases i <;> simp
  have hs1 : (Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ (j : ℕ))) = {1} := by
    ext j; fin_cases j <;> simp
  rw [hs0, hs1] at h
  simpa only [Finset.sum_singleton] using h

end HEFTKinematics

/-- Explicit non-degenerate 5-point (`n = 3`) HEFT kinematic configuration with `m = 12`,
`p̄ = (13, 0, 0, 0)`, `q_0 = (5, 4, 3, 0)`, `q_1 = (5, -4, -3, 0)`, and `q_2 = (-10, 6, 8, 0)`. -/
def heftKinematicsWitness : HEFTKinematics 3 where
  pBar := ![13, 0, 0, 0]
  q := ![ ![5, 4, 3, 0], ![5, -4, -3, 0], ![-10, 6, 8, 0] ]
  m := 12
  onShell := by simp only [minkDot_def, Fin.sum_univ_three]; norm_num
  orthog := by simp only [minkDot_def, Fin.sum_univ_three]; norm_num
  null_q := by intro i; fin_cases i <;> simp [minkDot_def] <;> norm_num
  energy_pos := by
    intro r hr
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    rcases r with _ | _ | _ | _ | r
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · omega

lemma heftKinematicsWitness_D_ne_zero (i : Fin 3) :
    heftKinematicsWitness.kinInvD i ≠ 0 := by
  fin_cases i <;> simp [HEFTKinematics.kinInvD_def, heftKinematicsWitness, minkDot_def]

lemma heftKinematicsWitness_c_ne_zero {i j : Fin 3} (hij : i ≠ j) :
    heftKinematicsWitness.kinInvC i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all <;>
    simp [HEFTKinematics.kinInvC_def, heftKinematicsWitness, minkDot_def] <;> norm_num

/-! ### Heaviside step identities and Schwinger proper-time integrals -/

/-- Heaviside step function `θ(x) = 1` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := by rfl

@[simp]
lemma heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  rw [heaviside_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  rw [heaviside_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

lemma heaviside_add_heaviside_neg {x : ℝ} (hx : x ≠ 0) :
    heaviside x + heaviside (-x) = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [heaviside_of_nonpos h.le, heaviside_of_pos (neg_pos.mpr h), zero_add]
  · rw [heaviside_of_pos h, heaviside_of_nonpos (neg_nonpos.mpr h.le), add_zero]

private lemma heaviside_sub_neg_of_lt {x y : ℝ} (h : x < y) : heaviside (x - y) = 0 :=
  heaviside_of_nonpos (sub_nonpos.mpr h.le)

/-- Two-term Heaviside ordering identity on distinct proper times:
`θ(τ_i - τ_j) θ(τ_j - τ_k) + θ(τ_i - τ_k) θ(τ_k - τ_j) = θ(τ_i - τ_k) θ(τ_i - τ_j)`. -/
theorem heaviside_triple_eq {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    heaviside (a - b) * heaviside (b - c) + heaviside (a - c) * heaviside (c - b) =
      heaviside (a - c) * heaviside (a - b) := by
  rcases lt_or_gt_of_ne hab with hab | hab <;>
    rcases lt_or_gt_of_ne hbc with hbc | hbc <;>
    rcases lt_or_gt_of_ne hac with hac | hac <;>
    first
    | exact absurd (lt_trans hab hbc) (not_lt_of_gt hac)
    | exact absurd (lt_trans hac hbc) (not_lt_of_gt hab)
    | simp [heaviside_sub_neg_of_lt, *]

/-- Three-variable Heaviside partition identity on distinct proper times:
`θ(τ_i - τ_j) θ(τ_j - τ_k) + θ(τ_i - τ_k) θ(τ_k - τ_j) + θ(τ_k - τ_i) θ(τ_i - τ_j)
  = θ(τ_i - τ_j)`. -/
theorem heaviside_triple_add {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    heaviside (a - b) * heaviside (b - c) + heaviside (a - c) * heaviside (c - b) +
        heaviside (c - a) * heaviside (a - b) = heaviside (a - b) := by
  rw [heaviside_triple_eq hab hbc hac, ← add_mul, ← neg_sub a c,
    heaviside_add_heaviside_neg (sub_ne_zero.mpr hac), one_mul]

private lemma schwinger_exp_Ioi (a : ℂ) (ha : a.re < 0) :
    ∫ t : ℝ, (heaviside t : ℂ) * Complex.exp (a * t) = -1 / a := by
  have h1 : (fun t : ℝ ↦ (heaviside t : ℂ) * Complex.exp (a * t)) =
      Set.indicator (Set.Ioi 0) (fun t : ℝ ↦ Complex.exp (a * t)) := by
    ext t
    by_cases ht : 0 < t
    · rw [heaviside_of_pos ht, Complex.ofReal_one, one_mul,
        Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    · rw [heaviside_of_nonpos (not_lt.mp ht), Complex.ofReal_zero, zero_mul,
        Set.indicator_of_notMem (by simpa using ht)]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

private lemma schwinger_t_mul_exp_Ioi (a : ℂ) (ha : a.re < 0) :
    ∫ t : ℝ, (t : ℂ) * (heaviside t : ℂ) * Complex.exp (a * t) = 1 / a ^ 2 := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hr : 0 < -a.re := neg_pos.mpr ha
  have ha2 : a.re / 2 < 0 := div_neg_of_neg_of_pos ha two_pos
  have hint_norm : IntegrableOn (fun t : ℝ ↦ t * Real.exp (a.re * t)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 / (-a.re)) * Real.exp ((a.re / 2) * t))
        (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi ha2 0).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hexp : (-a.re / 2) * t ≤ Real.exp ((-a.re / 2) * t) := by
      have := Real.add_one_le_exp ((-a.re / 2) * t); linarith
    have hR : t = (2 / (-a.re)) * ((-a.re / 2) * t) := by
      have hre0 : a.re ≠ 0 := ha.ne
      field_simp [hre0]
    have hle : t * Real.exp (a.re * t) ≤ (2 / (-a.re)) * Real.exp ((a.re / 2) * t) := by
      calc
        t * Real.exp (a.re * t)
          = (2 / (-a.re)) * ((-a.re / 2) * t) * Real.exp (a.re * t) := by rw [← hR]
        _ ≤ ((2 / (-a.re)) * Real.exp ((-a.re / 2) * t)) * Real.exp (a.re * t) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.exp_pos _).le
        _ = (2 / (-a.re)) * Real.exp ((a.re / 2) * t) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le)]
    exact hle
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp (a * t)) (Set.Ioi 0) := by
    refine (integrable_norm_iff (by fun_prop)).mp ?_
    refine hint_norm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h1 : (fun t : ℝ ↦ (t : ℂ) * (heaviside t : ℂ) * Complex.exp (a * t)) =
      Set.indicator (Set.Ioi 0) (fun t : ℝ ↦ (t : ℂ) * Complex.exp (a * t)) := by
    ext t
    by_cases ht : 0 < t
    · rw [heaviside_of_pos ht, Complex.ofReal_one, mul_one,
        Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    · rw [heaviside_of_nonpos (not_lt.mp ht), Complex.ofReal_zero, mul_zero, zero_mul,
        Set.indicator_of_notMem (by simpa using ht)]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Ioi]
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) ?_
  have hibp : ∀ R : ℝ,
      (∫ t in (0 : ℝ)..R, (t : ℂ) * Complex.exp (a * t)) =
        (R : ℂ) * Complex.exp (a * R) / a - (Complex.exp (a * R) - 1) / a ^ 2 := by
    intro R
    have hc1 : Continuous fun _ : ℝ ↦ (1 : ℂ) := continuous_const
    have hc2 : Continuous fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (a * x) / a) (Complex.exp (a * t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul a
      convert ((Complex.hasDerivAt_exp (a * t)).comp t h1).div_const a using 1 <;>
        [rfl; field_simp [ha0]]
    have huv : (∫ t in (0 : ℝ)..R, (t : ℂ) * Complex.exp (a * t)) =
        ((R : ℂ) * (Complex.exp (a * R) / a) - ((0 : ℝ) : ℂ) * (Complex.exp (a * (0 : ℝ)) / a)) -
          ∫ t in (0 : ℝ)..R, (1 : ℂ) * (Complex.exp (a * t) / a) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ by simpa using (hasDerivAt_id t).ofReal_comp)
        (fun t _ ↦ hv t) (hc1.intervalIntegrable 0 R) (hc2.intervalIntegrable 0 R)
    have hint2 : (∫ t in (0 : ℝ)..R, (1 : ℂ) * (Complex.exp (a * t) / a)) =
        (Complex.exp (a * R) - 1) / a ^ 2 := by
      simp_rw [one_mul, div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex ha0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    rw [huv, hint2]
    simp only [Complex.ofReal_zero]
    ring
  simp_rw [hibp]
  have hlim1 : Tendsto (fun R : ℝ ↦ (R : ℂ) * Complex.exp (a * R) / a) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun R : ℝ ↦ ‖(R : ℂ) * Complex.exp (a * R) / a‖) atTop (𝓝 0) := by
      have hle : ∀ᶠ R : ℝ in atTop,
          ‖(R : ℂ) * Complex.exp (a * R) / a‖ ≤
            (2 / (-a.re * ‖a‖)) * Real.exp ((a.re / 2) * R) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have hexp : (-a.re / 2) * R ≤ Real.exp ((-a.re / 2) * R) := by
          have := Real.add_one_le_exp ((-a.re / 2) * R); linarith
        have hRle : R ≤ (2 / (-a.re)) * Real.exp ((-a.re / 2) * R) := by
          have hre0 : a.re ≠ 0 := ha.ne
          calc
            R = (2 / (-a.re)) * ((-a.re / 2) * R) := by field_simp [hre0]
            _ ≤ (2 / (-a.re)) * Real.exp ((-a.re / 2) * R) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        calc
          R * Real.exp (a.re * R) / ‖a‖
            ≤ ((2 / (-a.re)) * Real.exp ((-a.re / 2) * R)) * Real.exp (a.re * R) / ‖a‖ := by
                gcongr
          _ = (2 / (-a.re * ‖a‖)) * Real.exp ((a.re / 2) * R) := by
                rw [mul_assoc, ← Real.exp_add]; ring_nf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hle
      have hneg : Tendsto (fun R : ℝ ↦ (a.re / 2) * R) atTop atBot := by
        simpa [mul_comm] using tendsto_id.atTop_mul_const_of_neg ha2
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp ((a.re / 2) * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using hexp0.const_mul (2 / (-a.re * ‖a‖))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hlim2 : Tendsto (fun R : ℝ ↦ (Complex.exp (a * R) - 1) / a ^ 2) atTop
      (𝓝 ((0 - 1) / a ^ 2)) := by
    have hre : Tendsto (fun R : ℝ ↦ (a * (R : ℂ)).re) atTop atBot := by
      have : (fun R : ℝ ↦ (a * (R : ℂ)).re) = fun R : ℝ ↦ a.re * R := funext fun R ↦ by simp
      rw [this]
      simpa [mul_comm] using tendsto_id.atTop_mul_const_of_neg ha
    exact ((Complex.tendsto_exp_nhds_zero_iff.mpr hre).sub_const 1).div_const _
  have hgoal : (0 - (0 - 1) / a ^ 2 : ℂ) = 1 / a ^ 2 := by ring
  rw [← hgoal]
  exact hlim1.sub hlim2

/-- Schwinger proper-time integral representation of retarded (`σ = +1`) and advanced (`σ = -1`)
propagators:
`σ ∫ dτ θ(-σ τ) e^{-i A τ - ε |τ|} = i / (A + i σ ε)` for `ε > 0`. -/
theorem schwingerZeroInt {ε : ℝ} (hε : 0 < ε) (A σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (σ : ℂ) * ∫ τ : ℝ,
        (heaviside (-σ * τ) : ℂ) *
          Complex.exp (-Complex.I * (A : ℂ) * (τ : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ)) =
      Complex.I / ((A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)) := by
  rcases hσ with rfl | rfl
  · have hcomp := MeasureTheory.integral_neg_eq_self (fun τ : ℝ ↦
        (heaviside τ : ℂ) *
          Complex.exp (Complex.I * (A : ℂ) * (τ : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ)))
    have heq : (fun τ : ℝ ↦
        (heaviside (-1 * τ) : ℂ) *
          Complex.exp (-Complex.I * (A : ℂ) * (τ : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
        fun τ : ℝ ↦ (heaviside (-τ) : ℂ) *
          Complex.exp (Complex.I * (A : ℂ) * ((-τ : ℝ) : ℂ) - (ε : ℂ) * ((|-τ| : ℝ) : ℂ)) := by
      ext τ; simp only [abs_neg, Complex.ofReal_neg, neg_mul, one_mul]; ring_nf
    rw [heq, Complex.ofReal_one, one_mul, hcomp]
    have heq2 : (fun τ : ℝ ↦
        (heaviside τ : ℂ) *
          Complex.exp (Complex.I * (A : ℂ) * (τ : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
        fun τ : ℝ ↦ (heaviside τ : ℂ) * Complex.exp ((Complex.I * A - ε) * τ) := by
      ext τ
      rcases le_total 0 τ with hτ | hτ
      · simp only [abs_of_nonneg hτ]; ring_nf
      · simp [heaviside_of_nonpos hτ]
    have hre : (Complex.I * (A : ℂ) - (ε : ℂ)).re < 0 := by simp [hε]
    rw [heq2, schwinger_exp_Ioi _ hre]
    have hfact : Complex.I * (A : ℂ) - ε = Complex.I * ((A : ℂ) + Complex.I * (1 : ℂ) * ε) := by
      rw [mul_one, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]; ring
    rw [hfact, div_mul_eq_div_div, Complex.div_I]
    simp
  · have heq : (fun τ : ℝ ↦
        (heaviside (-(-1 : ℝ) * τ) : ℂ) *
          Complex.exp (-Complex.I * (A : ℂ) * (τ : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
        fun τ : ℝ ↦ (heaviside τ : ℂ) * Complex.exp ((-Complex.I * A - ε) * τ) := by
      ext τ
      rcases le_total 0 τ with hτ | hτ
      · simp only [abs_of_nonneg hτ, neg_neg, one_mul]; ring_nf
      · simp [heaviside_of_nonpos hτ]
    have hre : (-Complex.I * (A : ℂ) - (ε : ℂ)).re < 0 := by simp [hε]
    rw [heq, schwinger_exp_Ioi _ hre]
    have hfact : -Complex.I * (A : ℂ) - ε = -Complex.I * ((A : ℂ) - Complex.I * ε) := by
      rw [mul_sub, neg_mul, neg_mul, ← mul_assoc, Complex.I_mul_I]; ring
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    rw [hfact]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    rw [Complex.I_sq]
    ring

/-- Differentiated Schwinger proper-time integral for classical squared propagators:
`∫ dτ τ θ(σ τ) e^{i τ x - ε |τ|} = -σ / (x + i σ ε)^2` for `ε > 0` and `σ = ±1`. -/
theorem schwingerLinearInt {ε : ℝ} (hε : 0 < ε) (x σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∫ τ : ℝ,
        (τ : ℂ) * (heaviside (σ * τ) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
      -(σ : ℂ) / ((x : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)) ^ 2 := by
  rcases hσ with rfl | rfl
  · have heq : (fun τ : ℝ ↦
        (τ : ℂ) * (heaviside (1 * τ) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
        fun τ : ℝ ↦ (τ : ℂ) * (heaviside τ : ℂ) * Complex.exp ((Complex.I * x - ε) * τ) := by
      ext τ
      rcases le_total 0 τ with hτ | hτ
      · simp only [abs_of_nonneg hτ, one_mul]; ring_nf
      · simp [heaviside_of_nonpos hτ]
    have hre : (Complex.I * (x : ℂ) - (ε : ℂ)).re < 0 := by simp [hε]
    rw [heq, schwinger_t_mul_exp_Ioi _ hre]
    have hfact : Complex.I * (x : ℂ) - ε = Complex.I * ((x : ℂ) + Complex.I * (1 : ℂ) * ε) := by
      rw [mul_one, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]; ring
    simp only [Complex.ofReal_one]
    rw [hfact, mul_pow, Complex.I_sq, neg_one_mul, div_neg, neg_div]
  · have hcomp := MeasureTheory.integral_neg_eq_self (fun τ : ℝ ↦
        -(τ : ℂ) * (heaviside τ : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ)))
    have heq : (fun τ : ℝ ↦
        (τ : ℂ) * (heaviside ((-1 : ℝ) * τ) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
        fun τ : ℝ ↦ -((-τ : ℝ) : ℂ) * (heaviside (-τ) : ℂ) *
          Complex.exp (-Complex.I * ((-τ : ℝ) : ℂ) * (x : ℂ) -
            (ε : ℂ) * ((|-τ| : ℝ) : ℂ)) := by
      ext τ; simp only [abs_neg, Complex.ofReal_neg, neg_mul, one_mul, neg_neg]; ring_nf
    rw [heq, hcomp]
    have heq2 : (fun τ : ℝ ↦
        -(τ : ℂ) * (heaviside τ : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) =
        fun τ : ℝ ↦ -((τ : ℂ) * (heaviside τ : ℂ) *
          Complex.exp ((-Complex.I * x - ε) * τ)) := by
      ext τ
      rcases le_total 0 τ with hτ | hτ
      · simp only [abs_of_nonneg hτ]; ring_nf
      · simp [heaviside_of_nonpos hτ]
    have hre : (-Complex.I * (x : ℂ) - (ε : ℂ)).re < 0 := by simp [hε]
    rw [heq2, integral_neg, schwinger_t_mul_exp_Ioi _ hre]
    have hfact : -Complex.I * (x : ℂ) - ε = -Complex.I * ((x : ℂ) - Complex.I * ε) := by
      rw [mul_sub, neg_mul, neg_mul, ← mul_assoc, Complex.I_mul_I]; ring
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    rw [hfact, mul_pow, neg_sq, Complex.I_sq, neg_one_mul, div_neg, neg_neg]
    ring_nf

/-! ### Four-point Magnus and Feynman Compton amplitudes -/

/-- Full four-point Magnus Compton amplitude in the Schwinger proper-time representation combining
uncrossed and crossed retarded and advanced diagrams. -/
noncomputable def fourPointFullSchwinger (lam D₁ c₁₂ ε : ℝ) : ℂ :=
  ((Complex.I * lam) ^ 2 / 2) *
    ∫ τ₁₂ : ℝ, ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
      (Complex.exp (Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ)) -
        Complex.exp (-Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ))) *
      Complex.exp (Complex.I * (D₁ : ℂ) * (τ₁₂ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))

lemma fourPointFullSchwinger_def (lam D₁ c₁₂ ε : ℝ) :
    fourPointFullSchwinger lam D₁ c₁₂ ε =
      ((Complex.I * lam) ^ 2 / 2) *
        ∫ τ₁₂ : ℝ, ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
          (Complex.exp (Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ)) -
            Complex.exp (-Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ))) *
          Complex.exp (Complex.I * (D₁ : ℂ) * (τ₁₂ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ)) := by
  rfl

/-- Change of variables `τ₂₁ = -τ₁₂` under momentum conservation `D₁ + D₂ = 0` combines the
uncrossed and crossed four-point Magnus proper-time integrals into `fourPointFullSchwinger`. -/
theorem fourPoint_uncrossed_add_crossed (lam D₁ c₁₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((Complex.I * lam) ^ 2 / 2) *
        (∫ τ₁₂ : ℝ, ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
          Complex.exp (Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ)) *
          Complex.exp (Complex.I * (D₁ : ℂ) * (τ₁₂ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) +
      ((Complex.I * lam) ^ 2 / 2) *
        (∫ τ₂₁ : ℝ, ((heaviside (-τ₂₁) : ℂ) - (heaviside τ₂₁ : ℂ)) *
          Complex.exp (Complex.I * (c₁₂ : ℂ) * (τ₂₁ : ℂ)) *
          Complex.exp (-Complex.I * (D₁ : ℂ) * (τ₂₁ : ℂ) - (ε : ℂ) * ((|τ₂₁| : ℝ) : ℂ))) =
      fourPointFullSchwinger lam D₁ c₁₂ ε := by
  have hint_dom : Integrable (fun τ : ℝ ↦ Real.exp (-ε * |τ|)) := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_exp_mul_Iic hε 0).mono_set Set.Iio_subset_Iic_self
        |>.congr_fun (fun τ hτ ↦ by simp [abs_of_neg hτ]) measurableSet_Iio
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0).congr_fun
        (fun τ hτ ↦ by simp [abs_of_pos hτ]) measurableSet_Ioi
  have hmeas_heav : ∀ s : ℝ, Measurable (fun τ : ℝ ↦ (heaviside (s * τ) : ℂ)) := fun s ↦ by
    have hθeq : (fun τ : ℝ ↦ (heaviside (s * τ) : ℂ)) =
        fun τ : ℝ ↦ if 0 < s * τ then (1 : ℂ) else 0 := by
      ext τ; by_cases h : 0 < s * τ <;> simp [heaviside_def, h]
    rw [hθeq]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
      measurable_const measurable_const
  have hdiff_meas : Measurable (fun τ : ℝ ↦ (heaviside (-τ) : ℂ) - (heaviside τ : ℂ)) := by
    have hdiff_eq : (fun τ : ℝ ↦ (heaviside (-τ) : ℂ) - (heaviside τ : ℂ)) =
        (fun τ : ℝ ↦ (heaviside ((-1 : ℝ) * τ) : ℂ)) -
          (fun τ : ℝ ↦ (heaviside ((1 : ℝ) * τ) : ℂ)) := by
      ext τ; simp
    rw [hdiff_eq]
    exact (hmeas_heav (-1)).sub (hmeas_heav 1)
  have hdiff_norm : ∀ τ : ℝ, ‖(heaviside (-τ) : ℂ) - (heaviside τ : ℂ)‖ ≤ 1 := fun τ ↦ by
    rcases lt_trichotomy τ 0 with hτ | rfl | hτ
    · simp [heaviside_of_pos (neg_pos.mpr hτ), heaviside_of_nonpos hτ.le]
    · simp
    · simp [heaviside_of_nonpos (neg_nonpos.mpr hτ.le), heaviside_of_pos hτ]
  have hint_branch : ∀ c : ℝ, Integrable (fun τ₁₂ : ℝ ↦
      ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
        Complex.exp (Complex.I * (c : ℂ) * (τ₁₂ : ℂ)) *
        Complex.exp (Complex.I * (D₁ : ℂ) * (τ₁₂ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) := by
    intro c
    refine hint_dom.mono' ?_ (Eventually.of_forall fun τ ↦ ?_)
    · exact ((hdiff_meas.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (Complex.I * (c : ℂ) * (τ : ℂ)).re = 0 := by simp [Complex.mul_re]
      have hre2 : (Complex.I * (D₁ : ℂ) * (τ : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ)).re =
          -ε * |τ| := by
        simp [Complex.mul_re]
      rw [hre1, Real.exp_zero, mul_one, hre2]
      calc ‖(heaviside (-τ) : ℂ) - (heaviside τ : ℂ)‖ * Real.exp (-ε * |τ|)
          ≤ 1 * Real.exp (-ε * |τ|) := mul_le_mul_of_nonneg_right (hdiff_norm τ)
            (Real.exp_pos _).le
        _ = Real.exp (-ε * |τ|) := one_mul _
  have huncrossed := hint_branch c₁₂
  have hcrossed : Integrable (fun τ₁₂ : ℝ ↦
      ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
        Complex.exp (-Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ)) *
        Complex.exp (Complex.I * (D₁ : ℂ) * (τ₁₂ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) := by
    simpa [neg_mul] using hint_branch (-c₁₂)
  have hneg := MeasureTheory.integral_neg_eq_self (fun τ₂₁ : ℝ ↦
    ((heaviside (-τ₂₁) : ℂ) - (heaviside τ₂₁ : ℂ)) *
      Complex.exp (Complex.I * (c₁₂ : ℂ) * (τ₂₁ : ℂ)) *
      Complex.exp (-Complex.I * (D₁ : ℂ) * (τ₂₁ : ℂ) - (ε : ℂ) * ((|τ₂₁| : ℝ) : ℂ)))
  have hfun : (fun τ₁₂ : ℝ ↦
      ((heaviside (-(-τ₁₂)) : ℂ) - (heaviside (-τ₁₂) : ℂ)) *
        Complex.exp (Complex.I * (c₁₂ : ℂ) * ((-τ₁₂ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (D₁ : ℂ) * ((-τ₁₂ : ℝ) : ℂ) -
          (ε : ℂ) * ((|-τ₁₂| : ℝ) : ℂ))) =
      fun τ₁₂ : ℝ ↦ -(((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
        Complex.exp (-Complex.I * (c₁₂ : ℂ) * (τ₁₂ : ℂ)) *
        Complex.exp (Complex.I * (D₁ : ℂ) * (τ₁₂ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) := by
    ext τ₁₂; simp only [neg_neg, abs_neg, Complex.ofReal_neg]; ring_nf
  rw [← hneg, hfun, integral_neg, mul_neg, ← sub_eq_add_neg, ← mul_sub,
    ← integral_sub huncrossed hcrossed, fourPointFullSchwinger_def]
  congr 2; ext τ₁₂; ring

/-- Vanishing of the leading `O(ħ⁻¹)` hyperclassical contribution at `c₁₂ = 0` in the four-point
Magnus Compton amplitude. -/
@[simp] theorem fourPointFullSchwinger_zero_coupling (lam D₁ ε : ℝ) :
    fourPointFullSchwinger lam D₁ 0 ε = 0 := by
  simp [fourPointFullSchwinger_def]

/-- Classical four-point Magnus Compton amplitude as a Schwinger proper-time integral over
`τ₁₂ = τ₁ - τ₂`. -/
noncomputable def fourPointClassicalSchwinger (lam D₁ c₁₂ ε : ℝ) : ℂ :=
  Complex.I * (Complex.I * lam) ^ 2 * c₁₂ *
    ∫ τ₁₂ : ℝ, (τ₁₂ : ℂ) * ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
      Complex.exp (Complex.I * (τ₁₂ : ℂ) * (D₁ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))

lemma fourPointClassicalSchwinger_def (lam D₁ c₁₂ ε : ℝ) :
    fourPointClassicalSchwinger lam D₁ c₁₂ ε =
      Complex.I * (Complex.I * lam) ^ 2 * c₁₂ *
        ∫ τ₁₂ : ℝ, (τ₁₂ : ℂ) * ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
          Complex.exp (Complex.I * (τ₁₂ : ℂ) * (D₁ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ)) := by
  rfl

private lemma integrable_schwinger_linear {ε : ℝ} (hε : 0 < ε) (x σ : ℝ) :
    Integrable (fun τ : ℝ ↦ (τ : ℂ) * (heaviside (σ * τ) : ℂ) *
      Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ))) := by
  have hdom : Integrable (fun τ : ℝ ↦ (2 / ε) * Real.exp (-(ε / 2) * |τ|)) := by
    have heven : Integrable (fun τ : ℝ ↦ Real.exp (-(ε / 2) * |τ|)) := by
      rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
      refine ⟨?_, ?_⟩
      · refine (integrableOn_exp_mul_Iic (half_pos hε) 0).mono_set Set.Iio_subset_Iic_self
          |>.congr_fun (fun τ hτ ↦ by simp [abs_of_neg hτ]) measurableSet_Iio
      · rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hε)) 0).congr_fun
          (fun τ hτ ↦ by simp [abs_of_pos hτ]) measurableSet_Ioi
    exact heven.const_mul (2 / ε)
  refine hdom.mono' ?_ (Eventually.of_forall fun τ ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have hθeq : (fun τ : ℝ ↦ (heaviside (σ * τ) : ℂ)) =
        fun τ : ℝ ↦ if 0 < σ * τ then (1 : ℂ) else 0 := by
      ext τ; by_cases h : 0 < σ * τ <;> simp [heaviside_def, h]
    have hθ : Measurable (fun τ : ℝ ↦ (heaviside (σ * τ) : ℂ)) := by
      rw [hθeq]
      exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
        measurable_const measurable_const
    exact (continuous_ofReal.measurable.mul hθ).mul (by fun_prop)
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
    have hθ : ‖heaviside (σ * τ)‖ ≤ 1 := by
      by_cases h : 0 < σ * τ <;> simp [heaviside_def, h]
    have hre : (Complex.I * (τ : ℂ) * (x : ℂ) - (ε : ℂ) * ((|τ| : ℝ) : ℂ)).re = -ε * |τ| := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp : (ε / 2) * |τ| ≤ Real.exp ((ε / 2) * |τ|) := by
      have := Real.add_one_le_exp ((ε / 2) * |τ|); linarith
    have habs : ‖τ‖ ≤ (2 / ε) * Real.exp ((ε / 2) * |τ|) := by
      rw [Real.norm_eq_abs]
      calc |τ| = (2 / ε) * ((ε / 2) * |τ|) := by field_simp [hε.ne']
        _ ≤ (2 / ε) * Real.exp ((ε / 2) * |τ|) := by gcongr
    calc ‖τ‖ * ‖heaviside (σ * τ)‖ * Real.exp (-ε * |τ|)
        ≤ ((2 / ε) * Real.exp ((ε / 2) * |τ|)) * 1 * Real.exp (-ε * |τ|) := by gcongr
      _ = (2 / ε) * Real.exp (-(ε / 2) * |τ|) := by
            rw [mul_one, mul_assoc, ← Real.exp_add]; ring_nf

/-- Exact evaluation of the classical four-point Magnus Compton amplitude:
`iN_4 = i (i λ)^2 c_{12} (1 / (D_1 + i ε)^2 + 1 / (D_1 - i ε)^2)`. -/
theorem fourPoint_classical_eval (lam D₁ c₁₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    fourPointClassicalSchwinger lam D₁ c₁₂ ε =
      Complex.I * (Complex.I * lam) ^ 2 * c₁₂ *
        (1 / ((D₁ : ℂ) + Complex.I * ε) ^ 2 + 1 / ((D₁ : ℂ) - Complex.I * ε) ^ 2) := by
  rw [fourPointClassicalSchwinger_def]
  congr 1
  have hsub : (fun τ₁₂ : ℝ ↦
      (τ₁₂ : ℂ) * ((heaviside (-τ₁₂) : ℂ) - (heaviside τ₁₂ : ℂ)) *
        Complex.exp (Complex.I * (τ₁₂ : ℂ) * (D₁ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) =
      fun τ₁₂ : ℝ ↦
        ((τ₁₂ : ℂ) * (heaviside (-1 * τ₁₂) : ℂ) *
          Complex.exp (Complex.I * (τ₁₂ : ℂ) * (D₁ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) -
        ((τ₁₂ : ℂ) * (heaviside (1 * τ₁₂) : ℂ) *
          Complex.exp (Complex.I * (τ₁₂ : ℂ) * (D₁ : ℂ) - (ε : ℂ) * ((|τ₁₂| : ℝ) : ℂ))) := by
    ext τ₁₂; simp only [neg_mul, one_mul]; ring
  rw [hsub, integral_sub (integrable_schwinger_linear hε D₁ (-1))
    (integrable_schwinger_linear hε D₁ 1),
    schwingerLinearInt hε D₁ (-1) (Or.inr rfl), schwingerLinearInt hε D₁ 1 (Or.inl rfl)]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring

/-- Exact comparison between the tree-level four-point Feynman amplitude `iT_4` expanded through
classical order `O(1)` (`O(ħ⁻¹)` hyperclassical sum plus `O(1)` linear-in-`c_{12}` term) and the
classical four-point Magnus amplitude `iN_4` at finite `ε > 0`: their difference is the exact
hyperclassical term `-λ^2 (2 ε / (D_1^2 + ε^2))`, which tends to `-λ^2 π δ(p̄ · q_1)`. -/
theorem fourPoint_feynman_sub_magnus (lam D₁ c₁₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((Complex.I * lam) ^ 2 *
        (Complex.I / (-(D₁ : ℂ) + Complex.I * ε) + Complex.I / ((D₁ : ℂ) + Complex.I * ε)) +
      Complex.I * (Complex.I * lam) ^ 2 * c₁₂ *
        (1 / (-(D₁ : ℂ) + Complex.I * ε) ^ 2 + 1 / ((D₁ : ℂ) + Complex.I * ε) ^ 2)) -
      fourPointClassicalSchwinger lam D₁ c₁₂ ε =
      -((lam : ℂ) ^ 2) * ((2 * (ε : ℂ)) / ((D₁ : ℂ) ^ 2 + (ε : ℂ) ^ 2)) := by
  rw [fourPoint_classical_eval lam D₁ c₁₂ hε]
  have h1 : -(D₁ : ℂ) + Complex.I * ε ≠ 0 := by
    intro h; have hi := congr_arg Complex.im h; simp at hi; linarith
  have h2 : (D₁ : ℂ) + Complex.I * ε ≠ 0 := by
    intro h; have hi := congr_arg Complex.im h; simp at hi; linarith
  have h3 : (D₁ : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    intro h; have hr := congr_arg Complex.re h
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re] at hr
    nlinarith
  have hsq : (-(D₁ : ℂ) + Complex.I * ε) ^ 2 = ((D₁ : ℂ) - Complex.I * ε) ^ 2 := by ring
  rw [hsq]
  have hnum : Complex.I / (-(D₁ : ℂ) + Complex.I * ε) + Complex.I / ((D₁ : ℂ) + Complex.I * ε) =
      (2 * (ε : ℂ)) / ((D₁ : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
    field_simp [h1, h2, h3]
    linear_combination (2 * (ε : ℂ) * (D₁ : ℂ) ^ 2) * Complex.I_sq
  have hilam : (Complex.I * (lam : ℂ)) ^ 2 = -((lam : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hnum, hilam]
  ring

private lemma complex_sq_add_one_ne_zero (y : ℝ) : (y : ℂ) ^ 2 + 1 ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re] at hre
  nlinarith

/-- In the four-point two-propagator Schwinger integrand, the Feynman-minus-Magnus difference
`-λ^2 (2 ε / ((2 p̄ · q_1)^2 + ε^2))` tends to `-λ^2 π φ(0)` against any Schwartz test function `φ`
as `ε → 0⁺`. -/
theorem tendsto_integral_fourPoint_feynman_sub_magnus (lam : ℝ) (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ,
      (-((lam : ℂ) ^ 2) * ((2 * (ε : ℂ)) / ((2 * (x : ℂ)) ^ 2 + (ε : ℂ) ^ 2))) * φ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-((lam : ℂ) ^ 2) * (Real.pi : ℂ) * φ 0)) := by
  have hcore : Tendsto (fun ε : ℝ ↦
      ∫ x : ℝ, ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (x / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi : ℂ) * φ 0)) := by
    have hscaled : ∀ ε : ℝ, 0 < ε →
        (∫ x : ℝ, ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (x / 2)) =
          ∫ y : ℝ, ((1 : ℂ) / ((y : ℂ) ^ 2 + 1)) * φ ((ε * y) / 2) := by
      intro ε hε
      have hsub := MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (x / 2)) ε
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hmul : (ε : ℂ) * (|(ε⁻¹ : ℝ)| •
          ∫ x : ℝ, ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (x / 2)) =
          ∫ x : ℝ, ((ε : ℂ) / ((x : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (x / 2) := by
        rw [abs_of_pos (inv_pos.mpr hε), Complex.real_smul, Complex.ofReal_inv,
          ← mul_assoc, mul_inv_cancel₀ hεC, one_mul]
      rw [← hmul, ← hsub, ← integral_const_mul]
      congr 1; ext y; simp only [Complex.ofReal_mul]; field_simp [hεC]
    have hdom : ∀ ε : ℝ, 0 < ε → ∀ y : ℝ,
        ‖((1 : ℂ) / ((y : ℂ) ^ 2 + 1)) * φ ((ε * y) / 2)‖ ≤
          (‖φ.toBoundedContinuousFunction‖) * (1 / (y ^ 2 + 1)) := by
      intro ε _ y
      rw [norm_mul, norm_div, norm_one]
      have hden : ‖(y : ℂ) ^ 2 + 1‖ = y ^ 2 + 1 := by
        have hpos : (0 : ℝ) ≤ y ^ 2 + 1 := by positivity
        rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg hpos]
      rw [hden]
      have hφ : ‖φ ((ε * y) / 2)‖ ≤ ‖φ.toBoundedContinuousFunction‖ :=
        BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction _
      rw [mul_comm]; gcongr
    have hint_inv :
        Integrable (fun y : ℝ ↦ (‖φ.toBoundedContinuousFunction‖) * (1 / (y ^ 2 + 1))) :=
      (integrable_inv_one_add_sq.const_mul ‖φ.toBoundedContinuousFunction‖).congr
        (Eventually.of_forall fun y ↦ by simp only [one_div, add_comm])
    have hlim : Tendsto (fun ε : ℝ ↦
        ∫ y : ℝ, ((1 : ℂ) / ((y : ℂ) ^ 2 + 1)) * φ ((ε * y) / 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y : ℝ, ((1 : ℂ) / ((y : ℂ) ^ 2 + 1)) * φ ((0 * y) / 2))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ ↦ (‖φ.toBoundedContinuousFunction‖) * (1 / (y ^ 2 + 1))) ?_ ?_ hint_inv ?_
      · exact Eventually.of_forall fun ε ↦ Continuous.aestronglyMeasurable
          ((Continuous.div₀ (by fun_prop) (by fun_prop) complex_sq_add_one_ne_zero).mul
            (φ.continuous.comp (by fun_prop)))
      · exact eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ Eventually.of_forall (hdom ε hε)
      · refine Eventually.of_forall fun y ↦ Tendsto.const_mul _ ?_
        have hc : Continuous fun ε : ℝ ↦ (ε * y) / 2 := by fun_prop
        exact ((φ.continuous.tendsto ((0 * y) / 2)).comp hc.continuousAt).mono_left
          nhdsWithin_le_nhds
    have hpi : (∫ y : ℝ, ((1 : ℂ) / ((y : ℂ) ^ 2 + 1)) * φ ((0 * y) / 2)) =
        (Real.pi : ℂ) * φ 0 := by
      simp only [zero_mul, zero_div]; rw [integral_mul_const]
      have hreal : (∫ y : ℝ, (1 : ℂ) / ((y : ℂ) ^ 2 + 1)) = (Real.pi : ℂ) := by
        have hfun : (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) ^ 2 + 1)) =
            fun y : ℝ ↦ ((1 / (y ^ 2 + 1) : ℝ) : ℂ) := funext fun y ↦ by push_cast; rfl
        rw [hfun, integral_complex_ofReal]
        simpa [one_div, add_comm] using integral_univ_inv_one_add_sq
      rw [hreal]
    rw [hpi] at hlim
    exact hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hscaled ε hε).symm)
  have hrewrite : ∀ ε : ℝ, 0 < ε →
      (∫ x : ℝ, (-((lam : ℂ) ^ 2) * ((2 * (ε : ℂ)) / ((2 * (x : ℂ)) ^ 2 + (ε : ℂ) ^ 2))) * φ x) =
      -((lam : ℂ) ^ 2) * ∫ u : ℝ, ((ε : ℂ) / ((u : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (u / 2) := by
    intro ε _
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ((ε : ℂ) / ((u : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (u / 2)) (2 : ℝ)
    have h2 : (2 : ℂ) * (|(2⁻¹ : ℝ)| •
        ∫ u : ℝ, ((ε : ℂ) / ((u : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (u / 2)) =
        ∫ u : ℝ, ((ε : ℂ) / ((u : ℂ) ^ 2 + (ε : ℂ) ^ 2)) * φ (u / 2) := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), Complex.real_smul]; push_cast; ring
    rw [← h2, ← hsub, ← integral_const_mul, ← integral_const_mul]
    congr 1; ext x
    have hx : 2 * x / 2 = x := by ring
    rw [hx]; push_cast; ring
  have hfinal := hcore.const_mul (-((lam : ℂ) ^ 2))
  have heq_lim : -((lam : ℂ) ^ 2) * ((Real.pi : ℂ) * φ 0) =
      -((lam : ℂ) ^ 2) * (Real.pi : ℂ) * φ 0 := by ring
  rw [heq_lim] at hfinal
  exact hfinal.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hrewrite ε hε).symm)

/-! ### Five-point Magnus amplitude: `O(ħ⁻²)` cancellation, `O(ħ⁻¹)` parity, and trees -/

/-- Five-point chain Murua coefficients `ω(σ₁, σ₂)`: `1/3` when `σ₁ = σ₂` and `1/6` when
`σ₁ ≠ σ₂`. -/
noncomputable def chainMuruaThree (σ₁ σ₂ : ℝ) : ℝ := if σ₁ = σ₂ then 1 / 3 else 1 / 6

lemma chainMuruaThree_def (σ₁ σ₂ : ℝ) :
    chainMuruaThree σ₁ σ₂ = if σ₁ = σ₂ then 1 / 3 else 1 / 6 := by rfl

@[simp]
lemma chainMuruaThree_self (σ : ℝ) : chainMuruaThree σ σ = 1 / 3 := by
  simp [chainMuruaThree_def]

lemma chainMuruaThree_neg (σ₁ σ₂ : ℝ) : chainMuruaThree (-σ₁) (-σ₂) = chainMuruaThree σ₁ σ₂ := by
  simp only [chainMuruaThree_def, neg_inj]

/-- Relative ordering sign `s_ρ(i, j) = +1` if `i` appears before `j` in `ρ`, else `-1`. -/
def orderSign {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  if ρ⁻¹ i < ρ⁻¹ j then 1 else -1

lemma orderSign_def {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i j : Fin n) :
    orderSign ρ i j = if ρ⁻¹ i < ρ⁻¹ j then 1 else -1 := by rfl

lemma orderSign_sq {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i j : Fin n) : orderSign ρ i j ^ 2 = 1 := by
  by_cases h : ρ⁻¹ i < ρ⁻¹ j
  · rw [orderSign_def, ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), one_pow]
  · rw [orderSign_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]; norm_num

lemma orderSign_mul_revPerm {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) {i j : Fin (n + 1)}
    (hij : i ≠ j) : orderSign (ρ * Fin.revPerm) i j = -orderSign ρ i j := by
  have hne : ρ⁻¹ i ≠ ρ⁻¹ j := ρ⁻¹.injective.ne hij
  have hrev : (ρ * Fin.revPerm)⁻¹ = Fin.revPerm * ρ⁻¹ := by ext x; simp [mul_inv_rev]
  have hlt_iff : ((ρ * Fin.revPerm)⁻¹ : Equiv.Perm (Fin (n + 1))) i <
      ((ρ * Fin.revPerm)⁻¹ : Equiv.Perm (Fin (n + 1))) j ↔ ρ⁻¹ j < ρ⁻¹ i := by
    rw [hrev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev]
  by_cases h : ρ⁻¹ i < ρ⁻¹ j
  · have hnot : ¬ ((ρ * Fin.revPerm)⁻¹ : Equiv.Perm (Fin (n + 1))) i <
        ((ρ * Fin.revPerm)⁻¹ : Equiv.Perm (Fin (n + 1))) j :=
      hlt_iff.not.mpr (not_lt.mpr h.le)
    rw [orderSign_def, orderSign_def, ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnot)]
  · have hlt : ρ⁻¹ j < ρ⁻¹ i := lt_of_le_of_ne (not_lt.mp h) hne.symm
    have hyes : ((ρ * Fin.revPerm)⁻¹ : Equiv.Perm (Fin (n + 1))) i <
        ((ρ * Fin.revPerm)⁻¹ : Equiv.Perm (Fin (n + 1))) j := hlt_iff.mpr hlt
    rw [orderSign_def, orderSign_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
      ite_eq_left_iff.mpr (fun h' ↦ absurd hyes h'), neg_neg]

/-- Dressed five-point causal proper-time weight `Θ_ρ^M(τ)`. -/
noncomputable def dressedThetaThree (ρ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * heaviside (τ (ρ 0) - τ (ρ 1)) * heaviside (τ (ρ 1) - τ (ρ 2)) +
  (1 / 3 : ℝ) * heaviside (τ (ρ 1) - τ (ρ 0)) * heaviside (τ (ρ 2) - τ (ρ 1)) -
  (1 / 6 : ℝ) * heaviside (τ (ρ 0) - τ (ρ 1)) * heaviside (τ (ρ 2) - τ (ρ 1)) -
  (1 / 6 : ℝ) * heaviside (τ (ρ 1) - τ (ρ 0)) * heaviside (τ (ρ 1) - τ (ρ 2))

lemma dressedThetaThree_def (ρ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) :
    dressedThetaThree ρ τ =
      (1 / 3 : ℝ) * heaviside (τ (ρ 0) - τ (ρ 1)) * heaviside (τ (ρ 1) - τ (ρ 2)) +
      (1 / 3 : ℝ) * heaviside (τ (ρ 1) - τ (ρ 0)) * heaviside (τ (ρ 2) - τ (ρ 1)) -
      (1 / 6 : ℝ) * heaviside (τ (ρ 0) - τ (ρ 1)) * heaviside (τ (ρ 2) - τ (ρ 1)) -
      (1 / 6 : ℝ) * heaviside (τ (ρ 1) - τ (ρ 0)) * heaviside (τ (ρ 1) - τ (ρ 2)) := by rfl

/-- Equivalence between the explicit Heaviside combination `dressedThetaThree` and the sum over
retarded/advanced causal assignments `σ₁, σ₂ ∈ {+1, -1}` weighted by `chainMuruaThree`. -/
theorem dressedThetaThree_eq_causal_sum (ρ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) :
    dressedThetaThree ρ τ =
      ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2,
        (if σ₁ = 0 then (1 : ℝ) else -1) * (if σ₂ = 0 then (1 : ℝ) else -1) *
          chainMuruaThree (if σ₁ = 0 then (1 : ℝ) else -1) (if σ₂ = 0 then (1 : ℝ) else -1) *
          heaviside (-(if σ₁ = 0 then (1 : ℝ) else -1) * (τ (ρ 0) - τ (ρ 1))) *
          heaviside (-(if σ₂ = 0 then (1 : ℝ) else -1) * (τ (ρ 1) - τ (ρ 2))) := by
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, chainMuruaThree_def,
    show (1 : ℝ) ≠ -1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num, dressedThetaThree_def]
  have hneg (x y : ℝ) : -1 * (x - y) = y - x := by ring
  have hone (x y : ℝ) : -(-1 : ℝ) * (x - y) = x - y := by ring
  simp only [neg_mul, one_mul, neg_neg]
  have h1 : -(τ (ρ 0) - τ (ρ 1)) = τ (ρ 1) - τ (ρ 0) := by ring
  have h2 : -(τ (ρ 1) - τ (ρ 2)) = τ (ρ 2) - τ (ρ 1) := by ring
  rw [h1, h2]
  ring

lemma dressedThetaThree_mul_revPerm (ρ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) :
    dressedThetaThree (ρ * Fin.revPerm) τ = dressedThetaThree ρ τ := by
  simp only [dressedThetaThree_def, Equiv.Perm.mul_apply, Fin.revPerm_apply]
  change
    (1 / 3 : ℝ) * heaviside (τ (ρ 2) - τ (ρ 1)) * heaviside (τ (ρ 1) - τ (ρ 0)) +
      (1 / 3 : ℝ) * heaviside (τ (ρ 1) - τ (ρ 2)) * heaviside (τ (ρ 0) - τ (ρ 1)) -
      (1 / 6 : ℝ) * heaviside (τ (ρ 2) - τ (ρ 1)) * heaviside (τ (ρ 0) - τ (ρ 1)) -
      (1 / 6 : ℝ) * heaviside (τ (ρ 1) - τ (ρ 2)) * heaviside (τ (ρ 1) - τ (ρ 0)) = _
  ring

private def perm3 (f g : Fin 3 → Fin 3) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 3) := ⟨f, g, hfg, hgf⟩

private def fin3PermEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun
    | 0 => perm3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)
    | 1 => perm3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
    | 2 => perm3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)
    | 3 => perm3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)
    | 4 => perm3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)
    | 5 => perm3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)
  invFun ρ :=
    if ρ 0 = 0 then if ρ 1 = 1 then 0 else 1
    else if ρ 0 = 1 then if ρ 1 = 0 then 2 else 3
    else if ρ 1 = 0 then 4 else 5
  left_inv i := by fin_cases i <;> decide
  right_inv ρ := by
    ext x
    have h0 : ρ 0 = 0 ∨ ρ 0 = 1 ∨ ρ 0 = 2 := by omega
    have h1 : ρ 1 = 0 ∨ ρ 1 = 1 ∨ ρ 1 = 2 := by omega
    have h2 : ρ 2 = 0 ∨ ρ 2 = 1 ∨ ρ 2 = 2 := by omega
    have h01 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
    have h02 : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
    have h12 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2
    all_goals first
      | exact False.elim (h01 (h0.trans h1.symm))
      | exact False.elim (h02 (h0.trans h2.symm))
      | exact False.elim (h12 (h1.trans h2.symm))
      | (fin_cases x <;> simp [perm3, h0, h1, h2])

private lemma dressedThetaThree_wlog (τ : Fin 3 → ℝ) (h01 : τ 0 < τ 1) (h12 : τ 1 < τ 2) :
    (∑ ρ : Equiv.Perm (Fin 3), dressedThetaThree ρ τ = 0) ∧
      (∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
        ∑ ρ : Equiv.Perm (Fin 3), orderSign ρ a b * orderSign ρ b c * dressedThetaThree ρ τ =
          4 * ((1 / 3 : ℝ) * heaviside (τ a - τ b) * heaviside (τ b - τ c) +
            (1 / 3 : ℝ) * heaviside (τ b - τ a) * heaviside (τ c - τ b) -
            (1 / 6 : ℝ) * heaviside (τ a - τ b) * heaviside (τ c - τ b) -
            (1 / 6 : ℝ) * heaviside (τ b - τ a) * heaviside (τ b - τ c))) := by
  have hsm : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> [exact h01; exact h12]
  have hd : ∀ ρ : Equiv.Perm (Fin 3), dressedThetaThree ρ τ =
      (1 / 3 : ℝ) * (if ρ 1 < ρ 0 then 1 else 0) * (if ρ 2 < ρ 1 then 1 else 0) +
      (1 / 3 : ℝ) * (if ρ 0 < ρ 1 then 1 else 0) * (if ρ 1 < ρ 2 then 1 else 0) -
      (1 / 6 : ℝ) * (if ρ 1 < ρ 0 then 1 else 0) * (if ρ 1 < ρ 2 then 1 else 0) -
      (1 / 6 : ℝ) * (if ρ 0 < ρ 1 then 1 else 0) * (if ρ 2 < ρ 1 then 1 else 0) := by
    intro ρ; rw [dressedThetaThree_def]; simp only [heaviside_def, sub_pos, hsm.lt_iff_lt]
  simp_rw [hd]
  constructor
  · rw [← Fintype.sum_equiv fin3PermEquiv _ _ fun _ ↦ rfl]
    norm_num [Fin.sum_univ_six, fin3PermEquiv, perm3]
  · intro a b c hab hbc hac
    simp_rw [orderSign_def, heaviside_def, sub_pos, hsm.lt_iff_lt]
    rw [← Fintype.sum_equiv fin3PermEquiv _ _ fun _ ↦ rfl]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact False.elim (hab rfl) | exact False.elim (hbc rfl) |
        exact False.elim (hac rfl) | norm_num [Fin.sum_univ_six, fin3PermEquiv, perm3]

private lemma real_lt_or_gt {x y : ℝ} (h : x ≠ y) :
    @LT.lt ℝ Real.instLT x y ∨ @LT.lt ℝ Real.instLT y x := lt_or_gt_of_ne h

private lemma exists_perm_sortThree {τ : Fin 3 → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    ∃ π : Equiv.Perm (Fin 3), τ (π 0) < τ (π 1) ∧ τ (π 1) < τ (π 2) := by
  rcases real_lt_or_gt (@hτ 0 1 (by decide)) with h01 | h01 <;>
    rcases real_lt_or_gt (@hτ 1 2 (by decide)) with h12 | h12 <;>
    rcases real_lt_or_gt (@hτ 0 2 (by decide)) with h02 | h02
  · exact ⟨perm3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide), h01, h12⟩
  · exact absurd (lt_trans h01 h12) (not_lt_of_gt h02)
  · exact ⟨perm3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide), h02, h12⟩
  · exact ⟨perm3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide), h02, h01⟩
  · exact ⟨perm3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide), h01, h02⟩
  · exact ⟨perm3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide), h12, h02⟩
  · exact absurd (lt_trans h02 h12) (not_lt_of_gt h01)
  · exact ⟨perm3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide), h12, h01⟩

/-- Vanishing of the leading `O(ħ⁻²)` hyperclassical integrand at five points:
`∑ ρ ∈ S_3, Θ_ρ^M = 0` for any distinct proper times. -/
theorem sum_dressedThetaThree_eq_zero {τ : Fin 3 → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    ∑ ρ : Equiv.Perm (Fin 3), dressedThetaThree ρ τ = 0 := by
  obtain ⟨π, h01, h12⟩ := exists_perm_sortThree hτ
  have h := (dressedThetaThree_wlog (fun i ↦ τ (π i)) h01 h12).1
  have hsum : (∑ ρ : Equiv.Perm (Fin 3), dressedThetaThree ρ (fun i ↦ τ (π i))) =
      ∑ σ : Equiv.Perm (Fin 3), dressedThetaThree σ τ :=
    Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ ↦ by simp [dressedThetaThree_def]
  exact hsum ▸ h

/-- Pairwise cancellation of the subleading `O(ħ⁻¹)` hyperclassical contribution at five points
under simultaneous reversal of emission ordering and causal arrows:
`∑ ρ ∈ S_3, s_ρ(i, j) Θ_ρ^M = 0` for `i ≠ j`. -/
theorem sum_orderSign_dressedThetaThree_eq_zero {i j : Fin 3} (hij : i ≠ j)
    (τ : Fin 3 → ℝ) :
    ∑ ρ : Equiv.Perm (Fin 3), orderSign ρ i j * dressedThetaThree ρ τ = 0 := by
  have hinv : (∑ ρ : Equiv.Perm (Fin 3), orderSign (ρ * Fin.revPerm) i j *
      dressedThetaThree (ρ * Fin.revPerm) τ) =
      ∑ ρ : Equiv.Perm (Fin 3), orderSign ρ i j * dressedThetaThree ρ τ :=
    Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun _ ↦ rfl
  have hneg : (∑ ρ : Equiv.Perm (Fin 3), orderSign (ρ * Fin.revPerm) i j *
      dressedThetaThree (ρ * Fin.revPerm) τ) =
      - ∑ ρ : Equiv.Perm (Fin 3), orderSign ρ i j * dressedThetaThree ρ τ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [orderSign_mul_revPerm ρ hij, dressedThetaThree_mul_revPerm ρ τ]; ring
  linarith

/-- Sign-weighted sum over `S_3` for the five-point spanning tree with central vertex `b` and
leaves `a, c`: `∑ ρ ∈ S_3, s_ρ(a, b) s_ρ(b, c) Θ_ρ^M = 4 Θ_{abc}^M`. -/
theorem fivePoint_tree_sign_sum {τ : Fin 3 → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j)
    {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∑ ρ : Equiv.Perm (Fin 3), orderSign ρ a b * orderSign ρ b c * dressedThetaThree ρ τ =
      4 * ((1 / 3 : ℝ) * heaviside (τ a - τ b) * heaviside (τ b - τ c) +
        (1 / 3 : ℝ) * heaviside (τ b - τ a) * heaviside (τ c - τ b) -
        (1 / 6 : ℝ) * heaviside (τ a - τ b) * heaviside (τ c - τ b) -
        (1 / 6 : ℝ) * heaviside (τ b - τ a) * heaviside (τ b - τ c)) := by
  obtain ⟨π, h01, h12⟩ := exists_perm_sortThree hτ
  have h := (dressedThetaThree_wlog (fun i ↦ τ (π i)) h01 h12).2
    (π⁻¹ a) (π⁻¹ b) (π⁻¹ c) (π⁻¹.injective.ne hab) (π⁻¹.injective.ne hbc)
    (π⁻¹.injective.ne hac)
  have hpi (x : Fin 3) : π (π⁻¹ x) = x := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  simp only [hpi] at h
  rw [← h]
  refine Fintype.sum_equiv (Equiv.mulLeft π⁻¹) _ _ fun σ ↦ ?_
  have hs1 : orderSign (π⁻¹ * σ) (π⁻¹ a) (π⁻¹ b) = orderSign σ a b := by
    simp [orderSign_def, mul_inv_rev]
  have hs2 : orderSign (π⁻¹ * σ) (π⁻¹ b) (π⁻¹ c) = orderSign σ b c := by
    simp [orderSign_def, mul_inv_rev]
  have ht : dressedThetaThree (π⁻¹ * σ) (fun i ↦ τ (π i)) = dressedThetaThree σ τ := by
    simp [dressedThetaThree_def]
  change _ = orderSign (π⁻¹ * σ) (π⁻¹ a) (π⁻¹ b) * orderSign (π⁻¹ * σ) (π⁻¹ b) (π⁻¹ c) *
    dressedThetaThree (π⁻¹ * σ) (fun i ↦ τ (π i))
  rw [hs1, hs2, ht]

/-- Propagator block `P_b(D_a, D_{ab})` appearing in the classical five-point Magnus Compton
amplitude. -/
noncomputable def fivePointTreePropagatorBlock (Da Dab ε : ℝ) : ℂ :=
  (1 / 3 : ℂ) * (1 / ((Da : ℂ) + Complex.I * ε) ^ 2) * (1 / ((Dab : ℂ) + Complex.I * ε) ^ 2) +
  (1 / 3 : ℂ) * (1 / ((Da : ℂ) - Complex.I * ε) ^ 2) * (1 / ((Dab : ℂ) - Complex.I * ε) ^ 2) +
  (1 / 6 : ℂ) * (1 / ((Da : ℂ) + Complex.I * ε) ^ 2) * (1 / ((Dab : ℂ) - Complex.I * ε) ^ 2) +
  (1 / 6 : ℂ) * (1 / ((Da : ℂ) - Complex.I * ε) ^ 2) * (1 / ((Dab : ℂ) + Complex.I * ε) ^ 2)

lemma fivePointTreePropagatorBlock_def (Da Dab ε : ℝ) :
    fivePointTreePropagatorBlock Da Dab ε =
      (1 / 3 : ℂ) * (1 / ((Da : ℂ) + Complex.I * ε) ^ 2) *
        (1 / ((Dab : ℂ) + Complex.I * ε) ^ 2) +
      (1 / 3 : ℂ) * (1 / ((Da : ℂ) - Complex.I * ε) ^ 2) *
        (1 / ((Dab : ℂ) - Complex.I * ε) ^ 2) +
      (1 / 6 : ℂ) * (1 / ((Da : ℂ) + Complex.I * ε) ^ 2) *
        (1 / ((Dab : ℂ) - Complex.I * ε) ^ 2) +
      (1 / 6 : ℂ) * (1 / ((Da : ℂ) - Complex.I * ε) ^ 2) *
        (1 / ((Dab : ℂ) + Complex.I * ε) ^ 2) := by
  rfl

lemma fivePointTreePropagatorBlock_symm_of_sum_eq_zero {Da Db Dc : ℝ}
    (hsum : Da + Db + Dc = 0) (ε : ℝ) :
    fivePointTreePropagatorBlock Da (Da + Db) ε =
      fivePointTreePropagatorBlock Dc (Dc + Db) ε := by
  have h1 : Dc = -(Da + Db) := by linarith
  have h2 : -(Da + Db) + Db = -Da := by ring
  rw [h1, h2]
  simp only [fivePointTreePropagatorBlock_def, Complex.ofReal_neg, Complex.ofReal_add]
  have sq_neg_add (x y : ℂ) : (-x + y) ^ 2 = (x - y) ^ 2 := by ring
  have sq_neg_sub (x y : ℂ) : (-x - y) ^ 2 = (x + y) ^ 2 := by ring
  rw [sq_neg_add (Da + Db) (Complex.I * ε), sq_neg_sub (Da + Db) (Complex.I * ε),
    sq_neg_add Da (Complex.I * ε), sq_neg_sub Da (Complex.I * ε)]
  ring

/-- Factorized Schwinger proper-time evaluation for the five-point spanning tree with central vertex
`b` and leaves `a, c`. -/
theorem fivePoint_tree_back_integration (Da Dab : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (4 : ℂ) * ∑ σa : Fin 2, ∑ σb : Fin 2,
      ((chainMuruaThree (if σa = 0 then (1 : ℝ) else -1)
        (if σb = 0 then (1 : ℝ) else -1) : ℂ) *
        ((if σa = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
        ((if σb = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
        (∫ τab : ℝ, (τab : ℂ) *
          (heaviside (-(if σa = 0 then (1 : ℝ) else -1) * τab) : ℂ) *
          Complex.exp (Complex.I * (τab : ℂ) * (Da : ℂ) - (ε : ℂ) * ((|τab| : ℝ) : ℂ))) *
        (∫ τbc : ℝ, (τbc : ℂ) *
          (heaviside (-(if σb = 0 then (1 : ℝ) else -1) * τbc) : ℂ) *
          Complex.exp (Complex.I * (τbc : ℂ) * (Dab : ℂ) - (ε : ℂ) * ((|τbc| : ℝ) : ℂ)))) =
      4 * fivePointTreePropagatorBlock Da Dab ε := by
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, neg_neg]
  rw [schwingerLinearInt hε Da (-1) (Or.inr rfl), schwingerLinearInt hε Da 1 (Or.inl rfl),
    schwingerLinearInt hε Dab (-1) (Or.inr rfl), schwingerLinearInt hε Dab 1 (Or.inl rfl),
    fivePointTreePropagatorBlock_def]
  simp only [chainMuruaThree_def, ↓reduceIte, show (1 : ℝ) ≠ -1 by norm_num,
    show (-1 : ℝ) ≠ 1 by norm_num]
  push_cast; ring

/-- Second-order soft expansion `X_3^{(2)}` of the five-point Magnus integrand: for any couplings
`c` and distinct proper times `τ`, all repeated-edge squares `c_{ij}^2 τ_{ij}^2` vanish by
`sum_dressedThetaThree_eq_zero`, leaving only the three spanning trees. -/
theorem fivePoint_second_order_expansion (c : Fin 3 → Fin 3 → ℝ)
    (τ : Fin 3 → ℝ) (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    -(1 / 2 : ℝ) * ∑ ρ : Equiv.Perm (Fin 3),
        (orderSign ρ 0 1 * c 0 1 * (τ 0 - τ 1) +
         orderSign ρ 0 2 * c 0 2 * (τ 0 - τ 2) +
         orderSign ρ 1 2 * c 1 2 * (τ 1 - τ 2)) ^ 2 * dressedThetaThree ρ τ =
      - c 0 1 * c 0 2 * (τ 0 - τ 1) * (τ 0 - τ 2) *
          (∑ ρ : Equiv.Perm (Fin 3),
            orderSign ρ 0 1 * orderSign ρ 0 2 * dressedThetaThree ρ τ) -
        c 0 1 * c 1 2 * (τ 0 - τ 1) * (τ 1 - τ 2) *
          (∑ ρ : Equiv.Perm (Fin 3),
            orderSign ρ 0 1 * orderSign ρ 1 2 * dressedThetaThree ρ τ) -
        c 0 2 * c 1 2 * (τ 0 - τ 2) * (τ 1 - τ 2) *
          (∑ ρ : Equiv.Perm (Fin 3),
            orderSign ρ 0 2 * orderSign ρ 1 2 * dressedThetaThree ρ τ) := by
  set a01 : ℝ := c 0 1 * (τ 0 - τ 1)
  set a02 : ℝ := c 0 2 * (τ 0 - τ 2)
  set a12 : ℝ := c 1 2 * (τ 1 - τ 2)
  have hexp : ∀ ρ : Equiv.Perm (Fin 3),
      (orderSign ρ 0 1 * a01 + orderSign ρ 0 2 * a02 + orderSign ρ 1 2 * a12) ^ 2 *
          dressedThetaThree ρ τ =
        (a01 ^ 2 + a02 ^ 2 + a12 ^ 2) * dressedThetaThree ρ τ +
        2 * a01 * a02 * (orderSign ρ 0 1 * orderSign ρ 0 2 * dressedThetaThree ρ τ) +
        2 * a01 * a12 * (orderSign ρ 0 1 * orderSign ρ 1 2 * dressedThetaThree ρ τ) +
        2 * a02 * a12 * (orderSign ρ 0 2 * orderSign ρ 1 2 * dressedThetaThree ρ τ) := by
    intro ρ
    have h1 := orderSign_sq ρ 0 1
    have h2 := orderSign_sq ρ 0 2
    have h3 := orderSign_sq ρ 1 2
    linear_combination
      (a01 ^ 2 * dressedThetaThree ρ τ) * h1 +
      (a02 ^ 2 * dressedThetaThree ρ τ) * h2 +
      (a12 ^ 2 * dressedThetaThree ρ τ) * h3
  have hassoc : (∑ ρ : Equiv.Perm (Fin 3),
        (orderSign ρ 0 1 * c 0 1 * (τ 0 - τ 1) +
         orderSign ρ 0 2 * c 0 2 * (τ 0 - τ 2) +
         orderSign ρ 1 2 * c 1 2 * (τ 1 - τ 2)) ^ 2 * dressedThetaThree ρ τ) =
      ∑ ρ : Equiv.Perm (Fin 3),
        (orderSign ρ 0 1 * a01 + orderSign ρ 0 2 * a02 + orderSign ρ 1 2 * a12) ^ 2 *
          dressedThetaThree ρ τ :=
    Finset.sum_congr rfl fun ρ _ ↦ by simp only [a01, a02, a12, mul_assoc]
  have hsum_eq : ∑ ρ : Equiv.Perm (Fin 3),
        (orderSign ρ 0 1 * a01 + orderSign ρ 0 2 * a02 + orderSign ρ 1 2 * a12) ^ 2 *
          dressedThetaThree ρ τ =
      (a01 ^ 2 + a02 ^ 2 + a12 ^ 2) * (∑ ρ : Equiv.Perm (Fin 3), dressedThetaThree ρ τ) +
      2 * a01 * a02 *
        (∑ ρ : Equiv.Perm (Fin 3), orderSign ρ 0 1 * orderSign ρ 0 2 * dressedThetaThree ρ τ) +
      2 * a01 * a12 *
        (∑ ρ : Equiv.Perm (Fin 3), orderSign ρ 0 1 * orderSign ρ 1 2 * dressedThetaThree ρ τ) +
      2 * a02 * a12 *
        (∑ ρ : Equiv.Perm (Fin 3), orderSign ρ 0 2 * orderSign ρ 1 2 * dressedThetaThree ρ τ) := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hassoc, hsum_eq, sum_dressedThetaThree_eq_zero hτ]
  simp only [a01, a02, a12]
  ring

/-- Reversal invariance `(a, b, c) ↔ (c, b, a)` of the classical `O(1)` five-point Magnus Compton
amplitude `-4 (i λ)^3 ∑_{(a,b,c) ∈ C_3} c_{ab} c_{bc} P_b(D_a, D_{ab})` on any five-point HEFT
kinematic configuration `K : HEFTKinematics 3`. -/
theorem fivePoint_classical_eval (K : HEFTKinematics 3) (lam : ℝ) (ε : ℝ) :
    -4 * (Complex.I * lam) ^ 3 *
        ((K.kinInvC 0 1 : ℂ) * (K.kinInvC 1 2 : ℂ) *
          fivePointTreePropagatorBlock (K.kinInvD 0) (K.kinInvD 0 + K.kinInvD 1) ε +
         (K.kinInvC 0 2 : ℂ) * (K.kinInvC 2 1 : ℂ) *
          fivePointTreePropagatorBlock (K.kinInvD 0) (K.kinInvD 0 + K.kinInvD 2) ε +
         (K.kinInvC 1 0 : ℂ) * (K.kinInvC 0 2 : ℂ) *
          fivePointTreePropagatorBlock (K.kinInvD 1) (K.kinInvD 1 + K.kinInvD 0) ε) =
      -4 * (Complex.I * lam) ^ 3 *
        ((K.kinInvC 0 1 : ℂ) * (K.kinInvC 1 2 : ℂ) *
          fivePointTreePropagatorBlock (K.kinInvD 2) (K.kinInvD 2 + K.kinInvD 1) ε +
         (K.kinInvC 0 2 : ℂ) * (K.kinInvC 2 1 : ℂ) *
          fivePointTreePropagatorBlock (K.kinInvD 1) (K.kinInvD 1 + K.kinInvD 2) ε +
         (K.kinInvC 1 0 : ℂ) * (K.kinInvC 0 2 : ℂ) *
          fivePointTreePropagatorBlock (K.kinInvD 2) (K.kinInvD 2 + K.kinInvD 0) ε) := by
  have hsum : K.kinInvD 0 + K.kinInvD 1 + K.kinInvD 2 = 0 := by
    have := K.sum_kinInvD_eq_zero; rwa [Fin.sum_univ_three] at this
  have h02 : K.kinInvD 0 + K.kinInvD 2 + K.kinInvD 1 = 0 := by linarith
  have h10 : K.kinInvD 1 + K.kinInvD 0 + K.kinInvD 2 = 0 := by linarith
  rw [fivePointTreePropagatorBlock_symm_of_sum_eq_zero hsum ε,
    fivePointTreePropagatorBlock_symm_of_sum_eq_zero h02 ε,
    fivePointTreePropagatorBlock_symm_of_sum_eq_zero h10 ε]

/-- Exact evaluation of the classical five-point Magnus Compton amplitude summed over its three
spanning trees on `K : HEFTKinematics 3` (central vertices `1`, `2`, `0`), together with the `S_3`
double-counting identity summing over all six permutations `ρ ∈ S_3`. -/
theorem fivePoint_classical_sum_trees_eval (K : HEFTKinematics 3) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∑ treeIdx : Fin 3,
      let a : Fin 3 := ![0, 0, 1] treeIdx;
      let b : Fin 3 := ![1, 2, 0] treeIdx;
      let c : Fin 3 := ![2, 1, 2] treeIdx;
      -(4 : ℂ) * (Complex.I * lam) ^ 3 * (K.kinInvC a b : ℂ) * (K.kinInvC b c : ℂ) *
        ∑ σa : Fin 2, ∑ σb : Fin 2,
          ((chainMuruaThree (if σa = 0 then (1 : ℝ) else -1)
            (if σb = 0 then (1 : ℝ) else -1) : ℂ) *
            ((if σa = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
            ((if σb = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
            (∫ τab : ℝ, (τab : ℂ) *
              (heaviside (-(if σa = 0 then (1 : ℝ) else -1) * τab) : ℂ) *
              Complex.exp (Complex.I * (τab : ℂ) * (K.kinInvD a : ℂ) -
                (ε : ℂ) * ((|τab| : ℝ) : ℂ))) *
            (∫ τbc : ℝ, (τbc : ℂ) *
              (heaviside (-(if σb = 0 then (1 : ℝ) else -1) * τbc) : ℂ) *
              Complex.exp (Complex.I * (τbc : ℂ) * (K.kinInvD a + K.kinInvD b : ℂ) -
                (ε : ℂ) * ((|τbc| : ℝ) : ℂ))))) =
      -2 * (Complex.I * lam) ^ 3 *
        ∑ ρ : Equiv.Perm (Fin 3),
          (K.kinInvC (ρ 0) (ρ 1) : ℂ) * (K.kinInvC (ρ 1) (ρ 2) : ℂ) *
            fivePointTreePropagatorBlock (K.kinInvD (ρ 0))
              (K.kinInvD (ρ 0) + K.kinInvD (ρ 1)) ε := by
  have htree (a b : Fin 3) :
      (∑ σa : Fin 2, ∑ σb : Fin 2,
        ((chainMuruaThree (if σa = 0 then (1 : ℝ) else -1)
          (if σb = 0 then (1 : ℝ) else -1) : ℂ) *
          ((if σa = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
          ((if σb = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
          (∫ τab : ℝ, (τab : ℂ) *
            (heaviside (-(if σa = 0 then (1 : ℝ) else -1) * τab) : ℂ) *
            Complex.exp (Complex.I * (τab : ℂ) * (K.kinInvD a : ℂ) -
              (ε : ℂ) * ((|τab| : ℝ) : ℂ))) *
          (∫ τbc : ℝ, (τbc : ℂ) *
            (heaviside (-(if σb = 0 then (1 : ℝ) else -1) * τbc) : ℂ) *
            Complex.exp (Complex.I * (τbc : ℂ) * (K.kinInvD a + K.kinInvD b : ℂ) -
              (ε : ℂ) * ((|τbc| : ℝ) : ℂ))))) =
      fivePointTreePropagatorBlock (K.kinInvD a) (K.kinInvD a + K.kinInvD b) ε := by
    have h4 := fivePoint_tree_back_integration (K.kinInvD a) (K.kinInvD a + K.kinInvD b) hε
    push_cast at h4
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [htree 0 1, htree 0 2, htree 1 0]
  rw [← Fintype.sum_equiv fin3PermEquiv _ _ fun _ ↦ rfl, Fin.sum_univ_six]
  simp only [fin3PermEquiv, perm3, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hsum : K.kinInvD 0 + K.kinInvD 1 + K.kinInvD 2 = 0 := by
    have := K.sum_kinInvD_eq_zero; rwa [Fin.sum_univ_three] at this
  have h02 : K.kinInvD 0 + K.kinInvD 2 + K.kinInvD 1 = 0 := by linarith
  have h10 : K.kinInvD 1 + K.kinInvD 0 + K.kinInvD 2 = 0 := by linarith
  rw [← fivePointTreePropagatorBlock_symm_of_sum_eq_zero hsum ε,
    ← fivePointTreePropagatorBlock_symm_of_sum_eq_zero h02 ε,
    ← fivePointTreePropagatorBlock_symm_of_sum_eq_zero h10 ε]
  have hc01 : K.kinInvC 1 0 = K.kinInvC 0 1 := K.kinInvC_symm 1 0
  have hc02 : K.kinInvC 2 0 = K.kinInvC 0 2 := K.kinInvC_symm 2 0
  have hc12 : K.kinInvC 2 1 = K.kinInvC 1 2 := K.kinInvC_symm 2 1
  rw [hc01, hc02, hc12]
  ring

end Papers.arxiv_2609_40291

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.HeatSemigroup
public import Papers.arxiv_2608_15515.CalculusHelpers
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reverse-Heat Calculus, Boolean Bridge Identities, and Power-Coupling Drift

Deterministic analytic, algebraic, and generator identities for the reverse Boolean heat process
and power-splitting coupling (`arXiv:2608.15515`, Sections 2.2, 3.1, 4, 4.1, 4.2, 5.2) in Lean
with standard Lean axioms:

1. **Reverse-heat calculus**: `flipCoord`, `revLogDensity`, `edgeRatio`, `scoreCoord`,
   uniform edge-ratio bounds (`edgeRatio_mem_Icc`), `revGen`, and `invDensity` harmonicity.
2. **Power-splitting coupling & Poisson jump integrals**: `powerSplitCoeff` (`powerSplitCoeff_le`),
   `syncJointGen`, `perturbGen`, `jointGen`, `revJumpRate`, `coupledJumpRate`, and Poisson jump
   integrals (`integral_Ioc_jump_eq_jointGen`, `integral_Ioi_jump_eq_jointGen`).
3. **Boolean heat bridge**: `terminalLikelihood`, `likelihoodEdgeRatio`, `condEdgeRatio`,
   `bridgeMeanVec`, `bridgeVal`, `condSyncGen`, discrete differences, `bridge_b_control`,
   space-time harmonicity (`bridge_harmonic`), and square energy (`bridge_square_energy`).
4. **Conditioned power drift & Duhamel discrepancy**: `condPerturbGen`, `condPowerWeight_sq_le`,
   `duhamelVal`, `bridgeEnergy`, `abs_perturbGen_duhamelVal_le`, and switched drift identities
   (`powerMultiplier_product_drift_active`, `powerMultiplier_product_drift_stopped`).

## Source correspondence
- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 2.2, 3.1, 4, 4.1, 4.2, and 5.2).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators
open MeasureTheory
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign
private lemma sum_boolCube_eq {n : ℕ} (g : (Fin n → Bool) → ℝ) : (∑ x : Fin n → Bool, g x) =
    @Finset.sum (Fin n → Bool) ℝ _ (@Finset.univ _ BooleanFunction.instFintypeBoolCube) g := by
    congr 1; exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)

/-! ### 1. Coordinate Flip and Reverse-Heat Quantities -/

section ReverseHeatCalculus
/-- Single-coordinate flip $\sigma_i x$ on `Fin n → Bool`, negating coordinate `i`. -/
def flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)
/-- Definitional unfolding of `flipCoord`. -/
lemma flipCoord_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i = Function.update x i (!x i) := rfl
/-- Coordinatewise evaluation of `flipCoord`. -/
lemma flipCoord_apply {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    flipCoord x i j = if j = i then !x i else x j := by rw [flipCoord_def, Function.update_apply]
/-- Evaluating `flipCoord` at the flipped coordinate `i` negates `x i`. -/
@[simp] lemma flipCoord_apply_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i i = !x i := by rw [flipCoord_def, Function.update_self]
/-- Evaluating `flipCoord` at any coordinate `j ≠ i` leaves `x j` unchanged. -/
@[simp] lemma flipCoord_apply_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : j ≠ i) :
    flipCoord x i j = x j := by rw [flipCoord_def, Function.update_of_ne hij]
/-- Single-coordinate flip `flipCoord` is an involution on `Fin n → Bool`. -/
@[simp] lemma flipCoord_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by ext j; by_cases hij : j = i <;> simp [hij]
/-- Sign negation at the flipped coordinate: $\sigma((\sigma_i x)_i) = -\sigma(x_i)$. -/
lemma boolSign_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    σ (flipCoord x i i) = -σ (x i) := by rw [flipCoord_apply_self, boolSign_not]
/-- Sign evaluation across all coordinates under `flipCoord`. -/
lemma boolSign_flipCoord_apply {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    σ (flipCoord x i j) = if j = i then -σ (x i) else σ (x j) := by
  by_cases hij : j = i <;> simp [hij, boolSign_not]
/-- Definitional bridge between `flipCoord` and `BooleanFunction.flipCoord`. -/
lemma flipCoord_eq_booleanFunction_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i = BooleanFunction.flipCoord i x := by
  rw [flipCoord_def, BooleanFunction.flipCoord_def]
/-- Reverse log-density $F_t(x) := \log(P_{T - t} f(x))$ along the Boolean heat flow. -/
def revLogDensity {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  Real.log (heatFlow (T - t) f x)
/-- Definitional unfolding of `revLogDensity`. -/
lemma revLogDensity_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    revLogDensity T t f x = Real.log (heatFlow (T - t) f x) := rfl
/-- Reverse edge ratio $Y_i(t, x) := P_{T - t} f(\sigma_i x) / P_{T - t} f(x)$. -/
def edgeRatio {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  heatFlow (T - t) f (flipCoord x i) / heatFlow (T - t) f x
/-- Definitional unfolding of `edgeRatio`. -/
lemma edgeRatio_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    edgeRatio T t f i x = heatFlow (T - t) f (flipCoord x i) / heatFlow (T - t) f x := rfl
/-- Reverse coordinate score $S_i(t, x) := (1 - Y_i(t, x)) / 2$. -/
def scoreCoord {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  (1 - edgeRatio T t f i x) / 2
/-- Definitional unfolding of `scoreCoord`. -/
lemma scoreCoord_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    scoreCoord T t f i x = (1 - edgeRatio T t f i x) / 2 := rfl
/-- Strict positivity $0 < Y_i(t, x)$ for $f > 0$ and $t \le T$. -/
lemma edgeRatio_pos {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ y, 0 < f y) (ht : t ≤ T)
    (i : Fin n) (x : Fin n → Bool) : 0 < edgeRatio T t f i x := by
  rw [edgeRatio_def]
  exact div_pos (heatFlow_pos hf (sub_nonneg.mpr ht) _) (heatFlow_pos hf (sub_nonneg.mpr ht) _)
/-- Inversion identity $Y_i(t, \sigma_i x) = Y_i(t, x)^{-1}$. -/
lemma edgeRatio_flipCoord {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool)
    : edgeRatio T t f i (flipCoord x i) = (edgeRatio T t f i x)⁻¹ := by
  rw [edgeRatio_def, edgeRatio_def, flipCoord_flipCoord, inv_div]
private lemma boolSign_mul_eq (u v : Bool) : σ u * σ v = 1 ∨ σ u * σ v = -1 := by
  rcases boolSign_eq_one_or_neg_one u with hu | hu <;>
    rcases boolSign_eq_one_or_neg_one v with hv | hv <;> rw [hu, hv] <;> norm_num
private lemma one_add_mul_boolSign_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (u v : Bool) : 0 < 1 + ρ
    * σ u * σ v := by
  rw [show 1 + ρ * σ u * σ v = 1 + ρ * (σ u * σ v) by ring]
  rcases boolSign_mul_eq u v with h | h <;> rw [h] <;> linarith
private lemma noiseKernel_flipCoord_bounds {n : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x y : Fin n
    → Bool) (i : Fin n) : (kappa a)⁻¹ * BooleanFunction.noiseKernel a x y ≤
    BooleanFunction.noiseKernel a (flipCoord x i) y ∧ BooleanFunction.noiseKernel a (flipCoord x i)
    y ≤ kappa a * BooleanFunction.noiseKernel a x y := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h1pa : 0 < 1 + a := by linarith
  rw [BooleanFunction.noiseKernel_def, BooleanFunction.noiseKernel_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show (∏ j ∈ Finset.univ.erase i, (1 + a * σ (flipCoord x i j) * σ (y j)) / 2) =
      ∏ j ∈ Finset.univ.erase i, (1 + a * σ (x j) * σ (y j)) / 2 from
      Finset.prod_congr rfl fun j hj ↦ by rw [flipCoord_apply_ne x (Finset.ne_of_mem_erase hj)],
    boolSign_flipCoord]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, (1 + a * σ (x j) * σ (y j)) / 2 :=
    Finset.prod_nonneg fun j _ ↦
      div_nonneg (one_add_mul_boolSign_pos ha0 ha1 (x j) (y j)).le (by norm_num)
  have hcoord : (kappa a)⁻¹ * ((1 + a * σ (x i) * σ (y i)) / 2) ≤
      (1 + a * -σ (x i) * σ (y i)) / 2 ∧
      (1 + a * -σ (x i) * σ (y i)) / 2 ≤ kappa a * ((1 + a * σ (x i) * σ (y i)) / 2) := by
    rw [kappa_def, inv_div,
      show (1 + a * -σ (x i) * σ (y i)) / 2 = (1 - a * (σ (x i) * σ (y i))) / 2 by ring,
      show (1 + a * σ (x i) * σ (y i)) / 2 = (1 + a * (σ (x i) * σ (y i))) / 2 by ring]
    rcases boolSign_mul_eq (x i) (y i) with h | h <;> rw [h]
    · exact ⟨(by field_simp [h1pa.ne'] :
          ((1 - a) / (1 + a)) * ((1 + a * 1) / 2) = (1 - a * 1) / 2).le,
        (by linarith : (1 - a * 1) / 2 ≤ (1 + a * 1) / 2).trans
          (le_mul_of_one_le_left (by positivity) ((one_le_div h1a).mpr (by linarith)))⟩
    · exact ⟨(mul_le_of_le_one_left (by linarith) ((div_le_one h1pa).mpr (by linarith))).trans
        (by linarith), (by field_simp [h1a.ne']; ring :
          ((1 + a) / (1 - a)) * ((1 + a * -1) / 2) = (1 - a * -1) / 2).ge⟩
  rw [← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hcoord.1 hprod_nn, mul_le_mul_of_nonneg_right hcoord.2 hprod_nn⟩
private lemma edgeRatio_mem_Icc_of_pos_heatFlow {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} (ha0
    : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ y, 0 ≤ f y) {x : Fin n →
    Bool} (hpos : 0 < heatFlow (T - t) f x) (i : Fin n) : edgeRatio T t f i x ∈ Set.Icc (kappa a)⁻¹
    (kappa a) := by
  set g := heatFlow (To - t) f
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ heatFlow_nonneg hf (sub_nonneg.mpr ht) y
  have hdecomp : ∀ z, heatFlow (T - t) f z =
      ∑ y : Fin n → Bool, BooleanFunction.noiseKernel a z y * g y := fun z ↦ by
    rw [show T - t = -Real.log a + (To - t) by rw [hT]; ring, heatFlow_add, heatFlow_apply,
      neg_neg, Real.exp_log ha0, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq]
  rw [edgeRatio_def]; refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩ <;>
  · rw [hdecomp x, hdecomp (flipCoord x i), Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ by
      rw [← mul_assoc]
      first
      | exact mul_le_mul_of_nonneg_right (noiseKernel_flipCoord_bounds ha0 ha1 x y i).1 (hg_nn y)
      | exact mul_le_mul_of_nonneg_right (noiseKernel_flipCoord_bounds ha0 ha1 x y i).2 (hg_nn y)

/-- Uniform reverse edge-ratio bound $Y_i(t, x) \in [\kappa_a^{-1}, \kappa_a]$ for $f > 0$. -/
theorem edgeRatio_mem_Icc {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} (ha0 : 0 < a) (ha1 : a <
    1) (hT : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ y, 0 < f y) (i : Fin n) (x : Fin n → Bool) :
    edgeRatio T t f i x ∈ Set.Icc (kappa a)⁻¹ (kappa a) :=
  edgeRatio_mem_Icc_of_pos_heatFlow ha0 ha1 hT ht (fun y ↦ (hf y).le)
    (heatFlow_pos hf (sub_nonneg.mpr (by linarith [Real.log_neg ha0 ha1])) x) i

/-- Uniform reverse edge-ratio bound $Y_i(t, x) \in [\kappa_a^{-1}, \kappa_a]$ for $f \ge 0$. -/
theorem edgeRatio_mem_Icc_of_nonneg {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ y, 0 ≤ f y) (hf1 :
    BooleanFunction.cubeExpect f = 1) (i : Fin n) (x : Fin n → Bool) : edgeRatio T t f i x ∈ Set.Icc
    (kappa a)⁻¹ (kappa a) := edgeRatio_mem_Icc_of_pos_heatFlow ha0 ha1 hT ht hf
    (heatFlow_pos_of_pos_time hf hf1 (by linarith [Real.log_neg ha0 ha1]) x) i
private lemma cubeLaplacian_eq_half_sum_sub_flipCoord {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n →
    Bool) : BooleanFunction.cubeLaplacian g x = (1 / 2 : ℝ) * ∑ i : Fin n, (g x - g (flipCoord x i))
    := by
  rw [BooleanFunction.cubeLaplacian_eq_sum_sub_coordExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [BooleanFunction.coordExpect_eq_add_flipCoord, ← flipCoord_eq_booleanFunction_flipCoord]
    ring
private lemma hasDerivAt_heatFlow_sub {n : ℕ} (t₀ : ℝ) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool)
    (t : ℝ) : HasDerivAt (fun s ↦ heatFlow (t₀ - s) g x) ((1 / 2 : ℝ) * ∑ i : Fin n, (heatFlow (t₀ -
    t) g x - heatFlow (t₀ - t) g (flipCoord x i))) t := by
  have h1 := hasDerivAt_heatFlow g x (t₀ - t)
  have h2 : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) t :=
    ((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).congr_deriv (by ring)
  refine (h1.comp t h2).congr_deriv ?_; rw [cubeLaplacian_eq_half_sum_sub_flipCoord]; ring
private lemma hasDerivAt_heatFlow_div_heatFlow {n : ℕ} (t₁ t₂ : ℝ) (g₁ g₂ : (Fin n → Bool) → ℝ) (t :
    ℝ) (hpos : ∀ z : Fin n → Bool, heatFlow (t₂ - t) g₂ z ≠ 0) (y : Fin n → Bool) : HasDerivAt (fun
    s ↦ heatFlow (t₁ - s) g₁ y / heatFlow (t₂ - s) g₂ y) (-(1 / 2 : ℝ) * ∑ i : Fin n, (heatFlow (t₂
    - t) g₂ (flipCoord y i) / heatFlow (t₂ - t) g₂ y) * (heatFlow (t₁ - t) g₁ (flipCoord y i) /
    heatFlow (t₂ - t) g₂ (flipCoord y i) - heatFlow (t₁ - t) g₁ y / heatFlow (t₂ - t) g₂ y)) t := by
  refine ((hasDerivAt_heatFlow_sub t₁ g₁ y t).fun_div
    (hasDerivAt_heatFlow_sub t₂ g₂ y t) (hpos y)).congr_deriv ?_
  set N0 := heatFlow (t₁ - t) g₁ y; set D0 := heatFlow (t₂ - t) g₂ y; have hD0 : D0 ≠ 0 := hpos y
  have hnum : ((1 / 2 : ℝ) * ∑ i : Fin n, (N0 - heatFlow (t₁ - t) g₁ (flipCoord y i))) * D0 -
      N0 * ((1 / 2 : ℝ) * ∑ i : Fin n, (D0 - heatFlow (t₂ - t) g₂ (flipCoord y i))) =
      -(1 / 2 : ℝ) * ∑ i : Fin n, (N0 * (D0 - heatFlow (t₂ - t) g₂ (flipCoord y i)) -
        (N0 - heatFlow (t₁ - t) g₁ (flipCoord y i)) * D0) := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hDi := hpos (flipCoord y i); field_simp [hD0, hDi]; ring

/-- Time derivative of reverse log-density: $\partial_t F_t(x) = \sum_{i=1}^n S_i(t, x)$. -/
theorem hasDerivAt_revLogDensity {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ y, 0 < f y) (ht
    : t ≤ T) (x : Fin n → Bool) : HasDerivAt (fun s ↦ revLogDensity T s f x) (∑ i : Fin n,
    scoreCoord T t f i x) t := by
  have hpos := heatFlow_pos hf (sub_nonneg.mpr ht) x
  refine ((Real.hasDerivAt_log hpos.ne').comp t (hasDerivAt_heatFlow_sub T f x t)).congr_deriv ?_
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [scoreCoord_def, edgeRatio_def]; field_simp [hpos.ne']
/-- Reverse-time Markov generator $\widetilde{\mathcal{L}}_t g(x)$. -/
def revGen {n : ℕ} (T t : ℝ) (f g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ := (1 / 2 : ℝ) * ∑ i
    : Fin n, edgeRatio T t f i x * (g (flipCoord x i) - g x)
/-- Definitional unfolding of `revGen`. -/
lemma revGen_def {n : ℕ} (T t : ℝ) (f g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : revGen T t f g x
    = (1 / 2 : ℝ) * ∑ i : Fin n, edgeRatio T t f i x * (g (flipCoord x i) - g x) := rfl
/-- Reciprocal heat density $g_t(x) := (P_{T - t} f(x))^{-1}$. -/
def invDensity {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ := (heatFlow (T -
    t) f x)⁻¹
/-- Definitional unfolding of `invDensity`. -/
lemma invDensity_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : invDensity T t
    f x = (heatFlow (T - t) f x)⁻¹ := rfl

/-- Space-time harmonicity $(\partial_t + \widetilde{\mathcal{L}}_t) g_t(x) = 0$ for $g_t$. -/
theorem hasDerivAt_invDensity_add_revGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ y, 0 < f
    y) (ht : t ≤ T) (x : Fin n → Bool) : HasDerivAt (fun s ↦ invDensity T s f x) (-(revGen T t f
    (invDensity T t f) x)) t := by
  have hpos : ∀ z : Fin n → Bool, heatFlow (T - t) f z ≠ 0 :=
    fun z ↦ (heatFlow_pos hf (sub_nonneg.mpr ht) z).ne'
  have hnum_one : ∀ r : ℝ, heatFlow r (fun _ : Fin n → Bool ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    fun r ↦ by rw [heatFlow_def, BooleanFunction.noiseOp_const]
  have hdiv := hasDerivAt_heatFlow_div_heatFlow T T (fun _ ↦ (1 : ℝ)) f t hpos x
  rw [show (fun s ↦ heatFlow (T - s) (fun _ : Fin n → Bool ↦ (1 : ℝ)) x / heatFlow (T - s) f x) =
      fun s ↦ invDensity T s f x from funext fun s ↦ by rw [hnum_one, one_div, invDensity_def]]
    at hdiv
  refine hdiv.congr_deriv ?_; rw [revGen_def, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hnum_one, edgeRatio_def, invDensity_def, invDensity_def]; simp only [one_div]

/-- Derivative identity $\partial_t g_t(x) + \widetilde{\mathcal{L}}_t g_t(x) = 0$. -/
theorem deriv_invDensity_add_revGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ y, 0 < f y)
    (ht : t ≤ T) (x : Fin n → Bool) : deriv (fun s ↦ invDensity T s f x) t + revGen T t f
    (invDensity T t f) x = 0 := by rw [(hasDerivAt_invDensity_add_revGen hf ht x).deriv,
    neg_add_cancel]

end ReverseHeatCalculus

/-! ### 2. Power-Splitting Coefficients, Joint Generators, and Poisson Jump Integrals -/

section PowerCouplingGenerators
/-- Coordinate power-splitting rate ratio $\delta_i(t, x)$ for $\bar{\delta} \in [0, 1)$. -/
def powerSplitCoeff {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (i : Fin n) (x : Fin n →
    Bool) : ℝ := powerSplitRatio δbar (edgeRatio T t f i x)
/-- Definitional unfolding of `powerSplitCoeff`. -/
lemma powerSplitCoeff_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (i : Fin n) (x : Fin
    n → Bool) : powerSplitCoeff T t f δbar i x = powerSplitRatio δbar (edgeRatio T t f i x) := rfl
/-- Evaluation of `powerSplitCoeff` at $\bar{\delta} = 0$. -/
@[simp]
lemma powerSplitCoeff_zero {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool)
    : powerSplitCoeff T t f 0 i x = 0 := by
  rw [powerSplitCoeff_def, powerSplitRatio_def]; split_ifs <;> simp
/-- Nonnegativity $0 \le \delta_i(t, x)$ for $f > 0$, $t \le T$, and $\bar{\delta} \in [0, 1)$. -/
lemma powerSplitCoeff_nonneg {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} {δbar : ℝ} (hf : ∀ y, 0 < f
    y) (ht : t ≤ T) (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (i : Fin n) (x : Fin n → Bool) : 0 ≤
    powerSplitCoeff T t f δbar i x := powerSplitRatio_nonneg hδ0 hδ1 (edgeRatio_pos hf ht i x)

/-- Uniform upper bound $\delta_i(t, x) \le \Lambda_a \bar{\delta}$. -/
theorem powerSplitCoeff_le {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} {δbar : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ y, 0 < f y) (hδ0 : 0 ≤ δbar) (hδ1
    : δbar < 1) (i : Fin n) (x : Fin n → Bool) : powerSplitCoeff T t f δbar i x ≤ lambdaConst a *
    δbar := powerSplitRatio_le (one_lt_kappa ha0 ha1) (edgeRatio_mem_Icc ha0 ha1 hT ht hf i x) hδ0
    hδ1
/-- Single-coordinate $y$-difference $\Delta_i^y h(x, y) := h(x, \sigma_i y) - h(x, y)$. -/
def diffY {n : ℕ} (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ :=
    h x (flipCoord y i) - h x y
/-- Definitional unfolding of `diffY`. -/
lemma diffY_def {n : ℕ} (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    diffY i h x y = h x (flipCoord y i) - h x y := rfl
/-- Diagonal difference $\Delta_i^{xy} h(x, y) := h(\sigma_i x, \sigma_i y) - h(x, y)$. -/
def diffXY {n : ℕ} (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ :=
    h (flipCoord x i) (flipCoord y i) - h x y
/-- Definitional unfolding of `diffXY`. -/
lemma diffXY_def {n : ℕ} (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool)
    : diffXY i h x y = h (flipCoord x i) (flipCoord y i) - h x y := rfl
/-- Synchronized joint generator $\overline{\mathcal{L}}_t^0 h(x, y)$. -/
def syncJointGen {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (h : (Fin n → Bool) → (Fin n → Bool) →
    ℝ) (x y : Fin n → Bool) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, edgeRatio T t f i x * diffXY i h x y
/-- Definitional unfolding of `syncJointGen`. -/
lemma syncJointGen_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (h : (Fin n → Bool) → (Fin n →
    Bool) → ℝ) (x y : Fin n → Bool) : syncJointGen T t f h x y = (1 / 2 : ℝ) * ∑ i : Fin n,
    edgeRatio T t f i x * diffXY i h x y := rfl
/-- Additivity of `syncJointGen` in the test function `h`. -/
lemma syncJointGen_add {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (h₁ h₂ : (Fin n → Bool) → (Fin n →
    Bool) → ℝ) (x y : Fin n → Bool) : syncJointGen T t f (fun u v ↦ h₁ u v + h₂ u v) x y =
    syncJointGen T t f h₁ x y + syncJointGen T t f h₂ x y := by
  simp only [syncJointGen_def, diffXY_def]; rw [← mul_add, ← Finset.sum_add_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
/-- Finite-sum linearity of `syncJointGen` in the test function `h`. -/
lemma syncJointGen_sum {n : ℕ} {α : Type*} (s : Finset α) (T t : ℝ) (f : (Fin n → Bool) → ℝ) (h : α
    → (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : syncJointGen T t f (fun u v ↦ ∑ a
    ∈ s, h a u v) x y = ∑ a ∈ s, syncJointGen T t f (h a) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [syncJointGen_def, diffXY_def]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha, syncJointGen_add, ih]
/-- Power-coupling perturbation generator $\mathcal{B}_t h(x, y)$. -/
def perturbGen {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (h : (Fin n → Bool) → (Fin n →
    Bool) → ℝ) (x y : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, powerSplitCoeff T t f δbar i x * scoreCoord T t f i x *
    (if 0 < scoreCoord T t f i x then diffY i h x y else diffY i h (flipCoord x i) y)
/-- Definitional unfolding of `perturbGen`. -/
lemma perturbGen_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (h : (Fin n → Bool) →
    (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : perturbGen T t f δbar h x y = ∑ i : Fin n,
    powerSplitCoeff T t f δbar i x * scoreCoord T t f i x * (if 0 < scoreCoord T t f i x then diffY
    i h x y else diffY i h (flipCoord x i) y) := rfl
/-- Filtered-sum representation of `perturbGen` splitting $S_i(t, x) > 0$ and $S_i(t, x) \le 0$. -/
lemma perturbGen_eq_sum_filter {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (h : (Fin n →
    Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : perturbGen T t f δbar h x y = (∑ i ∈
    Finset.univ.filter (fun i : Fin n ↦ 0 < scoreCoord T t f i x), powerSplitCoeff T t f δbar i x *
    scoreCoord T t f i x * diffY i h x y) + (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ scoreCoord T
    t f i x ≤ 0), powerSplitCoeff T t f δbar i x * scoreCoord T t f i x * diffY i h (flipCoord x i)
    y) := by
  rw [perturbGen_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < scoreCoord T t f i x)]
  exact congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hi).2 hnot])
    (Finset.sum_congr (by ext i; simp) fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr (Finset.mem_filter.mp hi).2)])
/-- Predictable joint generator $\mathcal{G}_t h(x, y)$. -/
def jointGen {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool) (h : (Fin n →
    Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ := syncJointGen T t f h x y + if active
    then perturbGen T t f δbar h x y else 0
/-- Definitional unfolding of `jointGen`. -/
lemma jointGen_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool) (h : (Fin n
    → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : jointGen T t f δbar active h x y =
    syncJointGen T t f h x y + if active then perturbGen T t f δbar h x y else 0 := rfl
/-- Coordinate flip rate $Y_i(t, x) / 2$ for the unperturbed reverse process $V$. -/
def revJumpRate {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
    edgeRatio T t f i x / 2
/-- Definitional unfolding of `revJumpRate`. -/
lemma revJumpRate_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    revJumpRate T t f i x = edgeRatio T t f i x / 2 := rfl
/-- Coordinate flip rate for the coupled process $W$. -/
def coupledJumpRate {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool) (i : Fin
    n) (x : Fin n → Bool) : ℝ := edgeRatio T t f i x / 2 +
    if active then powerSplitCoeff T t f δbar i x * scoreCoord T t f i x else 0
/-- Definitional unfolding of `coupledJumpRate`. -/
lemma coupledJumpRate_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool) (i :
    Fin n) (x : Fin n → Bool) : coupledJumpRate T t f δbar active i x = edgeRatio T t f i x / 2 + if
    active then powerSplitCoeff T t f δbar i x * scoreCoord T t f i x else 0 := rfl
/-- Nonnegativity of `revJumpRate` for $f > 0$ and $t \le T$. -/
lemma revJumpRate_nonneg {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ y, 0 < f y) (ht : t ≤ T)
    (i : Fin n) (x : Fin n → Bool) : 0 ≤ revJumpRate T t f i x := div_nonneg (edgeRatio_pos hf ht i
    x).le (by norm_num)
/-- Uniform upper bound `revJumpRate T t f i x ≤ kappa a / 2`. -/
lemma revJumpRate_le {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT
    : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ y, 0 < f y) (i : Fin n) (x : Fin n → Bool) :
    revJumpRate T t f i x ≤ kappa a / 2 := div_le_div_of_nonneg_right (edgeRatio_mem_Icc ha0 ha1 hT
    ht hf i x).2 (by norm_num)
private lemma coupledJumpRate_true_cases {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f
    z) (ht : t ≤ T) (δbar : ℝ) (i : Fin n) (x : Fin n → Bool) :
    let Y := edgeRatio T t f i x
    (Y < 1 → coupledJumpRate T t f δbar true i x = (Y + (1 - Y ^ δbar)) / 2) ∧
      (Y = 1 → coupledJumpRate T t f δbar true i x = 1 / 2) ∧
      (1 < Y → coupledJumpRate T t f δbar true i x = Y ^ (1 - δbar) / 2) := by
  intro Y; have hY := edgeRatio_pos hf ht i x; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [coupledJumpRate_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), powerSplitCoeff_def,
      powerSplitRatio_lt_one h, scoreCoord_def]
    change Y / 2 + ((1 - Y ^ δbar) / (1 - Y)) * ((1 - Y) / 2) = (Y + (1 - Y ^ δbar)) / 2
    field_simp [sub_ne_zero.mpr h.ne']
  · rw [coupledJumpRate_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), powerSplitCoeff_def,
      powerSplitRatio_eq_one h, scoreCoord_def]
    change Y / 2 + δbar * ((1 - Y) / 2) = 1 / 2; rw [h]; ring
  · rw [coupledJumpRate_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), powerSplitCoeff_def,
      powerSplitRatio_gt_one h, scoreCoord_def]
    change Y / 2 + ((Y - Y ^ (1 - δbar)) / (Y - 1)) * ((1 - Y) / 2) = Y ^ (1 - δbar) / 2
    field_simp [sub_ne_zero.mpr h.ne']; ring
/-- Nonnegativity of `coupledJumpRate` for $f > 0$, $t \le T$, and $\bar{\delta} \in [0, 1)$. -/
lemma coupledJumpRate_nonneg {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} {δbar : ℝ} (hf : ∀ z, 0 < f
    z) (ht : t ≤ T) (hδ0 : 0 ≤ δbar) (active : Bool) (i : Fin n) (x : Fin n → Bool) : 0 ≤
    coupledJumpRate T t f δbar active i x := by
  cases active
  · rw [coupledJumpRate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), add_zero]
    exact div_nonneg (edgeRatio_pos hf ht i x).le (by norm_num)
  · have hY := edgeRatio_pos hf ht i x
    obtain ⟨hlt, heq, hgt⟩ := coupledJumpRate_true_cases hf ht δbar i x
    rcases lt_trichotomy (edgeRatio T t f i x) 1 with h1 | h1 | h1
    · rw [hlt h1]; linarith [Real.rpow_le_one hY.le h1.le hδ0]
    · rw [heq h1]; norm_num
    · rw [hgt h1]; exact div_nonneg (Real.rpow_nonneg hY.le _) (by norm_num)
/-- Uniform upper bound `coupledJumpRate T t f δbar active i x ≤ kappa a`. -/
lemma coupledJumpRate_le {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} {δbar : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ z, 0 < f z) (hδ0 : 0 ≤ δbar)
    (active : Bool) (i : Fin n) (x : Fin n → Bool) : coupledJumpRate T t f δbar active i x ≤ kappa a
    := by
  have hk1 := one_lt_kappa ha0 ha1; have hT_ge : t ≤ T := by linarith [Real.log_neg ha0 ha1]
  have hY_icc := edgeRatio_mem_Icc ha0 ha1 hT ht hf i x; have hY := edgeRatio_pos hf hT_ge i x
  cases active
  · rw [coupledJumpRate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), add_zero]
    linarith [hY_icc.2]
  · obtain ⟨hlt, heq, hgt⟩ := coupledJumpRate_true_cases hf hT_ge δbar i x
    rcases lt_trichotomy (edgeRatio T t f i x) 1 with h1 | h1 | h1
    · rw [hlt h1]; linarith [Real.rpow_nonneg hY.le δbar]
    · rw [heq h1]; linarith
    · rw [hgt h1]; linarith [show edgeRatio T t f i x ^ (1 - δbar) ≤ edgeRatio T t f i x by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : 1 - δbar ≤ 1), hY_icc.2]
/-- Single-coordinate algebraic rate-splitting identity for coupled jump increments. -/
lemma jumpRate_split_identity {n : ℕ} (v w : ℝ) (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) →
    ℝ) (x y : Fin n → Bool) : (if v ≤ w then v * diffXY i h x y + (w - v) * diffY i h x y else w *
    diffXY i h x y + (v - w) * (h (flipCoord x i) y - h x y)) = v * diffXY i h x y + (w - v) * (if v
    ≤ w then diffY i h x y else diffY i h (flipCoord x i) y) := by
  by_cases hvw : v ≤ w <;> simp [hvw, diffXY_def, diffY_def]; ring
private lemma coupledJumpRate_split_eq {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f
    z) (ht : t ≤ T) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (active : Bool) (i : Fin n) (h :
    (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : (if revJumpRate T t f i x ≤
    coupledJumpRate T t f δbar active i x then revJumpRate T t f i x * diffXY i h x y +
    (coupledJumpRate T t f δbar active i x - revJumpRate T t f i x) * diffY i h x y else
    coupledJumpRate T t f δbar active i x * diffXY i h x y + (revJumpRate T t f i x -
    coupledJumpRate T t f δbar active i x) * (h (flipCoord x i) y - h x y)) = (1 / 2 : ℝ) *
    (edgeRatio T t f i x * diffXY i h x y) + if active then powerSplitCoeff T t f δbar i x *
    scoreCoord T t f i x * (if 0 < scoreCoord T t f i x then diffY i h x y else diffY i h (flipCoord
    x i) y) else 0 := by
  set v := revJumpRate T t f i x; set w := coupledJumpRate T t f δbar active i x
  rw [jumpRate_split_identity]; congr 1
  · dsimp [v]; rw [revJumpRate_def]; ring
  · cases active
    · simp [v, w, coupledJumpRate_def, revJumpRate_def]
    · simp only [↓reduceIte]
      have hwv : w - v = powerSplitCoeff T t f δbar i x * scoreCoord T t f i x := by
        dsimp [v, w]; rw [coupledJumpRate_def, revJumpRate_def]; simp
      rw [hwv]; have hδ_nn := powerSplitCoeff_nonneg hf ht hδ0 hδ1 i x
      by_cases hS : 0 < scoreCoord T t f i x
      · have hvw : v ≤ w := by rw [← sub_nonneg, hwv]; exact mul_nonneg hδ_nn hS.le
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvw h), ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]
        rcases eq_or_lt_of_le (not_lt.mp hS) with hS0 | hS_neg
        · simp [hS0]
        · rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
          · simp
          · have hnot : ¬ v ≤ w := by
              rw [← sub_nonneg, hwv, not_le, powerSplitCoeff_def]; exact mul_neg_of_pos_of_neg
                (hδ_pos.trans_le (le_powerSplitRatio hδ0 hδ1 (edgeRatio_pos hf ht i x))) hS_neg
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
private lemma integral_set_jump_coord {n : ℕ} {S : Set ℝ} (hSm : MeasurableSet S) {v w : ℝ} (hv0 : 0
    ≤ v) (hw0 : 0 ≤ w) (hSv : ∀ z : ℝ, z ∈ S ∧ z ≤ v ↔ z ∈ Set.Ioc (0 : ℝ) v) (hSw : ∀ z : ℝ, z ∈ S
    ∧ z ≤ w ↔ z ∈ Set.Ioc (0 : ℝ) w) (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y :
    Fin n → Bool) : (∫ z in S, (h (if z ≤ v then flipCoord x i else x) (if z ≤ w then flipCoord y i
    else y) - h x y)) = if v ≤ w then v * diffXY i h x y + (w - v) * diffY i h x y else w * diffXY i
    h x y + (v - w) * (h (flipCoord x i) y - h x y) := by
  have hstep : ∀ (a : ℝ) (ha0 : 0 ≤ a)
      (hSa : ∀ z : ℝ, z ∈ S ∧ z ≤ a ↔ z ∈ Set.Ioc (0 : ℝ) a) (c : ℝ),
      IntegrableOn (fun z : ℝ ↦ if z ≤ a then c else 0) S ∧
        ∫ z in S, (if z ≤ a then c else 0) = a * c := fun a ha0 hSa c ↦ by
    have hind : S.indicator (fun z ↦ if z ≤ a then c else 0) =
        (Set.Ioc (0 : ℝ) a).indicator (fun _ ↦ c) := by
      ext z; by_cases hzS : z ∈ S <;> by_cases hza : z ≤ a
      · simp [hzS, hza, (hSa z).mp ⟨hzS, hza⟩]
      · simp [hzS, hza, show z ∉ Set.Ioc (0 : ℝ) a from fun h ↦ hza ((hSa z).mpr h).2]
      · simp [hzS, show z ∉ Set.Ioc (0 : ℝ) a from fun h ↦ hzS ((hSa z).mpr h).1]
      · simp [hzS, show z ∉ Set.Ioc (0 : ℝ) a from fun h ↦ hza ((hSa z).mpr h).2]
    refine ⟨(integrable_indicator_iff hSm).mp (hind ▸
        (integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))), ?_⟩
    rw [← integral_indicator hSm, hind, integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha0]
  set A := diffXY i h x y; set B := diffY i h x y; set C := h (flipCoord x i) y - h x y
  have hdec : (fun z : ℝ ↦
      h (if z ≤ v then flipCoord x i else x) (if z ≤ w then flipCoord y i else y) - h x y) =
      if v ≤ w then fun z ↦ (if z ≤ v then A - B else 0) + (if z ≤ w then B else 0)
      else fun z ↦ (if z ≤ w then A - C else 0) + (if z ≤ v then C else 0) := by
    ext z; by_cases hvw : v ≤ w <;> by_cases hzv : z ≤ v <;> by_cases hzw : z ≤ w <;>
      simp only [hvw, hzv, hzw, ↓reduceIte, A, B, C, diffXY_def, diffY_def,
        sub_self, add_zero, zero_add] <;>
      first
      | exact absurd (hzv.trans hvw) hzw
      | exact absurd (hzw.trans (le_of_not_ge hvw)) hzv
      | ring
  rw [hdec]; by_cases hvw : v ≤ w
  · obtain ⟨hi1, he1⟩ := hstep v hv0 hSv (A - B); obtain ⟨hi2, he2⟩ := hstep w hw0 hSw B
    simp only [hvw, ↓reduceIte, integral_add hi1 hi2, he1, he2]; ring
  · obtain ⟨hi1, he1⟩ := hstep w hw0 hSw (A - C); obtain ⟨hi2, he2⟩ := hstep v hv0 hSv C
    simp only [hvw, ↓reduceIte, integral_add hi1 hi2, he1, he2]; ring
/-- Single-coordinate Poisson jump integral over `(0, M]` for rates `0 ≤ v ≤ M` and `0 ≤ w ≤ M`. -/
lemma integral_Ioc_jump_coord {n : ℕ} {v w M : ℝ} (hv0 : 0 ≤ v) (hvM : v ≤ M) (hw0 : 0 ≤ w) (hwM : w
    ≤ M) (i : Fin n) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : (∫ z in
    Set.Ioc (0 : ℝ) M, (h (if z ≤ v then flipCoord x i else x) (if z ≤ w then flipCoord y i else y)
    - h x y)) = if v ≤ w then v * diffXY i h x y + (w - v) * diffY i h x y else w * diffXY i h x y +
    (v - w) * (h (flipCoord x i) y - h x y) := integral_set_jump_coord measurableSet_Ioc hv0 hw0
    (fun _ ↦ ⟨fun ⟨hz, hzv⟩ ↦ ⟨hz.1, hzv⟩, fun ⟨hz0, hzv⟩ ↦ ⟨⟨hz0, hzv.trans hvM⟩, hzv⟩⟩)
    (fun _ ↦ ⟨fun ⟨hz, hzw⟩ ↦ ⟨hz.1, hzw⟩, fun ⟨hz0, hzw⟩ ↦ ⟨⟨hz0, hzw.trans hwM⟩, hzw⟩⟩) i h x y
/-- Single-coordinate Poisson jump integral over `(0, ∞)` for rates `0 ≤ v` and `0 ≤ w`. -/
lemma integral_Ioi_jump_coord {n : ℕ} {v w : ℝ} (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) (i : Fin n) (h : (Fin n
    → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : (∫ z in Set.Ioi (0 : ℝ), (h (if z ≤ v then
    flipCoord x i else x) (if z ≤ w then flipCoord y i else y) - h x y)) = if v ≤ w then v * diffXY
    i h x y + (w - v) * diffY i h x y else w * diffXY i h x y + (v - w) * (h (flipCoord x i) y - h x
    y) := integral_set_jump_coord measurableSet_Ioi hv0 hw0 (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) i h
    x y
private lemma sum_jump_eq_jointGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (ht : t ≤ T) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (active : Bool) (h : (Fin n → Bool) →
    (Fin n → Bool) → ℝ) (x y : Fin n → Bool) (g : Fin n → ℝ)
    (hg : ∀ i : Fin n, g i =
      let v := revJumpRate T t f i x; let w := coupledJumpRate T t f δbar active i x
      if v ≤ w then v * diffXY i h x y + (w - v) * diffY i h x y
      else w * diffXY i h x y + (v - w) * (h (flipCoord x i) y - h x y)) :
    (∑ i : Fin n, g i) = jointGen T t f δbar active h x y := by
  have hterm : ∀ i : Fin n, g i = (1 / 2 : ℝ) * (edgeRatio T t f i x * diffXY i h x y) +
      if active then powerSplitCoeff T t f δbar i x * scoreCoord T t f i x *
        (if 0 < scoreCoord T t f i x then diffY i h x y else diffY i h (flipCoord x i) y)
      else 0 := fun i ↦ (hg i).trans (coupledJumpRate_split_eq hf ht hδ0 hδ1 active i h x y)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [jointGen_def, syncJointGen_def]; congr 1; cases active <;> simp [perturbGen_def]

/-- Sum of bounded-box Poisson jump integrals over `(0, M]` equals `jointGen`. -/
theorem integral_Ioc_jump_eq_jointGen {n : ℕ} {T t M : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f
    z) (ht : t ≤ T) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (active : Bool) (h : (Fin n → Bool)
    → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) (hMv : ∀ i, revJumpRate T t f i x ≤ M) (hMw : ∀ i,
    coupledJumpRate T t f δbar active i x ≤ M) : (∑ i : Fin n, ∫ z in Set.Ioc (0 : ℝ) M, (h (if z ≤
    revJumpRate T t f i x then flipCoord x i else x) (if z ≤ coupledJumpRate T t f δbar active i x
    then flipCoord y i else y) - h x y)) = jointGen T t f δbar active h x y :=
  sum_jump_eq_jointGen hf ht hδ0 hδ1 active h x y _ fun i ↦
    integral_Ioc_jump_coord (revJumpRate_nonneg hf ht i x) (hMv i)
      (coupledJumpRate_nonneg hf ht hδ0 active i x) (hMw i) i h x y

/-- Sum of half-line Poisson jump integrals over `(0, ∞)` equals `jointGen`. -/
theorem integral_Ioi_jump_eq_jointGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (ht : t ≤ T) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (active : Bool) (h : (Fin n → Bool) →
    (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : (∑ i : Fin n, ∫ z in Set.Ioi (0 : ℝ), (h (if z ≤
    revJumpRate T t f i x then flipCoord x i else x) (if z ≤ coupledJumpRate T t f δbar active i x
    then flipCoord y i else y) - h x y)) = jointGen T t f δbar active h x y :=
  sum_jump_eq_jointGen hf ht hδ0 hδ1 active h x y _ fun i ↦
    integral_Ioi_jump_coord (revJumpRate_nonneg hf ht i x)
      (coupledJumpRate_nonneg hf ht hδ0 active i x) i h x y

end PowerCouplingGenerators

/-! ### 3. Boolean Bridge Functions and Conditional Bridge Identities -/

section BooleanBridge
/-- Terminal likelihood $H_t^\zeta(x) := \mathbb{P}(V_T = \zeta \mid V_t = x)$. -/
def terminalLikelihood {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (zeta x : Fin n → Bool) : ℝ := f
    zeta * BooleanFunction.noiseKernel (Real.exp (-(T - t))) x zeta / heatFlow (T - t) f x
/-- Definitional unfolding of `terminalLikelihood`. -/
lemma terminalLikelihood_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (zeta x : Fin n → Bool) :
    terminalLikelihood T t f zeta x = f zeta * BooleanFunction.noiseKernel (Real.exp (-(T - t))) x
    zeta / heatFlow (T - t) f x := rfl

/-- Explicit product formula for `terminalLikelihood`. -/
theorem terminalLikelihood_eq_prod {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (zeta x : Fin n →
    Bool) : terminalLikelihood T t f zeta x = (2 : ℝ)⁻¹ ^ n * f zeta * (∏ j : Fin n, (1 + Real.exp
    (-(T - t)) * σ (x j) * σ (zeta j))) / heatFlow (T - t) f x := by
  rw [terminalLikelihood_def, BooleanFunction.noiseKernel_def, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, inv_pow]; ring
/-- Nonnegativity $0 \le H_t^\zeta(x)$ when $f \ge 0$, $t \le T$, and $0 < P_{T - t} f(x)$. -/
lemma terminalLikelihood_nonneg {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 ≤ f z) (ht :
    t ≤ T) {x : Fin n → Bool} (hpos : 0 < heatFlow (T - t) f x) (zeta : Fin n → Bool) : 0 ≤
    terminalLikelihood T t f zeta x := by
  rw [terminalLikelihood_def]
  exact div_nonneg (mul_nonneg (hf zeta) (BooleanFunction.noiseKernel_nonneg
    (abs_le.mpr ⟨by linarith [Real.exp_pos (-(T - t))], Real.exp_le_one_iff.mpr (by linarith)⟩)
    x zeta)) hpos.le
/-- Strict positivity $0 < H_t^\zeta(x)$ for $f > 0$ and $t < T$. -/
lemma terminalLikelihood_pos {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ht : t
    < T) (zeta x : Fin n → Bool) : 0 < terminalLikelihood T t f zeta x := by
  rw [terminalLikelihood_def]
  exact div_pos (mul_pos (hf zeta) (by
    rw [BooleanFunction.noiseKernel_def]
    exact Finset.prod_pos fun j _ ↦ div_pos (one_add_mul_boolSign_pos (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by linarith)) (x j) (zeta j)) (by norm_num)))
    (heatFlow_pos hf (sub_nonneg.mpr ht.le) x)

/-- Normalization $\sum_{\zeta} H_t^\zeta(x) = 1$ for $f > 0$ and $t \le T$. -/
theorem sum_terminalLikelihood_eq_one {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (ht : t ≤ T) (x : Fin n → Bool) : (∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x) = 1
    := by
  have hpos := heatFlow_pos hf (sub_nonneg.mpr ht) x
  simp_rw [terminalLikelihood_def, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hpos.ne', heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel,
    ← sum_boolCube_eq]
  exact Finset.sum_congr rfl fun zeta _ ↦ mul_comm _ _
private lemma heatFlow_indicator_eq_noiseKernel {n : ℕ} (r : ℝ) (zeta x : Fin n → Bool) : heatFlow r
    (fun y : Fin n → Bool ↦ if y = zeta then (1 : ℝ) else 0) x = BooleanFunction.noiseKernel
    (Real.exp (-r)) x zeta := by
  classical
  rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq,
    Finset.sum_eq_single zeta (fun _ _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ zeta) h)]
  simp

/-- Backward space-time harmonicity $(\partial_t + \widetilde{\mathcal{L}}_t) H_t^\zeta = 0$. -/
theorem hasDerivAt_terminalLikelihood_add_revGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀
    z, 0 < f z) (ht : t ≤ T) (zeta x : Fin n → Bool) : HasDerivAt (fun s ↦ terminalLikelihood T s f
    zeta x) (-(revGen T t f (terminalLikelihood T t f zeta) x)) t := by
  classical
  have hpos : ∀ z : Fin n → Bool, heatFlow (T - t) f z ≠ 0 :=
    fun z ↦ (heatFlow_pos hf (sub_nonneg.mpr ht) z).ne'
  let g₁ : (Fin n → Bool) → ℝ := fun y ↦ if y = zeta then (1 : ℝ) else 0
  have hdiv := (hasDerivAt_heatFlow_div_heatFlow T T g₁ f t hpos x).const_mul (f zeta)
  rw [show (fun s ↦ f zeta * (heatFlow (T - s) g₁ x / heatFlow (T - s) f x)) =
      fun s ↦ terminalLikelihood T s f zeta x from funext fun s ↦ by
    dsimp [g₁]; rw [heatFlow_indicator_eq_noiseKernel, terminalLikelihood_def, mul_div_assoc]]
    at hdiv
  refine hdiv.congr_deriv ?_
  rw [revGen_def, ← neg_mul, ← mul_assoc, mul_comm (f zeta) (-(1 / 2 : ℝ)), mul_assoc,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp [g₁]; rw [heatFlow_indicator_eq_noiseKernel, heatFlow_indicator_eq_noiseKernel,
      edgeRatio_def, terminalLikelihood_def, terminalLikelihood_def]; ring
/-- Derivative identity $\partial_t H_t^\zeta(x) + \widetilde{\mathcal{L}}_t H_t^\zeta(x) = 0$. -/
theorem deriv_terminalLikelihood_add_revGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0
    < f z) (ht : t ≤ T) (zeta x : Fin n → Bool) : deriv (fun s ↦ terminalLikelihood T s f zeta x) t
    + revGen T t f (terminalLikelihood T t f zeta) x = 0 := by rw
    [(hasDerivAt_terminalLikelihood_add_revGen hf ht zeta x).deriv, neg_add_cancel]
/-- Conditioned likelihood ratio $r_{t, i}^\zeta(x) := H_t^\zeta(\sigma_i x) / H_t^\zeta(x)$. -/
def likelihoodEdgeRatio {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (zeta : Fin n → Bool) (i : Fin n)
    (x : Fin n → Bool) : ℝ := terminalLikelihood T t f zeta (flipCoord x i) / terminalLikelihood T t
    f zeta x
/-- Definitional unfolding of `likelihoodEdgeRatio`. -/
lemma likelihoodEdgeRatio_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (zeta : Fin n → Bool) (i :
    Fin n) (x : Fin n → Bool) : likelihoodEdgeRatio T t f zeta i x = terminalLikelihood T t f zeta
    (flipCoord x i) / terminalLikelihood T t f zeta x := rfl
/-- Conditioned transition edge ratio $\lambda_{t, i}^\zeta(x)$. -/
def condEdgeRatio {n : ℕ} (T t : ℝ) (zeta : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  (1 - Real.exp (-(T - t)) * σ (x i) * σ (zeta i)) /
    (1 + Real.exp (-(T - t)) * σ (x i) * σ (zeta i))
/-- Definitional unfolding of `condEdgeRatio`. -/
lemma condEdgeRatio_def {n : ℕ} (T t : ℝ) (zeta : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) :
    condEdgeRatio T t zeta i x = (1 - Real.exp (-(T - t)) * σ (x i) * σ (zeta i)) / (1 + Real.exp
    (-(T - t)) * σ (x i) * σ (zeta i)) := rfl
/-- Strict positivity $0 < \lambda_{t, i}^\zeta(x)$ when $t < T$. -/
lemma condEdgeRatio_pos {n : ℕ} {T t : ℝ} (ht : t < T) (zeta : Fin n → Bool) (i : Fin n) (x : Fin n
    → Bool) : 0 < condEdgeRatio T t zeta i x := by
  rw [condEdgeRatio_def]; have h0 := Real.exp_pos (-(T - t))
  have h1 := Real.exp_lt_one_iff.mpr (by linarith : -(T - t) < 0)
  have hnum : 0 < 1 - Real.exp (-(T - t)) * σ (x i) * σ (zeta i) := by
    have h := one_add_mul_boolSign_pos h0 h1 (!x i) (zeta i); rw [boolSign_not] at h; linarith
  exact div_pos hnum (one_add_mul_boolSign_pos h0 h1 (x i) (zeta i))

/-- Product identity $r_{t, i}^\zeta(x) Y_i(t, x) = \lambda_{t, i}^\zeta(x)$. -/
theorem likelihoodEdgeRatio_mul_edgeRatio {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 <
    f z) (ht : t < T) (zeta : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) : likelihoodEdgeRatio T t
    f zeta i x * edgeRatio T t f i x = condEdgeRatio T t zeta i x := by
  have hρ0 := Real.exp_pos (-(T - t)); have hfζ := (hf zeta).ne'
  have hρ1 := Real.exp_lt_one_iff.mpr (by linarith : -(T - t) < 0)
  have hfx := (heatFlow_pos hf (sub_nonneg.mpr ht.le) x).ne'
  have hfxi := (heatFlow_pos hf (sub_nonneg.mpr ht.le) (flipCoord x i)).ne'
  rw [likelihoodEdgeRatio_def, edgeRatio_def, terminalLikelihood_def, terminalLikelihood_def,
    condEdgeRatio_def, BooleanFunction.noiseKernel_def, BooleanFunction.noiseKernel_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show (∏ j ∈ Finset.univ.erase i,
        (1 + Real.exp (-(T - t)) * σ (flipCoord x i j) * σ (zeta j)) / 2) =
      ∏ j ∈ Finset.univ.erase i, (1 + Real.exp (-(T - t)) * σ (x j) * σ (zeta j)) / 2 from
      Finset.prod_congr rfl fun j hj ↦ by rw [flipCoord_apply_ne x (Finset.ne_of_mem_erase hj)],
    boolSign_flipCoord]
  have hprod_ne : (∏ j ∈ Finset.univ.erase i,
      (1 + Real.exp (-(T - t)) * σ (x j) * σ (zeta j)) / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (div_pos (one_add_mul_boolSign_pos hρ0 hρ1 (x j) (zeta j)) (by norm_num)).ne'
  have hden_ne := (one_add_mul_boolSign_pos hρ0 hρ1 (x i) (zeta i)).ne'
  field_simp [hfζ, hfx, hfxi, hprod_ne, hden_ne]; ring

/-- Uniform bound $\lambda_{t, i}^\zeta(x) \in [\kappa_a^{-1}, \kappa_a]$. -/
theorem condEdgeRatio_mem_Icc {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) (zeta : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) : condEdgeRatio T
    t zeta i x ∈ Set.Icc (kappa a)⁻¹ (kappa a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h1pa : 0 < 1 + a := by linarith
  set ρ := Real.exp (-(T - t)); have hρ0 : 0 < ρ := Real.exp_pos _
  have hρa : ρ ≤ a := by
    simpa [ρ, Real.exp_log ha0] using
      Real.exp_le_exp.mpr (show -(T - t) ≤ Real.log a by rw [hT]; linarith)
  rw [condEdgeRatio_def, kappa_def, inv_div,
    show 1 - ρ * σ (x i) * σ (zeta i) = 1 - ρ * (σ (x i) * σ (zeta i)) by ring,
    show 1 + ρ * σ (x i) * σ (zeta i) = 1 + ρ * (σ (x i) * σ (zeta i)) by ring]
  rcases boolSign_mul_eq (x i) (zeta i) with hs | hs <;> rw [hs] <;>
    exact ⟨(div_le_div_iff₀ h1pa (by linarith)).mpr (by nlinarith),
      (div_le_div_iff₀ (by linarith) h1a).mpr (by nlinarith)⟩
/-- Conditional mean coordinate $m_t^{[i]}(a, T_{\mathrm{o}}, x, y, \zeta)$. -/
def bridgeMeanCoord {n : ℕ} (a To t : ℝ) (x y zeta : Fin n → Bool) (i : Fin n) : ℝ := bridgeCoeffA a
    To t * σ (y i) + bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))
/-- Definitional unfolding of `bridgeMeanCoord`. -/
lemma bridgeMeanCoord_def {n : ℕ} (a To t : ℝ) (x y zeta : Fin n → Bool) (i : Fin n) :
    bridgeMeanCoord a To t x y zeta i = bridgeCoeffA a To t * σ (y i) + bridgeCoeffB a To t * (σ (x
    i) * σ (y i) * σ (zeta i)) := rfl
/-- Conditional mean vector $m_t(x, y, \zeta) \in \mathbb{R}^n$. -/
def bridgeMeanVec {n : ℕ} (a To t : ℝ) (x y zeta : Fin n → Bool) : Fin n → ℝ := fun i ↦
    bridgeMeanCoord a To t x y zeta i
/-- Definitional unfolding of `bridgeMeanVec`. -/
lemma bridgeMeanVec_def {n : ℕ} (a To t : ℝ) (x y zeta : Fin n → Bool) : bridgeMeanVec a To t x y
    zeta = fun i ↦ bridgeMeanCoord a To t x y zeta i := rfl
/-- Coordinate evaluation of `bridgeMeanVec`. -/
@[simp]
lemma bridgeMeanVec_apply {n : ℕ} (a To t : ℝ) (x y zeta : Fin n → Bool) (i : Fin n) : bridgeMeanVec
    a To t x y zeta i = bridgeMeanCoord a To t x y zeta i := rfl
/-- Boolean bridge function $q_t^\zeta(x, y) := \phi(m_t(x, y, \zeta))$. -/
def bridgeVal {n : ℕ} (a To t : ℝ) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) : ℝ :=
    multilinearExt φ (bridgeMeanVec a To t x y zeta)
/-- Definitional unfolding of `bridgeVal`. -/
lemma bridgeVal_def {n : ℕ} (a To t : ℝ) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) :
    bridgeVal a To t φ x y zeta = multilinearExt φ (bridgeMeanVec a To t x y zeta) := rfl
/-- Conditioned synchronized generator $\mathcal{L}_t^{0, \zeta} h(x, y)$. -/
def condSyncGen {n : ℕ} (T t : ℝ) (zeta : Fin n → Bool) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x
    y : Fin n → Bool) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, condEdgeRatio T t zeta i x * diffXY i h x y
/-- Definitional unfolding of `condSyncGen`. -/
lemma condSyncGen_def {n : ℕ} (T t : ℝ) (zeta : Fin n → Bool) (h : (Fin n → Bool) → (Fin n → Bool) →
    ℝ) (x y : Fin n → Bool) : condSyncGen T t zeta h x y = (1 / 2 : ℝ) * ∑ i : Fin n, condEdgeRatio
    T t zeta i x * diffXY i h x y := rfl
private lemma bridgeMeanVec_eq_update {n : ℕ} (a To t : ℝ) (x y zeta : Fin n → Bool) (i : Fin n) (x'
    y' : Fin n → Bool) (hx : ∀ j ≠ i, x' j = x j) (hy : ∀ j ≠ i, y' j = y j) : bridgeMeanVec a To t
    x' y' zeta = Function.update (bridgeMeanVec a To t x y zeta) i (bridgeMeanCoord a To t x' y'
    zeta i) := by
  ext j; by_cases hij : j = i
  · subst hij; simp
  · simp [bridgeMeanCoord_def, hx j hij, hy j hij, hij]

/-- Single-coordinate $y$-difference identity for `bridgeVal` at $(x, y)$. -/
theorem bridge_diff_plus {n : ℕ} (a To t : ℝ) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) (i
    : Fin n) : diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) x y = -2 * bridgeMeanCoord a To t x y
    zeta i * multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) := by
  rw [diffY_def, bridgeVal_def, bridgeVal_def,
    bridgeMeanVec_eq_update a To t x y zeta i x (flipCoord y i) (fun _ _ ↦ rfl)
      (fun _ hj ↦ flipCoord_apply_ne y hj),
    show bridgeMeanCoord a To t x (flipCoord y i) zeta i = -bridgeMeanCoord a To t x y zeta i by
      simp only [bridgeMeanCoord_def, boolSign_flipCoord]; ring]
  exact multilinearExt_flip_coord φ (bridgeMeanVec a To t x y zeta) i
/-- Single-coordinate $y$-difference identity for `bridgeVal` at $(\sigma_i x, y)$. -/
theorem bridge_diff_minus {n : ℕ} (a To t : ℝ) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) (i
    : Fin n) : diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) (flipCoord x i) y = -2 *
    (bridgeCoeffA a To t * σ (y i) - bridgeCoeffB a To t * σ (x i) * σ (y i) * σ (zeta i)) *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) := by
  rw [bridge_diff_plus, bridgeMeanVec_eq_update a To t x y zeta i (flipCoord x i) y
    (fun _ hj ↦ flipCoord_apply_ne x hj) (fun _ _ ↦ rfl), multilinearDeriv_update_self]
  simp only [bridgeMeanCoord_def, boolSign_flipCoord]; ring
/-- Diagonal coordinate difference identity for `bridgeVal`. -/
theorem bridge_diff_xy {n : ℕ} (a To t : ℝ) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) (i :
    Fin n) : diffXY i (fun u v ↦ bridgeVal a To t φ u v zeta) x y = -2 * bridgeCoeffA a To t * σ (y
    i) * multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) := by
  rw [diffXY_def, bridgeVal_def, bridgeVal_def,
    bridgeMeanVec_eq_update a To t x y zeta i (flipCoord x i) (flipCoord y i)
      (fun _ hj ↦ flipCoord_apply_ne x hj) (fun _ hj ↦ flipCoord_apply_ne y hj),
    show bridgeMeanCoord a To t (flipCoord x i) (flipCoord y i) zeta i =
      bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i)) - bridgeCoeffA a To t * σ (y i) by
      simp only [bridgeMeanCoord_def, boolSign_flipCoord]; ring]
  conv_lhs =>
    arg 2; rw [bridgeMeanVec_eq_update a To t x y zeta i x y (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      show bridgeMeanCoord a To t x y zeta i =
        bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i)) + bridgeCoeffA a To t * σ (y i) by
        simp only [bridgeMeanCoord_def]; ring]
  rw [multilinearExt_neg_coord_diff]; ring
/-- Conditional mean range bound $m_t^{[i]}(a, T_{\mathrm{o}}, x, y, \zeta) \in [-1, 1]$. -/
theorem bridge_mean_mem_Icc {n : ℕ} {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) (x y zeta
    : Fin n → Bool) (i : Fin n) : bridgeMeanCoord a To t x y zeta i ∈ Set.Icc (-1 : ℝ) 1 := by
  simpa only [bridgeMeanCoord_def, show σ (x i) * σ (zeta i) * σ (y i) =
    σ (x i) * σ (y i) * σ (zeta i) by ring] using
    (bridge_b_control_scalar ha0 ha1 ht (boolSign_mul_eq (x i) (zeta i))
      (boolSign_eq_one_or_neg_one (y i))).1
/-- Bridge variance control $\lambda_{t, i}^\zeta b_t^2 \le \frac{a^2}{1-a^2}(1-(m_t^{[i]})^2)$. -/
theorem bridge_b_control {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log
    a) (ht : t ≤ To) (x y zeta : Fin n → Bool) (i : Fin n) : condEdgeRatio T t zeta i x *
    bridgeCoeffB a To t ^ 2 ≤ (a ^ 2 / (1 - a ^ 2)) * (1 - bridgeMeanCoord a To t x y zeta i ^ 2) :=
    by
  have hexp : Real.exp (-(T - t)) = a * bridgeGamma To t := by
    rw [hT, bridgeGamma_def, show -(To - Real.log a - t) = Real.log a + -(To - t) by ring,
      Real.exp_add, Real.exp_log ha0]
  rw [show condEdgeRatio T t zeta i x =
      (1 - a * bridgeGamma To t * (σ (x i) * σ (zeta i))) /
        (1 + a * bridgeGamma To t * (σ (x i) * σ (zeta i))) by rw [condEdgeRatio_def, hexp]; ring]
  simpa only [bridgeMeanCoord_def, show σ (x i) * σ (zeta i) * σ (y i) =
    σ (x i) * σ (y i) * σ (zeta i) by ring] using
    (bridge_b_control_scalar ha0 ha1 ht (boolSign_mul_eq (x i) (zeta i))
      (boolSign_eq_one_or_neg_one (y i))).2
private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ → ℝ) (g'
    : ι → ℝ) (t : ℝ) (hg : ∀ i ∈ S, HasDerivAt (g i) (g' i) t) : HasDerivAt (fun s ↦ ∏ i ∈ S, g i s)
    (∑ i ∈ S, g' i * ∏ j ∈ S.erase i, g j t) t := by
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a S ha ih =>
    have hmul := (hg a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [show (g a * fun s ↦ ∏ i ∈ S, g i s) = fun s ↦ ∏ i ∈ insert a S, g i s from
      funext fun s ↦ (Finset.prod_insert (f := fun i ↦ g i s) ha).symm] at hmul
    refine hmul.congr_deriv ?_; rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring
private lemma hasDerivAt_multilinearExt_comp {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : ℝ → Fin n → ℝ)
    (z' : Fin n → ℝ) (t : ℝ) (hz : ∀ i : Fin n, HasDerivAt (fun s ↦ z s i) (z' i) t) : HasDerivAt
    (fun s ↦ multilinearExt φ (z s)) (∑ i : Fin n, multilinearDeriv i φ (z t) * z' i) t := by
  rw [show (fun s ↦ multilinearExt φ (z s)) =
      fun s ↦ ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff φ S * ∏ i ∈ S, z s i from
    funext fun s ↦ multilinearExt_def φ (z s)]
  refine (HasDerivAt.fun_sum fun S _ ↦
    (hasDerivAt_finset_prod S (fun i s ↦ z s i) z' t fun i _ ↦ hz i).const_mul _).congr_deriv ?_
  rw [show (∑ S : Finset (Fin n), BooleanFunction.fourierCoeff φ S *
      ∑ i ∈ S, z' i * ∏ j ∈ S.erase i, z t j) = ∑ S : Finset (Fin n), ∑ i : Fin n,
        if i ∈ S then (BooleanFunction.fourierCoeff φ S * ∏ j ∈ S.erase i, z t j) * z' i else 0 from
    Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun i _ ↦ by ring, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [multilinearDeriv_def, Finset.sum_mul, ← Finset.sum_filter]
/-- Time derivative of `bridgeVal`: $\partial_t q_t^\zeta = -\mathcal{L}_t^{0, \zeta} q_t^\zeta$. -/
theorem hasDerivAt_bridgeVal {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) : HasDerivAt (fun s
    ↦ bridgeVal a To s φ x y zeta) (-(condSyncGen T t zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x
    y)) t := by
  have hz : ∀ i : Fin n, HasDerivAt (fun s ↦ bridgeMeanVec a To s x y zeta i)
      (condEdgeRatio T t zeta i x * bridgeCoeffA a To t * σ (y i)) t := fun i ↦ by
    have hode := bridge_mean_ode ha0 ha1 ht (boolSign_eq_one_or_neg_one (x i))
      (boolSign_eq_one_or_neg_one (y i)) (boolSign_eq_one_or_neg_one (zeta i))
    have hexp : Real.exp (-(T - t)) = a * bridgeGamma To t := by
      rw [hT, bridgeGamma_def, show -(To - Real.log a - t) = Real.log a + -(To - t) by ring,
        Real.exp_add, Real.exp_log ha0]
    rw [show (fun s ↦ bridgeCoeffA a To s * σ (y i) +
        bridgeCoeffB a To s * (σ (x i) * σ (y i) * σ (zeta i))) =
        fun s ↦ bridgeMeanVec a To s x y zeta i from
      funext fun s ↦ by rw [bridgeMeanVec_apply, bridgeMeanCoord_def]] at hode
    refine hode.congr_deriv ?_; rw [condEdgeRatio_def, hexp]; ring
  have hcomp := hasDerivAt_multilinearExt_comp φ (fun s ↦ bridgeMeanVec a To s x y zeta) _ t hz
  rw [show (fun s ↦ multilinearExt φ (bridgeMeanVec a To s x y zeta)) =
      fun s ↦ bridgeVal a To s φ x y zeta from
    funext fun s ↦ (bridgeVal_def a To s φ x y zeta).symm] at hcomp
  refine hcomp.congr_deriv ?_; rw [condSyncGen_def, ← neg_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bridge_diff_xy]; ring
/-- Space-time harmonicity $\partial_t q_t^\zeta + \mathcal{L}_t^{0, \zeta} q_t^\zeta = 0$. -/
theorem bridge_harmonic {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log
    a) (ht : t ≤ To) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) : deriv (fun s ↦ bridgeVal a
    To s φ x y zeta) t + condSyncGen T t zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x y = 0 := by
    rw [(hasDerivAt_bridgeVal ha0 ha1 hT ht φ x y zeta).deriv, neg_add_cancel]

/-- Time derivative and carr\'e-du-champ energy identity for $(q_t^\zeta)^2$. -/
theorem hasDerivAt_bridgeVal_sq {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) : HasDerivAt (fun s
    ↦ bridgeVal a To s φ x y zeta ^ 2) (-(condSyncGen T t zeta (fun u v ↦ bridgeVal a To t φ u v
    zeta ^ 2) x y) + 2 * bridgeCoeffA a To t ^ 2 * ∑ i : Fin n, condEdgeRatio T t zeta i x *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2) t := by
  have hsq := ((hasDerivAt_bridgeVal ha0 ha1 hT ht φ x y zeta).pow 2).congr_deriv
    (by ring : 2 * bridgeVal a To t φ x y zeta ^ (2 - 1) *
      (-(condSyncGen T t zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x y)) =
      -(2 * bridgeVal a To t φ x y zeta *
        condSyncGen T t zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x y))
  refine hsq.congr_deriv ?_; rw [condSyncGen_def, condSyncGen_def]; simp only [diffXY_def]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff := bridge_diff_xy a To t φ x y zeta i; rw [diffXY_def] at hdiff
  have hsq_diff : (bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta -
      bridgeVal a To t φ x y zeta) ^ 2 =
      4 * bridgeCoeffA a To t ^ 2 * multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := by
    rw [hdiff]; linear_combination (4 * bridgeCoeffA a To t ^ 2 *
      multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2) * boolSign_sq (y i)
  linear_combination (1 / 2 : ℝ) * condEdgeRatio T t zeta i x * hsq_diff

/-- Carr\'e-du-champ square energy identity for $(q_t^\zeta)^2$. -/
theorem bridge_square_energy {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) : deriv (fun s ↦
    bridgeVal a To s φ x y zeta ^ 2) t + condSyncGen T t zeta (fun u v ↦ bridgeVal a To t φ u v zeta
    ^ 2) x y = 2 * bridgeCoeffA a To t ^ 2 * ∑ i : Fin n, condEdgeRatio T t zeta i x *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := by
  rw [(hasDerivAt_bridgeVal_sq ha0 ha1 hT ht φ x y zeta).deriv]; ring
/-- Terminal boundary value $q_{T_{\mathrm{o}}}^\zeta(x, y) = \phi(y)$ for $0 < a < 1$. -/
theorem bridgeVal_To {n : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (To : ℝ) (φ : (Fin n → Bool) → ℝ)
    (x y zeta : Fin n → Bool) : bridgeVal a To To φ x y zeta = φ y := by
  rw [bridgeVal_def, show bridgeMeanVec a To To x y zeta = fun i ↦ σ (y i) by
    ext i
    rw [bridgeMeanVec_apply, bridgeMeanCoord_def, bridgeCoeffA_To ha0 ha1 To, bridgeCoeffB_To a To]
    ring, multilinearExt_eq_walsh]

/-- Unit-interval bound $q_t^\zeta(x, y) \in [0, 1]$ for $\{0, 1\}$-valued $\phi$. -/
theorem bridgeVal_mem_Icc {n : ℕ} {φ : (Fin n → Bool) → ℝ} (hφ : ∀ z, φ z = 0 ∨ φ z = 1) {a To t :
    ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) (x y zeta : Fin n → Bool) : bridgeVal a To t φ x y
    zeta ∈ Set.Icc (0 : ℝ) 1 := multilinearExt_mem_Icc_of_zero_one hφ (bridge_mean_mem_Icc ha0 ha1
    ht x y zeta)

end BooleanBridge

/-! ### 4. Conditioned Power Generator, Duhamel Discrepancy, and Switched Supermartingale Drift -/

section ConditionedPowerAndSupermartingale
/-- Conditioned power-coupling perturbation generator $\mathcal{B}_t^\zeta h(x, y)$. -/
def condPerturbGen {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (zeta : Fin n → Bool) (h :
    (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, powerSplitCoeff T t f δbar i x * scoreCoord T t f i x *
    (if 0 < scoreCoord T t f i x then diffY i h x y
     else likelihoodEdgeRatio T t f zeta i x * diffY i h (flipCoord x i) y)
/-- Definitional unfolding of `condPerturbGen`. -/
lemma condPerturbGen_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (zeta : Fin n → Bool)
    (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : condPerturbGen T t f δbar zeta
    h x y = ∑ i : Fin n, powerSplitCoeff T t f δbar i x * scoreCoord T t f i x * (if 0 < scoreCoord
    T t f i x then diffY i h x y else likelihoodEdgeRatio T t f zeta i x * diffY i h (flipCoord x i)
    y) := rfl

/-- Terminal-likelihood expectation of `condSyncGen` equals `syncJointGen`. -/
theorem sum_terminalLikelihood_mul_condSyncGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z,
    0 < f z) (ht : t < T) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : (∑ zeta :
    Fin n → Bool, terminalLikelihood T t f zeta x * condSyncGen T t zeta h x y) = syncJointGen T t f
    h x y := by
  simp_rw [condSyncGen_def, Finset.mul_sum]; rw [Finset.sum_comm, syncJointGen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ zeta : Fin n → Bool, terminalLikelihood T t f zeta x *
      ((1 / 2 : ℝ) * (condEdgeRatio T t zeta i x * diffXY i h x y)) =
      terminalLikelihood T t f zeta (flipCoord x i) *
        ((1 / 2 : ℝ) * (edgeRatio T t f i x * diffXY i h x y)) := fun zeta ↦ by
    rw [← likelihoodEdgeRatio_mul_edgeRatio hf ht zeta i x, likelihoodEdgeRatio_def]
    field_simp [(terminalLikelihood_pos hf ht zeta x).ne']
  simp_rw [hterm, ← Finset.sum_mul, sum_terminalLikelihood_eq_one hf ht.le (flipCoord x i), one_mul]

/-- Terminal-likelihood expectation of `condPerturbGen` equals `perturbGen`. -/
theorem sum_terminalLikelihood_mul_condPerturbGen {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀
    z, 0 < f z) (ht : t < T) (δbar : ℝ) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n →
    Bool) : (∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * condPerturbGen T t f δbar zeta
    h x y) = perturbGen T t f δbar h x y := by
  simp_rw [condPerturbGen_def, Finset.mul_sum]; rw [Finset.sum_comm, perturbGen_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hS : 0 < scoreCoord T t f i x
  · simp only [hS, ↓reduceIte]
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_terminalLikelihood_eq_one hf ht.le x, one_mul]
  · simp only [hS, ↓reduceIte]
    have hterm : ∀ zeta : Fin n → Bool, terminalLikelihood T t f zeta x *
        (powerSplitCoeff T t f δbar i x * scoreCoord T t f i x *
          (likelihoodEdgeRatio T t f zeta i x * diffY i h (flipCoord x i) y)) =
        terminalLikelihood T t f zeta (flipCoord x i) *
          (powerSplitCoeff T t f δbar i x * scoreCoord T t f i x *
            diffY i h (flipCoord x i) y) := fun zeta ↦ by
      rw [likelihoodEdgeRatio_def]; field_simp [(terminalLikelihood_pos hf ht zeta x).ne']
    simp_rw [hterm, ← Finset.sum_mul]
    rw [sum_terminalLikelihood_eq_one hf ht.le (flipCoord x i), one_mul]
/-- Conditioned power-splitting weight $w_{t, i}^\zeta(x)$. -/
def condPowerWeight {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (zeta : Fin n → Bool) (i :
    Fin n) (x : Fin n → Bool) : ℝ := powerSplitCoeff T t f δbar i x *
    (if 0 < scoreCoord T t f i x then 1 else likelihoodEdgeRatio T t f zeta i x)
/-- Definitional unfolding of `condPowerWeight`. -/
lemma condPowerWeight_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (zeta : Fin n →
    Bool) (i : Fin n) (x : Fin n → Bool) : condPowerWeight T t f δbar zeta i x = powerSplitCoeff T t
    f δbar i x * (if 0 < scoreCoord T t f i x then 1 else likelihoodEdgeRatio T t f zeta i x) := rfl
private lemma powerSplitRatio_div_le {δbar Y : ℝ} (hδ0 : 0 ≤ δbar) (hY1 : 1 ≤ Y) : powerSplitRatio
    δbar Y / Y ≤ δbar := by
  have hY0 : 0 < Y := by linarith
  rcases eq_or_lt_of_le hY1 with rfl | hYgt
  · rw [powerSplitRatio_eq_one rfl, div_one]
  · rw [powerSplitRatio_gt_one hYgt, div_div, div_le_iff₀ (mul_pos (sub_pos.mpr hYgt) hY0)]
    have hsub : Y - Y ^ (1 - δbar) = Y * (1 - (Y ^ δbar)⁻¹) := by
      rw [← Real.rpow_neg hY0.le δbar]
      have hp : Y * Y ^ (-δbar) = Y ^ (1 - δbar) := by
        simpa only [sub_eq_add_neg, Real.rpow_one] using (Real.rpow_add hY0 1 (-δbar)).symm
      linarith
    have hlog1 := Real.one_sub_inv_le_log_of_pos (Real.rpow_pos_of_pos hY0 δbar)
    have hlog2 : Real.log (Y ^ δbar) ≤ δbar * (Y - 1) := by
      rw [Real.log_rpow hY0 δbar]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hY0) hδ0
    linarith [mul_le_mul_of_nonneg_left (hlog1.trans hlog2) hY0.le]

/-- Conditioned power-splitting bound on $(w_{t, i}^\zeta(x))^2$. -/
theorem condPowerWeight_sq_le {n : ℕ} {a To T t : ℝ} {f : (Fin n → Bool) → ℝ} {δbar : ℝ} (ha0 : 0 <
    a) (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) (hf : ∀ z, 0 < f z) (hδ0 : 0 ≤ δbar)
    (hδ1 : δbar < 1) (zeta : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) : condPowerWeight T t f
    δbar zeta i x ^ 2 ≤ kappa a * lambdaConst a ^ 2 * δbar ^ 2 * condEdgeRatio T t zeta i x := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  have hk1 := one_lt_kappa ha0 ha1; have hL1 := one_le_lambdaConst ha0 ha1
  have h_icc := condEdgeRatio_mem_Icc ha0 ha1 hT ht zeta i x
  have h_pos := condEdgeRatio_pos htT zeta i x
  have hδ_nn := powerSplitCoeff_nonneg hf htT.le hδ0 hδ1 i x
  rw [condPowerWeight_def]; split_ifs with hS
  · rw [mul_one]
    have h1 : powerSplitCoeff T t f δbar i x ^ 2 ≤ (lambdaConst a * δbar) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (by positivity : 0 ≤ lambdaConst a) hδ0])
        (powerSplitCoeff_le ha0 ha1 hT ht hf hδ0 hδ1 i x)
    have h2 : (1 : ℝ) ≤ kappa a * condEdgeRatio T t zeta i x :=
      (inv_le_iff_one_le_mul₀' (by positivity)).mp h_icc.1
    nlinarith [sq_nonneg (lambdaConst a * δbar)]
  · have hY1 : 1 ≤ edgeRatio T t f i x := by
      have hS' := not_lt.mp hS; rw [scoreCoord_def] at hS'; linarith
    have hY0 : 0 < edgeRatio T t f i x := by linarith
    have hmul : powerSplitCoeff T t f δbar i x * likelihoodEdgeRatio T t f zeta i x =
        condEdgeRatio T t zeta i x * (powerSplitCoeff T t f δbar i x / edgeRatio T t f i x) := by
      rw [← likelihoodEdgeRatio_mul_edgeRatio hf htT zeta i x]; field_simp [hY0.ne']
    have hle : powerSplitCoeff T t f δbar i x * likelihoodEdgeRatio T t f zeta i x ≤
        δbar * condEdgeRatio T t zeta i x := by
      rw [hmul, mul_comm]
      exact mul_le_mul_of_nonneg_right (powerSplitRatio_div_le hδ0 hY1) h_pos.le
    have hnn : 0 ≤ powerSplitCoeff T t f δbar i x * likelihoodEdgeRatio T t f zeta i x := by
      rw [hmul]; exact mul_nonneg h_pos.le (div_nonneg hδ_nn hY0.le)
    have hk0 : 0 ≤ kappa a := by linarith
    have hsq : (powerSplitCoeff T t f δbar i x * likelihoodEdgeRatio T t f zeta i x) ^ 2 ≤
        (δbar * condEdgeRatio T t zeta i x) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hδ0 h_pos.le]) hle
    have hLsq : 1 ≤ lambdaConst a ^ 2 := by nlinarith
    have hstep := mul_le_mul_of_nonneg_left h_icc.2 (mul_nonneg (sq_nonneg δbar) h_pos.le)
    nlinarith [mul_nonneg (mul_nonneg hk0 (sq_nonneg δbar)) h_pos.le]
/-- Sign-switched bridge coordinate $c_{t, i}^\zeta(x, y)$. -/
def bridgePerturbCoord {n : ℕ} (a To T t : ℝ) (f : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) (i
    : Fin n) : ℝ := if 0 < scoreCoord T t f i x then
    bridgeCoeffA a To t * σ (y i) + bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))
  else
    bridgeCoeffA a To t * σ (y i) - bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))
/-- Definitional unfolding of `bridgePerturbCoord`. -/
lemma bridgePerturbCoord_def {n : ℕ} (a To T t : ℝ) (f : (Fin n → Bool) → ℝ) (x y zeta : Fin n →
    Bool) (i : Fin n) : bridgePerturbCoord a To T t f x y zeta i = if 0 < scoreCoord T t f i x then
    bridgeCoeffA a To t * σ (y i) + bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i)) else
    bridgeCoeffA a To t * σ (y i) - bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i)) := rfl
/-- Quadratic bound $(c_{t, i}^\zeta(x, y))^2 \le 2(a_t^2 + b_t^2)$. -/
lemma bridgePerturbCoord_sq_le {n : ℕ} (a To T t : ℝ) (f : (Fin n → Bool) → ℝ) (x y zeta : Fin n →
    Bool) (i : Fin n) : bridgePerturbCoord a To T t f x y zeta i ^ 2 ≤ 2 * (bridgeCoeffA a To t ^ 2
    + bridgeCoeffB a To t ^ 2) := by
  rw [bridgePerturbCoord_def]
  have h1 : (bridgeCoeffA a To t * σ (y i)) ^ 2 = bridgeCoeffA a To t ^ 2 := by
    linear_combination bridgeCoeffA a To t ^ 2 * boolSign_sq (y i)
  have h2 : (bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))) ^ 2 =
      bridgeCoeffB a To t ^ 2 := by
    linear_combination bridgeCoeffB a To t ^ 2 * (by
      linear_combination (σ (y i) ^ 2 * σ (zeta i) ^ 2) * boolSign_sq (x i) +
        σ (zeta i) ^ 2 * boolSign_sq (y i) + boolSign_sq (zeta i) :
      (σ (x i) * σ (y i) * σ (zeta i)) ^ 2 = 1)
  split_ifs <;> linarith [sq_nonneg (bridgeCoeffA a To t * σ (y i) -
      bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))),
    sq_nonneg (bridgeCoeffA a To t * σ (y i) +
      bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i)))]

/-- Action of `condPerturbGen` on `bridgeVal`. -/
theorem condPerturbGen_bridgeVal {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ) (δbar : ℝ) (x y
    zeta : Fin n → Bool) : condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x
    y = -2 * ∑ i : Fin n, scoreCoord T t f i x * condPowerWeight T t f δbar zeta i x *
    bridgePerturbCoord a To T t f x y zeta i * multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)
    := by
  rw [condPerturbGen_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condPowerWeight_def, bridgePerturbCoord_def]; by_cases hS : 0 < scoreCoord T t f i x
  · simp only [hS, ↓reduceIte, mul_one]; rw [bridge_diff_plus, bridgeMeanCoord_def]; ring
  · simp only [hS, ↓reduceIte]; rw [bridge_diff_minus]; ring
/-- Conditional bridge energy $\Gamma_t(x, y)$. -/
def bridgeEnergy {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ :=
  ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * ∑ i : Fin n, condEdgeRatio T t zeta i x *
    (bridgeCoeffA a To t ^ 2 + bridgeCoeffB a To t ^ 2) *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2
/-- Definitional unfolding of `bridgeEnergy`. -/
lemma bridgeEnergy_def {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    bridgeEnergy a To T t f φ x y = ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * ∑ i :
    Fin n, condEdgeRatio T t zeta i x * (bridgeCoeffA a To t ^ 2 + bridgeCoeffB a To t ^ 2) *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := rfl
private lemma abs_sum_mul_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (w u v : α → ℝ) (hw : ∀ i, 0 ≤ w
    i) : |∑ i : α, w i * u i * v i| ≤ Real.sqrt (∑ i : α, w i * u i ^ 2) * Real.sqrt (∑ i : α, w i *
    v i ^ 2) := by
  have habs : |∑ i : α, w i * u i * v i| ≤
      ∑ i : α, (Real.sqrt (w i) * |u i|) * (Real.sqrt (w i) * |v i|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hw i),
        show w i * |u i| * |v i| = (Real.sqrt (w i) * Real.sqrt (w i)) * |u i| * |v i| by
          rw [Real.mul_self_sqrt (hw i)]]; ring)
  have hcs := Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ Real.sqrt (w i) * |u i|) (fun i ↦ Real.sqrt (w i) * |v i|))
  have h1 : ∑ i : α, (Real.sqrt (w i) * |u i|) ^ 2 = ∑ i : α, w i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have h2 : ∑ i : α, (Real.sqrt (w i) * |v i|) ^ 2 = ∑ i : α, w i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), h1, h2] at hcs; exact habs.trans hcs

/-- Pointwise bound on $|\mathcal{B}_t^\zeta q_t^\zeta(x, y)|$. -/
theorem abs_condPerturbGen_bridgeVal_le {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T =
    To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) {δbar : ℝ} (hδ0 : 0
    ≤ δbar) (hδ1 : δbar < 1) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool) : ‖condPerturbGen T
    t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x y‖ ≤ 2 * Real.sqrt (2 * kappa a) *
    lambdaConst a * Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2) * Real.sqrt (∑ i :
    Fin n, condEdgeRatio T t zeta i x * (bridgeCoeffA a To t ^ 2 + bridgeCoeffB a To t ^ 2) *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2) := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  have hL0 : 0 ≤ lambdaConst a := by linarith [one_le_lambdaConst ha0 ha1]
  have hk0 : 0 ≤ kappa a := by linarith [one_lt_kappa ha0 ha1]
  set E := ∑ i : Fin n, condEdgeRatio T t zeta i x *
    (bridgeCoeffA a To t ^ 2 + bridgeCoeffB a To t ^ 2) *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2
  have hcs := abs_sum_mul_le_sqrt_mul_sqrt (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ scoreCoord T t f i x)
    (fun i ↦ condPowerWeight T t f δbar zeta i x * bridgePerturbCoord a To T t f x y zeta i *
      multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)) (fun _ ↦ zero_le_one)
  simp only [one_mul] at hcs
  have hv_le : ∑ i : Fin n, (condPowerWeight T t f δbar zeta i x *
      bridgePerturbCoord a To T t f x y zeta i *
      multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)) ^ 2 ≤
      (2 * kappa a * lambdaConst a ^ 2 * δbar ^ 2) * E := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [mul_pow]
    have hmul := mul_le_mul (condPowerWeight_sq_le ha0 ha1 hT ht hf hδ0 hδ1 zeta i x)
      (bridgePerturbCoord_sq_le a To T t f x y zeta i) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hk0 (sq_nonneg _)) (sq_nonneg _))
        (condEdgeRatio_pos htT zeta i x).le)
    linarith [mul_le_mul_of_nonneg_right hmul
      (sq_nonneg (multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)))]
  have hsqrt_le := Real.sqrt_le_sqrt hv_le
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)),
    show 2 * kappa a * lambdaConst a ^ 2 * δbar ^ 2 = (2 * kappa a) * (lambdaConst a * δbar) ^ 2 by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hL0 hδ0)] at hsqrt_le
  rw [condPerturbGen_bridgeVal, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
  have hmul_le := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)))
    (by norm_num : (0 : ℝ) ≤ 2)
  have hrhs_eq : 2 * (Real.sqrt (∑ i : Fin n, scoreCoord T t f i x ^ 2) *
      (Real.sqrt (2 * kappa a) * (lambdaConst a * δbar) * Real.sqrt E)) =
      2 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2) * Real.sqrt E := by
    rw [Real.sqrt_mul (sq_nonneg δbar), Real.sqrt_sq hδ0]; ring
  simp only [mul_assoc] at hmul_le hrhs_eq ⊢; exact hmul_le.trans_eq hrhs_eq
/-- Localized Duhamel function $U_t(x, y) := \sum_{\zeta} H_t^\zeta(x)\,q_t^\zeta(x, y)$. -/
def duhamelVal {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ := ∑ zeta
    : Fin n → Bool, terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta
/-- Definitional unfolding of `duhamelVal`. -/
lemma duhamelVal_def {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    duhamelVal a To T t f φ x y = ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * bridgeVal
    a To t φ x y zeta := rfl

/-- Terminal boundary condition $U_{T_{\mathrm{o}}}(x, y) = \phi(y)$. -/
theorem duhamelVal_To {n : ℕ} {a To T : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a) {f
    : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    duhamelVal a To T To f φ x y = φ y := by
  have htT : To ≤ T := by linarith [Real.log_neg ha0 ha1]
  simp_rw [duhamelVal_def, bridgeVal_To ha0 ha1 To φ x y, ← Finset.sum_mul,
    sum_terminalLikelihood_eq_one hf htT x, one_mul]
/-- Unit-interval bound $U_t(x, y) \in [0, 1]$ for $\{0, 1\}$-valued $\phi$. -/
theorem duhamelVal_mem_Icc {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ z, φ z = 0 ∨ φ z = 1) (x y : Fin n → Bool) : duhamelVal a To T t f φ x y ∈ Set.Icc (0 :
    ℝ) 1 := by
  have htT : t ≤ T := by linarith [Real.log_neg ha0 ha1]
  have hH_nn : ∀ zeta, 0 ≤ terminalLikelihood T t f zeta x := fun zeta ↦
    terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT (heatFlow_pos hf (sub_nonneg.mpr htT) x) zeta
  have hq_icc := fun zeta ↦ bridgeVal_mem_Icc hφ ha0 ha1 ht x y zeta
  refine ⟨Finset.sum_nonneg fun zeta _ ↦ mul_nonneg (hH_nn zeta) (hq_icc zeta).1, ?_⟩
  have hle : (∑ zeta : Fin n → Bool,
      terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta) ≤
      ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * 1 :=
    Finset.sum_le_sum fun zeta _ ↦ mul_le_mul_of_nonneg_left (hq_icc zeta).2 (hH_nn zeta)
  simpa [duhamelVal_def, sum_terminalLikelihood_eq_one hf htT x] using hle
/-- Time derivative identity $\partial_t U_t(x, y) = -\overline{\mathcal{L}}_t^0 U_t(x, y)$. -/
theorem hasDerivAt_duhamelVal {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) : HasDerivAt (fun s ↦ duhamelVal a To T s f φ x y) (-(syncJointGen T t f
    (duhamelVal a To T t f φ) x y)) t := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  refine (HasDerivAt.fun_sum fun zeta (_ : zeta ∈ Finset.univ) ↦
    (hasDerivAt_terminalLikelihood_add_revGen hf htT.le zeta x).mul
      (hasDerivAt_bridgeVal ha0 ha1 hT ht φ x y zeta)).congr_deriv ?_
  rw [show duhamelVal a To T t f φ = fun u v ↦ ∑ zeta : Fin n → Bool,
      terminalLikelihood T t f zeta u * bridgeVal a To t φ u v zeta from
    funext fun u ↦ funext fun v ↦ duhamelVal_def a To T t f φ u v,
    syncJointGen_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun zeta _ ↦ ?_; rw [revGen_def, condSyncGen_def, syncJointGen_def]
  have hsum : (∑ i : Fin n, edgeRatio T t f i x *
      (terminalLikelihood T t f zeta (flipCoord x i) - terminalLikelihood T t f zeta x)) *
      bridgeVal a To t φ x y zeta + terminalLikelihood T t f zeta x * ∑ i : Fin n,
        condEdgeRatio T t zeta i x * (bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta -
          bridgeVal a To t φ x y zeta) = ∑ i : Fin n, edgeRatio T t f i x *
        (terminalLikelihood T t f zeta (flipCoord x i) *
           bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta -
         terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← likelihoodEdgeRatio_mul_edgeRatio hf htT zeta i x, likelihoodEdgeRatio_def]
    field_simp [(terminalLikelihood_pos hf htT zeta x).ne']; ring
  simp only [diffXY_def]; linear_combination -(1 / 2 : ℝ) * hsum

/-- Space-time harmonicity $(\partial_t + \overline{\mathcal{L}}_t^0) U_t(x, y) = 0$. -/
theorem duhamel_harmonic {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log
    a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ) (x y :
    Fin n → Bool) : deriv (fun s ↦ duhamelVal a To T s f φ x y) t + syncJointGen T t f (duhamelVal a
    To T t f φ) x y = 0 := by
  rw [(hasDerivAt_duhamelVal ha0 ha1 hT ht hf φ x y).deriv, neg_add_cancel]
/-- Perturbation generator expansion for $\mathcal{B}_t U_t(x, y)$. -/
theorem perturbGen_duhamelVal {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To -
    Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (δbar : ℝ) (φ : (Fin n →
    Bool) → ℝ) (x y : Fin n → Bool) : perturbGen T t f δbar (duhamelVal a To T t f φ) x y = ∑ zeta :
    Fin n → Bool, terminalLikelihood T t f zeta x * condPerturbGen T t f δbar zeta (fun u v ↦
    bridgeVal a To t φ u v zeta) x y := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  rw [perturbGen_def]; simp_rw [condPerturbGen_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hS : 0 < scoreCoord T t f i x
  · simp only [hS, ↓reduceIte, diffY_def, duhamelVal_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun zeta _ ↦ by ring
  · simp only [hS, ↓reduceIte, diffY_def, duhamelVal_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun zeta _ ↦ ?_
    rw [likelihoodEdgeRatio_def]; field_simp [(terminalLikelihood_pos hf htT zeta x).ne']

/-- Pointwise Duhamel discrepancy bound on $|\mathcal{B}_t U_t(x, y)|$. -/
theorem abs_perturbGen_duhamelVal_le {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To
    - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) {δbar : ℝ} (hδ0 : 0 ≤
    δbar) (hδ1 : δbar < 1) (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ‖perturbGen T t f δbar
    (duhamelVal a To T t f φ) x y‖ ≤ 2 * Real.sqrt (2 * kappa a) * lambdaConst a * Real.sqrt (δbar ^
    2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2) * Real.sqrt (bridgeEnergy a To T t f φ x y) := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  have hL0 : 0 ≤ lambdaConst a := by linarith [one_le_lambdaConst ha0 ha1]
  have hH_nn : ∀ zeta, 0 ≤ terminalLikelihood T t f zeta x := fun zeta ↦
    terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT.le
      (heatFlow_pos hf (sub_nonneg.mpr htT.le) x) zeta
  rw [perturbGen_duhamelVal ha0 ha1 hT ht hf, Real.norm_eq_abs]
  have hcs := abs_sum_mul_le_sqrt_mul_sqrt (fun zeta ↦ terminalLikelihood T t f zeta x)
    (fun _ ↦ (1 : ℝ))
    (fun zeta ↦ condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x y) hH_nn
  simp only [mul_one, one_pow] at hcs
  rw [sum_terminalLikelihood_eq_one hf htT.le x, Real.sqrt_one, one_mul] at hcs
  set C := 2 * Real.sqrt (2 * kappa a) * lambdaConst a *
    Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hL0)
    (Real.sqrt_nonneg _)
  have hsq_le : ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x *
      condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta) x y ^ 2 ≤
      C ^ 2 * bridgeEnergy a To T t f φ x y := by
    rw [bridgeEnergy_def, Finset.mul_sum]; refine Finset.sum_le_sum fun zeta _ ↦ ?_
    have hb := abs_condPerturbGen_bridgeVal_le ha0 ha1 hT ht hf hδ0 hδ1 φ x y zeta
    rw [Real.norm_eq_abs] at hb; have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (condEdgeRatio_pos htT zeta i x).le
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))] at hsq
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hsq (hH_nn zeta)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0] at hsqrt; exact hcs.trans hsqrt
/-- Power-coupling log-likelihood gap $\Xi_t$ (switched at stopping barrier $\tau_\star$). -/
def powerGap {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar Fstar : ℝ) (active : Bool) (xθ x y :
    Fin n → Bool) : ℝ := if active then
    revLogDensity T t f y - (1 - δbar) * revLogDensity T t f x - δbar * revLogDensity T θ f xθ
  else
    revLogDensity T t f y - revLogDensity T t f x + δbar * (Fstar - revLogDensity T θ f xθ)
/-- Definitional unfolding of `powerGap`. -/
lemma powerGap_def {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar Fstar : ℝ) (active : Bool) (xθ
    x y : Fin n → Bool) : powerGap T θ t f δbar Fstar active xθ x y = if active then revLogDensity T
    t f y - (1 - δbar) * revLogDensity T t f x - δbar * revLogDensity T θ f xθ else revLogDensity T
    t f y - revLogDensity T t f x + δbar * (Fstar - revLogDensity T θ f xθ) := rfl

/-- Continuity of `powerGap` across the stopping switch when $F_\star = F_t(x)$. -/
theorem powerGap_switch_eq {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (xθ x y : Fin n →
    Bool) : powerGap T θ t f δbar (revLogDensity T t f x) true xθ x y = powerGap T θ t f δbar
    (revLogDensity T t f x) false xθ x y := by
  rw [powerGap_def, powerGap_def]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
/-- Exponential power-gap martingale multiplier $M_t := \exp(\Xi_t)$. -/
def powerMultiplier {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar Fstar : ℝ) (active : Bool)
    (xθ x y : Fin n → Bool) : ℝ := Real.exp (powerGap T θ t f δbar Fstar active xθ x y)
/-- Definitional unfolding of `powerMultiplier`. -/
lemma powerMultiplier_def {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar Fstar : ℝ) (active :
    Bool) (xθ x y : Fin n → Bool) : powerMultiplier T θ t f δbar Fstar active xθ x y = Real.exp
    (powerGap T θ t f δbar Fstar active xθ x y) := rfl
/-- Strict positivity $0 < M_t$. -/
lemma powerMultiplier_pos {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar Fstar : ℝ) (active :
    Bool) (xθ x y : Fin n → Bool) : 0 < powerMultiplier T θ t f δbar Fstar active xθ x y :=
    Real.exp_pos _
/-- Continuity of `powerMultiplier` across the stopping switch when $F_\star = F_t(x)$. -/
theorem powerMultiplier_switch_eq {n : ℕ} (T θ t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (xθ x y :
    Fin n → Bool) : powerMultiplier T θ t f δbar (revLogDensity T t f x) true xθ x y =
    powerMultiplier T θ t f δbar (revLogDensity T t f x) false xθ x y := by
  rw [powerMultiplier_def, powerMultiplier_def, powerGap_switch_eq]
/-- Single-coordinate power-coupling supermartingale defect $d(\bar{\delta}, Y)$. -/
def powerCoordDefect (δbar Y : ℝ) : ℝ := -(1 / 2 : ℝ) * ((1 - δbar) + δbar * Y - Y ^ δbar)
/-- Definitional unfolding of `powerCoordDefect`. -/
lemma powerCoordDefect_def (δbar Y : ℝ) : powerCoordDefect δbar Y = -(1 / 2 : ℝ) * ((1 - δbar) +
    δbar * Y - Y ^ δbar) := rfl

/-- Nonpositivity of $d(\bar{\delta}, Y) \le 0$ for $Y > 0$ and $\bar{\delta} \in [0, 1]$. -/
theorem powerCoordDefect_nonpos {δbar Y : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar ≤ 1) (hY : 0 < Y) :
    powerCoordDefect δbar Y ≤ 0 := by
  rw [powerCoordDefect_def]; set M : ℝ := (1 - δbar) + δbar * Y
  have hM : 0 < M := by rcases eq_or_lt_of_le hδ0 with rfl | hpos <;> [norm_num [M]; nlinarith]
  have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hM)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hY hM)
  rw [Real.log_div one_ne_zero hM.ne', Real.log_one, zero_sub] at h1
  rw [Real.log_div hY.ne' hM.ne'] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hδ1))
    (mul_le_mul_of_nonneg_left h2 hδ0)
  rw [show (1 - δbar) * (1 / M - 1) + δbar * (Y / M - 1) = 0 by
      dsimp [M]; field_simp [show 1 - δbar + δbar * Y ≠ 0 from hM.ne']; ring,
    show (1 - δbar) * (-Real.log M) + δbar * (Real.log Y - Real.log M) =
      Real.log (Y ^ δbar) - Real.log M by rw [Real.log_rpow hY δbar]; ring] at hcomb
  linarith [(Real.log_le_log_iff (Real.rpow_pos_of_pos hY δbar) hM).mp (by linarith)]
private lemma revLogDensity_flip {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ht
    : t ≤ T) (z : Fin n → Bool) (i : Fin n) : revLogDensity T t f (flipCoord z i) = Real.log
    (edgeRatio T t f i z) + revLogDensity T t f z := by
  have h1 := (heatFlow_pos hf (sub_nonneg.mpr ht) z).ne'
  rw [revLogDensity_def, revLogDensity_def,
    show heatFlow (T - t) f (flipCoord z i) = edgeRatio T t f i z * heatFlow (T - t) f z by
      rw [edgeRatio_def]; field_simp [h1], Real.log_mul (edgeRatio_pos hf ht i z).ne' h1]
private lemma powerMultiplier_flipX_true {n : ℕ} {T θ t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 <
    f z) (ht : t ≤ T) (δbar Fstar : ℝ) (xθ x y : Fin n → Bool) (i : Fin n) : powerMultiplier T θ t f
    δbar Fstar true xθ (flipCoord x i) y = powerMultiplier T θ t f δbar Fstar true xθ x y *
    edgeRatio T t f i x ^ (-(1 - δbar)) := by
  have hY := edgeRatio_pos hf ht i x
  rw [powerMultiplier_def, powerMultiplier_def,
    show powerGap T θ t f δbar Fstar true xθ (flipCoord x i) y =
      powerGap T θ t f δbar Fstar true xθ x y + Real.log (edgeRatio T t f i x ^ (-(1 - δbar))) by
      simp only [powerGap_def, ↓reduceIte, revLogDensity_flip hf ht x i, Real.log_rpow hY]; ring,
    Real.exp_add, Real.exp_log (Real.rpow_pos_of_pos hY _)]
private lemma powerMultiplier_flipXY {n : ℕ} {T θ t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f
    z) (ht : t ≤ T) (δbar Fstar : ℝ) (active : Bool) (xθ x y : Fin n → Bool) (i : Fin n) :
    powerMultiplier T θ t f δbar Fstar active xθ (flipCoord x i) (flipCoord y i) = powerMultiplier T
    θ t f δbar Fstar active xθ x y * (edgeRatio T t f i y / (if active then edgeRatio T t f i x ^ (1
    - δbar) else edgeRatio T t f i x)) := by
  have hY := edgeRatio_pos hf ht i x; have hX := edgeRatio_pos hf ht i y; cases active
  · rw [powerMultiplier_def, powerMultiplier_def,
      show powerGap T θ t f δbar Fstar false xθ (flipCoord x i) (flipCoord y i) =
        powerGap T θ t f δbar Fstar false xθ x y +
          Real.log (edgeRatio T t f i y / edgeRatio T t f i x) by
        simp only [powerGap_def, Bool.false_eq_true, ↓reduceIte, revLogDensity_flip hf ht x i,
          revLogDensity_flip hf ht y i, Real.log_div hX.ne' hY.ne']; ring,
      Real.exp_add, Real.exp_log (div_pos hX hY)]; simp
  · have hYp := Real.rpow_pos_of_pos hY (1 - δbar)
    rw [powerMultiplier_def, powerMultiplier_def,
      show powerGap T θ t f δbar Fstar true xθ (flipCoord x i) (flipCoord y i) =
        powerGap T θ t f δbar Fstar true xθ x y +
          Real.log (edgeRatio T t f i y / edgeRatio T t f i x ^ (1 - δbar)) by
        simp only [powerGap_def, ↓reduceIte, revLogDensity_flip hf ht x i,
          revLogDensity_flip hf ht y i, Real.log_div hX.ne' hYp.ne', Real.log_rpow hY]; ring,
      Real.exp_add, Real.exp_log (div_pos hX hYp)]; simp

/-- Time derivative of `powerMultiplier`. -/
theorem hasDerivAt_powerMultiplier {n : ℕ} {T θ t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (ht : t ≤ T) (δbar Fstar : ℝ) (active : Bool) (xθ x y : Fin n → Bool) : HasDerivAt (fun s ↦
    powerMultiplier T θ s f δbar Fstar active xθ x y) (powerMultiplier T θ t f δbar Fstar active xθ
    x y * ∑ i : Fin n, (scoreCoord T t f i y - (if active then 1 - δbar else 1) * scoreCoord T t f i
    x)) t := by
  have hdy := hasDerivAt_revLogDensity hf ht y; have hdx := hasDerivAt_revLogDensity hf ht x
  cases active
  · simpa [powerMultiplier_def, powerGap_def, Finset.sum_sub_distrib, mul_comm] using
      ((hdy.sub hdx).add_const (δbar * (Fstar - revLogDensity T θ f xθ))).exp
  · simpa [powerMultiplier_def, powerGap_def, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_comm] using
      ((hdy.sub (hdx.const_mul (1 - δbar))).sub_const (δbar * revLogDensity T θ f xθ)).exp
private lemma active_coord_drift_identity {n : ℕ} {T θ t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0
    < f z) (ht : t ≤ T) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (Fstar : ℝ) (xθ x y : Fin n →
    Bool) (H : ℝ → (Fin n → Bool) → ℝ) (i : Fin n) :
    let M := fun u v ↦ powerMultiplier T θ t f δbar Fstar true xθ u v
    (1 / 2 : ℝ) * (edgeRatio T t f i x * diffXY i (fun u v ↦ M u v * H t v) x y) +
      powerSplitCoeff T t f δbar i x * scoreCoord T t f i x *
        (if 0 < scoreCoord T t f i x then diffY i (fun u v ↦ M u v * H t v) x y
         else diffY i (fun u v ↦ M u v * H t v) (flipCoord x i) y) =
      M x y * ((edgeRatio T t f i y / 2) * (H t (flipCoord y i) - H t y) +
        H t y * ((edgeRatio T t f i y - edgeRatio T t f i x - 1 +
          edgeRatio T t f i x ^ δbar) / 2)) := by
  intro M
  have hsplit := coupledJumpRate_split_eq hf ht hδ0 hδ1 true i (fun u v ↦ M u v * H t v) x y
  simp only [↓reduceIte] at hsplit; rw [← hsplit]
  have hY := edgeRatio_pos hf ht i x; have hX := edgeRatio_pos hf ht i y
  obtain ⟨hlt, heq, hgt⟩ := coupledJumpRate_true_cases hf ht δbar i x
  have hXY : M (flipCoord x i) (flipCoord y i) =
      M x y * (edgeRatio T t f i y / edgeRatio T t f i x ^ (1 - δbar)) := by
    simpa [M] using powerMultiplier_flipXY hf ht δbar Fstar true xθ x y i
  have hXonly : M (flipCoord x i) y = M x y * edgeRatio T t f i x ^ (-(1 - δbar)) := by
    simpa [M] using powerMultiplier_flipX_true hf ht δbar Fstar xθ x y i
  have hYonly : M x (flipCoord y i) = M x y * edgeRatio T t f i y := by
    dsimp [M]; rw [powerMultiplier_def, show powerGap T θ t f δbar Fstar true xθ x (flipCoord y i) =
      powerGap T θ t f δbar Fstar true xθ x y + Real.log (edgeRatio T t f i y) by
      simp only [powerGap_def, ↓reduceIte, revLogDensity_flip hf ht y i]; ring,
      Real.exp_add, Real.exp_log hX]; rfl
  simp only [diffXY_def, diffY_def, hXY, hXonly, hYonly]
  rcases lt_trichotomy (edgeRatio T t f i x) 1 with h1 | h1 | h1
  · have hvw : revJumpRate T t f i x ≤ coupledJumpRate T t f δbar true i x := by
      rw [revJumpRate_def, hlt h1]; linarith [Real.rpow_le_one hY.le h1.le hδ0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvw h), revJumpRate_def, hlt h1]
    have hrpow : edgeRatio T t f i x * (edgeRatio T t f i y / edgeRatio T t f i x ^ (1 - δbar)) =
        edgeRatio T t f i x ^ δbar * edgeRatio T t f i y := by
      rw [show edgeRatio T t f i x ^ δbar =
        edgeRatio T t f i x / edgeRatio T t f i x ^ (1 - δbar) by
        simpa only [sub_sub_cancel, Real.rpow_one] using Real.rpow_sub hY 1 (1 - δbar)]; ring
    linear_combination (M x y * H t (flipCoord y i) / 2) * hrpow
  · have hvw : revJumpRate T t f i x ≤ coupledJumpRate T t f δbar true i x := by
      rw [revJumpRate_def, heq h1, h1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvw h), revJumpRate_def, heq h1, h1]; simp; ring
  · have hwv : coupledJumpRate T t f δbar true i x ≤ revJumpRate T t f i x := by
      rw [revJumpRate_def, hgt h1]
      linarith [show edgeRatio T t f i x ^ (1 - δbar) ≤ edgeRatio T t f i x by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : 1 - δbar ≤ 1)]
    split_ifs with hvw
    · have heqv : revJumpRate T t f i x = coupledJumpRate T t f δbar true i x :=
        le_antisymm hvw hwv
      rw [← heqv, revJumpRate_def, sub_self, zero_mul, add_zero]
      rw [revJumpRate_def, hgt h1] at heqv
      have hpow1 : edgeRatio T t f i x ^ (1 - δbar) = edgeRatio T t f i x := by linarith
      have hpow_δ : edgeRatio T t f i x ^ δbar = 1 := by
        rw [show edgeRatio T t f i x ^ δbar =
          edgeRatio T t f i x / edgeRatio T t f i x ^ (1 - δbar) by
          simpa only [sub_sub_cancel, Real.rpow_one] using Real.rpow_sub hY 1 (1 - δbar),
          hpow1, div_self hY.ne']
      rw [hpow1, hpow_δ]; field_simp [hY.ne']; ring
    · rw [revJumpRate_def, hgt h1]
      linear_combination (M x y * H t (flipCoord y i)) * (by
          field_simp [(Real.rpow_pos_of_pos hY _).ne'] :
          (edgeRatio T t f i x ^ (1 - δbar) / 2) *
            (edgeRatio T t f i y / edgeRatio T t f i x ^ (1 - δbar)) = edgeRatio T t f i y / 2) +
        (M x y * H t y / 2) * (by
          simpa only [← sub_eq_add_neg, sub_sub_cancel, Real.rpow_one] using
            (Real.rpow_add hY 1 (-(1 - δbar))).symm :
          edgeRatio T t f i x * edgeRatio T t f i x ^ (-(1 - δbar)) = edgeRatio T t f i x ^ δbar) -
        (M x y * H t y / 2) * (by
          simpa only [add_neg_cancel, Real.rpow_zero] using
            (Real.rpow_add hY (1 - δbar) (-(1 - δbar))).symm :
          edgeRatio T t f i x ^ (1 - δbar) * edgeRatio T t f i x ^ (-(1 - δbar)) = 1)
/-- Active-regime product-generator supermartingale drift for $M_t H_t(W_t)$. -/
theorem powerMultiplier_product_drift_active {n : ℕ} {T θ t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀ z,
    0 < f z) (ht : t ≤ T) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (Fstar : ℝ) (xθ x y : Fin n →
    Bool) (H : ℝ → (Fin n → Bool) → ℝ) (dH : ℝ) (hH : HasDerivAt (fun s ↦ H s y) dH t) :
    let M := fun s u v ↦ powerMultiplier T θ s f δbar Fstar true xθ u v
    HasDerivAt (fun s ↦ M s x y * H s y)
      (M t x y * (dH + revGen T t f (H t) y +
        H t y * ∑ i : Fin n, powerCoordDefect δbar (edgeRatio T t f i x)) -
        jointGen T t f δbar true (fun u v ↦ M t u v * H t v) x y) t := by
  intro M; refine ((hasDerivAt_powerMultiplier hf ht δbar Fstar true xθ x y).mul hH).congr_deriv ?_
  rw [eq_sub_iff_add_eq, jointGen_def, syncJointGen_def, perturbGen_def]
  simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ ↦ active_coord_drift_identity hf ht hδ0 hδ1 Fstar xθ x y H i,
    revGen_def]
  simp only [scoreCoord_def, powerCoordDefect_def]
  have hcombine : (∑ i : Fin n, powerMultiplier T θ t f δbar Fstar true xθ x y *
      ((1 - edgeRatio T t f i y) / 2 - (1 - δbar) * ((1 - edgeRatio T t f i x) / 2))) * H t y +
      ∑ i : Fin n, M t x y * ((edgeRatio T t f i y / 2) * (H t (flipCoord y i) - H t y) +
        H t y * ((edgeRatio T t f i y - edgeRatio T t f i x - 1 +
          edgeRatio T t f i x ^ δbar) / 2)) =
      M t x y * (1 / 2 * ∑ i : Fin n, edgeRatio T t f i y * (H t (flipCoord y i) - H t y) +
        H t y * ∑ i : Fin n, (-(1 / 2 : ℝ) *
          (1 - δbar + δbar * edgeRatio T t f i x - edgeRatio T t f i x ^ δbar))) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, mul_add]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [M]; ring
  rw [add_assoc, add_comm (M t x y * dH), ← add_assoc, hcombine, ← mul_add, add_comm _ dH,
    ← add_assoc]; congr 2; rw [Finset.mul_sum]
/-- Stopped-regime product-generator martingale drift for $M_t H_t(W_t)$. -/
theorem powerMultiplier_product_drift_stopped {n : ℕ} {T θ t : ℝ} {f : (Fin n → Bool) → ℝ} (hf : ∀
    z, 0 < f z) (ht : t ≤ T) (δbar Fstar : ℝ) (xθ x y : Fin n → Bool) (H : ℝ → (Fin n → Bool) → ℝ)
    (dH : ℝ) (hH : HasDerivAt (fun s ↦ H s y) dH t) :
    let M := fun s u v ↦ powerMultiplier T θ s f δbar Fstar false xθ u v
    HasDerivAt (fun s ↦ M s x y * H s y)
      (M t x y * (dH + revGen T t f (H t) y) -
        jointGen T t f δbar false (fun u v ↦ M t u v * H t v) x y) t := by
  intro M; refine ((hasDerivAt_powerMultiplier hf ht δbar Fstar false xθ x y).mul hH).congr_deriv ?_
  rw [eq_sub_iff_add_eq, jointGen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, syncJointGen_def]
  have hsum : (∑ i : Fin n, edgeRatio T t f i x * diffXY i (fun u v ↦ M t u v * H t v) x y) =
      M t x y * ∑ i : Fin n, (edgeRatio T t f i y * (H t (flipCoord y i) - H t y) +
        H t y * (edgeRatio T t f i y - edgeRatio T t f i x)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hY := edgeRatio_pos hf ht i x
    have hXY : M t (flipCoord x i) (flipCoord y i) =
        M t x y * (edgeRatio T t f i y / edgeRatio T t f i x) := by
      simpa [M] using powerMultiplier_flipXY hf ht δbar Fstar false xθ x y i
    simp only [diffXY_def, hXY]; field_simp [hY.ne']; ring
  rw [hsum, revGen_def]; simp only [one_mul, scoreCoord_def]
  have hsum_split : (∑ i : Fin n, (edgeRatio T t f i y * (H t (flipCoord y i) - H t y) +
      H t y * (edgeRatio T t f i y - edgeRatio T t f i x))) =
      (∑ i : Fin n, edgeRatio T t f i y * (H t (flipCoord y i) - H t y)) +
        H t y * ∑ i : Fin n, (edgeRatio T t f i y - edgeRatio T t f i x) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hscore_sum : (∑ i : Fin n,
      ((1 - edgeRatio T t f i y) / 2 - (1 - edgeRatio T t f i x) / 2)) =
      -(1 / 2 : ℝ) * ∑ i : Fin n, (edgeRatio T t f i y - edgeRatio T t f i x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_split, hscore_sum]; ring

end ConditionedPowerAndSupermartingale

end Papers.arxiv_2608_15515

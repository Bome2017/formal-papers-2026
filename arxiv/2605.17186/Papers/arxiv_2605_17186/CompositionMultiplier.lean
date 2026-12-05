module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2605_17186.Defs
public import TauCeti.Analysis.ODE.ScalarLinear

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.LocalFlow

/-!
# Linear-Rate PDE Equivalence and the Composition-Multiplier Representation

Scalar linear-rate generating-function PDE equivalence, falling-factorial converse,
composition-multiplier theorem (`thm:cm`), and formal power series algebraic recursion
(`cor:algebraic_recursion`) from Joshua C. Chang (*"Solving linear-rate ODE hierarchies..."*,
`arXiv:2605.17186`, `paper2_merged.tex` lines 111–189), verified under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17186

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

/-! ### 1. Master-Equation Forward ODE and First-Order PDE -/

section ForwardODEToPDE

private lemma sum_range_flip (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), f i (n - i)) = ∑ i ∈ Finset.range (n + 1), f (n - i) i := by
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
    (Finset.sum_range_reflect (fun i ↦ f (n - i) i) (n + 1))
  rw [Finset.mem_range] at hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]

/-- Coefficient identity for `(A ∂_z + B) G`: `[z^m]` equals `linearRateAction A B (coeff · G) m`.
-/
theorem coeff_linearRatePDE_powerSeries (A B : Polynomial ℝ) (G : PowerSeries ℝ) (m : ℕ) :
    PowerSeries.coeff m (A.toPowerSeries * PowerSeries.derivative G + B.toPowerSeries * G) =
      linearRateAction A B (fun n ↦ PowerSeries.coeff n G) m := by
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, linearRateAction_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i A.toPowerSeries * PowerSeries.coeff j (PowerSeries.derivative G)) m,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i B.toPowerSeries * PowerSeries.coeff j G) m]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_derivative]
  have hA : (∑ i ∈ Finset.range (m + 1),
      A.coeff i * (PowerSeries.coeff (m - i + 1) G * ((m - i : ℕ) + 1 : ℝ))) =
      ∑ n ∈ Finset.Ico 1 (m + 2),
        (n : ℝ) * A.coeff (m + 1 - n) * PowerSeries.coeff n G := by
    rw [sum_range_flip (fun i j ↦ A.coeff i * (PowerSeries.coeff (j + 1) G * ((j : ℕ) + 1 : ℝ))),
      Finset.range_eq_Ico, ← Finset.sum_Ico_add
        (fun n : ℕ ↦ (n : ℝ) * A.coeff (m + 1 - n) * PowerSeries.coeff n G) 0 (m + 1) 1]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (1 : ℕ) + j = j + 1 by omega, show m + 1 - (j + 1) = m - j by omega]
      push_cast; ring
  have hB : (∑ i ∈ Finset.range (m + 1), B.coeff i * PowerSeries.coeff (m - i) G) =
      B.coeff m * PowerSeries.coeff 0 G +
        ∑ n ∈ Finset.Ico 1 (m + 1), B.coeff (m - n) * PowerSeries.coeff n G := by
    rw [sum_range_flip (fun i j ↦ B.coeff i * PowerSeries.coeff j G) m,
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), Nat.sub_zero]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 2), Finset.sum_Ico_succ_top (by omega),
    linearRateOp_zero_col, linearRateOp_pred, hA, Finset.sum_Ico_succ_top (by omega), hB]
  have hmid : (∑ n ∈ Finset.Ico 1 (m + 1), linearRateOp A B m n * PowerSeries.coeff n G) =
      ∑ n ∈ Finset.Ico 1 (m + 1),
        ((n : ℝ) * A.coeff (m + 1 - n) + B.coeff (m - n)) * PowerSeries.coeff n G :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [linearRateOp_of_le A B (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2)]
  simp_rw [hmid, add_mul, Finset.sum_add_distrib, Nat.sub_self]; ring

/-- `G = PowerSeries.mk x` form of `coeff_linearRatePDE_powerSeries`. -/
theorem coeff_linearRatePDE_powerSeries_mk (A B : Polynomial ℝ) (x : ℕ → ℝ) (m : ℕ) :
    PowerSeries.coeff m (A.toPowerSeries * PowerSeries.derivative (PowerSeries.mk x) +
      B.toPowerSeries * PowerSeries.mk x) = linearRateAction A B x m := by
  simpa using coeff_linearRatePDE_powerSeries A B (PowerSeries.mk x) m

/-- Row action of any `IsLinearRateMatrix A B L` coincides with `(A ∂_z + B) G`. -/
theorem sum_isLinearRateMatrix_eq_coeff_pde {A B : Polynomial ℝ} {L : ℕ → ℕ → ℝ}
    (hL : IsLinearRateMatrix A B L) (G : PowerSeries ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 2), L m n * PowerSeries.coeff n G) =
      PowerSeries.coeff m (A.toPowerSeries * PowerSeries.derivative G + B.toPowerSeries * G) := by
  rw [coeff_linearRatePDE_powerSeries, linearRateAction_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [(isLinearRateMatrix_iff A B L).mp hL m n]

/-- Equivalence between `x'_n = (L x)_n` and the power series PDE `∂_t G = A ∂_z G + B G`. -/
theorem hasDerivAt_linearRateODE_iff_coeff_pde (A B : Polynomial ℝ) (x : ℝ → ℕ → ℝ) (t : ℝ) :
    (∀ n, HasDerivAt (fun s ↦ x s n) (linearRateAction A B (x t) n) t) ↔
      ∀ m, HasDerivAt (fun s ↦ PowerSeries.coeff m (PowerSeries.mk (x s)))
        (PowerSeries.coeff m (A.toPowerSeries * PowerSeries.derivative (PowerSeries.mk (x t)) +
          B.toPowerSeries * PowerSeries.mk (x t))) t := by
  simp only [PowerSeries.coeff_mk, coeff_linearRatePDE_powerSeries_mk]

/-- Polynomial specialization of the forward-ODE ↔ PDE identity on every coefficient `m`. -/
theorem polynomial_pde_coeff_eq_linearRateAction (A B P : Polynomial ℝ) (m : ℕ) :
    (A * Polynomial.derivative P + B * P).coeff m = linearRateAction A B P.coeff m := by
  have h := coeff_linearRatePDE_powerSeries A B (P : PowerSeries ℝ) m
  rw [← Polynomial.coeff_coe, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    ← PowerSeries.derivative_coe, h]; simp

private lemma pde_poly_natDegree_le (A B P : Polynomial ℝ) :
    (A * Polynomial.derivative P + B * P).natDegree ≤ P.natDegree + A.natDegree + B.natDegree :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_derivative_le P; omega))
    (Polynomial.natDegree_mul_le.trans (by omega)))

/-- Pointwise evaluation identity: `A(z) P'(z) + B(z) P(z) = ∑ (L P.coeff)_m z^m`. -/
theorem polynomial_pde_eval_eq_sum_linearRateAction (A B P : Polynomial ℝ) (z : ℝ) :
    A.eval z * (Polynomial.derivative P).eval z + B.eval z * P.eval z =
      ∑ m ∈ Finset.range (P.natDegree + A.natDegree + B.natDegree + 1),
        linearRateAction A B P.coeff m * z ^ m := by
  rw [show A.eval z * (Polynomial.derivative P).eval z + B.eval z * P.eval z =
      (A * Polynomial.derivative P + B * P).eval z by
        simp [Polynomial.eval_add, Polynomial.eval_mul],
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (pde_poly_natDegree_le A B P))]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [polynomial_pde_coeff_eq_linearRateAction]

/-- Finite-window generating-function PDE with explicit boundary outflow remainder when `x t`
vanishes above `M`. -/
theorem hasDerivAt_truncatedGF_eq_pde_sub_tail {A B : Polynomial ℝ} {x : ℝ → ℕ → ℝ} {t : ℝ}
    {M : ℕ} (hx : ∀ n, HasDerivAt (fun s ↦ x s n) (linearRateAction A B (x t) n) t)
    (hsupp : ∀ k, M < k → x t k = 0) (z : ℝ) :
    HasDerivAt (fun s ↦ ∑ n ∈ Finset.range (M + 1), x s n * z ^ n)
      (A.eval z * deriv (fun w ↦ ∑ n ∈ Finset.range (M + 1), x t n * w ^ n) z +
        B.eval z * (∑ n ∈ Finset.range (M + 1), x t n * z ^ n) -
        ∑ m ∈ Finset.Ico (M + 1) (M + A.natDegree + B.natDegree + 1),
          linearRateAction A B (x t) m * z ^ m) t := by
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (M + 1), Polynomial.C (x t n) * Polynomial.X ^ n
  have hPcoeff : P.coeff = x t := by
    ext k; simp only [P]; rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]; split_ifs with hk; exacts [rfl, (hsupp k (by omega)).symm]
  have hPeval (w : ℝ) : P.eval w = ∑ n ∈ Finset.range (M + 1), x t n * w ^ n := by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom]
  have hPdeg : P.natDegree ≤ M := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun n hn ↦ (Polynomial.natDegree_C_mul_X_pow_le _ n).trans <|
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hderivP : deriv (fun w ↦ ∑ n ∈ Finset.range (M + 1), x t n * w ^ n) z =
      (Polynomial.derivative P).eval z := by
    rw [show (fun w ↦ ∑ n ∈ Finset.range (M + 1), x t n * w ^ n) = P.eval from
      funext fun w ↦ (hPeval w).symm]; exact (P.hasDerivAt z).deriv
  have hQ : (A * Polynomial.derivative P + B * P).natDegree ≤ M + A.natDegree + B.natDegree :=
    (pde_poly_natDegree_le A B P).trans (by omega)
  have hpde : A.eval z * deriv (fun w ↦ ∑ n ∈ Finset.range (M + 1), x t n * w ^ n) z +
      B.eval z * (∑ n ∈ Finset.range (M + 1), x t n * z ^ n) =
      ∑ m ∈ Finset.range (M + A.natDegree + B.natDegree + 1),
        linearRateAction A B (x t) m * z ^ m := by
    rw [hderivP, ← hPeval z, show A.eval z * (Polynomial.derivative P).eval z +
        B.eval z * P.eval z = (A * Polynomial.derivative P + B * P).eval z by
        simp [Polynomial.eval_add, Polynomial.eval_mul],
      (A * Polynomial.derivative P + B * P).eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
    simp_rw [polynomial_pde_coeff_eq_linearRateAction, hPcoeff]
  rw [hpde, ← Finset.sum_range_add_sum_Ico _
    (by omega : M + 1 ≤ M + A.natDegree + B.natDegree + 1), add_sub_cancel_right]
  simpa using HasDerivAt.fun_sum fun n _ ↦ (hx n).mul_const (z ^ n)

end ForwardODEToPDE

/-! ### 2. Falling-Factorial Converse (Non-Affine Obstruction) -/

section FallingFactorialConverse

/-- Coefficient extraction for `c z^r ∂_z^k G`: falling-factorial weight `c * n.descFactorial k`.
-/
theorem coeff_X_pow_mul_iterate_derivative (c : ℝ) (r k : ℕ) (G : PowerSeries ℝ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.C c * PowerSeries.X ^ r * (PowerSeries.derivative^[k] G)) =
      if m < r then 0
      else c * (((m - r + k).descFactorial k : ℕ) : ℝ) * PowerSeries.coeff (m - r + k) G := by
  rw [mul_assoc, PowerSeries.coeff_C_mul]; by_cases hm : m < r
  · simp [hm, PowerSeries.coeff_X_pow_mul']
  · simp only [hm, ↓reduceIte, PowerSeries.coeff_X_pow_mul', Nat.le_of_not_lt hm,
      PowerSeries.coeff_iterate_derivative, ← Nat.add_descFactorial_eq_ascFactorial]; ring

/-- Every linear-rate generator `L` has vanishing second forward difference along diagonals. -/
theorem secondDiff_eq_zero_of_isLinearRateGenerator {L : ℕ → ℕ → ℝ}
    (hL : IsLinearRateGenerator L) (r k m : ℕ) :
    L (m + 2 + r) (m + 2 + k) - 2 * L (m + 1 + r) (m + 1 + k) + L (m + r) (m + k) = 0 := by
  obtain ⟨A, B, hAB⟩ := (isLinearRateGenerator_iff L).mp hL
  have hmat := (isLinearRateMatrix_iff A B L).mp hAB; rw [hmat, hmat, hmat]
  rcases lt_trichotomy (r + 1) k with hlt | heq | hgt
  · simp only [linearRateOp_of_lt A B (by omega : m + 2 + r + 1 < m + 2 + k),
      linearRateOp_of_lt A B (by omega : m + 1 + r + 1 < m + 1 + k),
      linearRateOp_of_lt A B (by omega : m + r + 1 < m + k)]; ring
  · rw [show m + 2 + k = m + 2 + r + 1 by omega, show m + 1 + k = m + 1 + r + 1 by omega,
      show m + k = m + r + 1 by omega, linearRateOp_pred, linearRateOp_pred, linearRateOp_pred]
    push_cast; ring
  · have h1 (a : ℕ) : a + r + 1 - (a + k) = r + 1 - k := by omega
    have h0 (a : ℕ) : a + r - (a + k) = r - k := by omega
    rw [linearRateOp_of_le A B (by omega : m + 2 + k ≤ m + 2 + r),
      linearRateOp_of_le A B (by omega : m + 1 + k ≤ m + 1 + r),
      linearRateOp_of_le A B (by omega : m + k ≤ m + r), h1 (m + 2), h1 (m + 1), h1 m,
      h0 (m + 2), h0 (m + 1), h0 m]; push_cast; ring

/-- Any generator `L` matching a degree `≥ 2` polynomial along `m ↦ L (m + r) (m + k)` is not
linear-rate. -/
theorem not_isLinearRateGenerator_of_eq_poly {L : ℕ → ℕ → ℝ} {r k m₀ : ℕ}
    {P : Polynomial ℝ} (hdeg : 2 ≤ P.natDegree)
    (hL : ∀ m : ℕ, m₀ ≤ m → L (m + r) (m + k) = P.eval (m : ℝ)) :
    ¬ IsLinearRateGenerator L := by
  intro hgen
  let a := P.eval ((m₀ + 1 : ℕ) : ℝ) - P.eval (m₀ : ℝ)
  let b := P.eval (m₀ : ℝ) - a * (m₀ : ℝ)
  let Q := P - (Polynomial.C a * Polynomial.X + Polynomial.C b)
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_eq_left_of_natDegree_lt <|
    ((Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))).trans_lt hdeg
  have hQne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQdeg; omega
  have haff : ∀ d : ℕ, P.eval ((m₀ + d : ℕ) : ℝ) = a * ((m₀ + d : ℕ) : ℝ) + b := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | d
      · simp [b]
      · simp [a, b]; ring
      · have hsd := secondDiff_eq_zero_of_isLinearRateGenerator hgen r k (m₀ + d)
        rw [hL (m₀ + d + 2) (by omega), hL (m₀ + d + 1) (by omega),
          hL (m₀ + d) (by omega)] at hsd
        have h1 := ih (d + 1) (by omega); have h0 := ih d (by omega)
        push_cast at hsd h1 h0 ⊢; ring_nf at hsd h1 h0 ⊢; linarith
  have hcard : P.natDegree + 1 ≤ Q.roots.toFinset.card := by
    rw [← Finset.card_range (P.natDegree + 1), ← Finset.card_image_of_injective _
      (fun x y h ↦ by have := Nat.cast_inj.mp h; omega :
        Function.Injective fun j : ℕ ↦ ((m₀ + j : ℕ) : ℝ))]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, haff j, sub_self]
  have hle := (Multiset.toFinset_card_le Q.roots).trans Q.card_roots'; omega

private lemma prod_add_sub_eq_descFactorial (m k : ℕ) :
    (∏ i ∈ Finset.range k, ((m : ℝ) + ((k - i : ℕ) : ℝ))) =
      (((m + k).descFactorial k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ', Finset.prod_congr rfl fun i _ ↦ by
        rw [show k + 1 - (i + 1) = k - i by omega], ih,
      show m + (k + 1) = (m + k) + 1 by omega, Nat.succ_descFactorial_succ]; push_cast; ring

/-- Explicit `∂_z^k G` falling-factorial converse (`k ≥ 2`): `L (m + r) (m + k) = c * (m+k)_{(k)}`
with `c ≠ 0` and `k ≥ 2` rules out `IsLinearRateGenerator L`. -/
theorem not_isLinearRateGenerator_of_descFactorial {L : ℕ → ℕ → ℝ} {c : ℝ} {r k : ℕ}
    (hk : 2 ≤ k) (hc : c ≠ 0)
    (hL : ∀ m : ℕ, L (m + r) (m + k) = c * (((m + k).descFactorial k : ℕ) : ℝ)) :
    ¬ IsLinearRateGenerator L := by
  let P : Polynomial ℝ :=
    Polynomial.C c * ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C ((k - i : ℕ) : ℝ))
  have hPdeg : P.natDegree = k := by
    rw [show P = _ from rfl, Polynomial.natDegree_C_mul hc,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
    simp_rw [Polynomial.natDegree_X_add_C]; simp
  refine not_isLinearRateGenerator_of_eq_poly (r := r) (k := k) (m₀ := 0) (P := P) (by omega)
    fun m _ ↦ ?_
  rw [hL m]; simp [P, Polynomial.eval_prod, prod_add_sub_eq_descFactorial]

end FallingFactorialConverse

/-! ### 3. Characteristic Flow and Composition-Multiplier Theorem -/

section CharacteristicAndMultiplier

/-- Immigration multiplier `K_t(z) = exp(∫₀ᵗ B(Φ_u(z)) du)` along characteristic flow `Φ`. -/
noncomputable def charMultiplier (B : Polynomial ℝ) (Φ : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..t, B.eval (Φ u z))

/-- Definitional expansion of `charMultiplier`. -/
theorem charMultiplier_def (B : Polynomial ℝ) (Φ : ℝ → ℝ → ℝ) (t z : ℝ) :
    charMultiplier B Φ t z = Real.exp (∫ u in (0 : ℝ)..t, B.eval (Φ u z)) := (rfl)

/-- Initial condition `K_0(z) = 1` for `charMultiplier`. -/
@[simp, grind =] theorem charMultiplier_zero (B : Polynomial ℝ) (Φ : ℝ → ℝ → ℝ) (z : ℝ) :
    charMultiplier B Φ 0 z = 1 := by simp [charMultiplier_def]

/-- Composition-multiplier solution ansatz `G(z, t) = K_t(z) * G_0(Φ_t(z))`. -/
def cmSolution (Φ K : ℝ → ℝ → ℝ) (G₀ : ℝ → ℝ) (t z : ℝ) : ℝ := K t z * G₀ (Φ t z)

/-- Definitional expansion of `cmSolution`. -/
theorem cmSolution_def (Φ K : ℝ → ℝ → ℝ) (G₀ : ℝ → ℝ) (t z : ℝ) :
    cmSolution Φ K G₀ t z = K t z * G₀ (Φ t z) := (rfl)

/-- At `t = 0`, if `Φ 0 z = z` and `K 0 z = 1`, `cmSolution` recovers `G₀ z`. -/
@[simp, grind =] theorem cmSolution_zero {Φ K : ℝ → ℝ → ℝ} (G₀ : ℝ → ℝ) {z : ℝ}
    (hΦ : Φ 0 z = z) (hK : K 0 z = 1) : cmSolution Φ K G₀ 0 z = G₀ z := by
  simp [cmSolution_def, hΦ, hK]

private lemma polynomial_continuous_eval (P : Polynomial ℝ) : Continuous (fun y ↦ P.eval y) := by
  simpa [Polynomial.aeval_def] using (P.contDiff_aeval (𝕜 := ℝ) 1).continuous

/-- Forward uniqueness on `[a, b]` for solutions of `u'(t) = A(u(t))`. -/
theorem polynomial_ode_eqOn_Icc_right (A : Polynomial ℝ) {a b : ℝ} {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (A.eval (f t)) (Ici t) t)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (A.eval (g t)) (Ici t) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact fun t ht ↦ by rw [le_antisymm (ht.2.trans hba) ht.1, ha]
  · obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn hf_cont).union
      (isCompact_Icc.image_of_continuousOn hg_cont)).isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : ℝ) R).exists_isMaxOn
      ⟨f a, hR (Or.inl ⟨a, left_mem_Icc.mpr hab.le, rfl⟩)⟩
      (polynomial_continuous_eval A.derivative).continuousOn.norm
    have hLip : LipschitzOnWith ‖A.derivative.eval x₀‖₊ A.eval (Metric.closedBall (0 : ℝ) R) :=
      (convex_closedBall (0 : ℝ) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ ↦ (A.hasDerivAt x).hasDerivWithinAt) fun _ hx ↦ hx₀ hx
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip) hf_cont hf'
      (fun t ht ↦ hR (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)) hg_cont hg'
      (fun t ht ↦ hR (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)) ha

/-- Characteristic semigroup law `Φ (u + h) z = Φ u (Φ h z)` on `[0, t]`. -/
theorem charFlow_add_eq (A : Polynomial ℝ) {Φ : ℝ → ℝ → ℝ} {t h z : ℝ}
    (hh : 0 ≤ h) (h0w : Φ 0 (Φ h z) = Φ h z)
    (hcz : ContinuousOn (fun s ↦ Φ s z) (Icc 0 (t + h)))
    (hdz : ∀ s ∈ Ico 0 (t + h), HasDerivWithinAt (fun τ ↦ Φ τ z) (A.eval (Φ s z)) (Ici s) s)
    (hcw : ContinuousOn (fun s ↦ Φ s (Φ h z)) (Icc 0 t)) (hdw : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun τ ↦ Φ τ (Φ h z)) (A.eval (Φ s (Φ h z))) (Ici s) s) :
    ∀ u ∈ Icc 0 t, Φ (u + h) z = Φ u (Φ h z) := by
  refine polynomial_ode_eqOn_Icc_right A
    (hcz.comp (continuous_id.add continuous_const).continuousOn
      fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun u hu ↦ ?_) hcw hdw (by simp [h0w])
  exact ((hdz (u + h) ⟨by linarith [hu.1], by linarith [hu.2]⟩).comp u
    ((hasDerivWithinAt_id u (Ici u)).add_const h)
    fun _ hr ↦ add_le_add hr (le_refl h)).congr_deriv (mul_one _)

private lemma charFlow_continuousOn_Icc {A : Polynomial ℝ} {Φ : ℝ → ℝ → ℝ} {T s w : ℝ}
    (hs : s ∈ Ico 0 T)
    (hΦd : ∀ τ ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ Φ r w) (A.eval (Φ τ w)) (Ici 0) τ) :
    ContinuousOn (fun r ↦ Φ r w) (Icc 0 s) :=
  fun r hr ↦ (hΦd r ⟨hr.1, hr.2.trans_lt hs.2⟩).continuousWithinAt.mono fun _ hx ↦ hx.1

private lemma eventually_charFlow_add_eq {A : Polynomial ℝ} {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} {Φ : ℝ → ℝ → ℝ} {t z : ℝ} (ht : t ∈ Ico 0 T) (hz : z ∈ U)
    (hΦ0 : ∀ w ∈ U, Φ 0 w = w) (hΦd : ∀ w ∈ U, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ Φ τ w) (A.eval (Φ s w)) (Ici 0) s) :
    ∃ ε > 0, t + ε ≤ T ∧ ∀ h ∈ Ico 0 ε, Φ h z ∈ U ∧
      ∀ u ∈ Icc 0 t, Φ (u + h) z = Φ u (Φ h z) := by
  have hUev : ∀ᶠ h in 𝓝[Ici 0] 0, Φ h z ∈ U :=
    (hΦd z hz 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩).continuousWithinAt.tendsto
      (by simpa [hΦ0 z hz] using hU.mem_nhds hz)
  obtain ⟨ε, hε, hmem⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (hUev.and (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht.2))))
  refine ⟨ε, hε, by by_contra hgt; linarith [(hmem ⟨sub_nonneg.mpr ht.2.le, by linarith⟩).2],
    fun h hh ↦ ⟨(hmem hh).1, charFlow_add_eq A hh.1 (hΦ0 _ (hmem hh).1)
      (charFlow_continuousOn_Icc (s := t + h)
        ⟨by linarith [ht.1, hh.1], by linarith [(hmem hh).2]⟩ (hΦd z hz))
      (fun s hs ↦ (hΦd z hz s ⟨hs.1, by linarith [hs.2, (hmem hh).2]⟩).mono
        fun _ x ↦ hs.1.trans x)
      (charFlow_continuousOn_Icc ht (hΦd _ (hmem hh).1))
      (fun s hs ↦ (hΦd _ (hmem hh).1 s ⟨hs.1, hs.2.trans ht.2⟩).mono
        fun _ x ↦ hs.1.trans x)⟩⟩

private lemma hasDerivWithinAt_shift_zero {g f : ℝ → ℝ} {t v : ℝ} (ht : 0 ≤ t)
    (hg : HasDerivWithinAt g v (Ici 0) t)
    (heq : f =ᶠ[𝓝[Ici 0] 0] fun h ↦ g (t + h)) : HasDerivWithinAt f v (Ici 0) 0 := by
  have hg' : HasDerivWithinAt g v (Ici 0) (t + id 0) := by simpa using hg
  exact ((hg'.comp 0 ((hasDerivWithinAt_id 0 (Ici 0)).const_add t)
    fun _ (hr : 0 ≤ _) ↦ add_nonneg ht hr).congr_deriv (mul_one _)).congr_of_eventuallyEq
      heq (heq.eq_of_nhdsWithin (le_rfl : (0 : ℝ) ∈ Ici 0))

/-- Backward transport PDE `A(Φ_t(z)) = A(z) * ∂_z Φ_t(z)` from the characteristic flow law. -/
theorem charFlow_transport_pde {A : Polynomial ℝ} {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} {Φ : ℝ → ℝ → ℝ} {t z : ℝ} (ht : t ∈ Ico 0 T) (hz : z ∈ U)
    (hΦ0 : ∀ w ∈ U, Φ 0 w = w) (hΦd : ∀ w ∈ U, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ Φ τ w) (A.eval (Φ s w)) (Ici 0) s)
    (hdiff : DifferentiableAt ℝ (fun w ↦ Φ t w) z) :
    A.eval (Φ t z) = A.eval z * deriv (fun w ↦ Φ t w) z := by
  have hdz0 : HasDerivWithinAt (fun h ↦ Φ h z) (A.eval z) (Ici 0) 0 := by
    simpa [hΦ0 z hz] using hΦd z hz 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩
  obtain ⟨ε, hε, -, hflow⟩ := eventually_charFlow_add_eq hU ht hz hΦ0 hΦd
  have hl := hasDerivWithinAt_shift_zero ht.1 (hΦd z hz t ht)
    (by filter_upwards [Ico_mem_nhdsGE hε] with h hh
        exact ((hflow h hh).2 t ⟨ht.1, le_rfl⟩).symm)
  have hdiff' : DifferentiableAt ℝ (fun w ↦ Φ t w) (Φ 0 z) := (hΦ0 z hz).symm ▸ hdiff
  have hr := hdiff'.hasDerivAt.comp_hasDerivWithinAt 0 hdz0; rw [hΦ0 z hz] at hr
  linarith [(hl.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hr.derivWithin (uniqueDiffWithinAt_Ici 0))]

/-- Forward ODE `∂_t K_t(z) = B(Φ_t(z)) K_t(z)` for `charMultiplier`. -/
theorem hasDerivWithinAt_charMultiplier (B : Polynomial ℝ) {Φ : ℝ → ℝ → ℝ} {T t z : ℝ}
    (ht : t ∈ Ico 0 T) (hcont : ContinuousOn (fun u ↦ Φ u z) (Ico 0 T)) :
    HasDerivWithinAt (fun s ↦ charMultiplier B Φ s z)
      (B.eval (Φ t z) * charMultiplier B Φ t z) (Ici 0) t := by
  let b := (t + T) / 2; have htb : t < b := by dsimp [b]; linarith [ht.2]
  let g : ℝ → ℝ := fun u ↦ B.eval (Φ (projIcc 0 b (by linarith [ht.1]) u) z)
  have hg_cont : Continuous g := (polynomial_continuous_eval B).comp
    ((hcont.mono fun u (hu : u ∈ Icc 0 b) ↦ ⟨hu.1, hu.2.trans_lt (by dsimp [b]; linarith [ht.2])⟩)
      |>.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _)
  have heq : ∀ s ∈ Icc 0 b, Real.exp (∫ u in (0 : ℝ)..s, g u) = charMultiplier B Φ s z :=
    fun s hs ↦ congrArg Real.exp <| intervalIntegral.integral_congr fun u hu ↦ by
      simp [g, projIcc_of_mem (by linarith [ht.1] : 0 ≤ b)
        (uIcc_subset_Icc ⟨le_rfl, by linarith [ht.1]⟩ hs hu)]
  have hmem : Icc 0 b ∈ 𝓝[Ici 0] t := by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    exacts [mem_of_superset (Ico_mem_nhdsGE htb) Ico_subset_Icc_self,
      nhdsWithin_le_nhds (Icc_mem_nhds h htb)]
  have hres := ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.exp.hasDerivWithinAt
    (s := Ici 0)).congr_of_eventuallyEq (Eventually.mono hmem fun s hs ↦ (heq s hs).symm)
    (heq t ⟨ht.1, htb.le⟩).symm
  rw [heq t ⟨ht.1, htb.le⟩, show g t = B.eval (Φ t z) by
    simp [g, projIcc_of_mem (by linarith [ht.1] : 0 ≤ b) ⟨ht.1, htb.le⟩], mul_comm] at hres
  exact hres

/-- Any solution of `K' = B(Φ) * K` with `K 0 z = 1` equals `charMultiplier B Φ`. -/
theorem eq_charMultiplier_of_ode (B : Polynomial ℝ) {Φ K : ℝ → ℝ → ℝ} {t z : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn (fun u ↦ Φ u z) (Icc 0 t)) (hK0 : K 0 z = 1)
    (hKd : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s ↦ K s z) (B.eval (Φ u z) * K u z) (Icc 0 t) u) :
    K t z = charMultiplier B Φ t z := by
  simpa [charMultiplier_def, hK0, smul_eq_mul] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (convex_Icc (0 : ℝ) t).ordConnected
      ((polynomial_continuous_eval B).comp_continuousOn hcont) hKd ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩

/-- Cocycle property `K_{t+h}(z) = K_h(z) * K_t(Φ_h(z))` for `charMultiplier`. -/
theorem charMultiplier_add (B : Polynomial ℝ) {Φ : ℝ → ℝ → ℝ} {t h z : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hcz : ContinuousOn (fun u ↦ Φ u z) (Icc 0 (t + h)))
    (hflow : ∀ u ∈ Icc 0 t, Φ (u + h) z = Φ u (Φ h z)) :
    charMultiplier B Φ (t + h) z = charMultiplier B Φ h z * charMultiplier B Φ t (Φ h z) := by
  have hBc := (polynomial_continuous_eval B).comp_continuousOn hcz
  have hadd : (∫ u in (0 : ℝ)..h, B.eval (Φ u z)) + ∫ u in h..(t + h), B.eval (Φ u z) =
      ∫ u in (0 : ℝ)..(t + h), B.eval (Φ u z) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hBc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hh)
      ((hBc.mono (Icc_subset_Icc_left hh)).intervalIntegrable_of_Icc (by linarith))
  have hshift : (∫ u in h..(t + h), B.eval (Φ u z)) =
      ∫ u in (0 : ℝ)..t, B.eval (Φ u (Φ h z)) := by
    rw [show (∫ u in h..(t + h), B.eval (Φ u z)) = ∫ u in (0 + h)..(t + h), B.eval (Φ u z) by
        rw [zero_add], ← intervalIntegral.integral_comp_add_right (fun u ↦ B.eval (Φ u z)) h]
    exact intervalIntegral.integral_congr fun u hu ↦ by rw [uIcc_of_le ht] at hu; rw [hflow u hu]
  rw [charMultiplier_def, charMultiplier_def, charMultiplier_def, ← hadd, hshift, Real.exp_add]

private lemma differentiableAt_charMultiplier {U : Set ℝ} (hU : IsOpen U) {T : ℝ}
    {Φ : ℝ → ℝ → ℝ} (B : Polynomial ℝ) {t z : ℝ} (ht : t ∈ Ico 0 T) (hz : z ∈ U)
    (hΦc1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ico 0 T ×ˢ U)) :
    DifferentiableAt ℝ (fun w ↦ charMultiplier B Φ t w) z := by
  have hB : ContDiff ℝ 1 (fun y : ℝ ↦ B.eval y) := by
    simpa [Polynomial.aeval_def] using B.contDiff_aeval (𝕜 := ℝ) 1
  have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ B.eval (Φ p.2 p.1)) (U ×ˢ [[0, t]]) :=
    hB.comp_contDiffOn (hΦc1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ by
      simp only [uIcc_of_le ht.1, mem_prod] at hp ⊢; exact ⟨⟨hp.2.1, hp.2.2.trans_lt ht.2⟩, hp.1⟩)
  exact (((hcomp.parametric_intervalIntegral hU).differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds hz)).exp

/-- Backward transport PDE `∂_t K_t(z) = A(z) ∂_z K_t(z) + B(z) K_t(z)` for `charMultiplier`. -/
theorem charMultiplier_pde {A : Polynomial ℝ} (B : Polynomial ℝ) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} {Φ : ℝ → ℝ → ℝ} {t z : ℝ} (ht : t ∈ Ico 0 T) (hz : z ∈ U) (hΦ0 : ∀ w ∈ U, Φ 0 w = w)
    (hΦd : ∀ w ∈ U, ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ Φ τ w) (A.eval (Φ s w)) (Ici 0) s)
    (hΦc1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ico 0 T ×ˢ U)) :
    HasDerivWithinAt (fun s ↦ charMultiplier B Φ s z)
      (A.eval z * deriv (fun w ↦ charMultiplier B Φ t w) z +
        B.eval z * charMultiplier B Φ t z) (Ici 0) t := by
  have hdz0 : HasDerivWithinAt (fun h ↦ Φ h z) (A.eval z) (Ici 0) 0 := by
    simpa [hΦ0 z hz] using hΦd z hz 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩
  obtain ⟨ε, hε, hT_le, hflow⟩ := eventually_charFlow_add_eq hU ht hz hΦ0 hΦd
  have hKcont : ContinuousOn (fun s ↦ Φ s z) (Ico 0 T) :=
    fun s hs ↦ (hΦd z hz s hs).continuousWithinAt.mono fun _ hx ↦ hx.1
  have hKt := hasDerivWithinAt_charMultiplier B ht hKcont
  have hl := hasDerivWithinAt_shift_zero ht.1 hKt (by
    filter_upwards [Ico_mem_nhdsGE hε] with h hh
    exact (charMultiplier_add B ht.1 hh.1 (charFlow_continuousOn_Icc (s := t + h)
      ⟨by linarith [ht.1, hh.1], by linarith [hh.2, hT_le]⟩ (hΦd z hz)) (hflow h hh).2).symm)
  have hK0 : HasDerivWithinAt (fun h ↦ charMultiplier B Φ h z) (B.eval z) (Ici 0) 0 := by
    simpa [hΦ0 z hz] using hasDerivWithinAt_charMultiplier B ⟨le_rfl, ht.1.trans_lt ht.2⟩ hKcont
  have hK_diff' : DifferentiableAt ℝ (fun w ↦ charMultiplier B Φ t w) (Φ 0 z) :=
    (hΦ0 z hz).symm ▸ differentiableAt_charMultiplier hU B ht hz hΦc1
  have hr : HasDerivWithinAt (fun h ↦ charMultiplier B Φ h z * charMultiplier B Φ t (Φ h z))
      (B.eval z * charMultiplier B Φ t z +
        deriv (fun w ↦ charMultiplier B Φ t w) z * A.eval z) (Ici 0) 0 := by
    simpa [hΦ0 z hz] using hK0.fun_mul (hK_diff'.hasDerivAt.comp_hasDerivWithinAt 0 hdz0)
  have heq_d := (hl.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hr.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact hKt.congr_deriv (by linarith)

/-- **Composition-multiplier PDE verification (`thm:cm`)**: for any `C¹` characteristic flow `Φ`
for `A` on `Ico 0 T ×ˢ U`, `cmSolution Φ (charMultiplier B Φ) G₀` solves
`∂_t G = A(z) ∂_z G + B(z) G`. -/
theorem hasDerivWithinAt_cmSolution_pde {A : Polynomial ℝ} (B : Polynomial ℝ) {U : Set ℝ}
    (hU : IsOpen U) {T : ℝ} {Φ : ℝ → ℝ → ℝ} {G₀ : ℝ → ℝ} {t z : ℝ} (ht : t ∈ Ico 0 T)
    (hz : z ∈ U) (hΦ0 : ∀ w ∈ U, Φ 0 w = w) (hΦd : ∀ w ∈ U, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ Φ τ w) (A.eval (Φ s w)) (Ici 0) s)
    (hΦc1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ico 0 T ×ˢ U))
    (hG₀ : DifferentiableAt ℝ G₀ (Φ t z)) :
    HasDerivWithinAt (fun s ↦ cmSolution Φ (charMultiplier B Φ) G₀ s z)
      (A.eval z * deriv (fun w ↦ cmSolution Φ (charMultiplier B Φ) G₀ t w) z +
        B.eval z * cmSolution Φ (charMultiplier B Φ) G₀ t z) (Ici 0) t := by
  have hΦ_diff : DifferentiableAt ℝ (fun w ↦ Φ t w) z :=
    ((hΦc1.differentiableOn one_ne_zero).comp ((differentiableOn_const t).prodMk
      differentiableOn_id) fun _ hw ↦ ⟨ht, hw⟩).differentiableAt (hU.mem_nhds hz)
  have hGt := (charMultiplier_pde B hU ht hz hΦ0 hΦd hΦc1).fun_mul
    (hG₀.hasDerivAt.comp_hasDerivWithinAt t (hΦd z hz t ht))
  have hGz := (differentiableAt_charMultiplier hU B ht hz hΦc1).hasDerivAt.fun_mul
    (hG₀.hasDerivAt.comp z hΦ_diff.hasDerivAt)
  change HasDerivWithinAt (fun s ↦ cmSolution Φ (charMultiplier B Φ) G₀ s z) _ (Ici 0) t at hGt
  change HasDerivAt (fun w ↦ cmSolution Φ (charMultiplier B Φ) G₀ t w) _ z at hGz
  refine hGt.congr_deriv ?_; rw [hGz.deriv, charFlow_transport_pde hU ht hz hΦ0 hΦd hΦ_diff]
  simp only [cmSolution_def, Function.comp_apply]; ring

/-- **Composition-multiplier uniqueness (`thm:cm`)**: any jointly differentiable solution `H` of
`∂_t H = A(z) ∂_z H + B(z) H` along characteristic `γ` satisfies
`H t z = exp(∫₀ᵗ B(γ(u)) du) * H 0 (γ t)`. -/
theorem cmSolution_unique_of_pde {A : Polynomial ℝ} (B : Polynomial ℝ) {H : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {t z : ℝ} (ht : 0 ≤ t) (hγ0 : γ 0 = z)
    (hγd : ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (A.eval (γ s)) (Icc 0 t) s)
    (hHdiff : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry H) (t - s, γ s))
    (hHpde : ∀ s ∈ Icc 0 t, deriv (fun τ ↦ H τ (γ s)) (t - s) =
      A.eval (γ s) * deriv (fun w ↦ H (t - s) w) (γ s) + B.eval (γ s) * H (t - s) (γ s)) :
    H t z = Real.exp (∫ u in (0 : ℝ)..t, B.eval (γ u)) * H 0 (γ t) := by
  let P : ℝ → ℝ := fun s ↦ H (t - s) (γ s)
  have hcontB : ContinuousOn (fun u ↦ -B.eval (γ u)) (Icc 0 t) :=
    ((polynomial_continuous_eval B).comp_continuousOn fun s hs ↦
      (hγd s hs).continuousWithinAt).neg
  have hPd : ∀ s ∈ Icc 0 t, HasDerivWithinAt P ((-B.eval (γ s)) • P s) (Icc 0 t) s := by
    intro s hs; have hD := (hHdiff s hs).hasFDerivAt
    have hDf_t : fderiv ℝ (Function.uncurry H) (t - s, γ s) ((1 : ℝ), (0 : ℝ)) =
        deriv (fun τ ↦ H τ (γ s)) (t - s) := by
      simpa [Function.comp_def] using (hD.comp_hasDerivAt (t - s) (((hasDerivAt_id (t - s))
        |>.hasFDerivAt.prodMk (hasFDerivAt_const (γ s) (t - s))).hasDerivAt)).deriv.symm
    have hDf_z : fderiv ℝ (Function.uncurry H) (t - s, γ s) ((0 : ℝ), (1 : ℝ)) =
        deriv (fun w ↦ H (t - s) w) (γ s) := by
      simpa [Function.comp_def] using (hD.comp_hasDerivAt (γ s)
        (((hasFDerivAt_const (t - s) (γ s)).prodMk (hasDerivAt_id (γ s)).hasFDerivAt)
          |>.hasDerivAt)).deriv.symm
    have hcurve : HasDerivWithinAt (fun r ↦ (t - r, γ r)) (-1, A.eval (γ s)) (Icc 0 t) s :=
      ((hasDerivWithinAt_id s (Icc 0 t)).const_sub t).prodMk (hγd s hs)
    refine (hD.comp_hasDerivWithinAt s hcurve).congr_deriv ?_
    change fderiv ℝ (Function.uncurry H) (t - s, γ s) ((-1 : ℝ), A.eval (γ s)) =
      (-B.eval (γ s)) • P s
    rw [show ((-1 : ℝ), A.eval (γ s)) = (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        A.eval (γ s) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, hDf_t, hDf_z, hHpde s hs]; dsimp [P]; ring
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    (convex_Icc (0 : ℝ) t).ordConnected hcontB hPd ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simp only [P, sub_self, sub_zero, hγ0, smul_eq_mul, intervalIntegral.integral_neg] at hsol
  rw [hsol, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Unconditional local composition-multiplier representation (`thm:cm`)**: for any
`A B : Polynomial ℝ` and `z₀ : ℝ`, there exist `r, T > 0` and a local `C¹` characteristic flow `Φ`
and multiplier `K` solving the characteristic/multiplier ODEs, propagating differentiable `G₀`,
and uniquely representing any `C¹` PDE solution. -/
theorem exists_local_cmSolution_representation (A B : Polynomial ℝ) (z₀ : ℝ) :
    ∃ (r T : ℝ) (Φ K : ℝ → ℝ → ℝ), 0 < r ∧ 0 < T ∧
      ContDiffOn ℝ 1 (Function.uncurry Φ) (Ico 0 T ×ˢ Metric.ball z₀ r) ∧
      (∀ w ∈ Metric.ball z₀ r, Φ 0 w = w ∧ K 0 w = 1 ∧
        ∀ s ∈ Ico 0 T,
          HasDerivWithinAt (fun τ ↦ Φ τ w) (A.eval (Φ s w)) (Ici 0) s ∧
          HasDerivWithinAt (fun τ ↦ K τ w) (B.eval (Φ s w) * K s w) (Ici 0) s) ∧
      (∀ (G₀ : ℝ → ℝ) {t z : ℝ}, t ∈ Ico 0 T → z ∈ Metric.ball z₀ r →
        DifferentiableAt ℝ G₀ (Φ t z) →
        HasDerivWithinAt (fun s ↦ cmSolution Φ K G₀ s z)
          (A.eval z * deriv (fun w ↦ cmSolution Φ K G₀ t w) z +
            B.eval z * cmSolution Φ K G₀ t z) (Ici 0) t) ∧
      (∀ (H : ℝ → ℝ → ℝ) {t z : ℝ}, t ∈ Ico 0 T → z ∈ Metric.ball z₀ r →
        (∀ s ∈ Icc 0 t, DifferentiableAt ℝ (Function.uncurry H) (t - s, Φ s z)) →
        (∀ s ∈ Icc 0 t, deriv (fun τ ↦ H τ (Φ s z)) (t - s) =
          A.eval (Φ s z) * deriv (fun w ↦ H (t - s) w) (Φ s z) +
            B.eval (Φ s z) * H (t - s) (Φ s z)) →
        H t z = cmSolution Φ K (H 0) t z) := by
  obtain ⟨Φraw, hΦcd, hΦ0, -, hΦode⟩ := ODE.exists_contDiffAt_localFlow (n := (1 : ℕ∞))
    (fun z : ℝ ↦ A.eval z) (a := z₀)
    (by simpa [Polynomial.aeval_def] using (A.contDiff_aeval (𝕜 := ℝ) _).contDiffOn)
    Filter.univ_mem
  obtain ⟨S, hS_nhds, hS_cd⟩ := hΦcd.contDiffOn (m := 1) (by simp) (by simp)
  have hboth := Filter.inter_mem hS_nhds hΦode; rw [nhds_prod_eq] at hboth
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := Filter.mem_prod_iff.mp hboth
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨T, hT, hballT⟩ := Metric.mem_nhds_iff.mp hV₁
  let Φ : ℝ → ℝ → ℝ := fun t w ↦ Φraw w t; let K : ℝ → ℝ → ℝ := charMultiplier B Φ
  have hmem : ∀ w ∈ Metric.ball z₀ r, ∀ s ∈ Ico 0 T, (w, s) ∈ U₁ ×ˢ V₁ := fun w hw s hs ↦
    ⟨hball hw, hballT (by rw [Real.ball_eq_Ioo]; exact
      ⟨by linarith [hs.1, hT], by linarith [hs.2]⟩)⟩
  have hΦ_c1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ico 0 T ×ˢ Metric.ball z₀ r) :=
    hS_cd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p hp ↦ (hUV (hmem p.2 hp.2 p.1 hp.1)).1
  have hΦ_ode : ∀ w ∈ Metric.ball z₀ r, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ Φ τ w) (A.eval (Φ s w)) (Ici 0) s :=
    fun w hw s hs ↦ (hUV (hmem w hw s hs)).2.hasDerivWithinAt
  refine ⟨r, T, Φ, K, hr, hT, hΦ_c1,
    fun w hw ↦ ⟨hΦ0 w, charMultiplier_zero B Φ w, fun s hs ↦ ⟨hΦ_ode w hw s hs,
      hasDerivWithinAt_charMultiplier B hs fun τ hτ ↦
        (hΦ_ode w hw τ hτ).continuousWithinAt.mono fun _ hx ↦ hx.1⟩⟩,
    fun G₀ t z ht hz hG₀ ↦ hasDerivWithinAt_cmSolution_pde B Metric.isOpen_ball ht hz
      (fun w _ ↦ hΦ0 w) hΦ_ode hΦ_c1 hG₀, fun H t z ht hz hHdiff hHpde ↦ ?_⟩
  simpa [cmSolution_def, K, charMultiplier_def] using cmSolution_unique_of_pde B ht.1 (hΦ0 z)
    (fun s hs ↦ (hΦ_ode z hz s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono fun _ hx ↦ hx.1) hHdiff hHpde

end CharacteristicAndMultiplier

/-! ### 4. Formal Power Series Algebraic Recursion (`cor:algebraic_recursion`) -/

section AlgebraicRecursion

/-- `coeffRhsPhi A n` on the coefficients of `Φ : PowerSeries ℝ` equals `[z^n] A(Φ(z))`. -/
theorem coeffRhsPhi_eq_coeff_eval₂ (A : Polynomial ℝ) (Φ : PowerSeries ℝ) (n : ℕ) :
    coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k Φ) =
      PowerSeries.coeff n (A.eval₂ PowerSeries.C Φ) := by
  rw [coeffRhsPhi_def, Polynomial.eval₂_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [PowerSeries.coeff_C_mul, cauchyPowCoeff_eq_coeff_pow]

/-- `coeffRhsKappa B n` on the coefficients of `Φ, K` equals `[z^n](B(Φ(z)) * K(z))`. -/
theorem coeffRhsKappa_eq_coeff_eval₂_mul (B : Polynomial ℝ) (Φ K : PowerSeries ℝ) (n : ℕ) :
    coeffRhsKappa B n (fun k ↦ PowerSeries.coeff k Φ) (fun k ↦ PowerSeries.coeff k K) =
      PowerSeries.coeff n (B.eval₂ PowerSeries.C Φ * K) := by
  rw [coeffRhsKappa_def, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (B.eval₂ PowerSeries.C Φ) * PowerSeries.coeff j K) n,
    sum_range_flip (fun i j ↦ coeffRhsPhi B j (fun k ↦ PowerSeries.coeff k Φ) *
      PowerSeries.coeff i K) n]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeffRhsPhi_eq_coeff_eval₂]

/-- Matrix entry `compKernelMatrix φ κ n m` equals `[z^n](K(z) * Φ(z)^m)`. -/
theorem compKernelMatrix_eq_coeff_mul_pow (Φ K : PowerSeries ℝ) (n m : ℕ) :
    compKernelMatrix (fun k ↦ PowerSeries.coeff k Φ) (fun k ↦ PowerSeries.coeff k K) n m =
      PowerSeries.coeff n (K * Φ ^ m) := by
  rw [compKernelMatrix_def, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l ↦ PowerSeries.coeff j K * PowerSeries.coeff l (Φ ^ m)) n]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cauchyPowCoeff_eq_coeff_pow]

/-- Recovered vector `compKernelRecover` equals `[z^n](K(z) * ∑_{m ≤ M₀} π₀(m) Φ(z)^m)`. -/
theorem compKernelRecover_eq_coeff_mul_sum (Φ K : PowerSeries ℝ) (π₀ : ℕ → ℝ) (M₀ n : ℕ) :
    compKernelRecover (fun k ↦ PowerSeries.coeff k Φ) (fun k ↦ PowerSeries.coeff k K) π₀ M₀ n =
      PowerSeries.coeff n (K * ∑ m ∈ Finset.range (M₀ + 1), PowerSeries.C (π₀ m) * Φ ^ m) := by
  rw [compKernelRecover_def, Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [mul_left_comm, PowerSeries.coeff_C_mul, compKernelMatrix_eq_coeff_mul_pow,
      mul_comm (π₀ m)]

/-- Polynomial initial-distribution form of `compKernelRecover`. -/
theorem compKernelRecover_eq_coeff_mul_eval₂ (Φ K : PowerSeries ℝ) (π₀ : Polynomial ℝ)
    {M₀ : ℕ} (hM : π₀.natDegree ≤ M₀) (n : ℕ) :
    compKernelRecover (fun k ↦ PowerSeries.coeff k Φ) (fun k ↦ PowerSeries.coeff k K)
        π₀.coeff M₀ n = PowerSeries.coeff n (K * π₀.eval₂ PowerSeries.C Φ) := by
  rw [compKernelRecover_eq_coeff_mul_sum,
    Polynomial.eval₂_eq_sum_range' PowerSeries.C (Nat.lt_succ_of_le hM) Φ]

/-- Algebraic recursion (`cor:algebraic_recursion`, `Φ`-part). -/
theorem algebraic_recursion_phi_iff (A : Polynomial ℝ) (Φ : ℝ → PowerSeries ℝ) (t : ℝ) :
    (∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (Φ s))
      (coeffRhsPhi A n (fun k ↦ PowerSeries.coeff k (Φ t))) t) ↔
      ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (Φ s))
        (PowerSeries.coeff n (A.eval₂ PowerSeries.C (Φ t))) t := by
  simp only [coeffRhsPhi_eq_coeff_eval₂]

/-- Algebraic recursion (`cor:algebraic_recursion`, `K`-part). -/
theorem algebraic_recursion_kappa_iff (B : Polynomial ℝ) (Φ K : ℝ → PowerSeries ℝ) (t : ℝ) :
    (∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (K s))
      (coeffRhsKappa B n (fun k ↦ PowerSeries.coeff k (Φ t))
        (fun k ↦ PowerSeries.coeff k (K t))) t) ↔
      ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (K s))
        (PowerSeries.coeff n (B.eval₂ PowerSeries.C (Φ t) * K t)) t := by
  simp only [coeffRhsKappa_eq_coeff_eval₂_mul]

private lemma hasDerivAt_coeff_mul {F G : ℝ → PowerSeries ℝ} {F' G' : PowerSeries ℝ} {t : ℝ}
    (hF : ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (F s)) (PowerSeries.coeff n F') t)
    (hG : ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (G s)) (PowerSeries.coeff n G') t)
    (n : ℕ) : HasDerivAt (fun s ↦ PowerSeries.coeff n (F s * G s))
      (PowerSeries.coeff n (F' * G t + F t * G')) t := by
  simp_rw [PowerSeries.coeff_mul, map_add, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun ij _ ↦ (hF ij.1).mul (hG ij.2)

private lemma hasDerivAt_coeff_pow {Φ : ℝ → PowerSeries ℝ} {Φ' : PowerSeries ℝ} {t : ℝ}
    (hΦ : ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (Φ s)) (PowerSeries.coeff n Φ') t) :
    ∀ m n : ℕ, HasDerivAt (fun s ↦ PowerSeries.coeff n (Φ s ^ m))
      (PowerSeries.coeff n (PowerSeries.C (m : ℝ) * Φ t ^ (m - 1) * Φ')) t
  | 0, _ => by simp only [pow_zero, PowerSeries.coeff_one, CharP.cast_eq_zero, map_zero,
      zero_tsub, zero_mul]; exact hasDerivAt_const t _
  | m + 1, n => by
    simp_rw [pow_succ]; convert hasDerivAt_coeff_mul (hasDerivAt_coeff_pow hΦ m) hΦ n using 2
    rcases m with _ | m
    · simp
    · simp [Nat.cast_add, pow_succ]; ring

private lemma derivative_eval₂_powerSeries (f : Polynomial ℝ) (a : PowerSeries ℝ) :
    PowerSeries.derivative (f.eval₂ PowerSeries.C a) =
      f.derivative.eval₂ PowerSeries.C a * PowerSeries.derivative a := by
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp [Polynomial.eval₂_add, map_add, hp, hq, add_mul]
  | monomial m _ =>
    rcases m with _ | m
    · simp
    · simp [Polynomial.eval₂_monomial, map_mul, mul_assoc, mul_left_comm, mul_comm]

/-- Forward-ODE consistency on formal power series: backward PDE solutions `(Φ, K)` recover
solutions to the master-equation forward ODE via `compKernelRecover`. -/
theorem hasDerivAt_compKernelRecover_of_backwardPDE (A B π₀ : Polynomial ℝ)
    {Φ K : ℝ → PowerSeries ℝ} {t : ℝ} {M₀ : ℕ} (hM : π₀.natDegree ≤ M₀)
    (hΦ : ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (Φ s))
      (PowerSeries.coeff n (A.toPowerSeries * PowerSeries.derivative (Φ t))) t)
    (hK : ∀ n, HasDerivAt (fun s ↦ PowerSeries.coeff n (K s))
      (PowerSeries.coeff n (A.toPowerSeries * PowerSeries.derivative (K t) +
        B.toPowerSeries * K t)) t) (n : ℕ) :
    HasDerivAt (fun s ↦ compKernelRecover (fun k ↦ PowerSeries.coeff k (Φ s))
        (fun k ↦ PowerSeries.coeff k (K s)) π₀.coeff M₀ n)
      (linearRateAction A B (compKernelRecover (fun k ↦ PowerSeries.coeff k (Φ t))
        (fun k ↦ PowerSeries.coeff k (K t)) π₀.coeff M₀) n) t := by
  let P : PowerSeries ℝ := A.toPowerSeries * PowerSeries.derivative (Φ t)
  let Q : PowerSeries ℝ := A.toPowerSeries * PowerSeries.derivative (K t) + B.toPowerSeries * K t
  have heval : ∀ k, HasDerivAt (fun s ↦ PowerSeries.coeff k (π₀.eval₂ PowerSeries.C (Φ s)))
      (PowerSeries.coeff k (π₀.derivative.eval₂ PowerSeries.C (Φ t) * P)) t := fun k ↦ by
    simp_rw [Polynomial.eval₂_eq_sum_range' PowerSeries.C (Nat.lt_succ_of_le hM), map_sum,
      PowerSeries.coeff_C_mul]
    convert HasDerivAt.fun_sum fun m (_ : m ∈ Finset.range (M₀ + 1)) ↦
      (hasDerivAt_coeff_pow hΦ m k).const_mul (π₀.coeff m) using 2
    rcases Nat.eq_zero_or_pos M₀ with rfl | _
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hM)]; simp
    · have hlt : π₀.derivative.natDegree < M₀ := by
        have := Polynomial.natDegree_derivative_le π₀
        rcases eq_or_lt_of_le hM with _ | _ <;> omega
      rw [Finset.sum_range_succ' _ M₀, show π₀.coeff 0 * PowerSeries.coeff k
          (PowerSeries.C ((0 : ℕ) : ℝ) * Φ t ^ (0 - 1) * P) = 0 by simp, add_zero,
        Polynomial.eval₂_eq_sum_range' PowerSeries.C hlt (Φ t), Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [mul_assoc (PowerSeries.C (π₀.derivative.coeff m)), PowerSeries.coeff_C_mul,
          mul_assoc (PowerSeries.C ((m + 1 : ℕ) : ℝ)), PowerSeries.coeff_C_mul,
          Polynomial.coeff_derivative]; push_cast; ring
  have hG := hasDerivAt_coeff_mul hK heval n
  rw [← show (fun s ↦ compKernelRecover (fun k ↦ PowerSeries.coeff k (Φ s))
      (fun k ↦ PowerSeries.coeff k (K s)) π₀.coeff M₀ n) =
      fun s ↦ PowerSeries.coeff n (K s * π₀.eval₂ PowerSeries.C (Φ s)) from
      funext fun s ↦ compKernelRecover_eq_coeff_mul_eval₂ (Φ s) (K s) π₀ hM n,
    show Q * π₀.eval₂ PowerSeries.C (Φ t) + K t * (π₀.derivative.eval₂ PowerSeries.C (Φ t) * P) =
      A.toPowerSeries * PowerSeries.derivative (K t * π₀.eval₂ PowerSeries.C (Φ t)) +
        B.toPowerSeries * (K t * π₀.eval₂ PowerSeries.C (Φ t)) by
      rw [PowerSeries.derivative.leibniz, derivative_eval₂_powerSeries]; dsimp [P, Q]; ring,
    coeff_linearRatePDE_powerSeries] at hG
  convert hG using 2; ext k; exact compKernelRecover_eq_coeff_mul_eval₂ (Φ t) (K t) π₀ hM k

end AlgebraicRecursion

end Papers.arxiv_2605_17186

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2606_19405.Model
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Distribution and Scalar Eigenvalue Equation

This module formalizes Section 2.3 (`prop:stationary-random`,
`eq:stationary_distribution_ode_random`, and `eq:rnd-eigen-main`) of `arXiv:2606.19405v1`
under standard Lean axioms:
- the coupled linear ODE system for expected type counts `n_{i,k}(t)`
  (`eq:stationary_distribution_ode_random`);
- the product-form equilibrium distribution `π_{i,k}` and degree-conditional frequencies `π_{i|k}`
  (`prop:stationary-random`);
- the scalar eigenvalue equation `1 = eigenCharFun W θ r` (`eq:rnd-eigen-main`), its equivalence
  with exponentially growing solutions `n_{i,k}(t) = e^{rt} π_{i,k}`, and existence and uniqueness
  of the positive Malthusian growth rate `r > 0` in the supercritical regime.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

/-- The coupled linear ODE system governing the expected number `n i k t` of infectious
individuals of type `(i, k)` (`0 ≤ i ≤ k ≤ W.maxDeg`) at time `t`
(`eq:stationary_distribution_ode_random`). -/
def IsExpectedCountODE (W : DegreeDist) (θ : BranchingParams) (n : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ k ≤ W.maxDeg, ∀ t : ℝ,
    HasDerivAt (n 0 k)
      (-θ.exitRate k 0 * n 0 k t +
        W.w k * θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
          ∑ j ∈ Finset.range k', ((k' - j : ℕ) : ℝ) * n j k' t) t) ∧
  (∀ k ≤ W.maxDeg, ∀ i, 1 ≤ i → i ≤ k → ∀ t : ℝ,
    HasDerivAt (n i k)
      (-θ.exitRate k i * n i k t + θ.infRate k (i - 1) * n (i - 1) k t) t)

theorem isExpectedCountODE_def (W : DegreeDist) (θ : BranchingParams) (n : ℕ → ℕ → ℝ → ℝ) :
    IsExpectedCountODE W θ n ↔
      (∀ k ≤ W.maxDeg, ∀ t : ℝ,
        HasDerivAt (n 0 k)
          (-θ.exitRate k 0 * n 0 k t +
            W.w k * θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
              ∑ j ∈ Finset.range k', ((k' - j : ℕ) : ℝ) * n j k' t) t) ∧
      (∀ k ≤ W.maxDeg, ∀ i, 1 ≤ i → i ≤ k → ∀ t : ℝ,
        HasDerivAt (n i k)
          (-θ.exitRate k i * n i k t + θ.infRate k (i - 1) * n (i - 1) k t) t) := by
  unfold IsExpectedCountODE; rfl

/-- Product factor `∏_{j=1}^i ((k - j + 1) β) / (γ + (k - j) β + r)` appearing in the
equilibrium distribution of degree class `k` (`prop:stationary-random`). -/
def prodFactor (θ : BranchingParams) (r : ℝ) (k i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 i, (((k - j + 1 : ℕ) : ℝ) * θ.β) / (θ.γ + ((k - j : ℕ) : ℝ) * θ.β + r)

theorem prodFactor_def (θ : BranchingParams) (r : ℝ) (k i : ℕ) :
    prodFactor θ r k i =
      ∏ j ∈ Finset.Icc 1 i,
        (((k - j + 1 : ℕ) : ℝ) * θ.β) / (θ.γ + ((k - j : ℕ) : ℝ) * θ.β + r) := by
  unfold prodFactor; rfl

@[simp]
theorem prodFactor_zero (θ : BranchingParams) (r : ℝ) (k : ℕ) : prodFactor θ r k 0 = 1 := by
  simp [prodFactor_def]

/-- One-step product recursion for `prodFactor` at `1 ≤ i ≤ k` (`prop:stationary-random`). -/
theorem prodFactor_step (θ : BranchingParams) (r : ℝ) (k i : ℕ) (hi : 1 ≤ i) :
    prodFactor θ r k i =
      (((k - i + 1 : ℕ) : ℝ) * θ.β / (θ.γ + ((k - i : ℕ) : ℝ) * θ.β + r)) *
        prodFactor θ r k (i - 1) := by
  rw [prodFactor_def, prodFactor_def]
  have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : i ∉ Finset.Icc 1 (i - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotmem]

private theorem denom_pos_of_gt_neg_gamma (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (m : ℕ) :
    0 < θ.γ + (m : ℝ) * θ.β + r := by
  have hm : 0 ≤ (m : ℝ) * θ.β := mul_nonneg (Nat.cast_nonneg m) θ.β_nonneg
  linarith

private theorem denom_ne_zero_of_gt_neg_gamma (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r)
    (m : ℕ) : θ.γ + (m : ℝ) * θ.β + r ≠ 0 :=
  ne_of_gt (denom_pos_of_gt_neg_gamma θ hr m)

theorem prodFactor_nonneg (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k i : ℕ) :
    0 ≤ prodFactor θ r k i := by
  rw [prodFactor_def]
  refine Finset.prod_nonneg fun j _ => div_nonneg ?_ ?_
  · exact mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg
  · exact le_of_lt (denom_pos_of_gt_neg_gamma θ hr (k - j))

theorem prodFactor_pos (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (hβ : 0 < θ.β)
    (k i : ℕ) : 0 < prodFactor θ r k i := by
  rw [prodFactor_def]
  refine Finset.prod_pos fun j _ => div_pos ?_ ?_
  · have hpos : (0 : ℝ) < ((k - j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j + 1)
    exact mul_pos hpos hβ
  · exact denom_pos_of_gt_neg_gamma θ hr (k - j)

/-- Unnormalised stationary weights `π_{i,k} = (w_k / (γ + k β + r)) * prodFactor θ r k i` for
`i ≤ k` and `0` for `k < i` (`prop:stationary-random`). -/
def stationaryWeight (W : DegreeDist) (θ : BranchingParams) (r : ℝ) (i k : ℕ) : ℝ :=
  if i ≤ k then (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) * prodFactor θ r k i else 0

theorem stationaryWeight_def (W : DegreeDist) (θ : BranchingParams) (r : ℝ) (i k : ℕ) :
    stationaryWeight W θ r i k =
      if i ≤ k then (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) * prodFactor θ r k i else 0 := by
  unfold stationaryWeight; rfl

theorem stationaryWeight_of_le (W : DegreeDist) (θ : BranchingParams) (r : ℝ) {i k : ℕ}
    (hik : i ≤ k) :
    stationaryWeight W θ r i k = (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) * prodFactor θ r k i := by
  simp [stationaryWeight_def, hik]

theorem stationaryWeight_of_gt (W : DegreeDist) (θ : BranchingParams) (r : ℝ) {i k : ℕ}
    (hik : k < i) :
    stationaryWeight W θ r i k = 0 := by
  simp [stationaryWeight_def, not_le_of_gt hik]

@[simp]
theorem stationaryWeight_zero (W : DegreeDist) (θ : BranchingParams) (r : ℝ) (k : ℕ) :
    stationaryWeight W θ r 0 k = W.w k / (θ.γ + (k : ℝ) * θ.β + r) := by
  simp [stationaryWeight_of_le W θ r (Nat.zero_le k)]

/-- One-step recursion for `stationaryWeight` at `1 ≤ i ≤ k` (`prop:stationary-random`). -/
theorem stationaryWeight_step (W : DegreeDist) (θ : BranchingParams) (r : ℝ) {i k : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) :
    stationaryWeight W θ r i k =
      (((k - i + 1 : ℕ) : ℝ) * θ.β / (θ.γ + ((k - i : ℕ) : ℝ) * θ.β + r)) *
        stationaryWeight W θ r (i - 1) k := by
  rw [stationaryWeight_of_le W θ r hik, stationaryWeight_of_le W θ r (by omega : i - 1 ≤ k),
    prodFactor_step θ r k i hi]
  ring

/-- Degree-conditional stationary frequencies `π_{i|k} = π_{i,k} / ∑_{j=0}^k π_{j,k}`
(`prop:stationary-random`). -/
def condStationary (θ : BranchingParams) (r : ℝ) (k i : ℕ) : ℝ :=
  prodFactor θ r k i / ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j

theorem condStationary_def (θ : BranchingParams) (r : ℝ) (k i : ℕ) :
    condStationary θ r k i =
      prodFactor θ r k i / ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j := by
  unfold condStationary; rfl

/-- One-step recursion for `condStationary` at `1 ≤ i` (`prop:stationary-random`). -/
theorem condStationary_step (θ : BranchingParams) (r : ℝ) (k i : ℕ) (hi : 1 ≤ i) :
    condStationary θ r k i =
      (((k - i + 1 : ℕ) : ℝ) * θ.β / (θ.γ + ((k - i : ℕ) : ℝ) * θ.β + r)) *
        condStationary θ r k (i - 1) := by
  rw [condStationary_def, condStationary_def, prodFactor_step θ r k i hi]
  ring

theorem sum_prodFactor_pos (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k : ℕ) :
    0 < ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j := by
  rw [Finset.sum_range_succ']
  have h0 : prodFactor θ r k 0 = 1 := prodFactor_zero θ r k
  have hnonneg : 0 ≤ ∑ x ∈ Finset.range k, prodFactor θ r k (x + 1) :=
    Finset.sum_nonneg fun x _ => prodFactor_nonneg θ hr k (x + 1)
  linarith

theorem sum_condStationary (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), condStationary θ r k i = 1 := by
  simp_rw [condStationary_def]
  rw [← Finset.sum_div, div_self (ne_of_gt (sum_prodFactor_pos θ hr k))]

theorem condStationary_eq_stationaryWeight_div (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) {k i : ℕ} (hik : i ≤ k) (hw : W.w k ≠ 0) :
    condStationary θ r k i =
      stationaryWeight W θ r i k / ∑ j ∈ Finset.range (k + 1), stationaryWeight W θ r j k := by
  have hden : W.w k / (θ.γ + (k : ℝ) * θ.β + r) ≠ 0 :=
    div_ne_zero hw (denom_ne_zero_of_gt_neg_gamma θ hr k)
  have hsum :
      ∑ j ∈ Finset.range (k + 1), stationaryWeight W θ r j k =
        (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) * ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [stationaryWeight_of_le W θ r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [condStationary_def, stationaryWeight_of_le W θ r hik, hsum, mul_div_mul_left _ _ hden]

/-- Scalar eigenvalue characteristic function on the right-hand side of `eq:rnd-eigen-main`. -/
def eigenCharFun (W : DegreeDist) (θ : BranchingParams) (r : ℝ) : ℝ :=
  θ.β * ∑ k ∈ Finset.range (W.maxDeg + 1),
    (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) *
      ((k : ℝ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j)

theorem eigenCharFun_def (W : DegreeDist) (θ : BranchingParams) (r : ℝ) :
    eigenCharFun W θ r =
      θ.β * ∑ k ∈ Finset.range (W.maxDeg + 1),
        (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) *
          ((k : ℝ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j) := by
  unfold eigenCharFun; rfl

private theorem inner_sum_eq_sum_range (θ : BranchingParams) (r : ℝ) (k : ℕ) :
    (k : ℝ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j =
      ∑ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) * prodFactor θ r k j := by
  cases k with
  | zero => simp
  | succ k =>
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert hnotmem]
    simp

private theorem inner_sum_eq_sum_range_succ (θ : BranchingParams) (r : ℝ) (k : ℕ) :
    (k : ℝ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j =
      ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j := by
  rw [inner_sum_eq_sum_range, Finset.sum_range_succ]
  simp

theorem eigenCharFun_eq_sum_range (W : DegreeDist) (θ : BranchingParams) (r : ℝ) :
    eigenCharFun W θ r =
      θ.β * ∑ k ∈ Finset.range (W.maxDeg + 1),
        (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) *
          ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j := by
  rw [eigenCharFun_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum_eq_sum_range_succ]

/-- If `eigenCharFun W θ r = 1` with `r > -θ.γ`, then the exponential product ansatz
`n i k t = Real.exp (r * t) * stationaryWeight W θ r i k` solves the expected type-count ODE
system (`prop:stationary-random`). -/
theorem stationaryWeight_solves_ode (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) (heig : eigenCharFun W θ r = 1) :
    IsExpectedCountODE W θ (fun i k t => Real.exp (r * t) * stationaryWeight W θ r i k) := by
  have hexp : ∀ (c t : ℝ),
      HasDerivAt (fun s => Real.exp (r * s) * c) (r * Real.exp (r * t) * c) t := by
    intro c t
    have h1 : HasDerivAt (fun s => Real.exp (r * s) * c) (Real.exp (r * t) * (r * 1) * c) t :=
      ((hasDerivAt_id t).const_mul r).exp.mul_const c
    convert h1 using 1
    ring
  refine ⟨fun k _ t => ?_, fun k _ i hi hik t => ?_⟩
  · convert hexp (stationaryWeight W θ r 0 k) t using 1
    have hsum_eq :
        θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
            ∑ j ∈ Finset.range k',
              ((k' - j : ℕ) : ℝ) * (Real.exp (r * t) * stationaryWeight W θ r j k') =
          Real.exp (r * t) * eigenCharFun W θ r := by
      have hcomm :
          θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
              ∑ j ∈ Finset.range k',
                ((k' - j : ℕ) : ℝ) * (Real.exp (r * t) * stationaryWeight W θ r j k') =
            Real.exp (r * t) * (θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
              ∑ j ∈ Finset.range k', ((k' - j : ℕ) : ℝ) * stationaryWeight W θ r j k') := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm, eigenCharFun_def]
      congr 2
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [inner_sum_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [stationaryWeight_of_le W θ r (le_of_lt (Finset.mem_range.mp hj))]
      ring
    have hlin :
        -θ.exitRate k 0 * (Real.exp (r * t) * stationaryWeight W θ r 0 k) +
          W.w k * (θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
            ∑ j ∈ Finset.range k',
              ((k' - j : ℕ) : ℝ) * (Real.exp (r * t) * stationaryWeight W θ r j k')) =
        r * Real.exp (r * t) * stationaryWeight W θ r 0 k := by
      rw [hsum_eq, heig, stationaryWeight_zero, BranchingParams.exitRate_def,
        BranchingParams.infRate_zero]
      have hd : θ.γ + (k : ℝ) * θ.β + r ≠ 0 := denom_ne_zero_of_gt_neg_gamma θ hr k
      have hcancel :
          (θ.γ + (k : ℝ) * θ.β + r) * (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) = W.w k :=
        mul_div_cancel₀ _ hd
      calc
        -(θ.γ + (k : ℝ) * θ.β) * (Real.exp (r * t) * (W.w k / (θ.γ + (k : ℝ) * θ.β + r))) +
            W.w k * (Real.exp (r * t) * 1)
          = Real.exp (r * t) *
              (-(θ.γ + (k : ℝ) * θ.β) * (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) + W.w k) := by ring
        _ = Real.exp (r * t) *
              (-(θ.γ + (k : ℝ) * θ.β) * (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) +
                (θ.γ + (k : ℝ) * θ.β + r) * (W.w k / (θ.γ + (k : ℝ) * θ.β + r))) := by
              rw [hcancel]
        _ = r * Real.exp (r * t) * (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) := by ring
    linarith [show W.w k * θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
        ∑ j ∈ Finset.range k',
          ((k' - j : ℕ) : ℝ) * (Real.exp (r * t) * stationaryWeight W θ r j k') =
      W.w k * (θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
        ∑ j ∈ Finset.range k',
          ((k' - j : ℕ) : ℝ) * (Real.exp (r * t) * stationaryWeight W θ r j k')) by ring]
  · convert hexp (stationaryWeight W θ r i k) t using 1
    dsimp only
    rw [stationaryWeight_step W θ r hi hik, BranchingParams.exitRate_def,
      BranchingParams.infRate_def, BranchingParams.infRate_def]
    have hsub : k - (i - 1) = k - i + 1 := by omega
    rw [hsub]
    have hd : θ.γ + ((k - i : ℕ) : ℝ) * θ.β + r ≠ 0 :=
      denom_ne_zero_of_gt_neg_gamma θ hr (k - i)
    set w := stationaryWeight W θ r (i - 1) k
    set num := ((k - i + 1 : ℕ) : ℝ) * θ.β
    set den := θ.γ + ((k - i : ℕ) : ℝ) * θ.β + r
    have hcancel : den * (num / den) = num := mul_div_cancel₀ num hd
    calc
      -(θ.γ + ((k - i : ℕ) : ℝ) * θ.β) * (Real.exp (r * t) * ((num / den) * w)) +
          num * (Real.exp (r * t) * w)
        = Real.exp (r * t) * w * (-(θ.γ + ((k - i : ℕ) : ℝ) * θ.β) * (num / den) + num) := by
            ring
      _ = Real.exp (r * t) * w *
            (-(θ.γ + ((k - i : ℕ) : ℝ) * θ.β) * (num / den) + den * (num / den)) := by
            rw [hcancel]
      _ = r * Real.exp (r * t) * ((num / den) * w) := by
            dsimp [den]; ring

/-- Any exponentially growing solution `n i k t = Real.exp (r * t) * π i k` with `r > -θ.γ`
obeys the product-form recursion `π i k = π 0 k * prodFactor θ r k i` (`prop:stationary-random`). -/
theorem ode_exp_ansatz_implies_prodFactor (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) {π : ℕ → ℕ → ℝ}
    (hode : IsExpectedCountODE W θ (fun i k t => Real.exp (r * t) * π i k))
    {k i : ℕ} (hk : k ≤ W.maxDeg) (hik : i ≤ k) :
    π i k = π 0 k * prodFactor θ r k i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hderiv1 :
        HasDerivAt (fun t => Real.exp (r * t) * π (i + 1) k) (r * π (i + 1) k) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul r).exp.mul_const (π (i + 1) k))
    have hderiv2 := hode.2 k hk (i + 1) hi1 hik 0
    simp only [mul_zero, Real.exp_zero, one_mul, Nat.add_sub_cancel] at hderiv2
    have heq : r * π (i + 1) k = -θ.exitRate k (i + 1) * π (i + 1) k + θ.infRate k i * π i k :=
      hderiv1.unique hderiv2
    rw [BranchingParams.exitRate_def, BranchingParams.infRate_def, BranchingParams.infRate_def]
      at heq
    have hd : θ.γ + ((k - (i + 1) : ℕ) : ℝ) * θ.β + r ≠ 0 :=
      denom_ne_zero_of_gt_neg_gamma θ hr (k - (i + 1))
    have hlin :
        π (i + 1) k * (θ.γ + ((k - (i + 1) : ℕ) : ℝ) * θ.β + r) =
          ((k - i : ℕ) : ℝ) * θ.β * π i k := by linarith
    have hstep :
        π (i + 1) k =
          (((k - (i + 1) + 1 : ℕ) : ℝ) * θ.β /
            (θ.γ + ((k - (i + 1) : ℕ) : ℝ) * θ.β + r)) * π i k := by
      have hsub : k - (i + 1) + 1 = k - i := by omega
      rw [hsub]
      exact ((eq_div_iff hd).mpr hlin).trans (mul_div_right_comm _ _ _)
    rw [hstep, ih (Nat.le_of_succ_le hik), prodFactor_step θ r k (i + 1) hi1, Nat.add_sub_cancel]
    ring

/-- Any non-trivial exponentially growing solution `n i k t = Real.exp (r * t) * π i k` with
`r > -θ.γ` forces `eigenCharFun W θ r = 1` (`prop:stationary-random`, `eq:rnd-eigen-main`). -/
theorem ode_exp_ansatz_implies_eigenCharFun (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) {π : ℕ → ℕ → ℝ}
    (hode : IsExpectedCountODE W θ (fun i k t => Real.exp (r * t) * π i k))
    (hnontriv : ∃ k ≤ W.maxDeg, ∃ i ≤ k, π i k ≠ 0) :
    eigenCharFun W θ r = 1 := by
  let S : ℝ :=
    θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
      ∑ j ∈ Finset.range k', ((k' - j : ℕ) : ℝ) * π j k'
  have h0 : ∀ k ≤ W.maxDeg, π 0 k = (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) * S := by
    intro k hk
    have hderiv1 : HasDerivAt (fun t => Real.exp (r * t) * π 0 k) (r * π 0 k) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul r).exp.mul_const (π 0 k))
    have hderiv2 := hode.1 k hk 0
    simp only [mul_zero, Real.exp_zero, one_mul] at hderiv2
    have heq : r * π 0 k = -θ.exitRate k 0 * π 0 k + W.w k * S := by
      have h := hderiv1.unique hderiv2
      dsimp [S]
      linarith
    rw [BranchingParams.exitRate_def, BranchingParams.infRate_zero] at heq
    have hd : θ.γ + (k : ℝ) * θ.β + r ≠ 0 := denom_ne_zero_of_gt_neg_gamma θ hr k
    have hlin : π 0 k * (θ.γ + (k : ℝ) * θ.β + r) = W.w k * S := by linarith
    exact ((eq_div_iff hd).mpr hlin).trans (mul_div_right_comm _ _ _)
  have hS_ne : S ≠ 0 := by
    intro hS
    rcases hnontriv with ⟨k, hk, i, hik, hne⟩
    apply hne
    rw [ode_exp_ansatz_implies_prodFactor W θ hr hode hk hik, h0 k hk, hS]
    simp
  have hS_eq : S = eigenCharFun W θ r * S := by
    dsimp [S]
    rw [eigenCharFun_def]
    have hcomm :
        (θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
            (W.w k' / (θ.γ + (k' : ℝ) * θ.β + r)) *
              ((k' : ℝ) + ∑ j ∈ Finset.Icc 1 (k' - 1),
                ((k' - j : ℕ) : ℝ) * prodFactor θ r k' j)) * S =
          θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
            (W.w k' / (θ.γ + (k' : ℝ) * θ.β + r)) *
              (((k' : ℝ) + ∑ j ∈ Finset.Icc 1 (k' - 1),
                ((k' - j : ℕ) : ℝ) * prodFactor θ r k' j) * S) := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k' _ => by ring
    rw [hcomm]
    congr 1
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hk'le : k' ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    rw [inner_sum_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ode_exp_ansatz_implies_prodFactor W θ hr hode hk'le (le_of_lt (Finset.mem_range.mp hj)),
      h0 k' hk'le]
    ring
  exact mul_right_cancel₀ hS_ne (by linarith)

private theorem continuousOn_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun r => ∑ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun r => ∑ i ∈ insert a s, f i r) = fun r => f a r + ∑ i ∈ s, f i r :=
      funext fun r => Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private theorem continuousOn_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun r => ∏ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun r => ∏ i ∈ insert a s, f i r) = fun r => f a r * ∏ i ∈ s, f i r :=
      funext fun r => Finset.prod_insert ha
    rw [hprod]
    exact h1.mul h2

/-- Continuity of `eigenCharFun W θ` on `Set.Ioi (-θ.γ)`. -/
theorem continuousOn_eigenCharFun (W : DegreeDist) (θ : BranchingParams) :
    ContinuousOn (eigenCharFun W θ) (Set.Ioi (-θ.γ)) := by
  have heq :
      eigenCharFun W θ = fun r =>
        θ.β * ∑ k ∈ Finset.range (W.maxDeg + 1),
          (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) *
            ((k : ℝ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j) :=
    funext fun r => eigenCharFun_def W θ r
  rw [heq]
  refine ContinuousOn.mul continuousOn_const (continuousOn_finset_sum fun k _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div continuousOn_const ?_ fun r hr =>
      denom_ne_zero_of_gt_neg_gamma θ hr k
    exact (continuous_const.add continuous_id).continuousOn
  · refine continuousOn_const.add (continuousOn_finset_sum fun j _ => ?_)
    refine ContinuousOn.mul continuousOn_const ?_
    have hp :
        (fun r => prodFactor θ r k j) =
          fun r =>
            ∏ m ∈ Finset.Icc 1 j,
              (((k - m + 1 : ℕ) : ℝ) * θ.β) / (θ.γ + ((k - m : ℕ) : ℝ) * θ.β + r) :=
      funext fun r => prodFactor_def θ r k j
    rw [hp]
    refine continuousOn_finset_prod fun m _ => ?_
    refine ContinuousOn.div continuousOn_const ?_ fun r hr =>
      denom_ne_zero_of_gt_neg_gamma θ hr (k - m)
    exact (continuous_const.add continuous_id).continuousOn

private theorem prodFactor_antiOn (θ : BranchingParams) (k j : ℕ) :
    AntitoneOn (fun r => prodFactor θ r k j) (Set.Ioi (-θ.γ)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  rw [prodFactor_def, prodFactor_def]
  refine Finset.prod_le_prod₀ (fun m _ => ?_) (fun m _ => ?_)
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg)
      (le_of_lt (denom_pos_of_gt_neg_gamma θ hr₂ (k - m)))
  · exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg)
      (denom_pos_of_gt_neg_gamma θ hr₁ (k - m)) (by linarith)

/-- Strict antitonicity of `eigenCharFun W θ` on `Set.Ioi (-θ.γ)` whenever `0 < θ.β` and at least
one positive contact degree has positive probability (`prop:stationary-random`). -/
theorem strictAntiOn_eigenCharFun (W : DegreeDist) (θ : BranchingParams) (hβ : 0 < θ.β)
    (hpos : ∃ k ∈ Finset.range (W.maxDeg + 1), 1 ≤ k ∧ 0 < W.w k) :
    StrictAntiOn (eigenCharFun W θ) (Set.Ioi (-θ.γ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [eigenCharFun_eq_sum_range, eigenCharFun_eq_sum_range]
  refine mul_lt_mul_of_pos_left ?_ hβ
  refine Finset.sum_lt_sum ?_ ?_
  · intro k _
    have hA_nonneg :
        0 ≤ ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r₂ k j :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (prodFactor_nonneg θ hr₂ k j)
    have hA_le :
        ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r₂ k j ≤
          ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r₁ k j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (prodFactor_antiOn θ k j hr₁ hr₂ (le_of_lt hlt))
          (Nat.cast_nonneg _)
    have hw_nonneg : 0 ≤ W.w k / (θ.γ + (k : ℝ) * θ.β + r₁) :=
      div_nonneg (W.w_nonneg k) (le_of_lt (denom_pos_of_gt_neg_gamma θ hr₁ k))
    have hw_le :
        W.w k / (θ.γ + (k : ℝ) * θ.β + r₂) ≤ W.w k / (θ.γ + (k : ℝ) * θ.β + r₁) :=
      div_le_div_of_nonneg_left (W.w_nonneg k) (denom_pos_of_gt_neg_gamma θ hr₁ k) (by linarith)
    exact mul_le_mul hw_le hA_le hA_nonneg hw_nonneg
  · rcases hpos with ⟨k₀, hk₀, hk₀_one, hw₀⟩
    refine ⟨k₀, hk₀, ?_⟩
    have hA_pos :
        0 < ∑ j ∈ Finset.range (k₀ + 1), ((k₀ - j : ℕ) : ℝ) * prodFactor θ r₂ k₀ j := by
      rw [Finset.sum_range_succ']
      have h0 : (0 : ℝ) < ((k₀ - 0 : ℕ) : ℝ) * prodFactor θ r₂ k₀ 0 := by
        simp only [Nat.sub_zero, prodFactor_zero, mul_one]
        exact_mod_cast (by omega : 0 < k₀)
      have hrest :
          0 ≤ ∑ x ∈ Finset.range k₀,
            ((k₀ - (x + 1) : ℕ) : ℝ) * prodFactor θ r₂ k₀ (x + 1) :=
        Finset.sum_nonneg fun x _ =>
          mul_nonneg (Nat.cast_nonneg _) (prodFactor_nonneg θ hr₂ k₀ (x + 1))
      linarith
    have hA_le :
        ∑ j ∈ Finset.range (k₀ + 1), ((k₀ - j : ℕ) : ℝ) * prodFactor θ r₂ k₀ j ≤
          ∑ j ∈ Finset.range (k₀ + 1), ((k₀ - j : ℕ) : ℝ) * prodFactor θ r₁ k₀ j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (prodFactor_antiOn θ k₀ j hr₁ hr₂ (le_of_lt hlt))
          (Nat.cast_nonneg _)
    have hw_lt :
        W.w k₀ / (θ.γ + (k₀ : ℝ) * θ.β + r₂) < W.w k₀ / (θ.γ + (k₀ : ℝ) * θ.β + r₁) :=
      div_lt_div_of_pos_left hw₀ (denom_pos_of_gt_neg_gamma θ hr₁ k₀) (by linarith)
    have hw₁_nonneg : 0 ≤ W.w k₀ / (θ.γ + (k₀ : ℝ) * θ.β + r₁) :=
      div_nonneg (le_of_lt hw₀) (le_of_lt (denom_pos_of_gt_neg_gamma θ hr₁ k₀))
    exact (mul_lt_mul_of_pos_right hw_lt hA_pos).trans_le
      (mul_le_mul_of_nonneg_left hA_le hw₁_nonneg)

private theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun r => ∑ i ∈ s, f i r) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Vanishing of `eigenCharFun W θ r` as `r → +∞`. -/
theorem tendsto_eigenCharFun_atTop (W : DegreeDist) (θ : BranchingParams) :
    Filter.Tendsto (eigenCharFun W θ) Filter.atTop (nhds 0) := by
  have heq :
      eigenCharFun W θ = fun r =>
        θ.β * ∑ k ∈ Finset.range (W.maxDeg + 1),
          (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) *
            ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j :=
    funext fun r => eigenCharFun_eq_sum_range W θ r
  rw [heq, ← mul_zero θ.β]
  refine Filter.Tendsto.const_mul θ.β (tendsto_sum_zero _ _ fun k _ => ?_)
  let C : ℝ := ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ 0 k j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (prodFactor_nonneg θ (by linarith [θ.γ_pos]) k j)
  have hupper : Filter.Tendsto (fun r : ℝ => (W.w k * C) / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have hr' : -θ.γ < r := by linarith [θ.γ_pos]
    refine mul_nonneg (div_nonneg (W.w_nonneg k) (le_of_lt (denom_pos_of_gt_neg_gamma θ hr' k))) ?_
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (prodFactor_nonneg θ hr' k j)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have h0 : -θ.γ < (0 : ℝ) := by linarith [θ.γ_pos]
    have hr' : -θ.γ < r := by linarith [θ.γ_pos]
    have hA_le :
        ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j ≤ C :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (prodFactor_antiOn θ k j h0 hr' (le_of_lt hr))
          (Nat.cast_nonneg _)
    have hw_le : W.w k / (θ.γ + (k : ℝ) * θ.β + r) ≤ W.w k / r :=
      div_le_div_of_nonneg_left (W.w_nonneg k) hr
        (by linarith [θ.γ_pos, mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg])
    have hA_nonneg :
        0 ≤ ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (prodFactor_nonneg θ hr' k j)
    calc
      (W.w k / (θ.γ + (k : ℝ) * θ.β + r)) *
          ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℝ) * prodFactor θ r k j
        ≤ (W.w k / r) * C :=
          mul_le_mul hw_le hA_le hA_nonneg (div_nonneg (W.w_nonneg k) (le_of_lt hr))
      _ = (W.w k * C) / r := by ring

/-- In the supercritical regime `1 < eigenCharFun W θ 0` with `0 < θ.β`, the scalar eigenvalue
equation `eigenCharFun W θ r = 1` admits a unique positive solution `r > 0`
(`prop:stationary-random`, `eq:rnd-eigen-main`). -/
theorem existsUnique_pos_eigenCharFun (W : DegreeDist) (θ : BranchingParams) (hβ : 0 < θ.β)
    (hsuper : 1 < eigenCharFun W θ 0) :
    ∃! r : ℝ, 0 < r ∧ eigenCharFun W θ r = 1 := by
  have hpos : ∃ k ∈ Finset.range (W.maxDeg + 1), 1 ≤ k ∧ 0 < W.w k := by
    by_contra hnone
    push Not at hnone
    have heig0 : eigenCharFun W θ 0 = 0 := by
      rw [eigenCharFun_def]
      have hsum0 :
          ∑ k ∈ Finset.range (W.maxDeg + 1),
            (W.w k / (θ.γ + (k : ℝ) * θ.β + 0)) *
              ((k : ℝ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ℝ) * prodFactor θ 0 k j) =
            0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hw0 : W.w k ≤ 0 := hnone k hk (Nat.one_le_iff_ne_zero.mpr hk0)
          have hweq : W.w k = 0 := le_antisymm hw0 (W.w_nonneg k)
          simp [hweq]
      rw [hsum0, mul_zero]
    linarith
  have hev : ∀ᶠ r in Filter.atTop, eigenCharFun W θ r < 1 :=
    (tendsto_eigenCharFun_atTop W θ).eventually (Iio_mem_nhds zero_lt_one)
  rcases Filter.eventually_atTop.mp hev with ⟨R₀, hR₀⟩
  let R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hR_lt : eigenCharFun W θ R < 1 := hR₀ R (le_max_right 1 R₀)
  have hsub : Set.Icc (0 : ℝ) R ⊆ Set.Ioi (-θ.γ) := by
    intro x hx
    simp only [Set.mem_Ioi]
    have : 0 ≤ x := hx.1
    linarith [θ.γ_pos]
  have hcont : ContinuousOn (eigenCharFun W θ) (Set.Icc (0 : ℝ) R) :=
    (continuousOn_eigenCharFun W θ).mono hsub
  rcases intermediate_value_Icc' (le_of_lt hR_pos) hcont ⟨le_of_lt hR_lt, le_of_lt hsuper⟩ with
    ⟨r, hr_mem, hr_eq⟩
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    intro h0
    rw [h0, hr_eq] at hsuper
    exact lt_irrefl _ hsuper
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ => ?_⟩
  have hanti := strictAntiOn_eigenCharFun W θ hβ hpos
  exact hanti.injOn (by simp only [Set.mem_Ioi]; linarith [θ.γ_pos])
    (by simp only [Set.mem_Ioi]; linarith [θ.γ_pos]) (hr'_eq.trans hr_eq.symm)
end Papers.arxiv_2606_19405

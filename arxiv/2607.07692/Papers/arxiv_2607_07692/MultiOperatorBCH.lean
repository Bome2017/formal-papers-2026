module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.UnitaryEstimates

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Truncated Baker--Campbell--Hausdorff Error Bounds for `N` Operators

This module formalizes Section 4 of `arXiv:2607.07692v1`, establishing a posteriori error bounds
for the truncated Baker--Campbell--Hausdorff series of an ordered product of `N` unitary
exponentials `exp(t A_N) ⋯ exp(t A_1)`.

## Main declarations

* `Papers.arxiv_2607_07692.expProd`: ordered product `exp(t A_N) ⋯ exp(t A_2) exp(t A_1)`.
* `Papers.arxiv_2607_07692.multiCExpr`, `Papers.arxiv_2607_07692.multiC`,
  `Papers.arxiv_2607_07692.multiCPrefix`: homogeneous Lie polynomials `C_{N, n}` from the
  generator recurrence and their evaluation.
* `Papers.arxiv_2607_07692.multiV`, `Papers.arxiv_2607_07692.multiGenM1`,
  `Papers.arxiv_2607_07692.multiGenM1_eq_sum_add_multiV`,
  `Papers.arxiv_2607_07692.norm_multiV_le`: left logarithmic derivative `M₁(t)`, its order-`m`
  Taylor decomposition, and the integral norm bound on the remainder `V_{N, m}(t)`.
* `Papers.arxiv_2607_07692.multiGenResidual`,
  `Papers.arxiv_2607_07692.expProd_sub_exp_curve_norm_le`,
  `Papers.arxiv_2607_07692.expProd_sub_exp_poly_norm_le`: general curve and polynomial
  comparison bounds for `‖expProd A t - exp (Z t)‖`.
* `Papers.arxiv_2607_07692.multiBchPhiExpr`, `Papers.arxiv_2607_07692.multiBchPhi`,
  `Papers.arxiv_2607_07692.multiBchTrunc`, `Papers.arxiv_2607_07692.multiBchTruncDeriv`,
  `Papers.arxiv_2607_07692.multiBchResidual`,
  `Papers.arxiv_2607_07692.multiBchResidual_eq_sum_Icc`: `N`-operator BCH homogeneous Lie
  polynomials, truncation `Z^{[m]}(t)`, derivative, and degree-`[m, (m-1)m - 2]` expansion.
* `Papers.arxiv_2607_07692.multi_bch_general_bound`,
  `Papers.arxiv_2607_07692.multi_bch_two_operators_integral_eq`,
  `Papers.arxiv_2607_07692.multi_bch_two_operators_bound`: Theorem 2 and `N = 2` specialization.

## Source correspondence

* `Papers.arxiv_2607_07692.multiC`, `Papers.arxiv_2607_07692.multiV`, and
  `Papers.arxiv_2607_07692.norm_multiV_le` formalize eqs. `\label{recur_C}`, `V_{k, m}(t)`, and
  `\label{norm_V_N}` (`BBCHZ.tex:625-646`).
* `Papers.arxiv_2607_07692.multiBchPhi`, `Papers.arxiv_2607_07692.multiBchTrunc`, and
  `multiBchResidual` formalize eqs. `\label{bch_series_g}`, and `\label{def_r_2}`
  (`BBCHZ.tex:602-614, 656-658`).
* `Papers.arxiv_2607_07692.multi_bch_general_bound`,
  `Papers.arxiv_2607_07692.multi_bch_two_operators_integral_eq`, and
  `Papers.arxiv_2607_07692.multi_bch_two_operators_bound` formalize Theorem 2 (`\label{th:Ng2}`,
  `BBCHZ.tex:661-672`) and the `N = 2` reduction (`BBCHZ.tex:676-685`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section OrderedExpProduct
variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]

/-- Ordered exponential product `exp (t • A_{N-1}) * ⋯ * exp (t • A_1) * exp (t • A_0)`,
corresponding to `exp(t A_N) ⋯ exp(t A_2) exp(t A_1)` with `0`-indexed `A : Fin N → 𝒜`. -/
noncomputable def expProd {N : ℕ} (A : Fin N → 𝒜) (t : ℝ) : 𝒜 :=
  match N with
  | 0 => 1
  | k + 1 => exp (t • A (Fin.last k)) * expProd (Fin.init A) t

@[simp] theorem expProd_zero_len (A : Fin 0 → 𝒜) (t : ℝ) : expProd A t = 1 := by rw [expProd]
@[simp] theorem expProd_succ {k : ℕ} (A : Fin (k + 1) → 𝒜) (t : ℝ) :
    expProd A t = exp (t • A (Fin.last k)) * expProd (Fin.init A) t := by rw [expProd]
@[simp] theorem expProd_at_zero {N : ℕ} (A : Fin N → 𝒜) : expProd A 0 = 1 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  induction N with | zero => simp | succ _ ih => simp [ih]
theorem expProd_one (A : Fin 1 → 𝒜) (t : ℝ) : expProd A t = exp (t • A 0) := by
  simp [expProd_succ, Fin.last]
theorem expProd_two (A : Fin 2 → 𝒜) (t : ℝ) : expProd A t = exp (t • A 1) * exp (t • A 0) := by
  rw [expProd_succ, expProd_one]; rfl
theorem expProd_three (A : Fin 3 → 𝒜) (t : ℝ) :
    expProd A t = exp (t • A 2) * (exp (t • A 1) * exp (t • A 0)) := by
  rw [expProd_succ, expProd_two]; rfl
end OrderedExpProduct

section GeneratorRecurrence
private def mapMultiLieGen {M N : ℕ} (f : Fin M → Fin N) : MultiLieExpr M → MultiLieExpr N
  | .gen i => .gen (f i)
  | .bracket e₁ e₂ => .bracket (mapMultiLieGen f e₁) (mapMultiLieGen f e₂)
private theorem deg_mapMultiLieGen {M N : ℕ} (f : Fin M → Fin N) (e : MultiLieExpr M) :
    (mapMultiLieGen f e).deg = e.deg := by induction e <;> simp [mapMultiLieGen, *]
private theorem eval_mapMultiLieGen {M N : ℕ} {𝒜 : Type*} [Ring 𝒜]
    (f : Fin M → Fin N) (A : Fin N → 𝒜) (e : MultiLieExpr M) :
    (mapMultiLieGen f e).eval A = e.eval (A ∘ f) := by induction e <;> simp [mapMultiLieGen, *]
private theorem list_range_map_sum {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with | zero => simp | succ _ ih => simp [List.range_succ, Finset.sum_range_succ, ih]
private theorem evalMultiLieList_flatMap {N : ℕ} {β 𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (l : List β) (g : β → List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) :
    evalMultiLieList (l.flatMap g) A = (l.map fun x => evalMultiLieList (g x) A).sum := by
  simp only [evalMultiLieList_def, List.map_flatMap]; rw [List.flatMap_def, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
private theorem evalMultiLieList_mem_skewAdjoint {N : ℕ} {𝒜 : Type*}
    [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜] [NormedAlgebra ℝ 𝒜] {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (L : List (ℚ × MultiLieExpr N)) :
    evalMultiLieList L A ∈ skewAdjoint 𝒜 := by
  rw [evalMultiLieList_def]; induction L with
  | nil => simp
  | cons _ _ ih => exact add_mem (smul_mem_skewAdjoint (MultiLieExpr.eval_mem_skewAdjoint hA _)) ih

/-- Syntactic representation of the homogeneous degree-`(n + 1)` Lie polynomial `C_{N, n}` from
recurrence `\label{recur_C}` (`BBCHZ.tex:625-631`). -/
def multiCExpr : {N : ℕ} → ℕ → List (ℚ × MultiLieExpr N)
  | 0, _ | 1, _ + 1 => []
  | 1, 0 => [(1, .gen 0)]
  | k + 2, 0 => (List.finRange (k + 2)).map fun i => (1, .gen i)
  | k + 2, n + 1 =>
    (List.range (n + 2)).flatMap fun j =>
      (multiCExpr (N := k + 1) (n + 1 - j)).map fun (c, e) =>
        (c / (j ! : ℚ),
          MultiLieExpr.adPowExpr j (.gen (Fin.last (k + 1))) (mapMultiLieGen Fin.castSucc e))

/-- Every Lie bracket tree in `multiCExpr (N := N) n` has homogeneous degree `n + 1`. -/
theorem multiCExpr_deg : ∀ {N : ℕ} (n : ℕ) (p : ℚ × MultiLieExpr N),
    p ∈ multiCExpr (N := N) n → p.2.deg = n + 1
  | 0, _, _, hp | 1, _ + 1, _, hp => by simp [multiCExpr] at hp
  | 1, 0, _, hp => by simp only [multiCExpr, List.mem_singleton] at hp; rcases hp with rfl; simp
  | k + 2, 0, _, hp => by
    simp only [multiCExpr, List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; simp
  | k + 2, n + 1, _, hp => by
    simp only [multiCExpr, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨j, _, ⟨c, e⟩, he, rfl⟩
    have hdeg := multiCExpr_deg (N := k + 1) (n + 1 - j) (c, e) he
    simp only [MultiLieExpr.deg_adPowExpr, MultiLieExpr.deg_gen, deg_mapMultiLieGen] at hdeg ⊢
    omega

section RingOps
variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]

/-- Operator recurrence `C_{N, n}(A_1, ..., A_N)` from `\label{recur_C}` (`BBCHZ.tex:625-631`). -/
noncomputable def multiC {N : ℕ} (A : Fin N → 𝒜) (n : ℕ) : 𝒜 :=
  match N with
  | 0 => 0
  | 1 => if n = 0 then A 0 else 0
  | k + 2 =>
    if n = 0 then ∑ i : Fin (k + 2), A i
    else ∑ j ∈ Finset.range (n + 1),
      (1 / (j ! : ℝ)) • adPow (A (Fin.last (k + 1))) j (multiC (Fin.init A) (n - j))

@[simp] theorem multiC_zero_len (A : Fin 0 → 𝒜) (n : ℕ) : multiC A n = 0 := by rw [multiC]
theorem multiC_one_len (A : Fin 1 → 𝒜) (n : ℕ) : multiC A n = if n = 0 then A 0 else 0 := by
  rw [multiC]
@[simp] theorem multiC_zero_deg {N : ℕ} (A : Fin N → 𝒜) : multiC A 0 = ∑ i : Fin N, A i := by
  match N with | 0 | 1 | _ + 2 => simp [multiC]
theorem multiC_succ_succ {k : ℕ} (A : Fin (k + 2) → 𝒜) (n : ℕ) :
    multiC A (n + 1) = ∑ j ∈ Finset.range (n + 2),
      (1 / (j ! : ℝ)) • adPow (A (Fin.last (k + 1))) j (multiC (Fin.init A) (n + 1 - j)) := by
  rw [multiC]; simp

private theorem list_sum_smul_adPow {N : ℕ} (X : 𝒜) (j : ℕ) (q : ℚ)
    (L : List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) :
    (L.map fun p => ((q * p.1 : ℚ) : ℝ) • adPow X j (p.2.eval A)).sum =
      (q : ℝ) • adPow X j (evalMultiLieList L A) := by
  rw [evalMultiLieList_def]; induction L with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, adPow_add_right, adPow_smul_right, smul_add]
    rw [ih, Rat.cast_mul, mul_smul]

/-- Prefix slice `C_{k, n}(A_1, ..., A_k)` for `k ≤ N`. -/
noncomputable def multiCPrefix {N : ℕ} (A : Fin N → 𝒜) (k : ℕ) (hk : k ≤ N) (n : ℕ) : 𝒜 :=
  multiC (fun i : Fin k => A ⟨i.1, by omega⟩) n

@[simp] theorem multiCPrefix_apply {N : ℕ} (A : Fin N → 𝒜) (k : ℕ) (hk : k ≤ N) (n : ℕ) :
    multiCPrefix A k hk n = multiC (fun i : Fin k => A ⟨i.1, by omega⟩) n := by rw [multiCPrefix]
theorem multiCPrefix_self {N : ℕ} (A : Fin N → 𝒜) (n : ℕ) :
    multiCPrefix A N le_rfl n = multiC A n := by rw [multiCPrefix]
end RingOps

/-- Evaluating the syntactic Lie polynomial `multiCExpr (N := N) n` yields `multiC A n`. -/
theorem evalMultiLieList_multiCExpr : ∀ {N : ℕ} {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A : Fin N → 𝒜) (n : ℕ), evalMultiLieList (multiCExpr (N := N) n) A = multiC A n
  | 0, _, _, _, _, _ => by simp [multiCExpr, evalMultiLieList_def]
  | 1, _, _, _, _, 0 | 1, _, _, _, _, _ + 1 => by
    simp [multiCExpr, evalMultiLieList_def, multiC_one_len]
  | k + 2, _, _, _, A, 0 => by
    simp [multiCExpr, evalMultiLieList_def, Function.comp_def, ← Fin.sum_univ_def]
  | k + 2, _, _, _, A, n + 1 => by
    rw [multiC_succ_succ, multiCExpr, evalMultiLieList_flatMap, list_range_map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmap : evalMultiLieList ((multiCExpr (N := k + 1) (n + 1 - j)).map fun (c, e) =>
          (c / (j ! : ℚ), MultiLieExpr.adPowExpr j (.gen (Fin.last (k + 1)))
            (mapMultiLieGen Fin.castSucc e))) A =
        (((1 / (j ! : ℚ)) : ℚ) : ℝ) • adPow (A (Fin.last (k + 1))) j
          (evalMultiLieList (multiCExpr (N := k + 1) (n + 1 - j)) (Fin.init A)) := by
      rw [← list_sum_smul_adPow, evalMultiLieList_def]
      simp only [List.map_map, Function.comp_def, MultiLieExpr.eval_adPowExpr,
        MultiLieExpr.eval_gen, eval_mapMultiLieGen, div_eq_inv_mul, mul_one]; rfl
    rw [hmap, evalMultiLieList_multiCExpr (Fin.init A) (n + 1 - j)]; simp [one_div]

/-- `multiC A n` is skew-adjoint whenever all `A i` are skew-adjoint. -/
theorem multiC_mem_skewAdjoint {N : ℕ} {𝒜 : Type*}
    [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜] [NormedAlgebra ℝ 𝒜] {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (n : ℕ) : multiC A n ∈ skewAdjoint 𝒜 := by
  rw [← evalMultiLieList_multiCExpr]; exact evalMultiLieList_mem_skewAdjoint hA _

section NormedOps
variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]

/-- Remainder operator `V_{N, m}(t)` in `M₁(t) = ∑_{n=0}^{m-1} t^n C_{N, n} + t^m V_{N, m}(t)`
(`BBCHZ.tex:634-637`). -/
noncomputable def multiV {N : ℕ} (A : Fin N → 𝒜) (m : ℕ) (t : ℝ) : 𝒜 :=
  match N with
  | 0 | 1 => 0
  | k + 2 =>
    ∑ n ∈ Finset.Icc 1 m,
        taylorAdRemainder n t (A (Fin.last (k + 1))) (multiC (Fin.init A) (m - n)) +
      exp (t • A (Fin.last (k + 1))) * multiV (Fin.init A) m t * exp (-(t • A (Fin.last (k + 1))))

@[simp] theorem multiV_zero_len (A : Fin 0 → 𝒜) (m : ℕ) (t : ℝ) :
    multiV A m t = 0 := by rw [multiV]
@[simp] theorem multiV_one_len (A : Fin 1 → 𝒜) (m : ℕ) (t : ℝ) :
    multiV A m t = 0 := by rw [multiV]
theorem multiV_succ_succ {k : ℕ} (A : Fin (k + 2) → 𝒜) (m : ℕ) (t : ℝ) :
    multiV A m t = ∑ n ∈ Finset.Icc 1 m,
        taylorAdRemainder n t (A (Fin.last (k + 1))) (multiC (Fin.init A) (m - n)) +
      exp (t • A (Fin.last (k + 1))) * multiV (Fin.init A) m t *
        exp (-(t • A (Fin.last (k + 1)))) := by rw [multiV]

/-- Exact ODE generator `M₁(t)` satisfying `d/dt expProd A t = multiGenM1 A t * expProd A t`
(`BBCHZ.tex:615-623`). -/
noncomputable def multiGenM1 {N : ℕ} (A : Fin N → 𝒜) (t : ℝ) : 𝒜 :=
  match N with
  | 0 => 0
  | k + 1 => A (Fin.last k) +
      exp (t • A (Fin.last k)) * multiGenM1 (Fin.init A) t * exp (-(t • A (Fin.last k)))

@[simp] theorem multiGenM1_zero_len (A : Fin 0 → 𝒜) (t : ℝ) : multiGenM1 A t = 0 := by
  rw [multiGenM1]
@[simp] theorem multiGenM1_succ {k : ℕ} (A : Fin (k + 1) → 𝒜) (t : ℝ) :
    multiGenM1 A t = A (Fin.last k) +
      exp (t • A (Fin.last k)) * multiGenM1 (Fin.init A) t * exp (-(t • A (Fin.last k))) := by
  rw [multiGenM1]
end NormedOps

private theorem conj_finset_sum {ι 𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (s : Finset ι) (u v : 𝒜) (c : ι → ℝ) (f : ι → 𝒜) :
    u * (∑ i ∈ s, c i • f i) * v = ∑ i ∈ s, c i • (u * f i * v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    simp [Finset.sum_insert ha, mul_add, add_mul, ih, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

section BanachOps
variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- `t ↦ multiGenM1 A t` is continuous on `ℝ`. -/
theorem continuous_multiGenM1 {N : ℕ} (A : Fin N → 𝒜) : Continuous (multiGenM1 A) := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  induction N with
  | zero => rw [funext (multiGenM1_zero_len A)]; exact continuous_const
  | succ k ih =>
    rw [funext (multiGenM1_succ A)]
    exact continuous_const.add (((by fun_prop : Continuous fun t : ℝ =>
      exp (t • A (Fin.last k))).mul (ih (Fin.init A))).mul (by fun_prop))

/-- `expProd A` satisfies the left linear ODE `F'(t) = multiGenM1 A t * F(t)`. -/
theorem hasDerivAt_expProd {N : ℕ} (A : Fin N → 𝒜) (t : ℝ) :
    HasDerivAt (expProd A) (multiGenM1 A t * expProd A t) t := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  induction N with
  | zero => rw [funext (expProd_zero_len A)]; simpa using hasDerivAt_const t (1 : 𝒜)
  | succ k ih =>
    rw [multiGenM1_succ, expProd_succ, funext (expProd_succ A)]
    refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A (Fin.last k)) t).mul
      (ih (Fin.init A))).congr_deriv ?_
    have hinv : exp (-(t • A (Fin.last k))) * exp (t • A (Fin.last k)) = 1 := by
      rw [← exp_add_of_commute (Commute.refl (t • A (Fin.last k))).neg_left,
        neg_add_cancel, exp_zero]
    simp only [add_mul, mul_assoc]; rw [← mul_assoc (exp (-(t • A (Fin.last k)))), hinv, one_mul]

/-- **Generator Taylor decomposition (`BBCHZ.tex:621-623`)**:
For `1 ≤ m`,
`multiGenM1 A t = ∑ n ∈ Finset.range m, t ^ n • multiC A n + t ^ m • multiV A m t`. -/
theorem multiGenM1_eq_sum_add_multiV {N : ℕ} (A : Fin N → 𝒜) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    multiGenM1 A t = ∑ n ∈ Finset.range m, t ^ n • multiC A n + t ^ m • multiV A m t := by
  induction N with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [multiGenM1_succ, Finset.sum_range_succ']; simp [multiC_one_len, Fin.last]
    | succ k =>
      let X := A (Fin.last (k + 1)); let A' := Fin.init A
      rw [multiGenM1_succ, ih A', mul_add, add_mul, conj_finset_sum]
      have hconj : ∀ p ∈ Finset.range m, t ^ p • (exp (t • X) * multiC A' p * exp (-(t • X))) =
          (∑ j ∈ Finset.range (m - p),
            t ^ (p + j) • ((1 / (j ! : ℝ)) • adPow X j (multiC A' p))) +
            t ^ m • taylorAdRemainder (m - p) t X (multiC A' p) := fun p hp => by
        have hp_lt := Finset.mem_range.mp hp
        rw [← neg_smul, exp_smul_mul_exp_neg_smul_eq (by omega : 1 ≤ m - p) t X (multiC A' p),
          smul_add, Finset.smul_sum, smul_smul, ← pow_add, Nat.add_sub_of_le hp_lt.le]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, pow_add, div_eq_mul_inv, one_div, mul_assoc]
      have hrem : (∑ p ∈ Finset.range m, taylorAdRemainder (m - p) t X (multiC A' p)) =
          ∑ n ∈ Finset.Icc 1 m, taylorAdRemainder n t X (multiC A' (m - n)) :=
        Finset.sum_bij (fun p _ => m - p)
          (fun _ hp => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hp; omega,
            by have := Finset.mem_range.mp hp; omega⟩)
          (fun _ hp₁ _ hp₂ _ => by
            have := Finset.mem_range.mp hp₁; have := Finset.mem_range.mp hp₂; omega)
          (fun n hn => ⟨m - n, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
            by have := Finset.mem_Icc.mp hn; omega⟩)
          (fun p hp => by rw [show m - (m - p) = p by have := Finset.mem_range.mp hp; omega])
      have hbij : (∑ p ∈ Finset.range m, ∑ j ∈ Finset.range (m - p),
            t ^ (p + j) • ((1 / (j ! : ℝ)) • adPow X j (multiC A' p))) =
          ∑ n ∈ Finset.range m, ∑ j ∈ Finset.range (n + 1),
            t ^ n • ((1 / (j ! : ℝ)) • adPow X j (multiC A' (n - j))) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        exact Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.2⟩)
          (fun _ hx => by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨_, rfl⟩; congr 1; omega)
          (fun ⟨n, j⟩ hy => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hy
            exact ⟨⟨n - j, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
              by simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega⟩)
          (fun _ _ => by simp)
      have hpoly : X + (∑ p ∈ Finset.range m, ∑ j ∈ Finset.range (m - p),
            t ^ (p + j) • ((1 / (j ! : ℝ)) • adPow X j (multiC A' p))) =
          ∑ n ∈ Finset.range m, t ^ n • multiC A n := by
        rw [hbij]; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        conv_lhs => rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [pow_zero, one_smul, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, adPow_zero, Nat.sub_zero,
          multiC_zero_deg, Fin.sum_univ_castSucc (n := k + 1)]
        rw [Finset.sum_congr rfl (fun n _ => by rw [← Finset.smul_sum, ← multiC_succ_succ])]
        have hA' : ∑ i : Fin (k + 1), A' i = ∑ i : Fin (k + 1), A i.castSucc := rfl
        have hX : X = A (Fin.last (k + 1)) := rfl
        rw [hA', ← hX]; abel
      rw [Finset.sum_congr rfl hconj, Finset.sum_add_distrib, ← Finset.smul_sum, hrem,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, multiV_succ_succ, smul_add,
        ← add_assoc (A (Fin.last (k + 1))), ← add_assoc (A (Fin.last (k + 1)))]
      have hpoly' : A (Fin.last (k + 1)) + ∑ p ∈ Finset.range m, ∑ j ∈ Finset.range (m - p),
          t ^ (p + j) • ((1 / (j ! : ℝ)) • adPow X j (multiC A' p)) =
          ∑ n ∈ Finset.range m, t ^ n • multiC A n := hpoly
      rw [hpoly']; abel

end BanachOps

private theorem integral_finset_sum_interval {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (a b : ℝ) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
      (∑ i ∈ s, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i _ hi ih =>
    rcases ih fun j hj => hf j (Finset.mem_insert_of_mem hj) with ⟨hsum, heq⟩
    have hfi := hf i (Finset.mem_insert_self i _)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hfi.add hsum, by rw [heq, ← intervalIntegral.integral_add hfi hsum]⟩

/-- Unpacks a sum over `(Finset.Icc 2 (d + 2)).attach` into `(Finset.Icc 2 (d + 1)).attach` plus
the top `k = d + 2` term. -/
theorem sum_attach_Icc_two_succ (d : ℕ) (f : (k : ℕ) → k ∈ Finset.Icc 2 (d + 2) → ℝ) :
    (∑ k ∈ (Finset.Icc 2 (d + 2)).attach, f k.1 k.2) =
      (∑ k ∈ (Finset.Icc 2 (d + 1)).attach,
        f k.1 (by have := Finset.mem_Icc.mp k.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) +
        f (d + 2) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 d, le_rfl⟩) := by
  let g : ℕ → ℝ := fun x => if hx : x ∈ Finset.Icc 2 (d + 2) then f x hx else 0
  have h1 : (∑ k ∈ (Finset.Icc 2 (d + 2)).attach, f k.1 k.2) =
      ∑ x ∈ Finset.Icc 2 (d + 2), g x :=
    (Finset.sum_congr rfl fun k _ => by
      simp only [g, k.2, ↓reduceDIte]).trans (Finset.sum_attach _ _)
  have h2 : (∑ k ∈ (Finset.Icc 2 (d + 1)).attach,
        f k.1 (by have := Finset.mem_Icc.mp k.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) =
      ∑ x ∈ Finset.Icc 2 (d + 1), g x :=
    (Finset.sum_congr rfl fun k _ => by
      have hk' : k.1 ∈ Finset.Icc 2 (d + 2) := by
        have := Finset.mem_Icc.mp k.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [g, hk', ↓reduceDIte]).trans (Finset.sum_attach _ _)
  rw [show f (d + 2) _ = g (d + 2) by simp [g], h1, h2, Finset.sum_Icc_succ_top (by omega)]

section UnitaryOps
variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
  [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

private theorem exp_conj_mem_skewAdjoint {x y : 𝒜}
    (hx : x ∈ skewAdjoint 𝒜) (hy : y ∈ skewAdjoint 𝒜) : exp x * y * exp (-x) ∈ skewAdjoint 𝒜 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hst : ∀ {z : 𝒜}, z ∈ skewAdjoint 𝒜 → star (exp z) = exp (-z) := fun {z} hz =>
    left_inv_eq_right_inv (Unitary.mem_iff.mp (exp_mem_unitary_of_skewAdjoint hz)).1
      (by rw [← exp_add_of_commute (Commute.refl z).neg_right, add_neg_cancel, exp_zero])
  rw [skewAdjoint.mem_iff]
  simp only [star_mul, hst hx, show star (exp (-x)) = exp x by simpa using hst (neg_mem hx),
    skewAdjoint.mem_iff.mp hy, mul_neg, neg_mul, mul_assoc]

/-- `multiGenM1 A t` is skew-adjoint whenever all `A i` are skew-adjoint. -/
theorem multiGenM1_mem_skewAdjoint {N : ℕ} {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (t : ℝ) : multiGenM1 A t ∈ skewAdjoint 𝒜 := by
  induction N with
  | zero => simp
  | succ _ ih =>
    rw [multiGenM1_succ]
    exact add_mem (hA _)
      (exp_conj_mem_skewAdjoint (smul_mem_skewAdjoint (hA _)) (ih fun _ => hA _))

private theorem norm_multiV_step {k : ℕ} {A : Fin (k + 2) → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (m : ℕ) (t : ℝ) :
    ‖multiV A m t‖ ≤ (∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 m,
        (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
          adPow (A (Fin.last (k + 1))) n (multiC (Fin.init A) (m - n))‖) +
      ‖multiV (Fin.init A) m t‖ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  rw [multiV_succ_succ]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp_rw [taylorAdRemainder_def]
    rw [(integral_finset_sum_interval _ 0 1 _ fun _ _ =>
      Continuous.intervalIntegrable (by fun_prop) 0 1).2]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    filter_upwards with σ _
    rw [← conj_finset_sum, neg_smul, norm_exp_mul_mul_exp_neg (smul_mem_skewAdjoint (hA _))]
  · rw [norm_exp_mul_mul_exp_neg (smul_mem_skewAdjoint (hA _))]

/-- **Remainder norm bound (`\label{norm_V_N}`, `BBCHZ.tex:640-646`)**:
For skew-adjoint `A : Fin N → 𝒜`, `‖multiV A m t‖` is bounded by the sum over `2 ≤ k ≤ N` of the
`[0, 1]` integral norms of the iterated-commutator polynomials in `A_k` and `C_{k-1, m-n}`. -/
theorem norm_multiV_le {N : ℕ} {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (m : ℕ) (t : ℝ) :
    ‖multiV A m t‖ ≤ ∑ k ∈ (Finset.Icc 2 N).attach, ∫ σ in (0 : ℝ)..1,
      ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
        adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
          (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (m - n))‖ := by
  induction N with
  | zero => rw [show (Finset.Icc 2 0).attach = ∅ by decide, Finset.sum_empty]; simp
  | succ d ih =>
    cases d with
    | zero => rw [show (Finset.Icc 2 1).attach = ∅ by decide, Finset.sum_empty]; simp
    | succ d =>
      rw [sum_attach_Icc_two_succ d (fun k hk => ∫ σ in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
          adPow (A ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩) n
            (multiCPrefix A (k - 1) (by have := Finset.mem_Icc.mp hk; omega) (m - n))‖)]
      refine (norm_multiV_step hA m t).trans ?_
      rw [add_comm]; exact add_le_add (ih (A := Fin.init A) fun _ => hA _) le_rfl

end UnitaryOps
end GeneratorRecurrence

section ComparisonBound

/-- Truncated generator residual `ℛ^{[m]}(s)` comparing `∑_{k=0}^{m-1} s^k C_{N, k}` against
`∑_{k=0}^{m-2} (1 / (k + 1)!) ad_{Z(s)}^k Z'(s)` (`BBCHZ.tex:657`). -/
noncomputable def multiGenResidual {N : ℕ} {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A : Fin N → 𝒜) (m : ℕ) (Z Z' : ℝ → 𝒜) (s : ℝ) : 𝒜 :=
  ∑ k ∈ Finset.range m, s ^ k • multiC A k -
    ∑ k ∈ Finset.range (m - 1), (1 / ((k + 1)! : ℝ)) • adPow (Z s) k (Z' s)

@[simp] theorem multiGenResidual_apply {N : ℕ} {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A : Fin N → 𝒜) (m : ℕ) (Z Z' : ℝ → 𝒜) (s : ℝ) :
    multiGenResidual A m Z Z' s = ∑ k ∈ Finset.range m, s ^ k • multiC A k -
      ∑ k ∈ Finset.range (m - 1), (1 / ((k + 1)! : ℝ)) • adPow (Z s) k (Z' s) := by
  rw [multiGenResidual]

private theorem continuous_sum_finset {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a _ ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_adPow_curve {𝒜 : Type*} [NormedRing 𝒜] {Z Z' : ℝ → 𝒜}
    (hZ : Continuous Z) (hZ' : Continuous Z') (k : ℕ) :
    Continuous (fun s => adPow (Z s) k (Z' s)) := by
  induction k with
  | zero => simpa using hZ'
  | succ _ ih => simp_rw [adPow_succ]; exact (hZ.mul ih).sub (ih.mul hZ)

section UnitaryCompare
variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
  [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- General smooth-curve comparison estimate bounding `‖expProd A t - exp (Z t)‖` for any
differentiable skew-adjoint curve `Z` with `Z 0 = 0`, `m ≥ 2`, and `0 ≤ t`. -/
theorem expProd_sub_exp_curve_norm_le {N : ℕ} {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) {m : ℕ} (hm : 2 ≤ m) {Z Z' : ℝ → 𝒜}
    (hZ'_cont : Continuous Z') (hZ_deriv : ∀ s, HasDerivAt Z (Z' s) s) (hZ0 : Z 0 = 0)
    (hZ_skew : ∀ s, Z s ∈ skewAdjoint 𝒜) (hZ'_skew : ∀ s, Z' s ∈ skewAdjoint 𝒜)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖expProd A t - exp (Z t)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiGenResidual A m Z Z' s‖) +
        (1 / (m ! : ℝ)) * (∫ s in (0 : ℝ)..t, ‖adPow (Z s) (m - 1) (Z' s)‖) +
        (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 N).attach, ∫ σ in (0 : ℝ)..1,
          ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
            adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
              (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (m - n))‖ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.2 fun s => (hZ_deriv s).continuousAt
  let M₂ : ℝ → 𝒜 := fun s => dexpIntegral (Z s) (Z' s)
  have hM₂_cont : Continuous M₂ := continuous_dexpIntegral hZ_cont hZ'_cont
  have hivp := unitary_ivp_diff_norm_le (continuous_multiGenM1 A) hM₂_cont
    (multiGenM1_mem_skewAdjoint hA)
    (fun s => dexpIntegral_mem_skewAdjoint (hZ_skew s) (hZ'_skew s))
    (hasDerivAt_expProd A) (expProd_at_zero A) (fun s => hasDerivAt_exp_comp (hZ_deriv s))
    (by rw [hZ0, exp_zero]) ht
  let VBound : ℝ := ∑ k ∈ (Finset.Icc 2 N).attach, ∫ σ in (0 : ℝ)..1,
    ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
      adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
        (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (m - n))‖
  have hres_cont : Continuous (multiGenResidual A m Z Z') := by
    rw [funext (multiGenResidual_apply A m Z Z')]
    exact (continuous_sum_finset _ _ fun k _ => (continuous_pow k).smul continuous_const).sub
      (continuous_sum_finset _ _ fun k _ =>
        continuous_const.smul (continuous_adPow_curve hZ_cont hZ'_cont k))
  have h1 : IntervalIntegrable (fun s => ‖multiGenResidual A m Z Z' s‖) volume 0 t :=
    hres_cont.norm.intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s => (1 / (m ! : ℝ)) * ‖adPow (Z s) (m - 1) (Z' s)‖)
      volume 0 t :=
    (continuous_const.mul
      (continuous_adPow_curve hZ_cont hZ'_cont (m - 1)).norm).intervalIntegrable 0 t
  have h3 : IntervalIntegrable (fun s : ℝ => s ^ m * VBound) volume 0 t :=
    ((continuous_pow m).mul continuous_const).intervalIntegrable 0 t
  have hd : IntervalIntegrable (fun s => ‖multiGenM1 A s - M₂ s‖) volume 0 t :=
    (((continuous_multiGenM1 A).sub hM₂_cont).norm).intervalIntegrable 0 t
  refine hivp.trans ((intervalIntegral.integral_mono_on ht hd ((h1.add h2).add h3)
    fun s hs => ?_).trans_eq ?_)
  · have hdecomp : multiGenM1 A s - M₂ s =
        (multiGenResidual A m Z Z' s + s ^ m • multiV A m s) -
          ∫ x in (0 : ℝ)..1, x ^ (m - 1) • taylorAdRemainder (m - 1) x (Z s) (Z' s) := by
      dsimp only [M₂]
      rw [multiGenM1_eq_sum_add_multiV A (by omega : 1 ≤ m) s,
        dexpIntegral_eq_sum_add_remainder hm (Z s) (Z' s), multiGenResidual_apply]; abel
    have hV : ‖s ^ m • multiV A m s‖ ≤ s ^ m * VBound := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 m)]
      exact mul_le_mul_of_nonneg_left (norm_multiV_le hA m s) (pow_nonneg hs.1 m)
    have htri := hdecomp ▸ (norm_sub_le (multiGenResidual A m Z Z' s + s ^ m • multiV A m s)
      _).trans (add_le_add (norm_add_le _ _)
        (norm_integral_pow_smul_taylorAdRemainder_le hm (hZ_skew s) (Z' s)))
    linarith
  · rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero]
    push_cast; rfl

/-- General finite-polynomial comparison estimate bounding `‖expProd A t - exp (Z t)‖` for any
degree-`m` skew-adjoint polynomial `Z(s) = ∑_{j=1}^m s^j • Ψ j` (`m ≥ 2`, `0 ≤ t`). -/
theorem expProd_sub_exp_poly_norm_le {N : ℕ} {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) {m : ℕ} (hm : 2 ≤ m) (Ψ : ℕ → 𝒜)
    (hΨ : ∀ j ∈ Finset.Icc 1 m, Ψ j ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    let Z : ℝ → 𝒜 := fun s => ∑ j ∈ Finset.Icc 1 m, s ^ j • Ψ j
    let Z' : ℝ → 𝒜 := fun s => ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * s ^ (j - 1)) • Ψ j
    ‖expProd A t - exp (Z t)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiGenResidual A m Z Z' s‖) +
        (1 / (m ! : ℝ)) * (∫ s in (0 : ℝ)..t, ‖adPow (Z s) (m - 1) (Z' s)‖) +
        (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 N).attach, ∫ σ in (0 : ℝ)..1,
          ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
            adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
              (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (m - n))‖ := by
  intro Z Z'
  exact expProd_sub_exp_curve_norm_le hA hm
    (continuous_sum_finset _ _ fun j _ =>
      (continuous_const.mul (continuous_pow (j - 1))).smul continuous_const)
    (fun s => HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j s).smul_const (Ψ j))
    (Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (by have := Finset.mem_Icc.mp hj; omega), zero_smul])
    (fun _ => sum_mem fun j hj => smul_mem_skewAdjoint (hΨ j hj))
    (fun _ => sum_mem fun j hj => smul_mem_skewAdjoint (hΨ j hj)) ht

end UnitaryCompare
end ComparisonBound

section MultiBCHSeries

private def smulMultiLieList {N : ℕ} (q : ℚ) (L : List (ℚ × MultiLieExpr N)) :
    List (ℚ × MultiLieExpr N) := L.map fun (c, e) => (q * c, e)
private def bracketMultiLieList {N : ℕ} (L₁ L₂ : List (ℚ × MultiLieExpr N)) :
    List (ℚ × MultiLieExpr N) :=
  L₁.flatMap fun (c₁, e₁) => L₂.map fun (c₂, e₂) => (c₁ * c₂, .bracket e₁ e₂)

private theorem deg_smulMultiLieList {N d : ℕ} (q : ℚ) {L : List (ℚ × MultiLieExpr N)}
    (hL : ∀ p ∈ L, p.2.deg = d) : ∀ p ∈ smulMultiLieList q L, p.2.deg = d := by
  intro p hp; simp only [smulMultiLieList, List.mem_map] at hp
  rcases hp with ⟨⟨c, e⟩, he, rfl⟩; exact hL (c, e) he

private theorem deg_bracketMultiLieList {N d₁ d₂ : ℕ} {L₁ L₂ : List (ℚ × MultiLieExpr N)}
    (h₁ : ∀ p ∈ L₁, p.2.deg = d₁) (h₂ : ∀ p ∈ L₂, p.2.deg = d₂) :
    ∀ p ∈ bracketMultiLieList L₁ L₂, p.2.deg = d₁ + d₂ := by
  intro p hp; simp only [bracketMultiLieList, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨⟨c₁, e₁⟩, he₁, ⟨c₂, e₂⟩, he₂, rfl⟩; simp [h₁ (c₁, e₁) he₁, h₂ (c₂, e₂) he₂]

private def commPolyCoeffExpr {N : ℕ} (FE GE : ℕ → List (ℚ × MultiLieExpr N)) (j : ℕ) :
    List (ℚ × MultiLieExpr N) :=
  (List.range (j + 1)).flatMap fun i => bracketMultiLieList (FE i) (GE (j - i))

private def iterCommPolyExpr {N : ℕ} (FE GE : ℕ → List (ℚ × MultiLieExpr N)) :
    ℕ → ℕ → List (ℚ × MultiLieExpr N)
  | 0, j => GE j
  | k + 1, j => commPolyCoeffExpr FE (iterCommPolyExpr FE GE k) j

private theorem deg_iterCommPolyExpr {N : ℕ} (FE GE : ℕ → List (ℚ × MultiLieExpr N))
    (hF0 : FE 0 = []) (hF : ∀ i, 1 ≤ i → ∀ p ∈ FE i, p.2.deg = i)
    (hG : ∀ r, ∀ p ∈ GE r, p.2.deg = r + 1) :
    ∀ k j, ∀ p ∈ iterCommPolyExpr FE GE k j, p.2.deg = j + 1
  | 0, j, p, hp => hG j p hp
  | k + 1, j, p, hp => by
    simp only [iterCommPolyExpr, commPolyCoeffExpr, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨i, hi, hp⟩
    cases i with
    | zero => simp [hF0, bracketMultiLieList] at hp
    | succ i =>
      have hd := deg_bracketMultiLieList (hF (i + 1) (by omega))
        (deg_iterCommPolyExpr FE GE hF0 hF hG k (j - (i + 1))) p hp
      omega

private def truncExprF {N : ℕ} (M : ℕ) (ΦE : ℕ → List (ℚ × MultiLieExpr N)) (i : ℕ) :
    List (ℚ × MultiLieExpr N) := if 1 ≤ i ∧ i ≤ M then ΦE i else []
private def truncExprG {N : ℕ} (M : ℕ) (ΦE : ℕ → List (ℚ × MultiLieExpr N)) (r : ℕ) :
    List (ℚ × MultiLieExpr N) :=
  if r < M then smulMultiLieList ((r + 1 : ℕ) : ℚ) (ΦE (r + 1)) else []

private theorem iterCommPolyExpr_trunc_congr {N : ℕ}
    {M M' : ℕ} {ΦE ΦE' : ℕ → List (ℚ × MultiLieExpr N)} :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {j : ℕ}, j ≤ M → j ≤ M' →
      (∀ i, 1 ≤ i → i ≤ j → ΦE i = ΦE' i) →
      iterCommPolyExpr (truncExprF M ΦE) (truncExprG M ΦE) k j =
        iterCommPolyExpr (truncExprF M' ΦE') (truncExprG M' ΦE') k j
  | 0, hk, _, _, _, _ => by omega
  | 1, _, j, hjM, hjM', hΦ => by
    rw [iterCommPolyExpr, iterCommPolyExpr, commPolyCoeffExpr, commPolyCoeffExpr]
    exact List.flatMap_congr fun i hi => by
      rw [List.mem_range] at hi
      if hi1 : 1 ≤ i then
        simp only [iterCommPolyExpr, truncExprF, truncExprG,
          show 1 ≤ i ∧ i ≤ M from ⟨hi1, by omega⟩, show 1 ≤ i ∧ i ≤ M' from ⟨hi1, by omega⟩,
          show j - i < M by omega, show j - i < M' by omega, ↓reduceIte,
          hΦ i hi1 (by omega), hΦ (j - i + 1) (by omega) (by omega)]
      else simp [truncExprF, hi1, bracketMultiLieList]
  | d + 2, _, j, hjM, hjM', hΦ => by
    rw [iterCommPolyExpr, iterCommPolyExpr, commPolyCoeffExpr, commPolyCoeffExpr]
    exact List.flatMap_congr fun i hi => by
      rw [List.mem_range] at hi
      if hi1 : 1 ≤ i then
        have ih := iterCommPolyExpr_trunc_congr (k := d + 1) (by omega) (by omega : j - i ≤ M)
          (by omega : j - i ≤ M') fun r hr1 _ => hΦ r hr1 (by omega)
        have hm1 : 1 ≤ i ∧ i ≤ M := ⟨hi1, by omega⟩
        have hm2 : 1 ≤ i ∧ i ≤ M' := ⟨hi1, by omega⟩
        simp only [truncExprF, hm1, hm2, hΦ i hi1 (by omega), ih]
      else simp [truncExprF, hi1, bracketMultiLieList]

private def bchNonlinExpr {N : ℕ} (K M : ℕ) (ΦE : ℕ → List (ℚ × MultiLieExpr N)) (j : ℕ) :
    List (ℚ × MultiLieExpr N) :=
  (List.range K).flatMap fun k =>
    if 1 ≤ k then
      smulMultiLieList (-(1 / (((k + 1)! : ℕ) : ℚ)))
        (iterCommPolyExpr (truncExprF M ΦE) (truncExprG M ΦE) k j)
    else []

private theorem bchNonlinExpr_congr {N : ℕ} (K : ℕ) {M M' j : ℕ} (hjM : j ≤ M) (hjM' : j ≤ M')
    {ΦE ΦE' : ℕ → List (ℚ × MultiLieExpr N)} (hΦ : ∀ i, 1 ≤ i → i ≤ j → ΦE i = ΦE' i) :
    bchNonlinExpr K M ΦE j = bchNonlinExpr K M' ΦE' j :=
  List.flatMap_congr fun k _ => by
    split_ifs with hk1
    · rw [iterCommPolyExpr_trunc_congr hk1 hjM hjM' hΦ]
    · rfl

private theorem deg_bchNonlinExpr {N : ℕ} (K M : ℕ) (ΦE : ℕ → List (ℚ × MultiLieExpr N))
    (hΦ : ∀ i, 1 ≤ i → i ≤ M → ∀ p ∈ ΦE i, p.2.deg = i) (j : ℕ) :
    ∀ p ∈ bchNonlinExpr K M ΦE j, p.2.deg = j + 1 := by
  intro p hp; simp only [bchNonlinExpr, List.mem_flatMap, List.mem_range] at hp
  rcases hp with ⟨k, _, hp⟩; split_ifs at hp with hk1
  · refine deg_smulMultiLieList _
      (deg_iterCommPolyExpr _ _ (by simp [truncExprF]) (fun i hi1 r hr => ?_)
        (fun r q hq => ?_) k j) p hp
    · simp only [truncExprF] at hr
      if hc : 1 ≤ i ∧ i ≤ M then
        rw [ite_eq_left_iff.mpr fun h => absurd hc h] at hr; exact hΦ i hi1 hc.2 r hr
      else simp [hc] at hr
    · simp only [truncExprG] at hq
      if hc : r < M then
        simp only [hc, ↓reduceIte] at hq
        exact deg_smulMultiLieList _ (hΦ (r + 1) (by omega) (by omega)) q hq
      else simp [hc] at hq
  · simp at hp

private def multiBchPhiAux (N : ℕ) : ℕ → (ℕ → List (ℚ × MultiLieExpr N))
  | 0 => fun _ => []
  | m + 1 =>
    let prev := multiBchPhiAux N m
    let next := smulMultiLieList (1 / ((m + 1 : ℕ) : ℚ))
      (multiCExpr (N := N) m ++ bchNonlinExpr m m prev m)
    fun i => if i = m + 1 then next else prev i

/-- Syntactic homogeneous degree-`n` Lie polynomial `Φ_n(A_N, ..., A_1)` in the `N`-operator
Baker--Campbell--Hausdorff series (`\label{bch_series_g}`, `BBCHZ.tex:602-605`). -/
def multiBchPhiExpr (N : ℕ) (n : ℕ) : List (ℚ × MultiLieExpr N) := multiBchPhiAux N n n

private theorem multiBchPhiAux_eq_expr (N : ℕ) :
    ∀ {M i : ℕ}, i ≤ M → multiBchPhiAux N M i = multiBchPhiExpr N i
  | 0, 0, _ => rfl
  | 0, _ + 1, hi => by omega
  | m + 1, i, hi => by
    if heq : i = m + 1 then subst heq; rfl
    else simp only [multiBchPhiAux, heq, ↓reduceIte]; exact multiBchPhiAux_eq_expr N (by omega)

/-- Every Lie bracket tree in `multiBchPhiExpr N n` (`n ≥ 1`) has homogeneous degree `n`. -/
theorem multiBchPhiExpr_deg (N : ℕ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ p ∈ multiBchPhiExpr N n, p.2.deg = n := by
  intro n; refine Nat.strongRecOn n fun n ih hn p hp => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [multiBchPhiExpr, multiBchPhiAux, ↓reduceIte] at hp
  refine deg_smulMultiLieList _ (fun q hq => ?_) p hp
  rcases List.mem_append.mp hq with hq | hq
  · exact multiCExpr_deg m q hq
  · exact deg_bchNonlinExpr m m _ (fun i hi1 him r hr => by
      rw [multiBchPhiAux_eq_expr N him] at hr; exact ih i (by omega) hi1 r hr) m q hq

/-- Syntactic homogeneous degree-`(j + 1)` Lie polynomial coefficient `r_j` of `s^j` in
`multiBchResidual m s A`. -/
def multiBchResidualCoeffExpr (N m j : ℕ) : List (ℚ × MultiLieExpr N) :=
  bchNonlinExpr (m - 1) m (multiBchPhiExpr N) j

/-- Every Lie bracket tree in `multiBchResidualCoeffExpr N m j` has homogeneous degree `j + 1`. -/
theorem multiBchResidualCoeffExpr_deg (N m j : ℕ) :
    ∀ p ∈ multiBchResidualCoeffExpr N m j, p.2.deg = j + 1 :=
  deg_bchNonlinExpr (m - 1) m (multiBchPhiExpr N) (fun i hi1 _ => multiBchPhiExpr_deg N i hi1) j

section EvalSeries
variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]

private theorem eval_smulMultiLieList {N : ℕ} (q : ℚ) (L : List (ℚ × MultiLieExpr N))
    (A : Fin N → 𝒜) :
    evalMultiLieList (smulMultiLieList q L) A = (q : ℝ) • evalMultiLieList L A := by
  rw [evalMultiLieList_def, evalMultiLieList_def, smulMultiLieList]; induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, smul_add, Rat.cast_mul, mul_smul, ih]

private theorem eval_bracketMultiLieList {N : ℕ} (L₁ L₂ : List (ℚ × MultiLieExpr N))
    (A : Fin N → 𝒜) :
    evalMultiLieList (bracketMultiLieList L₁ L₂) A =
      evalMultiLieList L₁ A * evalMultiLieList L₂ A -
        evalMultiLieList L₂ A * evalMultiLieList L₁ A := by
  rw [bracketMultiLieList, evalMultiLieList_flatMap]
  induction L₁ with
  | nil => simp [evalMultiLieList_def]
  | cons hd₁ tl₁ ih₁ =>
    simp only [List.map_cons, List.sum_cons, evalMultiLieList_def] at ih₁ ⊢; rw [ih₁]
    have hinner : ((L₂.map fun (c₂, e₂) => (hd₁.1 * c₂, MultiLieExpr.bracket hd₁.2 e₂)).map
          fun p => (p.1 : ℝ) • p.2.eval A).sum =
        ((hd₁.1 : ℝ) • hd₁.2.eval A) * (L₂.map fun p => (p.1 : ℝ) • p.2.eval A).sum -
          (L₂.map fun p => (p.1 : ℝ) • p.2.eval A).sum * ((hd₁.1 : ℝ) • hd₁.2.eval A) := by
      clear ih₁ tl₁; induction L₂ with
      | nil => simp
      | cons hd₂ _ ih₂ =>
        simp only [List.map_cons, List.sum_cons, MultiLieExpr.eval_bracket, Rat.cast_mul, ih₂,
          mul_add, add_mul, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub,
          smul_smul]
        rw [mul_comm (hd₂.1 : ℝ) (hd₁.1 : ℝ)]; abel
    rw [hinner]; simp only [add_mul, mul_add]; abel

private theorem eval_commPolyCoeffExpr {N : ℕ} (FE GE : ℕ → List (ℚ × MultiLieExpr N))
    (A : Fin N → 𝒜) (j : ℕ) :
    evalMultiLieList (commPolyCoeffExpr FE GE j) A =
      ∑ i ∈ Finset.range (j + 1),
        (evalMultiLieList (FE i) A * evalMultiLieList (GE (j - i)) A -
          evalMultiLieList (GE (j - i)) A * evalMultiLieList (FE i) A) := by
  rw [commPolyCoeffExpr, evalMultiLieList_flatMap, list_range_map_sum]
  exact Finset.sum_congr rfl fun _ _ => eval_bracketMultiLieList _ _ A

private theorem poly_comm_eq_sum_commPolyCoeffExpr {N : ℕ}
    (FE GE : ℕ → List (ℚ × MultiLieExpr N)) (U V : ℕ) (A : Fin N → 𝒜)
    (hf : ∀ i, U ≤ i → evalMultiLieList (FE i) A = 0)
    (hg : ∀ r, V ≤ r → evalMultiLieList (GE r) A = 0) (s : ℝ) :
    (∑ i ∈ Finset.range U, s ^ i • evalMultiLieList (FE i) A) *
        (∑ r ∈ Finset.range V, s ^ r • evalMultiLieList (GE r) A) -
      (∑ r ∈ Finset.range V, s ^ r • evalMultiLieList (GE r) A) *
        (∑ i ∈ Finset.range U, s ^ i • evalMultiLieList (FE i) A) =
      ∑ j ∈ Finset.range (U + V), s ^ j • evalMultiLieList (commPolyCoeffExpr FE GE j) A := by
  let f i := evalMultiLieList (FE i) A; let g r := evalMultiLieList (GE r) A
  change (∑ i ∈ Finset.range U, s ^ i • f i) * (∑ r ∈ Finset.range V, s ^ r • g r) -
    (∑ r ∈ Finset.range V, s ^ r • g r) * (∑ i ∈ Finset.range U, s ^ i • f i) = _
  rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have heach : ∀ i ∈ Finset.range U,
      ((∑ r ∈ Finset.range V, (s ^ i • f i) * (s ^ r • g r)) -
        ∑ r ∈ Finset.range V, (s ^ r • g r) * (s ^ i • f i)) =
      ∑ j ∈ Finset.range (U + V),
        if i ≤ j then s ^ j • (f i * g (j - i) - g (j - i) * f i) else 0 := fun i hi => by
    rw [Finset.mem_range] at hi; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.range V,
        (s ^ i • f i) * (s ^ r • g r) - (s ^ r • g r) * (s ^ i • f i) =
        s ^ (i + r) • (f i * g r - g r * f i) := fun r _ => by
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_add]
      rw [mul_comm (s ^ r) (s ^ i), smul_sub]
    have hbij : (∑ r ∈ Finset.range V, s ^ (i + r) • (f i * g r - g r * f i)) =
        ∑ j ∈ Finset.Ico i (i + V),
          if i ≤ j then s ^ j • (f i * g (j - i) - g (j - i) * f i) else 0 :=
      Finset.sum_bij (fun r _ => i + r)
        (fun _ hr => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
        (fun _ _ _ _ _ => by omega)
        (fun j hj => ⟨j - i, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
          by have := Finset.mem_Ico.mp hj; omega⟩)
        (fun r _ => by simp)
    rw [Finset.sum_congr rfl hterm, hbij]
    refine Finset.sum_subset (fun j hj =>
      Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)) fun j _ hjnot => ?_
    rw [Finset.mem_Ico] at hjnot
    if hij : i ≤ j then simp [hij, g, hg (j - i) (by omega)] else simp [hij]
  rw [Finset.sum_congr rfl heach, Finset.sum_subset (Finset.range_mono (Nat.le_add_right U V))
    (fun i _ hinot => by
      rw [Finset.mem_range] at hinot
      exact Finset.sum_eq_zero fun _ _ => by simp [f, hf i (by omega)]),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj; rw [eval_commPolyCoeffExpr, Finset.smul_sum,
    ← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ U + V)) (fun i _ hinot => by
      rw [Finset.mem_range] at hinot; simp [show ¬(i ≤ j) by omega])]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_range] at hi; simp [f, g, show i ≤ j by omega]

private theorem adPow_poly_eq_sum_iterCommPolyExpr {N : ℕ}
    (FE GE : ℕ → List (ℚ × MultiLieExpr N)) (U V : ℕ) (A : Fin N → 𝒜)
    (hf : ∀ i, U ≤ i → evalMultiLieList (FE i) A = 0)
    (hg : ∀ r, V ≤ r → evalMultiLieList (GE r) A = 0) (s : ℝ) :
    ∀ k : ℕ,
      (adPow (∑ i ∈ Finset.range U, s ^ i • evalMultiLieList (FE i) A) k
          (∑ r ∈ Finset.range V, s ^ r • evalMultiLieList (GE r) A) =
        ∑ j ∈ Finset.range (k * U + V), s ^ j • evalMultiLieList (iterCommPolyExpr FE GE k j) A) ∧
        (∀ j, k * U + V ≤ j → evalMultiLieList (iterCommPolyExpr FE GE k j) A = 0)
  | 0 => ⟨by simp [iterCommPolyExpr],
      fun j hj => by simpa [iterCommPolyExpr] using hg j (by omega)⟩
  | k + 1 => by
    rcases adPow_poly_eq_sum_iterCommPolyExpr FE GE U V A hf hg s k with ⟨ih_eq, ih_zero⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [adPow_succ, ih_eq, poly_comm_eq_sum_commPolyCoeffExpr FE (iterCommPolyExpr FE GE k)
        U (k * U + V) A hf ih_zero s, show U + (k * U + V) = (k + 1) * U + V by ring]; rfl
    · rw [iterCommPolyExpr, eval_commPolyCoeffExpr]
      exact Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        if hiU : U ≤ i then simp [hf i hiU] else
          have h0 : evalMultiLieList (iterCommPolyExpr FE GE k (j - i)) A = 0 :=
            ih_zero (j - i) (by rw [Nat.succ_mul] at hj; omega)
          simp [h0]

private theorem sum_range_congr_of_zero {M : Type*} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ}
    (ha : ∀ j, a ≤ j → f j = 0) (hb : ∀ j, b ≤ j → f j = 0) :
    ∑ j ∈ Finset.range a, f j = ∑ j ∈ Finset.range b, f j :=
  (Finset.sum_subset (Finset.range_mono (le_max_left a b)) fun j _ hj =>
    ha j (by rw [Finset.mem_range] at hj; omega)).trans
  (Finset.sum_subset (Finset.range_mono (le_max_right a b)) fun j _ hj =>
    hb j (by rw [Finset.mem_range] at hj; omega)).symm

private theorem eval_iterCommPolyExpr_trunc_eq_zero {N M : ℕ} (hM : 2 ≤ M)
    (ΦE : ℕ → List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {j : ℕ}, (j < k + 1 ∨ (k + 1) * M - 2 < j) →
      evalMultiLieList (iterCommPolyExpr (truncExprF M ΦE) (truncExprG M ΦE) k j) A = 0
  | 0, hk, _, _ => by omega
  | 1, _, j, hj => by
    rw [iterCommPolyExpr, eval_commPolyCoeffExpr]; refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi; simp only [iterCommPolyExpr, truncExprF, truncExprG]
    split_ifs with h1 h2
    · rw [eval_smulMultiLieList, ← show i = j - i + 1 by omega]
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    all_goals simp [evalMultiLieList_def]
  | d + 2, _, j, hj => by
    rw [iterCommPolyExpr, eval_commPolyCoeffExpr]; refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    if h1 : 1 ≤ i ∧ i ≤ M then
      have hout : j - i < d + 2 ∨ (d + 1 + 1) * M - 2 < j - i :=
        hj.elim (fun _ => Or.inl (by omega)) fun _ => Or.inr (by
          have : (d + 2 + 1) * M = (d + 1 + 1) * M + M := by ring
          have : 2 ≤ (d + 1 + 1) * M := by nlinarith
          omega)
      simp [eval_iterCommPolyExpr_trunc_eq_zero hM ΦE A (k := d + 1) (by omega) hout]
    else simp [truncExprF, h1, evalMultiLieList_def]

private theorem eval_bchNonlinExpr {N : ℕ} (K M : ℕ) (ΦE : ℕ → List (ℚ × MultiLieExpr N))
    (A : Fin N → 𝒜) (j : ℕ) :
    evalMultiLieList (bchNonlinExpr K M ΦE j) A =
      -∑ k ∈ Finset.range K,
        if 1 ≤ k then (1 / ((k + 1)! : ℝ)) •
          evalMultiLieList (iterCommPolyExpr (truncExprF M ΦE) (truncExprG M ΦE) k j) A
        else 0 := by
  rw [bchNonlinExpr, evalMultiLieList_flatMap, list_range_map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; split_ifs with hk1
  · rw [eval_smulMultiLieList]; simp [neg_smul, one_div]
  · simp [evalMultiLieList_def]

/-- Operator evaluation `Φ_n(A_N, ..., A_1)` of the `n`-th `N`-operator BCH term. -/
noncomputable def multiBchPhi {N : ℕ} (A : Fin N → 𝒜) (n : ℕ) : 𝒜 :=
  evalMultiLieList (multiBchPhiExpr N n) A

@[simp] theorem multiBchPhi_apply {N : ℕ} (A : Fin N → 𝒜) (n : ℕ) :
    multiBchPhi A n = evalMultiLieList (multiBchPhiExpr N n) A := by rw [multiBchPhi]

private theorem multiBchPhi_recurrence {N : ℕ} (A : Fin N → 𝒜) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) • multiBchPhi A (j + 1) =
      multiC A j + evalMultiLieList (bchNonlinExpr j j (multiBchPhiExpr N) j) A := by
  rw [multiBchPhi_apply, multiBchPhiExpr, multiBchPhiAux]; simp only [↓reduceIte]
  rw [bchNonlinExpr_congr j le_rfl le_rfl fun i _ hij => multiBchPhiAux_eq_expr N hij,
    eval_smulMultiLieList, evalMultiLieList_def, List.map_append, List.sum_append,
    ← evalMultiLieList_def, ← evalMultiLieList_def, evalMultiLieList_multiCExpr, smul_smul,
    show ((j + 1 : ℕ) : ℝ) * ((1 / ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) = 1 by
      push_cast; exact mul_one_div_cancel (by positivity),
    one_smul]

/-- Order-`m` truncated `N`-operator BCH series `Z^{[m]}(t) = ∑_{j=1}^m t^j Φ_j(A_N, ..., A_1)`
(`BBCHZ.tex:613`). -/
noncomputable def multiBchTrunc {N : ℕ} (m : ℕ) (t : ℝ) (A : Fin N → 𝒜) : 𝒜 :=
  ∑ j ∈ Finset.Icc 1 m, t ^ j • multiBchPhi A j

@[simp] theorem multiBchTrunc_apply {N : ℕ} (m : ℕ) (t : ℝ) (A : Fin N → 𝒜) :
    multiBchTrunc m t A = ∑ j ∈ Finset.Icc 1 m, t ^ j • multiBchPhi A j := by rw [multiBchTrunc]

/-- Time derivative `Ż^{[m]}(t) = ∑_{j=1}^m (j t^{j-1}) Φ_j(A_N, ..., A_1)` of `multiBchTrunc`. -/
noncomputable def multiBchTruncDeriv {N : ℕ} (m : ℕ) (t : ℝ) (A : Fin N → 𝒜) : 𝒜 :=
  ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * t ^ (j - 1)) • multiBchPhi A j

@[simp] theorem multiBchTruncDeriv_apply {N : ℕ} (m : ℕ) (t : ℝ) (A : Fin N → 𝒜) :
    multiBchTruncDeriv m t A =
      ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * t ^ (j - 1)) • multiBchPhi A j := by
  rw [multiBchTruncDeriv]

/-- Generator residual `ℛ^{[m]}(s)` for the truncated `N`-operator BCH series
(`\label{def_r_2}`, `BBCHZ.tex:657`). -/
noncomputable def multiBchResidual {N : ℕ} (m : ℕ) (s : ℝ) (A : Fin N → 𝒜) : 𝒜 :=
  multiGenResidual A m (fun r => multiBchTrunc m r A) (fun r => multiBchTruncDeriv m r A) s

@[simp] theorem multiBchResidual_apply {N : ℕ} (m : ℕ) (s : ℝ) (A : Fin N → 𝒜) :
    multiBchResidual m s A = ∑ k ∈ Finset.range m, s ^ k • multiC A k -
      ∑ k ∈ Finset.range (m - 1),
        (1 / ((k + 1)! : ℝ)) • adPow (multiBchTrunc m s A) k (multiBchTruncDeriv m s A) := by
  rw [multiBchResidual, multiGenResidual_apply]

/-- Operator coefficient `r_j` of `s^j` in `multiBchResidual m s A`. -/
noncomputable def multiBchResidualCoeff {N : ℕ} (m : ℕ) (A : Fin N → 𝒜) (j : ℕ) : 𝒜 :=
  evalMultiLieList (multiBchResidualCoeffExpr N m j) A

@[simp] theorem multiBchResidualCoeff_apply {N : ℕ} (m : ℕ) (A : Fin N → 𝒜) (j : ℕ) :
    multiBchResidualCoeff m A j = evalMultiLieList (multiBchResidualCoeffExpr N m j) A := by
  rw [multiBchResidualCoeff]

private theorem multiBchTrunc_eq_range {N : ℕ} (m : ℕ) (s : ℝ) (A : Fin N → 𝒜) :
    multiBchTrunc m s A = ∑ i ∈ Finset.range (m + 1),
      s ^ i • evalMultiLieList (truncExprF m (multiBchPhiExpr N) i) A := by
  rw [multiBchTrunc_apply]
  have hcongr : (∑ i ∈ Finset.Icc 1 m, s ^ i • multiBchPhi A i) =
      ∑ i ∈ Finset.Icc 1 m, s ^ i • evalMultiLieList (truncExprF m (multiBchPhiExpr N) i) A :=
    Finset.sum_congr rfl fun i hi => by rw [Finset.mem_Icc] at hi; simp [truncExprF, hi]
  rw [hcongr]
  refine Finset.sum_subset (fun i hi =>
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega)) fun i hi hnot => ?_
  rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hnot
  simp [truncExprF, show ¬(1 ≤ i ∧ i ≤ m) by omega, evalMultiLieList_def]

private theorem multiBchTruncDeriv_eq_range {N : ℕ} (m : ℕ) (s : ℝ) (A : Fin N → 𝒜) :
    multiBchTruncDeriv m s A =
      ∑ r ∈ Finset.range m, s ^ r • evalMultiLieList (truncExprG m (multiBchPhiExpr N) r) A := by
  rw [multiBchTruncDeriv_apply]
  exact Finset.sum_bij (fun i _ => i - 1)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun _ h₁ _ h₂ _ => by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun r hr => ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
      by omega⟩)
    (fun i hi => by
      rw [Finset.mem_Icc] at hi
      simp [truncExprG, show i - 1 < m by omega, show i - 1 + 1 = i by omega,
        eval_smulMultiLieList, smul_smul, mul_comm])

/-- Polynomial expansion of `multiBchResidual m s A` (`m ≥ 2`): all powers `s^0, ..., s^{m-1}`
cancel identically, leaving only powers `m ≤ j ≤ (m - 1) * m - 2` (`ℛ^{[m]}(s) = O(s^m)`). -/
theorem multiBchResidual_eq_sum_Icc {N : ℕ} {m : ℕ} (hm : 2 ≤ m) (s : ℝ) (A : Fin N → 𝒜) :
    multiBchResidual m s A =
      ∑ j ∈ Finset.Icc m ((m - 1) * m - 2), s ^ j • multiBchResidualCoeff m A j := by
  let B := max m ((m - 1) * m - 1); let FE := truncExprF m (multiBchPhiExpr N)
  let GE := truncExprG m (multiBchPhiExpr N)
  let S (j : ℕ) : 𝒜 := ∑ k ∈ Finset.range (m - 1),
    if 1 ≤ k then (1 / ((k + 1)! : ℝ)) • evalMultiLieList (iterCommPolyExpr FE GE k j) A else 0
  rw [multiBchResidual_apply]
  have hk_split : (∑ k ∈ Finset.range (m - 1),
        (1 / ((k + 1)! : ℝ)) • adPow (multiBchTrunc m s A) k (multiBchTruncDeriv m s A)) =
      multiBchTruncDeriv m s A + ∑ k ∈ Finset.range (m - 1),
        if 1 ≤ k then
          (1 / ((k + 1)! : ℝ)) • adPow (multiBchTrunc m s A) k (multiBchTruncDeriv m s A)
        else 0 := by
    rw [show m - 1 = (m - 2) + 1 by omega]
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rhs; rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_self one_ne_zero, one_smul,
      adPow_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun x _ =>
      ite_eq_left_iff.mpr fun h => absurd (Nat.le_add_left 1 x) h, add_comm]
  have had_B : ∀ k ∈ Finset.range (m - 1),
      (if 1 ≤ k then
        (1 / ((k + 1)! : ℝ)) • adPow (multiBchTrunc m s A) k (multiBchTruncDeriv m s A)
      else 0) =
      ∑ j ∈ Finset.range B, s ^ j •
        (if 1 ≤ k then
          (1 / ((k + 1)! : ℝ)) • evalMultiLieList (iterCommPolyExpr FE GE k j) A
        else 0) := fun k hk => by
    rw [Finset.mem_range] at hk; split_ifs with hk1
    · have hpoly := adPow_poly_eq_sum_iterCommPolyExpr FE GE (m + 1) m A
        (fun i hi => by
          simp [FE, truncExprF, show ¬(1 ≤ i ∧ i ≤ m) by omega, evalMultiLieList_def])
        (fun r hr => by simp [GE, truncExprG, show ¬(r < m) by omega, evalMultiLieList_def]) s k
      rw [multiBchTrunc_eq_range, multiBchTruncDeriv_eq_range, hpoly.1, Finset.smul_sum,
        Finset.sum_congr rfl fun _ _ => smul_comm _ _ _]
      exact sum_range_congr_of_zero
        (fun j hj => by rw [hpoly.2 j hj, smul_zero, smul_zero])
        (fun j hj => by
          have := Nat.mul_le_mul_right m (show k + 1 ≤ m - 1 by omega)
          rw [eval_iterCommPolyExpr_trunc_eq_zero hm (multiBchPhiExpr N) A hk1
            (Or.inr (by dsimp [B] at hj; omega)), smul_zero, smul_zero])
    · simp
  rw [hk_split, Finset.sum_congr rfl had_B, Finset.sum_comm]; simp_rw [← Finset.smul_sum]
  change (∑ k ∈ Finset.range m, s ^ k • multiC A k) -
    (multiBchTruncDeriv m s A + ∑ j ∈ Finset.range B, s ^ j • S j) = _
  rw [← Finset.sum_range_add_sum_Ico _ (le_max_left m _), multiBchTruncDeriv_eq_range]
  have hcancel : (∑ j ∈ Finset.range m, s ^ j • multiC A j) -
      ((∑ j ∈ Finset.range m, s ^ j • evalMultiLieList (GE j) A) +
        ∑ j ∈ Finset.range m, s ^ j • S j) = 0 := by
    rw [← Finset.sum_add_distrib, sub_eq_zero]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; rw [← smul_add]; congr 1
    have hS : S j = -evalMultiLieList (bchNonlinExpr j j (multiBchPhiExpr N) j) A := by
      rw [eval_bchNonlinExpr, neg_neg]; dsimp only [S]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j ≤ m - 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_; split_ifs with hk1
        · rw [iterCommPolyExpr_trunc_congr hk1 (by omega) le_rfl fun _ _ _ => rfl]
        · rfl
      · intro k _ hknot; rw [Finset.mem_range] at hknot; split_ifs with hk1
        · rw [eval_iterCommPolyExpr_trunc_eq_zero hm (multiBchPhiExpr N) A hk1
            (Or.inl (by omega)), smul_zero]
        · rfl
    have hG : evalMultiLieList (GE j) A = ((j + 1 : ℕ) : ℝ) • multiBchPhi A (j + 1) := by
      simp [GE, truncExprG, hj, eval_smulMultiLieList]
    rw [hG, hS, multiBchPhi_recurrence A j, add_neg_cancel_right]
  have hico : Finset.Ico m B = Finset.Icc m ((m - 1) * m - 2) := by
    by_cases hm2 : m = 2
    · subst hm2; decide
    · have := Nat.mul_le_mul_right m (show 2 ≤ m - 1 by omega)
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc, B]; omega
  rw [show (∑ j ∈ Finset.range m, s ^ j • multiC A j) -
        ((∑ j ∈ Finset.range m, s ^ j • evalMultiLieList (GE j) A) +
          (∑ j ∈ Finset.range m, s ^ j • S j + ∑ j ∈ Finset.Ico m B, s ^ j • S j)) =
      ((∑ j ∈ Finset.range m, s ^ j • multiC A j) -
        ((∑ j ∈ Finset.range m, s ^ j • evalMultiLieList (GE j) A) +
          ∑ j ∈ Finset.range m, s ^ j • S j)) -
        ∑ j ∈ Finset.Ico m B, s ^ j • S j by abel,
    hcancel, zero_sub, hico, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multiBchResidualCoeff_apply, multiBchResidualCoeffExpr, eval_bchNonlinExpr, smul_neg]

/-- At truncation order `m = 2`, the generator residual vanishes identically
(`ℛ^{[2]}(s) = 0`). -/
theorem multiBchResidual_two {N : ℕ} (s : ℝ) (A : Fin N → 𝒜) :
    multiBchResidual 2 s A = 0 := by
  rw [multiBchResidual_eq_sum_Icc le_rfl,
    show Finset.Icc 2 ((2 - 1) * 2 - 2) = ∅ by decide, Finset.sum_empty]

end EvalSeries

/-- `multiBchPhi A n` is skew-adjoint whenever all `A i` are skew-adjoint. -/
theorem multiBchPhi_mem_skewAdjoint {N : ℕ} {𝒜 : Type*}
    [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜] [NormedAlgebra ℝ 𝒜] {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (n : ℕ) : multiBchPhi A n ∈ skewAdjoint 𝒜 :=
  evalMultiLieList_mem_skewAdjoint hA _

/-- **Theorem 2 (`\label{th:Ng2}`, `BBCHZ.tex:661-672`)**:
A posteriori error bound for the order-`m` (`m ≥ 2`) truncated Baker--Campbell--Hausdorff series
of `N` skew-adjoint operators `A_1, ..., A_N` for `0 ≤ t`. -/
theorem multi_bch_general_bound {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖expProd A t - exp (multiBchTrunc m t A)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiBchResidual m s A‖) +
        (1 / (m ! : ℝ)) *
          (∫ s in (0 : ℝ)..t, ‖adPow (multiBchTrunc m s A) (m - 1) (multiBchTruncDeriv m s A)‖) +
        (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 N).attach, ∫ σ in (0 : ℝ)..1,
          ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
            adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) n
              (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (m - n))‖ :=
  expProd_sub_exp_poly_norm_le hA hm (multiBchPhi A)
    (fun j _ => multiBchPhi_mem_skewAdjoint hA j) ht

end MultiBCHSeries

section TwoOperatorSpecialization

/-- **Specialization to `N = 2` (`BBCHZ.tex:676-684`)**:
With `0`-indexed `![B, A_op]` (`A_1 = B`, `A_2 = A_op`), the `k = 2` integral in Theorem 2
collapses to `(1 / m!) * ‖adPow A_op m B‖`. -/
theorem multi_bch_two_operators_integral_eq {𝒜 : Type*}
    [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A_op B : 𝒜) {m : ℕ} (hm : 1 ≤ m) :
    (∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
        adPow (![B, A_op] ⟨2 - 1, by omega⟩) n
          (multiCPrefix ![B, A_op] (2 - 1) (by omega) (m - n))‖) =
      (1 / (m ! : ℝ)) * ‖adPow A_op m B‖ := by
  have hsum : ∀ σ : ℝ, (∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
        adPow (![B, A_op] ⟨2 - 1, by omega⟩) n
          (multiCPrefix ![B, A_op] (2 - 1) (by omega) (m - n))) =
      (σ ^ (m - 1) / ((m - 1)! : ℝ)) • adPow A_op m B := fun σ => by
    rw [Finset.sum_eq_single m]
    · simp [multiCPrefix_apply, multiC_one_len]
    · intro n hn hnm; rw [Finset.mem_Icc] at hn
      simp [multiCPrefix_apply, multiC_one_len, show m - n ≠ 0 by omega]
    · intro hm_not; exact (hm_not (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).elim
  simp_rw [hsum]
  have hcongr : (∫ σ in (0 : ℝ)..1, ‖(σ ^ (m - 1) / ((m - 1)! : ℝ)) • adPow A_op m B‖) =
      ∫ σ in (0 : ℝ)..1, (σ ^ (m - 1) / ((m - 1)! : ℝ)) * ‖adPow A_op m B‖ := by
    refine intervalIntegral.integral_congr_ae ?_; filter_upwards with σ hσ
    rw [Set.uIoc_of_le zero_le_one] at hσ; have := hσ.1.le
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hcongr]; simp only [div_eq_mul_inv, mul_assoc, intervalIntegral.integral_mul_const,
    integral_pow]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one, one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hd0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hfac0 : ((d ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp [hd0, hfac0]

/-- For `N = 2` with `![B, A_op]`, the scaled remainder sum in Theorem 2 equals
`(t ^ (m + 1) / (m + 1)!) * ‖adPow A_op m B‖`, recovering Theorem 1 (`BBCHZ.tex:676-685`). -/
theorem multi_bch_two_operators_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A_op B : 𝒜}
    (hA : A_op ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A_op) * exp (t • B) - exp (multiBchTrunc m t ![B, A_op])‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiBchResidual m s ![B, A_op]‖) +
        (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A_op m B‖ +
        (1 / (m ! : ℝ)) * ∫ s in (0 : ℝ)..t,
          ‖adPow (multiBchTrunc m s ![B, A_op]) (m - 1) (multiBchTruncDeriv m s ![B, A_op])‖ := by
  have hgen := multi_bch_general_bound (A := ![B, A_op]) (fun i => by fin_cases i <;> simpa) hm ht
  rw [expProd_two] at hgen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgen
  refine hgen.trans_eq ?_
  rw [sum_attach_Icc_two_succ 0 (fun k hk => ∫ σ in (0 : ℝ)..1,
      ‖∑ n ∈ Finset.Icc 1 m, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
        adPow (![B, A_op] ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩) n
          (multiCPrefix ![B, A_op] (k - 1) (by have := Finset.mem_Icc.mp hk; omega) (m - n))‖),
    show (Finset.Icc 2 1).attach = ∅ by decide, Finset.sum_empty, zero_add,
    multi_bch_two_operators_integral_eq A_op B (by omega : 1 ≤ m),
    Nat.factorial_succ, Nat.cast_mul]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hfac]; ring

end TwoOperatorSpecialization

end Papers.arxiv_2607_07692

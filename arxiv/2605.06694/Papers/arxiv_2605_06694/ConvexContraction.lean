module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Sedigheh Barootkoob,
   Hossein Lakzian, "Discontinuity at the fixed point in suprametric spaces", arXiv:2605.06694
   (v1), https://arxiv.org/abs/2605.06694v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06694.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Convex Contractions of Order $m$ in Complete Suprametric Spaces

This module formalizes Section 2 (lines 212–370) of Fabiano, Barootkoob, and Lakzian
(`arXiv:2605.06694v1`):

1. **Convex contractions of order $m$**: `Papers.arxiv_2605_06694.IsConvexContractionOrder`.
2. **Picard iterate geometric-block decay & Cauchyness**:
   `Papers.arxiv_2605_06694.convexContraction_iterate_bound` and
   `Papers.arxiv_2605_06694.convexContraction_isCauchySeq`.
3. **Main fixed point theorem**:
   `Papers.arxiv_2605_06694.convexContraction_fixedPoint` and
   `Papers.arxiv_2605_06694.convexContraction_fixedPoint_of_conditionCK`.
4. **Order-$2$ corollary**:
   `Papers.arxiv_2605_06694.convexContraction_order_two`.
5. **Five-point order-$3$ convex contraction example**:
   `Papers.arxiv_2605_06694.fivePointMetric`, `Papers.arxiv_2605_06694.fivePointMap`, and
   `Papers.arxiv_2605_06694.fivePointConvexExample`.

## Main declarations

- `Papers.arxiv_2605_06694.IsConvexContractionOrder`
- `Papers.arxiv_2605_06694.convexContraction_iterate_bound`
- `Papers.arxiv_2605_06694.convexContraction_isCauchySeq`
- `Papers.arxiv_2605_06694.convexContraction_fixedPoint`
- `Papers.arxiv_2605_06694.convexContraction_fixedPoint_of_conditionCK`
- `Papers.arxiv_2605_06694.convexContraction_order_two`
- `Papers.arxiv_2605_06694.fivePointMetric`, `Papers.arxiv_2605_06694.fivePointMap`,
  `Papers.arxiv_2605_06694.fivePointConvexExample`

## Source correspondence

- `supra-net-nsh.tex`:
  - Lines 212–235: `Papers.arxiv_2605_06694.IsConvexContractionOrder`,
    `Papers.arxiv_2605_06694.convexContraction_fixedPoint`,
    `Papers.arxiv_2605_06694.convexContraction_fixedPoint_of_conditionCK`.
  - Lines 241–267 (Step 1): `Papers.arxiv_2605_06694.convexContraction_iterate_bound`.
  - Lines 273–297 (Step 2): `Papers.arxiv_2605_06694.convexContraction_isCauchySeq`.
  - Lines 347–353 (Example): `Papers.arxiv_2605_06694.fivePointMetric`,
    `Papers.arxiv_2605_06694.fivePointMap`, `Papers.arxiv_2605_06694.fivePointConvexExample`.
  - Lines 358–370: `Papers.arxiv_2605_06694.convexContraction_order_two`.
-/

@[expose] public section

open Filter Function Set Suprametric
open scoped Topology

namespace Papers.arxiv_2605_06694

/-! ### Convex Contractions of Order $m$ -/

section ConvexContractionDef

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is a *convex contraction of order $m$* with weights
$a_0, \dots, a_{m-1} \ge 0$ if $\sum_{i=0}^{m-1} a_i < 1$ and
$d(T^m x, T^m y) \le \sum_{i=0}^{m-1} a_i d(T^i x, T^i y)$ for all $x, y \in X$. -/
def IsConvexContractionOrder (d : X → X → ℝ) (m : ℕ) (a : ℕ → ℝ) (T : X → X) : Prop :=
  (∀ i < m, 0 ≤ a i) ∧ (∑ i ∈ Finset.range m, a i) < 1 ∧
    ∀ x y : X, d (T^[m] x) (T^[m] y) ≤ ∑ i ∈ Finset.range m, a i * d (T^[i] x) (T^[i] y)

/-- Definitional unfolding of `IsConvexContractionOrder`. -/
lemma isConvexContractionOrder_def (d : X → X → ℝ) (m : ℕ) (a : ℕ → ℝ) (T : X → X) :
    IsConvexContractionOrder d m a T =
      ((∀ i < m, 0 ≤ a i) ∧ (∑ i ∈ Finset.range m, a i) < 1 ∧
        ∀ x y : X, d (T^[m] x) (T^[m] y) ≤ ∑ i ∈ Finset.range m, a i * d (T^[i] x) (T^[i] y)) :=
  rfl

/-- Unfolding characterization of `IsConvexContractionOrder`. -/
@[simp, grind =]
lemma isConvexContractionOrder_iff {d : X → X → ℝ} {m : ℕ} {a : ℕ → ℝ} {T : X → X} :
    IsConvexContractionOrder d m a T ↔
      (∀ i < m, 0 ≤ a i) ∧ (∑ i ∈ Finset.range m, a i) < 1 ∧
        ∀ x y : X, d (T^[m] x) (T^[m] y) ≤ ∑ i ∈ Finset.range m, a i * d (T^[i] x) (T^[i] y) :=
  Iff.rfl

/-- Nonnegativity of each weight $a_i$ ($i < m$) in `IsConvexContractionOrder`. -/
lemma IsConvexContractionOrder.coeff_nonneg {d : X → X → ℝ} {m : ℕ} {a : ℕ → ℝ} {T : X → X}
    (h : IsConvexContractionOrder d m a T) {i : ℕ} (hi : i < m) : 0 ≤ a i :=
  h.1 i hi

/-- Nonnegativity of the weight sum $\sum_{i=0}^{m-1} a_i$. -/
lemma IsConvexContractionOrder.sum_nonneg {d : X → X → ℝ} {m : ℕ} {a : ℕ → ℝ} {T : X → X}
    (h : IsConvexContractionOrder d m a T) : 0 ≤ ∑ i ∈ Finset.range m, a i :=
  Finset.sum_nonneg fun i hi ↦ h.1 i (Finset.mem_range.mp hi)

/-- Strict upper bound $\sum_{i=0}^{m-1} a_i < 1$. -/
lemma IsConvexContractionOrder.sum_lt_one {d : X → X → ℝ} {m : ℕ} {a : ℕ → ℝ} {T : X → X}
    (h : IsConvexContractionOrder d m a T) : (∑ i ∈ Finset.range m, a i) < 1 :=
  h.2.1

/-- Contractive inequality for $T^m$. -/
lemma IsConvexContractionOrder.contract {d : X → X → ℝ} {m : ℕ} {a : ℕ → ℝ} {T : X → X}
    (h : IsConvexContractionOrder d m a T) (x y : X) :
    d (T^[m] x) (T^[m] y) ≤ ∑ i ∈ Finset.range m, a i * d (T^[i] x) (T^[i] y) :=
  h.2.2 x y

end ConvexContractionDef

/-! ### Step 1 & Step 2: Successive Iterate Bounds and Cauchyness -/

section IterateBounds

variable {X : Type*}

private lemma tendsto_nat_div_const_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ n / m) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b * m, fun n hn ↦ ?_⟩
  calc
    b = (b * m) / m := (Nat.mul_div_cancel b hm).symm
    _ ≤ n / m := Nat.div_le_div_right hn

/-- Step 1 of Theorem `\ref{t20}`: for an order-$m$ ($m \ge 1$) convex contraction $T$ on a
suprametric space $(X, d)$, successive Picard distances satisfy
$d(T^n x_0, T^{n+1} x_0) \le \alpha^{\lfloor n/m \rfloor} \mu$ and tend to $0$. -/
theorem convexContraction_iterate_bound {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} {T : X → X} (hT : IsConvexContractionOrder d m a T)
    (x₀ : X) :
    let α := ∑ i ∈ Finset.range m, a i
    let μ := ∑ i ∈ Finset.range m, d (T^[i] x₀) (T^[i + 1] x₀)
    (∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ α ^ (n / m) * μ) ∧
      Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0) := by
  dsimp only
  set α : ℝ := ∑ i ∈ Finset.range m, a i
  set μ : ℝ := ∑ i ∈ Finset.range m, d (T^[i] x₀) (T^[i + 1] x₀)
  have hα0 : 0 ≤ α := hT.sum_nonneg
  have hα1 : α < 1 := hT.sum_lt_one
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ hd.nonneg _ _
  have hbound : ∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ α ^ (n / m) * μ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hnm : n < m
      · rw [Nat.div_eq_of_lt hnm, pow_zero, one_mul]
        exact Finset.single_le_sum (fun i _ ↦ hd.nonneg (T^[i] x₀) (T^[i + 1] x₀))
          (Finset.mem_range.mpr hnm)
      · have hle_mn : m ≤ n := Nat.not_lt.mp hnm
        rcases Nat.exists_eq_add_of_le hle_mn with ⟨k, rfl⟩
        have hstep1 : T^[m + k] x₀ = T^[m] (T^[k] x₀) := Function.iterate_add_apply T m k x₀
        have hstep2 : T^[m + k + 1] x₀ = T^[m] (T^[k + 1] x₀) := by
          rw [Nat.add_assoc]
          exact Function.iterate_add_apply T m (k + 1) x₀
        have hdiv : (m + k) / m = k / m + 1 := by
          rw [Nat.add_comm]
          exact Nat.add_div_right k hm
        calc
          d (T^[m + k] x₀) (T^[m + k + 1] x₀)
              = d (T^[m] (T^[k] x₀)) (T^[m] (T^[k + 1] x₀)) := by rw [hstep1, hstep2]
          _ ≤ ∑ i ∈ Finset.range m, a i * d (T^[i] (T^[k] x₀)) (T^[i] (T^[k + 1] x₀)) :=
              hT.contract (T^[k] x₀) (T^[k + 1] x₀)
          _ = ∑ i ∈ Finset.range m, a i * d (T^[k + i] x₀) (T^[k + i + 1] x₀) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
                Nat.add_comm i k, Nat.add_comm i (k + 1), Nat.add_right_comm]
          _ ≤ ∑ i ∈ Finset.range m, a i * (α ^ (k / m) * μ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have him : i < m := Finset.mem_range.mp hi
              have hlt : k + i < m + k := by omega
              have hih : d (T^[k + i] x₀) (T^[k + i + 1] x₀) ≤ α ^ ((k + i) / m) * μ :=
                ih (k + i) hlt
              have hpow : α ^ ((k + i) / m) ≤ α ^ (k / m) :=
                pow_le_pow_of_le_one hα0 hα1.le (Nat.div_le_div_right (Nat.le_add_right k i))
              exact mul_le_mul_of_nonneg_left
                (hih.trans (mul_le_mul_of_nonneg_right hpow hμ0)) (hT.coeff_nonneg him)
          _ = (∑ i ∈ Finset.range m, a i) * (α ^ (k / m) * μ) := (Finset.sum_mul _ _ _).symm
          _ = α ^ ((m + k) / m) * μ := by
              rw [hdiv, pow_succ']
              ring
  refine ⟨hbound, ?_⟩
  have hlim_rhs : Tendsto (fun n : ℕ ↦ α ^ (n / m) * μ) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ α ^ (n / m)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).comp (tendsto_nat_div_const_atTop hm)
    simpa using hpow0.mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun n ↦ hd.nonneg _ _) hbound

private lemma suprametric_prod_one_add_ge {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (u : ℕ → X) (n p : ℕ) :
    1 + ρ * d (u n) (u (n + p)) ≤
      ∏ k ∈ Finset.Ico n (n + p), (1 + ρ * d (u k) (u (k + 1))) := by
  induction p with
  | zero =>
    simp [hd.self]
  | succ p ih =>
    rw [Nat.add_succ, Finset.prod_Ico_succ_top (Nat.le_add_right n p)]
    have htri := hd.triangle (u n) (u (n + p + 1)) (u (n + p))
    have hnn : 0 ≤ 1 + ρ * d (u (n + p)) (u (n + p + 1)) := by
      have : 0 ≤ ρ * d (u (n + p)) (u (n + p + 1)) :=
        mul_nonneg hd.rho_nonneg (hd.nonneg _ _)
      linarith
    calc
      1 + ρ * d (u n) (u (n + p + 1))
          ≤ 1 + ρ * (d (u n) (u (n + p)) + d (u (n + p)) (u (n + p + 1)) +
              ρ * d (u n) (u (n + p)) * d (u (n + p)) (u (n + p + 1))) := by
            nlinarith [hd.rho_nonneg]
      _ = (1 + ρ * d (u n) (u (n + p))) * (1 + ρ * d (u (n + p)) (u (n + p + 1))) := by ring
      _ ≤ (∏ k ∈ Finset.Ico n (n + p), (1 + ρ * d (u k) (u (k + 1)))) *
            (1 + ρ * d (u (n + p)) (u (n + p + 1))) :=
          mul_le_mul_of_nonneg_right ih hnn

private lemma prod_one_add_le_exp_sum {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (s : Finset ℕ) :
    ∏ k ∈ s, (1 + ρ * f k) ≤ Real.exp (ρ * ∑ k ∈ s, f k) := by
  rw [Finset.mul_sum, Real.exp_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hnn : 0 ≤ ∏ k ∈ s, (1 + ρ * f k) :=
      Finset.prod_nonneg fun k _ ↦ by linarith [mul_nonneg hρ (hf k)]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (ρ * f a)]) ih hnn (Real.exp_nonneg _)

private lemma sum_Ico_block_div_pow {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (q K : ℕ) :
    ∑ k ∈ Finset.Ico (q * m) ((q + K) * m), α ^ (k / m) =
      ∑ r ∈ Finset.range K, (m : ℝ) * α ^ (q + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hle1 : q * m ≤ (q + K) * m := Nat.mul_le_mul_right m (Nat.le_add_right q K)
    have hle2 : (q + K) * m ≤ (q + K) * m + m := Nat.le_add_right _ _
    have hsplit : (q + (K + 1)) * m = (q + K) * m + m := by ring
    rw [hsplit, ← Finset.sum_Ico_consecutive _ hle1 hle2, ih, Finset.sum_range_succ,
      Finset.sum_Ico_eq_sum_range]
    have hblock :
        ∑ x ∈ Finset.range ((q + K) * m + m - (q + K) * m), α ^ (((q + K) * m + x) / m) =
          (m : ℝ) * α ^ (q + K) := by
      rw [Nat.add_sub_cancel_left]
      have hconst : ∀ x ∈ Finset.range m, α ^ (((q + K) * m + x) / m) = α ^ (q + K) := by
        intro x hx
        have hxm : x < m := Finset.mem_range.mp hx
        have hdiv : ((q + K) * m + x) / m = q + K := by
          rw [Nat.mul_comm (q + K) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hxm, Nat.add_zero]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hblock]

private lemma sum_Ico_div_pow_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (n p : ℕ) :
    ∑ k ∈ Finset.Ico n (n + p), α ^ (k / m) ≤ α ^ (n / m) * ((m : ℝ) / (1 - α)) := by
  have hsub : Finset.Ico n (n + p) ⊆ Finset.Ico ((n / m) * m) ((n / m + (p + 1)) * m) := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨(Nat.div_mul_le_self n m).trans hk.1, ?_⟩
    have hlt1 : n < (n / m + 1) * m := by
      have := Nat.lt_mul_div_succ n hm
      rwa [Nat.mul_comm] at this
    have hle2 : p ≤ p * m := Nat.le_mul_of_pos_right p hm
    have hmul : (n / m + (p + 1)) * m = (n / m + 1) * m + p * m := by ring
    omega
  have h1 : ∑ k ∈ Finset.Ico n (n + p), α ^ (k / m) ≤
      ∑ k ∈ Finset.Ico ((n / m) * m) ((n / m + (p + 1)) * m), α ^ (k / m) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ pow_nonneg hα0 _
  rw [sum_Ico_block_div_pow hm α (n / m) (p + 1)] at h1
  have hgeom : ∑ r ∈ Finset.range (p + 1), α ^ r ≤ 1 / (1 - α) := by
    rw [geom_sum_eq hα1.ne]
    have hrew : (α ^ (p + 1) - 1) / (α - 1) = (1 - α ^ (p + 1)) / (1 - α) := by
      rw [← neg_div_neg_eq]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hα0 (p + 1)]) (by linarith)
  calc
    ∑ k ∈ Finset.Ico n (n + p), α ^ (k / m)
        ≤ ∑ r ∈ Finset.range (p + 1), (m : ℝ) * α ^ (n / m + r) := h1
    _ = ((m : ℝ) * α ^ (n / m)) * ∑ r ∈ Finset.range (p + 1), α ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_add]
        ring
    _ ≤ ((m : ℝ) * α ^ (n / m)) * (1 / (1 - α)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hα0 _))
    _ = α ^ (n / m) * ((m : ℝ) / (1 - α)) := by ring

/-- Step 2 of Theorem `\ref{t20}`: for an order-$m$ ($m \ge 1$) convex contraction $T$ on a
suprametric space $(X, d)$ and any $x_0 \in X$, the Picard sequence $(T^n x_0)$ is $d$-Cauchy. -/
theorem convexContraction_isCauchySeq {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} {T : X → X} (hT : IsConvexContractionOrder d m a T)
    (x₀ : X) :
    IsCauchySeq d (fun n ↦ T^[n] x₀) := by
  intro ε hε
  set α : ℝ := ∑ i ∈ Finset.range m, a i
  set μ : ℝ := ∑ i ∈ Finset.range m, d (T^[i] x₀) (T^[i + 1] x₀)
  have hα0 : 0 ≤ α := hT.sum_nonneg
  have hα1 : α < 1 := hT.sum_lt_one
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ hd.nonneg _ _
  have hiter : ∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ α ^ (n / m) * μ :=
    (convexContraction_iterate_bound hd hm hT x₀).1
  set C : ℝ := ((m : ℝ) / (1 - α)) * μ
  have hC0 : 0 ≤ C :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg m) (by linarith)) hμ0
  have hsum_bound : ∀ n p : ℕ,
      ∑ k ∈ Finset.Ico n (n + p), d (T^[k] x₀) (T^[k + 1] x₀) ≤ α ^ (n / m) * C := by
    intro n p
    calc
      ∑ k ∈ Finset.Ico n (n + p), d (T^[k] x₀) (T^[k + 1] x₀)
          ≤ ∑ k ∈ Finset.Ico n (n + p), α ^ (k / m) * μ :=
            Finset.sum_le_sum fun k _ ↦ hiter k
      _ = (∑ k ∈ Finset.Ico n (n + p), α ^ (k / m)) * μ := (Finset.sum_mul _ _ _).symm
      _ ≤ (α ^ (n / m) * ((m : ℝ) / (1 - α))) * μ :=
            mul_le_mul_of_nonneg_right (sum_Ico_div_pow_le hm hα0 hα1 n p) hμ0
      _ = α ^ (n / m) * C := by dsimp [C]; ring
  have hpow0 : Tendsto (fun n : ℕ ↦ α ^ (n / m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).comp (tendsto_nat_div_const_atTop hm)
  by_cases hρ0 : ρ = 0
  · have hmetric : IsSuprametric 0 d := hρ0 ▸ hd
    rcases isSuprametric_zero_iff.mp hmetric with ⟨_, _, hsymm, htri⟩
    have hlim : Tendsto (fun n : ℕ ↦ α ^ (n / m) * C) atTop (𝓝 0) := by
      simpa using hpow0.mul tendsto_const_nhds
    rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨N, hN⟩
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [hsymm]; exact this j hj i hi (le_of_not_ge hij)
    rcases Nat.exists_eq_add_of_le hij with ⟨p, rfl⟩
    have htri_sum : ∀ q : ℕ,
        d (T^[i] x₀) (T^[i + q] x₀) ≤ ∑ k ∈ Finset.Ico i (i + q), d (T^[k] x₀) (T^[k + 1] x₀) := by
      intro q
      induction q with
      | zero => simp [hmetric.self]
      | succ q ihq =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right i q)]
        have hstep := htri (T^[i] x₀) (T^[i + q + 1] x₀) (T^[i + q] x₀)
        linarith
    have hnn : 0 ≤ α ^ (i / m) * C := mul_nonneg (pow_nonneg hα0 _) hC0
    have hlt := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact ((htri_sum p).trans (hsum_bound i p)).trans_lt hlt
  · have hρpos : 0 < ρ := lt_of_le_of_ne hd.rho_nonneg (Ne.symm hρ0)
    have hlim : Tendsto (fun n : ℕ ↦ (Real.exp (ρ * (α ^ (n / m) * C)) - 1) / ρ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ρ * (α ^ (n / m) * C)) atTop (𝓝 (ρ * (0 * C))) :=
        tendsto_const_nhds.mul (hpow0.mul tendsto_const_nhds)
      simp only [zero_mul, mul_zero] at h1
      have h2 : Tendsto (fun n : ℕ ↦ (Real.exp (ρ * (α ^ (n / m) * C)) - 1) / ρ) atTop
          (𝓝 ((Real.exp 0 - 1) / ρ)) :=
        (((Real.continuous_exp.tendsto 0).comp h1).sub tendsto_const_nhds).div_const ρ
      simpa using h2
    rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨N, hN⟩
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [hd.symm]; exact this j hj i hi (le_of_not_ge hij)
    rcases Nat.exists_eq_add_of_le hij with ⟨p, rfl⟩
    have hexp_bound : 1 + ρ * d (T^[i] x₀) (T^[i + p] x₀) ≤
        Real.exp (ρ * (α ^ (i / m) * C)) := by
      calc
        1 + ρ * d (T^[i] x₀) (T^[i + p] x₀)
            ≤ ∏ k ∈ Finset.Ico i (i + p), (1 + ρ * d (T^[k] x₀) (T^[k + 1] x₀)) :=
              suprametric_prod_one_add_ge hd (fun n ↦ T^[n] x₀) i p
        _ ≤ Real.exp (ρ * ∑ k ∈ Finset.Ico i (i + p), d (T^[k] x₀) (T^[k + 1] x₀)) :=
              prod_one_add_le_exp_sum hd.rho_nonneg (fun k ↦ hd.nonneg _ _) _
        _ ≤ Real.exp (ρ * (α ^ (i / m) * C)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum_bound i p) hd.rho_nonneg)
    have hd_bound : d (T^[i] x₀) (T^[i + p] x₀) ≤
        (Real.exp (ρ * (α ^ (i / m) * C)) - 1) / ρ := by
      rw [le_div_iff₀ hρpos]
      linarith
    have hexp1 : 1 ≤ Real.exp (ρ * (α ^ (i / m) * C)) :=
      Real.one_le_exp (mul_nonneg hd.rho_nonneg (mul_nonneg (pow_nonneg hα0 _) hC0))
    have hnn : 0 ≤ (Real.exp (ρ * (α ^ (i / m) * C)) - 1) / ρ :=
      div_nonneg (by linarith) hρpos.le
    have hlt := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact hd_bound.trans_lt hlt

end IterateBounds

/-! ### Steps 3–5: Fixed Point Theorem and Order-2 Corollary -/

section FixedPointTheorem

variable {X : Type*}

/-- Theorem `\ref{t20}`: on a nonempty complete suprametric space $(X, d)$, every convex
contraction $T : X \to X$ of order $m \ge 1$ satisfying at least one of:
(i) $k$-continuity for some $k$,
(ii) $T$-orbital lower semicontinuity of $\mathfrak{D}(x) = d(x, T x)$ at every $x_0 \in X$, or
(iii) condition $(C)$ along the orbit of every $x_0 \in X$,
possesses a unique fixed point $x^* \in X$, and the Picard sequence $(T^n x_0)$ converges to $x^*$
for every $x_0 \in X$. -/
theorem convexContraction_fixedPoint [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    {T : X → X} (hT : IsConvexContractionOrder d m a T)
    (hcond : (∃ k, IsKContinuous d k T) ∨
      (∀ x₀, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∀ x₀, SatisfiesConditionCAt d T x₀)) :
    ∃! xstar : X, T xstar = xstar ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ T^[n] x₀) xstar := by
  have hexists : ∀ x₀ : X, ∃ xstar : X,
      T xstar = xstar ∧ ConvergesTo d (fun n ↦ T^[n] x₀) xstar := by
    intro x₀
    rcases hcomp _ (convexContraction_isCauchySeq hd hm hT x₀) with ⟨xstar, hxstar⟩
    refine ⟨xstar, ?_, hxstar⟩
    have hdisp0 : Tendsto (fun n ↦ disp d T (T^[n] x₀)) atTop (𝓝 0) := by
      have h1 := (convexContraction_iterate_bound hd hm hT x₀).2
      have heq : (fun n ↦ disp d T (T^[n] x₀)) = (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) := by
        ext n
        rw [disp_apply, Function.iterate_succ_apply']
      rwa [heq]
    rcases hcond with ⟨k, hk⟩ | hlsc | hc
    · have h1 : ConvergesTo d (fun n ↦ T^[k - 1] (T^[n] x₀)) xstar := by
        have heq : (fun n ↦ T^[k - 1] (T^[n] x₀)) = (fun n ↦ T^[n + (k - 1)] x₀) := by
          ext n
          rw [← Function.iterate_add_apply, Nat.add_comm]
        rw [heq]
        exact hxstar.shift (k - 1)
      have h2 : ConvergesTo d (fun n ↦ T^[k] (T^[n] x₀)) (T xstar) :=
        hk.2 (fun n ↦ T^[n] x₀) xstar h1
      have h3 : ConvergesTo d (fun n ↦ T^[k] (T^[n] x₀)) xstar := by
        have heq : (fun n ↦ T^[k] (T^[n] x₀)) = (fun n ↦ T^[n + k] x₀) := by
          ext n
          rw [← Function.iterate_add_apply, Nat.add_comm]
        rw [heq]
        exact hxstar.shift k
      exact hd.convergesTo_unique h2 h3
    · exact satisfiesConditionCAt_of_orbitallyLsc hd (hlsc x₀)
        (fun n ↦ T^[n] x₀) xstar (iterate_mem_orbitSet T x₀) hxstar hdisp0
    · exact hc x₀ (fun n ↦ T^[n] x₀) xstar (iterate_mem_orbitSet T x₀) hxstar hdisp0
  have hunique : ∀ x y : X, T x = x → T y = y → x = y := by
    intro x y hx hy
    by_contra hxy
    have hpos : 0 < d x y := hd.pos_of_ne hxy
    set α : ℝ := ∑ i ∈ Finset.range m, a i
    have hle : d x y ≤ α * d x y := by
      calc
        d x y = d (T^[m] x) (T^[m] y) := by
          rw [Function.iterate_fixed hx m, Function.iterate_fixed hy m]
        _ ≤ ∑ i ∈ Finset.range m, a i * d (T^[i] x) (T^[i] y) := hT.contract x y
        _ = ∑ i ∈ Finset.range m, a i * d x y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Function.iterate_fixed hx i, Function.iterate_fixed hy i]
        _ = α * d x y := (Finset.sum_mul _ _ _).symm
    have hα1 : α < 1 := hT.sum_lt_one
    nlinarith
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases hexists x₀ with ⟨xstar, hfix, _⟩
  refine ⟨xstar, ⟨hfix, fun y₀ ↦ ?_⟩, fun y ⟨hyfix, _⟩ ↦ hunique y xstar hyfix hfix⟩
  rcases hexists y₀ with ⟨ystar, hyfix, hyconv⟩
  rwa [hunique ystar xstar hyfix hfix] at hyconv

/-- Variant of Theorem `\ref{t20}` replacing condition $(C)$ at every $x_0$ in disjunct (iii)
with condition $(C; k)$ for some $k \ge 0$. -/
theorem convexContraction_fixedPoint_of_conditionCK [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    {T : X → X} (hT : IsConvexContractionOrder d m a T)
    (hcond : (∃ k, IsKContinuous d k T) ∨
      (∀ x₀, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k, SatisfiesConditionCK d k T)) :
    ∃! xstar : X, T xstar = xstar ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ T^[n] x₀) xstar := by
  refine convexContraction_fixedPoint hd hcomp hm hT ?_
  rcases hcond with h1 | h2 | ⟨k, hck⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr fun x₀ ↦ satisfiesConditionCAt_of_conditionCK hd hck x₀)

/-- Corollary `\ref{c200}`: specialization of Theorem `\ref{t20}` to $m = 2$ with
$d(T^2 x, T^2 y) \le a_1 d(T x, T y) + a_2 d(x, y)$ ($a_1, a_2 \ge 0$, $a_1 + a_2 < 1$) under
(i) $k$-continuity, (ii) $T$-orbital lower semicontinuity of $\mathfrak{D}$, or
(iii) condition $(C; k)$. -/
theorem convexContraction_order_two [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ < 1) {T : X → X}
    (hT : ∀ x y : X, d (T^[2] x) (T^[2] y) ≤ a₁ * d (T x) (T y) + a₂ * d x y)
    (hcond : (∃ k, IsKContinuous d k T) ∨
      (∀ x₀, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k, SatisfiesConditionCK d k T)) :
    ∃! u : X, T u = u ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ T^[n] x₀) u := by
  let a : ℕ → ℝ := fun i ↦ if i = 0 then a₂ else if i = 1 then a₁ else 0
  have hconv : IsConvexContractionOrder d 2 a T := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp [a, ha₁, ha₂]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
      norm_num
      linarith
    · intro x y
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Function.iterate_zero, id_eq, Function.iterate_one, a]
      norm_num
      have hxy := hT x y
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hxy
      linarith
  exact convexContraction_fixedPoint_of_conditionCK hd hcomp (by decide) hconv hcond

end FixedPointTheorem

/-! ### Five-Point Order-3 Convex Contraction Example (Lines 347–353) -/

section FivePointExample

/-- Five-point metric $d_1$ on $X = \{x, y, z, w, t\} \simeq \mathrm{Fin}\ 5$
(`0=x, 1=y, 2=z, 3=w, 4=t`) from the example on lines 347–353 of `supra-net-nsh.tex`:
$d_1(p, p) = 0$, $d_1(x, \xi) = d_1(w, t) = \ln 2$, $d_1(z, w) = d_1(z, t) = \ln 3$, and
$d_1(y, z) = d_1(y, w) = d_1(y, t) = \ln 4$. -/
noncomputable def fivePointMetric (p q : Fin 5) : ℝ :=
  if p = q then 0
  else if p = 0 ∨ q = 0 ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) then Real.log 2
  else if (p = 2 ∧ (q = 3 ∨ q = 4)) ∨ (q = 2 ∧ (p = 3 ∨ p = 4)) then Real.log 3
  else Real.log 4

/-- Definitional unfolding of `fivePointMetric`. -/
lemma fivePointMetric_def :
    fivePointMetric = fun p q : Fin 5 ↦
      if p = q then 0
      else if p = 0 ∨ q = 0 ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) then Real.log 2
      else if (p = 2 ∧ (q = 3 ∨ q = 4)) ∨ (q = 2 ∧ (p = 3 ∨ p = 4)) then Real.log 3
      else Real.log 4 :=
  rfl

/-- Pointwise evaluation of `fivePointMetric`. -/
@[simp, grind =]
lemma fivePointMetric_apply (p q : Fin 5) :
    fivePointMetric p q =
      if p = q then 0
      else if p = 0 ∨ q = 0 ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) then Real.log 2
      else if (p = 2 ∧ (q = 3 ∨ q = 4)) ∨ (q = 2 ∧ (p = 3 ∨ p = 4)) then Real.log 3
      else Real.log 4 :=
  rfl

private lemma fivePointMetric_nonneg (p q : Fin 5) : 0 ≤ fivePointMetric p q := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  fin_cases p <;> fin_cases q <;> simp [fivePointMetric_apply, h2, h3, h4]

private lemma fivePointMetric_le_log_four (p q : Fin 5) : fivePointMetric p q ≤ Real.log 4 := by
  have h04 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  fin_cases p <;> fin_cases q <;> simp [fivePointMetric_apply, h04, h24, h34]

private lemma log_two_le_fivePointMetric {p q : Fin 5} (hpq : p ≠ q) :
    Real.log 2 ≤ fivePointMetric p q := by
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  fin_cases p <;> fin_cases q <;> simp_all [fivePointMetric_apply]

/-- `fivePointMetric` defines a metric (`IsSuprametric 0`) on `Fin 5`. -/
theorem isSuprametric_zero_fivePointMetric : IsSuprametric 0 fivePointMetric := by
  rw [isSuprametric_zero_iff]
  refine ⟨fivePointMetric_nonneg, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      by_contra hpq
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith [log_two_le_fivePointMetric hpq]
    · rintro rfl
      simp [fivePointMetric_apply]
  · intro p q
    fin_cases p <;> fin_cases q <;> simp [fivePointMetric_apply]
  · intro p q r
    by_cases hpq : p = q
    · subst hpq
      have h0 : fivePointMetric p p = 0 := by simp [fivePointMetric_apply]
      linarith [fivePointMetric_nonneg p r, fivePointMetric_nonneg r p]
    by_cases hpr : p = r
    · subst hpr
      simp [fivePointMetric_apply]
    by_cases hrq : r = q
    · subst hrq
      simp [fivePointMetric_apply]
    have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [fivePointMetric_le_log_four p q, log_two_le_fivePointMetric hpr,
      log_two_le_fivePointMetric hrq]

private lemma expSubOneDist_fivePointMetric_ge {α : ℝ} (hα : 0 < α) {p q : Fin 5}
    (hpq : p ≠ q) : α ≤ expSubOneDist α fivePointMetric p q := by
  have hexp : (2 : ℝ) ≤ Real.exp (fivePointMetric p q) := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (fivePointMetric p q) :=
          Real.exp_le_exp.mpr (log_two_le_fivePointMetric hpq)
  rw [expSubOneDist_apply]
  nlinarith

/-- Self-mapping $T : \mathrm{Fin}\ 5 \to \mathrm{Fin}\ 5$ from the example on lines 347–353 of
`supra-net-nsh.tex`: $T(0)=1, T(1)=2, T(2)=3, T(3)=3, T(4)=1$. -/
def fivePointMap : Fin 5 → Fin 5
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 3
  | 4 => 1

/-- Definitional unfolding of `fivePointMap`. -/
lemma fivePointMap_def :
    fivePointMap = fun p : Fin 5 ↦
      match p with
      | 0 => 1
      | 1 => 2
      | 2 => 3
      | 3 => 3
      | 4 => 1 := by
  ext p
  fin_cases p <;> rfl

/-- Pointwise evaluation of `fivePointMap`. -/
@[simp, grind =]
lemma fivePointMap_apply (p : Fin 5) :
    fivePointMap p =
      match p with
      | 0 => 1
      | 1 => 2
      | 2 => 3
      | 3 => 3
      | 4 => 1 := by
  fin_cases p <;> rfl

private lemma fivePointMap_iterate_three (p : Fin 5) : fivePointMap^[3] p = 3 := by
  fin_cases p <;> rfl

/-- Five-point example (`supra-net-nsh.tex`, lines 347–353): for every $\alpha > 0$,
$d(\xi, \eta) = \alpha (e^{d_1(\xi, \eta)} - 1)$ defines a complete suprametric space on
`Fin 5` with constant $1 / \alpha$, $T$ satisfies the convex contraction condition of order $3$
for all $\alpha_0, \alpha_1, \alpha_2 \ge 0$ with $\alpha_0 + \alpha_1 + \alpha_2 < 1$, and
$3$ ($w$) is the unique fixed point of $T$. -/
theorem fivePointConvexExample {α : ℝ} (hα : 0 < α) :
    let d := expSubOneDist α fivePointMetric
    IsSuprametric (1 / α) d ∧ IsComplete d ∧
      (∀ a : ℕ → ℝ, (∀ i < 3, 0 ≤ a i) → (∑ i ∈ Finset.range 3, a i) < 1 →
        IsConvexContractionOrder d 3 a fivePointMap) ∧
      (∃! w : Fin 5, fivePointMap w = w ∧
        ∀ x₀ : Fin 5, ConvergesTo d (fun n ↦ fivePointMap^[n] x₀) w) ∧
      fivePointMap 3 = 3 := by
  dsimp only
  set d := expSubOneDist α fivePointMetric
  have hd : IsSuprametric (1 / α) d :=
    isSuprametric_expSubOneDist hα isSuprametric_zero_fivePointMetric
  have hcomp : IsComplete d := by
    intro u hu
    rcases hu α hα with ⟨N, hN⟩
    have hconst : ∀ n ≥ N, u n = u N := by
      intro n hn
      by_contra hne
      have hlt : d (u n) (u N) < α := hN n hn N le_rfl
      linarith [expSubOneDist_fivePointMetric_ge hα hne]
    refine ⟨u N, ?_⟩
    rw [hd.convergesTo_iff_eps]
    intro ε hε
    exact ⟨N, fun n hn ↦ by rw [hconst n hn, hd.self]; exact hε⟩
  have hconv : ∀ a : ℕ → ℝ, (∀ i < 3, 0 ≤ a i) → (∑ i ∈ Finset.range 3, a i) < 1 →
      IsConvexContractionOrder d 3 a fivePointMap := by
    intro a ha0 hsum
    refine ⟨ha0, hsum, fun p q ↦ ?_⟩
    rw [fivePointMap_iterate_three p, fivePointMap_iterate_three q, hd.self]
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (ha0 i (Finset.mem_range.mp hi)) (hd.nonneg _ _)
  have hkcont : IsKContinuous d 1 fivePointMap := by
    refine ⟨le_rfl, fun y z hy ↦ ?_⟩
    rw [hd.convergesTo_iff_eps] at hy ⊢
    intro ε hε
    rcases hy α hα with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hyn : y n = z := by
      by_contra hne
      have hlt : d (y n) z < α := by simpa using hN n hn
      linarith [expSubOneDist_fivePointMetric_ge hα hne]
    simp only [Function.iterate_one, hyn, hd.self, hε]
  have hzero : IsConvexContractionOrder d 3 (fun _ ↦ 0) fivePointMap :=
    hconv (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (by simp)
  have hfp := convexContraction_fixedPoint hd hcomp (by decide) hzero (Or.inl ⟨1, hkcont⟩)
  exact ⟨hd, hcomp, hconv, hfp, rfl⟩

end FivePointExample

end Papers.arxiv_2605_06694

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Optimal Transport Metrics Framework for Mann Iterations

This module formalizes Mann fixed-point iterations on convex subsets of general normed spaces and
the nested finite optimal-transport metrics framework from Lee, Woo, and Ryu, *M-duality in
fixed-point problems for general normed spaces* (`arXiv:2609.08151v1`).

Given nonnegative row-stochastic weights $\{m^n_i\}_{0 \le i \le n \le N}$ and an $\ell$-Lipschitz
self-map $\mathbb{T} : \mathcal{B} \to \mathcal{B}$ on a convex set $\mathcal{B} \subseteq X$, the
Mann iteration defines $x^n = \sum_{i=0}^n m^n_i \mathbb{T} x^{i-1}$ with $\mathbb{T} x^{-1} = x^0$.
Bridging row-to-row transport plans to `TauCeti.TransportMatrix` and finite Kantorovich duality
(`TauCeti.exists_cost_eq_finiteDualValue`), we prove primal attainment, strong duality, the
recursive optimal-transport bounds $\|x^i - x^j\| \le \kappa d_{i,j}$ and
$\|\mathbb{T} x^N - x^N\| \le \kappa R_N$, the metric axioms and `MetricSpace` structure of
$d_{i,j}$ on $\{-1, 0, \dots, N\}$, and the existence of optimal plans with
$z_{k,k} = \min\{m^i_k, m^j_k\}$.

## Main declarations

- `IsMannCoeffs`, `IsStrictMannCoeffs`, `IsMonotoneMann`, `IsSimpleOTMann`,
  `isSimpleOTMann_of_half_le_diag`.
- `IsLipschitzSelfMap`, `mannIter`, `mannStepEval`, `mannIter_mem`, `mannStepEval_mem`, `mannKappa`,
  `mannKappa_le_of_fixedPoint`, `mannKappa_le_of_isBounded_image`,
  `mannKappa_le_diam_of_isBounded`.
- `IsMannPlan`, `mannOTDist`, `mannResidualBound`, `exists_isMannPlan_mannOTDist`,
  `mannOTDist_le_of_isMannPlan`, `dual_le_mannOTDist`, `exists_dual_eq_mannOTDist`.
- `norm_mannIter_sub_le`, `norm_map_mannIter_sub_le`, `norm_mannIter_sub_map_le`.
- `mannOTDist_nonneg`, `mannOTDist_self`, `mannOTDist_comm`, `mannOTDist_triangle`,
  `mannOTDist_pos_of_ne`, `MannOTSpace`, `mannOTMetricSpace`.
- `exists_isMannPlan_diag_min`, `mannOTDist_zero_left`, `mannOTDist_zero_right`,
  `mannOTDist_zero_one`.

## Source correspondence

- `\label{assum:montone}`: `IsMonotoneMann`.
- `\label{assum:sim}`: `IsSimpleOTMann`, `isSimpleOTMann_of_half_le_diag`.
- `\label{fact:1}`: `norm_mannIter_sub_le`, `norm_map_mannIter_sub_le`, `norm_mannIter_sub_map_le`.
- `\label{metric}`: `mannOTDist_nonneg`, `mannOTDist_self`, `mannOTDist_comm`,
  `mannOTDist_triangle`, `mannOTDist_pos_of_ne`, `mannOTDist_eq_zero_iff`, `mannOTMetricSpace`.
- `\label{sim_opt}`: `exists_isMannPlan_diag_min`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_08151

/-! ### 1. Mann coefficient assumptions -/

section MannCoeffs

variable {N : ℕ} {m : ℕ → ℕ → ℝ}

/-- Triangular array of nonnegative Mann averaging weights `{m n i}_{0 ≤ i ≤ n ≤ N}` whose rows
sum to `1`. -/
def IsMannCoeffs (N : ℕ) (m : ℕ → ℕ → ℝ) : Prop :=
  (∀ n ≤ N, ∀ i ≤ n, 0 ≤ m n i) ∧ ∀ n ≤ N, ∑ i ∈ Finset.range (n + 1), m n i = 1

@[simp, grind =] theorem isMannCoeffs_iff :
    IsMannCoeffs N m ↔
      (∀ n ≤ N, ∀ i ≤ n, 0 ≤ m n i) ∧ ∀ n ≤ N, ∑ i ∈ Finset.range (n + 1), m n i = 1 := Iff.rfl

/-- Every Mann weight `m n i` with `i ≤ n ≤ N` is nonnegative. -/
theorem IsMannCoeffs.nonneg (hm : IsMannCoeffs N m) {n i : ℕ} (hn : n ≤ N) (hi : i ≤ n) :
    0 ≤ m n i := hm.1 n hn i hi
/-- Every row `n ≤ N` of a Mann coefficient array sums to `1`. -/
theorem IsMannCoeffs.sum_eq_one (hm : IsMannCoeffs N m) {n : ℕ} (hn : n ≤ N) :
    ∑ i ∈ Finset.range (n + 1), m n i = 1 := hm.2 n hn
/-- For any Mann coefficient array, the initial weight satisfies `m 0 0 = 1`. -/
theorem IsMannCoeffs.zero_zero (hm : IsMannCoeffs N m) : m 0 0 = 1 := by
  simpa using hm.sum_eq_one (Nat.zero_le N)

/-- Every Mann weight `m n i` with `i ≤ n ≤ N` is bounded above by `1`. -/
theorem IsMannCoeffs.le_one (hm : IsMannCoeffs N m) {n i : ℕ} (hn : n ≤ N) (hi : i ≤ n) :
    m n i ≤ 1 := by
  rw [← hm.sum_eq_one hn]
  exact Finset.single_le_sum (fun _ hj ↦ hm.nonneg hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Restricting the horizon from `N` to `M ≤ N` preserves `IsMannCoeffs`. -/
theorem IsMannCoeffs.mono {M N : ℕ} {m : ℕ → ℕ → ℝ} (hMN : M ≤ N) (hm : IsMannCoeffs N m) :
    IsMannCoeffs M m :=
  ⟨fun _ hn _ hi ↦ hm.nonneg (hn.trans hMN) hi, fun _ hn ↦ hm.sum_eq_one (hn.trans hMN)⟩

/-- Mann averaging weights with strictly positive diagonal entries `0 < m n n` for all `n ≤ N`. -/
def IsStrictMannCoeffs (N : ℕ) (m : ℕ → ℕ → ℝ) : Prop := IsMannCoeffs N m ∧ ∀ n ≤ N, 0 < m n n

@[simp, grind =] theorem isStrictMannCoeffs_iff :
    IsStrictMannCoeffs N m ↔ IsMannCoeffs N m ∧ ∀ n ≤ N, 0 < m n n := Iff.rfl

/-- Strict Mann weights satisfy `IsMannCoeffs`. -/
theorem IsStrictMannCoeffs.isMannCoeffs (hm : IsStrictMannCoeffs N m) : IsMannCoeffs N m := hm.1
/-- Strict Mann weights have positive diagonal entries `0 < m n n` for `n ≤ N`. -/
theorem IsStrictMannCoeffs.diag_pos (hm : IsStrictMannCoeffs N m) {n : ℕ} (hn : n ≤ N) :
    0 < m n n := hm.2 n hn
/-- Restricting the horizon from `N` to `M ≤ N` preserves `IsStrictMannCoeffs`. -/
theorem IsStrictMannCoeffs.mono {M N : ℕ} {m : ℕ → ℕ → ℝ} (hMN : M ≤ N)
    (hm : IsStrictMannCoeffs N m) : IsStrictMannCoeffs M m :=
  ⟨hm.isMannCoeffs.mono hMN, fun _ hn ↦ hm.diag_pos (hn.trans hMN)⟩

/-- Columnwise monotonicity condition on Mann averaging weights: `m j i ≤ m (j - 1) i` whenever
`0 ≤ i < j ≤ N`. -/
def IsMonotoneMann (N : ℕ) (m : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < j → j ≤ N → m j i ≤ m (j - 1) i

@[simp, grind =] theorem isMonotoneMann_iff :
    IsMonotoneMann N m ↔ ∀ ⦃i j : ℕ⦄, i < j → j ≤ N → m j i ≤ m (j - 1) i := Iff.rfl

/-- One-step columnwise monotonicity `m j i ≤ m (j - 1) i` for `i < j ≤ N`. -/
theorem IsMonotoneMann.le_pred (hm : IsMonotoneMann N m) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    m j i ≤ m (j - 1) i := hm hij hj
/-- Multi-step columnwise monotonicity `m b i ≤ m a i` whenever `i ≤ a ≤ b ≤ N`. -/
theorem IsMonotoneMann.le_of_le (hm : IsMonotoneMann N m) {i a b : ℕ} (hia : i ≤ a) (hab : a ≤ b)
    (hb : b ≤ N) : m b i ≤ m a i := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hab' | rfl
    · exact (hm.le_pred (Nat.lt_succ_of_le (hia.trans hab')) hb).trans
        (ih hab' (Nat.le_of_succ_le hb))
    · exact le_rfl
/-- Restricting the horizon from `N` to `M ≤ N` preserves `IsMonotoneMann`. -/
theorem IsMonotoneMann.mono {M N : ℕ} {m : ℕ → ℕ → ℝ} (hMN : M ≤ N) (hm : IsMonotoneMann N m) :
    IsMonotoneMann M m := fun _ _ hij hj ↦ hm hij (hj.trans hMN)

/-- Simple optimal-transport condition on Mann averaging weights:
`∑ l ∈ Finset.Ico i j, m j l ≤ m i i` whenever `0 ≤ i < j ≤ N`. -/
def IsSimpleOTMann (N : ℕ) (m : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < j → j ≤ N → ∑ l ∈ Finset.Ico i j, m j l ≤ m i i

@[simp, grind =] theorem isSimpleOTMann_iff :
    IsSimpleOTMann N m ↔ ∀ ⦃i j : ℕ⦄, i < j → j ≤ N → ∑ l ∈ Finset.Ico i j, m j l ≤ m i i :=
  Iff.rfl

/-- Upper bound `∑ l ∈ Finset.Ico i j, m j l ≤ m i i` for `i < j ≤ N`. -/
theorem IsSimpleOTMann.sum_Ico_le (hm : IsSimpleOTMann N m) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    ∑ l ∈ Finset.Ico i j, m j l ≤ m i i := hm hij hj
/-- Restricting the horizon from `N` to `M ≤ N` preserves `IsSimpleOTMann`. -/
theorem IsSimpleOTMann.mono {M N : ℕ} {m : ℕ → ℕ → ℝ} (hMN : M ≤ N) (hm : IsSimpleOTMann N m) :
    IsSimpleOTMann M m := fun _ _ hij hj ↦ hm hij (hj.trans hMN)

/-- Any Mann coefficient array whose diagonal entries satisfy `1 / 2 ≤ m i i` for all `i ≤ N`
automatically satisfies `IsSimpleOTMann N m`. -/
theorem isSimpleOTMann_of_half_le_diag (hm : IsMannCoeffs N m)
    (hdiag : ∀ i ≤ N, (1 : ℝ) / 2 ≤ m i i) : IsSimpleOTMann N m := by
  intro i j hij hj
  have hsub : insert j (Finset.Ico i j) ⊆ Finset.range (j + 1) := fun l hl ↦ by
    rw [Finset.mem_insert, Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
  have hle : ∑ l ∈ insert j (Finset.Ico i j), m j l ≤ ∑ l ∈ Finset.range (j + 1), m j l :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ hl _ ↦
      hm.nonneg hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  rw [Finset.sum_insert (by simp), hm.sum_eq_one hj] at hle
  linarith [hdiag j hj, hdiag i (hij.le.trans hj)]

end MannCoeffs

/-! ### 2. Mann iteration and trajectory diameter bound on general normed spaces -/

/-- An `ℓ`-Lipschitz self-map `T : X → X` on a subset `B : Set X` of a seminormed space. -/
def IsLipschitzSelfMap {X : Type*} [SeminormedAddCommGroup X] (B : Set X) (ℓ : ℝ) (T : X → X) :
    Prop :=
  Set.MapsTo T B B ∧ ∀ ⦃x : X⦄, x ∈ B → ∀ ⦃y : X⦄, y ∈ B → ‖T x - T y‖ ≤ ℓ * ‖x - y‖

@[simp, grind =] theorem isLipschitzSelfMap_iff {X : Type*} [SeminormedAddCommGroup X] {B : Set X}
    {ℓ : ℝ} {T : X → X} :
    IsLipschitzSelfMap B ℓ T ↔
      Set.MapsTo T B B ∧ ∀ ⦃x : X⦄, x ∈ B → ∀ ⦃y : X⦄, y ∈ B → ‖T x - T y‖ ≤ ℓ * ‖x - y‖ :=
  Iff.rfl

/-- An `ℓ`-Lipschitz self-map on `B` maps `B` into `B`. -/
theorem IsLipschitzSelfMap.mapsTo {X : Type*} [SeminormedAddCommGroup X] {B : Set X} {ℓ : ℝ}
    {T : X → X} (hT : IsLipschitzSelfMap B ℓ T) : Set.MapsTo T B B := hT.1

/-- Lipschitz norm bound `‖T x - T y‖ ≤ ℓ * ‖x - y‖` for `x, y ∈ B`. -/
theorem IsLipschitzSelfMap.norm_sub_le {X : Type*} [SeminormedAddCommGroup X] {B : Set X} {ℓ : ℝ}
    {T : X → X} (hT : IsLipschitzSelfMap B ℓ T) {x y : X} (hx : x ∈ B) (hy : y ∈ B) :
    ‖T x - T y‖ ≤ ℓ * ‖x - y‖ := hT.2 hx hy

section MannIteration

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- Sequence of Mann iterates `x^n` generated from initial point `x₀` by operator `T` and
averaging weights `m`, with `x^0 = x₀` and
`x^{n+1} = m^{n+1}_0 • x₀ + ∑_{k=0}^n m^{n+1}_{k+1} • T x^k`. -/
def mannIter (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    m (n + 1) 0 • x₀ +
      ∑ k ∈ (Finset.range (n + 1)).attach, m (n + 1) (k.1 + 1) • T (mannIter T m x₀ k.1)
termination_by n => n
decreasing_by exact Finset.mem_range.mp k.2

@[simp, grind =] theorem mannIter_zero (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) :
    mannIter T m x₀ 0 = x₀ := by rw [mannIter]

/-- Recurrence equation for `mannIter` at step `n + 1`. -/
theorem mannIter_succ (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) (n : ℕ) :
    mannIter T m x₀ (n + 1) =
      m (n + 1) 0 • x₀ + ∑ k ∈ Finset.range (n + 1), m (n + 1) (k + 1) • T (mannIter T m x₀ k) := by
  rw [mannIter,
    Finset.sum_attach (Finset.range (n + 1)) (fun k ↦ m (n + 1) (k + 1) • T (mannIter T m x₀ k))]

/-- Shifted operator evaluation `T x^{i-1}` with `T x^{-1} = x₀` at `i = 0` and `T x^k` at
`i = k + 1`. -/
def mannStepEval (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => T (mannIter T m x₀ k)

@[simp, grind =] theorem mannStepEval_zero (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) :
    mannStepEval T m x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem mannStepEval_succ (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) (k : ℕ) :
    mannStepEval T m x₀ (k + 1) = T (mannIter T m x₀ k) := by rfl

/-- Uniform representation `x^{n+1} = ∑_{i=0}^{n+1} m^{n+1}_i • T x^{i-1}` for `n : ℕ`. -/
theorem mannIter_succ_eq_sum (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) (n : ℕ) :
    mannIter T m x₀ (n + 1) =
      ∑ i ∈ Finset.range (n + 2), m (n + 1) i • mannStepEval T m x₀ i := by
  rw [mannIter_succ, Finset.sum_range_succ' _ (n + 1), add_comm]; simp

/-- Uniform representation `x^n = ∑_{i=0}^n m^n_i • T x^{i-1}` for all `n : ℕ` when `m 0 0 = 1`. -/
theorem mannIter_eq_sum (T : X → X) {m : ℕ → ℕ → ℝ} (hm0 : m 0 0 = 1) (x₀ : X) (n : ℕ) :
    mannIter T m x₀ n = ∑ i ∈ Finset.range (n + 1), m n i • mannStepEval T m x₀ i := by
  cases n with
  | zero => simp [hm0]
  | succ n => exact mannIter_succ_eq_sum T m x₀ n

private lemma convex_sum_range_mem {B : Set X} (hB : Convex ℝ B) :
    ∀ (n : ℕ) {w : ℕ → ℝ} {z : ℕ → X},
      (∀ i ≤ n, 0 ≤ w i) → (∑ i ∈ Finset.range (n + 1), w i = 1) →
      (∀ i ≤ n, z i ∈ B) → ∑ i ∈ Finset.range (n + 1), w i • z i ∈ B
  | 0, _, _, _, h1, hz => by
    rw [Finset.sum_range_one] at h1 ⊢; rw [h1, one_smul]; exact hz 0 le_rfl
  | n + 1, w, z, hw, h1, hz => by
    rw [Finset.sum_range_succ] at h1 ⊢
    let S := ∑ i ∈ Finset.range (n + 1), w i
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
      hw i (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    by_cases hS : S = 0
    · have hsum0 : ∑ i ∈ Finset.range (n + 1), w i • z i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hi' := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        have hwi0 : w i = 0 := le_antisymm
          ((Finset.single_le_sum (fun j hj ↦ hw j
            (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) hi).trans_eq hS)
          (hw i hi')
        rw [hwi0, zero_smul]
      have hw1 : w (n + 1) = 1 := by linarith
      rw [hsum0, hw1, zero_add, one_smul]; exact hz (n + 1) le_rfl
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      have hy : (∑ i ∈ Finset.range (n + 1), (w i / S) • z i) ∈ B :=
        convex_sum_range_mem hB n (fun i hi ↦ div_nonneg (hw i (Nat.le_succ_of_le hi)) hS0)
          (by rw [← Finset.sum_div]; exact div_self hS)
          (fun i hi ↦ hz i (Nat.le_succ_of_le hi))
      have hSy : S • (∑ i ∈ Finset.range (n + 1), (w i / S) • z i) =
          ∑ i ∈ Finset.range (n + 1), w i • z i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hS]
      rw [← hSy]; exact hB hy (hz (n + 1) le_rfl) hSpos.le (hw (n + 1) le_rfl) h1

/-- Every Mann iterate `x^n` (`n ≤ N`) remains in a convex set `B` invariant under `T`. -/
theorem mannIter_mem {B : Set X} {N : ℕ} {T : X → X} {m : ℕ → ℕ → ℝ} {x₀ : X}
    (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hT : Set.MapsTo T B B) (hx₀ : x₀ ∈ B) {n : ℕ}
    (hn : n ≤ N) : mannIter T m x₀ n ∈ B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using hx₀
    | succ k =>
      rw [mannIter_succ_eq_sum]
      refine convex_sum_range_mem hB (k + 1) (fun _ hi ↦ hm.nonneg hn hi) (hm.sum_eq_one hn)
        fun i hi ↦ ?_
      cases i with
      | zero => simpa using hx₀
      | succ r => exact hT (ih r (Nat.lt_succ_of_le (Nat.succ_le_succ_iff.mp hi)) (by omega))

/-- Every shifted operator evaluation `T x^{i-1}` (`i ≤ N + 1`) belongs to `B` when `B` is convex
and `T`-invariant. -/
theorem mannStepEval_mem {B : Set X} {N : ℕ} {T : X → X} {m : ℕ → ℕ → ℝ} {x₀ : X}
    (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hT : Set.MapsTo T B B) (hx₀ : x₀ ∈ B) {i : ℕ}
    (hi : i ≤ N + 1) : mannStepEval T m x₀ i ∈ B := by
  cases i with
  | zero => simpa using hx₀
  | succ k => exact hT (mannIter_mem hB hm hT hx₀ (Nat.succ_le_succ_iff.mp hi))
end MannIteration
section MannKappa
variable {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]

/-- Trajectory diameter quantity `κ = max_{-1 ≤ i, j ≤ N} ‖T x^i - T x^j‖` over the shifted
evaluations `mannStepEval T m x₀` for indices `0 ≤ p, q ≤ N + 1`. -/
noncomputable def mannKappa (N : ℕ) (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) : ℝ :=
  (((Finset.range (N + 2) ×ˢ Finset.range (N + 2)).image fun p ↦
    ‖mannStepEval T m x₀ p.1 - mannStepEval T m x₀ p.2‖)).max'
    (Finset.Nonempty.image ⟨(0, 0), by simp⟩ _)

/-- Defining formula for `mannKappa` as a finite maximum of pairwise norms. -/
theorem mannKappa_def (N : ℕ) (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) :
    mannKappa N T m x₀ =
      (((Finset.range (N + 2) ×ˢ Finset.range (N + 2)).image fun p ↦
        ‖mannStepEval T m x₀ p.1 - mannStepEval T m x₀ p.2‖)).max'
        (Finset.Nonempty.image ⟨(0, 0), by simp⟩ _) := by rfl

/-- Universal property of `mannKappa`: `mannKappa N T m x₀ ≤ c` iff all pairwise step differences
on `0 ≤ i, j ≤ N + 1` are at most `c`. -/
theorem mannKappa_le_iff {N : ℕ} {T : X → X} {m : ℕ → ℕ → ℝ} {x₀ : X} {c : ℝ} :
    mannKappa N T m x₀ ≤ c ↔
      ∀ i ≤ N + 1, ∀ j ≤ N + 1, ‖mannStepEval T m x₀ i - mannStepEval T m x₀ j‖ ≤ c := by
  rw [mannKappa_def, Finset.max'_le_iff]
  refine ⟨fun h i hi j hj ↦ h _ (Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩), fun h y hy ↦ ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
  · rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact h i (Nat.lt_succ_iff.mp hij.1) j (Nat.lt_succ_iff.mp hij.2)

/-- Every pairwise difference `‖T x^{i-1} - T x^{j-1}‖` (`i, j ≤ N + 1`) is at most `mannKappa`. -/
theorem norm_mannStepEval_sub_le_mannKappa {N : ℕ} {T : X → X} {m : ℕ → ℕ → ℝ} {x₀ : X} {i j : ℕ}
    (hi : i ≤ N + 1) (hj : j ≤ N + 1) :
    ‖mannStepEval T m x₀ i - mannStepEval T m x₀ j‖ ≤ mannKappa N T m x₀ :=
  (mannKappa_le_iff.mp le_rfl) i hi j hj

/-- `mannKappa` is nonnegative. -/
theorem mannKappa_nonneg (N : ℕ) (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) : 0 ≤ mannKappa N T m x₀ := by
  simpa using norm_mannStepEval_sub_le_mannKappa (N := N) (T := T) (m := m) (x₀ := x₀)
    (Nat.zero_le _) (Nat.zero_le _)

/-- Attainment of the finite maximum defining `mannKappa`. -/
theorem exists_norm_mannStepEval_sub_eq_mannKappa (N : ℕ) (T : X → X) (m : ℕ → ℕ → ℝ) (x₀ : X) :
    ∃ i ≤ N + 1, ∃ j ≤ N + 1,
      ‖mannStepEval T m x₀ i - mannStepEval T m x₀ j‖ = mannKappa N T m x₀ := by
  have hmem := Finset.max'_mem
    (((Finset.range (N + 2) ×ˢ Finset.range (N + 2)).image fun p ↦
      ‖mannStepEval T m x₀ p.1 - mannStepEval T m x₀ p.2‖))
    (Finset.Nonempty.image ⟨(0, 0), by simp⟩ _)
  rcases Finset.mem_image.mp hmem with ⟨⟨i, j⟩, hij, heq⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
  exact ⟨i, Nat.lt_succ_iff.mp hij.1, j, Nat.lt_succ_iff.mp hij.2, heq⟩

end MannKappa

section APrioriBounds

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set X} {N : ℕ} {T : X → X} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} {x₀ x_star : X}

/-- If `x_star ∈ B` is a fixed point of an `ℓ`-Lipschitz self-map `T` on a convex set `B` with
`ℓ ≤ 1`, then every Mann iterate satisfies `‖x^n - x_star‖ ≤ ‖x₀ - x_star‖`. -/
theorem norm_mannIter_sub_fixedPoint_le (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ₁ : ℓ ≤ 1)
    (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) (hxs : x_star ∈ B) (hfix : T x_star = x_star)
    {n : ℕ} (hn : n ≤ N) :
    ‖mannIter T m x₀ n - x_star‖ ≤ ‖x₀ - x_star‖ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hdiff : mannIter T m x₀ (k + 1) - x_star =
          ∑ i ∈ Finset.range (k + 2), m (k + 1) i • (mannStepEval T m x₀ i - x_star) := by
        simp only [mannIter_succ_eq_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
          hm.sum_eq_one hn, one_smul]
      rw [hdiff]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hm.sum_eq_one hn, one_mul]))
      have hmi := hm.nonneg hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      rw [norm_smul, Real.norm_of_nonneg hmi]
      refine mul_le_mul_of_nonneg_left ?_ hmi
      cases i with
      | zero => simp
      | succ r =>
        have hr : r < k + 1 := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hi)
        rw [mannStepEval_succ]; nth_rw 1 [← hfix]
        exact (hT.norm_sub_le (mannIter_mem hB hm hT.mapsTo hx₀ (hr.le.trans hn)) hxs).trans
          ((mul_le_mul_of_nonneg_right hℓ₁ (norm_nonneg _)).trans
            (by simpa using ih r hr (hr.le.trans hn)))

/-- Fixed-point a priori bound: if `x_star ∈ B` satisfies `T x_star = x_star` for an `ℓ`-Lipschitz
self-map `T` with `0 < ℓ` and `ℓ ≤ 1`, then `mannKappa N T m x₀ ≤ (1 + ℓ) * ‖x₀ - x_star‖`. -/
theorem mannKappa_le_of_fixedPoint (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ)
    (hℓ₁ : ℓ ≤ 1) (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) (hxs : x_star ∈ B)
    (hfix : T x_star = x_star) :
    mannKappa N T m x₀ ≤ (1 + ℓ) * ‖x₀ - x_star‖ := by
  rw [mannKappa_le_iff]
  have hstep : ∀ i ≤ N + 1,
      ‖mannStepEval T m x₀ i - x_star‖ ≤ (if i = 0 then 1 else ℓ) * ‖x₀ - x_star‖ := by
    intro i hi; cases i with
    | zero => simp
    | succ k =>
      have hk : k ≤ N := Nat.succ_le_succ_iff.mp hi
      simp only [Nat.succ_ne_zero, ↓reduceIte, mannStepEval_succ]; nth_rw 1 [← hfix]
      exact (hT.norm_sub_le (mannIter_mem hB hm hT.mapsTo hx₀ hk) hxs).trans
        (mul_le_mul_of_nonneg_left
          (norm_mannIter_sub_fixedPoint_le hB hm hℓ₁ hT hx₀ hxs hfix hk) hℓ₀.le)
  intro i hi j hj
  by_cases hij : i = 0 ∧ j = 0
  · rcases hij with ⟨rfl, rfl⟩
    simpa using mul_nonneg (by linarith : 0 ≤ 1 + ℓ) (norm_nonneg (x₀ - x_star))
  · refine (norm_sub_le_norm_sub_add_norm_sub _ x_star _).trans ?_
    rw [norm_sub_rev x_star]; refine (add_le_add (hstep i hi) (hstep j hj)).trans ?_
    have hn0 : 0 ≤ ‖x₀ - x_star‖ := norm_nonneg _
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact absurd ⟨hi0, hj0⟩ hij
    · simp only [hi0, hj0, ↓reduceIte]; linarith
    · simp only [hi0, hj0, ↓reduceIte]; linarith
    · simp only [hi0, hj0, ↓reduceIte]; nlinarith

/-- Bounded-range a priori bound: if `T '' B` is bounded, then
`mannKappa N T m x₀ ≤ ‖x₀ - T x₀‖ + Metric.diam (T '' B)`. -/
theorem mannKappa_le_of_isBounded_image (hB : Convex ℝ B) (hm : IsMannCoeffs N m)
    (hT : Set.MapsTo T B B) (hx₀ : x₀ ∈ B) (hbdd : Bornology.IsBounded (T '' B)) :
    mannKappa N T m x₀ ≤ ‖x₀ - T x₀‖ + Metric.diam (T '' B) := by
  rw [mannKappa_le_iff]
  have hTx₀ : T x₀ ∈ T '' B := ⟨x₀, hx₀, rfl⟩
  have hTmem : ∀ k ≤ N, T (mannIter T m x₀ k) ∈ T '' B := fun k hk ↦
    ⟨mannIter T m x₀ k, mannIter_mem hB hm hT hx₀ hk, rfl⟩
  have h0s : ∀ b ≤ N, ‖x₀ - T (mannIter T m x₀ b)‖ ≤ ‖x₀ - T x₀‖ + Metric.diam (T '' B) := by
    intro b hb
    refine (norm_sub_le_norm_sub_add_norm_sub x₀ (T x₀) _).trans (add_le_add le_rfl ?_)
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd hTx₀ (hTmem b hb)
  intro i hi j hj
  cases i with
  | zero =>
    cases j with
    | zero => simpa using add_nonneg (norm_nonneg (x₀ - T x₀)) Metric.diam_nonneg
    | succ b => exact h0s b (Nat.succ_le_succ_iff.mp hj)
  | succ a =>
    cases j with
    | zero => rw [mannStepEval_succ, mannStepEval_zero, norm_sub_rev]; exact h0s a (by omega)
    | succ b =>
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hbdd (hTmem a (by omega)) (hTmem b (by omega))).trans
        (le_add_of_nonneg_left (norm_nonneg _))

/-- Bounded-domain a priori bound: if `B` is bounded, then `mannKappa N T m x₀ ≤ Metric.diam B`. -/
theorem mannKappa_le_diam_of_isBounded (hB : Convex ℝ B) (hm : IsMannCoeffs N m)
    (hT : Set.MapsTo T B B) (hx₀ : x₀ ∈ B) (hbdd : Bornology.IsBounded B) :
    mannKappa N T m x₀ ≤ Metric.diam B := by
  rw [mannKappa_le_iff]; intro i hi j hj; rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hbdd (mannStepEval_mem hB hm hT hx₀ hi)
    (mannStepEval_mem hB hm hT hx₀ hj)

end APrioriBounds

/-! ### 3. Transport plans, finite Kantorovich duality, `mannOTDist`, and `mannResidualBound` -/

section MannPlan
variable {N i j : ℕ} {m z : ℕ → ℕ → ℝ}

/-- Finite transport plan from row `i` (`{m i k}_{k ≤ i}`) to row `j` (`{m j l}_{l ≤ j}`). -/
def IsMannPlan (m : ℕ → ℕ → ℝ) (i j : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ k ≤ i, ∀ l ≤ j, 0 ≤ z k l) ∧
    (∀ k ≤ i, ∑ l ∈ Finset.range (j + 1), z k l = m i k) ∧
    ∀ l ≤ j, ∑ k ∈ Finset.range (i + 1), z k l = m j l

@[simp, grind =] theorem isMannPlan_iff :
    IsMannPlan m i j z ↔
      (∀ k ≤ i, ∀ l ≤ j, 0 ≤ z k l) ∧
        (∀ k ≤ i, ∑ l ∈ Finset.range (j + 1), z k l = m i k) ∧
        ∀ l ≤ j, ∑ k ∈ Finset.range (i + 1), z k l = m j l := Iff.rfl

/-- Entries `z k l` (`k ≤ i, l ≤ j`) of a Mann transport plan are nonnegative. -/
theorem IsMannPlan.nonneg (hz : IsMannPlan m i j z) {k l : ℕ} (hk : k ≤ i) (hl : l ≤ j) :
    0 ≤ z k l := hz.1 k hk l hl
/-- Row marginal identity `∑ l ∈ Finset.range (j + 1), z k l = m i k` for `k ≤ i`. -/
theorem IsMannPlan.row_sum (hz : IsMannPlan m i j z) {k : ℕ} (hk : k ≤ i) :
    ∑ l ∈ Finset.range (j + 1), z k l = m i k := hz.2.1 k hk
/-- Column marginal identity `∑ k ∈ Finset.range (i + 1), z k l = m j l` for `l ≤ j`. -/
theorem IsMannPlan.col_sum (hz : IsMannPlan m i j z) {l : ℕ} (hl : l ≤ j) :
    ∑ k ∈ Finset.range (i + 1), z k l = m j l := hz.2.2 l hl
/-- Transposing a transport plan from row `i` to row `j` yields a plan from row `j` to row `i`. -/
theorem IsMannPlan.symm (hz : IsMannPlan m i j z) : IsMannPlan m j i (fun l k ↦ z k l) :=
  ⟨fun _ hl _ hk ↦ hz.nonneg hk hl, fun _ hl ↦ hz.col_sum hl, fun _ hk ↦ hz.row_sum hk⟩
/-- Every entry `z k l` of a transport plan is bounded by its row marginal `m i k`. -/
theorem IsMannPlan.le_row (hz : IsMannPlan m i j z) {k l : ℕ} (hk : k ≤ i) (hl : l ≤ j) :
    z k l ≤ m i k := by
  rw [← hz.row_sum hk]
  exact Finset.single_le_sum
    (fun _ hl' ↦ hz.nonneg hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl')))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
/-- Every entry `z k l` of a transport plan is bounded by its column marginal `m j l`. -/
theorem IsMannPlan.le_col (hz : IsMannPlan m i j z) {k l : ℕ} (hk : k ≤ i) (hl : l ≤ j) :
    z k l ≤ m j l := hz.symm.le_row hl hk

/-- Probability mass function on `Fin (i + 1)` induced by row `i` of a Mann coefficient array. -/
noncomputable def IsMannCoeffs.rowPMF (hm : IsMannCoeffs N m) {i : ℕ} (hi : i ≤ N) :
    PMF (Fin (i + 1)) :=
  PMF.ofFintype (fun k : Fin (i + 1) ↦ ENNReal.ofReal (m i k.1)) <| by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ENNReal.ofReal (m i k)) (i + 1),
      ← ENNReal.ofReal_sum_of_nonneg
        (fun _ hk ↦ hm.nonneg hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),
      hm.sum_eq_one hi, ENNReal.ofReal_one]

@[simp] theorem IsMannCoeffs.rowPMF_apply (hm : IsMannCoeffs N m) {i : ℕ} (hi : i ≤ N)
    (k : Fin (i + 1)) : hm.rowPMF hi k = ENNReal.ofReal (m i k.1) := PMF.ofFintype_apply _ k

/-- Real-valued probability mass assigned to `k` by `hm.rowPMF hi`. -/
theorem IsMannCoeffs.toReal_rowPMF_apply (hm : IsMannCoeffs N m) {i : ℕ} (hi : i ≤ N)
    (k : Fin (i + 1)) : (hm.rowPMF hi k).toReal = m i k.1 := by
  rw [rowPMF_apply, ENNReal.toReal_ofReal (hm.nonneg hi (Nat.le_of_lt_succ k.2))]

private lemma toTransportMatrix_mem_realPlans (hm : IsMannCoeffs N m) (hi : i ≤ N) (hj : j ≤ N)
    (hz : IsMannPlan m i j z) :
    (fun q : Fin (i + 1) × Fin (j + 1) ↦ z q.1.1 q.2.1) ∈
      TauCeti.RealPlans (hm.rowPMF hi) (hm.rowPMF hj) :=
  ⟨fun q ↦ hz.nonneg (Nat.le_of_lt_succ q.1.2) (Nat.le_of_lt_succ q.2.2),
    fun k ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun l ↦ z k.1 l) (j + 1),
        hz.row_sum (Nat.le_of_lt_succ k.2), hm.toReal_rowPMF_apply],
    fun l ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ z k l.1) (i + 1),
        hz.col_sum (Nat.le_of_lt_succ l.2), hm.toReal_rowPMF_apply]⟩

/-- Finite `TauCeti.TransportMatrix` on `Fin (i + 1)` and `Fin (j + 1)` associated with a Mann
transport plan `IsMannPlan m i j z`. -/
noncomputable def IsMannPlan.toTransportMatrix (hm : IsMannCoeffs N m) (hi : i ≤ N) (hj : j ≤ N)
    (hz : IsMannPlan m i j z) : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj) :=
  TauCeti.TransportMatrix.ofRealFun (toTransportMatrix_mem_realPlans hm hi hj hz)

/-- Real entry of `hz.toTransportMatrix` at `q`. -/
theorem IsMannPlan.toRealFun_toTransportMatrix (hm : IsMannCoeffs N m) (hi : i ≤ N)
    (hj : j ≤ N) (hz : IsMannPlan m i j z) (q : Fin (i + 1) × Fin (j + 1)) :
    (hz.toTransportMatrix hm hi hj).toRealFun q = z q.1.1 q.2.1 :=
  congrFun (TauCeti.TransportMatrix.toRealFun_ofRealFun
    (toTransportMatrix_mem_realPlans hm hi hj hz)) q

/-- Cost of `hz.toTransportMatrix` against a cost function depending on natural indices. -/
theorem IsMannPlan.cost_toTransportMatrix (hm : IsMannCoeffs N m) (hi : i ≤ N) (hj : j ≤ N)
    (hz : IsMannPlan m i j z) (c : ℕ → ℕ → ℝ) :
    (hz.toTransportMatrix hm hi hj).cost (fun q ↦ c q.1.1 q.2.1) =
      ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1), z k l * c k l := by
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
  simp only [toRealFun_toTransportMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ x : Fin (j + 1), c k x.1 * z k x.1) (i + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ c k l * z k l) (j + 1)]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Zero-extended Mann transport plan `ℕ → ℕ → ℝ` extracted from a finite
`TauCeti.TransportMatrix` between row `i` and row `j`. -/
noncomputable def mannPlanOfTransportMatrix {hm : IsMannCoeffs N m} {hi : i ≤ N} {hj : j ≤ N}
    (A : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj)) (k l : ℕ) : ℝ :=
  if hk : k < i + 1 then if hl : l < j + 1 then A.toRealFun (⟨k, hk⟩, ⟨l, hl⟩) else 0 else 0

@[simp] theorem mannPlanOfTransportMatrix_apply_of_lt {hm : IsMannCoeffs N m} {hi : i ≤ N}
    {hj : j ≤ N} (A : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj)) {k l : ℕ}
    (hk : k < i + 1) (hl : l < j + 1) :
    mannPlanOfTransportMatrix A k l = A.toRealFun (⟨k, hk⟩, ⟨l, hl⟩) := by
  simp [mannPlanOfTransportMatrix, hk, hl]

/-- The array extracted from any `TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj)` satisfies
`IsMannPlan m i j`. -/
theorem isMannPlan_mannPlanOfTransportMatrix {hm : IsMannCoeffs N m} {hi : i ≤ N} {hj : j ≤ N}
    (A : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj)) :
    IsMannPlan m i j (mannPlanOfTransportMatrix A) := by
  refine ⟨fun k hk l hl ↦ ?_, fun k hk ↦ ?_, fun l hl ↦ ?_⟩
  · rw [mannPlanOfTransportMatrix_apply_of_lt A (Nat.lt_succ_of_le hk) (Nat.lt_succ_of_le hl)]
    exact A.toRealFun_nonneg _
  · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun l _ ↦
      mannPlanOfTransportMatrix_apply_of_lt A (Nat.lt_succ_of_le hk) l.2,
      A.sum_toRealFun_row, hm.toReal_rowPMF_apply]
  · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun k _ ↦
      mannPlanOfTransportMatrix_apply_of_lt A k.2 (Nat.lt_succ_of_le hl),
      A.sum_toRealFun_col, hm.toReal_rowPMF_apply]

/-- The transport cost of `mannPlanOfTransportMatrix A` equals `A.cost`. -/
theorem mannPlanOfTransportMatrix_cost_eq {hm : IsMannCoeffs N m} {hi : i ≤ N} {hj : j ≤ N}
    (A : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj)) (c : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
      mannPlanOfTransportMatrix A k l * c k l) = A.cost (fun q ↦ c q.1.1 q.2.1) := by
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [mannPlanOfTransportMatrix_apply_of_lt A k.2 l.2, mul_comm]

end MannPlan

private noncomputable def mannOTDistAux (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, _ + 1 => 1 / ℓ
  | _ + 1, 0 => 1 / ℓ
  | a + 1, b + 1 =>
    sInf {c : ℝ | ∃ z, IsMannPlan m a b z ∧
      c = ∑ k ∈ (Finset.range (a + 1)).attach, ∑ l ∈ (Finset.range (b + 1)).attach,
        z k.1 l.1 * (ℓ * mannOTDistAux m ℓ k.1 l.1)}
termination_by u v => u + v
decreasing_by have hk := Finset.mem_range.mp k.2; have hl := Finset.mem_range.mp l.2; omega

private lemma mannOTDistAux_succ_succ (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (a b : ℕ) :
    mannOTDistAux m ℓ (a + 1) (b + 1) =
      sInf {c : ℝ | ∃ z, IsMannPlan m a b z ∧
        c = ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
          z k l * (ℓ * mannOTDistAux m ℓ k l)} := by
  rw [mannOTDistAux]; congr 1; ext c
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ Eq.congr_right ?_
  rw [Finset.sum_attach (Finset.range (a + 1)) (fun k ↦
    ∑ l ∈ (Finset.range (b + 1)).attach, z k l.1 * (ℓ * mannOTDistAux m ℓ k l.1))]
  exact Finset.sum_congr rfl fun k _ ↦
    Finset.sum_attach (Finset.range (b + 1)) (fun l ↦ z k l * (ℓ * mannOTDistAux m ℓ k l))

/-- Recursive optimal-transport distance `d_{i, j}` on `ℤ` associated with Mann averaging weights
`m` and Lipschitz factor `ℓ`, supported on `-1 ≤ i, j` with boundary values `d_{-1, -1} = 0` and
`d_{-1, j} = d_{i, -1} = 1 / ℓ` for `i, j ≥ 0`. -/
noncomputable def mannOTDist (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℤ) : ℝ :=
  if -1 ≤ i ∧ -1 ≤ j then mannOTDistAux m ℓ (i + 1).toNat (j + 1).toNat else 0

private lemma mannOTDist_sub_one_sub_one (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (k l : ℕ) :
    mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1) = mannOTDistAux m ℓ k l := by
  have hk : -1 ≤ (k : ℤ) - 1 := by omega
  have hl : -1 ≤ (l : ℤ) - 1 := by omega
  simp [mannOTDist, hk, hl]

@[simp, grind =] theorem mannOTDist_neg_one_neg_one (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    mannOTDist m ℓ (-1) (-1) = 0 := by simp [mannOTDist, mannOTDistAux]

@[simp, grind =] theorem mannOTDist_neg_one_nat (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (j : ℕ) :
    mannOTDist m ℓ (-1) (j : ℤ) = 1 / ℓ := by
  have hj : -1 ≤ (j : ℤ) := by omega
  have hj' : ((j : ℤ) + 1).toNat = j + 1 := by omega
  simp [mannOTDist, hj, hj', mannOTDistAux]

@[simp, grind =] theorem mannOTDist_nat_neg_one (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i : ℕ) :
    mannOTDist m ℓ (i : ℤ) (-1) = 1 / ℓ := by
  have hi : -1 ≤ (i : ℤ) := by omega
  have hi' : ((i : ℤ) + 1).toNat = i + 1 := by omega
  simp [mannOTDist, hi, hi', mannOTDistAux]

/-- Right boundary value `d_{-1, j} = 1 / ℓ` for any integer `j ≥ 0`. -/
theorem mannOTDist_neg_one_right (m : ℕ → ℕ → ℝ) (ℓ : ℝ) {j : ℤ} (hj : 0 ≤ j) :
    mannOTDist m ℓ (-1) j = 1 / ℓ := by lift j to ℕ using hj; exact mannOTDist_neg_one_nat m ℓ j

/-- Left boundary value `d_{i, -1} = 1 / ℓ` for any integer `i ≥ 0`. -/
theorem mannOTDist_neg_one_left (m : ℕ → ℕ → ℝ) (ℓ : ℝ) {i : ℤ} (hi : 0 ≤ i) :
    mannOTDist m ℓ i (-1) = 1 / ℓ := by lift i to ℕ using hi; exact mannOTDist_nat_neg_one m ℓ i

/-- Recursive optimal-transport formula for `mannOTDist m ℓ i j` at nonnegative integer indices
`i, j : ℕ`. -/
theorem mannOTDist_nat_eq_sInf (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℕ) :
    mannOTDist m ℓ (i : ℤ) (j : ℤ) =
      sInf {c : ℝ | ∃ z, IsMannPlan m i j z ∧
        c = ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))} := by
  have hcond : -1 ≤ (i : ℤ) ∧ -1 ≤ (j : ℤ) := by omega
  have hi' : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have hj' : ((j : ℤ) + 1).toNat = j + 1 := by omega
  calc
    mannOTDist m ℓ (i : ℤ) (j : ℤ) = mannOTDistAux m ℓ (i + 1) (j + 1) := by
      simp [mannOTDist, hcond.1, hcond.2, hi', hj']
    _ = _ := by rw [mannOTDistAux_succ_succ]; simp only [mannOTDist_sub_one_sub_one]

private lemma mannOTDistAux_congr {m m' : ℕ → ℕ → ℝ} (ℓ : ℝ) (u v : ℕ)
    (huv : ∀ n : ℕ, (n : ℤ) ≤ max ((u : ℤ) - 1) ((v : ℤ) - 1) → ∀ k ≤ n, m n k = m' n k) :
    mannOTDistAux m ℓ u v = mannOTDistAux m' ℓ u v := by
  induction s : u + v using Nat.strong_induction_on generalizing u v with
  | ind s ih =>
    subst s; cases u with
    | zero => cases v <;> simp [mannOTDistAux]
    | succ a =>
      cases v with
      | zero => simp [mannOTDistAux]
      | succ b =>
        rw [mannOTDistAux_succ_succ, mannOTDistAux_succ_succ]
        have hplan : ∀ z, IsMannPlan m a b z ↔ IsMannPlan m' a b z := fun z ↦ by
          simp only [isMannPlan_iff]
          exact and_congr_right fun _ ↦ and_congr
            (forall_congr' fun k ↦ imp_congr_right fun hk ↦ by rw [huv a (by omega) k hk])
            (forall_congr' fun l ↦ imp_congr_right fun hl ↦ by rw [huv b (by omega) l hl])
        congr 1; ext c
        refine exists_congr fun z ↦ and_congr (hplan z) (Eq.congr_right ?_)
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have hk' := Finset.mem_range.mp hk; have hl' := Finset.mem_range.mp hl
        rw [ih (k + l) (by omega) k l (fun n hn r hr ↦ huv n (by omega) r hr) rfl]

/-- `mannOTDist m ℓ i j` depends only on the rows `n` of `m` with `n ≤ max i j`. -/
theorem mannOTDist_congr {m m' : ℕ → ℕ → ℝ} (ℓ : ℝ) {i j : ℤ}
    (h : ∀ n : ℕ, (n : ℤ) ≤ max i j → ∀ k ≤ n, m n k = m' n k) :
    mannOTDist m ℓ i j = mannOTDist m' ℓ i j := by
  by_cases hij : -1 ≤ i ∧ -1 ≤ j
  · simp only [mannOTDist, hij, and_self, ↓reduceIte]
    exact mannOTDistAux_congr ℓ (i + 1).toNat (j + 1).toNat fun n hn k hk ↦ h n (by omega) k hk
  · simp [mannOTDist, hij]

section Kantorovich

variable {N i j : ℕ} {m z : ℕ → ℕ → ℝ}

private noncomputable abbrev mannStageCost (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (k l : ℕ) : ℝ :=
  ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)

private lemma mannOTDist_kantorovich_core (hm : IsMannCoeffs N m) (ℓ : ℝ) (hi : i ≤ N)
    (hj : j ≤ N) :
    ∃ (A : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj))
      (φ : Fin (i + 1) → ℝ) (ψ : Fin (j + 1) → ℝ),
      (∀ B : TauCeti.TransportMatrix (hm.rowPMF hi) (hm.rowPMF hj),
        A.cost (fun q ↦ mannStageCost m ℓ q.1.1 q.2.1) ≤
          B.cost (fun q ↦ mannStageCost m ℓ q.1.1 q.2.1)) ∧
      (∀ k l, φ k + ψ l ≤ mannStageCost m ℓ k.1 l.1) ∧
      A.cost (fun q ↦ mannStageCost m ℓ q.1.1 q.2.1) =
        TauCeti.finiteDualValue (hm.rowPMF hi) (hm.rowPMF hj) φ ψ ∧
      mannOTDist m ℓ (i : ℤ) (j : ℤ) = A.cost (fun q ↦ mannStageCost m ℓ q.1.1 q.2.1) := by
  obtain ⟨A, φ, ψ, hA, hfeas, heq⟩ := TauCeti.exists_cost_eq_finiteDualValue
    (fun q ↦ mannStageCost m ℓ q.1.1 q.2.1) (hm.rowPMF hi) (hm.rowPMF hj)
  refine ⟨A, φ, ψ, hA, hfeas, heq, ?_⟩
  rw [mannOTDist_nat_eq_sInf]
  refine IsLeast.csInf_eq ⟨⟨mannPlanOfTransportMatrix A, isMannPlan_mannPlanOfTransportMatrix A,
    (mannPlanOfTransportMatrix_cost_eq A (mannStageCost m ℓ)).symm⟩, ?_⟩
  rintro val ⟨z, hz, rfl⟩
  rw [← hz.cost_toTransportMatrix hm hi hj (mannStageCost m ℓ)]
  exact hA (hz.toTransportMatrix hm hi hj)

/-- Primal attainment for `mannOTDist`: there exists an optimal transport plan `z` from row `i` to
row `j` attaining `mannOTDist m ℓ i j`. -/
theorem exists_isMannPlan_mannOTDist (hm : IsMannCoeffs N m) (ℓ : ℝ) (hi : i ≤ N) (hj : j ≤ N) :
    ∃ z, IsMannPlan m i j z ∧
      mannOTDist m ℓ (i : ℤ) (j : ℤ) =
        ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  obtain ⟨A, -, -, -, -, -, hdist⟩ := mannOTDist_kantorovich_core hm ℓ hi hj
  exact ⟨mannPlanOfTransportMatrix A, isMannPlan_mannPlanOfTransportMatrix A,
    hdist.trans (mannPlanOfTransportMatrix_cost_eq A (mannStageCost m ℓ)).symm⟩

/-- Primal upper bound: every feasible transport plan `IsMannPlan m i j z` has transport cost at
least `mannOTDist m ℓ i j`. -/
theorem mannOTDist_le_of_isMannPlan (hm : IsMannCoeffs N m) (ℓ : ℝ) (hi : i ≤ N) (hj : j ≤ N)
    (hz : IsMannPlan m i j z) :
    mannOTDist m ℓ (i : ℤ) (j : ℤ) ≤
      ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  obtain ⟨A, -, -, hA, -, -, hdist⟩ := mannOTDist_kantorovich_core hm ℓ hi hj
  rw [hdist, ← hz.cost_toTransportMatrix hm hi hj (mannStageCost m ℓ)]
  exact hA (hz.toTransportMatrix hm hi hj)

/-- Weak Kantorovich duality for `mannOTDist`: for any dual potentials `u, v : ℕ → ℝ` satisfying
`u l - v k ≤ ℓ * mannOTDist m ℓ (k - 1) (l - 1)` on `k ≤ i, l ≤ j`, the dual objective is at most
`mannOTDist m ℓ i j`. -/
theorem dual_le_mannOTDist (hm : IsMannCoeffs N m) (ℓ : ℝ) (hi : i ≤ N) (hj : j ≤ N)
    {u v : ℕ → ℝ}
    (huv : ∀ k ≤ i, ∀ l ≤ j, u l - v k ≤ ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) :
    (∑ l ∈ Finset.range (j + 1), u l * m j l) - (∑ k ∈ Finset.range (i + 1), v k * m i k) ≤
      mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
  obtain ⟨A, -, -, -, -, -, hdist⟩ := mannOTDist_kantorovich_core hm ℓ hi hj
  rw [hdist]
  have hle := TauCeti.TransportMatrix.finiteDualValue_le_cost
    (c := fun q : Fin (i + 1) × Fin (j + 1) ↦ mannStageCost m ℓ q.1.1 q.2.1)
    (φ := fun r ↦ -v r.1) (ψ := fun s ↦ u s.1) A fun k l ↦ by
      dsimp only [mannStageCost]
      linarith [huv k.1 (Nat.le_of_lt_succ k.2) l.1 (Nat.le_of_lt_succ l.2)]
  rw [TauCeti.finiteDualValue_def] at hle; simp only [hm.toReal_rowPMF_apply] at hle
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ m i k * -v k) (i + 1),
    Fin.sum_univ_eq_sum_range (fun l ↦ m j l * u l) (j + 1)] at hle
  have h1 : ∑ k ∈ Finset.range (i + 1), m i k * -v k =
      -∑ k ∈ Finset.range (i + 1), v k * m i k := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ l ∈ Finset.range (j + 1), m j l * u l =
      ∑ l ∈ Finset.range (j + 1), u l * m j l := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Strong Kantorovich duality for `mannOTDist`: there exist dual-feasible potentials
`u, v : ℕ → ℝ` attaining `mannOTDist m ℓ i j`. -/
theorem exists_dual_eq_mannOTDist (hm : IsMannCoeffs N m) (ℓ : ℝ) (hi : i ≤ N) (hj : j ≤ N) :
    ∃ u v : ℕ → ℝ,
      (∀ k ≤ i, ∀ l ≤ j, u l - v k ≤ ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) ∧
      mannOTDist m ℓ (i : ℤ) (j : ℤ) =
        (∑ l ∈ Finset.range (j + 1), u l * m j l) - ∑ k ∈ Finset.range (i + 1), v k * m i k := by
  obtain ⟨A, φ, ψ, -, hfeas, heq, hdist⟩ := mannOTDist_kantorovich_core hm ℓ hi hj
  refine ⟨fun l ↦ if hl : l < j + 1 then ψ ⟨l, hl⟩ else 0,
    fun k ↦ if hk : k < i + 1 then -φ ⟨k, hk⟩ else 0, fun k hk l hl ↦ ?_, ?_⟩
  · have hk' := Nat.lt_succ_of_le hk; have hl' := Nat.lt_succ_of_le hl
    simp only [hk', hl', ↓reduceDIte]; linarith [hfeas ⟨k, hk'⟩ ⟨l, hl'⟩]
  · rw [hdist, heq, TauCeti.finiteDualValue_def]; simp only [hm.toReal_rowPMF_apply]
    have hu : (∑ l ∈ Finset.range (j + 1),
        (if hl : l < j + 1 then ψ ⟨l, hl⟩ else 0) * m j l) = ∑ l : Fin (j + 1), m j l.1 * ψ l := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun l _ ↦ by simp [l.2, mul_comm]
    have hv : (∑ k ∈ Finset.range (i + 1),
        (if hk : k < i + 1 then -φ ⟨k, hk⟩ else 0) * m i k) =
        -∑ k : Fin (i + 1), m i k.1 * φ k := by
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2, mul_comm]
    linarith

end Kantorovich

/-- Optimal-transport residual bound `R_N = ∑_{n=0}^N m^N_n ℓ d_{n-1, N}` for an `N`-step Mann
iteration with Lipschitz constant `ℓ`. -/
noncomputable def mannResidualBound (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), m N n * (ℓ * mannOTDist m ℓ ((n : ℤ) - 1) (N : ℤ))

/-- Defining sum for `mannResidualBound`. -/
theorem mannResidualBound_def (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    mannResidualBound N m ℓ =
      ∑ n ∈ Finset.range (N + 1), m N n * (ℓ * mannOTDist m ℓ ((n : ℤ) - 1) (N : ℤ)) := by rfl

/-- Decomposition `R_N = m^N_0 + ∑_{k=0}^{N-1} m^N_{k+1} ℓ d_{k, N}` separating the `n = 0` term
when `ℓ ≠ 0`. -/
theorem mannResidualBound_eq_add (N : ℕ) (m : ℕ → ℕ → ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    mannResidualBound N m ℓ =
      m N 0 + ∑ k ∈ Finset.range N, m N (k + 1) * (ℓ * mannOTDist m ℓ (k : ℤ) (N : ℤ)) := by
  rw [mannResidualBound_def, Finset.sum_range_succ', add_comm]; congr 1
  · rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, mannOTDist_neg_one_nat,
      mul_one_div_cancel hℓ, mul_one]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega]

/-! ### 4. Optimal-transport upper bounds for Mann iterates and residuals -/

section FactOne

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set X} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} {T : X → X} {x₀ : X}

private lemma norm_mannStepEval_sub_le_step (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ)
    (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) {k l : ℕ} (hk : k ≤ N + 1) (hl : l ≤ N + 1)
    (hprev : ∀ a b : ℕ, k = a + 1 → l = b + 1 →
      ‖mannIter T m x₀ a - mannIter T m x₀ b‖ ≤
        mannKappa N T m x₀ * mannOTDist m ℓ (a : ℤ) (b : ℤ)) :
    ‖mannStepEval T m x₀ k - mannStepEval T m x₀ l‖ ≤
      mannKappa N T m x₀ * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  cases k with
  | zero =>
    cases l with
    | zero => simp
    | succ b =>
      rw [show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
        show (((b + 1 : ℕ) : ℤ) - 1) = (b : ℤ) by omega,
        mannOTDist_neg_one_nat, mul_one_div_cancel hℓ.ne', mul_one]
      exact norm_mannStepEval_sub_le_mannKappa hk hl
  | succ a =>
    cases l with
    | zero =>
      rw [show (((a + 1 : ℕ) : ℤ) - 1) = (a : ℤ) by omega,
        show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
        mannOTDist_nat_neg_one, mul_one_div_cancel hℓ.ne', mul_one]
      exact norm_mannStepEval_sub_le_mannKappa hk hl
    | succ b =>
      rw [show (((a + 1 : ℕ) : ℤ) - 1) = (a : ℤ) by omega,
        show (((b + 1 : ℕ) : ℤ) - 1) = (b : ℤ) by omega]
      exact ((hT.norm_sub_le (mannIter_mem hB hm hT.mapsTo hx₀ (Nat.succ_le_succ_iff.mp hk))
        (mannIter_mem hB hm hT.mapsTo hx₀ (Nat.succ_le_succ_iff.mp hl))).trans
        (mul_le_mul_of_nonneg_left (hprev a b rfl rfl) hℓ.le)).trans_eq (by ring)

/-- Optimal-transport bound on pairwise Mann iterate differences:
`‖x^i - x^j‖ ≤ κ * d_{i, j}` for all `0 ≤ i, j ≤ N`. -/
theorem norm_mannIter_sub_le (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ)
    (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    ‖mannIter T m x₀ i - mannIter T m x₀ j‖ ≤
      mannKappa N T m x₀ * mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
  induction s : i + j using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    subst s
    obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm ℓ hi hj
    have hxi : mannIter T m x₀ i = ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        z k l • mannStepEval T m x₀ k := by
      rw [mannIter_eq_sum T hm.zero_zero x₀ i]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [← Finset.sum_smul, hz.row_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hxj : mannIter T m x₀ j = ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        z k l • mannStepEval T m x₀ l := by
      rw [Finset.sum_comm, mannIter_eq_sum T hm.zero_zero x₀ j]
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [← Finset.sum_smul, hz.col_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    have hsub : mannIter T m x₀ i - mannIter T m x₀ j = ∑ k ∈ Finset.range (i + 1),
        ∑ l ∈ Finset.range (j + 1), z k l • (mannStepEval T m x₀ k - mannStepEval T m x₀ l) := by
      rw [hxi, hxj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
    rw [hsub, hdist, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ (norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [norm_smul, Real.norm_of_nonneg (hz.nonneg hk' hl')]
    have hstep := norm_mannStepEval_sub_le_step hB hm hℓ hT hx₀
      (Nat.le_succ_of_le (hk'.trans hi)) (Nat.le_succ_of_le (hl'.trans hj))
      fun a b _ _ ↦ ih (a + b) (by omega) (by omega) (by omega) rfl
    linarith [mul_le_mul_of_nonneg_left hstep (hz.nonneg hk' hl')]

/-- Optimal-transport bound on the terminal Mann residual `‖x^N - T x^N‖ ≤ κ * R_N`. -/
theorem norm_mannIter_sub_map_le (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ)
    (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) :
    ‖mannIter T m x₀ N - T (mannIter T m x₀ N)‖ ≤
      mannKappa N T m x₀ * mannResidualBound N m ℓ := by
  have hsub : mannIter T m x₀ N - T (mannIter T m x₀ N) = ∑ n ∈ Finset.range (N + 1),
      m N n • (mannStepEval T m x₀ n - mannStepEval T m x₀ (N + 1)) := by
    simp only [mannIter_eq_sum T hm.zero_zero x₀ N, mannStepEval_succ, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hm.sum_eq_one le_rfl, one_smul]
  rw [hsub, mannResidualBound_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [norm_smul, Real.norm_of_nonneg (hm.nonneg le_rfl hn')]
  have hstep := norm_mannStepEval_sub_le_step hB hm hℓ hT hx₀ (Nat.le_succ_of_le hn') le_rfl
    fun a b _ hNb ↦ by
      obtain rfl : b = N := Nat.succ.inj hNb.symm
      exact norm_mannIter_sub_le hB hm hℓ hT hx₀ (by omega) le_rfl
  rw [show (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) by omega] at hstep
  linarith [mul_le_mul_of_nonneg_left hstep (hm.nonneg le_rfl hn')]

/-- Optimal-transport bound on the terminal Mann residual `‖T x^N - x^N‖ ≤ κ * R_N`. -/
theorem norm_map_mannIter_sub_le (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ)
    (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) :
    ‖T (mannIter T m x₀ N) - mannIter T m x₀ N‖ ≤
      mannKappa N T m x₀ * mannResidualBound N m ℓ := by
  rw [norm_sub_rev]; exact norm_mannIter_sub_map_le hB hm hℓ hT hx₀

end FactOne

/-! ### 5. Metric properties of `mannOTDist` and `MetricSpace` realization -/

private lemma eq_neg_one_or_nat {N : ℕ} {i : ℤ} (hi₁ : -1 ≤ i) (hi₂ : i ≤ (N : ℤ)) :
    i = -1 ∨ ∃ a : ℕ, a ≤ N ∧ i = (a : ℤ) := by
  rcases eq_or_lt_of_le hi₁ with rfl | _
  · exact Or.inl rfl
  · exact Or.inr ⟨i.toNat, by omega, by omega⟩

/-- `mannOTDist m ℓ i j` is symmetric in `i` and `j`. -/
theorem mannOTDist_comm (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℤ) :
    mannOTDist m ℓ i j = mannOTDist m ℓ j i := by
  suffices haux : ∀ u v : ℕ, mannOTDistAux m ℓ u v = mannOTDistAux m ℓ v u by
    by_cases hij : -1 ≤ i ∧ -1 ≤ j
    · simp [mannOTDist, hij, haux]
    · have hji : ¬(-1 ≤ j ∧ -1 ≤ i) := fun h ↦ hij ⟨h.2, h.1⟩
      simp [mannOTDist, hij, hji]
  intro u v
  induction s : u + v using Nat.strong_induction_on generalizing u v with
  | ind s ih =>
    subst s; cases u with
    | zero => cases v <;> simp [mannOTDistAux]
    | succ a =>
      cases v with
      | zero => simp [mannOTDistAux]
      | succ b =>
        rw [mannOTDistAux_succ_succ, mannOTDistAux_succ_succ]; congr 1; ext c
        have hswap : ∀ {p q : ℕ} {z : ℕ → ℕ → ℝ}, p + q = a + b →
            (∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (q + 1),
              z k l * (ℓ * mannOTDistAux m ℓ k l)) =
            ∑ l ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (p + 1),
              z k l * (ℓ * mannOTDistAux m ℓ l k) := fun {p q z} hpq ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' := Finset.mem_range.mp hk; have hl' := Finset.mem_range.mp hl
          rw [ih (k + l) (by omega) k l rfl]
        exact ⟨fun ⟨z, hz, hc⟩ ↦ ⟨fun l k ↦ z k l, hz.symm, hc.trans (hswap rfl)⟩,
          fun ⟨z, hz, hc⟩ ↦ ⟨fun k l ↦ z l k, hz.symm, hc.trans (hswap (Nat.add_comm b a))⟩⟩

section MetricProps

variable {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}

/-- `mannOTDist m ℓ i j` is nonnegative for `-1 ≤ i, j ≤ N` when `0 < ℓ`. -/
theorem mannOTDist_nonneg (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ) {i j : ℤ} (hi₁ : -1 ≤ i)
    (hi₂ : i ≤ (N : ℤ)) (hj₁ : -1 ≤ j) (hj₂ : j ≤ (N : ℤ)) : 0 ≤ mannOTDist m ℓ i j := by
  induction s : (i + 1).toNat + (j + 1).toNat using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    subst s; rcases eq_neg_one_or_nat hi₁ hi₂ with rfl | ⟨a, haN, rfl⟩
    · rcases eq_neg_one_or_nat hj₁ hj₂ with rfl | ⟨_, _, rfl⟩
      · simp
      · rw [mannOTDist_neg_one_nat]; positivity
    · rcases eq_neg_one_or_nat hj₁ hj₂ with rfl | ⟨b, hbN, rfl⟩
      · rw [mannOTDist_nat_neg_one]; positivity
      · obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm ℓ haN hbN
        rw [hdist]
        refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun l hl ↦ ?_
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact mul_nonneg (hz.nonneg hk' hl') (mul_nonneg hℓ.le
          (ih (k + l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

/-- Diagonal identity `mannOTDist m ℓ i i = 0` for `-1 ≤ i ≤ N` when `0 < ℓ`. -/
theorem mannOTDist_self (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ) {i : ℤ} (hi₁ : -1 ≤ i)
    (hi₂ : i ≤ (N : ℤ)) : mannOTDist m ℓ i i = 0 := by
  induction u : (i + 1).toNat using Nat.strong_induction_on generalizing i with
  | ind u ih =>
    subst u; rcases eq_neg_one_or_nat hi₁ hi₂ with rfl | ⟨a, haN, rfl⟩
    · simp
    · refine le_antisymm ?_ (mannOTDist_nonneg hm hℓ hi₁ hi₂ hi₁ hi₂)
      have hz : IsMannPlan m a a (fun k l ↦ if k = l then m a k else 0) :=
        ⟨fun k hk _ _ ↦ by dsimp only; split_ifs; exacts [hm.nonneg haN hk, le_rfl],
          fun k hk ↦ by simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)],
          fun l hl ↦ by simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hl)]⟩
      refine (mannOTDist_le_of_isMannPlan hm ℓ haN haN hz).trans (le_of_eq ?_)
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with hkl
      · subst hkl
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ih k (by omega) (by omega) (by omega) (by omega)]; ring
      · ring

private lemma mannOTDist_nat_le_one_of_prev {a b : ℕ} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ)
    (haN : a ≤ N) (hbN : b ≤ N)
    (hprev : ∀ k ≤ a, ∀ l ≤ b, mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1) ≤ 1 / ℓ) :
    mannOTDist m ℓ (a : ℤ) (b : ℤ) ≤ 1 := by
  obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm ℓ haN hbN
  rw [hdist]
  calc
    (∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
        z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)))
        ≤ ∑ k ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), z k l * 1 :=
      Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ by
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (hprev k hk' l hl') hℓ₀.le).trans_eq
            (mul_one_div_cancel hℓ₀.ne'))
          (hz.nonneg hk' hl')
    _ = 1 := by
      simp only [mul_one]
      rw [Finset.sum_congr rfl fun k hk ↦
        hz.row_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), hm.sum_eq_one haN]

/-- Global upper bound `mannOTDist m ℓ i j ≤ 1 / ℓ` on `-1 ≤ i, j ≤ N` when `0 < ℓ ≤ 1`. -/
theorem mannOTDist_le_inv (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) {i j : ℤ}
    (hi₁ : -1 ≤ i) (hi₂ : i ≤ (N : ℤ)) (hj₁ : -1 ≤ j) (hj₂ : j ≤ (N : ℤ)) :
    mannOTDist m ℓ i j ≤ 1 / ℓ := by
  induction s : (i + 1).toNat + (j + 1).toNat using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    subst s; rcases eq_neg_one_or_nat hi₁ hi₂ with rfl | ⟨a, haN, rfl⟩
    · rcases eq_neg_one_or_nat hj₁ hj₂ with rfl | ⟨_, _, rfl⟩
      · simp [hℓ₀.le]
      · rw [mannOTDist_neg_one_nat]
    · rcases eq_neg_one_or_nat hj₁ hj₂ with rfl | ⟨b, hbN, rfl⟩
      · rw [mannOTDist_nat_neg_one]
      · have hone : (1 : ℝ) ≤ 1 / ℓ := (le_div_iff₀ hℓ₀).mpr (by linarith)
        exact (mannOTDist_nat_le_one_of_prev hm hℓ₀ haN hbN fun k hk l hl ↦
          ih (k + l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hone

/-- Upper bound `mannOTDist m ℓ i j ≤ 1` for nonnegative indices `0 ≤ i, j ≤ N` when `0 < ℓ ≤ 1`. -/
theorem mannOTDist_le_one (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) {i j : ℤ}
    (hi₁ : 0 ≤ i) (hi₂ : i ≤ (N : ℤ)) (hj₁ : 0 ≤ j) (hj₂ : j ≤ (N : ℤ)) :
    mannOTDist m ℓ i j ≤ 1 := by
  lift i to ℕ using hi₁; lift j to ℕ using hj₁
  exact mannOTDist_nat_le_one_of_prev hm hℓ₀ (Int.ofNat_le.mp hi₂) (Int.ofNat_le.mp hj₂)
    fun k hk l hl ↦ mannOTDist_le_inv hm hℓ₀ hℓ₁ (by omega) (by omega) (by omega) (by omega)

private lemma glue_row_sum {a b c : ℕ} {z₁ z₂ : ℕ → ℕ → ℝ} (hz₁ : IsMannPlan m a b z₁)
    (hz₂ : IsMannPlan m b c z₂) {p q : ℕ} (hp : p ≤ a) (hq : q ≤ b) :
    (∑ r ∈ Finset.range (c + 1), z₁ p q * z₂ q r / m b q) = z₁ p q := by
  by_cases hmq : m b q = 0
  · simp [le_antisymm ((hz₁.le_col hp hq).trans_eq hmq) (hz₁.nonneg hp hq), hmq]
  · simp only [← Finset.sum_div, ← Finset.mul_sum, hz₂.row_sum hq,
      mul_div_cancel_right₀ (z₁ p q) hmq]

private lemma glue_col_sum {a b c : ℕ} {z₁ z₂ : ℕ → ℕ → ℝ} (hz₁ : IsMannPlan m a b z₁)
    (hz₂ : IsMannPlan m b c z₂) {q r : ℕ} (hq : q ≤ b) (hr : r ≤ c) :
    (∑ p ∈ Finset.range (a + 1), z₁ p q * z₂ q r / m b q) = z₂ q r := by
  simpa only [mul_comm (z₂ q r)] using glue_row_sum hz₂.symm hz₁.symm hr hq

private lemma isMannPlan_glue {a b c : ℕ} {z₁ z₂ : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    (hb : b ≤ N) (hz₁ : IsMannPlan m a b z₁) (hz₂ : IsMannPlan m b c z₂) :
    IsMannPlan m a c (fun p r ↦ ∑ q ∈ Finset.range (b + 1), z₁ p q * z₂ q r / m b q) := by
  refine ⟨fun p hp r hr ↦ Finset.sum_nonneg fun q hq ↦ ?_, fun p hp ↦ ?_, fun r hr ↦ ?_⟩
  · have hq' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    exact div_nonneg (mul_nonneg (hz₁.nonneg hp hq') (hz₂.nonneg hq' hr)) (hm.nonneg hb hq')
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun q hq ↦
      glue_row_sum hz₁ hz₂ hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), hz₁.row_sum hp]
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun q hq ↦
      glue_col_sum hz₁ hz₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) hr, hz₂.col_sum hr]

/-- Triangle inequality for `mannOTDist` on `[-1, N]` when `0 < ℓ ≤ 1`. -/
theorem mannOTDist_triangle (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) {i j k : ℤ}
    (hi₁ : -1 ≤ i) (hi₂ : i ≤ (N : ℤ)) (hj₁ : -1 ≤ j) (hj₂ : j ≤ (N : ℤ)) (hk₁ : -1 ≤ k)
    (hk₂ : k ≤ (N : ℤ)) : mannOTDist m ℓ i k ≤ mannOTDist m ℓ i j + mannOTDist m ℓ j k := by
  induction s : (i + 1).toNat + (j + 1).toNat + (k + 1).toNat using Nat.strong_induction_on
      generalizing i j k with
  | ind s ih =>
    subst s
    by_cases hik : i = k
    · subst hik; rw [mannOTDist_self hm hℓ₀ hi₁ hi₂]
      exact add_nonneg (mannOTDist_nonneg hm hℓ₀ hi₁ hi₂ hj₁ hj₂)
        (mannOTDist_nonneg hm hℓ₀ hj₁ hj₂ hi₁ hi₂)
    by_cases hij : i = j
    · subst hij; rw [mannOTDist_self hm hℓ₀ hi₁ hi₂, zero_add]
    by_cases hjk : j = k
    · subst hjk; rw [mannOTDist_self hm hℓ₀ hj₁ hj₂, add_zero]
    rcases eq_neg_one_or_nat hi₁ hi₂ with rfl | ⟨a, haN, rfl⟩
    · rw [mannOTDist_neg_one_right m ℓ (by omega), mannOTDist_neg_one_right m ℓ (by omega)]
      exact le_add_of_nonneg_right (mannOTDist_nonneg hm hℓ₀ hj₁ hj₂ hk₁ hk₂)
    rcases eq_neg_one_or_nat hk₁ hk₂ with rfl | ⟨c, hcN, rfl⟩
    · rw [mannOTDist_neg_one_left m ℓ (by omega), mannOTDist_neg_one_left m ℓ (by omega)]
      exact le_add_of_nonneg_left (mannOTDist_nonneg hm hℓ₀ hi₁ hi₂ hj₁ hj₂)
    rcases eq_neg_one_or_nat hj₁ hj₂ with rfl | ⟨b, hbN, rfl⟩
    · rw [mannOTDist_neg_one_nat, mannOTDist_nat_neg_one]
      linarith [mannOTDist_le_inv hm hℓ₀ hℓ₁ hi₁ hi₂ hk₁ hk₂, show (0 : ℝ) ≤ 1 / ℓ by positivity]
    obtain ⟨z₁, hz₁, hd₁⟩ := exists_isMannPlan_mannOTDist hm ℓ haN hbN
    obtain ⟨z₂, hz₂, hd₂⟩ := exists_isMannPlan_mannOTDist hm ℓ hbN hcN
    refine (mannOTDist_le_of_isMannPlan hm ℓ haN hcN (isMannPlan_glue hm hbN hz₁ hz₂)).trans ?_
    rw [hd₁, hd₂]
    have hmid :
        (∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (c + 1),
          (∑ q ∈ Finset.range (b + 1), z₁ p q * z₂ q r / m b q) *
            (ℓ * mannOTDist m ℓ ((p : ℤ) - 1) ((r : ℤ) - 1))) ≤
        ∑ p ∈ Finset.range (a + 1), ∑ r ∈ Finset.range (c + 1),
          ∑ q ∈ Finset.range (b + 1), (z₁ p q * z₂ q r / m b q) *
            (ℓ * mannOTDist m ℓ ((p : ℤ) - 1) ((q : ℤ) - 1) +
              ℓ * mannOTDist m ℓ ((q : ℤ) - 1) ((r : ℤ) - 1)) := by
      refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q hq ↦ ?_
      have hp' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hq' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have htri := ih (p + q + r) (by omega) (i := (p : ℤ) - 1) (j := (q : ℤ) - 1)
        (k := (r : ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (mul_nonneg (hz₁.nonneg hp' hq') (hz₂.nonneg hq' hr')) (hm.nonneg hbN hq'))
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hℓ₀.le
    refine hmid.trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [← Finset.sum_mul, glue_row_sum hz₁ hz₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
    · rw [Finset.sum_comm,
        Finset.sum_comm (s := Finset.range (b + 1)) (t := Finset.range (c + 1))]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [← Finset.sum_mul, glue_col_sum hz₁ hz₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

/-- Strict positivity `0 < mannOTDist m ℓ i j` for distinct indices `-1 ≤ i ≠ j ≤ N` when
`IsStrictMannCoeffs N m` and `0 < ℓ`. -/
theorem mannOTDist_pos_of_ne (hm : IsStrictMannCoeffs N m) (hℓ : 0 < ℓ) {i j : ℤ} (hi₁ : -1 ≤ i)
    (hi₂ : i ≤ (N : ℤ)) (hj₁ : -1 ≤ j) (hj₂ : j ≤ (N : ℤ)) (hne : i ≠ j) :
    0 < mannOTDist m ℓ i j := by
  induction s : (i + 1).toNat + (j + 1).toNat using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    subst s; rcases eq_neg_one_or_nat hi₁ hi₂ with rfl | ⟨a, haN, rfl⟩
    · rw [mannOTDist_neg_one_right m ℓ (by omega)]; positivity
    rcases eq_neg_one_or_nat hj₁ hj₂ with rfl | ⟨b, hbN, rfl⟩
    · rw [mannOTDist_nat_neg_one]; positivity
    have hlt_case : ∀ u v : ℕ, (u + 1) + (v + 1) = ((a : ℤ) + 1).toNat + ((b : ℤ) + 1).toNat →
        u < v → v ≤ N → 0 < mannOTDist m ℓ (u : ℤ) (v : ℤ) := by
      intro u v huv hlt hvN
      obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm.isMannCoeffs ℓ (hlt.le.trans hvN) hvN
      rw [hdist]
      have hex : ∃ k ∈ Finset.range (u + 1), 0 < z k v := by
        by_contra! hall
        have hzero : ∑ k ∈ Finset.range (u + 1), z k v = 0 := Finset.sum_eq_zero fun k hk ↦
          le_antisymm (hall k hk) (hz.nonneg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) le_rfl)
        linarith [hz.col_sum le_rfl, hm.diag_pos hvN]
      obtain ⟨k₀, hk₀, hzk₀⟩ := hex
      have hk₀u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)
      have hpos : 0 < z k₀ v * (ℓ * mannOTDist m ℓ ((k₀ : ℤ) - 1) ((v : ℤ) - 1)) :=
        mul_pos hzk₀ (mul_pos hℓ (ih (k₀ + v) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)))
      have hnn : ∀ k ≤ u, ∀ l ≤ v,
          0 ≤ z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := fun _ hk _ hl ↦
        mul_nonneg (hz.nonneg hk hl) (mul_nonneg hℓ.le
          (mannOTDist_nonneg hm.isMannCoeffs hℓ (by omega) (by omega) (by omega) (by omega)))
      exact hpos.trans_le ((Finset.single_le_sum
        (fun l hl ↦ hnn k₀ hk₀u l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
        (Finset.mem_range.mpr (Nat.lt_succ_self v))).trans
        (Finset.single_le_sum (fun k hk ↦ Finset.sum_nonneg fun l hl ↦
          hnn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) hk₀))
    rcases Nat.lt_or_gt_of_ne (fun h : a = b ↦ hne (by omega)) with hab | hba
    · exact hlt_case a b (by omega) hab hbN
    · rw [mannOTDist_comm]; exact hlt_case b a (by omega) hba haN

/-- Definite-zero characterization: for `IsStrictMannCoeffs N m` and `0 < ℓ`,
`mannOTDist m ℓ i j = 0 ↔ i = j` on `-1 ≤ i, j ≤ N`. -/
theorem mannOTDist_eq_zero_iff (hm : IsStrictMannCoeffs N m) (hℓ : 0 < ℓ) {i j : ℤ}
    (hi₁ : -1 ≤ i) (hi₂ : i ≤ (N : ℤ)) (hj₁ : -1 ≤ j) (hj₂ : j ≤ (N : ℤ)) :
    mannOTDist m ℓ i j = 0 ↔ i = j :=
  ⟨fun h0 ↦ by by_contra hne; exact (mannOTDist_pos_of_ne hm hℓ hi₁ hi₂ hj₁ hj₂ hne).ne' h0,
    fun h ↦ h ▸ mannOTDist_self hm.isMannCoeffs hℓ hi₁ hi₂⟩

end MetricProps

/-- Carrier of the finite index set `{-1, 0, …, N}` (indexed by `Fin (N + 2)` via
`k ↦ (k : ℤ) - 1`) equipped with the Mann optimal-transport distance `mannOTDist m ℓ`. -/
@[ext]
structure MannOTSpace (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) where
  /-- Underlying shifted index in `Fin (N + 2)` representing `(val : ℤ) - 1`. -/
  val : Fin (N + 2)
  deriving DecidableEq

section MannOTSpaceAPI

variable {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}

/-- Integer index `(x.val : ℤ) - 1 ∈ [-1, N]` represented by `x : MannOTSpace N m ℓ`. -/
def MannOTSpace.toInt (x : MannOTSpace N m ℓ) : ℤ := (x.val : ℤ) - 1

@[simp] theorem MannOTSpace.toInt_mk (k : Fin (N + 2)) :
    (MannOTSpace.mk (m := m) (ℓ := ℓ) k).toInt = (k : ℤ) - 1 := by rfl

/-- Every point of `MannOTSpace N m ℓ` has integer coordinate at least `-1`. -/
theorem MannOTSpace.neg_one_le_toInt (x : MannOTSpace N m ℓ) : -1 ≤ x.toInt := by
  rw [MannOTSpace.toInt]; omega

/-- Every point of `MannOTSpace N m ℓ` has integer coordinate at most `N`. -/
theorem MannOTSpace.toInt_le (x : MannOTSpace N m ℓ) : x.toInt ≤ (N : ℤ) := by
  have := x.val.isLt; rw [MannOTSpace.toInt]; omega

/-- Finite enumeration of `MannOTSpace N m ℓ` inherited from `Fin (N + 2)`. -/
instance instFintypeMannOTSpace (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : Fintype (MannOTSpace N m ℓ) :=
  Fintype.ofEquiv (Fin (N + 2)) ⟨MannOTSpace.mk, MannOTSpace.val, fun _ ↦ rfl,
    fun x ↦ by cases x; rfl⟩

/-- `MannOTSpace N m ℓ` always has at least the two distinct elements `-1` and `0`. -/
instance instNontrivialMannOTSpace (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    Nontrivial (MannOTSpace N m ℓ) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ by injection h with h'; exact Fin.zero_ne_one h'⟩

/-- Distance function on `MannOTSpace N m ℓ` given by `mannOTDist m ℓ`. -/
noncomputable instance instDistMannOTSpace (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    Dist (MannOTSpace N m ℓ) := ⟨fun x y ↦ mannOTDist m ℓ x.toInt y.toInt⟩

@[simp] theorem MannOTSpace.dist_eq (x y : MannOTSpace N m ℓ) :
    dist x y = mannOTDist m ℓ x.toInt y.toInt := by rfl

/-- `PseudoMetricSpace` structure on `MannOTSpace N m ℓ` induced by `mannOTDist m ℓ`. -/
@[instance_reducible]
noncomputable def mannOTPseudoMetricSpace (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    PseudoMetricSpace (MannOTSpace N m ℓ) where
  dist_self x := mannOTDist_self hm hℓ₀ x.neg_one_le_toInt x.toInt_le
  dist_comm x y := mannOTDist_comm m ℓ x.toInt y.toInt
  dist_triangle x y z :=
    mannOTDist_triangle hm hℓ₀ hℓ₁ x.neg_one_le_toInt x.toInt_le y.neg_one_le_toInt y.toInt_le
      z.neg_one_le_toInt z.toInt_le

/-- `MetricSpace` structure on `MannOTSpace N m ℓ` induced by `mannOTDist m ℓ`. -/
@[instance_reducible]
noncomputable def mannOTMetricSpace (hm : IsStrictMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    MetricSpace (MannOTSpace N m ℓ) where
  toPseudoMetricSpace := mannOTPseudoMetricSpace hm.isMannCoeffs hℓ₀ hℓ₁
  eq_of_dist_eq_zero {x y} h0 := by
    have hint := (mannOTDist_eq_zero_iff hm hℓ₀ x.neg_one_le_toInt x.toInt_le
      y.neg_one_le_toInt y.toInt_le).mp h0
    ext; rw [MannOTSpace.toInt, MannOTSpace.toInt] at hint; omega

end MannOTSpaceAPI

/-! ### 6. Diagonal-maximizing optimal transport plans and boundary evaluations -/

private lemma sum_erase_diagonal {n r : ℕ} (hr : r ≤ n) (f : ℕ → ℝ) :
    (∑ k ∈ (Finset.range (n + 1)).erase r, f k) = (∑ k ∈ Finset.range (n + 1), f k) - f r := by
  linarith [Finset.add_sum_erase (Finset.range (n + 1)) f
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))]

private noncomputable def reroutePlan (z : ℕ → ℕ → ℝ) (r : ℕ) (Δ R C : ℝ) (a b : ℕ) : ℝ :=
  if a = r ∧ b = r then z r r + Δ
  else if a = r then z r b * (1 - Δ / R)
  else if b = r then z a r * (1 - Δ / C)
  else z a b + Δ / (R * C) * (z a r * z r b)

private lemma reroutePlan_symm (z : ℕ → ℕ → ℝ) (r : ℕ) (Δ R C : ℝ) (a b : ℕ) :
    reroutePlan (fun x y ↦ z y x) r Δ C R b a = reroutePlan z r Δ R C a b := by
  dsimp only [reroutePlan]; by_cases ha : a = r <;> by_cases hb : b = r <;> simp [ha, hb]; ring

private lemma reroutePlan_row_sum {i j r : ℕ} {m z : ℕ → ℕ → ℝ} {Δ : ℝ} (hr : r ≤ i) (hrj : r ≤ j)
    (hz : IsMannPlan m i j z) (hR : m i r - z r r ≠ 0) (hC : m j r - z r r ≠ 0)
    {a : ℕ} (ha : a ≤ i) :
    (∑ b ∈ Finset.range (j + 1), reroutePlan z r Δ (m i r - z r r) (m j r - z r r) a b) =
      m i a := by
  let R := m i r - z r r; let C := m j r - z r r
  have hR' : R ≠ 0 := hR; have hC' : C ≠ 0 := hC
  have hmemJ : r ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hrj)
  have hsumJ : ∑ b ∈ (Finset.range (j + 1)).erase r, z r b = R := by
    rw [sum_erase_diagonal hrj, hz.row_sum hr]
  rw [← Finset.add_sum_erase _ _ hmemJ]
  by_cases har : a = r
  · rw [har]
    have hrr : reroutePlan z r Δ R C r r = z r r + Δ := by simp [reroutePlan]
    have herr : (∑ b ∈ (Finset.range (j + 1)).erase r, reroutePlan z r Δ R C r b) =
        (∑ b ∈ (Finset.range (j + 1)).erase r, z r b) * (1 - Δ / R) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbr : b ≠ r := (Finset.mem_erase.mp hb).1; simp [reroutePlan, hbr]
    rw [hrr, herr, hsumJ]
    have hcalc : R * (1 - Δ / R) = R - Δ := by field_simp
    rw [hcalc]; dsimp only [R]; ring
  · have har_t : reroutePlan z r Δ R C a r = z a r * (1 - Δ / C) := by simp [reroutePlan, har]
    have herr : (∑ b ∈ (Finset.range (j + 1)).erase r, reroutePlan z r Δ R C a b) =
        (∑ b ∈ (Finset.range (j + 1)).erase r, z a b) +
          Δ / (R * C) * z a r * ∑ b ∈ (Finset.range (j + 1)).erase r, z r b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbr : b ≠ r := (Finset.mem_erase.mp hb).1
      simp only [reroutePlan, har, hbr, and_self, ↓reduceIte]; ring
    rw [har_t, herr, hsumJ, sum_erase_diagonal hrj, hz.row_sum ha]; field_simp; ring

private lemma off_diag_eq_zero_of_row_eq {i j k r : ℕ} {m z : ℕ → ℕ → ℝ} (hz : IsMannPlan m i j z)
    (hk : k ≤ i) (hkj : k ≤ j) (hrj : r ≤ j) (hkr : k ≠ r) (hzk : z k k = m i k) : z k r = 0 := by
  have hrowk : ∑ b ∈ (Finset.range (j + 1)).erase k, z k b = 0 := by
    rw [sum_erase_diagonal hkj, hz.row_sum hk, hzk, sub_self]
  exact le_antisymm ((Finset.single_le_sum (fun b hb ↦ hz.nonneg hk
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hb))))
    (Finset.mem_erase.mpr ⟨Ne.symm hkr, Finset.mem_range.mpr (Nat.lt_succ_of_le hrj)⟩)).trans_eq
    hrowk) (hz.nonneg hk hrj)

private lemma sum_prod_factor (I J : Finset ℕ) (α : ℝ) (u v w : ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ J, α * (u a * v b) * w a) = (α * ∑ b ∈ J, v b) * ∑ a ∈ I, u a * w a := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

section FactFour

variable {N i j : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}

private lemma exists_plan_improve_diag_at {r : ℕ} {z : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hij : i ≤ j) (hj : j ≤ N) (hr : r ≤ i) (hz : IsMannPlan m i j z) :
    ∃ z', IsMannPlan m i j z' ∧
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          z' a b * (ℓ * mannOTDist m ℓ ((a : ℤ) - 1) ((b : ℤ) - 1))) ≤
        (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          z a b * (ℓ * mannOTDist m ℓ ((a : ℤ) - 1) ((b : ℤ) - 1))) ∧
      z' r r = min (m i r) (m j r) ∧
      ∀ k ≤ i, z k k = min (m i k) (m j k) → z' k k = min (m i k) (m j k) := by
  have hrj : r ≤ j := hr.trans hij
  rcases eq_or_lt_of_le (le_min (hz.le_row hr hrj) (hz.le_col hr hrj)) with heq | hlt
  · exact ⟨z, hz, le_rfl, heq, fun _ _ hk ↦ hk⟩
  let Δ := min (m i r) (m j r) - z r r; let R := m i r - z r r; let C := m j r - z r r
  have hΔpos : 0 < Δ := sub_pos.mpr hlt
  have hΔR : Δ ≤ R := sub_le_sub_right (min_le_left _ _) _
  have hΔC : Δ ≤ C := sub_le_sub_right (min_le_right _ _) _
  have hRpos : 0 < R := hΔpos.trans_le hΔR; have hCpos : 0 < C := hΔpos.trans_le hΔC
  have hRne : R ≠ 0 := hRpos.ne'; have hCne : C ≠ 0 := hCpos.ne'
  have h1R : 0 ≤ 1 - Δ / R := sub_nonneg.mpr ((div_le_one hRpos).mpr hΔR)
  have h1C : 0 ≤ 1 - Δ / C := sub_nonneg.mpr ((div_le_one hCpos).mpr hΔC)
  have hmemI : r ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
  have hmemJ : r ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hrj)
  have hsumJ_zr : ∑ b ∈ (Finset.range (j + 1)).erase r, z r b = R := by
    rw [sum_erase_diagonal hrj, hz.row_sum hr]
  have hsumI_zr : ∑ a ∈ (Finset.range (i + 1)).erase r, z a r = C := by
    rw [sum_erase_diagonal hr, hz.col_sum hrj]
  let z' := reroutePlan z r Δ R C
  have hz'plan : IsMannPlan m i j z' := by
    refine ⟨fun a ha b hb ↦ ?_, fun a ha ↦ reroutePlan_row_sum hr hrj hz hRne hCne ha,
      fun b hb ↦ ?_⟩
    · dsimp only [z', reroutePlan]; split_ifs
      · exact add_nonneg (hz.nonneg hr hrj) hΔpos.le
      · exact mul_nonneg (hz.nonneg hr hb) h1R
      · exact mul_nonneg (hz.nonneg ha hrj) h1C
      · exact add_nonneg (hz.nonneg ha hb)
          (mul_nonneg (div_nonneg hΔpos.le (mul_nonneg hRpos.le hCpos.le))
            (mul_nonneg (hz.nonneg ha hrj) (hz.nonneg hr hb)))
    · simpa only [z', reroutePlan_symm] using reroutePlan_row_sum hrj hr hz.symm hCne hRne hb
  refine ⟨z', hz'plan, ?_, by simp [z', reroutePlan, Δ], ?_⟩
  · let c : ℕ → ℕ → ℝ := fun a b ↦ ℓ * mannOTDist m ℓ ((a : ℤ) - 1) ((b : ℤ) - 1)
    have hcrr : c r r = 0 := by
      dsimp only [c]; rw [mannOTDist_self hm hℓ₀ (by omega) (by omega), mul_zero]
    have hsplit : ∀ f : ℕ → ℕ → ℝ,
        (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), f a b) =
          f r r + (∑ b ∈ (Finset.range (j + 1)).erase r, f r b) +
            (∑ a ∈ (Finset.range (i + 1)).erase r, f a r) +
            ∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r, f a b := by
      intro f; rw [← Finset.add_sum_erase _ _ hmemI, ← Finset.add_sum_erase _ _ hmemJ,
        Finset.sum_congr rfl fun a (_ : a ∈ (Finset.range (i + 1)).erase r) ↦
          (Finset.add_sum_erase _ _ hmemJ).symm, Finset.sum_add_distrib]; ring
    rw [hsplit (fun a b ↦ z' a b * c a b), hsplit (fun a b ↦ z a b * c a b)]
    have h1 : z' r r * c r r = z r r * c r r := by rw [hcrr, mul_zero, mul_zero]
    have h2 : (∑ b ∈ (Finset.range (j + 1)).erase r, z' r b * c r b) =
        (1 - Δ / R) * ∑ b ∈ (Finset.range (j + 1)).erase r, z r b * c r b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp only [z', reroutePlan, (Finset.mem_erase.mp hb).1, and_false, ↓reduceIte]; ring
    have h3 : (∑ a ∈ (Finset.range (i + 1)).erase r, z' a r * c a r) =
        (1 - Δ / C) * ∑ a ∈ (Finset.range (i + 1)).erase r, z a r * c a r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [z', reroutePlan, (Finset.mem_erase.mp ha).1, false_and, ↓reduceIte]; ring
    have htermA : (∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r,
        Δ / (R * C) * (z a r * z r b) * c a r) =
        (Δ / C) * ∑ a ∈ (Finset.range (i + 1)).erase r, z a r * c a r := by
      rw [sum_prod_factor, hsumJ_zr]; congr 1; field_simp
    have htermB : (∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r,
        Δ / (R * C) * (z a r * z r b) * c r b) =
        (Δ / R) * ∑ b ∈ (Finset.range (j + 1)).erase r, z r b * c r b := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ b a, Δ / (R * C) * (z a r * z r b) * c r b =
        Δ / (R * C) * (z r b * z a r) * c r b from fun _ _ ↦ by ring]
      rw [sum_prod_factor, hsumI_zr]; congr 1; field_simp
    have h4 : (∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r,
          z' a b * c a b) ≤
        (∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r,
          z a b * c a b) +
          (Δ / C) * (∑ a ∈ (Finset.range (i + 1)).erase r, z a r * c a r) +
          (Δ / R) * ∑ b ∈ (Finset.range (j + 1)).erase r, z r b * c r b := by
      calc
        (∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r,
            z' a b * c a b) ≤
          ∑ a ∈ (Finset.range (i + 1)).erase r, ∑ b ∈ (Finset.range (j + 1)).erase r,
            (z a b * c a b + Δ / (R * C) * (z a r * z r b) * (c a r + c r b)) := by
          refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
          have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
          have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hb))
          simp only [z', reroutePlan, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1,
            and_self, ↓reduceIte, add_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (div_nonneg hΔpos.le (mul_nonneg hRpos.le hCpos.le))
              (mul_nonneg (hz.nonneg ha' hrj) (hz.nonneg hr hb'))))
          dsimp only [c]; rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (mannOTDist_triangle hm hℓ₀ hℓ₁ (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)) hℓ₀.le
        _ = _ := by simp only [mul_add, ← add_assoc, Finset.sum_add_distrib, htermA, htermB]
    rw [h1, h2, h3]; linarith
  · intro k hk hzk
    by_cases hkr : k = r
    · rw [hkr]; simp [z', reroutePlan, Δ]
    · rcases min_cases (m i k) (m j k) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · simp [z', reroutePlan, hkr,
          off_diag_eq_zero_of_row_eq hz hk (hk.trans hij) hrj hkr (hzk.trans hmin), hzk]
      · simp [z', reroutePlan, hkr,
          off_diag_eq_zero_of_row_eq hz.symm (hk.trans hij) hk hr hkr (hzk.trans hmin), hzk]

/-- Existence of a diagonal-maximizing optimal transport plan: whenever `0 ≤ i ≤ j ≤ N` and
`0 < ℓ ≤ 1`, there exists an optimal transport plan `z` attaining `mannOTDist m ℓ i j` such that
`z k k = min (m i k) (m j k)` for all `0 ≤ k ≤ i`. -/
theorem exists_isMannPlan_diag_min (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hij : i ≤ j) (hj : j ≤ N) :
    ∃ z, IsMannPlan m i j z ∧
      mannOTDist m ℓ (i : ℤ) (j : ℤ) =
        (∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))) ∧
      ∀ k ≤ i, z k k = min (m i k) (m j k) := by
  have hi : i ≤ N := hij.trans hj
  suffices hstep : ∀ K ≤ i + 1, ∃ z, IsMannPlan m i j z ∧
      mannOTDist m ℓ (i : ℤ) (j : ℤ) =
        (∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          z k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))) ∧
      ∀ k < K, z k k = min (m i k) (m j k) by
    obtain ⟨z, hz, hcost, hdiag⟩ := hstep (i + 1) le_rfl
    exact ⟨z, hz, hcost, fun k hk ↦ hdiag k (Nat.lt_succ_of_le hk)⟩
  intro K
  induction K with
  | zero =>
    intro _; obtain ⟨z, hz, hcost⟩ := exists_isMannPlan_mannOTDist hm ℓ hi hj
    exact ⟨z, hz, hcost, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr1
    have hr : r ≤ i := Nat.lt_succ_iff.mp hr1
    obtain ⟨z, hz, hcost, hprev⟩ := ih (Nat.le_of_succ_le hr1)
    obtain ⟨z', hz', hle, hrr, hkeep⟩ := exists_plan_improve_diag_at hm hℓ₀ hℓ₁ hij hj hr hz
    refine ⟨z', hz', le_antisymm (mannOTDist_le_of_isMannPlan hm ℓ hi hj hz')
      (hle.trans_eq hcost.symm), fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkr | rfl
    · exact hkeep k (hkr.le.trans hr) (hprev k hkr)
    · exact hrr

/-- Closed-form left boundary distance `mannOTDist m ℓ 0 j = 1 - m j 0` for `j ≤ N` and `0 < ℓ`. -/
theorem mannOTDist_zero_left (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ) (hj : j ≤ N) :
    mannOTDist m ℓ 0 (j : ℤ) = 1 - m j 0 := by
  obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm ℓ (Nat.zero_le N) hj
  have hz0 : ∀ l ≤ j, z 0 l = m j l := fun _ hl ↦ by simpa using hz.col_sum hl
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hdist, Finset.sum_range_one, Finset.sum_range_succ']
  have h0 : z 0 0 * (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (((0 : ℕ) : ℤ) - 1)) = 0 := by simp
  have hsum : (∑ r ∈ Finset.range j,
      z 0 (r + 1) * (ℓ * mannOTDist m ℓ (((0 : ℕ) : ℤ) - 1) (((r + 1 : ℕ) : ℤ) - 1))) =
      ∑ r ∈ Finset.range j, m j (r + 1) := Finset.sum_congr rfl fun r hr ↦ by
    rw [hz0 (r + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hr)),
      show (((0 : ℕ) : ℤ) - 1) = -1 from rfl,
      show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by omega,
      mannOTDist_neg_one_nat, mul_one_div_cancel hℓ.ne', mul_one]
  rw [hsum, h0, add_zero]
  have htot := hm.sum_eq_one hj; rw [Finset.sum_range_succ'] at htot; linarith

/-- Closed-form right boundary distance `mannOTDist m ℓ i 0 = 1 - m i 0` for `i ≤ N` and `0 < ℓ`. -/
theorem mannOTDist_zero_right (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ) (hi : i ≤ N) :
    mannOTDist m ℓ (i : ℤ) 0 = 1 - m i 0 := by
  rw [mannOTDist_comm, mannOTDist_zero_left hm hℓ hi]

/-- Closed-form initial step distance `mannOTDist m ℓ 0 1 = m 1 1` when `1 ≤ N` and `0 < ℓ`. -/
theorem mannOTDist_zero_one (hm : IsMannCoeffs N m) (hℓ : 0 < ℓ) (hN : 1 ≤ N) :
    mannOTDist m ℓ 0 1 = m 1 1 := by
  have h := mannOTDist_zero_left hm hℓ hN
  have htot := hm.sum_eq_one hN; rw [Finset.sum_range_succ, Finset.sum_range_one] at htot
  simpa [show ((1 : ℕ) : ℤ) = 1 from rfl] using h.trans (by linarith)

end FactFour

end Papers.arxiv_2609_08151

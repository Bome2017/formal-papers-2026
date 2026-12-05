module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Combinatorics.SpectralGraph.LaplacianZero

/-!
# Switching Signals, Leader-Follower Networks, and Left Matrix Products

This module establishes the foundational definitions and basic algebraic and graph-theoretic
identities for leader-following consensus over jointly connected switching networks under standard
Lean axioms:

1. **Left-ordered matrix products (`leftProd`)**: half-open products
   $\prod_{r=a}^{b-1} f(r) = f(b-1)\cdots f(a)$, splitting, index shifting, transpose reversal,
   submultiplicative $\ell^2$-operator norm bounds, and telescoping difference bounds.
2. **Piecewise constant switching signals (`SwitchingSignal`, `IsPiecewiseConstant`)**: dwell-time
   separation, strict monotonicity of switching instants, interval partition of $[0, \infty)$, and
   sub-interval counting bounds over joint-connectivity epochs.
3. **Switching communication networks (`SwitchingNetwork`)**: $(0,1)$-adjacency entries, follower
   subdigraphs and Laplacians, leader-pinning diagonal matrices $\Delta$, leader-follower matrices
   $\mathcal{H} = \mathcal{L} + \Delta$, block partition of the full $(N+1)\times(N+1)$ Laplacian,
   undirectedness (`IsUndirectedFollowerGraph`), leader-follower joint connectivity
   (`IsJointlyConnectedSwitching`), and leaderless joint connectivity
   (`IsJointlyConnectedLeaderless`) together with the nullspace characterization of the summed
   follower Laplacian and its Kronecker lift.

## Main declarations (`Papers.arxiv_2602_07975`)

- `leftProd`, `leftProd_def`, `leftProd_of_le`, `leftProd_succ_right`, `leftProd_succ_left`,
  `leftProd_split`, `leftProd_congr`, `leftProd_shift_zero`, `leftProd_transpose`,
  `l2_opNorm_leftProd_le`, `leftProd_sub_leftProd`, `leftProd_sub_leftProd_norm_le`.
- `SwitchingSignal`, `IsPiecewiseConstant`, `subseq_card_le_ceil`, `subseq_add_card_le_ceil_mul`,
  `instants_subseq_add_sub_le`, `exists_subseq_block`, `instants_step_le_of_subseq`.
- `SwitchingNetwork`, `adjEntry`, `followerDigraph`, `followerAdjMatrix`, `followerLaplacian`,
  `leaderPinningDiag`, `leaderFollowerMatrix`, `fullLaplacian`, `leadFollowEquiv`,
  `fullLaplacian_eq_fromBlocks`, `unionDigraph`, `IsUndirectedFollowerGraph`,
  `IsJointlyConnectedSwitching`, `unionFollowerGraph`, `IsJointlyConnectedLeaderless`,
  `leaderless_sum_laplacian_mulVec_eq_zero_iff`, `leaderless_sum_laplacian_ker_eq`,
  `leaderless_sum_laplacian_kronecker_ker_eq`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`):
  - Section I Notation: `leftProd`, `SwitchingSignal`, `IsPiecewiseConstant`.
  - Section II: `SwitchingNetwork`, `fullLaplacian_eq_fromBlocks`, `leaderFollowerMatrix`,
    `IsUndirectedFollowerGraph`, `IsJointlyConnectedSwitching`, `IsJointlyConnectedLeaderless`,
    `leaderless_sum_laplacian_ker_eq`,
    `leaderless_sum_laplacian_kronecker_ker_eq`.
  - Appendix A: `adjEntry`, `followerDigraph`, `followerLaplacian`,
    `unionDigraph`.
-/

public section

open Finset Function Matrix Relation
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Left-Ordered Matrix Products -/

section LeftProd

/-- Left-ordered product $\prod_{r=a}^{b-1} f(r) = f(b-1) \cdots f(a)$ when $a < b$,
and $1$ when $b \le a$. -/
@[expose] def leftProd {α : Type*} [Mul α] [One α] (f : ℕ → α) (a b : ℕ) : α :=
  Nat.rec (motive := fun _ ↦ α) 1 (fun k acc ↦ f (a + k) * acc) (b - a)

/-- Definitional expansion of `leftProd`. -/
theorem leftProd_def {α : Type*} [Mul α] [One α] (f : ℕ → α) (a b : ℕ) :
    leftProd f a b = Nat.rec (motive := fun _ ↦ α) 1 (fun k acc ↦ f (a + k) * acc) (b - a) :=
  rfl

/-- When the upper index is at most the lower index, `leftProd` evaluates to `1`. -/
@[simp] theorem leftProd_of_le {α : Type*} [Mul α] [One α] (f : ℕ → α) {a b : ℕ} (h : b ≤ a) :
    leftProd f a b = 1 := by simp [leftProd_def, Nat.sub_eq_zero_of_le h]

/-- Right-endpoint step formula for `leftProd`: for $a \le b$,
`leftProd f a (b + 1) = f b * leftProd f a b`. -/
theorem leftProd_succ_right {α : Type*} [Mul α] [One α] (f : ℕ → α) {a b : ℕ} (h : a ≤ b) :
    leftProd f a (b + 1) = f b * leftProd f a b := by
  simp only [leftProd_def, show b + 1 - a = (b - a) + 1 by omega, show a + (b - a) = b by omega]

/-- Left-endpoint step formula for `leftProd` in a monoid: for $a < b$,
`leftProd f a b = leftProd f (a + 1) b * f a`. -/
theorem leftProd_succ_left {α : Type*} [Monoid α] (f : ℕ → α) {a b : ℕ} (h : a < b) :
    leftProd f a b = leftProd f (a + 1) b * f a := by
  have hle : a + 1 ≤ b := h; clear h
  induction b, hle using Nat.le_induction with
  | base => simp [leftProd_succ_right f le_rfl]
  | succ k hk ih => rw [leftProd_succ_right f (by omega), leftProd_succ_right f hk, ih, mul_assoc]

/-- Multiplicative splitting of `leftProd` at an intermediate index $a \le c \le b$:
`leftProd f a b = leftProd f c b * leftProd f a c`. -/
theorem leftProd_split {α : Type*} [Monoid α] (f : ℕ → α) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    leftProd f a b = leftProd f c b * leftProd f a c := by
  induction b, hcb using Nat.le_induction with
  | base => rw [leftProd_of_le f le_rfl, one_mul]
  | succ k hk ih =>
    rw [leftProd_succ_right f (hac.trans hk), leftProd_succ_right f hk, ih, mul_assoc]

/-- Congruence for `leftProd` when two sequences agree on `Finset.Ico a b`. -/
theorem leftProd_congr {α : Type*} [Mul α] [One α] {f g : ℕ → α} {a b : ℕ}
    (hfg : ∀ r ∈ Finset.Ico a b, f r = g r) : leftProd f a b = leftProd g a b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases le_or_gt a b with hab | hab
    · rw [leftProd_succ_right f hab, leftProd_succ_right g hab,
        hfg b (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩)]
      congr 1; exact ih fun r hr ↦ hfg r (Finset.Ico_subset_Ico_right (Nat.le_succ b) hr)
    · rw [leftProd_of_le f hab, leftProd_of_le g hab]

/-- Index-shifting identity re-centering `leftProd f a (a + d)` at lower index `0`. -/
theorem leftProd_shift_zero {α : Type*} [Mul α] [One α] (f : ℕ → α) (a d : ℕ) :
    leftProd f a (a + d) = leftProd (fun i ↦ f (a + i)) 0 d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, leftProd_succ_right f (Nat.le_add_right a d),
      leftProd_succ_right _ (Nat.zero_le d), ih]

private lemma leftProd_shift_one {α : Type*} [Mul α] [One α] (f : ℕ → α) (a b : ℕ) :
    leftProd (fun r ↦ f (r + 1)) a b = leftProd f (a + 1) (b + 1) := by
  simp only [leftProd_def, show b + 1 - (a + 1) = b - a by omega]
  congr 1; funext k acc; rw [Nat.add_right_comm]

/-- Transpose reversal identity for `leftProd`:
`(leftProd f a b)ᵀ = leftProd (fun r ↦ (f (a + b - 1 - r))ᵀ) a b`. -/
theorem leftProd_transpose {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (f : ℕ → Matrix n n R) (a b : ℕ) :
    (leftProd f a b)ᵀ = leftProd (fun r ↦ (f (a + b - 1 - r))ᵀ) a b := by
  by_cases hab : b ≤ a
  · rw [leftProd_of_le f hab, leftProd_of_le _ hab, Matrix.transpose_one]
  · push Not at hab
    have hle : a + 1 ≤ b := hab; clear hab
    induction b, hle using Nat.le_induction with
    | base => simp [leftProd_succ_right _ le_rfl]
    | succ k hk ih =>
      have hak : a ≤ k := by omega
      rw [leftProd_succ_right f hak, Matrix.transpose_mul, ih,
        leftProd_succ_left (fun r ↦ (f (a + (k + 1) - 1 - r))ᵀ) (Nat.lt_succ_of_le hak)]
      congr 1
      · rw [show (fun r ↦ (f (a + (k + 1) - 1 - r))ᵀ) = (fun r ↦ (f (a + k - r))ᵀ) from
            funext fun r ↦ by rw [show a + (k + 1) - 1 - r = a + k - r by omega],
          ← leftProd_shift_one (fun r ↦ (f (a + k - r))ᵀ) a k]
        congr 1; funext r; rw [Nat.sub_add_eq, Nat.sub_right_comm]
      · congr 2; omega

/-- Submultiplicative $\ell^2$-operator norm bound for `leftProd`. -/
theorem l2_opNorm_leftProd_le {d : Type*} [Fintype d] [DecidableEq d]
    (f : ℕ → Matrix d d ℝ) (a b : ℕ) :
    ‖leftProd f a b‖ ≤ ∏ r ∈ Finset.Ico a b, ‖f r‖ := by
  by_cases hab : b ≤ a
  · rw [leftProd_of_le f hab, Finset.Ico_eq_empty_of_le hab, Finset.prod_empty]
    exact Matrix.l2_opNorm_one_le
  · push Not at hab
    have hle : a + 1 ≤ b := hab; clear hab
    induction b, hle using Nat.le_induction with
    | base => simp [leftProd_succ_right f le_rfl]
    | succ k hk ih =>
      have hak : a ≤ k := by omega
      rw [leftProd_succ_right f hak, Finset.prod_Ico_succ_top hak, mul_comm]
      exact (Matrix.l2_opNorm_mul (f k) (leftProd f a k)).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Algebraic telescoping identity for `leftProd`:
`leftProd g a b - leftProd h a b =
  ∑ s ∈ Finset.Ico a b, leftProd g (s + 1) b * (g s - h s) * leftProd h a s`. -/
theorem leftProd_sub_leftProd {α : Type*} [Ring α] (g h : ℕ → α) (a b : ℕ) :
    leftProd g a b - leftProd h a b =
      ∑ s ∈ Finset.Ico a b, leftProd g (s + 1) b * (g s - h s) * leftProd h a s := by
  by_cases hab : b ≤ a
  · rw [leftProd_of_le g hab, leftProd_of_le h hab, sub_self,
      Finset.Ico_eq_empty_of_le hab, Finset.sum_empty]
  · push Not at hab
    have hle : a + 1 ≤ b := hab; clear hab
    induction b, hle using Nat.le_induction with
    | base => simp [leftProd_succ_right _ le_rfl]
    | succ k hk ih =>
      have hak : a ≤ k := by omega
      rw [leftProd_succ_right g hak, leftProd_succ_right h hak, Finset.sum_Ico_succ_top hak,
        show g k * leftProd g a k - h k * leftProd h a k =
          g k * (leftProd g a k - leftProd h a k) + (g k - h k) * leftProd h a k from by
          rw [mul_sub, sub_mul]; abel, ih, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← mul_assoc, ← mul_assoc, leftProd_succ_right g (Finset.mem_Ico.mp hs).2]
      · rw [leftProd_of_le g le_rfl, one_mul]

/-- Telescoping $\ell^2$-operator norm bound for the difference of two `leftProd` products. -/
theorem leftProd_sub_leftProd_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    (g h : ℕ → Matrix d d ℝ) (a b : ℕ) :
    ‖leftProd g a b - leftProd h a b‖ ≤
      ∑ s ∈ Finset.Ico a b,
        (∏ r ∈ Finset.Ico (s + 1) b, ‖g r‖) * ‖g s - h s‖ * (∏ r ∈ Finset.Ico a s, ‖h r‖) := by
  rw [leftProd_sub_leftProd]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (l2_opNorm_leftProd_le g (s + 1) b) (norm_nonneg _))
      (l2_opNorm_leftProd_le h a s) (norm_nonneg _) (by positivity))

end LeftProd

/-! ### 2. Piecewise Constant Switching Signals -/

section SwitchingSignals

/-- Piecewise constant switching signal over `n₀` finite modes with switching instants and dwell
time. -/
@[ext]
structure SwitchingSignal (n₀ : ℕ) where
  /-- Active switching mode $\sigma(t) \in \mathrm{Fin}\,n_0$ at time $t \in \mathbb{R}$. -/
  mode : ℝ → Fin n₀
  /-- Sequence of switching instants $t_0, t_1, t_2, \dots$. -/
  instants : ℕ → ℝ
  /-- Positive dwell-time lower bound $\tau$ between consecutive switching instants. -/
  dwellTime : ℝ

/-- Predicate asserting `τ > 0`, `t₀ = 0`, step `≥ τ`, and right-constancy on `[t_j, t_{j+1})`. -/
def IsPiecewiseConstant {n₀ : ℕ} (S : SwitchingSignal n₀) : Prop :=
  0 < S.dwellTime ∧ S.instants 0 = 0 ∧ (∀ j : ℕ, S.dwellTime ≤ S.instants (j + 1) - S.instants j) ∧
    ∀ j : ℕ, ∀ s ∈ Set.Ico (S.instants j) (S.instants (j + 1)), S.mode s = S.mode (S.instants j)

/-- Definitional unfolding of `IsPiecewiseConstant`. -/
theorem isPiecewiseConstant_def {n₀ : ℕ} (S : SwitchingSignal n₀) : IsPiecewiseConstant S =
    (0 < S.dwellTime ∧ S.instants 0 = 0 ∧ (∀ j : ℕ, S.dwellTime ≤ S.instants (j + 1) -
    S.instants j) ∧ ∀ j : ℕ, ∀ s ∈ Set.Ico (S.instants j) (S.instants (j + 1)),
    S.mode s = S.mode (S.instants j)) := by rfl

/-- Characterization of `IsPiecewiseConstant`. -/
@[simp, grind =] theorem isPiecewiseConstant_iff {n₀ : ℕ} {S : SwitchingSignal n₀} :
    IsPiecewiseConstant S ↔ 0 < S.dwellTime ∧ S.instants 0 = 0 ∧ (∀ j : ℕ, S.dwellTime ≤
    S.instants (j + 1) - S.instants j) ∧ ∀ j : ℕ, ∀ s ∈ Set.Ico (S.instants j)
    (S.instants (j + 1)), S.mode s = S.mode (S.instants j) := by rfl

namespace IsPiecewiseConstant

/-- Positivity of the dwell time of a piecewise constant switching signal. -/
theorem dwellTime_pos {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) :
    0 < S.dwellTime := hS.1

/-- The initial switching instant is `0`. -/
theorem instants_zero {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) :
    S.instants 0 = 0 := hS.2.1

/-- Consecutive switching instants are separated by at least the dwell time. -/
theorem instants_step {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (j : ℕ) :
    S.dwellTime ≤ S.instants (j + 1) - S.instants j := hS.2.2.1 j

/-- The switching mode is constant on each half-open switching interval `[t_j, t_{j+1})`. -/
theorem mode_const {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (j : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ico (S.instants j) (S.instants (j + 1))) :
    S.mode s = S.mode (S.instants j) := hS.2.2.2 j s hs

/-- The sequence of switching instants is strictly increasing. -/
theorem instants_strictMono {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) :
    StrictMono S.instants :=
  strictMono_nat_of_lt_succ fun j ↦ by linarith [hS.dwellTime_pos, hS.instants_step j]

/-- Every switching instant is nonnegative. -/
theorem instants_nonneg {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (j : ℕ) :
    0 ≤ S.instants j := hS.instants_zero ▸ hS.instants_strictMono.monotone (Nat.zero_le j)

/-- Linear lower bound `(j : ℝ) * S.dwellTime ≤ S.instants j` on switching instants. -/
theorem instants_ge_mul {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (j : ℕ) :
    (j : ℝ) * S.dwellTime ≤ S.instants j := by
  induction j with
  | zero => simp [hS.instants_zero]
  | succ j ih => push_cast; linarith [hS.instants_step j]

/-- Every nonnegative real time `t ≥ 0` belongs to a switching interval `[t_j, t_{j+1})`. -/
theorem exists_interval {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    {t : ℝ} (ht : 0 ≤ t) : ∃ j : ℕ, t ∈ Set.Ico (S.instants j) (S.instants (j + 1)) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (t / S.dwellTime)
  have hex : ∃ m : ℕ, t < S.instants m :=
    ⟨M, ((div_lt_iff₀ hS.dwellTime_pos).mp hM).trans_le (hS.instants_ge_mul M)⟩
  obtain ⟨m, hm_spec, hm_min⟩ : ∃ m : ℕ, t < S.instants m ∧ ∀ k < m, ¬ t < S.instants k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0] at hm_spec; linarith [hS.instants_zero]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  exact ⟨j, not_lt.mp (hm_min j (Nat.lt_succ_self j)), hm_spec⟩

/-- Uniqueness of the switching interval `[t_j, t_{j+1})` containing a given time `t`. -/
theorem interval_unique {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    {t : ℝ} {i j : ℕ} (hi : t ∈ Set.Ico (S.instants i) (S.instants (i + 1)))
    (hj : t ∈ Set.Ico (S.instants j) (S.instants (j + 1))) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exfalso; linarith [hi.2, hj.1, hS.instants_strictMono.monotone (Nat.succ_le_of_lt hij)]
  · rfl
  · exfalso; linarith [hj.2, hi.1, hS.instants_strictMono.monotone (Nat.succ_le_of_lt hij)]

end IsPiecewiseConstant

private lemma instants_sub_ge_mul {n₀ : ℕ} {S : SwitchingSignal n₀}
    (hS : IsPiecewiseConstant S) (a d : ℕ) :
    (d : ℝ) * S.dwellTime ≤ S.instants (a + d) - S.instants a := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc]; push_cast; linarith [hS.instants_step (a + d)]

/-- Telescoping sum of consecutive switching durations over `Finset.Ico a b`. -/
theorem sum_instants_sub_Ico {n₀ : ℕ} (S : SwitchingSignal n₀) {a b : ℕ} (hab : a ≤ b) :
    (∑ r ∈ Finset.Ico a b, (S.instants (r + 1) - S.instants r)) =
      S.instants b - S.instants a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- Each subsequence interval `[t_{j_k}, t_{j_{k+1}})` contains at most `⌈Tc / τ⌉` subintervals. -/
theorem subseq_card_le_ceil {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq) {Tc : ℝ}
    (hTc : ∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) (k : ℕ) :
    subseq (k + 1) - subseq k ≤ Nat.ceil (Tc / S.dwellTime) := by
  have hmul := instants_sub_ge_mul hS (subseq k) (subseq (k + 1) - subseq k)
  rw [Nat.add_sub_cancel' (hsub.monotone (Nat.le_succ k))] at hmul
  exact Nat.cast_le.mp (((le_div_iff₀ hS.dwellTime_pos).mpr (hmul.trans (hTc k))).trans
    (Nat.le_ceil _))

/-- Over `ℓ` consecutive subsequence blocks, the number of switching subintervals is at most
`⌈Tc / τ⌉ * ℓ`. -/
theorem subseq_add_card_le_ceil_mul {n₀ : ℕ} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq) {Tc : ℝ}
    (hTc : ∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) (k ℓ : ℕ) :
    subseq (k + ℓ) - subseq k ≤ Nat.ceil (Tc / S.dwellTime) * ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h1 := hsub.monotone (Nat.le_add_right k ℓ)
    have h2 := hsub.monotone (Nat.le_succ (k + ℓ))
    have hstep := subseq_card_le_ceil hS hsub hTc (k + ℓ)
    rw [← Nat.add_assoc, Nat.mul_succ]; omega

/-- Over `ℓ` consecutive subsequence blocks, the elapsed time `t_{j_{k+ℓ}} - t_{j_k}` is at most
`Tc * ℓ`. -/
theorem instants_subseq_add_sub_le {n₀ : ℕ} (S : SwitchingSignal n₀) {subseq : ℕ → ℕ}
    {Tc : ℝ} (hTc : ∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc)
    (k ℓ : ℕ) : S.instants (subseq (k + ℓ)) - S.instants (subseq k) ≤ Tc * (ℓ : ℝ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [← Nat.add_assoc]; push_cast; linarith [hTc (k + ℓ)]

/-- Every switching index `j : ℕ` falls into a coarse block `[subseq (κ * ℓ), subseq ((κ+1)*ℓ))`
whenever `subseq` is strictly monotone with `subseq 0 = 0` and `0 < ℓ`. -/
theorem exists_subseq_block {subseq : ℕ → ℕ} (hsub : StrictMono subseq) (h0 : subseq 0 = 0)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) :
    ∃ κ : ℕ, subseq (κ * ℓ) ≤ j ∧ j < subseq ((κ + 1) * ℓ) := by
  classical
  have hmono : StrictMono (fun m : ℕ ↦ subseq (m * ℓ)) :=
    hsub.comp (strictMono_nat_of_lt_succ fun m ↦ by rw [Nat.succ_mul]; omega)
  have hex : ∃ m : ℕ, j < subseq (m * ℓ) :=
    ⟨j + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hmono.id_le (j + 1))⟩
  obtain ⟨m, hm_spec, hm_min⟩ :
      ∃ m : ℕ, j < subseq (m * ℓ) ∧ ∀ k < m, ¬ j < subseq (k * ℓ) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  have hm_ne : m ≠ 0 := fun hm0 ↦ by simp [hm0, h0] at hm_spec
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  exact ⟨κ, not_lt.mp (hm_min κ (Nat.lt_succ_self κ)), hm_spec⟩

/-- Every single switching duration `t_{j+1} - t_j` is bounded above by `Tc`. -/
theorem instants_step_le_of_subseq {n₀ : ℕ} {S : SwitchingSignal n₀}
    (hS : IsPiecewiseConstant S) {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (h0 : subseq 0 = 0) {Tc : ℝ}
    (hTc : ∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) (j : ℕ) :
    S.instants (j + 1) - S.instants j ≤ Tc := by
  obtain ⟨k, hk1, hk2⟩ := exists_subseq_block hsub h0 Nat.one_pos j
  simp only [mul_one] at hk1 hk2
  have hlo : S.instants (subseq k) ≤ S.instants j := hS.instants_strictMono.monotone hk1
  have hhi : S.instants (j + 1) ≤ S.instants (subseq (k + 1)) :=
    hS.instants_strictMono.monotone (Nat.succ_le_of_lt hk2)
  linarith [hTc k]

end SwitchingSignals

/-! ### 3. Switching Networks, Leader-Follower Laplacians, and Joint Connectivity -/

section NetworkLaplacians

/-- Family of `n₀` directed communication graphs on `{0, 1, ..., N}` (leader `0`, `N` followers). -/
@[ext]
structure SwitchingNetwork (N n₀ : ℕ) where
  /-- Directed communication graph $\bar{\mathcal{G}}_p$ on `Fin (N + 1)` in mode `p : Fin n₀`. -/
  graph : Fin n₀ → Digraph (Fin (N + 1))

/-- `(0, 1)`-adjacency entry `a_{uv}`: `1` when `u ≠ v` and `(v, u)` is an arc in `G`, else `0`. -/
noncomputable def adjEntry {N : ℕ} (G : Digraph (Fin (N + 1))) (u v : Fin (N + 1)) : ℝ :=
  by classical exact if u ≠ v ∧ G.Adj v u then 1 else 0

/-- Definitional unfolding of `adjEntry`. -/
theorem adjEntry_def {N : ℕ} (G : Digraph (Fin (N + 1))) (u v : Fin (N + 1)) :
    adjEntry G u v = by classical exact if u ≠ v ∧ G.Adj v u then 1 else 0 := by rfl

/-- Evaluation of `adjEntry` when `u ≠ v` and `(v, u)` is an arc of `G`. -/
@[simp] theorem adjEntry_eq_one {N : ℕ} {G : Digraph (Fin (N + 1))} {u v : Fin (N + 1)}
    (hne : u ≠ v) (hadj : G.Adj v u) : adjEntry G u v = 1 := by
  classical
  rw [adjEntry_def, ite_eq_left_iff]; exact fun h ↦ False.elim (h ⟨hne, hadj⟩)

/-- Evaluation of `adjEntry` when `¬ (u ≠ v ∧ G.Adj v u)`. -/
@[simp] theorem adjEntry_eq_zero {N : ℕ} {G : Digraph (Fin (N + 1))} {u v : Fin (N + 1)}
    (h : ¬ (u ≠ v ∧ G.Adj v u)) : adjEntry G u v = 0 := by
  classical
  rw [adjEntry_def, ite_eq_right_iff]; exact fun hp ↦ False.elim (h hp)

/-- Nonnegativity of `adjEntry`. -/
theorem adjEntry_nonneg {N : ℕ} (G : Digraph (Fin (N + 1))) (u v : Fin (N + 1)) :
    0 ≤ adjEntry G u v := by
  classical
  rw [adjEntry_def]; split_ifs <;> norm_num

/-- Induced follower subdigraph on `Fin N` obtained by restricting `G` to `i.succ`. -/
def followerDigraph {N : ℕ} (G : Digraph (Fin (N + 1))) : Digraph (Fin N) where
  Adj i j := G.Adj i.succ j.succ

/-- Definitional unfolding of `followerDigraph`. -/
theorem followerDigraph_def {N : ℕ} (G : Digraph (Fin (N + 1))) :
    followerDigraph G = ⟨fun i j ↦ G.Adj i.succ j.succ⟩ := by rfl

/-- Adjacency in `followerDigraph G`. -/
@[simp, grind =] theorem followerDigraph_adj {N : ℕ} (G : Digraph (Fin (N + 1))) (i j : Fin N) :
    (followerDigraph G).Adj i j ↔ G.Adj i.succ j.succ := by rfl

/-- Adjacency matrix of the follower subgraph of `G`. -/
noncomputable def followerAdjMatrix {N : ℕ} (G : Digraph (Fin (N + 1))) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ adjEntry G i.succ j.succ

/-- Definitional unfolding of `followerAdjMatrix`. -/
theorem followerAdjMatrix_def {N : ℕ} (G : Digraph (Fin (N + 1))) :
    followerAdjMatrix G = Matrix.of fun i j ↦ adjEntry G i.succ j.succ := by rfl

/-- Entrywise evaluation of `followerAdjMatrix`. -/
@[simp, grind =] theorem followerAdjMatrix_apply {N : ℕ} (G : Digraph (Fin (N + 1))) (i j : Fin N) :
    followerAdjMatrix G i j = adjEntry G i.succ j.succ := by rfl

/-- Laplacian matrix `L` of the follower subgraph of `G`. -/
noncomputable def followerLaplacian {N : ℕ} (G : Digraph (Fin (N + 1))) :
    Matrix (Fin N) (Fin N) ℝ := (followerAdjMatrix G).outLaplacian

/-- Definitional unfolding of `followerLaplacian`. -/
theorem followerLaplacian_def {N : ℕ} (G : Digraph (Fin (N + 1))) :
    followerLaplacian G = (followerAdjMatrix G).outLaplacian := by rfl

/-- Row-wise action of `followerLaplacian G` on `x : Fin N → ℝ`. -/
theorem followerLaplacian_mulVec_apply {N : ℕ} (G : Digraph (Fin (N + 1))) (x : Fin N → ℝ)
    (i : Fin N) : (followerLaplacian G *ᵥ x) i =
    ∑ j : Fin N, adjEntry G i.succ j.succ * (x i - x j) := by
  rw [followerLaplacian_def, Matrix.outLaplacian_mulVec_apply]; rfl

private lemma isSymm_followerAdjMatrix {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) : (followerAdjMatrix G).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, followerAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj j.succ i.succ
    · rw [adjEntry_eq_one (Fin.succ_inj.ne.mpr hij) hadj,
        adjEntry_eq_one (Fin.succ_inj.ne.mpr (Ne.symm hij)) (hsymm hadj)]
    · rw [adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj h), adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj (hsymm h))]

/-- When `followerDigraph G` is symmetric, `followerLaplacian G` equals the combinatorial
Laplacian of `(followerDigraph G).toSimpleGraphInclusive`. -/
theorem followerLaplacian_eq_lapMatrix {N : ℕ} (G : Digraph (Fin (N + 1)))
    [DecidableRel (followerDigraph G).toSimpleGraphInclusive.Adj]
    (hsymm : (followerDigraph G).IsSymmetric) :
    followerLaplacian G = (followerDigraph G).toSimpleGraphInclusive.lapMatrix ℝ := by
  have hadj : followerAdjMatrix G = (followerDigraph G).toSimpleGraphInclusive.adjMatrix ℝ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · by_cases hji : G.Adj j.succ i.succ
      · rw [SimpleGraph.adjMatrix_apply, followerAdjMatrix_apply,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hij, Or.inr hji⟩),
          adjEntry_eq_one (Fin.succ_inj.ne.mpr hij) hji]
      · have hij' : ¬ (followerDigraph G).toSimpleGraphInclusive.Adj i j := by
          rintro ⟨_, h | h⟩ <;> exact hji (by first | exact hsymm h | exact h)
        rw [SimpleGraph.adjMatrix_apply, followerAdjMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hij' h),
          adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hji h)]
  rw [followerLaplacian_def, hadj, SimpleGraph.outLaplacian_adjMatrix (R := ℝ)]

/-- Symmetry of `followerLaplacian G` when `followerDigraph G` is symmetric. -/
theorem isSymm_followerLaplacian_of_isSymmetric {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) : (followerLaplacian G).IsSymm :=
  (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_followerAdjMatrix G hsymm)

/-- Positive semidefiniteness of `followerLaplacian G` when `followerDigraph G` is symmetric. -/
theorem posSemidef_followerLaplacian_of_isSymmetric {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) : (followerLaplacian G).PosSemidef := by
  classical
  rw [followerLaplacian_eq_lapMatrix G hsymm]
  exact (followerDigraph G).toSimpleGraphInclusive.posSemidef_lapMatrix ℝ

/-- Diagonal leader-pinning matrix `Δ = diag(a_{10}, ..., a_{N0})`. -/
noncomputable def leaderPinningDiag {N : ℕ} (G : Digraph (Fin (N + 1))) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i : Fin N ↦ adjEntry G i.succ 0

/-- Definitional unfolding of `leaderPinningDiag`. -/
theorem leaderPinningDiag_def {N : ℕ} (G : Digraph (Fin (N + 1))) :
    leaderPinningDiag G = Matrix.diagonal fun i : Fin N ↦ adjEntry G i.succ 0 := by rfl

/-- Entrywise evaluation of `leaderPinningDiag`. -/
@[simp, grind =] theorem leaderPinningDiag_apply {N : ℕ} (G : Digraph (Fin (N + 1))) (i j : Fin N) :
    leaderPinningDiag G i j = if i = j then adjEntry G i.succ 0 else 0 := by
  rw [leaderPinningDiag_def, Matrix.diagonal_apply]

/-- Quadratic form of `leaderPinningDiag G`. -/
theorem dotProduct_leaderPinningDiag_mulVec {N : ℕ} (G : Digraph (Fin (N + 1)))
    (x : Fin N → ℝ) :
    x ⬝ᵥ (leaderPinningDiag G *ᵥ x) = ∑ i : Fin N, adjEntry G i.succ 0 * x i ^ 2 := by
  simp only [leaderPinningDiag_def, dotProduct, Matrix.mulVec_diagonal, sq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Leader-follower matrix `H = L + Δ`. -/
noncomputable def leaderFollowerMatrix {N : ℕ} (G : Digraph (Fin (N + 1))) :
    Matrix (Fin N) (Fin N) ℝ := followerLaplacian G + leaderPinningDiag G

/-- Definitional unfolding of `leaderFollowerMatrix`. -/
theorem leaderFollowerMatrix_def {N : ℕ} (G : Digraph (Fin (N + 1))) :
    leaderFollowerMatrix G = followerLaplacian G + leaderPinningDiag G := by rfl

/-- Row-wise action of `leaderFollowerMatrix G` on `x : Fin N → ℝ`. -/
theorem leaderFollowerMatrix_mulVec_apply {N : ℕ} (G : Digraph (Fin (N + 1))) (x : Fin N → ℝ)
    (i : Fin N) : (leaderFollowerMatrix G *ᵥ x) i =
    (∑ j : Fin N, adjEntry G i.succ j.succ * (x i - x j)) + adjEntry G i.succ 0 * x i := by
  rw [leaderFollowerMatrix_def, Matrix.add_mulVec, Pi.add_apply, followerLaplacian_mulVec_apply,
    leaderPinningDiag_def, Matrix.mulVec_diagonal]

/-- Quadratic form identity for `leaderFollowerMatrix G`. -/
theorem dotProduct_leaderFollowerMatrix_mulVec_eq {N : ℕ} (G : Digraph (Fin (N + 1)))
    (_hsymm : (followerDigraph G).IsSymmetric) (x : Fin N → ℝ) :
    x ⬝ᵥ (leaderFollowerMatrix G *ᵥ x) =
    x ⬝ᵥ (followerLaplacian G *ᵥ x) + ∑ i : Fin N, adjEntry G i.succ 0 * x i ^ 2 := by
  rw [leaderFollowerMatrix_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_leaderPinningDiag_mulVec]

/-- Nonnegativity of `x ⬝ᵥ (leaderFollowerMatrix G *ᵥ x)` when `followerDigraph G` is symmetric. -/
theorem dotProduct_leaderFollowerMatrix_mulVec {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) (x : Fin N → ℝ) :
    0 ≤ x ⬝ᵥ (leaderFollowerMatrix G *ᵥ x) := by
  rw [dotProduct_leaderFollowerMatrix_mulVec_eq G hsymm x]
  exact add_nonneg (by simpa only [star_trivial] using
    (posSemidef_followerLaplacian_of_isSymmetric G hsymm).dotProduct_mulVec_nonneg x)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (adjEntry_nonneg G i.succ 0) (sq_nonneg _))

/-- Symmetry of `leaderFollowerMatrix G` when `followerDigraph G` is symmetric. -/
theorem isSymm_leaderFollowerMatrix_of_isSymmetric {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) : (leaderFollowerMatrix G).IsSymm :=
  (isSymm_followerLaplacian_of_isSymmetric G hsymm).add (Matrix.isSymm_diagonal _)

/-- Positive semidefiniteness of `leaderFollowerMatrix G` when `followerDigraph G` is symmetric. -/
theorem posSemidef_leaderFollowerMatrix_of_isSymmetric {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) : (leaderFollowerMatrix G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_leaderFollowerMatrix_of_isSymmetric G hsymm))
    fun x ↦ ?_
  simpa only [star_trivial] using dotProduct_leaderFollowerMatrix_mulVec G hsymm x

/-- Vanishing of `x ⬝ᵥ (followerLaplacian G *ᵥ x)` equalizes endpoints across follower edges. -/
theorem eq_of_dotProduct_followerLaplacian_eq_zero {N : ℕ}
    (G : Digraph (Fin (N + 1))) (hsymm : (followerDigraph G).IsSymmetric)
    {x : Fin N → ℝ} (hx : x ⬝ᵥ (followerLaplacian G *ᵥ x) = 0)
    {i j : Fin N} (hadj : G.Adj i.succ j.succ) : x i = x j := by
  classical
  by_cases hij : i = j
  · subst hij; rfl
  · rw [followerLaplacian_eq_lapMatrix G hsymm, ← Matrix.toLinearMap₂'_apply',
      SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj] at hx
    exact hx i j ⟨hij, Or.inl hadj⟩

/-- Vanishing of `x ⬝ᵥ (leaderPinningDiag G *ᵥ x)` forces `x j = 0` at every pinned follower `j`. -/
theorem eq_zero_of_dotProduct_leaderPinningDiag_eq_zero {N : ℕ}
    (G : Digraph (Fin (N + 1))) {x : Fin N → ℝ}
    (hx : x ⬝ᵥ (leaderPinningDiag G *ᵥ x) = 0) {j : Fin N} (hadj : G.Adj 0 j.succ) : x j = 0 := by
  rw [dotProduct_leaderPinningDiag_mulVec] at hx
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    mul_nonneg (adjEntry_nonneg G a.succ 0) (sq_nonneg _)).mp hx j (mem_univ j)
  rw [adjEntry_eq_one (Fin.succ_ne_zero j) hadj, one_mul, sq_eq_zero_iff] at hj; exact hj

/-- Reachability from leader node `0` propagates zero values along directed paths. -/
theorem eq_zero_of_reach_zero_and_quad_zero {N : ℕ} (D : Digraph (Fin (N + 1)))
    (hreach : ∀ i : Fin N, Relation.ReflTransGen D.Adj 0 i.succ) {x : Fin N → ℝ}
    (hpin : ∀ j : Fin N, D.Adj 0 j.succ → x j = 0)
    (hfol : ∀ i j : Fin N, D.Adj i.succ j.succ → x i = x j) : x = 0 := by
  let val : Fin (N + 1) → ℝ := Fin.cases 0 x
  have hval : ∀ v : Fin (N + 1), Relation.ReflTransGen D.Adj 0 v → val v = 0 := by
    intro v hv; induction hv with
    | refl => rfl
    | @tail u v _ huv ih =>
      induction u using Fin.cases <;> induction v using Fin.cases
      · rfl
      · simpa [val] using hpin _ huv
      · rfl
      · simpa [val] using (hfol _ _ huv).symm.trans (by simpa [val] using ih)
  ext i; exact hval i.succ (hreach i)

/-- Full `(N + 1) × (N + 1)` Laplacian matrix of the leader-follower graph `G`. -/
noncomputable def fullLaplacian {N : ℕ} (G : Digraph (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (Matrix.of fun u v ↦ adjEntry G u v).outLaplacian

/-- Definitional unfolding of `fullLaplacian`. -/
theorem fullLaplacian_def {N : ℕ} (G : Digraph (Fin (N + 1))) :
    fullLaplacian G = (Matrix.of fun u v ↦ adjEntry G u v).outLaplacian := by rfl

/-- Equivalence splitting `Fin 1 ⊕ Fin N` into leader `0` and followers `i.succ`. -/
def leadFollowEquiv (N : ℕ) : Fin 1 ⊕ Fin N ≃ Fin (N + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by rcases x with i | i <;> simp [Fin.eq_zero]
  right_inv u := by induction u using Fin.cases <;> rfl

@[simp] theorem leadFollowEquiv_inl (N : ℕ) (i : Fin 1) :
    leadFollowEquiv N (Sum.inl i) = 0 := by rfl

@[simp] theorem leadFollowEquiv_inr (N : ℕ) (i : Fin N) :
    leadFollowEquiv N (Sum.inr i) = i.succ := by rfl

/-- Block partition of `fullLaplacian G` when no directed edge enters the leader node `0`. -/
theorem fullLaplacian_eq_fromBlocks {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hlead : ∀ j : Fin N, ¬ G.Adj j.succ 0) :
    (fullLaplacian G).submatrix (leadFollowEquiv N) (leadFollowEquiv N) =
    Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin N) ℝ)
    (Matrix.replicateCol (Fin 1) (-(leaderPinningDiag G *ᵥ fun _ ↦ 1)))
    (leaderFollowerMatrix G) := by
  have hadj0 : ∀ v : Fin (N + 1), adjEntry G 0 v = 0 := fun v ↦ by
    induction v using Fin.cases <;> [exact adjEntry_eq_zero (by simp);
      exact adjEntry_eq_zero (by simp [hlead _])]
  ext x y; rcases x with i | i <;> rcases y with j | j
  · simp [fullLaplacian_def, Matrix.outLaplacian_apply, Matrix.outWeight_def, hadj0]
  · simp [fullLaplacian_def, Matrix.outLaplacian_apply, hadj0, (Fin.succ_ne_zero j).symm]
  · simp [fullLaplacian_def, Matrix.outLaplacian_apply, leaderPinningDiag_def,
      Matrix.mulVec_diagonal]
  · by_cases hij : i = j
    · subst hij; simp [Matrix.submatrix_apply, fullLaplacian_def, Matrix.outLaplacian_apply,
        Matrix.outWeight_def, leaderFollowerMatrix_def, followerLaplacian_def,
        followerAdjMatrix_apply, leaderPinningDiag_apply, Fin.sum_univ_succ]; ring
    · simp [Matrix.submatrix_apply, fullLaplacian_def, Matrix.outLaplacian_apply,
        leaderFollowerMatrix_def, followerLaplacian_def, followerAdjMatrix_apply,
        leaderPinningDiag_apply, hij]

/-- Union digraph of a switching network over switching indices `r ∈ [a, b)`. -/
def unionDigraph {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (a b : ℕ) : Digraph (Fin (N + 1)) where
  Adj u v := ∃ r ∈ Finset.Ico a b, (net.graph (S.mode (S.instants r))).Adj u v

/-- Definitional unfolding of `unionDigraph`. -/
theorem unionDigraph_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (a b : ℕ) : unionDigraph net S a b =
    ⟨fun u v ↦ ∃ r ∈ Finset.Ico a b, (net.graph (S.mode (S.instants r))).Adj u v⟩ := by rfl

/-- Adjacency characterization in `unionDigraph`. -/
@[simp, grind =] theorem unionDigraph_adj {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (a b : ℕ) (u v : Fin (N + 1)) : (unionDigraph net S a b).Adj u v ↔
    ∃ r ∈ Finset.Ico a b, (net.graph (S.mode (S.instants r))).Adj u v := by rfl

/-- Undirected follower subgraph assumption for all `t ≥ 0`. -/
def IsUndirectedFollowerGraph {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (followerDigraph (net.graph (S.mode t))).IsSymmetric

/-- Definitional unfolding of `IsUndirectedFollowerGraph`. -/
theorem isUndirectedFollowerGraph_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) : IsUndirectedFollowerGraph net S =
    (∀ t : ℝ, 0 ≤ t → (followerDigraph (net.graph (S.mode t))).IsSymmetric) := by rfl

/-- Characterization of `IsUndirectedFollowerGraph`. -/
@[simp, grind =] theorem isUndirectedFollowerGraph_iff {N n₀ : ℕ} {net : SwitchingNetwork N n₀}
    {S : SwitchingSignal n₀} : IsUndirectedFollowerGraph net S ↔
    ∀ t : ℝ, 0 ≤ t → (followerDigraph (net.graph (S.mode t))).IsSymmetric := by rfl

/-- Symmetry of the follower Laplacian at every switching instant `t_r`. -/
theorem isSymm_followerLaplacian {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (r : ℕ) : (followerLaplacian (net.graph (S.mode (S.instants r)))).IsSymm :=
  isSymm_followerLaplacian_of_isSymmetric _ (hund (S.instants r) (hS.instants_nonneg r))

/-- Symmetry of the leader-follower matrix at every switching instant `t_r`. -/
theorem isSymm_leaderFollowerMatrix {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (r : ℕ) : (leaderFollowerMatrix (net.graph (S.mode (S.instants r)))).IsSymm :=
  isSymm_leaderFollowerMatrix_of_isSymmetric _ (hund (S.instants r) (hS.instants_nonneg r))

/-- Positive semidefiniteness of the leader-follower matrix at every switching instant `t_r`. -/
theorem posSemidef_leaderFollowerMatrix {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (r : ℕ) : (leaderFollowerMatrix (net.graph (S.mode (S.instants r)))).PosSemidef :=
  posSemidef_leaderFollowerMatrix_of_isSymmetric _ (hund (S.instants r) (hS.instants_nonneg r))

/-- Joint connectivity of the leader-follower switching network over `{j_k}` with bound `Tc`. -/
def IsJointlyConnectedSwitching {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (subseq : ℕ → ℕ) (Tc : ℝ) : Prop :=
  0 < Tc ∧ StrictMono subseq ∧ subseq 0 = 0 ∧
    (∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) ∧
    ∀ k : ℕ, ∀ i : Fin N,
      Relation.ReflTransGen (unionDigraph net S (subseq k) (subseq (k + 1))).Adj 0 i.succ

/-- Definitional unfolding of `IsJointlyConnectedSwitching`. -/
theorem isJointlyConnectedSwitching_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (subseq : ℕ → ℕ) (Tc : ℝ) :
    IsJointlyConnectedSwitching net S subseq Tc = (0 < Tc ∧ StrictMono subseq ∧ subseq 0 = 0 ∧
    (∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) ∧ ∀ k : ℕ, ∀ i : Fin N,
    Relation.ReflTransGen (unionDigraph net S (subseq k) (subseq (k + 1))).Adj 0 i.succ) := by rfl

/-- Characterization of `IsJointlyConnectedSwitching`. -/
@[simp, grind =] theorem isJointlyConnectedSwitching_iff {N n₀ : ℕ} {net : SwitchingNetwork N n₀}
    {S : SwitchingSignal n₀} {subseq : ℕ → ℕ} {Tc : ℝ} :
    IsJointlyConnectedSwitching net S subseq Tc ↔ 0 < Tc ∧ StrictMono subseq ∧ subseq 0 = 0 ∧
    (∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) ∧ ∀ k : ℕ, ∀ i : Fin N,
    Relation.ReflTransGen (unionDigraph net S (subseq k) (subseq (k + 1))).Adj 0 i.succ := by rfl

/-- Undirected union simple graph on follower vertices over switching indices `[a, b)`. -/
def unionFollowerGraph {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (a b : ℕ) : SimpleGraph (Fin N) :=
  (followerDigraph (unionDigraph net S a b)).toSimpleGraphInclusive

/-- Definitional unfolding of `unionFollowerGraph`. -/
theorem unionFollowerGraph_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (a b : ℕ) : unionFollowerGraph net S a b =
    (followerDigraph (unionDigraph net S a b)).toSimpleGraphInclusive := by rfl

/-- Leaderless joint connectivity of the follower switching graph. -/
def IsJointlyConnectedLeaderless {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (subseq : ℕ → ℕ) (Tc : ℝ) : Prop := 0 < Tc ∧ StrictMono subseq ∧
  subseq 0 = 0 ∧ (∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) ∧
  ∀ k : ℕ, (unionFollowerGraph net S (subseq k) (subseq (k + 1))).Connected

/-- Definitional unfolding of `IsJointlyConnectedLeaderless`. -/
theorem isJointlyConnectedLeaderless_def {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (subseq : ℕ → ℕ) (Tc : ℝ) :
    IsJointlyConnectedLeaderless net S subseq Tc = (0 < Tc ∧ StrictMono subseq ∧ subseq 0 = 0 ∧
    (∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) ∧
    ∀ k : ℕ, (unionFollowerGraph net S (subseq k) (subseq (k + 1))).Connected) := by rfl

/-- Characterization of `IsJointlyConnectedLeaderless`. -/
@[simp, grind =] theorem isJointlyConnectedLeaderless_iff {N n₀ : ℕ} {net : SwitchingNetwork N n₀}
    {S : SwitchingSignal n₀} {subseq : ℕ → ℕ} {Tc : ℝ} :
    IsJointlyConnectedLeaderless net S subseq Tc ↔ 0 < Tc ∧ StrictMono subseq ∧ subseq 0 = 0 ∧
    (∀ k : ℕ, S.instants (subseq (k + 1)) - S.instants (subseq k) ≤ Tc) ∧
    ∀ k : ℕ, (unionFollowerGraph net S (subseq k) (subseq (k + 1))).Connected := by rfl

/-- Under leaderless joint connectivity and undirectedness, the right kernel of the summed
follower Laplacian over `[j_k, j_{k+1})` consists precisely of constant vectors. -/
theorem leaderless_sum_laplacian_mulVec_eq_zero_iff {N n₀ : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedLeaderless net S subseq Tc) (k : ℕ) (x : Fin N → ℝ) :
    (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
      followerLaplacian (net.graph (S.mode (S.instants r)))) *ᵥ x = 0 ↔
    ∃ c : ℝ, x = fun _ ↦ c := by
  classical
  constructor
  · intro hx
    have hq : x ⬝ᵥ ((∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
        followerLaplacian (net.graph (S.mode (S.instants r)))) *ᵥ x) = 0 := by
      rw [hx, dotProduct_zero]
    rw [Matrix.sum_mulVec, dotProduct_sum] at hq
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by
      simpa only [star_trivial] using (posSemidef_followerLaplacian_of_isSymmetric _
        (hund (S.instants r) (hS.instants_nonneg r))).dotProduct_mulVec_nonneg x).mp hq
    have hadj_eq : ∀ i j : Fin N,
        (unionFollowerGraph net S (subseq k) (subseq (k + 1))).Adj i j → x i = x j := by
      intro i j hij
      simp only [unionFollowerGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        followerDigraph_adj, unionDigraph_adj] at hij
      rcases hij with ⟨_, ⟨r, hr, hadj⟩ | ⟨r, hr, hadj⟩⟩
      · exact eq_of_dotProduct_followerLaplacian_eq_zero _
          (hund (S.instants r) (hS.instants_nonneg r)) (hterm_zero r hr) hadj
      · exact (eq_of_dotProduct_followerLaplacian_eq_zero _
          (hund (S.instants r) (hS.instants_nonneg r)) (hterm_zero r hr) hadj).symm
    have hwalk : ∀ a b : Fin N,
        (unionFollowerGraph net S (subseq k) (subseq (k + 1))).Walk a b → x a = x b := by
      intro a b w; induction w with
      | nil => rfl
      | cons huv _ ih => exact (hadj_eq _ _ huv).trans ih
    obtain ⟨i₀⟩ := (hjconn.2.2.2.2 k).nonempty
    exact ⟨x i₀, funext fun i ↦ (hwalk i₀ i ((hjconn.2.2.2.2 k) i₀ i).some).symm⟩
  · rintro ⟨c, rfl⟩; rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun r _ ↦ Matrix.outLaplacian_mulVec_const _ _

/-- Under leaderless joint connectivity and undirectedness, the kernel of the summed follower
Laplacian over `[j_k, j_{k+1})` equals `Submodule.span ℝ {fun _ : Fin N ↦ (1 : ℝ)}`. -/
theorem leaderless_sum_laplacian_ker_eq {N n₀ : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedLeaderless net S subseq Tc) (k : ℕ) :
    LinearMap.ker (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
    followerLaplacian (net.graph (S.mode (S.instants r)))).mulVecLin =
    Submodule.span ℝ {fun _ : Fin N ↦ (1 : ℝ)} := by
  ext x; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    leaderless_sum_laplacian_mulVec_eq_zero_iff net S hS hund hjconn k x,
    Submodule.mem_span_singleton]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c, by ext; simp⟩

/-- Kronecker-lifted nullspace characterization under leaderless joint connectivity: a stacked
vector `z : Fin N × Fin n → ℝ` lies in the kernel of
`∑_{r=j_k}^{j_{k+1}-1} (followerLaplacian ... ⊗ₖ I_n)` if and only if all `N` agent blocks agree
(`∃ v : Fin n → ℝ, ∀ i c, z (i, c) = v c`). -/
theorem leaderless_sum_laplacian_kronecker_ker_eq {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedLeaderless net S subseq Tc) (k : ℕ)
    (z : Fin N × Fin n → ℝ) :
    (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
      followerLaplacian (net.graph (S.mode (S.instants r))) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = 0 ↔
    ∃ v : Fin n → ℝ, ∀ i : Fin N, ∀ c : Fin n, z (i, c) = v c := by
  let Lsum := ∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
    followerLaplacian (net.graph (S.mode (S.instants r)))
  have hsum_kr : (∑ r ∈ Finset.Ico (subseq k) (subseq (k + 1)),
      followerLaplacian (net.graph (S.mode (S.instants r))) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) = Lsum ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩; simp [Lsum, Matrix.sum_apply, Finset.sum_mul]
  have hcoord : ∀ (i : Fin N) (c : Fin n),
      ((Lsum ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) (i, c) =
        (Lsum *ᵥ fun j : Fin N ↦ z (j, c)) i := by
    intro i c
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne.symm]
    · exact fun h ↦ absurd (mem_univ c) h
  rw [hsum_kr]
  constructor
  · intro hz
    have hslice : ∀ c : Fin n, ∃ vc : ℝ, (fun j : Fin N ↦ z (j, c)) = fun _ ↦ vc := fun c ↦
      (leaderless_sum_laplacian_mulVec_eq_zero_iff net S hS hund hjconn k _).mp
        (funext fun i ↦ by simpa only [hcoord i c, Pi.zero_apply] using congrFun hz (i, c))
    choose v hv using hslice
    exact ⟨v, fun i c ↦ congrFun (hv c) i⟩
  · rintro ⟨v, hv⟩
    ext ⟨i, c⟩
    rw [hcoord i c, show (fun j : Fin N ↦ z (j, c)) = fun _ ↦ v c from funext fun j ↦ hv j c]
    have h0 := (leaderless_sum_laplacian_mulVec_eq_zero_iff net S hS hund hjconn k
      (fun _ ↦ v c)).mpr ⟨v c, rfl⟩
    exact congrFun h0 i

end NetworkLaplacians

end Papers.arxiv_2602_07975

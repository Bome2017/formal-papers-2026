module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DyadicSquareFunction.Martingale
public import Papers.arxiv_2609_14430.Params

/-!
# Three-Dimensional Building-Block Martingale $(u_n, v_n, \varphi_n)$

This module formalizes the three-dimensional building-block dyadic martingale
$\big((u_n, v_n, \varphi_n)\big)_{n \ge 0}$ on $[0, 1)$ constructed in Section 2.1 of Adam
Osękowski (`arXiv:2609.14430`):

1. The finite-state evolution `BlockState` implementing requirements (i)–(v) (Phase I, Phase II,
   and absorbing states), its evaluation `blockEval`, and its one-step martingale average property
   `blockEval_avg`.
2. Invariance of the region $\{(x, y) \in \mathbb{R}_+^2 : 1 \le x y \le 6 \cdot 2^N\}$ along
   all reachable trajectories (`inBlockRegion_blockEval`).
3. Representation as a combinatorial dyadic step martingale `blockStep N : ℕ → ℕ → ℝ × ℝ × ℝ`
   of horizon $2N$ (`isDyadicStepMartingale_blockStep`), stage drop functional `xiOfBlockBits`,
   and lower bound on squared $\varphi$-increments (`xiOfBlockBits_le_block_sq_sum`).

## Source correspondence

* `weak_square_example.tex`, Section 2.1, Requirements (i)–(v) (lines 195–227):
  `BlockState`, `blockEval`, `blockNext`, `blockEval_avg`, `blockStep`,
  `isDyadicStepMartingale_blockStep`.
* `weak_square_example.tex`, Section 2.1, Phase I–II invariant region (lines 231–243):
  `InBlockRegion`, `inBlockRegion_blockEval`, `blockTarget`.
* `weak_square_example.tex`, Section 2.1, `\eqref{An}` and `\eqref{cond_dist}` (lines 275–291):
  `isContinueStage`, `xiOfBlockBits`, `xiOfBlockBits_le_block_sq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2609_14430

/-! ### Finite-State Evolution of the Building Block -/

/-- States of the 3D building-block Markov chain `(u_n, v_n, φ_n)` in Section 2.1. -/
inductive BlockState : Type
  | phase1 (n : ℕ)
  | phase1Top
  | phase2 (m : ℕ)
  | absorbed (val : ℝ × ℝ × ℝ)

/-- Continuing terminal state `(2^N + α⁻¹, α, 2)` when `u_{2N} v_{2N} ≠ 1`. -/
noncomputable def blockTarget (N : ℕ) : ℝ × ℝ × ℝ :=
  ((2 : ℝ) ^ N + (alphaParam N)⁻¹, alphaParam N, 2)

/-- Left absorbing state at the top of Phase I (`-β` on `u`, `+β` on `v, φ`). -/
noncomputable def blockLeftTop (N : ℕ) : ℝ × ℝ × ℝ :=
  ((1 - betaParam N) * (alphaParam N)⁻¹, ((2 : ℝ) ^ N + alphaParam N) * (1 + betaParam N),
    seqY N * (1 + betaParam N))

/-- Right absorbing state at the top of Phase I (`+β` on `u`, `-β` on `v, φ`). -/
noncomputable def blockRightTop (N : ℕ) : ℝ × ℝ × ℝ :=
  ((1 + betaParam N) * (alphaParam N)⁻¹, ((2 : ℝ) ^ N + alphaParam N) * (1 - betaParam N),
    seqY N * (1 - betaParam N))

/-- Absorbing state `(α⁻¹, α, 0)` reached when Phase II drops to `φ = 0`. -/
noncomputable def blockZeroAbs (N : ℕ) : ℝ × ℝ × ℝ :=
  ((alphaParam N)⁻¹, alphaParam N, 0)

/-- Evaluation map sending a `BlockState` to its `(u, v, φ)` coordinates in `ℝ × ℝ × ℝ`. -/
noncomputable def blockEval (N : ℕ) : BlockState → ℝ × ℝ × ℝ
  | .phase1 n => (seqX N n, (2 : ℝ) ^ n + alphaParam N, seqY n)
  | .phase1Top => ((alphaParam N)⁻¹, (2 : ℝ) ^ N + alphaParam N, seqY N)
  | .phase2 m => ((2 : ℝ) ^ (N - m - 1) + (alphaParam N)⁻¹, alphaParam N, (2 : ℝ)⁻¹ ^ m)
  | .absorbed val => val

/-- One-step dyadic child transition (`false` = left half, `true` = right half). -/
noncomputable def blockNext (N : ℕ) : BlockState → Bool → BlockState
  | .phase1 n, false => .phase2 n
  | .phase1 n, true => if n + 1 < N then .phase1 (n + 1) else .phase1Top
  | .phase1Top, false => .absorbed (blockLeftTop N)
  | .phase1Top, true => .absorbed (blockRightTop N)
  | .phase2 0, false => .absorbed (blockZeroAbs N)
  | .phase2 0, true => .absorbed (blockTarget N)
  | .phase2 (_m + 1), false => .absorbed (blockZeroAbs N)
  | .phase2 (m + 1), true => .phase2 m
  | .absorbed val, _ => .absorbed val

theorem blockTarget_def (N : ℕ) :
    blockTarget N = ((2 : ℝ) ^ N + (alphaParam N)⁻¹, alphaParam N, 2) := rfl

theorem blockLeftTop_def (N : ℕ) :
    blockLeftTop N =
      ((1 - betaParam N) * (alphaParam N)⁻¹, ((2 : ℝ) ^ N + alphaParam N) * (1 + betaParam N),
        seqY N * (1 + betaParam N)) := rfl

theorem blockRightTop_def (N : ℕ) :
    blockRightTop N =
      ((1 + betaParam N) * (alphaParam N)⁻¹, ((2 : ℝ) ^ N + alphaParam N) * (1 - betaParam N),
        seqY N * (1 - betaParam N)) := rfl

theorem blockZeroAbs_def (N : ℕ) :
    blockZeroAbs N = ((alphaParam N)⁻¹, alphaParam N, 0) := rfl

theorem blockEval_phase1 (N n : ℕ) :
    blockEval N (.phase1 n) = (seqX N n, (2 : ℝ) ^ n + alphaParam N, seqY n) := rfl

theorem blockEval_phase1Top (N : ℕ) :
    blockEval N .phase1Top = ((alphaParam N)⁻¹, (2 : ℝ) ^ N + alphaParam N, seqY N) := rfl

theorem blockEval_phase2 (N m : ℕ) :
    blockEval N (.phase2 m) =
      ((2 : ℝ) ^ (N - m - 1) + (alphaParam N)⁻¹, alphaParam N, (2 : ℝ)⁻¹ ^ m) := rfl

theorem blockEval_absorbed (N : ℕ) (val : ℝ × ℝ × ℝ) :
    blockEval N (.absorbed val) = val := rfl

theorem blockNext_phase1_false (N n : ℕ) :
    blockNext N (.phase1 n) false = .phase2 n := rfl

theorem blockNext_phase1_true (N n : ℕ) :
    blockNext N (.phase1 n) true = if n + 1 < N then .phase1 (n + 1) else .phase1Top := rfl

theorem blockNext_phase1Top_false (N : ℕ) :
    blockNext N .phase1Top false = .absorbed (blockLeftTop N) := rfl

theorem blockNext_phase1Top_true (N : ℕ) :
    blockNext N .phase1Top true = .absorbed (blockRightTop N) := rfl

theorem blockNext_phase2_zero_false (N : ℕ) :
    blockNext N (.phase2 0) false = .absorbed (blockZeroAbs N) := rfl

theorem blockNext_phase2_zero_true (N : ℕ) :
    blockNext N (.phase2 0) true = .absorbed (blockTarget N) := rfl

theorem blockNext_phase2_succ_false (N m : ℕ) :
    blockNext N (.phase2 (m + 1)) false = .absorbed (blockZeroAbs N) := rfl

theorem blockNext_phase2_succ_true (N m : ℕ) :
    blockNext N (.phase2 (m + 1)) true = .phase2 m := rfl

theorem blockNext_absorbed (N : ℕ) (val : ℝ × ℝ × ℝ) (b : Bool) :
    blockNext N (.absorbed val) b = .absorbed val := rfl

/-- Predicate characterizing valid internal indices (`n < N` in Phase I, `m < N` in Phase II). -/
def BlockState.Valid (N : ℕ) : BlockState → Prop
  | .phase1 n => n < N
  | .phase1Top => True
  | .phase2 m => m < N
  | .absorbed _ => True

lemma BlockState.Valid.next {N : ℕ} {s : BlockState} (hs : s.Valid N) (b : Bool) :
    (blockNext N s b).Valid N := by
  cases s with
  | phase1 n =>
    cases b
    · exact hs
    · simp only [blockNext]
      split_ifs with hlt
      · exact hlt
      · trivial
  | phase1Top => cases b <;> trivial
  | phase2 m =>
    cases m with
    | zero => cases b <;> trivial
    | succ m' =>
      cases b
      · trivial
      · exact Nat.lt_of_succ_lt hs
  | absorbed _ => trivial

/-- One-step martingale average identity for every valid `BlockState` when `N ≥ 2`. -/
theorem blockEval_avg {N : ℕ} (hN : 2 ≤ N) {s : BlockState} (hs : s.Valid N) :
    blockEval N s =
      (1 / 2 : ℝ) • (blockEval N (blockNext N s false) + blockEval N (blockNext N s true)) := by
  cases s with
  | phase1 n =>
    dsimp only [BlockState.Valid] at hs
    have hz : (2 : ℝ) ^ ((N : ℤ) - ((n : ℤ) + 1)) = (2 : ℝ) ^ (N - n - 1) := by
      rw [← zpow_natCast]; congr 1; omega
    simp only [blockEval, blockNext]
    split_ifs with hlt
    · simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
      ext <;> dsimp only [blockEval]
      · rw [seqX_rec N n, hz]; ring
      · rw [pow_succ (2 : ℝ) n]; ring
      · rw [seqY_rec n]; ring
    · have heq : n + 1 = N := by omega
      simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
      ext <;> dsimp only [blockEval]
      · have hx := seqX_rec N n
        rw [heq, seqX_self] at hx
        rw [hx, hz]; ring
      · rw [← heq, pow_succ (2 : ℝ) n]; ring
      · rw [← heq, seqY_rec n]; ring
  | phase1Top =>
    simp only [blockEval, blockNext, blockLeftTop, blockRightTop,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    ext <;> dsimp only <;> ring
  | phase2 m =>
    dsimp only [BlockState.Valid] at hs
    cases m with
    | zero =>
      simp only [blockEval, blockNext, blockZeroAbs, blockTarget, Nat.sub_zero,
        Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
      have hN1 : N = (N - 1) + 1 := by omega
      have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
        nth_rw 1 [hN1]; rw [pow_succ (2 : ℝ) (N - 1)]
      ext <;> dsimp only
      · rw [h2N]; ring
      · ring
      · norm_num
    | succ m' =>
      simp only [blockEval, blockNext, blockZeroAbs,
        Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
      have hexp : N - m' - 1 = (N - (m' + 1) - 1) + 1 := by omega
      have h2m : (2 : ℝ) ^ (N - m' - 1) = (2 : ℝ) ^ (N - (m' + 1) - 1) * 2 := by
        nth_rw 1 [hexp]; rw [pow_succ (2 : ℝ) (N - (m' + 1) - 1)]
      ext <;> dsimp only
      · rw [h2m]; ring
      · ring
      · rw [pow_succ (2 : ℝ)⁻¹ m']; ring
  | absorbed val =>
    simp only [blockEval, blockNext]
    rw [← two_smul ℝ val, smul_smul]; norm_num

/-! ### Invariant Region $1 \le u v \le 6 \cdot 2^N$ -/

/-- The invariant region `0 < u`, `0 < v`, `1 ≤ u * v ≤ 6 * 2^N`, `0 ≤ φ`. -/
def InBlockRegion (N : ℕ) (v : ℝ × ℝ × ℝ) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ 1 ≤ v.1 * v.2.1 ∧ v.1 * v.2.1 ≤ 6 * (2 : ℝ) ^ N ∧ 0 ≤ v.2.2

/-- Scaling `(u, v, φ) ↦ (lam * u, lam⁻¹ * v, φ)` with `0 < lam` preserves `InBlockRegion N`. -/
theorem InBlockRegion.scale {N : ℕ} {v : ℝ × ℝ × ℝ} (hv : InBlockRegion N v)
    {lam : ℝ} (hlam : 0 < lam) :
    InBlockRegion N (lam * v.1, lam⁻¹ * v.2.1, v.2.2) := by
  obtain ⟨hu, hvv, hlo, hhi, hphi⟩ := hv
  have hprod : (lam * v.1) * (lam⁻¹ * v.2.1) = v.1 * v.2.1 := by
    calc (lam * v.1) * (lam⁻¹ * v.2.1) = (lam * lam⁻¹) * (v.1 * v.2.1) := by ring
      _ = v.1 * v.2.1 := by rw [mul_inv_cancel₀ hlam.ne', one_mul]
  exact ⟨mul_pos hlam hu, mul_pos (inv_pos.mpr hlam) hvv, hprod ▸ hlo, hprod ▸ hhi, hphi⟩

/-- Reachability from the initial state `.phase1 0`. -/
inductive BlockReachable (N : ℕ) : BlockState → Prop
  | init : BlockReachable N (.phase1 0)
  | step {s : BlockState} (hs : BlockReachable N s) (b : Bool) :
      BlockReachable N (blockNext N s b)

theorem BlockReachable.valid {N : ℕ} (hN : 2 ≤ N) {s : BlockState} (hs : BlockReachable N s) :
    s.Valid N := by
  induction hs with
  | init => simp only [BlockState.Valid]; omega
  | step _ b ih => exact ih.next b

/-- Every reachable state of the building block lies in `InBlockRegion N`. -/
theorem inBlockRegion_blockEval {N : ℕ} (hN : 2 ≤ N) {s : BlockState}
    (hs : BlockReachable N s) : InBlockRegion N (blockEval N s) := by
  have ha := alphaParam_pos N
  have hb0 := betaParam_pos N
  have hb1 := betaParam_lt_one N
  have h1mb : 0 < 1 - betaParam N := sub_pos.mpr hb1
  have hainv : 0 < (alphaParam N)⁻¹ := inv_pos.mpr ha
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1_le_2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hseqY_pos : ∀ k : ℕ, 0 < seqY k := fun k ↦ by rw [seqY_def]; positivity
  induction hs with
  | init =>
    simp only [blockEval]
    have hx_ge : (alphaParam N)⁻¹ ≤ seqX N 0 := by
      rw [seqX_def]
      have hle : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - (N : ℤ)) ≤ (2 : ℝ) ^ ((N : ℤ) - ((0 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hdiff : (0 : ℝ) ≤ (1 / 3) * ((2 : ℝ) ^ ((N : ℤ) - ((0 : ℕ) : ℤ)) -
          (2 : ℝ) ^ (((0 : ℕ) : ℤ) - (N : ℤ))) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr hle)
      linarith
    refine ⟨seqX_pos (Nat.zero_le N), by positivity, ?_, ?_, (hseqY_pos 0).le⟩
    · rw [pow_zero]
      calc (1 : ℝ) = (alphaParam N)⁻¹ * alphaParam N := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ seqX N 0 * (1 + alphaParam N) := by nlinarith
    · simpa using (seqX_mul_lt hN (Nat.zero_le N)).le
  | @step s' hs' b ih =>
    have hval := hs'.valid hN
    cases s' with
    | phase1 n =>
      dsimp only [BlockState.Valid] at hval
      cases b
      · simp only [blockNext, blockEval]
        refine ⟨by positivity, ha, ?_, ?_, by positivity⟩
        · rw [mul_comm]
          exact one_le_alphaParam_mul_two_pow_add N (N - n - 1)
        · rw [mul_comm]
          exact (alphaParam_mul_two_pow_add_lt hN (by omega)).le
      · simp only [blockNext]
        split_ifs with hlt
        · simp only [blockEval]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
          have hx_ge : (alphaParam N)⁻¹ ≤ seqX N (n + 1) := by
            rw [seqX_def]
            have hle : (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (N : ℤ)) ≤
                (2 : ℝ) ^ ((N : ℤ) - ((n + 1 : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith
          refine ⟨seqX_pos hlt.le, by positivity, ?_, ?_, (hseqY_pos (n + 1)).le⟩
          · calc (1 : ℝ) = (alphaParam N)⁻¹ * alphaParam N := (inv_mul_cancel₀ ha.ne').symm
              _ ≤ seqX N (n + 1) * ((2 : ℝ) ^ (n + 1) + alphaParam N) := by nlinarith
          · exact (seqX_mul_lt hN hlt.le).le
        · simp only [blockEval]
          have hainv_lt : (alphaParam N)⁻¹ < 2 := by
            have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (half_lt_alphaParam hN)
            have hhalf : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
            linarith
          have ha_lt1 : alphaParam N < 1 := alphaParam_lt_one hN
          refine ⟨hainv, by positivity, ?_, ?_, (hseqY_pos N).le⟩
          · calc (1 : ℝ) = (alphaParam N)⁻¹ * alphaParam N := (inv_mul_cancel₀ ha.ne').symm
              _ ≤ (alphaParam N)⁻¹ * ((2 : ℝ) ^ N + alphaParam N) := by nlinarith
          · nlinarith
    | phase1Top =>
      cases b
      · simp only [blockNext, blockEval, blockLeftTop]
        refine ⟨mul_pos h1mb hainv, by positivity, ?_, ?_,
          mul_nonneg (hseqY_pos N).le (by linarith)⟩
        · rw [one_sub_betaParam_mul_one_add]
        · rw [one_sub_betaParam_mul_one_add]
          linarith
      · simp only [blockNext, blockEval, blockRightTop]
        refine ⟨mul_pos (by linarith) hainv, by positivity, ?_, ?_,
          mul_nonneg (hseqY_pos N).le h1mb.le⟩
        · rw [one_add_betaParam_mul_one_sub]
        · rw [one_add_betaParam_mul_one_sub]
          linarith
    | phase2 m =>
      simp only [BlockState.Valid] at hval
      cases m with
      | zero =>
        cases b
        · simp only [blockNext, blockEval, blockZeroAbs]
          refine ⟨hainv, ha, ?_, ?_, le_rfl⟩
          · rw [inv_mul_cancel₀ ha.ne']
          · rw [inv_mul_cancel₀ ha.ne']
            linarith
        · simp only [blockNext, blockEval, blockTarget]
          refine ⟨by positivity, ha, ?_, ?_, by norm_num⟩
          · rw [mul_comm]
            exact one_le_alphaParam_mul_two_pow_add N N
          · rw [mul_comm]
            exact (alphaParam_mul_two_pow_add_lt hN le_rfl).le
      | succ m' =>
        cases b
        · simp only [blockNext, blockEval, blockZeroAbs]
          refine ⟨hainv, ha, ?_, ?_, le_rfl⟩
          · rw [inv_mul_cancel₀ ha.ne']
          · rw [inv_mul_cancel₀ ha.ne']
            linarith
        · simp only [blockNext, blockEval]
          refine ⟨by positivity, ha, ?_, ?_, by positivity⟩
          · rw [mul_comm]
            exact one_le_alphaParam_mul_two_pow_add N (N - m' - 1)
          · rw [mul_comm]
            exact (alphaParam_mul_two_pow_add_lt hN (by omega)).le
    | absorbed _ =>
      simpa only [blockNext, blockEval] using ih

/-! ### Bit-Sequence Execution & Combinatorial Dyadic Step Martingale -/

/-- Execute the building-block transition along a list of dyadic child bits. -/
noncomputable def blockRun (N : ℕ) (bs : List Bool) : BlockState :=
  bs.foldl (blockNext N) (.phase1 0)

theorem blockRun_def (N : ℕ) (bs : List Bool) :
    blockRun N bs = bs.foldl (blockNext N) (.phase1 0) := rfl

lemma blockRun_nil (N : ℕ) : blockRun N [] = .phase1 0 := rfl

lemma blockRun_append_singleton (N : ℕ) (bs : List Bool) (b : Bool) :
    blockRun N (bs ++ [b]) = blockNext N (blockRun N bs) b := by
  simp [blockRun]

lemma blockRun_reachable (N : ℕ) (bs : List Bool) : BlockReachable N (blockRun N bs) := by
  induction bs using List.reverseRecOn with
  | nil => exact .init
  | append_singleton l b ih =>
    rw [blockRun_append_singleton]
    exact ih.step b

/-- Binary path of length `t` corresponding to node `j` at generation `t`. -/
def dyadicPathBits (t j : ℕ) : List Bool :=
  (List.range t).map fun r ↦ decide ((j / 2 ^ (t - 1 - r)) % 2 = 1)

theorem dyadicPathBits_def (t j : ℕ) :
    dyadicPathBits t j = (List.range t).map fun r ↦ decide ((j / 2 ^ (t - 1 - r)) % 2 = 1) := rfl

lemma dyadicPathBits_zero (j : ℕ) : dyadicPathBits 0 j = [] := rfl

lemma dyadicPathBits_succ_two_mul (t j : ℕ) :
    dyadicPathBits (t + 1) (2 * j) = dyadicPathBits t j ++ [false] := by
  simp only [dyadicPathBits, List.range_succ, List.map_append, List.map_singleton,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one, Nat.mul_mod_right, zero_ne_one,
    decide_false]
  congr 1
  refine List.map_congr_left fun r hr ↦ ?_
  have hrlt : r < t := List.mem_range.mp hr
  have hexp : t - r = (t - 1 - r) + 1 := by omega
  rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ two_pos]

lemma dyadicPathBits_succ_two_mul_add_one (t j : ℕ) :
    dyadicPathBits (t + 1) (2 * j + 1) = dyadicPathBits t j ++ [true] := by
  simp only [dyadicPathBits, List.range_succ, List.map_append, List.map_singleton,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  simp only [hmod, decide_true]
  congr 1
  refine List.map_congr_left fun r hr ↦ ?_
  have hrlt : r < t := List.mem_range.mp hr
  have hexp : t - r = (t - 1 - r) + 1 := by omega
  rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul,
    show (2 * j + 1) / 2 = j by omega]

/-- The 3D building block as a combinatorial dyadic step martingale `(u_{t,j}, v_{t,j}, φ_{t,j})`.
-/
noncomputable def blockStep (N t j : ℕ) : ℝ × ℝ × ℝ :=
  blockEval N (blockRun N (dyadicPathBits t j))

theorem blockStep_def (N t j : ℕ) :
    blockStep N t j = blockEval N (blockRun N (dyadicPathBits t j)) := rfl

/-- The building block `blockStep N` satisfies `IsDyadicStepMartingale` for every `N ≥ 2`. -/
theorem isDyadicStepMartingale_blockStep {N : ℕ} (hN : 2 ≤ N) :
    IsDyadicStepMartingale (blockStep N) := by
  intro t j _
  simp only [blockStep, dyadicPathBits_succ_two_mul, dyadicPathBits_succ_two_mul_add_one,
    blockRun_append_singleton]
  exact blockEval_avg hN ((blockRun_reachable N (dyadicPathBits t j)).valid hN)

/-- Every node `(t, j)` of `blockStep N` lies in `InBlockRegion N`. -/
theorem inBlockRegion_blockStep {N : ℕ} (hN : 2 ≤ N) (t j : ℕ) :
    InBlockRegion N (blockStep N t j) :=
  inBlockRegion_blockEval hN (blockRun_reachable N (dyadicPathBits t j))

/-! ### Trajectory Classification and Increment Lower Bound -/

/-- Condition asserting that the `2N`-bit block `v` exits Phase I at step `n` (`1 ≤ n ≤ N`) and
advances `n` steps through Phase II to `blockTarget N`. -/
def isContinueStage (N : ℕ) (v : Fin (2 * N) → Bool) (n : ℕ) : Prop :=
  ∀ i : Fin (2 * N), i.1 < 2 * n → v i = decide (i.1 ≠ n - 1)

theorem isContinueStage_def (N : ℕ) (v : Fin (2 * N) → Bool) (n : ℕ) :
    isContinueStage N v n ↔ ∀ i : Fin (2 * N), i.1 < 2 * n → v i = decide (i.1 ≠ n - 1) := Iff.rfl

instance (N : ℕ) (v : Fin (2 * N) → Bool) (n : ℕ) : Decidable (isContinueStage N v n) :=
  inferInstanceAs (Decidable (∀ i : Fin (2 * N), i.1 < 2 * n → v i = decide (i.1 ≠ n - 1)))

/-- Stage drop random variable `ξ` taking value `4^{n-1}` on `isContinueStage N v n` and `0`
otherwise. -/
noncomputable def xiOfBlockBits (N : ℕ) (v : Fin (2 * N) → Bool) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, if isContinueStage N v n then (4 : ℝ) ^ (n - 1) else 0

theorem xiOfBlockBits_def (N : ℕ) (v : Fin (2 * N) → Bool) :
    xiOfBlockBits N v =
      ∑ n ∈ Finset.Icc 1 N, if isContinueStage N v n then (4 : ℝ) ^ (n - 1) else 0 := rfl

lemma isContinueStage_inj {N n₁ n₂ : ℕ} {v : Fin (2 * N) → Bool}
    (hn1 : n₁ ∈ Finset.Icc 1 N) (hn2 : n₂ ∈ Finset.Icc 1 N)
    (h1 : isContinueStage N v n₁) (h2 : isContinueStage N v n₂) : n₁ = n₂ := by
  by_contra hne
  simp only [Finset.mem_Icc] at hn1 hn2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi : n₁ - 1 < 2 * N := by omega
    have hv1 := h1 ⟨n₁ - 1, hi⟩ (by dsimp only; omega)
    have hv2 := h2 ⟨n₁ - 1, hi⟩ (by dsimp only; omega)
    simp only [ne_eq, not_true_eq_false, decide_false] at hv1
    have hneq : n₁ - 1 ≠ n₂ - 1 := by omega
    simp only [ne_eq, hneq, not_false_eq_true, decide_true] at hv2
    rw [hv1] at hv2
    exact Bool.false_ne_true hv2
  · have hi : n₂ - 1 < 2 * N := by omega
    have hv1 := h1 ⟨n₂ - 1, hi⟩ (by dsimp only; omega)
    have hv2 := h2 ⟨n₂ - 1, hi⟩ (by dsimp only; omega)
    simp only [ne_eq, not_true_eq_false, decide_false] at hv2
    have hneq : n₂ - 1 ≠ n₁ - 1 := by omega
    simp only [ne_eq, hneq, not_false_eq_true, decide_true] at hv1
    rw [hv1] at hv2
    exact Bool.false_ne_true hv2.symm

/-- When `isContinueStage N v n` holds (`1 ≤ n ≤ N`), `xiOfBlockBits N v = 4^{n - 1}`. -/
theorem xiOfBlockBits_eq_of_isContinueStage {N n : ℕ} {v : Fin (2 * N) → Bool}
    (hn : n ∈ Finset.Icc 1 N) (hv : isContinueStage N v n) :
    xiOfBlockBits N v = (4 : ℝ) ^ (n - 1) := by
  rw [xiOfBlockBits, Finset.sum_eq_single n]
  · simp [hv]
  · intro m hm hmn
    have hnot : ¬ isContinueStage N v m := fun hvm ↦ hmn (isContinueStage_inj hm hn hvm hv)
    simp [hnot]
  · intro hnot; exact absurd hn hnot

/-- When `isContinueStage N v n` fails for all `1 ≤ n ≤ N`, `xiOfBlockBits N v = 0`. -/
theorem xiOfBlockBits_eq_zero {N : ℕ} {v : Fin (2 * N) → Bool}
    (hv : ∀ n ∈ Finset.Icc 1 N, ¬ isContinueStage N v n) :
    xiOfBlockBits N v = 0 := by
  rw [xiOfBlockBits]
  exact Finset.sum_eq_zero fun n hn ↦ by simp [hv n hn]

/-- Prefix-run helper: `k` consecutive `true` inputs (`1 ≤ N`, `k ≤ N`) advance `.phase1 0` to
`.phase1 k` (for `k < N`) or `.phase1Top` (for `k = N`). -/
lemma foldl_blockNext_replicate_true {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    (List.replicate k true).foldl (blockNext N) (.phase1 0) =
      if k < N then .phase1 k else .phase1Top := by
  induction k with
  | zero => simp [show N ≠ 0 by omega]
  | succ m ih =>
    have hm : m < N := by omega
    rw [List.replicate_succ', List.foldl_append, ih hm.le]
    simp only [hm, ↓reduceIte, List.foldl_cons, List.foldl_nil, blockNext]

/-- Prefix-run helper: `k` consecutive `true` inputs from `.phase2 m` (`k ≤ m + 1`) reach
`.phase2 (m - k)` (for `k ≤ m`) or `.absorbed (blockTarget N)` (for `k = m + 1`). -/
lemma foldl_blockNext_phase2_replicate_true (N m k : ℕ) (hk : k ≤ m + 1) :
    (List.replicate k true).foldl (blockNext N) (.phase2 m) =
      if k ≤ m then .phase2 (m - k) else .absorbed (blockTarget N) := by
  induction k generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      simp [blockNext]
    | succ m' =>
      rw [List.replicate_succ, List.foldl_cons]
      simp only [blockNext]
      rw [ih m' (by omega)]
      split_ifs with h1 h2 h3
      · congr 1; omega
      · omega
      · omega
      · rfl

/-- Absorbed states remain invariant under any list of inputs. -/
lemma foldl_blockNext_absorbed (N : ℕ) (val : ℝ × ℝ × ℝ) (bs : List Bool) :
    bs.foldl (blockNext N) (.absorbed val) = .absorbed val := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [blockNext, ih]

/-- Exact prefix state at step `t ≤ 2 * n` when `isContinueStage N v n` holds (`1 ≤ n ≤ N`). -/
theorem blockRun_take_of_isContinueStage {N n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {v : Fin (2 * N) → Bool} (hv : isContinueStage N v n) :
    blockRun N ((List.ofFn v).take (n - 1)) = .phase1 (n - 1) ∧
    blockRun N ((List.ofFn v).take n) = .phase2 (n - 1) ∧
    blockRun N ((List.ofFn v).take (2 * n)) = .absorbed (blockTarget N) ∧
    blockRun N (List.ofFn v) = .absorbed (blockTarget N) := by
  have htake_pre : (List.ofFn v).take (n - 1) = List.replicate (n - 1) true := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.length_take, List.length_ofFn] at hi1
    simp only [List.getElem_take, List.getElem_ofFn, List.getElem_replicate]
    have hvi := hv ⟨i, by omega⟩ (by dsimp only; omega)
    have hneq : i ≠ n - 1 := by omega
    simpa [hneq] using hvi
  have hrun1 : blockRun N ((List.ofFn v).take (n - 1)) = .phase1 (n - 1) := by
    rw [blockRun, htake_pre, foldl_blockNext_replicate_true (by omega) (by omega)]
    simp only [show n - 1 < N by omega, ↓reduceIte]
  have htake_n : (List.ofFn v).take n = (List.ofFn v).take (n - 1) ++ [false] := by
    have hn_eq : n = (n - 1) + 1 := by omega
    nth_rw 1 [hn_eq]
    rw [List.take_add_one]
    simp only [List.getElem?_ofFn, show n - 1 < 2 * N by omega, ↓reduceDIte, Option.toList_some]
    have hvi := hv ⟨n - 1, by omega⟩ (by dsimp only; omega)
    simp only [ne_eq, not_true_eq_false, decide_false] at hvi
    rw [hvi]
  have hrun2 : blockRun N ((List.ofFn v).take n) = .phase2 (n - 1) := by
    rw [htake_n, blockRun_append_singleton, hrun1, blockNext]
  have htake_2n : (List.ofFn v).take (2 * n) =
      (List.ofFn v).take n ++ List.replicate n true := by
    have h2n_eq : 2 * n = n + n := by omega
    rw [h2n_eq, List.take_add]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hi1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_replicate]
    have hvi := hv ⟨n + i, by omega⟩ (by dsimp only; omega)
    have hneq : n + i ≠ n - 1 := by omega
    simpa [hneq] using hvi
  have hrun3 : blockRun N ((List.ofFn v).take (2 * n)) = .absorbed (blockTarget N) := by
    rw [htake_2n, blockRun, List.foldl_append]
    change ((List.replicate n true).foldl (blockNext N)
      (blockRun N ((List.ofFn v).take n))) = .absorbed (blockTarget N)
    rw [hrun2, foldl_blockNext_phase2_replicate_true N (n - 1) n (by omega)]
    simp only [show ¬ n ≤ n - 1 by omega, ↓reduceIte]
  have hfull : List.ofFn v = (List.ofFn v).take (2 * n) ++ (List.ofFn v).drop (2 * n) :=
    (List.take_append_drop (2 * n) (List.ofFn v)).symm
  have hrun4 : blockRun N (List.ofFn v) = .absorbed (blockTarget N) := by
    rw [hfull, blockRun, List.foldl_append]
    change ((List.ofFn v).drop (2 * n)).foldl (blockNext N)
      (blockRun N ((List.ofFn v).take (2 * n))) = .absorbed (blockTarget N)
    rw [hrun3, foldl_blockNext_absorbed]
  exact ⟨hrun1, hrun2, hrun3, hrun4⟩

/-- On every trajectory, `xiOfBlockBits N v` is bounded above by the sum of squared `φ`-increments
along the `2N` steps of the block. -/
theorem xiOfBlockBits_le_block_sq_sum {N : ℕ} (hN : 2 ≤ N) (v : Fin (2 * N) → Bool) :
    xiOfBlockBits N v ≤
      ∑ t ∈ Finset.range (2 * N),
        ((blockEval N (blockRun N ((List.ofFn v).take (t + 1)))).2.2 -
          (blockEval N (blockRun N ((List.ofFn v).take t))).2.2) ^ 2 := by
  by_cases hex : ∃ n ∈ Finset.Icc 1 N, isContinueStage N v n
  · obtain ⟨n, hn, hv⟩ := hex
    simp only [Finset.mem_Icc] at hn
    rw [xiOfBlockBits_eq_of_isContinueStage (Finset.mem_Icc.mpr hn) hv]
    have hmem : n - 1 ∈ Finset.range (2 * N) := Finset.mem_range.mpr (by omega)
    refine (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem).trans' ?_
    obtain ⟨h1, h2, _, _⟩ := blockRun_take_of_isContinueStage hN hn.1 hn.2 hv
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [hn_eq, h1, h2]
    simp only [blockEval]
    have hdiff : ((2 : ℝ)⁻¹ ^ (n - 1) - seqY (n - 1)) ^ 2 = (seqY n - seqY (n - 1)) ^ 2 := by
      have hy := seqY_rec (n - 1)
      rw [hn_eq] at hy
      have heq : (2 : ℝ)⁻¹ ^ (n - 1) - seqY (n - 1) = -(seqY n - seqY (n - 1)) := by linarith
      rw [heq, neg_sq]
    rw [hdiff]
    have h4 : (4 : ℝ) ^ (n - 1) = ((2 : ℝ) ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    exact sq_le_sq.mpr (by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by positivity
      have hle := two_pow_pred_le_seqY_sub hn.1
      rw [abs_of_nonneg hpos, abs_of_nonneg (hpos.trans hle)]
      exact hle)
  · push Not at hex
    rw [xiOfBlockBits_eq_zero hex]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Papers.arxiv_2609_14430

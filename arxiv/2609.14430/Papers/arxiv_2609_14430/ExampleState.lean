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

public import Papers.arxiv_2609_14430.BuildingBlockMoments

/-!
# Multi-Stage Iterative State Machine for the Dyadic Square Function Counterexample

This module defines the $2^N$-stage iterative extension and Step 4 terminal split of Adam
Osękowski (`arXiv:2609.14430`, `weak_square_example.tex`, Section 2.2, lines 284–321), proving
that the resulting process `(w_n, σ_n, f_n)` on $[0, 1)$ is a combinatorial dyadic step martingale
(`isDyadicStepMartingale_multiStep`), remains inside the invariant region $1 \le w \sigma \le
6 \cdot 2^N$ (`inBlockRegion_multiRun`), and satisfies $w(x) \sigma(x) = 1$ at the terminal
horizon $M = 2N(2^N + 1) + 1$ (`multiRun_ofFn_horizon_prod_eq_one`).

## Main declarations

* `Papers.arxiv_2609_14430.exampleScale`, `Papers.arxiv_2609_14430.exampleHorizon`:
  the rescaling factor $\lambda_N = (1 + \alpha_N)/\alpha_N$ and terminal generation
  $M = 2N(2^N + 1) + 1$.
* `Papers.arxiv_2609_14430.MultiState`, `Papers.arxiv_2609_14430.multiEval`,
  `Papers.arxiv_2609_14430.multiNext`, `Papers.arxiv_2609_14430.multiRun`:
  the concatenated $2^N$-block state machine and final Step 4 split.
* `Papers.arxiv_2609_14430.multiStep`, `Papers.arxiv_2609_14430.exampleWeight`,
  `Papers.arxiv_2609_14430.exampleDualWeight`, `Papers.arxiv_2609_14430.exampleFunc`:
  the combinatorial dyadic step martingale and resulting functions $(w, \sigma, f)$ on $[0, 1)$.
* `Papers.arxiv_2609_14430.isDyadicStepMartingale_multiStep`,
  `Papers.arxiv_2609_14430.inBlockRegion_multiRun`,
  `Papers.arxiv_2609_14430.multiRun_ofFn_horizon`.

## Source correspondence

* `weak_square_example.tex`, Section 2.2 (lines 284–321):
  `exampleScale`, `exampleHorizon`, `finalLeft`, `finalRight`, `multiStep`, `exampleWeight`,
  `exampleDualWeight`, `exampleFunc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_14430

/-! ### Iterative Rescaling Factor and Step 4 Terminal Positions -/

/-- Rescaling multiplier `(1 + α_N) / α_N` between consecutive continuation blocks. -/
noncomputable def exampleScale (N : ℕ) : ℝ :=
  (1 + alphaParam N) / alphaParam N

/-- Total dyadic generation horizon `2N(2^N + 1) + 1` of the `2^N`-stage iterative extension plus
Step 4 final split. -/
def exampleHorizon (N : ℕ) : ℕ :=
  2 * N * (2 ^ N + 1) + 1

theorem exampleScale_def (N : ℕ) :
    exampleScale N = (1 + alphaParam N) / alphaParam N := rfl

theorem exampleHorizon_def (N : ℕ) :
    exampleHorizon N = 2 * N * (2 ^ N + 1) + 1 := rfl

lemma exampleScale_pos (N : ℕ) : 0 < exampleScale N := by
  have ha := alphaParam_pos N
  unfold exampleScale
  positivity

lemma exampleScale_mul_seqX_zero {N : ℕ} (hN : 2 ≤ N) :
    exampleScale N * seqX N 0 = (2 : ℝ) ^ N + (alphaParam N)⁻¹ := by
  have ha := (alphaParam_pos N).ne'
  unfold exampleScale
  calc ((1 + alphaParam N) / alphaParam N) * seqX N 0
      = (seqX N 0 * (1 + alphaParam N)) / alphaParam N := by ring
    _ = (((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N) / alphaParam N := by
        rw [seqX_zero_mul hN]
    _ = (2 : ℝ) ^ N + (alphaParam N)⁻¹ := by field_simp [ha]

lemma exampleScale_inv_mul_one_add (N : ℕ) :
    (exampleScale N)⁻¹ * (1 + alphaParam N) = alphaParam N := by
  have ha := (alphaParam_pos N).ne'
  have h1 : 1 + alphaParam N ≠ 0 := by linarith [alphaParam_pos N]
  unfold exampleScale
  field_simp [ha, h1]

/-- Rescaling `(u, v, φ)` by `(λ^k, λ^{-k}, 1)` where `λ = exampleScale N`. -/
noncomputable def multiScaleTriple (N k : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((exampleScale N) ^ k * v.1, (exampleScale N)⁻¹ ^ k * v.2.1, v.2.2)

theorem multiScaleTriple_def (N k : ℕ) (v : ℝ × ℝ × ℝ) :
    multiScaleTriple N k v = ((exampleScale N) ^ k * v.1, (exampleScale N)⁻¹ ^ k * v.2.1, v.2.2) :=
  rfl

lemma multiScaleTriple_add (N k : ℕ) (v₁ v₂ : ℝ × ℝ × ℝ) :
    multiScaleTriple N k (v₁ + v₂) = multiScaleTriple N k v₁ + multiScaleTriple N k v₂ := by
  ext <;> dsimp only [multiScaleTriple, Prod.fst_add, Prod.snd_add] <;> ring

lemma multiScaleTriple_smul (N k : ℕ) (c : ℝ) (v : ℝ × ℝ × ℝ) :
    multiScaleTriple N k (c • v) = c • multiScaleTriple N k v := by
  ext <;> dsimp only [multiScaleTriple, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma inBlockRegion_multiScaleTriple {N k : ℕ} {v : ℝ × ℝ × ℝ} (hv : InBlockRegion N v) :
    InBlockRegion N (multiScaleTriple N k v) := by
  have hlam : 0 < (exampleScale N) ^ k := pow_pos (exampleScale_pos N) k
  have hinv : ((exampleScale N) ^ k)⁻¹ = (exampleScale N)⁻¹ ^ k := (inv_pow _ k).symm
  have hsc := hv.scale hlam
  rwa [hinv] at hsc

lemma exampleScale_multiScaleTriple_init {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    multiScaleTriple N (k + 1) (blockEval N (.phase1 0)) =
      multiScaleTriple N k (blockEval N (.absorbed (blockTarget N))) := by
  simp only [multiScaleTriple, blockEval_phase1, blockEval_absorbed, blockTarget_def,
    seqY_zero, pow_zero]
  ext <;> dsimp only
  · rw [pow_succ, mul_assoc, exampleScale_mul_seqX_zero hN]
  · rw [pow_succ, mul_assoc, exampleScale_inv_mul_one_add]

/-- Step 4 left terminal value (`b = false`), with `w * σ = 1`. -/
noncomputable def finalLeft (N : ℕ) : ℝ × ℝ × ℝ :=
  ((1 - gammaParam N) * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)),
   (1 + gammaParam N) * ((exampleScale N)⁻¹ ^ (2 ^ N) * alphaParam N),
   2 * (1 + gammaParam N))

theorem finalLeft_def (N : ℕ) :
    finalLeft N =
      ((1 - gammaParam N) * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)),
       (1 + gammaParam N) * ((exampleScale N)⁻¹ ^ (2 ^ N) * alphaParam N),
       2 * (1 + gammaParam N)) := rfl

/-- Step 4 right terminal value (`b = true`), with `w * σ = 1`. -/
noncomputable def finalRight (N : ℕ) : ℝ × ℝ × ℝ :=
  ((1 + gammaParam N) * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)),
   (1 - gammaParam N) * ((exampleScale N)⁻¹ ^ (2 ^ N) * alphaParam N),
   2 * (1 - gammaParam N))

theorem finalRight_def (N : ℕ) :
    finalRight N =
      ((1 + gammaParam N) * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)),
       (1 - gammaParam N) * ((exampleScale N)⁻¹ ^ (2 ^ N) * alphaParam N),
       2 * (1 - gammaParam N)) := rfl

lemma finalLeft_prod (N : ℕ) : (finalLeft N).1 * (finalLeft N).2.1 = 1 := by
  have ha := (alphaParam_pos N).ne'
  have hl : ((exampleScale N) ^ (2 ^ N)) * ((exampleScale N)⁻¹ ^ (2 ^ N)) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (exampleScale_pos N).ne', one_pow]
  dsimp only [finalLeft]
  calc ((1 - gammaParam N) * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹))) *
        ((1 + gammaParam N) * ((exampleScale N)⁻¹ ^ (2 ^ N) * alphaParam N))
      = (((exampleScale N) ^ (2 ^ N)) * ((exampleScale N)⁻¹ ^ (2 ^ N))) *
          ((1 - (gammaParam N) ^ 2) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)) * alphaParam N := by ring
    _ = 1 * (alphaParam N)⁻¹ * alphaParam N := by
        rw [hl, one_sub_gammaParam_sq_mul]
    _ = 1 := by rw [one_mul, inv_mul_cancel₀ ha]

lemma finalRight_prod (N : ℕ) : (finalRight N).1 * (finalRight N).2.1 = 1 := by
  have ha := (alphaParam_pos N).ne'
  have hl : ((exampleScale N) ^ (2 ^ N)) * ((exampleScale N)⁻¹ ^ (2 ^ N)) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (exampleScale_pos N).ne', one_pow]
  dsimp only [finalRight]
  calc ((1 + gammaParam N) * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹))) *
        ((1 - gammaParam N) * ((exampleScale N)⁻¹ ^ (2 ^ N) * alphaParam N))
      = (((exampleScale N) ^ (2 ^ N)) * ((exampleScale N)⁻¹ ^ (2 ^ N))) *
          ((1 - (gammaParam N) ^ 2) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)) * alphaParam N := by ring
    _ = 1 * (alphaParam N)⁻¹ * alphaParam N := by
        rw [hl, one_sub_gammaParam_sq_mul]
    _ = 1 := by rw [one_mul, inv_mul_cancel₀ ha]

lemma inBlockRegion_finalLeft (N : ℕ) : InBlockRegion N (finalLeft N) := by
  have ha := alphaParam_pos N
  have hg0 := gammaParam_pos N
  have hg1 := gammaParam_lt_one N
  have h1mg : 0 < 1 - gammaParam N := sub_pos.mpr hg1
  have h1pg : 0 < 1 + gammaParam N := by linarith
  have hl := pow_pos (exampleScale_pos N) (2 ^ N)
  have hlinv := pow_pos (inv_pos.mpr (exampleScale_pos N)) (2 ^ N)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1_le_2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hprod := finalLeft_prod N
  refine ⟨mul_pos h1mg (mul_pos hl (by positivity)),
    mul_pos h1pg (mul_pos hlinv ha), ?_, ?_, by dsimp only [finalLeft]; positivity⟩
  · rw [hprod]
  · rw [hprod]; linarith

lemma inBlockRegion_finalRight (N : ℕ) : InBlockRegion N (finalRight N) := by
  have ha := alphaParam_pos N
  have hg0 := gammaParam_pos N
  have hg1 := gammaParam_lt_one N
  have h1mg : 0 < 1 - gammaParam N := sub_pos.mpr hg1
  have h1pg : 0 < 1 + gammaParam N := by linarith
  have hl := pow_pos (exampleScale_pos N) (2 ^ N)
  have hlinv := pow_pos (inv_pos.mpr (exampleScale_pos N)) (2 ^ N)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1_le_2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hprod := finalRight_prod N
  refine ⟨mul_pos h1pg (mul_pos hl (by positivity)),
    mul_pos h1mg (mul_pos hlinv ha), ?_, ?_, by dsimp only [finalRight]; positivity⟩
  · rw [hprod]
  · rw [hprod]; linarith

/-! ### Multi-Stage State Machine and Dyadic Step Martingale -/

/-- State of the `2^N`-stage iterative extension + Step 4 final split. -/
inductive MultiState where
  | running (k t : ℕ) (s : BlockState)
  | preFinal
  | finalAbs (val : ℝ × ℝ × ℝ)

/-- Value `(w, σ, f)` associated to a `MultiState`. -/
noncomputable def multiEval (N : ℕ) : MultiState → ℝ × ℝ × ℝ
  | .running k _ s => multiScaleTriple N k (blockEval N s)
  | .preFinal => multiScaleTriple N (2 ^ N) (blockEval N (.absorbed (blockTarget N)))
  | .finalAbs val => val

theorem multiEval_running (N k t : ℕ) (s : BlockState) :
    multiEval N (.running k t s) = multiScaleTriple N k (blockEval N s) := rfl

theorem multiEval_preFinal (N : ℕ) :
    multiEval N .preFinal =
      multiScaleTriple N (2 ^ N) (blockEval N (.absorbed (blockTarget N))) := rfl

theorem multiEval_finalAbs (N : ℕ) (val : ℝ × ℝ × ℝ) :
    multiEval N (.finalAbs val) = val := rfl

/-- Single-bit transition for the `2^N`-stage iterative extension + Step 4 split. -/
noncomputable def multiNext (N : ℕ) (ms : MultiState) (b : Bool) : MultiState := by
  classical
  exact match ms with
  | .running k t s =>
    let s' := blockNext N s b
    if t + 1 < 2 * N then .running k (t + 1) s'
    else if s' = .absorbed (blockTarget N) then
      if k < 2 ^ N then .running (k + 1) 0 (.phase1 0) else .preFinal
    else .finalAbs (multiScaleTriple N k (blockEval N s'))
  | .preFinal => if b then .finalAbs (finalRight N) else .finalAbs (finalLeft N)
  | .finalAbs val => .finalAbs val

/-- Reachability from `.running 0 0 (.phase1 0)` under `multiNext N`. -/
inductive MultiReachable (N : ℕ) : MultiState → Prop
  | init : MultiReachable N (.running 0 0 (.phase1 0))
  | step {ms : MultiState} (h : MultiReachable N ms) (b : Bool) :
      MultiReachable N (multiNext N ms b)

lemma MultiReachable.running_spec {N k t : ℕ} {s : BlockState}
    (h : MultiReachable N (.running k t s)) :
    k ≤ 2 ^ N ∧ BlockReachable N s := by
  generalize hms : MultiState.running k t s = ms at h
  induction h generalizing k t s with
  | init =>
    cases hms
    exact ⟨Nat.zero_le _, BlockReachable.init⟩
  | @step ms' h' b ih =>
    cases ms' with
    | running k' t' s' =>
      obtain ⟨hk', hs'⟩ := ih rfl
      simp only [multiNext] at hms
      split_ifs at hms
      · cases hms; exact ⟨hk', BlockReachable.step hs' b⟩
      · cases hms; exact ⟨by omega, BlockReachable.init⟩
    | preFinal =>
      simp only [multiNext] at hms
      split_ifs at hms
    | finalAbs _ =>
      simp only [multiNext] at hms
      cases hms

/-- One-step martingale average identity for `multiEval N` across every reachable `MultiState`. -/
theorem multiEval_avg {N : ℕ} (hN : 2 ≤ N) {ms : MultiState} (hs : MultiReachable N ms) :
    multiEval N ms =
      (1 / 2 : ℝ) • (multiEval N (multiNext N ms false) + multiEval N (multiNext N ms true)) := by
  cases ms with
  | running k t s =>
    obtain ⟨hk, hs'⟩ := hs.running_spec
    have hval := hs'.valid hN
    have hstep (b : Bool) :
        multiEval N (multiNext N (.running k t s) b) =
          multiScaleTriple N k (blockEval N (blockNext N s b)) := by
      simp only [multiNext]
      split_ifs with ht htarget hklt
      · rfl
      · simp only [multiEval]
        rw [htarget, exampleScale_multiScaleTriple_init hN k]
      · have hkeq : k = 2 ^ N := by omega
        subst hkeq
        simp only [multiEval]
        rw [htarget]
      · rfl
    rw [hstep false, hstep true, ← multiScaleTriple_add, ← multiScaleTriple_smul,
      ← blockEval_avg hN hval, multiEval]
  | preFinal =>
    simp only [multiNext, Bool.false_eq_true, ↓reduceIte, multiEval, finalLeft, finalRight,
      multiScaleTriple, blockEval_absorbed, blockTarget_def, Prod.mk_add_mk, Prod.smul_mk,
      smul_eq_mul]
    ext <;> dsimp only <;> ring
  | finalAbs val =>
    simp only [multiNext, multiEval]
    rw [← two_smul ℝ val, smul_smul]; norm_num

/-- Multi-stage state reached from `.running 0 0 (.phase1 0)` along bit list `bs`. -/
noncomputable def multiRun (N : ℕ) (bs : List Bool) : MultiState :=
  bs.foldl (multiNext N) (.running 0 0 (.phase1 0))

theorem multiRun_def (N : ℕ) (bs : List Bool) :
    multiRun N bs = bs.foldl (multiNext N) (.running 0 0 (.phase1 0)) := rfl

lemma multiRun_append_singleton (N : ℕ) (bs : List Bool) (b : Bool) :
    multiRun N (bs ++ [b]) = multiNext N (multiRun N bs) b := by
  simp [multiRun, List.foldl_append]

lemma multiRun_reachable (N : ℕ) (bs : List Bool) : MultiReachable N (multiRun N bs) := by
  induction bs using List.reverseRecOn with
  | nil => exact MultiReachable.init
  | append_singleton l b ih =>
    rw [multiRun_append_singleton]
    exact MultiReachable.step ih b

/-- Every reachable state of `multiRun N` lies in `InBlockRegion N` (`1 ≤ w * σ ≤ 6 * 2^N`). -/
theorem inBlockRegion_multiRun {N : ℕ} (hN : 2 ≤ N) (bs : List Bool) :
    InBlockRegion N (multiEval N (multiRun N bs)) := by
  have hr := multiRun_reachable N bs
  cases hms : multiRun N bs with
  | running k t s =>
    rw [hms] at hr
    simpa [multiEval] using
      inBlockRegion_multiScaleTriple (inBlockRegion_blockEval hN hr.running_spec.2)
  | preFinal =>
    simpa [multiEval] using inBlockRegion_multiScaleTriple
      (inBlockRegion_blockEval hN (by
        have h1 : BlockReachable N (.phase1 0) := BlockReachable.init
        have h2 := BlockReachable.step (BlockReachable.step h1 false) true
        simpa [blockNext_phase1_false, blockNext_phase2_zero_true] using h2))
  | finalAbs val =>
    rw [hms] at hr
    generalize hst : MultiState.finalAbs val = st at hr
    induction hr with
    | init => cases hst
    | @step ms' h' b ih =>
      rw [← hst]
      cases ms' with
      | running k t s =>
        have hs' := h'.running_spec.2
        simp only [multiNext] at hst ⊢
        split_ifs at hst ⊢; cases hst
        simpa [multiEval] using inBlockRegion_multiScaleTriple
          (inBlockRegion_blockEval hN (BlockReachable.step hs' b))
      | preFinal =>
        simp only [multiNext] at hst ⊢
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, MultiState.finalAbs.injEq] at hst ⊢
          subst hst
          simpa [multiEval] using inBlockRegion_finalLeft N
        · simp only [↓reduceIte, MultiState.finalAbs.injEq] at hst ⊢
          subst hst
          simpa [multiEval] using inBlockRegion_finalRight N
      | finalAbs val' =>
        simp only [multiNext, MultiState.finalAbs.injEq] at hst ⊢
        subst hst
        exact ih rfl

/-- Combinatorial dyadic step martingale `(w_n, σ_n, f_n)` on `[0, 1)` from Section 2.2. -/
noncomputable def multiStep (N n j : ℕ) : ℝ × ℝ × ℝ :=
  multiEval N (multiRun N (dyadicPathBits n j))

theorem multiStep_def (N n j : ℕ) :
    multiStep N n j = multiEval N (multiRun N (dyadicPathBits n j)) := rfl

/-- The constructed process `multiStep N` is a combinatorial dyadic step martingale for all
`N ≥ 2`. -/
theorem isDyadicStepMartingale_multiStep {N : ℕ} (hN : 2 ≤ N) :
    IsDyadicStepMartingale (multiStep N) := by
  intro n j _
  dsimp only [multiStep]
  rw [dyadicPathBits_succ_two_mul, dyadicPathBits_succ_two_mul_add_one,
    multiRun_append_singleton, multiRun_append_singleton]
  exact multiEval_avg hN (multiRun_reachable N (dyadicPathBits n j))

theorem inBlockRegion_multiStep {N : ℕ} (hN : 2 ≤ N) (n j : ℕ) :
    InBlockRegion N (multiStep N n j) :=
  inBlockRegion_multiRun hN (dyadicPathBits n j)

/-- Weight `w` on `[0, 1)` from Section 2.2 (`exampleHorizon N` dyadic generations). -/
noncomputable def exampleWeight (N : ℕ) : ℝ → ℝ :=
  dyadicStepEval (fun n j ↦ (multiStep N n j).1) (exampleHorizon N)

/-- Dual weight `σ = w⁻¹` on `[0, 1)` from Section 2.2. -/
noncomputable def exampleDualWeight (N : ℕ) : ℝ → ℝ :=
  dyadicStepEval (fun n j ↦ (multiStep N n j).2.1) (exampleHorizon N)

/-- Test function `f` on `[0, 1)` from Section 2.2. -/
noncomputable def exampleFunc (N : ℕ) : ℝ → ℝ :=
  dyadicStepEval (fun n j ↦ (multiStep N n j).2.2) (exampleHorizon N)

theorem exampleWeight_def (N : ℕ) :
    exampleWeight N = dyadicStepEval (fun n j ↦ (multiStep N n j).1) (exampleHorizon N) := rfl

theorem exampleDualWeight_def (N : ℕ) :
    exampleDualWeight N = dyadicStepEval (fun n j ↦ (multiStep N n j).2.1) (exampleHorizon N) := rfl

theorem exampleFunc_def (N : ℕ) :
    exampleFunc N = dyadicStepEval (fun n j ↦ (multiStep N n j).2.2) (exampleHorizon N) := rfl

/-! ### Block-Level Evolution and Horizon Absorption (`w σ = 1` on `[0, 1)`) -/

lemma foldl_multiNext_finalAbs (N : ℕ) (val : ℝ × ℝ × ℝ) (bs : List Bool) :
    bs.foldl (multiNext N) (.finalAbs val) = .finalAbs val := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [multiNext, ih]

/-- Feeding the first `m < 2 * N` bits of `v : Fin (2 * N) → Bool` into `.running k 0 (.phase1 0)`
stays in `.running k m (blockRun N ((List.ofFn v).take m))`. -/
lemma foldl_multiNext_block_take {N k m : ℕ} (hm : m < 2 * N) (v : Fin (2 * N) → Bool) :
    ((List.ofFn v).take m).foldl (multiNext N) (.running k 0 (.phase1 0)) =
      .running k m (blockRun N ((List.ofFn v).take m)) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    have hr : r < 2 * N := by omega
    rw [List.take_add_one, List.foldl_append, ih hr]
    simp only [List.getElem?_ofFn, hr, ↓reduceDIte, Option.toList_some, List.foldl_cons,
      List.foldl_nil, multiNext, show r + 1 < 2 * N by omega, ↓reduceIte, blockRun_append_singleton]

/-- Feeding all `2 * N` bits of `v : Fin (2 * N) → Bool` into `.running k 0 (.phase1 0)` either
advances to the next stage (when `blockRun N (List.ofFn v) = .absorbed (blockTarget N)`) or
absorbs into `.finalAbs` with `w * σ = 1`. -/
theorem foldl_multiNext_block {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (v : Fin (2 * N) → Bool) :
    (List.ofFn v).foldl (multiNext N) (.running k 0 (.phase1 0)) =
      let out := blockEval N (blockRun N (List.ofFn v))
      if out.1 * out.2.1 ≠ 1 then
        if k < 2 ^ N then .running (k + 1) 0 (.phase1 0) else .preFinal
      else .finalAbs (multiScaleTriple N k out) := by
  have hm : 2 * N - 1 < 2 * N := by omega
  have hsplit : List.ofFn v = (List.ofFn v).take (2 * N - 1) ++ [v ⟨2 * N - 1, hm⟩] := by
    have h1 : (List.ofFn v).take (2 * N) =
        (List.ofFn v).take (2 * N - 1) ++ [v ⟨2 * N - 1, hm⟩] := by
      have heq : 2 * N = (2 * N - 1) + 1 := by omega
      nth_rw 1 [heq]
      rw [List.take_add_one]
      simp only [List.getElem?_ofFn, hm, ↓reduceDIte, Option.toList_some]
    rwa [List.take_of_length_le (by simp)] at h1
  nth_rw 1 [hsplit]
  rw [List.foldl_append, foldl_multiNext_block_take hm v, List.foldl_cons, List.foldl_nil]
  have hrun : blockNext N (blockRun N ((List.ofFn v).take (2 * N - 1))) (v ⟨2 * N - 1, hm⟩) =
      blockRun N (List.ofFn v) := by
    rw [← blockRun_append_singleton, ← hsplit]
  simp only [multiNext, show ¬ ((2 * N - 1) + 1 < 2 * N) by omega, ↓reduceIte]
  rw [hrun]
  by_cases hne : (blockEval N (blockRun N (List.ofFn v))).1 *
      (blockEval N (blockRun N (List.ofFn v))).2.1 ≠ 1
  · obtain ⟨n, hn, hv⟩ := (blockEval_prod_ne_one_iff hN v).mp hne
    simp only [Finset.mem_Icc] at hn
    obtain ⟨_, _, _, htarget⟩ := blockRun_take_of_isContinueStage hN hn.1 hn.2 hv
    split_ifs <;> rfl
  · have hnot_target : blockRun N (List.ofFn v) ≠ .absorbed (blockTarget N) := by
      intro ht
      rw [ht] at hne
      simp only [blockEval_absorbed, blockTarget_def] at hne
      have hgt : 1 < ((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N := by
        have ha := alphaParam_pos N
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
        calc (1 : ℝ) = (alphaParam N)⁻¹ * alphaParam N := (inv_mul_cancel₀ ha.ne').symm
          _ < ((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N := by nlinarith
      exact hne hgt.ne'
    split_ifs <;> first | rfl | exact absurd ‹_› hnot_target

/-- The `r`-th length-`2N` block (`r < 2^N + 1`) extracted from `w : Fin (exampleHorizon N) → Bool`.
-/
def exampleBlockOf {N : ℕ} (w : Fin (exampleHorizon N) → Bool) (r : ℕ) (hr : r < 2 ^ N + 1) :
    Fin (2 * N) → Bool :=
  fun i ↦ w ⟨2 * N * r + i.1, by dsimp only [exampleHorizon]; nlinarith [i.2]⟩

theorem exampleBlockOf_def {N : ℕ} (w : Fin (exampleHorizon N) → Bool) (r : ℕ)
    (hr : r < 2 ^ N + 1) (i : Fin (2 * N)) :
    exampleBlockOf w r hr i =
      w ⟨2 * N * r + i.1, by dsimp only [exampleHorizon]; nlinarith [i.2]⟩ := rfl

/-- The final Step-4 split bit `w[2N(2^N + 1)]` of `w : Fin (exampleHorizon N) → Bool`. -/
def exampleFinalBit {N : ℕ} (w : Fin (exampleHorizon N) → Bool) : Bool :=
  w ⟨2 * N * (2 ^ N + 1), by dsimp only [exampleHorizon]; omega⟩

theorem exampleFinalBit_def {N : ℕ} (w : Fin (exampleHorizon N) → Bool) :
    exampleFinalBit w = w ⟨2 * N * (2 ^ N + 1), by dsimp only [exampleHorizon]; omega⟩ := rfl

/-- Boolean predicate indicating that a single `2N`-bit block exits at `u_{2N} v_{2N} ≠ 1`. -/
noncomputable def blockContinues (N : ℕ) (v : Fin (2 * N) → Bool) : Prop :=
  let out := blockEval N (blockRun N (List.ofFn v))
  out.1 * out.2.1 ≠ 1

theorem blockContinues_def (N : ℕ) (v : Fin (2 * N) → Bool) :
    blockContinues N v ↔
      (blockEval N (blockRun N (List.ofFn v))).1 *
        (blockEval N (blockRun N (List.ofFn v))).2.1 ≠ 1 := Iff.rfl

lemma multiScaleTriple_prod_eq_one {N k : ℕ} {v : ℝ × ℝ × ℝ} (hv : v.1 * v.2.1 = 1) :
    (multiScaleTriple N k v).1 * (multiScaleTriple N k v).2.1 = 1 := by
  have hl : ((exampleScale N) ^ k) * ((exampleScale N)⁻¹ ^ k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (exampleScale_pos N).ne', one_pow]
  dsimp only [multiScaleTriple]
  calc ((exampleScale N) ^ k * v.1) * ((exampleScale N)⁻¹ ^ k * v.2.1)
      = (((exampleScale N) ^ k) * ((exampleScale N)⁻¹ ^ k)) * (v.1 * v.2.1) := by ring
    _ = 1 * 1 := by rw [hl, hv]
    _ = 1 := one_mul 1

/-- Prefix evolution after `m ≤ 2^N + 1` blocks (`2 * N * m` bits) of
`w : Fin (exampleHorizon N) → Bool`. -/
theorem multiRun_take_blocks {N : ℕ} (hN : 2 ≤ N) {m : ℕ} (hm : m ≤ 2 ^ N + 1)
    (w : Fin (exampleHorizon N) → Bool) :
    (∃ k : ℕ, ∃ hk : k < m,
      (∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega))) ∧
      ¬ blockContinues N (exampleBlockOf w k (by omega)) ∧
      multiRun N ((List.ofFn w).take (2 * N * m)) =
        .finalAbs (multiScaleTriple N k
          (blockEval N (blockRun N (List.ofFn (exampleBlockOf w k (by omega))))))) ∨
    ((∀ r : ℕ, ∀ hr : r < m, blockContinues N (exampleBlockOf w r (by omega))) ∧
      multiRun N ((List.ofFn w).take (2 * N * m)) =
        if m < 2 ^ N + 1 then .running m 0 (.phase1 0) else .preFinal) := by
  induction m with
  | zero =>
    right
    refine ⟨fun r hr ↦ False.elim (Nat.not_lt_zero r hr), ?_⟩
    simp only [Nat.mul_zero, List.take_zero, multiRun, List.foldl_nil, Nat.zero_lt_succ, ↓reduceIte]
  | succ r ih =>
    rcases ih (by omega) with ⟨k, hkr, hprev, hstop, hrun⟩ | ⟨hall, hrun⟩
    · left
      refine ⟨k, by omega, hprev, hstop, ?_⟩
      have htake : (List.ofFn w).take (2 * N * (r + 1)) =
          (List.ofFn w).take (2 * N * r) ++ ((List.ofFn w).drop (2 * N * r)).take (2 * N) := by
        rw [show 2 * N * (r + 1) = 2 * N * r + 2 * N by ring, List.take_add]
      rw [htake, multiRun, List.foldl_append]
      change (((List.ofFn w).drop (2 * N * r)).take (2 * N)).foldl (multiNext N)
        (multiRun N ((List.ofFn w).take (2 * N * r))) = _
      rw [hrun, foldl_multiNext_finalAbs]
    · have hchunk : ((List.ofFn w).drop (2 * N * r)).take (2 * N) =
          List.ofFn (exampleBlockOf w r (by omega)) := by
        have hlen : 2 * N * (r + 1) ≤ 2 * N * (2 ^ N + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hsub : 2 * N ≤ 2 * N * (2 ^ N + 1) + 1 - 2 * N * r := by
          have : 2 * N * r + 2 * N = 2 * N * (r + 1) := by ring
          omega
        refine List.ext_getElem
          (by simp only [List.length_take, List.length_drop, List.length_ofFn]
              dsimp only [exampleHorizon]
              omega)
          fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, exampleBlockOf]
      have htake : (List.ofFn w).take (2 * N * (r + 1)) =
          (List.ofFn w).take (2 * N * r) ++ List.ofFn (exampleBlockOf w r (by omega)) := by
        rw [show 2 * N * (r + 1) = 2 * N * r + 2 * N by ring, List.take_add, hchunk]
      have happend :
          multiRun N ((List.ofFn w).take (2 * N * r) ++ List.ofFn (exampleBlockOf w r (by omega))) =
            (List.ofFn (exampleBlockOf w r (by omega))).foldl (multiNext N)
              (multiRun N ((List.ofFn w).take (2 * N * r))) := by
        simp only [multiRun, List.foldl_append]
      rw [htake, happend, hrun]
      simp only [show r < 2 ^ N + 1 by omega, ↓reduceIte, foldl_multiNext_block hN r]
      by_cases hcont : blockContinues N (exampleBlockOf w r (by omega))
      · right
        have hne : (blockEval N (blockRun N (List.ofFn (exampleBlockOf w r (by omega))))).1 *
            (blockEval N (blockRun N (List.ofFn (exampleBlockOf w r (by omega))))).2.1 ≠ 1 :=
          hcont
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hall j hlt
          · exact hcont
        · split_ifs <;> first | rfl | omega
      · left
        refine ⟨r, by omega, hall, hcont, ?_⟩
        have heq : ¬ ((blockEval N (blockRun N (List.ofFn (exampleBlockOf w r (by omega))))).1 *
            (blockEval N (blockRun N (List.ofFn (exampleBlockOf w r (by omega))))).2.1 ≠ 1) :=
          hcont
        split_ifs; rfl

/-- Complete terminal classification of `multiRun N (List.ofFn w)` at horizon
`exampleHorizon N`. -/
theorem multiRun_ofFn_horizon {N : ℕ} (hN : 2 ≤ N) (w : Fin (exampleHorizon N) → Bool) :
    (∃ k : ℕ, ∃ hk : k ≤ 2 ^ N,
      (∀ r : ℕ, ∀ hr : r < k, blockContinues N (exampleBlockOf w r (by omega))) ∧
      ¬ blockContinues N (exampleBlockOf w k (by omega)) ∧
      multiRun N (List.ofFn w) =
        .finalAbs (multiScaleTriple N k
          (blockEval N (blockRun N (List.ofFn (exampleBlockOf w k (by omega))))))) ∨
    ((∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr)) ∧
      multiRun N (List.ofFn w) =
        .finalAbs (if exampleFinalBit w then finalRight N else finalLeft N)) := by
  have hfull : List.ofFn w =
      (List.ofFn w).take (2 * N * (2 ^ N + 1)) ++ [exampleFinalBit w] := by
    have h1 : (List.ofFn w).take (exampleHorizon N) =
        (List.ofFn w).take (2 * N * (2 ^ N + 1)) ++ [exampleFinalBit w] := by
      nth_rw 1 [show exampleHorizon N = 2 * N * (2 ^ N + 1) + 1 from rfl]
      rw [List.take_add_one]
      have hlt : 2 * N * (2 ^ N + 1) < exampleHorizon N := by dsimp only [exampleHorizon]; omega
      simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.toList_some, exampleFinalBit]
    rwa [List.take_of_length_le (by simp)] at h1
  rcases multiRun_take_blocks hN le_rfl w with ⟨k, hk, hprev, hstop, hrun⟩ | ⟨hall, hrun⟩
  · left
    refine ⟨k, by omega, hprev, hstop, ?_⟩
    rw [hfull, multiRun_append_singleton, hrun]
    simp only [multiNext]
  · right
    refine ⟨hall, ?_⟩
    rw [hfull, multiRun_append_singleton, hrun]
    simp only [lt_irrefl (2 ^ N + 1), ↓reduceIte, multiNext]
    cases exampleFinalBit w <;> simp

/-- Every horizon-`exampleHorizon N` trajectory terminates in `.finalAbs val` with
`val.1 * val.2.1 = 1`. -/
theorem multiRun_ofFn_horizon_prod_eq_one {N : ℕ} (hN : 2 ≤ N)
    (w : Fin (exampleHorizon N) → Bool) :
    (multiEval N (multiRun N (List.ofFn w))).1 *
      (multiEval N (multiRun N (List.ofFn w))).2.1 = 1 := by
  rcases multiRun_ofFn_horizon hN w with ⟨k, _, _, hstop, hrun⟩ | ⟨_, hrun⟩
  · rw [hrun]
    simp only [multiEval]
    apply multiScaleTriple_prod_eq_one
    dsimp only [blockContinues] at hstop
    push Not at hstop
    exact hstop
  · rw [hrun]
    simp only [multiEval]
    cases exampleFinalBit w
    · exact finalLeft_prod N
    · exact finalRight_prod N

end Papers.arxiv_2609_14430

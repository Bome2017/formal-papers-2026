module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.DyadicInit

/-!
# Macro-Stage Covering Construction Sequence on $\mathbb{R}$

This module constructs the recursive macro-stage boundary states (`MacroStage`, `macroStage`) and
the global micro-step sequence `realConstrState k` for `thm:Lason-counterex` (`sec:extend`) under
standard Lean axioms, proving exact successor `.g` and `.S` transition relations, endpoint
invariants, and outside agreement with `dyadicBaseColouring`.

## Main declarations

- `Papers.«arxiv-2610.28376».MacroStage`, `Papers.«arxiv-2610.28376».macroStage`: recursive
  macro-stage boundary states with `interiorMaxLen ≤ 3 / (m + 1)`.
- `Papers.«arxiv-2610.28376».stageEnd`, `Papers.«arxiv-2610.28376».stageStepCount`,
  `Papers.«arxiv-2610.28376».stageInit`, `Papers.«arxiv-2610.28376».stageOf`: macro-stage
  indexing functions.
- `Papers.«arxiv-2610.28376».realConstrState`, `Papers.«arxiv-2610.28376».realConstrFun`,
  `Papers.«arxiv-2610.28376».realConstrCovering`: global construction states on $\mathbb{R}$ with
  exact successor equations.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.8 (`sec:extend`,
  `thm:Lason-counterex`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Recursive macro stages (`MacroStage`, `macroStage`) -/

/-- State reached at the end of macro stage `m`, with dummy endpoints at level `m + 3`,
interior length bound `≤ 3 / (m + 1)`, and outside agreement with `dyadicBaseColouring`. -/
structure MacroStage (m : ℕ) : Type where
  /-- Step index at the end of macro stage `m`. -/
  k : ℕ
  /-- Covering construction state at step `k`. -/
  st : ConstrState k
  /-- Queue is back in `.chooseLongest` mode at the macro boundary. -/
  hplan : st.plan = .chooseLongest
  /-- Left dummy endpoint is `leftDummy (m + 3)`. -/
  hfirst : st.S[0]'(by have := st.hlen; omega) = leftDummy (m + 3)
  /-- Right dummy endpoint is `rightDummy (m + 3)`. -/
  hlast : st.S[st.S.length - 1]'(by have := st.hlen; omega) = rightDummy (m + 3)
  /-- All interior square areas have length at most `3 / (m + 1)`. -/
  hlen_max : interiorMaxLen st.S ≤ 3 / (m + 1 : ℝ)
  /-- Outside `[-(2^(m+2)) + 1, 2^(m+2) - 1]`, `st.g` agrees with `dyadicBaseColouring`. -/
  hout : ∀ t : ℝ, t ≤ -(2 : ℝ) ^ (m + 2) + 1 ∨ (2 : ℝ) ^ (m + 2) - 1 ≤ t →
    st.g t = dyadicBaseColouring t

private noncomputable def macroStageZero : MacroStage 0 where
  k := 0
  st := realInitState
  hplan := realInitState_plan
  hfirst := by simp [realInitCovering_def]
  hlast := by simp [realInitCovering_def]
  hlen_max := by simpa only [realInitState_S] using realInitCovering_interiorMaxLen
  hout _ _ := by rw [realInitState_g]

/-- Expand `ms : MacroStage m` by prepending `leftDummy (m + 4)` and appending
`rightDummy (m + 4)`. -/
noncomputable def macroExpand {m : ℕ} (ms : MacroStage m) : ConstrState ms.k :=
  let hq : (1 : ℝ) / 4 * deltaSeq ms.k ≤ 1 := by
    have := deltaSeq_le_one ms.k; linarith
  have hL_wit : (leftDummy (m + 4)).ValidWit ms.st.g (deltaSeq ms.k / 4) :=
    (leftDummy_validWit_of_eqOn (by omega) fun t ht ↦ ms.hout t (Or.inl (by
      simpa only [show m + 4 - 2 = m + 2 by omega] using ht))).mono
      (by linarith [deltaSeq_pos ms.k]) (by linarith)
  have hR_wit : (rightDummy (m + 4)).ValidWit ms.st.g (deltaSeq ms.k / 4) :=
    (rightDummy_validWit_of_eqOn (by omega) fun t ht ↦ ms.hout t (Or.inr (by
      simpa only [show m + 4 - 2 = m + 2 by omega] using ht))).mono
      (by linarith [deltaSeq_pos ms.k]) (by linarith)
  have hL_free : OverlapFree (leftDummy (m + 4))
      (ms.st.S[0]'(by have := ms.st.hlen; omega)) := by
    rw [ms.hfirst]; exact overlapFree_leftDummy (by omega)
  have hR_free : OverlapFree
      (ms.st.S[ms.st.S.length - 1]'(by have := ms.st.hlen; omega)) (rightDummy (m + 4)) := by
    rw [ms.hlast]; exact overlapFree_rightDummy (by omega)
  expandConstrState ms.st (leftDummy (m + 4)) (rightDummy (m + 4))
    hL_wit hR_wit (leftDummy_kind _) (rightDummy_kind _) hL_free hR_free

@[simp]
theorem macroExpand_g {m : ℕ} (ms : MacroStage m) :
    (macroExpand ms).g = ms.st.g := by
  simp [macroExpand]

@[simp]
theorem macroExpand_S {m : ℕ} (ms : MacroStage m) :
    (macroExpand ms).S = leftDummy (m + 4) :: (ms.st.S ++ [rightDummy (m + 4)]) := by
  simp [macroExpand]

private lemma macroExpand_first {m : ℕ} (ms : MacroStage m) :
    (macroExpand ms).S[0]'(by have := (macroExpand ms).hlen; omega) = leftDummy (m + 4) := by
  simp [macroExpand]

private lemma macroExpand_last {m : ℕ} (ms : MacroStage m) :
    (macroExpand ms).S[(macroExpand ms).S.length - 1]'(by
      have := (macroExpand ms).hlen; omega) = rightDummy (m + 4) := by
  simp [macroExpand]

private lemma macroExpand_shrink {m : ℕ} (ms : MacroStage m) :
    ∃ N : ℕ, 1 ≤ N ∧ (stepConstrSeq ms.k (macroExpand ms) N).plan = .chooseLongest ∧
      interiorMaxLen (stepConstrSeq ms.k (macroExpand ms) N).S ≤
        3 / ((m + 1 : ℕ) + 1 : ℝ) := by
  obtain ⟨N, hp, hlen⟩ :=
    stepConstrState_shrink_exists ms.k (macroExpand ms) (B := 3 / ((m + 1 : ℕ) + 1 : ℝ))
      (by positivity)
  have hN1 : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    rw [stepConstrSeq_zero] at hlen
    have hidx : 1 + 1 < (macroExpand ms).S.length := by
      simp only [macroExpand, expandConstrState_S, List.length_cons, List.length_append]
      have := ms.st.hlen; omega
    have hS1 : ((macroExpand ms).S[1]'(by omega)) =
        ms.st.S[0]'(by have := ms.st.hlen; omega) := by
      simp only [macroExpand, expandConstrState_S, List.getElem_cons_succ]
      exact List.getElem_append_left (by have := ms.st.hlen; omega)
    have hge := le_interiorMaxLen (S := (macroExpand ms).S) (i := 1) le_rfl hidx
    rw [hS1, ms.hfirst, leftDummy_length (by omega)] at hge
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 3 - 1) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 3 - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have h3 : 3 / ((m + 1 : ℕ) + 1 : ℝ) ≤ 3 / 2 := by
      gcongr; norm_cast; omega
    linarith
  exact ⟨N, hN1, hp, hlen⟩

/-- Number of micro-steps taken during macro stage `m`. -/
noncomputable def macroStepCount {m : ℕ} (ms : MacroStage m) : ℕ :=
  (macroExpand_shrink ms).choose

private noncomputable def macroNext {m : ℕ} (ms : MacroStage m) : MacroStage (m + 1) :=
  let N := macroStepCount ms
  have hspec := (macroExpand_shrink ms).choose_spec
  let st' := stepConstrSeq ms.k (macroExpand ms) N
  { k := ms.k + N
    st := st'
    hplan := hspec.2.1
    hfirst := by
      have h0 := (stepConstrSeq_endpoints ms.k (macroExpand ms) N).1
      simpa only [st', macroExpand_first ms, show m + 1 + 3 = m + 4 by omega] using h0
    hlast := by
      have hlast := (stepConstrSeq_endpoints ms.k (macroExpand ms) N).2
      simpa only [st', macroExpand_last ms, show m + 1 + 3 = m + 4 by omega] using hlast
    hlen_max := by dsimp only [st']; exact hspec.2.2
    hout := fun t ht ↦ by
      have ht' : t ≤ -(2 : ℝ) ^ (m + 4 - 1) + 1 ∨ (2 : ℝ) ^ (m + 4 - 1) - 1 ≤ t := by
        simpa only [show m + 4 - 1 = m + 1 + 2 by omega] using ht
      have ht_exp : t ≤ ((macroExpand ms).S[0]'(by have := (macroExpand ms).hlen; omega)).y ∨
          ((macroExpand ms).S[(macroExpand ms).S.length - 1]'(by
            have := (macroExpand ms).hlen; omega)).x ≤ t := by
        rw [macroExpand_first ms, macroExpand_last ms, leftDummy_y, rightDummy_x]
        exact ht'
      have hg1 : st'.g t = (macroExpand ms).g t :=
        stepConstrSeq_congr_outside ms.k (macroExpand ms) N ht_exp
      rw [macroExpand_g] at hg1
      have ht_prev : t ≤ -(2 : ℝ) ^ (m + 2) + 1 ∨ (2 : ℝ) ^ (m + 2) - 1 ≤ t := by
        have hpow : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 1 + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rcases ht with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      exact hg1.trans (ms.hout t ht_prev) }

/-- Sequence of macro-stage boundary states `macroStage m`. -/
noncomputable def macroStage : (m : ℕ) → MacroStage m
  | 0 => macroStageZero
  | m + 1 => macroNext (macroStage m)

/-- Starting step index `stageEnd m` of macro stage `m` (`k_t` in the paper). -/
noncomputable def stageEnd (m : ℕ) : ℕ :=
  (macroStage m).k

/-- Number of micro-steps `stageStepCount m ≥ 1` executed in macro stage `m`. -/
noncomputable def stageStepCount (m : ℕ) : ℕ :=
  macroStepCount (macroStage m)

/-- Initial expanded state `stageInit m` at the beginning of macro stage `m`. -/
noncomputable def stageInit (m : ℕ) : ConstrState (stageEnd m) :=
  macroExpand (macroStage m)

@[simp]
theorem stageInit_g (m : ℕ) : (stageInit m).g = (macroStage m).st.g := by
  simp [stageInit]

@[simp]
theorem stageInit_S (m : ℕ) :
    (stageInit m).S = leftDummy (m + 4) :: ((macroStage m).st.S ++ [rightDummy (m + 4)]) := by
  simp [stageInit]

theorem stageEnd_zero : stageEnd 0 = 0 := by rfl

theorem stageEnd_succ (m : ℕ) : stageEnd (m + 1) = stageEnd m + stageStepCount m := by rfl

theorem one_le_stageStepCount (m : ℕ) : 1 ≤ stageStepCount m :=
  (macroExpand_shrink (macroStage m)).choose_spec.1

theorem stageEnd_lt_succ (m : ℕ) : stageEnd m < stageEnd (m + 1) := by
  rw [stageEnd_succ]; have := one_le_stageStepCount m; omega

theorem stageEnd_strictMono : StrictMono stageEnd :=
  strictMono_nat_of_lt_succ stageEnd_lt_succ

theorem le_stageEnd (m : ℕ) : m ≤ stageEnd m := by
  induction m with
  | zero => simp [stageEnd_zero]
  | succ m ih => have := stageEnd_lt_succ m; omega

private lemma stageSet_nonempty (k : ℕ) :
    ((Finset.range (k + 1)).filter fun m ↦ stageEnd m ≤ k).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), by rw [stageEnd_zero]; omega⟩⟩

/-- Unique macro stage index `stageOf k` active at micro-step `k`. -/
noncomputable def stageOf (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun m ↦ stageEnd m ≤ k).max' (stageSet_nonempty k)

theorem stageEnd_stageOf_le (k : ℕ) : stageEnd (stageOf k) ≤ k :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (stageSet_nonempty k))).2

theorem lt_stageEnd_stageOf_succ (k : ℕ) : k < stageEnd (stageOf k + 1) := by
  by_contra hle
  push Not at hle
  have hmem : stageOf k + 1 ∈ (Finset.range (k + 1)).filter fun m ↦ stageEnd m ≤ k :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_stageEnd _).trans hle)), hle⟩
  have hle' : stageOf k + 1 ≤ stageOf k := Finset.le_max' _ _ hmem
  omega

theorem stageOf_unique {k m : ℕ} (h1 : stageEnd m ≤ k) (h2 : k < stageEnd (m + 1)) :
    stageOf k = m := by
  have hm := stageEnd_stageOf_le k
  have hm2 := lt_stageEnd_stageOf_succ k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : stageEnd (stageOf k + 1) ≤ stageEnd m := stageEnd_strictMono.monotone (by omega)
    omega
  · have : stageEnd (m + 1) ≤ stageEnd (stageOf k) := stageEnd_strictMono.monotone (by omega)
    omega

theorem stageOf_zero : stageOf 0 = 0 :=
  stageOf_unique (by rw [stageEnd_zero])
    (calc 0 = stageEnd 0 := stageEnd_zero.symm
      _ < stageEnd (0 + 1) := stageEnd_lt_succ 0)

theorem stageOf_stageEnd (m : ℕ) : stageOf (stageEnd m) = m :=
  stageOf_unique le_rfl (stageEnd_lt_succ m)

theorem stageOf_succ_lt {k : ℕ} (h : k + 1 < stageEnd (stageOf k + 1)) :
    stageOf (k + 1) = stageOf k :=
  stageOf_unique ((stageEnd_stageOf_le k).trans (Nat.le_succ k)) h

theorem stageOf_succ_eq {k : ℕ} (h : k + 1 = stageEnd (stageOf k + 1)) :
    stageOf (k + 1) = stageOf k + 1 :=
  h ▸ stageOf_stageEnd (stageOf k + 1)

/-! ### Global indexed sequence `realConstrState k` and transition equations -/

/-- Micro-step covering state `realConstrState k : ConstrState k` of the $\mathbb{R}$
construction (`thm:Lason-counterex`). -/
noncomputable def realConstrState (k : ℕ) : ConstrState k :=
  (Nat.add_sub_of_le (stageEnd_stageOf_le k)) ▸
    stepConstrSeq (stageEnd (stageOf k)) (stageInit (stageOf k)) (k - stageEnd (stageOf k))

/-- Colouring `realConstrFun k : ℝ → Colour` at micro-step `k`. -/
noncomputable def realConstrFun (k : ℕ) : ℝ → Colour :=
  (realConstrState k).g

/-- Admissible square covering `realConstrCovering k` at micro-step `k`. -/
noncomputable def realConstrCovering (k : ℕ) : List SquareArea :=
  (realConstrState k).S

theorem measurable_realConstrFun (k : ℕ) : Measurable (realConstrFun k) :=
  (realConstrState k).hg

theorem realConstrFun_def (k : ℕ) : realConstrFun k = (realConstrState k).g := by rfl

theorem realConstrCovering_def (k : ℕ) : realConstrCovering k = (realConstrState k).S := by rfl

private lemma constrState_cast_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) (st : ConstrState k₁) :
    HEq (hk ▸ st) st := by
  subst hk; rfl

private lemma stepConstrState_heq' {k₁ k₂ : ℕ} (hk : k₁ = k₂) {s₁ : ConstrState k₁}
    {s₂ : ConstrState k₂} (h : HEq s₁ s₂) :
    HEq (stepConstrState k₁ s₁) (stepConstrState k₂ s₂) := by
  subst hk; cases h; rfl

private lemma stepConstrSeq_heq_n {k0 : ℕ} (st0 : ConstrState k0) {a b : ℕ} (h : a = b) :
    HEq (stepConstrSeq k0 st0 a) (stepConstrSeq k0 st0 b) := by
  subst h; rfl

private lemma stepConstrSeq_heq_stage {m₁ m₂ : ℕ} (hm : m₁ = m₂) (n₁ n₂ : ℕ) (hn : n₁ = n₂) :
    HEq (stepConstrSeq (stageEnd m₁) (stageInit m₁) n₁)
      (stepConstrSeq (stageEnd m₂) (stageInit m₂) n₂) := by
  subst hm hn; rfl

private lemma constrState_g_of_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {s₁ : ConstrState k₁}
    {s₂ : ConstrState k₂} (h : HEq s₁ s₂) : s₁.g = s₂.g := by
  subst hk; cases h; rfl

private lemma constrState_S_of_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {s₁ : ConstrState k₁}
    {s₂ : ConstrState k₂} (h : HEq s₁ s₂) : s₁.S = s₂.S := by
  subst hk; cases h; rfl

private lemma realConstrState_raw_heq (k : ℕ) :
    HEq (realConstrState k)
      (stepConstrSeq (stageEnd (stageOf k)) (stageInit (stageOf k)) (k - stageEnd (stageOf k))) :=
  constrState_cast_heq (Nat.add_sub_of_le (stageEnd_stageOf_le k))
    (stepConstrSeq (stageEnd (stageOf k)) (stageInit (stageOf k)) (k - stageEnd (stageOf k)))

theorem realConstrState_zero_heq : HEq (realConstrState 0) (stageInit 0) := by
  refine (realConstrState_raw_heq 0).trans ?_
  refine (stepConstrSeq_heq_stage stageOf_zero (0 - stageEnd (stageOf 0)) 0
    (by rw [stageOf_zero, stageEnd_zero])).trans ?_
  rw [stepConstrSeq_zero]

theorem realConstrState_zero_g : (realConstrState 0).g = dyadicBaseColouring := by
  have h := constrState_g_of_heq (by rw [stageEnd_zero]) realConstrState_zero_heq
  simpa [stageInit_g, macroStage, macroStageZero] using h

theorem realConstrState_zero_S :
    (realConstrState 0).S = leftDummy 4 :: (realInitCovering ++ [rightDummy 4]) := by
  have h := constrState_S_of_heq (by rw [stageEnd_zero]) realConstrState_zero_heq
  simpa [stageInit_S, macroStage, macroStageZero] using h

theorem realConstrState_stageEnd_heq (m : ℕ) :
    HEq (realConstrState (stageEnd m)) (stageInit m) := by
  refine (realConstrState_raw_heq (stageEnd m)).trans ?_
  refine (stepConstrSeq_heq_stage (stageOf_stageEnd m)
    (stageEnd m - stageEnd (stageOf (stageEnd m))) 0
    (by rw [stageOf_stageEnd, Nat.sub_self])).trans ?_
  rw [stepConstrSeq_zero]

theorem realConstrState_stageEnd_S (m : ℕ) :
    (realConstrState (stageEnd m)).S =
      leftDummy (m + 4) :: ((macroStage m).st.S ++ [rightDummy (m + 4)]) := by
  have h := constrState_S_of_heq rfl (realConstrState_stageEnd_heq m)
  rwa [stageInit_S] at h

private lemma realConstrState_succ_step_heq (k : ℕ) :
    HEq (stepConstrState k (realConstrState k))
      (stepConstrSeq (stageEnd (stageOf k)) (stageInit (stageOf k))
        ((k - stageEnd (stageOf k)) + 1)) := by
  rw [stepConstrSeq_succ]
  exact stepConstrState_heq' (Nat.add_sub_of_le (stageEnd_stageOf_le k)).symm
    (realConstrState_raw_heq k)

private lemma realConstrState_succ_lt_heq {k : ℕ} (h : k + 1 < stageEnd (stageOf k + 1)) :
    HEq (realConstrState (k + 1)) (stepConstrState k (realConstrState k)) := by
  have hm := stageOf_succ_lt h
  have hle := stageEnd_stageOf_le k
  have hdiff : k + 1 - stageEnd (stageOf (k + 1)) = (k - stageEnd (stageOf k)) + 1 := by
    rw [hm]; omega
  exact ((realConstrState_raw_heq (k + 1)).trans (stepConstrSeq_heq_stage hm _ _ hdiff)).trans
    (realConstrState_succ_step_heq k).symm

private lemma realConstrState_succ_eq_st_heq {k : ℕ} (h : k + 1 = stageEnd (stageOf k + 1)) :
    HEq (stepConstrState k (realConstrState k)) (macroStage (stageOf k + 1)).st := by
  have hle := stageEnd_stageOf_le k
  have hdiff : (k - stageEnd (stageOf k)) + 1 = stageStepCount (stageOf k) := by
    have hsucc := stageEnd_succ (stageOf k)
    omega
  exact (realConstrState_succ_step_heq k).trans (stepConstrSeq_heq_n _ hdiff)

private lemma realConstrState_succ_eq_init_heq {k : ℕ} (h : k + 1 = stageEnd (stageOf k + 1)) :
    HEq (realConstrState (k + 1)) (stageInit (stageOf k + 1)) := by
  have hm := stageOf_succ_eq h
  have hdiff : k + 1 - stageEnd (stageOf (k + 1)) = 0 := by rw [hm, h, Nat.sub_self]
  refine ((realConstrState_raw_heq (k + 1)).trans (stepConstrSeq_heq_stage hm _ 0 hdiff)).trans ?_
  rw [stepConstrSeq_zero]

theorem realConstrState_g_succ (k : ℕ) :
    (realConstrState (k + 1)).g = (stepConstrState k (realConstrState k)).g := by
  have hle : k + 1 ≤ stageEnd (stageOf k + 1) := lt_stageEnd_stageOf_succ k
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact constrState_g_of_heq rfl (realConstrState_succ_lt_heq hlt)
  · have h1 := constrState_g_of_heq heq (realConstrState_succ_eq_init_heq heq)
    have h2 := constrState_g_of_heq heq (realConstrState_succ_eq_st_heq heq)
    rw [stageInit_g] at h1
    exact h1.trans h2.symm

theorem realConstrState_S_succ_lt {k : ℕ} (h : k + 1 < stageEnd (stageOf k + 1)) :
    (realConstrState (k + 1)).S = (stepConstrState k (realConstrState k)).S :=
  constrState_S_of_heq rfl (realConstrState_succ_lt_heq h)

theorem realConstrState_S_succ_eq {k : ℕ} (h : k + 1 = stageEnd (stageOf k + 1)) :
    (realConstrState (k + 1)).S =
      leftDummy (stageOf k + 5) ::
        ((stepConstrState k (realConstrState k)).S ++ [rightDummy (stageOf k + 5)]) := by
  have h1 := constrState_S_of_heq h (realConstrState_succ_eq_init_heq h)
  have h2 := constrState_S_of_heq h (realConstrState_succ_eq_st_heq h)
  rw [h1, stageInit_S, ← h2, show stageOf k + 1 + 4 = stageOf k + 5 by omega]

theorem realConstrState_endpoints (k : ℕ) :
    (realConstrState k).S[0]'(by have := (realConstrState k).hlen; omega) =
        leftDummy (stageOf k + 4) ∧
      (realConstrState k).S[(realConstrState k).S.length - 1]'(by
          have := (realConstrState k).hlen; omega) =
        rightDummy (stageOf k + 4) := by
  have heq : (realConstrState k).S =
      (stepConstrSeq (stageEnd (stageOf k)) (stageInit (stageOf k))
        (k - stageEnd (stageOf k))).S :=
    constrState_S_of_heq (s₁ := realConstrState k)
      (Nat.add_sub_of_le (stageEnd_stageOf_le k)).symm (realConstrState_raw_heq k)
  obtain ⟨h0, hlast⟩ :=
    stepConstrSeq_endpoints (stageEnd (stageOf k)) (stageInit (stageOf k))
      (k - stageEnd (stageOf k))
  have h0_init : (stageInit (stageOf k)).S[0]'(by
      have := (stageInit (stageOf k)).hlen; omega) = leftDummy (stageOf k + 4) := by
    simp [stageInit_S]
  have hlast_init : (stageInit (stageOf k)).S[(stageInit (stageOf k)).S.length - 1]'(by
      have := (stageInit (stageOf k)).hlen; omega) = rightDummy (stageOf k + 4) := by
    simp [stageInit_S]
  refine ⟨?_, ?_⟩
  · simpa only [heq, h0_init] using h0
  · simpa only [heq, hlast_init] using hlast

theorem realConstrFun_eqOn_outside (k : ℕ) {t : ℝ}
    (ht : t ≤ -(2 : ℝ) ^ (stageOf k + 3) + 1 ∨ (2 : ℝ) ^ (stageOf k + 3) - 1 ≤ t) :
    realConstrFun k t = dyadicBaseColouring t := by
  have heq : (realConstrState k).g =
      (stepConstrSeq (stageEnd (stageOf k)) (stageInit (stageOf k))
        (k - stageEnd (stageOf k))).g :=
    constrState_g_of_heq (s₁ := realConstrState k)
      (Nat.add_sub_of_le (stageEnd_stageOf_le k)).symm (realConstrState_raw_heq k)
  rw [realConstrFun_def, heq]
  have ht' : t ≤ -(2 : ℝ) ^ (stageOf k + 4 - 1) + 1 ∨ (2 : ℝ) ^ (stageOf k + 4 - 1) - 1 ≤ t := by
    simpa only [show stageOf k + 4 - 1 = stageOf k + 3 by omega] using ht
  have ht_exp : t ≤ ((stageInit (stageOf k)).S[0]'(by
        have := (stageInit (stageOf k)).hlen; omega)).y ∨
      ((stageInit (stageOf k)).S[(stageInit (stageOf k)).S.length - 1]'(by
        have := (stageInit (stageOf k)).hlen; omega)).x ≤ t := by
    simpa [stageInit_S] using ht'
  have hg1 := stepConstrSeq_congr_outside (stageEnd (stageOf k)) (stageInit (stageOf k))
    (k - stageEnd (stageOf k)) ht_exp
  rw [stageInit_g] at hg1
  have ht_prev : t ≤ -(2 : ℝ) ^ (stageOf k + 2) + 1 ∨ (2 : ℝ) ^ (stageOf k + 2) - 1 ≤ t := by
    have hpow : (2 : ℝ) ^ (stageOf k + 2) ≤ (2 : ℝ) ^ (stageOf k + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rcases ht with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact hg1.trans ((macroStage (stageOf k)).hout t ht_prev)

end Papers.arxiv_2610_28376

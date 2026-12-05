module
/- Source paper attribution (adapted work):
   Adapted from David Beck-Tiefenbach et al. (https://arxiv.org/abs/2605.10361v1); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2605.10361/README.md. -/
public import Papers.arxiv_2605_10361.Defs
/-!
# Stochastic Sandpiles on $\mathbb{Z}$: Deterministic Invariants, Boundaries, and Holes

This module develops the deterministic invariants of the single-source stochastic sandpile
stabilization dynamics on $\mathbb{Z}$: single-step Abelian commutation, the tail-mass invariant
and support bounds, odometer and `leftmostUnstable` bounds, finite-sum representations and step
differences for `centerOfMass` and `sqCenterOfMass`, characterizations of the stabilization time
`stabTime` and `finalConfig`, the single-hole lemma within the limit shape, and the exact moment
identities in terms of `leftBoundary`, `rightBoundary`, and `holeVertex`.

## Main declarations

* `Papers.arxiv_2605_10361.toppleAt_comm`: deterministic Abelian single-step
  commutation of `toppleAt`.
* `Papers.arxiv_2605_10361.sum_sandpileConfig_eq`,
  `Papers.arxiv_2605_10361.sum_tail_right_sandpileConfig_le`,
  `Papers.arxiv_2605_10361.sum_tail_left_sandpileConfig_le`,
  `Papers.arxiv_2605_10361.sandpileConfig_eq_zero_of_abs_ge`: mass conservation,
  tail-mass bounds, and support bounds on `[-n, n]`.
* `Papers.arxiv_2605_10361.centerOfMassStep`,
  `Papers.arxiv_2605_10361.sqCenterOfMassStep`: one-step deterministic moment
  increments.
* `Papers.arxiv_2605_10361.stabTime_le_coe_iff`,
  `Papers.arxiv_2605_10361.finalConfig_holes`,
  `Papers.arxiv_2605_10361.holeVertex`,
  `Papers.arxiv_2605_10361.centerOfMass_finalConfig_eq`,
  `Papers.arxiv_2605_10361.sqCenterOfMass_finalConfig_eq`: stopping-time
  characterization, single-hole property, and exact boundary/hole moment formulas.

## Source correspondence

Corresponds to Sections 2–4 of `single-source-paper.tex`:
* Single-step Abelian commutation (Section 2).
* `\label{lem:holes}`: `holes_of_isStableConfig_sandpileConfig`, `finalConfig_holes`.
* Center-of-mass and square-center-of-mass step bounds and boundary/hole identities
  (Sections 3–4).
-/

@[expose] public section

open Set

namespace Papers.arxiv_2605_10361

/-! ### Abelian Single-Step Commutation -/

private def outCost : ToppleInstr → ℕ
  | .none => 0
  | .left => 1
  | .right => 1
  | .both => 2

private def inGain (x : ℤ) (ι : ToppleInstr) (v : ℤ) : ℕ :=
  (if v = x - 1 ∧ (ι = .left ∨ ι = .both) then 1 else 0) +
    (if v = x + 1 ∧ (ι = .right ∨ ι = .both) then 1 else 0)

private lemma toppleAt_apply_eq (x : ℤ) (ι : ToppleInstr) (η : ℤ → ℕ) (v : ℤ) :
    toppleAt x ι η v = (if v = x then η v - outCost ι else η v) + inGain x ι v := by
  by_cases hvx : v = x
  · subst hvx; cases ι <;> simp [outCost, inGain] <;> omega
  · by_cases hvm : v = x - 1
    · subst hvm; cases ι <;> simp [inGain, show x - 1 ≠ x by omega, show x - 1 ≠ x + 1 by omega]
    · by_cases hvp : v = x + 1
      · subst hvp; cases ι <;> simp [inGain, show x + 1 ≠ x by omega, show x + 1 ≠ x - 1 by omega]
      · cases ι <;> simp [inGain, hvx, hvm, hvp]

private lemma outCost_le_two (ι : ToppleInstr) : outCost ι ≤ 2 := by cases ι <;> decide

private lemma inGain_self (x : ℤ) (ι : ToppleInstr) : inGain x ι x = 0 := by
  cases ι <;> simp [inGain] <;> omega

/-- Deterministic Abelian single-step commutation: toppling two vertices `x` and `y` each holding
at least `2` particles produces the same configuration regardless of order. -/
theorem toppleAt_comm {η : ℤ → ℕ} {x y : ℤ} (hx : 2 ≤ η x) (hy : 2 ≤ η y) (ι₁ ι₂ : ToppleInstr) :
    toppleAt y ι₂ (toppleAt x ι₁ η) = toppleAt x ι₁ (toppleAt y ι₂ η) := by
  funext v
  simp only [toppleAt_apply_eq]
  have hc₁ : outCost ι₁ ≤ η x := le_trans (outCost_le_two ι₁) hx
  have hc₂ : outCost ι₂ ≤ η y := le_trans (outCost_le_two ι₂) hy
  by_cases hvx : v = x <;> by_cases hvy : v = y
  · subst hvx hvy; simp only [↓reduceIte, inGain_self]; omega
  · subst hvx; simp only [↓reduceIte, hvy, inGain_self]; omega
  · subst hvy; simp only [↓reduceIte, hvx, inGain_self]; omega
  · simp only [hvx, hvy, ↓reduceIte]; omega

/-! ### Tail-Mass Invariant, Support, Odometer, and `leftmostUnstable` Bounds -/

private lemma toppleAt_step_identity {η : ℤ → ℕ} {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr)
    (v : ℤ) : toppleAt x ι η v + (if v = x then outCost ι else 0) = η v + inGain x ι v := by
  rw [toppleAt_apply_eq]
  have hc : outCost ι ≤ η x := le_trans (outCost_le_two ι) hx
  split_ifs with h <;> [subst h; skip] <;> omega

private lemma sum_toppleAt_add {η : ℤ → ℕ} {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr)
    (s : Finset ℤ) :
    (∑ v ∈ s, toppleAt x ι η v) + (if x ∈ s then outCost ι else 0) =
      (∑ v ∈ s, η v) + (if x - 1 ∈ s ∧ (ι = .left ∨ ι = .both) then 1 else 0) +
        (if x + 1 ∈ s ∧ (ι = .right ∨ ι = .both) then 1 else 0) := by
  have hsum := Finset.sum_congr rfl (fun v (_ : v ∈ s) ↦ toppleAt_step_identity hx ι v)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  have hgain : ∑ v ∈ s, inGain x ι v =
      (if x - 1 ∈ s ∧ (ι = .left ∨ ι = .both) then 1 else 0) +
        (if x + 1 ∈ s ∧ (ι = .right ∨ ι = .both) then 1 else 0) := by
    simp only [inGain, Finset.sum_add_distrib]
    congr 1 <;> cases ι <;> simp [Finset.sum_ite_eq']
  linarith

private def TailMassInv (n : ℕ) (η : ℤ → ℕ) : Prop :=
  (∑ v ∈ Finset.Icc (-n : ℤ) n, η v = n) ∧
  (∀ v : ℤ, (n : ℤ) ≤ |v| → η v = 0) ∧
  (∀ m : ℕ, m ≤ n → ∑ v ∈ Finset.Icc (m : ℤ) n, η v ≤ n - m) ∧
  (∀ m : ℕ, m ≤ n → ∑ v ∈ Finset.Icc (-n : ℤ) (-(m : ℤ)), η v ≤ n - m)

private lemma tailMassInv_initialConfig (n : ℕ) : TailMassInv n (initialConfig n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro v _ hv; simp [hv]
  · intro v hv
    rw [le_abs] at hv
    by_cases hv0 : v = 0
    · subst hv0; simp [show n = 0 by omega]
    · simp [hv0]
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, Nat.sub_zero]
      rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro v _ hv; simp [hv]
    · rw [Finset.sum_eq_zero]
      · omega
      · intro v hv; rw [Finset.mem_Icc] at hv; simp [show v ≠ 0 by omega]
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, neg_zero, Nat.sub_zero]
      rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro v _ hv; simp [hv]
    · rw [Finset.sum_eq_zero]
      · omega
      · intro v hv; rw [Finset.mem_Icc] at hv; simp [show v ≠ 0 by omega]

private lemma sum_toppleAt_le_of_x_mem {η : ℤ → ℕ} {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr)
    {s : Finset ℤ} (hxs : x ∈ s) :
    ∑ v ∈ s, toppleAt x ι η v ≤ ∑ v ∈ s, η v := by
  have hs := sum_toppleAt_add hx ι s
  simp only [hxs, ↓reduceIte] at hs
  cases ι
  · simp
  · simp [outCost] at hs; split_ifs at hs <;> omega
  · simp [outCost] at hs; split_ifs at hs <;> omega
  · simp [outCost] at hs; split_ifs at hs <;> omega

private lemma sum_toppleAt_eq_of_not_mem {η : ℤ → ℕ} {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr)
    {s : Finset ℤ} (hxns : x ∉ s) (hxm : x - 1 ∉ s) (hxp : x + 1 ∉ s) :
    ∑ v ∈ s, toppleAt x ι η v = ∑ v ∈ s, η v := by
  have hs := sum_toppleAt_add hx ι s
  simp only [hxns, hxm, hxp, ↓reduceIte, false_and] at hs
  omega

private lemma tailMassInv_toppleAt {n : ℕ} {η : ℤ → ℕ} (h : TailMassInv n η) {x : ℤ}
    (hx : 2 ≤ η x) (ι : ToppleInstr) : TailMassInv n (toppleAt x ι η) := by
  rcases h with ⟨hsum, hsupp, hright, hleft⟩
  have hx_lt : -(n : ℤ) < x ∧ x < (n : ℤ) := by
    by_contra hge; exact absurd (hsupp x (by rw [le_abs]; omega)) (by omega)
  have hn1 : 1 ≤ n := by omega
  have hright_last : η ((n - 1 : ℕ) : ℤ) ≤ 1 := by
    have := Finset.single_le_sum (f := η) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, show ((n - 1 : ℕ) : ℤ) ≤ n by omega⟩)
    have := hright (n - 1) (Nat.sub_le n 1); omega
  have hleft_last : η (-((n - 1 : ℕ) : ℤ)) ≤ 1 := by
    have := Finset.single_le_sum (f := η) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨show -(n : ℤ) ≤ -((n - 1 : ℕ) : ℤ) by omega, le_rfl⟩)
    have := hleft (n - 1) (Nat.sub_le n 1); omega
  have hx_le : x ≤ (n : ℤ) - 2 := by
    have hne : x ≠ ((n - 1 : ℕ) : ℤ) := fun e ↦ by rw [e] at hx; omega
    omega
  have hx_ge : -(n : ℤ) + 2 ≤ x := by
    have hne : x ≠ -((n - 1 : ℕ) : ℤ) := fun e ↦ by rw [e] at hx; omega
    omega
  have hsupp' : ∀ v : ℤ, (n : ℤ) ≤ |v| → toppleAt x ι η v = 0 := by
    intro v hv; rw [le_abs] at hv; rw [toppleAt_apply_eq]
    have hv0 : η v = 0 := hsupp v (le_abs.mpr hv)
    simp [show v ≠ x by omega, inGain, show v ≠ x - 1 by omega, show v ≠ x + 1 by omega, hv0]
  have hsum' : ∑ v ∈ Finset.Icc (-n : ℤ) n, toppleAt x ι η v = n := by
    have hs := sum_toppleAt_add hx ι (Finset.Icc (-n : ℤ) n)
    have h1 : x ∈ Finset.Icc (-n : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : x - 1 ∈ Finset.Icc (-n : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h3 : x + 1 ∈ Finset.Icc (-n : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    cases ι
    · simp [hsum]
    · simp [outCost, h1, h2] at hs; omega
    · simp [outCost, h1, h3] at hs; omega
    · simp [outCost, h1, h2, h3] at hs; omega
  refine ⟨hsum', hsupp', ?_, ?_⟩
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, Nat.sub_zero]
      exact (Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc (show -(n : ℤ) ≤ 0 by omega) le_rfl)).trans (by rw [hsum'])
    · by_cases hxm : (m : ℤ) ≤ x
      · exact (sum_toppleAt_le_of_x_mem hx ι (Finset.mem_Icc.mpr ⟨hxm, by omega⟩)).trans
          (hright m hm)
      · by_cases hx1 : x = (m : ℤ) - 1
        · have hxn : x ∉ Finset.Icc (m : ℤ) n := by rw [Finset.mem_Icc]; omega
          have hxmn : x - 1 ∉ Finset.Icc (m : ℤ) n := by rw [Finset.mem_Icc]; omega
          have hprev := hright (m - 1) (le_trans (Nat.sub_le m 1) hm)
          have hIcc : Finset.Icc ((m - 1 : ℕ) : ℤ) n = insert x (Finset.Icc (m : ℤ) n) := by
            ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert hxn] at hprev
          have hs := sum_toppleAt_add hx ι (Finset.Icc (m : ℤ) n)
          simp only [hxn, hxmn, ↓reduceIte, false_and] at hs
          split_ifs at hs <;> omega
        · rw [sum_toppleAt_eq_of_not_mem hx ι (s := Finset.Icc (m : ℤ) n)
            (by rw [Finset.mem_Icc]; omega) (by rw [Finset.mem_Icc]; omega)
            (by rw [Finset.mem_Icc]; omega)]
          exact hright m hm
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, neg_zero, Nat.sub_zero]
      exact (Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc le_rfl (show (0 : ℤ) ≤ n by omega))).trans (by rw [hsum'])
    · by_cases hxm : x ≤ -(m : ℤ)
      · exact (sum_toppleAt_le_of_x_mem hx ι (Finset.mem_Icc.mpr ⟨by omega, hxm⟩)).trans
          (hleft m hm)
      · by_cases hx1 : x = -(m : ℤ) + 1
        · have hxn : x ∉ Finset.Icc (-n : ℤ) (-(m : ℤ)) := by rw [Finset.mem_Icc]; omega
          have hxpn : x + 1 ∉ Finset.Icc (-n : ℤ) (-(m : ℤ)) := by rw [Finset.mem_Icc]; omega
          have hprev := hleft (m - 1) (le_trans (Nat.sub_le m 1) hm)
          have hIcc : Finset.Icc (-n : ℤ) (-((m - 1 : ℕ) : ℤ)) =
              insert x (Finset.Icc (-n : ℤ) (-(m : ℤ))) := by
            ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert hxn] at hprev
          have hs := sum_toppleAt_add hx ι (Finset.Icc (-n : ℤ) (-(m : ℤ)))
          simp only [hxn, hxpn, ↓reduceIte, false_and] at hs
          split_ifs at hs <;> omega
        · rw [sum_toppleAt_eq_of_not_mem hx ι (s := Finset.Icc (-n : ℤ) (-(m : ℤ)))
            (by rw [Finset.mem_Icc]; omega) (by rw [Finset.mem_Icc]; omega)
            (by rw [Finset.mem_Icc]; omega)]
          exact hleft m hm

private lemma leftmostUnstable_mem_setOf_of_bddBelow {η : ℤ → ℕ}
    (hne : {v : ℤ | 1 < η v}.Nonempty) (hbdd : BddBelow {v : ℤ | 1 < η v}) :
    1 < η (leftmostUnstable η) := by
  rw [leftmostUnstable_def]; exact Int.csInf_mem hne hbdd

private lemma bddBelow_unstable_of_supp {n : ℕ} {η : ℤ → ℕ}
    (hsupp : ∀ v : ℤ, (n : ℤ) ≤ |v| → η v = 0) : BddBelow {v : ℤ | 1 < η v} := by
  refine ⟨-(n : ℤ), fun v hv ↦ ?_⟩
  by_contra hlt; have : 1 < η v := hv; have := hsupp v (le_abs.mpr (Or.inr (by omega))); omega

private lemma sandpileConfig_succ_of_isStable {n k : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) :
    sandpileConfig n (k + 1) ω = sandpileConfig n k ω := by
  rw [sandpileConfig_succ, stepFrom_of_isStableConfig]
  · rw [sandpileConfig_def]
  · simpa [sandpileConfig_def] using hs

private lemma sandpileConfig_succ_of_not_isStable {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    sandpileConfig n (k + 1) ω =
      toppleAt (leftmostUnstable (sandpileConfig n k ω))
        (ω (leftmostUnstable (sandpileConfig n k ω),
          sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω))))
        (sandpileConfig n k ω) := by
  rw [sandpileConfig_succ, stepFrom_of_not_isStableConfig]
  · simp only [sandpileConfig_def, sandpileOdom_def]
  · simpa [sandpileConfig_def] using hunst

private lemma tailMassInv_sandpileConfig (n k : ℕ) (ω : StackSpace) :
    TailMassInv n (sandpileConfig n k ω) := by
  induction k with
  | zero => rw [sandpileConfig_zero]; exact tailMassInv_initialConfig n
  | succ k ih =>
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rwa [sandpileConfig_succ_of_isStable hs]
      · rw [sandpileConfig_succ_of_not_isStable hs]
        have hne : {v : ℤ | 1 < sandpileConfig n k ω v}.Nonempty := by
          rw [isStableConfig_iff] at hs; push Not at hs; exact hs
        exact tailMassInv_toppleAt ih
          (leftmostUnstable_mem_setOf_of_bddBelow hne (bddBelow_unstable_of_supp ih.2.1)) _

/-- Every configuration along leftmost-unstable stabilization vanishes for `n ≤ |v|`. -/
theorem sandpileConfig_eq_zero_of_abs_ge {n k : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : (n : ℤ) ≤ |v|) : sandpileConfig n k ω v = 0 :=
  (tailMassInv_sandpileConfig n k ω).2.1 v hv

/-- Support bound on `sandpileConfig` in terms of `Int.natAbs`. -/
theorem sandpileConfig_eq_zero_of_natAbs_ge {n k : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : n ≤ v.natAbs) : sandpileConfig n k ω v = 0 :=
  sandpileConfig_eq_zero_of_abs_ge (by rw [← Int.natCast_natAbs v]; exact Nat.cast_le.mpr hv)

/-- With zero initial particles, `sandpileConfig 0 k ω` is identically `0`. -/
theorem sandpileConfig_zero_particles (k : ℕ) (ω : StackSpace) (v : ℤ) :
    sandpileConfig 0 k ω v = 0 := sandpileConfig_eq_zero_of_abs_ge (by simp)

/-- Conservation of total particle mass `n` on `[-n, n]` for `sandpileConfig n k ω`. -/
theorem sum_sandpileConfig_eq (n k : ℕ) (ω : StackSpace) :
    ∑ v ∈ Finset.Icc (-n : ℤ) n, sandpileConfig n k ω v = n :=
  (tailMassInv_sandpileConfig n k ω).1

/-- Right tail-mass bound `∑ v ∈ [m, n], η_k(v) ≤ n - m` for `m ≤ n`. -/
theorem sum_tail_right_sandpileConfig_le {n k m : ℕ} (ω : StackSpace) (hm : m ≤ n) :
    ∑ v ∈ Finset.Icc (m : ℤ) n, sandpileConfig n k ω v ≤ n - m :=
  (tailMassInv_sandpileConfig n k ω).2.2.1 m hm

/-- Left tail-mass bound `∑ v ∈ [-n, -m], η_k(v) ≤ n - m` for `m ≤ n`. -/
theorem sum_tail_left_sandpileConfig_le {n k m : ℕ} (ω : StackSpace) (hm : m ≤ n) :
    ∑ v ∈ Finset.Icc (-n : ℤ) (-m), sandpileConfig n k ω v ≤ n - m :=
  (tailMassInv_sandpileConfig n k ω).2.2.2 m hm

private lemma leftmostUnstable_isLeast {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    IsLeast {v : ℤ | 1 < sandpileConfig n k ω v} (leftmostUnstable (sandpileConfig n k ω)) := by
  have hne : {v : ℤ | 1 < sandpileConfig n k ω v}.Nonempty := by
    rw [isStableConfig_iff] at hunst; push Not at hunst; exact hunst
  have hbdd := bddBelow_unstable_of_supp (fun v hv ↦
    sandpileConfig_eq_zero_of_abs_ge (n := n) (k := k) (ω := ω) hv)
  exact ⟨leftmostUnstable_mem_setOf_of_bddBelow hne hbdd,
    fun w hw ↦ by rw [leftmostUnstable_def]; exact csInf_le hbdd hw⟩

private lemma abs_leftmostUnstable_lt {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    |leftmostUnstable (sandpileConfig n k ω)| < (n : ℤ) := by
  have hgt : 1 < sandpileConfig n k ω (leftmostUnstable (sandpileConfig n k ω)) :=
    (leftmostUnstable_isLeast hunst).1
  by_contra hge; push Not at hge
  have := sandpileConfig_eq_zero_of_abs_ge (n := n) (k := k) (ω := ω) hge; omega

/-- Whenever `sandpileConfig n k ω` is unstable, its leftmost unstable vertex lies in `[-n, n]`. -/
theorem leftmostUnstable_mem_Icc {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    leftmostUnstable (sandpileConfig n k ω) ∈ Finset.Icc (-n : ℤ) n := by
  have hlt := abs_lt.mp (abs_leftmostUnstable_lt hunst); rw [Finset.mem_Icc]; omega

/-- Whenever `sandpileConfig n k ω` is unstable, `leftmostUnstable` has at least `2` particles. -/
theorem one_lt_sandpileConfig_leftmostUnstable {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    1 < sandpileConfig n k ω (leftmostUnstable (sandpileConfig n k ω)) :=
  (leftmostUnstable_isLeast hunst).1

/-- Every vertex strictly to the left of `leftmostUnstable` is stable (`≤ 1` particle). -/
theorem sandpileConfig_le_one_of_lt_leftmostUnstable {n k : ℕ} {ω : StackSpace} {v : ℤ}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω))
    (hv : v < leftmostUnstable (sandpileConfig n k ω)) : sandpileConfig n k ω v ≤ 1 := by
  by_contra hgt; push Not at hgt; have := (leftmostUnstable_isLeast hunst).2 hgt; omega

/-- Instability of `sandpileConfig n k ω` forces `1 ≤ n`. -/
theorem one_le_of_not_isStableConfig_sandpileConfig {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) : 1 ≤ n := by
  have hlt := abs_lt.mp (abs_leftmostUnstable_lt hunst); omega

/-- Once `sandpileConfig n k ω` is stable, `sandpileConfig` stays unchanged at step `k + 1`. -/
theorem sandpileConfig_succ_eq_self_of_isStable {n k : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) :
    sandpileConfig n (k + 1) ω = sandpileConfig n k ω :=
  sandpileConfig_succ_of_isStable hs

/-- Once `sandpileConfig n k ω` is stable, `sandpileOdom` stays unchanged at step `k + 1`. -/
theorem sandpileOdom_succ_eq_self_of_isStable {n k : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) :
    sandpileOdom n (k + 1) ω = sandpileOdom n k ω := by
  rw [sandpileOdom_succ, stepFrom_of_isStableConfig]
  · rw [sandpileOdom_def]
  · simpa [sandpileConfig_def] using hs

/-- Once `sandpileConfig n k ω` is stable, it stays equal to itself for all `m ≥ k`. -/
theorem sandpileConfig_eq_of_isStable_of_le {n k m : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) (hkm : k ≤ m) :
    sandpileConfig n m ω = sandpileConfig n k ω := by
  induction hkm with
  | refl => rfl
  | step _ ih => rw [sandpileConfig_succ_eq_self_of_isStable (by rwa [ih]), ih]

private lemma sandpileOdom_succ_of_not_isStable {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) (v : ℤ) :
    sandpileOdom n (k + 1) ω v =
      if v = leftmostUnstable (sandpileConfig n k ω) then
        sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)) + 1
      else sandpileOdom n k ω v := by
  rw [sandpileOdom_succ, stepFrom_of_not_isStableConfig]
  · rfl
  · simpa [sandpileConfig_def] using hunst

/-- The odometer vanishes at every site `v` with `n ≤ |v|`. -/
theorem sandpileOdom_eq_zero_of_abs_ge {n k : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : (n : ℤ) ≤ |v|) : sandpileOdom n k ω v = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rw [sandpileOdom_succ_eq_self_of_isStable hs, ih]
      · rw [sandpileOdom_succ_of_not_isStable hs]
        have hlt := abs_lt.mp (abs_leftmostUnstable_lt hs); have hvv := le_abs.mp hv
        simp [show v ≠ leftmostUnstable (sandpileConfig n k ω) by omega, ih]

/-- Each site topples at most `k` times during the first `k` steps. -/
theorem sandpileOdom_le (n k : ℕ) (ω : StackSpace) (v : ℤ) : sandpileOdom n k ω v ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rw [sandpileOdom_succ_eq_self_of_isStable hs]; omega
      · rw [sandpileOdom_succ_of_not_isStable hs]; split_ifs with h <;> [subst h; skip] <;> omega

/-- The odometer `sandpileOdom n k ω v` is monotone nondecreasing in step count `k`. -/
theorem sandpileOdom_mono {n k m : ℕ} {ω : StackSpace} (hkm : k ≤ m) (v : ℤ) :
    sandpileOdom n k ω v ≤ sandpileOdom n m ω v := by
  induction hkm with
  | refl => exact le_rfl
  | step _ ih =>
      rename_i m _
      by_cases hs : IsStableConfig (sandpileConfig n m ω)
      · rw [sandpileOdom_succ_eq_self_of_isStable hs]; exact ih
      · rw [sandpileOdom_succ_of_not_isStable hs]; split_ifs with h <;> [subst h; skip] <;> omega

/-- The total odometer sum over `[-n, n]` after `k` steps is at most `k`. -/
theorem sum_sandpileOdom_le (n k : ℕ) (ω : StackSpace) :
    ∑ v ∈ Finset.Icc (-n : ℤ) n, sandpileOdom n k ω v ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rw [sandpileOdom_succ_eq_self_of_isStable hs]; omega
      · have hmem := leftmostUnstable_mem_Icc hs
        have hcongr : ∀ v ∈ Finset.Icc (-n : ℤ) n, sandpileOdom n (k + 1) ω v =
            sandpileOdom n k ω v + (if v = leftmostUnstable (sandpileConfig n k ω) then 1 else 0) :=
          fun v _ ↦ by rw [sandpileOdom_succ_of_not_isStable hs]; split_ifs with hv <;> simp [hv]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [hmem, ↓reduceIte]; omega

/-! ### Center of Mass and Square Center of Mass -/

private lemma summable_mul_of_eq_zero_of_abs_ge {n : ℕ} {η : ℤ → ℕ}
    (hsupp : ∀ v : ℤ, (n : ℤ) ≤ |v| → η v = 0) (w : ℤ → ℝ) :
    Summable (fun x : ℤ ↦ w x * (η x : ℝ)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-n : ℤ) n) fun x hx ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
  have hge : (n : ℤ) ≤ |x| := le_abs.mpr (by omega)
  simp [hsupp x hge]

private lemma tsum_mul_eq_sum_of_eq_zero_of_abs_ge {n : ℕ} {η : ℤ → ℕ}
    (hsupp : ∀ v : ℤ, (n : ℤ) ≤ |v| → η v = 0) (w : ℤ → ℝ) :
    ∑' x : ℤ, w x * (η x : ℝ) = ∑ x ∈ Finset.Icc (-n : ℤ) n, w x * (η x : ℝ) := by
  refine tsum_eq_sum fun x hx ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
  have hge : (n : ℤ) ≤ |x| := le_abs.mpr (by omega)
  simp [hsupp x hge]

/-- Summability of the center-of-mass series for `sandpileConfig n k ω`. -/
theorem summable_centerOfMass_sandpileConfig (n k : ℕ) (ω : StackSpace) :
    Summable (fun x : ℤ ↦ (x : ℝ) * (sandpileConfig n k ω x : ℝ)) :=
  summable_mul_of_eq_zero_of_abs_ge
    (fun _ hv ↦ sandpileConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ))

/-- Finite-sum formula for `centerOfMass (sandpileConfig n k ω)` over `[-n, n]`. -/
theorem centerOfMass_sandpileConfig_eq_sum (n k : ℕ) (ω : StackSpace) :
    centerOfMass (sandpileConfig n k ω) =
      ∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) * (sandpileConfig n k ω x : ℝ) := by
  rw [centerOfMass_def]
  exact tsum_mul_eq_sum_of_eq_zero_of_abs_ge
    (fun _ hv ↦ sandpileConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ))

/-- Summability of the square center-of-mass series for `sandpileConfig n k ω`. -/
theorem summable_sqCenterOfMass_sandpileConfig (n k : ℕ) (ω : StackSpace) :
    Summable (fun x : ℤ ↦ (x : ℝ) ^ 2 * (sandpileConfig n k ω x : ℝ)) :=
  summable_mul_of_eq_zero_of_abs_ge
    (fun _ hv ↦ sandpileConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ) ^ 2)

/-- Finite-sum formula for `sqCenterOfMass (sandpileConfig n k ω)` over `[-n, n]`. -/
theorem sqCenterOfMass_sandpileConfig_eq_sum (n k : ℕ) (ω : StackSpace) :
    sqCenterOfMass (sandpileConfig n k ω) =
      ∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) ^ 2 * (sandpileConfig n k ω x : ℝ) := by
  rw [sqCenterOfMass_def]
  exact tsum_mul_eq_sum_of_eq_zero_of_abs_ge
    (fun _ hv ↦ sandpileConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ) ^ 2)

/-- The initial configuration `initialConfig n` has center of mass `0`. -/
theorem centerOfMass_initialConfig (n : ℕ) : centerOfMass (initialConfig n) = 0 := by
  rw [centerOfMass_def]
  have hzero : (fun x : ℤ ↦ (x : ℝ) * (initialConfig n x : ℝ)) = fun _ ↦ 0 := by
    funext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [hzero, tsum_zero]

/-- The initial configuration `initialConfig n` has square center of mass `0`. -/
theorem sqCenterOfMass_initialConfig (n : ℕ) : sqCenterOfMass (initialConfig n) = 0 := by
  rw [sqCenterOfMass_def]
  have hzero : (fun x : ℤ ↦ (x : ℝ) ^ 2 * (initialConfig n x : ℝ)) = fun _ ↦ 0 := by
    funext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [hzero, tsum_zero]

private lemma abs_sum_mul_le_of_supp {n : ℕ} {η : ℤ → ℕ}
    (hsum : ∑ v ∈ Finset.Icc (-n : ℤ) n, η v = n) :
    |∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) * (η x : ℝ)| ≤ (n : ℝ) ^ 2 := by
  have hcast : ∑ x ∈ Finset.Icc (-n : ℤ) n, (η x : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  calc |∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) * (η x : ℝ)|
      ≤ ∑ x ∈ Finset.Icc (-n : ℤ) n, |(x : ℝ) * (η x : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.Icc (-n : ℤ) n, (n : ℝ) * (η x : ℝ) := Finset.sum_le_sum fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (η x : ℝ) from Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by exact_mod_cast hx.1,
          by exact_mod_cast hx.2⟩) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := by rw [← Finset.mul_sum, hcast]; ring

private lemma sum_sq_mul_le_of_supp {n : ℕ} {η : ℤ → ℕ}
    (hsum : ∑ v ∈ Finset.Icc (-n : ℤ) n, η v = n) :
    ∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) ^ 2 * (η x : ℝ) ≤ (n : ℝ) ^ 3 := by
  have hcast : ∑ x ∈ Finset.Icc (-n : ℤ) n, (η x : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  calc ∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) ^ 2 * (η x : ℝ)
      ≤ ∑ x ∈ Finset.Icc (-n : ℤ) n, (n : ℝ) ^ 2 * (η x : ℝ) := Finset.sum_le_sum fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (Nat.cast_nonneg _)
        rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _), abs_le]
        exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
    _ = (n : ℝ) ^ 3 := by rw [← Finset.mul_sum, hcast]; ring

/-- Bound `|M_k^{(n)}| ≤ n ^ 2` for all steps `k`. -/
theorem abs_centerOfMass_sandpileConfig_le (n k : ℕ) (ω : StackSpace) :
    |centerOfMass (sandpileConfig n k ω)| ≤ (n : ℝ) ^ 2 := by
  rw [centerOfMass_sandpileConfig_eq_sum]
  exact abs_sum_mul_le_of_supp (sum_sandpileConfig_eq n k ω)

/-- Nonnegativity `0 ≤ S_k^{(n)}` of the square center of mass. -/
theorem sqCenterOfMass_sandpileConfig_nonneg (n k : ℕ) (ω : StackSpace) :
    0 ≤ sqCenterOfMass (sandpileConfig n k ω) := by
  rw [sqCenterOfMass_sandpileConfig_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Bound `S_k^{(n)} ≤ n ^ 3` for all steps `k`. -/
theorem sqCenterOfMass_sandpileConfig_le (n k : ℕ) (ω : StackSpace) :
    sqCenterOfMass (sandpileConfig n k ω) ≤ (n : ℝ) ^ 3 := by
  rw [sqCenterOfMass_sandpileConfig_eq_sum]
  exact sum_sq_mul_le_of_supp (sum_sandpileConfig_eq n k ω)

/-- Deterministic one-step change in center of mass under toppling instruction `ι`. -/
def centerOfMassStep (ι : ToppleInstr) : ℝ :=
  match ι with | .none => 0 | .left => -1 | .right => 1 | .both => 0

/-- Definitional unfolding of `centerOfMassStep`. -/
theorem centerOfMassStep_def (ι : ToppleInstr) :
    centerOfMassStep ι = match ι with | .none => 0 | .left => -1 | .right => 1 | .both => 0 :=
  rfl

@[simp, grind =] theorem centerOfMassStep_none : centerOfMassStep .none = 0 := rfl
@[simp, grind =] theorem centerOfMassStep_left : centerOfMassStep .left = -1 := rfl
@[simp, grind =] theorem centerOfMassStep_right : centerOfMassStep .right = 1 := rfl
@[simp, grind =] theorem centerOfMassStep_both : centerOfMassStep .both = 0 := rfl

/-- Bound `|centerOfMassStep ι| ≤ 1` for every toppling instruction. -/
theorem abs_centerOfMassStep_le (ι : ToppleInstr) : |centerOfMassStep ι| ≤ 1 := by
  cases ι <;> norm_num

/-- Deterministic one-step change in square center of mass at site `x` under `ι`. -/
def sqCenterOfMassStep (x : ℤ) (ι : ToppleInstr) : ℝ :=
  match ι with | .none => 0 | .left => -2 * (x : ℝ) + 1 | .right => 2 * (x : ℝ) + 1 | .both => 2

/-- Definitional unfolding of `sqCenterOfMassStep`. -/
theorem sqCenterOfMassStep_def (x : ℤ) (ι : ToppleInstr) :
    sqCenterOfMassStep x ι =
      match ι with
      | .none => 0
      | .left => -2 * (x : ℝ) + 1
      | .right => 2 * (x : ℝ) + 1
      | .both => 2 := rfl

@[simp, grind =] theorem sqCenterOfMassStep_none (x : ℤ) : sqCenterOfMassStep x .none = 0 := rfl
@[simp, grind =] theorem sqCenterOfMassStep_left (x : ℤ) :
    sqCenterOfMassStep x .left = -2 * (x : ℝ) + 1 := rfl
@[simp, grind =] theorem sqCenterOfMassStep_right (x : ℤ) :
    sqCenterOfMassStep x .right = 2 * (x : ℝ) + 1 := rfl
@[simp, grind =] theorem sqCenterOfMassStep_both (x : ℤ) : sqCenterOfMassStep x .both = 2 := rfl

private lemma tsum_mul_toppleAt_sub {η : ℤ → ℕ} (hfin : (Function.support η).Finite)
    {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr) (w : ℤ → ℝ) :
    (∑' v : ℤ, w v * (toppleAt x ι η v : ℝ)) - (∑' v : ℤ, w v * (η v : ℝ)) =
      match ι with
      | .none => 0
      | .left => w (x - 1) - w x
      | .right => w (x + 1) - w x
      | .both => w (x - 1) + w (x + 1) - 2 * w x := by
  let s : Finset ℤ := insert (x - 1) (insert x (insert (x + 1) hfin.toFinset))
  have hs_eta : Summable fun v : ℤ ↦ w v * (η v : ℝ) := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun v hv ↦ ?_
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hv; simp [hv]
  have hs_top : Summable fun v : ℤ ↦ w v * (toppleAt x ι η v : ℝ) := by
    refine summable_of_ne_finset_zero (s := s) fun v hv ↦ ?_
    have hnot : v ∉ hfin.toFinset := fun m ↦ hv (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)))
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hnot
    have h1 : v ≠ x - 1 := fun e ↦ hv (e ▸ Finset.mem_insert_self _ _)
    have h2 : v ≠ x := fun e ↦ hv (Finset.mem_insert_of_mem (e ▸ Finset.mem_insert_self _ _))
    have h3 : v ≠ x + 1 := fun e ↦
      hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e ▸ Finset.mem_insert_self _ _)))
    rw [toppleAt_apply_eq]; simp [h2, inGain, h1, h3, hnot]
  rw [← hs_top.tsum_sub hs_eta]
  have hloc : ∀ v ∉ ({x - 1, x, x + 1} : Finset ℤ),
      w v * (toppleAt x ι η v : ℝ) - w v * (η v : ℝ) = 0 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [toppleAt_apply_eq]; simp [hv.1, hv.2.1, hv.2.2, inGain]
  rw [tsum_eq_sum hloc]
  have hm1 : x - 1 ∉ ({x, x + 1} : Finset ℤ) := by simp; omega
  have hm2 : x ∉ ({x + 1} : Finset ℤ) := by simp
  simp only [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
  have h1 : 1 ≤ η x := by omega
  have hlp : toppleAt x .left η (x + 1) = η (x + 1) :=
    toppleAt_left_of_ne x η (by omega) (by omega)
  have hrm : toppleAt x .right η (x - 1) = η (x - 1) :=
    toppleAt_right_of_ne x η (by omega) (by omega)
  cases ι
  · simp
  · rw [toppleAt_left_sub_one, toppleAt_left_self, hlp]; simp [Nat.cast_sub h1]; ring
  · rw [hrm, toppleAt_right_self, toppleAt_right_add_one]; simp [Nat.cast_sub h1]; ring
  · rw [toppleAt_both_sub_one, toppleAt_both_self, toppleAt_both_add_one]
    simp [Nat.cast_sub hx]; ring

/-- Change in `centerOfMass` after a single toppling step `toppleAt x ι η` on finite-support `η`
with `2 ≤ η x`. -/
theorem centerOfMass_toppleAt_sub {η : ℤ → ℕ} (hfin : (Function.support η).Finite)
    {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr) :
    centerOfMass (toppleAt x ι η) - centerOfMass η = centerOfMassStep ι := by
  rw [centerOfMass_def, centerOfMass_def, tsum_mul_toppleAt_sub hfin hx ι (fun v ↦ (v : ℝ))]
  cases ι <;> simp only [centerOfMassStep_none, centerOfMassStep_left, centerOfMassStep_right,
    centerOfMassStep_both, Int.cast_sub, Int.cast_add, Int.cast_one] <;> ring

/-- Change in `sqCenterOfMass` after a single toppling step `toppleAt x ι η` on finite-support
`η` with `2 ≤ η x`. -/
theorem sqCenterOfMass_toppleAt_sub {η : ℤ → ℕ} (hfin : (Function.support η).Finite)
    {x : ℤ} (hx : 2 ≤ η x) (ι : ToppleInstr) :
    sqCenterOfMass (toppleAt x ι η) - sqCenterOfMass η = sqCenterOfMassStep x ι := by
  rw [sqCenterOfMass_def, sqCenterOfMass_def,
    tsum_mul_toppleAt_sub hfin hx ι (fun v ↦ (v : ℝ) ^ 2)]
  cases ι <;> simp only [sqCenterOfMassStep_none, sqCenterOfMassStep_left, sqCenterOfMassStep_right,
    sqCenterOfMassStep_both, Int.cast_sub, Int.cast_add, Int.cast_one] <;> ring

private lemma finite_support_sandpileConfig (n k : ℕ) (ω : StackSpace) :
    (Function.support (sandpileConfig n k ω)).Finite := by
  refine (Finset.finite_toSet (Finset.Icc (-n : ℤ) n)).subset fun v hv ↦ ?_
  rw [Function.mem_support] at hv
  by_contra hmem
  rw [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
  exact hv (sandpileConfig_eq_zero_of_abs_ge (le_abs.mpr (by omega)))

/-- If `sandpileConfig n k ω` is stable, `centerOfMass` does not change at step `k + 1`. -/
theorem centerOfMass_sandpileConfig_succ_sub_of_isStable {n k : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) :
    centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω) = 0 := by
  rw [sandpileConfig_succ_eq_self_of_isStable hs, sub_self]

/-- Exact one-step change in `centerOfMass` when `sandpileConfig n k ω` is unstable. -/
theorem centerOfMass_sandpileConfig_succ_sub_of_not_isStable {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω) =
      centerOfMassStep (ω (leftmostUnstable (sandpileConfig n k ω),
        sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))) := by
  rw [sandpileConfig_succ_of_not_isStable hunst]
  exact centerOfMass_toppleAt_sub (finite_support_sandpileConfig n k ω)
    (one_lt_sandpileConfig_leftmostUnstable hunst) _

/-- If `sandpileConfig n k ω` is stable, `sqCenterOfMass` does not change at step `k + 1`. -/
theorem sqCenterOfMass_sandpileConfig_succ_sub_of_isStable {n k : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) :
    sqCenterOfMass (sandpileConfig n (k + 1) ω) - sqCenterOfMass (sandpileConfig n k ω) = 0 := by
  rw [sandpileConfig_succ_eq_self_of_isStable hs, sub_self]

/-- Exact one-step change in `sqCenterOfMass` when `sandpileConfig n k ω` is unstable. -/
theorem sqCenterOfMass_sandpileConfig_succ_sub_of_not_isStable {n k : ℕ} {ω : StackSpace}
    (hunst : ¬ IsStableConfig (sandpileConfig n k ω)) :
    sqCenterOfMass (sandpileConfig n (k + 1) ω) - sqCenterOfMass (sandpileConfig n k ω) =
      sqCenterOfMassStep (leftmostUnstable (sandpileConfig n k ω))
        (ω (leftmostUnstable (sandpileConfig n k ω),
          sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))) := by
  rw [sandpileConfig_succ_of_not_isStable hunst]
  exact sqCenterOfMass_toppleAt_sub (finite_support_sandpileConfig n k ω)
    (one_lt_sandpileConfig_leftmostUnstable hunst) _

/-- Uniform bound `|M_{k+1}^{(n)} - M_k^{(n)}| ≤ 1` on one-step center-of-mass increments. -/
theorem abs_centerOfMass_succ_sub_le (n k : ℕ) (ω : StackSpace) :
    |centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω)| ≤ 1 := by
  by_cases hs : IsStableConfig (sandpileConfig n k ω)
  · rw [centerOfMass_sandpileConfig_succ_sub_of_isStable hs]; norm_num
  · rw [centerOfMass_sandpileConfig_succ_sub_of_not_isStable hs]
    exact abs_centerOfMassStep_le _

/-- Uniform bound `|S_{k+1}^{(n)} - S_k^{(n)}| ≤ 2n + 1` on one-step square-center-of-mass
increments. -/
theorem abs_sqCenterOfMass_succ_sub_le (n k : ℕ) (ω : StackSpace) :
    |sqCenterOfMass (sandpileConfig n (k + 1) ω) - sqCenterOfMass (sandpileConfig n k ω)| ≤
      2 * (n : ℝ) + 1 := by
  by_cases hs : IsStableConfig (sandpileConfig n k ω)
  · rw [sqCenterOfMass_sandpileConfig_succ_sub_of_isStable hs, abs_zero]; positivity
  · rw [sqCenterOfMass_sandpileConfig_succ_sub_of_not_isStable hs]
    have hlt := abs_lt.mp (abs_leftmostUnstable_lt hs)
    have hx : |(leftmostUnstable (sandpileConfig n k ω) : ℝ)| ≤ (n : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast le_of_lt hlt.1, by exact_mod_cast le_of_lt hlt.2⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast one_le_of_not_isStableConfig_sandpileConfig hs
    cases ω (leftmostUnstable (sandpileConfig n k ω),
        sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))
    · simp only [sqCenterOfMassStep_none, abs_zero]; positivity
    · simp only [sqCenterOfMassStep_left]
      have htri := abs_add_le (-2 * (leftmostUnstable (sandpileConfig n k ω) : ℝ)) 1
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_one] at htri; linarith
    · simp only [sqCenterOfMassStep_right]
      have htri := abs_add_le (2 * (leftmostUnstable (sandpileConfig n k ω) : ℝ)) 1
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_one] at htri; linarith
    · simp only [sqCenterOfMassStep_both]
      rw [show |(2 : ℝ)| = 2 by norm_num]; linarith

/-! ### Stabilization Stopping Time and Final Configuration -/

private lemma finalConfig_of_stabTime_eq_top {n : ℕ} {ω : StackSpace}
    (htop : stabTime n ω = ⊤) : finalConfig n ω = 0 := by
  rw [finalConfig_def, htop]
  rfl

/-- With `0` particles, stabilization occurs immediately at time `0`. -/
theorem stabTime_zero (ω : StackSpace) : stabTime 0 ω = 0 := by
  rw [stabTime_def]
  exact le_antisymm (sInf_le ⟨0, rfl, fun v ↦ by simp [sandpileConfig_zero_particles]⟩) bot_le

/-- With `1` particle, stabilization occurs immediately at time `0`. -/
theorem stabTime_one (ω : StackSpace) : stabTime 1 ω = 0 := by
  rw [stabTime_def]
  refine le_antisymm (sInf_le ⟨0, rfl, fun v ↦ ?_⟩) bot_le
  rw [sandpileConfig_zero]; by_cases hv : v = 0 <;> simp [hv]

/-- Stabilization has occurred by step `k` iff `sandpileConfig n k ω` is stable. -/
theorem stabTime_le_coe_iff {n k : ℕ} {ω : StackSpace} :
    stabTime n ω ≤ k ↔ IsStableConfig (sandpileConfig n k ω) := by
  refine ⟨fun hk ↦ ?_, fun hs ↦ by rw [stabTime_def]; exact sInf_le ⟨k, rfl, hs⟩⟩
  by_contra hunst
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ stabTime n ω := by
    rw [stabTime_def]
    refine le_sInf fun t ⟨m, hm1, hm2⟩ ↦ ?_
    subst hm1
    have hlt : k < m := by
      by_contra hmk; push Not at hmk
      exact hunst (sandpileConfig_eq_of_isStable_of_le hm2 hmk ▸ hm2)
    exact Nat.cast_le.mpr hlt
  have hcontra : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := le_trans hle hk
  rw [Nat.cast_le] at hcontra; omega

/-- Step `k` precedes stabilization iff `sandpileConfig n k ω` is unstable. -/
theorem coe_lt_stabTime_iff {n k : ℕ} {ω : StackSpace} :
    (k : ℕ∞) < stabTime n ω ↔ ¬ IsStableConfig (sandpileConfig n k ω) := by
  rw [← not_le, stabTime_le_coe_iff]

/-- Stabilization occurs at exact step `k` iff `k` is the minimal stable step. -/
theorem stabTime_eq_coe_iff {n k : ℕ} {ω : StackSpace} :
    stabTime n ω = k ↔
      IsStableConfig (sandpileConfig n k ω) ∧ ∀ j < k, ¬ IsStableConfig (sandpileConfig n j ω) := by
  refine ⟨fun hk ↦ ⟨stabTime_le_coe_iff.mp (le_of_eq hk), fun j hj ↦ ?_⟩, fun ⟨hk, hlt⟩ ↦ ?_⟩
  · rw [← coe_lt_stabTime_iff, hk]; exact Nat.cast_lt.mpr hj
  · apply le_antisymm (stabTime_le_coe_iff.mpr hk)
    by_contra hnot; push Not at hnot
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (lt_of_lt_of_le hnot le_top))
    exact hlt j (Nat.cast_lt.mp (hj ▸ hnot)) (stabTime_le_coe_iff.mp (le_of_eq hj.symm))

/-- After stabilization (`stabTime n ω ≤ k`), `sandpileConfig n k ω` equals `finalConfig n ω`. -/
theorem sandpileConfig_of_stabTime_le {n k : ℕ} {ω : StackSpace} (hk : stabTime n ω ≤ k) :
    sandpileConfig n k ω = finalConfig n ω := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hk)
  have hmk : m ≤ k := Nat.cast_le.mp (hm ▸ hk)
  rw [finalConfig_of_stabTime_eq_coe hm.symm]
  exact sandpileConfig_eq_of_isStable_of_le (stabTime_le_coe_iff.mp (le_of_eq hm.symm)) hmk

/-- Once stabilization has occurred by step `k`, `finalConfig n ω = sandpileConfig n k ω`. -/
theorem finalConfig_eq_sandpileConfig_of_stabTime_le {n k : ℕ} {ω : StackSpace}
    (hk : stabTime n ω ≤ k) : finalConfig n ω = sandpileConfig n k ω :=
  (sandpileConfig_of_stabTime_le hk).symm

/-- The final configuration `finalConfig n ω` is always stable (returning `0` if `stabTime = ⊤`).
-/
theorem isStableConfig_finalConfig (n : ℕ) (ω : StackSpace) :
    IsStableConfig (finalConfig n ω) := by
  cases h : stabTime n ω with
  | top => rw [finalConfig_of_stabTime_eq_top h]; intro v; simp
  | coe k => rw [finalConfig_of_stabTime_eq_coe h]; exact stabTime_le_coe_iff.mp (le_of_eq h)

/-- The final configuration vanishes outside `(-n, n)`. -/
theorem finalConfig_eq_zero_of_abs_ge {n : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : (n : ℤ) ≤ |v|) : finalConfig n ω v = 0 := by
  cases h : stabTime n ω with
  | top => rw [finalConfig_of_stabTime_eq_top h]; rfl
  | coe k => rw [finalConfig_of_stabTime_eq_coe h]; exact sandpileConfig_eq_zero_of_abs_ge hv

/-- Conservation of total mass `n` in `finalConfig n ω` when `stabTime n ω < ⊤`. -/
theorem sum_finalConfig_eq_of_stabTime_lt_top {n : ℕ} {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    ∑ v ∈ Finset.Icc (-n : ℤ) n, finalConfig n ω v = n := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  rw [finalConfig_of_stabTime_eq_coe hk.symm]; exact sum_sandpileConfig_eq n k ω

/-- Summability of the center-of-mass series for `finalConfig n ω`. -/
theorem summable_centerOfMass_finalConfig (n : ℕ) (ω : StackSpace) :
    Summable (fun x : ℤ ↦ (x : ℝ) * (finalConfig n ω x : ℝ)) :=
  summable_mul_of_eq_zero_of_abs_ge (fun _ hv ↦ finalConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ))

/-- Summability of the square center-of-mass series for `finalConfig n ω`. -/
theorem summable_sqCenterOfMass_finalConfig (n : ℕ) (ω : StackSpace) :
    Summable (fun x : ℤ ↦ (x : ℝ) ^ 2 * (finalConfig n ω x : ℝ)) :=
  summable_mul_of_eq_zero_of_abs_ge
    (fun _ hv ↦ finalConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ) ^ 2)

/-- Finite-sum formula for `centerOfMass (finalConfig n ω)` over `[-n, n]`. -/
theorem centerOfMass_finalConfig_eq_sum (n : ℕ) (ω : StackSpace) :
    centerOfMass (finalConfig n ω) =
      ∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) * (finalConfig n ω x : ℝ) := by
  rw [centerOfMass_def]
  exact tsum_mul_eq_sum_of_eq_zero_of_abs_ge
    (fun _ hv ↦ finalConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ))

/-- Finite-sum formula for `sqCenterOfMass (finalConfig n ω)` over `[-n, n]`. -/
theorem sqCenterOfMass_finalConfig_eq_sum (n : ℕ) (ω : StackSpace) :
    sqCenterOfMass (finalConfig n ω) =
      ∑ x ∈ Finset.Icc (-n : ℤ) n, (x : ℝ) ^ 2 * (finalConfig n ω x : ℝ) := by
  rw [sqCenterOfMass_def]
  exact tsum_mul_eq_sum_of_eq_zero_of_abs_ge
    (fun _ hv ↦ finalConfig_eq_zero_of_abs_ge hv) (fun x ↦ (x : ℝ) ^ 2)

/-- Bound `|M_{K_n}^{(n)}| ≤ n ^ 2` on the final center of mass. -/
theorem abs_centerOfMass_finalConfig_le (n : ℕ) (ω : StackSpace) :
    |centerOfMass (finalConfig n ω)| ≤ (n : ℝ) ^ 2 := by
  cases h : stabTime n ω with
  | top => rw [centerOfMass_finalConfig_eq_sum, finalConfig_of_stabTime_eq_top h]; simp
  | coe k => rw [finalConfig_of_stabTime_eq_coe h]; exact abs_centerOfMass_sandpileConfig_le n k ω

/-- Nonnegativity `0 ≤ S_{K_n}^{(n)}` of the final square center of mass. -/
theorem sqCenterOfMass_finalConfig_nonneg (n : ℕ) (ω : StackSpace) :
    0 ≤ sqCenterOfMass (finalConfig n ω) := by
  rw [sqCenterOfMass_finalConfig_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Bound `S_{K_n}^{(n)} ≤ n ^ 3` on the final square center of mass. -/
theorem sqCenterOfMass_finalConfig_le (n : ℕ) (ω : StackSpace) :
    sqCenterOfMass (finalConfig n ω) ≤ (n : ℝ) ^ 3 := by
  cases h : stabTime n ω with
  | top => rw [sqCenterOfMass_finalConfig_eq_sum, finalConfig_of_stabTime_eq_top h]; simp
  | coe k => rw [finalConfig_of_stabTime_eq_coe h]; exact sqCenterOfMass_sandpileConfig_le n k ω

/-! ### Boundaries, Paired Hole Invariant, and Single-Hole Property -/

private lemma pos_set_nonempty_of_sum_eq {n : ℕ} {η : ℤ → ℕ} (hn : 1 ≤ n)
    (hsum : ∑ v ∈ Finset.Icc (-n : ℤ) n, η v = n) :
    {v : ℤ | 0 < η v}.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ v ∈ Finset.Icc (-n : ℤ) n, η v = 0 := by
    intro v _
    by_contra hpos
    have hmem : v ∈ {w : ℤ | 0 < η w} := Nat.pos_of_ne_zero hpos
    rw [hemp] at hmem
    exact hmem
  rw [Finset.sum_eq_zero hzero] at hsum
  omega

private lemma bddBelow_pos_of_supp {n : ℕ} {η : ℤ → ℕ} (hsupp : ∀ v : ℤ, (n : ℤ) ≤ |v| → η v = 0) :
    BddBelow {v : ℤ | 0 < η v} := by
  refine ⟨-(n : ℤ), fun v hv ↦ ?_⟩
  by_contra hlt; have : 0 < η v := hv; have := hsupp v (le_abs.mpr (Or.inr (by omega))); omega

private lemma bddAbove_pos_of_supp {n : ℕ} {η : ℤ → ℕ} (hsupp : ∀ v : ℤ, (n : ℤ) ≤ |v| → η v = 0) :
    BddAbove {v : ℤ | 0 < η v} := by
  refine ⟨(n : ℤ), fun v hv ↦ ?_⟩
  by_contra hlt; have : 0 < η v := hv; have := hsupp v (le_abs.mpr (Or.inl (by omega))); omega

private lemma sandpileConfig_eq_zero_of_lt_leftBoundary {n k : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : v < leftBoundary (sandpileConfig n k ω)) : sandpileConfig n k ω v = 0 := by
  by_contra hne
  have hle : leftBoundary (sandpileConfig n k ω) ≤ v := by
    rw [leftBoundary_def]
    exact csInf_le (bddBelow_pos_of_supp (fun _ hw ↦ sandpileConfig_eq_zero_of_abs_ge hw))
      (Nat.pos_of_ne_zero hne)
  omega

private lemma sandpileConfig_eq_zero_of_rightBoundary_lt {n k : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : rightBoundary (sandpileConfig n k ω) < v) : sandpileConfig n k ω v = 0 := by
  by_contra hne
  have hle : v ≤ rightBoundary (sandpileConfig n k ω) := by
    rw [rightBoundary_def]
    exact le_csSup (bddAbove_pos_of_supp (fun _ hw ↦ sandpileConfig_eq_zero_of_abs_ge hw))
      (Nat.pos_of_ne_zero hne)
  omega

/-- For `1 ≤ n`, the left boundary vertex of `sandpileConfig n k ω` carries at least `1`
particle. -/
theorem zero_lt_sandpileConfig_leftBoundary {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    0 < sandpileConfig n k ω (leftBoundary (sandpileConfig n k ω)) := by
  rw [leftBoundary_def]
  exact Int.csInf_mem (pos_set_nonempty_of_sum_eq hn (sum_sandpileConfig_eq n k ω))
    (bddBelow_pos_of_supp (fun _ hw ↦ sandpileConfig_eq_zero_of_abs_ge hw))

/-- For `1 ≤ n`, the right boundary vertex of `sandpileConfig n k ω` carries at least `1`
particle. -/
theorem zero_lt_sandpileConfig_rightBoundary {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    0 < sandpileConfig n k ω (rightBoundary (sandpileConfig n k ω)) := by
  rw [rightBoundary_def]
  exact Int.csSup_mem (pos_set_nonempty_of_sum_eq hn (sum_sandpileConfig_eq n k ω))
    (bddAbove_pos_of_supp (fun _ hw ↦ sandpileConfig_eq_zero_of_abs_ge hw))

/-- Strict left support bound `-(n : ℤ) < leftBoundary (sandpileConfig n k ω)` for `1 ≤ n`. -/
theorem neg_natCast_lt_leftBoundary_sandpileConfig {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    -(n : ℤ) < leftBoundary (sandpileConfig n k ω) := by
  have hpos := zero_lt_sandpileConfig_leftBoundary hn (k := k) ω
  by_contra hle
  have := sandpileConfig_eq_zero_of_abs_ge (n := n) (k := k) (ω := ω)
    (show (n : ℤ) ≤ |leftBoundary (sandpileConfig n k ω)| by rw [le_abs]; right; omega)
  omega

/-- Strict right support bound `rightBoundary (sandpileConfig n k ω) < (n : ℤ)` for `1 ≤ n`. -/
theorem rightBoundary_sandpileConfig_lt_natCast {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    rightBoundary (sandpileConfig n k ω) < (n : ℤ) := by
  have hpos := zero_lt_sandpileConfig_rightBoundary hn (k := k) ω
  by_contra hle
  have := sandpileConfig_eq_zero_of_abs_ge (n := n) (k := k) (ω := ω)
    (show (n : ℤ) ≤ |rightBoundary (sandpileConfig n k ω)| by rw [le_abs]; left; omega)
  omega

/-- Ordering `leftBoundary ≤ rightBoundary` on `sandpileConfig n k ω` for `1 ≤ n`. -/
theorem leftBoundary_le_rightBoundary_sandpileConfig {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    leftBoundary (sandpileConfig n k ω) ≤ rightBoundary (sandpileConfig n k ω) := by
  have hpos := zero_lt_sandpileConfig_leftBoundary hn (k := k) ω
  rw [rightBoundary_def]
  exact le_csSup (bddAbove_pos_of_supp (fun _ hw ↦ sandpileConfig_eq_zero_of_abs_ge hw)) hpos

/-- For `1 ≤ n`, `leftBoundary (sandpileConfig n k ω) ≤ 0`. -/
theorem leftBoundary_sandpileConfig_nonpos {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    leftBoundary (sandpileConfig n k ω) ≤ 0 := by
  by_contra hpos
  have htail := sum_tail_right_sandpileConfig_le (k := k) ω hn
  have hsum := sum_sandpileConfig_eq n k ω
  have heq : ∑ v ∈ Finset.Icc (-n : ℤ) n, sandpileConfig n k ω v =
      ∑ v ∈ Finset.Icc (1 : ℤ) n, sandpileConfig n k ω v := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun v _ hv ↦ ?_).symm
    rw [Finset.mem_Icc, not_and_or, not_le] at hv
    rcases hv with h1 | h2
    · exact sandpileConfig_eq_zero_of_lt_leftBoundary (by omega)
    · exact sandpileConfig_eq_zero_of_abs_ge (le_abs.mpr (Or.inl (by omega)))
  rw [heq] at hsum; simp only [Nat.cast_one] at htail; omega

/-- For `1 ≤ n`, `0 ≤ rightBoundary (sandpileConfig n k ω)`. -/
theorem rightBoundary_sandpileConfig_nonneg {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    0 ≤ rightBoundary (sandpileConfig n k ω) := by
  by_contra hneg
  have htail := sum_tail_left_sandpileConfig_le (k := k) ω hn
  have hsum := sum_sandpileConfig_eq n k ω
  have heq : ∑ v ∈ Finset.Icc (-n : ℤ) n, sandpileConfig n k ω v =
      ∑ v ∈ Finset.Icc (-n : ℤ) (-1), sandpileConfig n k ω v := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun v _ hv ↦ ?_).symm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with h1 | h2
    · exact sandpileConfig_eq_zero_of_abs_ge (le_abs.mpr (Or.inr (by omega)))
    · exact sandpileConfig_eq_zero_of_rightBoundary_lt (by omega)
  rw [heq] at hsum; simp only [Nat.cast_one] at htail; omega

private def HoleInv (η : ℤ → ℕ) : Prop :=
  (∀ v : ℤ, leftBoundary η ≤ v → v + 1 ≤ rightBoundary η → η v = 0 → η (v + 1) = 0 → False) ∧
  (∀ a b : ℤ, leftBoundary η ≤ a → a < b → b ≤ rightBoundary η → η a = 0 → η b = 0 →
    ∃ z : ℤ, a < z ∧ z < b ∧ 1 < η z)

private lemma holeInv_initialConfig {n : ℕ} (hn : 1 ≤ n) : HoleInv (initialConfig n) := by
  have hset : {v : ℤ | 0 < initialConfig n v} = {0} := by
    ext v; by_cases hv : v = 0 <;> simp [hv]; omega
  have hl : leftBoundary (initialConfig n) = 0 := by rw [leftBoundary_def, hset]; simp
  have hr : rightBoundary (initialConfig n) = 0 := by rw [rightBoundary_def, hset]; simp
  exact ⟨fun _ _ _ _ _ ↦ by omega, fun _ _ _ _ _ _ _ ↦ by omega⟩

private lemma le_toppleAt_of_ne {η : ℤ → ℕ} {x w : ℤ} (ι : ToppleInstr) (hw : w ≠ x) :
    η w ≤ toppleAt x ι η w := by
  rw [toppleAt_apply_eq]; simp only [hw, ↓reduceIte]; exact Nat.le_add_right _ _

private lemma both_of_toppleAt_self_eq_zero {η : ℤ → ℕ} {x : ℤ} (hx : 2 ≤ η x)
    {ι : ToppleInstr} (hz : toppleAt x ι η x = 0) : ι = .both := by
  cases ι
  · simp only [toppleAt_none] at hz; omega
  · simp only [toppleAt_left_self] at hz; omega
  · simp only [toppleAt_right_self] at hz; omega
  · rfl

private lemma mem_old_of_toppleAt_eq_zero {η : ℤ → ℕ} {x : ℤ} (ι : ToppleInstr)
    (hx2 : 2 ≤ η x) (hzero_l : ∀ v < leftBoundary η, η v = 0)
    (hzero_r : ∀ v, rightBoundary η < v → η v = 0)
    (hpos_l' : 0 < toppleAt x ι η (leftBoundary (toppleAt x ι η)))
    (hpos_r' : 0 < toppleAt x ι η (rightBoundary (toppleAt x ι η)))
    {v : ℤ} (hlv : leftBoundary (toppleAt x ι η) ≤ v)
    (hvr : v ≤ rightBoundary (toppleAt x ι η)) (hv0 : toppleAt x ι η v = 0) :
    leftBoundary η ≤ v ∧ v ≤ rightBoundary η := by
  have hlx : leftBoundary η ≤ x := by by_contra h; exact absurd (hzero_l x (by omega)) (by omega)
  have hxr : x ≤ rightBoundary η := by by_contra h; exact absurd (hzero_r x (by omega)) (by omega)
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · have hall : ∀ w ≤ v, toppleAt x ι η w = 0 := fun w hwv ↦ by
      by_cases hw : w = v
      · exact hw ▸ hv0
      · rw [toppleAt_apply_eq]
        simp [show w ≠ x by omega, inGain, show w ≠ x - 1 by omega, show w ≠ x + 1 by omega,
          hzero_l w (by omega)]
    exact absurd (hall _ hlv) (by omega)
  · have hall : ∀ w ≥ v, toppleAt x ι η w = 0 := fun w hwv ↦ by
      by_cases hw : w = v
      · exact hw ▸ hv0
      · rw [toppleAt_apply_eq]
        simp [show w ≠ x by omega, inGain, show w ≠ x - 1 by omega, show w ≠ x + 1 by omega,
          hzero_r w (by omega)]
    exact absurd (hall _ hvr) (by omega)

private lemma holeInv_toppleAt {η : ℤ → ℕ} (ih : HoleInv η) {x : ℤ} (ι : ToppleInstr)
    (hx2 : 2 ≤ η x) (hmin : ∀ v < x, η v ≤ 1)
    (hzero_l : ∀ v < leftBoundary η, η v = 0) (hzero_r : ∀ v, rightBoundary η < v → η v = 0)
    (hpos_l' : 0 < toppleAt x ι η (leftBoundary (toppleAt x ι η)))
    (hpos_r' : 0 < toppleAt x ι η (rightBoundary (toppleAt x ι η))) :
    HoleInv (toppleAt x ι η) := by
  have hlx : leftBoundary η ≤ x := by by_contra h; exact absurd (hzero_l x (by omega)) (by omega)
  have hxr : x ≤ rightBoundary η := by by_contra h; exact absurd (hzero_r x (by omega)) (by omega)
  have hm : ∀ {v : ℤ}, leftBoundary (toppleAt x ι η) ≤ v → v ≤ rightBoundary (toppleAt x ι η) →
      toppleAt x ι η v = 0 → leftBoundary η ≤ v ∧ v ≤ rightBoundary η :=
    fun h1 h2 h3 ↦ mem_old_of_toppleAt_eq_zero ι hx2 hzero_l hzero_r hpos_l' hpos_r' h1 h2 h3
  have hno_adj : ∀ v : ℤ, leftBoundary (toppleAt x ι η) ≤ v →
      v + 1 ≤ rightBoundary (toppleAt x ι η) →
      toppleAt x ι η v = 0 → toppleAt x ι η (v + 1) = 0 → False := by
    intro v hlv hvr hv0 hv1
    have h1 := hm hlv (by omega) hv0; have h2 := hm (by omega) hvr hv1
    by_cases hvx : v = x
    · subst hvx; have hι := both_of_toppleAt_self_eq_zero hx2 hv0; subst hι
      rw [toppleAt_both_add_one] at hv1; omega
    · by_cases hv1x : v + 1 = x
      · rw [show v = x - 1 by omega] at hv0; rw [show v + 1 = x from hv1x] at hv1
        have hι := both_of_toppleAt_self_eq_zero hx2 hv1; subst hι
        rw [toppleAt_both_sub_one] at hv0; omega
      · exact ih.1 v h1.1 h2.2 (by have := le_toppleAt_of_ne (η := η) ι hvx; omega)
          (by have := le_toppleAt_of_ne (η := η) ι hv1x; omega)
  refine ⟨hno_adj, fun a b hla hab hbr ha0 hb0 ↦ ?_⟩
  have ha_old := hm hla (by omega) ha0; have hb_old := hm (by omega) hbr hb0
  have hright_gap : ∀ c : ℤ, x < c → c ≤ rightBoundary η → toppleAt x ι η c = 0 →
      (ι = .right ∨ ι = .both) → ∃ z, x < z ∧ z < c ∧ 1 < toppleAt x ι η z := by
    intro c hxc hcr hc0 hι
    have hxp_ge : η (x + 1) + 1 ≤ toppleAt x ι η (x + 1) := by
      rcases hι with rfl | rfl
      · rw [toppleAt_right_add_one]
      · rw [toppleAt_both_add_one]
    have hxc1 : x + 1 < c := by
      by_contra h; have hce : c = x + 1 := by omega
      subst hce; omega
    have hc_eta : η c = 0 := by have := le_toppleAt_of_ne (η := η) ι (show c ≠ x by omega); omega
    by_cases hxp0 : η (x + 1) = 0
    · obtain ⟨z, hz1, hz2, hzgt⟩ := ih.2 (x + 1) c (by omega) hxc1 hcr hxp0 hc_eta
      exact ⟨z, by omega, hz2, lt_of_lt_of_le hzgt (le_toppleAt_of_ne ι (by omega))⟩
    · exact ⟨x + 1, by omega, hxc1, by omega⟩
  have hleft_gap : ∀ c : ℤ, leftBoundary η ≤ c → c < x → toppleAt x ι η c = 0 →
      (ι = .left ∨ ι = .both) → ∃ z, c < z ∧ z < x ∧ 1 < toppleAt x ι η z := by
    intro c hcl hcx hc0 hι
    have hxm_ge : η (x - 1) + 1 ≤ toppleAt x ι η (x - 1) := by
      rcases hι with rfl | rfl
      · rw [toppleAt_left_sub_one]
      · rw [toppleAt_both_sub_one]
    have hcx1 : c < x - 1 := by
      by_contra h; have hce : c = x - 1 := by omega
      subst hce; omega
    have hc_eta : η c = 0 := by have := le_toppleAt_of_ne (η := η) ι (show c ≠ x by omega); omega
    by_cases hxm0 : η (x - 1) = 0
    · obtain ⟨z, _, hz2, hzgt⟩ := ih.2 c (x - 1) hcl hcx1 (by omega) hc_eta hxm0
      exact absurd (hmin z (by omega)) (by omega)
    · exact ⟨x - 1, hcx1, by omega, by omega⟩
  by_cases hax : a = x
  · subst hax; exact hright_gap b hab hb_old.2 hb0 (Or.inr (both_of_toppleAt_self_eq_zero hx2 ha0))
  · by_cases hbx : b = x
    · subst hbx; exact hleft_gap a ha_old.1 hab ha0 (Or.inr (both_of_toppleAt_self_eq_zero hx2 hb0))
    · have ha_eta : η a = 0 := by have := le_toppleAt_of_ne (η := η) ι hax; omega
      have hb_eta : η b = 0 := by have := le_toppleAt_of_ne (η := η) ι hbx; omega
      obtain ⟨z, hz1, hz2, hzgt⟩ := ih.2 a b ha_old.1 hab hb_old.2 ha_eta hb_eta
      rcases eq_or_ne z x with rfl | hzx
      · cases hι : ι
        · exact ⟨z, hz1, hz2, by rw [toppleAt_none]; exact hzgt⟩
        · obtain ⟨w, hw1, hw2, hwgt⟩ := hleft_gap a ha_old.1 hz1 ha0 (Or.inl hι)
          exact ⟨w, hw1, by omega, by simpa [hι] using hwgt⟩
        · obtain ⟨w, hw1, hw2, hwgt⟩ := hright_gap b hz2 hb_old.2 hb0 (Or.inl hι)
          exact ⟨w, by omega, hw2, by simpa [hι] using hwgt⟩
        · obtain ⟨w, hw1, hw2, hwgt⟩ := hright_gap b hz2 hb_old.2 hb0 (Or.inr hι)
          exact ⟨w, by omega, hw2, by simpa [hι] using hwgt⟩
      · exact ⟨z, hz1, hz2, lt_of_lt_of_le hzgt (le_toppleAt_of_ne ι hzx)⟩

private lemma holeInv_sandpileConfig {n k : ℕ} (hn : 1 ≤ n) (ω : StackSpace) :
    HoleInv (sandpileConfig n k ω) := by
  induction k with
  | zero => rw [sandpileConfig_zero]; exact holeInv_initialConfig hn
  | succ k ih =>
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rwa [sandpileConfig_succ_eq_self_of_isStable hs]
      · rw [sandpileConfig_succ_of_not_isStable hs]
        refine holeInv_toppleAt ih _ (one_lt_sandpileConfig_leftmostUnstable hs)
          (fun _ hv ↦ sandpileConfig_le_one_of_lt_leftmostUnstable hs hv)
          (fun _ hv ↦ sandpileConfig_eq_zero_of_lt_leftBoundary hv)
          (fun _ hv ↦ sandpileConfig_eq_zero_of_rightBoundary_lt hv) ?_ ?_
        · rw [← sandpileConfig_succ_of_not_isStable hs]
          exact zero_lt_sandpileConfig_leftBoundary hn (k := k + 1) ω
        · rw [← sandpileConfig_succ_of_not_isStable hs]
          exact zero_lt_sandpileConfig_rightBoundary hn (k := k + 1) ω

/-- Single-hole property (`\label{lem:holes}`) for any stable `sandpileConfig n k ω`: within
`[leftBoundary, rightBoundary]`, at most one site is vacant (`0` particles). -/
theorem holes_of_isStableConfig_sandpileConfig {n k : ℕ} {ω : StackSpace}
    (hs : IsStableConfig (sandpileConfig n k ω)) :
    sandpileConfig n k ω =
        Set.indicator (Set.Icc (leftBoundary (sandpileConfig n k ω))
          (rightBoundary (sandpileConfig n k ω))) (fun _ ↦ 1) ∨
      ∃ h ∈ Set.Icc (leftBoundary (sandpileConfig n k ω))
          (rightBoundary (sandpileConfig n k ω)),
        sandpileConfig n k ω =
          Set.indicator (Set.Icc (leftBoundary (sandpileConfig n k ω))
            (rightBoundary (sandpileConfig n k ω))) (fun _ ↦ 1) - diracConfig h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · right
    have hzero : sandpileConfig 0 k ω = 0 := funext (sandpileConfig_zero_particles k ω)
    have hset : {v : ℤ | 0 < sandpileConfig 0 k ω v} = ∅ := by ext v; simp [hzero]
    have hl : leftBoundary (sandpileConfig 0 k ω) = 0 := by
      rw [leftBoundary_def, hset, Int.csInf_empty]
    have hr : rightBoundary (sandpileConfig 0 k ω) = 0 := by
      rw [rightBoundary_def, hset, Int.csSup_empty]
    refine ⟨0, by rw [hl, hr]; simp, funext fun v ↦ ?_⟩
    rw [hl, hr, hzero]; by_cases hv : v = 0 <;> simp [hv]
  · classical
    have hout : ∀ v ∉ Set.Icc (leftBoundary (sandpileConfig n k ω))
        (rightBoundary (sandpileConfig n k ω)), sandpileConfig n k ω v = 0 := fun v hv ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
      rcases hv with h1 | h2
      · exact sandpileConfig_eq_zero_of_lt_leftBoundary h1
      · exact sandpileConfig_eq_zero_of_rightBoundary_lt h2
    by_cases hex : ∃ h ∈ Set.Icc (leftBoundary (sandpileConfig n k ω))
        (rightBoundary (sandpileConfig n k ω)), sandpileConfig n k ω h = 0
    · right; rcases hex with ⟨h, hhmem, hh0⟩
      refine ⟨h, hhmem, funext fun v ↦ ?_⟩
      have hinv := (holeInv_sandpileConfig (k := k) hn ω).2
      by_cases hvmem : v ∈ Set.Icc (leftBoundary (sandpileConfig n k ω))
          (rightBoundary (sandpileConfig n k ω))
      · by_cases hvh : v = h
        · subst hvh; simp [hvmem, hh0]
        · have hvpos : 0 < sandpileConfig n k ω v := by
            by_contra hv0; have hv_eq : sandpileConfig n k ω v = 0 := by omega
            rcases lt_or_gt_of_ne hvh with hlt | hgt
            · obtain ⟨z, _, _, _⟩ := hinv v h hvmem.1 hlt hhmem.2 hv_eq hh0
              have := hs z; omega
            · obtain ⟨z, _, _, _⟩ := hinv h v hhmem.1 hgt hvmem.2 hh0 hv_eq
              have := hs z; omega
          have hvle := hs v; simp [hvmem, hvh, show sandpileConfig n k ω v = 1 by omega]
      · simp [hvmem, show v ≠ h from fun e ↦ hvmem (e ▸ hhmem), hout v hvmem]
    · left; push Not at hex; funext v
      by_cases hvmem : v ∈ Set.Icc (leftBoundary (sandpileConfig n k ω))
          (rightBoundary (sandpileConfig n k ω))
      · have := Nat.pos_of_ne_zero (hex v hvmem); have := hs v
        simp [hvmem, show sandpileConfig n k ω v = 1 by omega]
      · simp [hvmem, hout v hvmem]

private lemma boundaries_eq_zero_of_eq_zero {η : ℤ → ℕ} (h : η = 0) :
    leftBoundary η = 0 ∧ rightBoundary η = 0 := by
  have hset : {u : ℤ | 0 < η u} = ∅ := by ext u; simp [h]
  exact ⟨by rw [leftBoundary_def, hset, Int.csInf_empty],
    by rw [rightBoundary_def, hset, Int.csSup_empty]⟩

/-- Single-hole property (`\label{lem:holes}`) for `finalConfig n ω`: the final configuration equals
`1` on `limitShape n ω` except at possibly a single vacant hole `h ∈ limitShape n ω`. -/
theorem finalConfig_holes (n : ℕ) (ω : StackSpace) :
    finalConfig n ω = Set.indicator (limitShape n ω) (fun _ ↦ 1) ∨
      ∃ h ∈ limitShape n ω,
        finalConfig n ω = Set.indicator (limitShape n ω) (fun _ ↦ 1) - diracConfig h := by
  cases h : stabTime n ω with
  | top =>
      right
      have hzero : finalConfig n ω = 0 := finalConfig_of_stabTime_eq_top h
      obtain ⟨hl, hr⟩ := boundaries_eq_zero_of_eq_zero hzero
      have hlim : limitShape n ω = Set.Icc 0 0 := by rw [limitShape_def, hl, hr]
      refine ⟨0, by rw [hlim]; simp, funext fun v ↦ ?_⟩
      rw [hzero, hlim]; by_cases hv : v = 0 <;> simp [hv]
  | coe k =>
      have hs : IsStableConfig (sandpileConfig n k ω) := stabTime_le_coe_iff.mp (le_of_eq h)
      rw [finalConfig_of_stabTime_eq_coe h, limitShape_def, finalConfig_of_stabTime_eq_coe h]
      exact holes_of_isStableConfig_sandpileConfig hs

/-! ### Hole Vertex and Final Moment Identities -/

/-- Hole position within `[leftBoundary η, rightBoundary η]`, defaulting to `0` if no site in
the boundary interval is vacant. -/
noncomputable def holeVertex (η : ℤ → ℕ) : ℤ :=
  @dite ℤ (∃ v ∈ Set.Icc (leftBoundary η) (rightBoundary η), η v = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `holeVertex`. -/
theorem holeVertex_def (η : ℤ → ℕ) :
    holeVertex η =
      @dite ℤ (∃ v ∈ Set.Icc (leftBoundary η) (rightBoundary η), η v = 0)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

private lemma boundaries_finalConfig_of_zero {ω : StackSpace} :
    leftBoundary (finalConfig 0 ω) = 0 ∧ rightBoundary (finalConfig 0 ω) = 0 := by
  refine boundaries_eq_zero_of_eq_zero ?_
  rw [finalConfig_of_stabTime_eq_coe (stabTime_zero ω)]
  funext u; exact sandpileConfig_zero_particles 0 ω u

/-- Uniqueness of the hole vertex in `limitShape n ω`: any site `v ∈ limitShape n ω` with
`finalConfig n ω v = 0` equals `holeVertex (finalConfig n ω)`. -/
theorem holeVertex_finalConfig_eq {n : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : v ∈ limitShape n ω) (hv0 : finalConfig n ω v = 0) :
    holeVertex (finalConfig n ω) = v := by
  have hex : ∃ w ∈ Set.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)),
      finalConfig n ω w = 0 := ⟨v, by simpa [limitShape_def] using hv, hv0⟩
  rw [holeVertex_def]; split_ifs
  let w := Classical.choose hex
  have hw_mem : w ∈ limitShape n ω := by
    rw [limitShape_def]; exact (Classical.choose_spec hex).1
  have hw0 : finalConfig n ω w = 0 := (Classical.choose_spec hex).2
  cases h : stabTime n ω with
  | top =>
      obtain ⟨hl, hr⟩ := boundaries_eq_zero_of_eq_zero (finalConfig_of_stabTime_eq_top h)
      rw [limitShape_def, hl, hr, Set.mem_Icc] at hv hw_mem; omega
  | coe k =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨hl, hr⟩ := boundaries_finalConfig_of_zero (ω := ω)
        rw [limitShape_def, hl, hr, Set.mem_Icc] at hv hw_mem; omega
      · rw [limitShape_def] at hv hw_mem
        rw [finalConfig_of_stabTime_eq_coe h] at hv hw_mem hv0 hw0
        have hinv := (holeInv_sandpileConfig (k := k) hn ω).2
        have hs : IsStableConfig (sandpileConfig n k ω) := stabTime_le_coe_iff.mp (le_of_eq h)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨z, _, _, _⟩ := hinv w v hw_mem.1 hlt hv.2 hw0 hv0
          exact absurd (hs z) (by omega)
        · obtain ⟨z, _, _, _⟩ := hinv v w hv.1 hgt hw_mem.2 hv0 hw0
          exact absurd (hs z) (by omega)

/-- Left boundary of `finalConfig n ω` is nonpositive when `1 ≤ n` and `stabTime n ω < ⊤`. -/
theorem leftBoundary_finalConfig_nonpos {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) : leftBoundary (finalConfig n ω) ≤ 0 := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  rw [finalConfig_of_stabTime_eq_coe hk.symm]; exact leftBoundary_sandpileConfig_nonpos hn ω

/-- Right boundary of `finalConfig n ω` is nonnegative when `1 ≤ n` and `stabTime n ω < ⊤`. -/
theorem rightBoundary_finalConfig_nonneg {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) : 0 ≤ rightBoundary (finalConfig n ω) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  rw [finalConfig_of_stabTime_eq_coe hk.symm]; exact rightBoundary_sandpileConfig_nonneg hn ω

/-- Strict left support bound `-(n : ℤ) < leftBoundary (finalConfig n ω)`. -/
theorem neg_natCast_lt_leftBoundary_finalConfig {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) : -(n : ℤ) < leftBoundary (finalConfig n ω) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  rw [finalConfig_of_stabTime_eq_coe hk.symm]; exact neg_natCast_lt_leftBoundary_sandpileConfig hn ω

/-- Strict right support bound `rightBoundary (finalConfig n ω) < (n : ℤ)`. -/
theorem rightBoundary_finalConfig_lt_natCast {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) : rightBoundary (finalConfig n ω) < (n : ℤ) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  rw [finalConfig_of_stabTime_eq_coe hk.symm]; exact rightBoundary_sandpileConfig_lt_natCast hn ω

/-- Ordering `leftBoundary ≤ rightBoundary` on `finalConfig n ω`. -/
theorem leftBoundary_le_rightBoundary_finalConfig {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    leftBoundary (finalConfig n ω) ≤ rightBoundary (finalConfig n ω) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  rw [finalConfig_of_stabTime_eq_coe hk.symm]
  exact leftBoundary_le_rightBoundary_sandpileConfig hn ω

/-- The hole vertex always lies in `limitShape n ω`. -/
theorem holeVertex_finalConfig_mem (n : ℕ) (ω : StackSpace) :
    holeVertex (finalConfig n ω) ∈ limitShape n ω := by
  rw [holeVertex_def, limitShape_def]; split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · rw [Set.mem_Icc]
    cases h : stabTime n ω with
    | top =>
        obtain ⟨hl, hr⟩ := boundaries_eq_zero_of_eq_zero (finalConfig_of_stabTime_eq_top h)
        rw [hl, hr]; exact ⟨le_rfl, le_rfl⟩
    | coe k =>
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · obtain ⟨hl, hr⟩ := boundaries_finalConfig_of_zero (ω := ω)
          rw [hl, hr]; exact ⟨le_rfl, le_rfl⟩
        · have hfin : stabTime n ω < ⊤ := h ▸ WithTop.coe_lt_top k
          exact ⟨leftBoundary_finalConfig_nonpos hn hfin, rightBoundary_finalConfig_nonneg hn hfin⟩

/-- Support bound `|holeVertex (finalConfig n ω)| ≤ (n : ℤ)`. -/
theorem abs_holeVertex_finalConfig_le (n : ℕ) (ω : StackSpace) :
    |holeVertex (finalConfig n ω)| ≤ (n : ℤ) := by
  have hmem := holeVertex_finalConfig_mem n ω
  rw [limitShape_def, Set.mem_Icc] at hmem
  cases h : stabTime n ω with
  | top =>
      obtain ⟨hl, hr⟩ := boundaries_eq_zero_of_eq_zero (finalConfig_of_stabTime_eq_top h)
      rw [hl, hr] at hmem
      rw [show holeVertex (finalConfig n ω) = 0 by omega, abs_zero]; exact Int.natCast_nonneg n
  | coe k =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨hl, hr⟩ := boundaries_finalConfig_of_zero (ω := ω)
        rw [hl, hr] at hmem; simp [show holeVertex (finalConfig 0 ω) = 0 by omega]
      · have hfin : stabTime n ω < ⊤ := h ▸ WithTop.coe_lt_top k
        exact abs_le.mpr ⟨by linarith [neg_natCast_lt_leftBoundary_finalConfig hn hfin],
          by linarith [rightBoundary_finalConfig_lt_natCast hn hfin]⟩

private lemma finalConfig_eq_zero_of_not_mem_Icc {n : ℕ} {ω : StackSpace} {v : ℤ}
    (hv : v ∉ Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω))) :
    finalConfig n ω v = 0 := by
  rw [Finset.mem_Icc] at hv
  have hvlim : v ∉ limitShape n ω := by simpa [limitShape_def, Set.mem_Icc] using hv
  rcases finalConfig_holes n ω with heq | ⟨h, hh, heq⟩
  · rw [heq, Set.indicator_of_notMem hvlim]
  · rw [heq]; simp [hvlim, show v ≠ h from fun e ↦ hvlim (e ▸ hh)]

private lemma sum_finalConfig_Icc_boundaries {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    ∑ v ∈ Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)),
      finalConfig n ω v = n := by
  have hsub : Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)) ⊆
      Finset.Icc (-n : ℤ) n :=
    Finset.Icc_subset_Icc (le_of_lt (neg_natCast_lt_leftBoundary_finalConfig hn hfin))
      (le_of_lt (rightBoundary_finalConfig_lt_natCast hn hfin))
  rw [Finset.sum_subset hsub fun v _ hv ↦ finalConfig_eq_zero_of_not_mem_Icc hv,
    sum_finalConfig_eq_of_stabTime_lt_top hfin]

/-- Lower bound `n ≤ rightBoundary - leftBoundary + 1` on the stabilized interval width. -/
theorem sub_leftBoundary_finalConfig_ge {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    (n : ℤ) ≤ rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) + 1 := by
  have hle : ∑ v ∈ Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)),
      finalConfig n ω v ≤
      (Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω))).card := by
    simpa [Finset.sum_const] using
      Finset.sum_le_sum (fun v (_ : v ∈ Finset.Icc _ _) ↦ isStableConfig_finalConfig n ω v)
  rw [sum_finalConfig_Icc_boundaries hn hfin] at hle
  have hlr := leftBoundary_le_rightBoundary_finalConfig hn hfin
  have hcard : ((Finset.Icc (leftBoundary (finalConfig n ω))
      (rightBoundary (finalConfig n ω))).card : ℤ) =
      rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) + 1 := by
    rw [Int.card_Icc]; omega
  omega

/-- Upper bound `rightBoundary - leftBoundary + 1 ≤ n + 1` on the stabilized interval width. -/
theorem sub_leftBoundary_finalConfig_le {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) + 1 ≤ (n : ℤ) + 1 := by
  have hlr := leftBoundary_le_rightBoundary_finalConfig hn hfin
  have hcard : ((Finset.Icc (leftBoundary (finalConfig n ω))
      (rightBoundary (finalConfig n ω))).card : ℤ) =
      rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) + 1 := by
    rw [Int.card_Icc]; omega
  have hsum := sum_finalConfig_Icc_boundaries hn hfin
  rcases finalConfig_holes n ω with heq | ⟨h, hh, heq⟩
  · have : ∑ v ∈ Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)),
        finalConfig n ω v =
        (Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω))).card := by
      have hc : ∀ v ∈ Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)),
          finalConfig n ω v = 1 := fun v hv ↦ by
        rw [Finset.mem_Icc] at hv
        rw [heq, Set.indicator_of_mem (by simpa [limitShape_def, Set.mem_Icc] using hv)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  · have hhfin : h ∈ Finset.Icc (leftBoundary (finalConfig n ω))
        (rightBoundary (finalConfig n ω)) := by
      simpa [limitShape_def, Finset.mem_Icc, Set.mem_Icc] using hh
    have hcongr : ∀ v ∈ Finset.Icc (leftBoundary (finalConfig n ω))
        (rightBoundary (finalConfig n ω)),
        finalConfig n ω v + (if v = h then 1 else 0) = 1 := fun v hv ↦ by
      rw [Finset.mem_Icc] at hv
      have hv' : v ∈ limitShape n ω := by simpa [limitShape_def, Set.mem_Icc] using hv
      rw [heq]; by_cases hvh : v = h <;> simp [hv', hh, hvh]
    have hsumc := Finset.sum_congr rfl hcongr
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, smul_eq_mul, mul_one] at hsumc
    simp only [hhfin, ↓reduceIte] at hsumc; omega

private lemma sum_mul_finalConfig_eq_sub_holeVertex {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) (w : ℤ → ℝ) (hw0 : w 0 = 0) :
    ∑ x ∈ Finset.Icc (-n : ℤ) n, w x * (finalConfig n ω x : ℝ) =
      (∑ x ∈ Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)), w x) -
        w (holeVertex (finalConfig n ω)) := by
  have hsub : Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)) ⊆
      Finset.Icc (-n : ℤ) n :=
    Finset.Icc_subset_Icc (le_of_lt (neg_natCast_lt_leftBoundary_finalConfig hn hfin))
      (le_of_lt (rightBoundary_finalConfig_lt_natCast hn hfin))
  rw [← Finset.sum_subset hsub fun x _ hx ↦ by simp [finalConfig_eq_zero_of_not_mem_Icc hx]]
  rcases finalConfig_holes n ω with heq | ⟨h, hh, heq⟩
  · have hno : ¬ ∃ v ∈ Set.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)),
        finalConfig n ω v = 0 := by
      rintro ⟨v, hv, hv0⟩
      rw [heq, Set.indicator_of_mem (by simpa [limitShape_def] using hv)] at hv0; omega
    rw [holeVertex_def]; split_ifs
    rw [hw0, sub_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x ∈ limitShape n ω := by
      simpa [limitShape_def, Finset.mem_Icc, Set.mem_Icc] using hx
    rw [heq, Set.indicator_of_mem hx', Nat.cast_one, mul_one]
  · rw [holeVertex_finalConfig_eq hh (by rw [heq]; simp [hh])]
    have hhfin : h ∈ Finset.Icc (leftBoundary (finalConfig n ω))
        (rightBoundary (finalConfig n ω)) := by
      simpa [limitShape_def, Finset.mem_Icc, Set.mem_Icc] using hh
    have hcongr : ∀ x ∈ Finset.Icc (leftBoundary (finalConfig n ω))
        (rightBoundary (finalConfig n ω)),
        w x * (finalConfig n ω x : ℝ) = w x - (if x = h then w h else 0) := fun x hx ↦ by
      have hx' : x ∈ limitShape n ω := by
        simpa [limitShape_def, Finset.mem_Icc, Set.mem_Icc] using hx
      rw [heq]; by_cases hxh : x = h <;> simp [hx', hh, hxh]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [hhfin, ↓reduceIte]

private lemma sum_Icc_int_cast (l r : ℤ) (hlr : l ≤ r) :
    ∑ x ∈ Finset.Icc l r, (x : ℝ) = ((l + r : ℝ) * (r - l + 1 : ℝ)) / 2 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hlr)
  have hr : r = l + m := by omega
  subst hr; clear hlr hm
  induction m with
  | zero => simp
  | succ m ih =>
      have hIcc : Finset.Icc l (l + ((m + 1 : ℕ) : ℤ)) =
          insert (l + (m + 1 : ℕ)) (Finset.Icc l (l + m)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih]; push_cast; ring

private lemma sum_Icc_zero_nat_sq (m : ℕ) :
    ∑ x ∈ Finset.Icc (0 : ℤ) m, (x : ℝ) ^ 2 = ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) m) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega),
        h2, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih]; push_cast; ring

private lemma sum_Icc_neg_nat_zero_sq (m : ℕ) :
    ∑ x ∈ Finset.Icc (-(m : ℤ)) 0, (x : ℝ) ^ 2 = ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) 0 =
          insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) 0) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega),
        h2, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ih]; push_cast; ring

/-- Exact identity for `centerOfMass (finalConfig n ω)` in terms of `leftBoundary`,
`rightBoundary`, and `holeVertex`. -/
theorem centerOfMass_finalConfig_eq {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    centerOfMass (finalConfig n ω) =
      -(holeVertex (finalConfig n ω) : ℝ) +
        ((leftBoundary (finalConfig n ω) + rightBoundary (finalConfig n ω) : ℝ) *
          (rightBoundary (finalConfig n ω) - leftBoundary (finalConfig n ω) + 1 : ℝ)) / 2 := by
  rw [centerOfMass_finalConfig_eq_sum,
    sum_mul_finalConfig_eq_sub_holeVertex hn hfin (fun x ↦ (x : ℝ)) (by simp),
    sum_Icc_int_cast _ _ (leftBoundary_le_rightBoundary_finalConfig hn hfin)]
  ring

/-- Exact identity for `sqCenterOfMass (finalConfig n ω)` in terms of `leftBoundary`,
`rightBoundary`, and `holeVertex`. -/
theorem sqCenterOfMass_finalConfig_eq {n : ℕ} (hn : 1 ≤ n) {ω : StackSpace}
    (hfin : stabTime n ω < ⊤) :
    sqCenterOfMass (finalConfig n ω) =
      (∑ i ∈ Finset.Icc 1 (rightBoundary (finalConfig n ω)).toNat, (i : ℝ) ^ 2) +
        (∑ i ∈ Finset.Icc 1 (leftBoundary (finalConfig n ω)).natAbs, (i : ℝ) ^ 2) -
        (holeVertex (finalConfig n ω) : ℝ) ^ 2 := by
  rw [sqCenterOfMass_finalConfig_eq_sum,
    sum_mul_finalConfig_eq_sub_holeVertex hn hfin (fun x ↦ (x : ℝ) ^ 2) (by simp)]
  have hl := leftBoundary_finalConfig_nonpos hn hfin
  have hr := rightBoundary_finalConfig_nonneg hn hfin
  have hu : Finset.Icc (leftBoundary (finalConfig n ω)) (rightBoundary (finalConfig n ω)) =
      Finset.Icc (leftBoundary (finalConfig n ω)) 0 ∪
        Finset.Icc 0 (rightBoundary (finalConfig n ω)) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hi : Finset.Icc (leftBoundary (finalConfig n ω)) 0 ∩
      Finset.Icc 0 (rightBoundary (finalConfig n ω)) = {0} := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_inter, Finset.mem_singleton]; omega
  have hsplit := Finset.sum_union_inter (s₁ := Finset.Icc (leftBoundary (finalConfig n ω)) 0)
    (s₂ := Finset.Icc 0 (rightBoundary (finalConfig n ω))) (f := fun x : ℤ ↦ (x : ℝ) ^ 2)
  rw [← hu, hi, Finset.sum_singleton, show ((0 : ℤ) : ℝ) ^ 2 = 0 by norm_num, add_zero] at hsplit
  rw [hsplit]
  have hreq : rightBoundary (finalConfig n ω) = (rightBoundary (finalConfig n ω)).toNat :=
    (Int.toNat_of_nonneg hr).symm
  have hleq : leftBoundary (finalConfig n ω) = -((leftBoundary (finalConfig n ω)).natAbs : ℤ) := by
    omega
  conv_lhs => rw [hreq, hleq, sum_Icc_zero_nat_sq, sum_Icc_neg_nat_zero_sq]
  ring

end Papers.arxiv_2605_10361

end

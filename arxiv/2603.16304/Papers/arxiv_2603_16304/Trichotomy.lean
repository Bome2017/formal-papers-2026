module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Subsegment

/-!
# Shifted Prefix-Sum Invariant, Exact Stabilization Trichotomy, and Absorbing Holes

Formalizes the deterministic pathwise structure of stabilizing one extra particle on a full or
single-vacancy configuration under the uniform toppling rule on a finite integer interval
`[[a, b]]`, proved under standard Lean axioms:

1. **Shifted prefix-sum `{0, 1}`-invariant**: along every legal toppling sequence starting from
   `𝟙_{[[a, b]]} + δ_k`, the shifted prefix sum
   `Q(j) = n_L + ∑_{v ≤ j} (η v - 1)` remains `{0, 1}`-valued for all `j ∈ [[a - 1, b]]`.
2. **Exact stabilization trichotomy**: upon stabilization of `𝟙_{[[a, b]]} + δ_k`, the outcome
   `(n_L, n_R, η')` satisfies exactly one of three mutually exclusive cases:
   `(1, 0, 𝟙)`, `(0, 1, 𝟙)`, or `(1, 1, 𝟙 - δ_j)` for a unique site `j ∈ [[a, b]]`.
3. **Vacant-plus-particle stabilization and absorbing-hole property**: stabilizing
   `𝟙_{[[a, b]]} - δ_j + δ_i` reduces completely to stabilizing the sub-segment `[[a, j - 1]]`
   (when `i < j`) or `[[j + 1, b]]` (when `j < i`), and no site on the opposite side of `j` ever
   topples or becomes vacant.
4. **Closure of recurrent configurations**: stabilizing `η + δ_i` for any full or single-vacancy
   configuration `η` produces a full or single-vacancy configuration.

## Main declarations

* `shiftedPrefixSum`, `shiftedPrefixSum_toppleOne`, `shiftedPrefixSum_runFrom_full_add_delta_mem`:
  shifted prefix sum and its `{0, 1}`-invariance along legal topplings.
* `stabilize_full_add_delta_trichotomy`: exact pathwise trichotomy for stabilizing
  `fullConfig a b + deltaConfig a b k.1`.
* `isStable_subsegment_of_isStable`: pathwise stability transfer to sub-segments via least action.
* `stabilizeState_vacant_add_delta_eq`, `stabilizeConfig_vacant_add_delta_lt`,
  `stabilizeConfig_vacant_add_delta_gt`: exact sub-segment reduction and absorbing-hole properties
  for `fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1`.
* `stabilizeConfig_mem_recurrent`: closure of the family of full and single-vacancy configurations.

## Source correspondence

* `paper.tex`:
  * Sandpile Gambler's Ruin trichotomy and exit counts in `sec:gambler` and `sec:conc-on-full`.
  * Single-hole stabilization and absorbing-hole property in `sec:holes` and `sec:vacant`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2603_16304

/-! ### 1. Shifted Prefix-Sum `{0, 1}`-Invariant and Trichotomy for `fullConfig + δ_k` -/

section PrefixSumAndTrichotomy

/-- Shifted prefix sum `Q(j) = n_L + ∑_{v ≤ j} (η v - 1)` associated with a configuration `η`
and odometer `u` on `[[a, b]]`. -/
@[expose] def shiftedPrefixSum {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (η : Config a b)
    (u : Odom a b) (j : ℤ) : ℤ :=
  (leftExits hab ω u : ℤ) +
    ∑ v ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun v ↦ v.1 ≤ j), (η v - 1)

/-- Definitional expansion of `shiftedPrefixSum`. -/
theorem shiftedPrefixSum_def {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (η : Config a b)
    (u : Odom a b) (j : ℤ) :
    shiftedPrefixSum hab ω η u j =
      (leftExits hab ω u : ℤ) +
        ∑ v ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun v ↦ v.1 ≤ j), (η v - 1) :=
  rfl

/-- At `j = a - 1`, `shiftedPrefixSum` equals the left boundary exit count. -/
@[simp] theorem shiftedPrefixSum_pred_a {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (η : Config a b) (u : Odom a b) :
    shiftedPrefixSum hab ω η u (a - 1) = (leftExits hab ω u : ℤ) := by
  rw [shiftedPrefixSum_def]
  have hempty :
      (Finset.univ : Finset (IntervalSite a b)).filter (fun v ↦ v.1 ≤ a - 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    have hv := (Finset.mem_Icc.mp v.2).1
    omega
  rw [hempty, Finset.sum_empty, add_zero]

/-- At `j = b`, `shiftedPrefixSum` sums over all sites of `[[a, b]]`. -/
theorem shiftedPrefixSum_b {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (η : Config a b) (u : Odom a b) :
    shiftedPrefixSum hab ω η u b =
      (leftExits hab ω u : ℤ) + ∑ v : IntervalSite a b, (η v - 1) := by
  rw [shiftedPrefixSum_def]
  have hall :
      (Finset.univ : Finset (IntervalSite a b)).filter (fun v ↦ v.1 ≤ b) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro v _
    exact (Finset.mem_Icc.mp v.2).2
  rw [hall]

/-- Consecutive difference of `shiftedPrefixSum` across a site `v ∈ [[a, b]]` is `η v - 1`. -/
theorem shiftedPrefixSum_sub_pred {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (η : Config a b) (u : Odom a b) (v : IntervalSite a b) :
    shiftedPrefixSum hab ω η u v.1 - shiftedPrefixSum hab ω η u (v.1 - 1) = η v - 1 := by
  rw [shiftedPrefixSum_def, shiftedPrefixSum_def]
  have hnotmem :
      v ∉ (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ v.1 - 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hset :
      (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ v.1) =
        insert v ((Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ v.1 - 1)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hw
      by_cases hwv : w.1 = v.1
      · exact Or.inl (Subtype.ext hwv)
      · exact Or.inr (by omega)
    · rintro (rfl | hw)
      · exact le_rfl
      · omega
  rw [hset, Finset.sum_insert hnotmem]
  ring

private theorem sum_filter_le_deltaConfig (a b i j : ℤ) :
    ∑ w ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ j),
        deltaConfig a b i w =
      if a ≤ i ∧ i ≤ b ∧ i ≤ j then 1 else 0 := by
  split_ifs with hi
  · let w₀ : IntervalSite a b := ⟨i, Finset.mem_Icc.mpr ⟨hi.1, hi.2.1⟩⟩
    rw [Finset.sum_eq_single w₀]
    · simp [w₀]
    · intro w _ hw
      have hne : w.1 ≠ i := fun h ↦ hw (Subtype.ext h)
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w₀]
      exact hi.2.2
  · refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw_le : w.1 ≤ j := (Finset.mem_filter.mp hw).2
    have hw_icc := Finset.mem_Icc.mp w.2
    have hne : w.1 ≠ i := fun h ↦ hi ⟨h ▸ hw_icc.1, h ▸ hw_icc.2, h ▸ hw_le⟩
    simp [hne]

/-- Exact one-step increment of `shiftedPrefixSum` under toppling a site `v ∈ [[a, b]]`. -/
theorem shiftedPrefixSum_toppleOne {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (η : Config a b)
    (u : Odom a b) (v : IntervalSite a b) {j : ℤ} (hj1 : a - 1 ≤ j) (hj2 : j ≤ b) :
    shiftedPrefixSum hab ω (toppleOne a b ω (η, u) v).1 (toppleOne a b ω (η, u) v).2 j =
      shiftedPrefixSum hab ω η u j +
        (if j = v.1 - 1 then ((ω (v, u v)).deltaL : ℤ) else 0) -
        (if j = v.1 then ((ω (v, u v)).deltaR : ℤ) else 0) := by
  have hv := Finset.mem_Icc.mp v.2
  rw [shiftedPrefixSum_def, shiftedPrefixSum_def, toppleOne_fst, toppleOne_snd,
    leftExits_add_single hab]
  have hsum_split :
      ∑ w ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ j),
          ((η + (ω (v, u v)).vec a b v) w - 1) =
        ∑ w ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ j), (η w - 1) +
        ∑ w ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ j),
          (ω (v, u v)).vec a b v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  rw [hsum_split, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
  suffices hinc :
      (if v.1 = a then ((ω (v, u v)).deltaL : ℤ) else 0) +
        ∑ w ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun w ↦ w.1 ≤ j),
          (ω (v, u v)).vec a b v w =
      (if j = v.1 - 1 then ((ω (v, u v)).deltaL : ℤ) else 0) -
        (if j = v.1 then ((ω (v, u v)).deltaR : ℤ) else 0) by
    linarith
  cases ω (v, u v) <;>
    simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
      TopplingDir.deltaL_left, TopplingDir.deltaL_right, TopplingDir.deltaL_both,
      TopplingDir.deltaR_left, TopplingDir.deltaR_right, TopplingDir.deltaR_both,
      Pi.sub_apply, Pi.add_apply, two_nsmul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_filter_le_deltaConfig, Nat.cast_one, Nat.cast_zero] <;>
    split_ifs <;> omega

/-- One-step `{0, 1}`-invariance of `shiftedPrefixSum` under toppling an unstable site `v`. -/
theorem shiftedPrefixSum_toppleOne_mem_zero_one {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (η : Config a b) (u : Odom a b) {v : IntervalSite a b} (hv : IsUnstableAt η v)
    (hinv : ∀ j : ℤ, a - 1 ≤ j → j ≤ b →
      shiftedPrefixSum hab ω η u j = 0 ∨ shiftedPrefixSum hab ω η u j = 1)
    {j : ℤ} (hj1 : a - 1 ≤ j) (hj2 : j ≤ b) :
    shiftedPrefixSum hab ω (toppleOne a b ω (η, u) v).1 (toppleOne a b ω (η, u) v).2 j = 0 ∨
      shiftedPrefixSum hab ω (toppleOne a b ω (η, u) v).1 (toppleOne a b ω (η, u) v).2 j = 1 := by
  have hv_icc := Finset.mem_Icc.mp v.2
  have hv2 : 2 ≤ η v := (isUnstableAt_def η v).mp hv
  have hdiff := shiftedPrefixSum_sub_pred hab ω η u v
  have hqv := hinv v.1 (by omega) hv_icc.2
  have hqpred := hinv (v.1 - 1) (by omega) (by omega)
  have hqpred0 : shiftedPrefixSum hab ω η u (v.1 - 1) = 0 := by omega
  have hqv1 : shiftedPrefixSum hab ω η u v.1 = 1 := by omega
  have hqj := hinv j hj1 hj2
  have hL : (ω (v, u v)).deltaL ≤ 1 := TopplingDir.deltaL_le_one _
  have hR : (ω (v, u v)).deltaR ≤ 1 := TopplingDir.deltaR_le_one _
  rw [shiftedPrefixSum_toppleOne hab ω η u v hj1 hj2]
  by_cases h1 : j = v.1 - 1
  · simp only [h1, ↓reduceIte, hqpred0]
    omega
  · by_cases h2 : j = v.1
    · simp only [h2, ↓reduceIte, hqv1]
      omega
    · simp only [h1, h2, ↓reduceIte]
      omega

/-- Exact initial value of `shiftedPrefixSum` at `(fullConfig a b + deltaConfig a b k.1, 0)`. -/
theorem shiftedPrefixSum_full_add_delta {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (k : IntervalSite a b) (j : ℤ) :
    shiftedPrefixSum hab ω (fullConfig a b + deltaConfig a b k.1) 0 j =
      if k.1 ≤ j then 1 else 0 := by
  rw [shiftedPrefixSum_def, leftExits_zero, Nat.cast_zero, zero_add]
  have hterm :
      ∑ v ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun v ↦ v.1 ≤ j),
          ((fullConfig a b + deltaConfig a b k.1) v - 1) =
        ∑ v ∈ (Finset.univ : Finset (IntervalSite a b)).filter (fun v ↦ v.1 ≤ j),
          deltaConfig a b k.1 v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Pi.add_apply, fullConfig_apply]
    ring
  rw [hterm, sum_filter_le_deltaConfig]
  have hk := Finset.mem_Icc.mp k.2
  simp [hk.1, hk.2]

/-- Initial `{0, 1}`-membership of `shiftedPrefixSum` for `fullConfig a b + deltaConfig a b k.1`. -/
theorem shiftedPrefixSum_full_add_delta_mem {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (k : IntervalSite a b) (j : ℤ) :
    shiftedPrefixSum hab ω (fullConfig a b + deltaConfig a b k.1) 0 j = 0 ∨
      shiftedPrefixSum hab ω (fullConfig a b + deltaConfig a b k.1) 0 j = 1 := by
  rw [shiftedPrefixSum_full_add_delta hab ω k j]
  split_ifs <;> simp

/-- Along any legal toppling word from `(fullConfig a b + deltaConfig a b k.1, 0)`,
`shiftedPrefixSum` stays `{0, 1}`-valued on `[[a - 1, b]]`. -/
theorem shiftedPrefixSum_runFrom_full_add_delta_mem {a b : ℤ} (hab : a ≤ b)
    (ω : StackSpace a b) (k : IntervalSite a b) {α : List (IntervalSite a b)}
    (hα : IsLegalFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α)
    {j : ℤ} (hj1 : a - 1 ≤ j) (hj2 : j ≤ b) :
    shiftedPrefixSum hab ω
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).1
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).2 j = 0 ∨
      shiftedPrefixSum hab ω
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).1
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).2 j = 1 := by
  suffices hgen :
      ∀ (st : Config a b × Odom a b) (β : List (IntervalSite a b)),
        IsLegalFrom a b ω st β →
        (∀ x : ℤ, a - 1 ≤ x → x ≤ b →
          shiftedPrefixSum hab ω st.1 st.2 x = 0 ∨ shiftedPrefixSum hab ω st.1 st.2 x = 1) →
        ∀ x : ℤ, a - 1 ≤ x → x ≤ b →
          shiftedPrefixSum hab ω (runFrom a b ω st β).1 (runFrom a b ω st β).2 x = 0 ∨
            shiftedPrefixSum hab ω (runFrom a b ω st β).1 (runFrom a b ω st β).2 x = 1 by
    exact hgen (fullConfig a b + deltaConfig a b k.1, 0) α hα
      (fun x _ _ ↦ shiftedPrefixSum_full_add_delta_mem hab ω k x) j hj1 hj2
  intro st β
  induction β generalizing st with
  | nil =>
    intro _ hinv x hx1 hx2
    simpa [runFrom_nil] using hinv x hx1 hx2
  | cons v β ih =>
    intro hleg hinv x hx1 hx2
    rcases (isLegalFrom_cons a b ω st v β).mp hleg with ⟨hv, hβ⟩
    rw [runFrom_cons]
    refine ih (toppleOne a b ω st v) hβ (fun y hy1 hy2 ↦ ?_) x hx1 hx2
    exact shiftedPrefixSum_toppleOne_mem_zero_one hab ω st.1 st.2 hv hinv hy1 hy2

/-- Global mass balance at `j = b`: `Q(b) = 1 - n_R` along any word from `fullConfig + δ_k`. -/
theorem shiftedPrefixSum_runFrom_full_add_delta_b {a b : ℤ} (hab : a ≤ b)
    (ω : StackSpace a b) (k : IntervalSite a b) (α : List (IntervalSite a b)) :
    shiftedPrefixSum hab ω
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).1
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).2 b =
      1 - (rightExits hab ω
        (runFrom a b ω (fullConfig a b + deltaConfig a b k.1, 0) α).2 : ℤ) := by
  rw [shiftedPrefixSum_b, Finset.sum_sub_distrib]
  have hmass := sum_runFrom_add_exits hab ω (fullConfig a b + deltaConfig a b k.1) α
  have hinit :
      ∑ w : IntervalSite a b, (fullConfig a b + deltaConfig a b k.1) w =
        (∑ _w : IntervalSite a b, (1 : ℤ)) + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, fullConfig_apply,
      TopplingDir.sum_deltaConfig, k.2, ↓reduceIte]
  linarith

/-- The full configuration differs from every single-vacancy configuration. -/
theorem fullConfig_ne_fullConfig_sub_delta {a b : ℤ} (j : IntervalSite a b) :
    fullConfig a b ≠ fullConfig a b - deltaConfig a b j.1 := by
  intro h
  have hj := congrFun h j
  simp only [fullConfig_apply, Pi.sub_apply, deltaConfig_apply, ↓reduceIte] at hj
  omega

/-- Single-vacancy configurations `fullConfig a b - deltaConfig a b j.1` determine `j` uniquely. -/
theorem fullConfig_sub_delta_inj {a b : ℤ} {j₁ j₂ : IntervalSite a b}
    (h : fullConfig a b - deltaConfig a b j₁.1 = fullConfig a b - deltaConfig a b j₂.1) :
    j₁ = j₂ := by
  have hj := congrFun h j₁
  simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply, ↓reduceIte] at hj
  split_ifs at hj with heq
  · exact Subtype.ext heq
  · omega

/-- **Exact Stabilization Trichotomy**: stabilizing `fullConfig a b + deltaConfig a b k.1` on
`[[a, b]]` yields exactly one of three outcomes: `(n_L, n_R, η') = (1, 0, 𝟙)`, `(0, 1, 𝟙)`, or
`(1, 1, 𝟙 - δ_j)` for a unique site `j ∈ [[a, b]]`. -/
theorem stabilize_full_add_delta_trichotomy {a b : ℤ} (hab : a ≤ b) (k : IntervalSite a b)
    (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω)) :
    let η' := stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω
    let u' := stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω
    let nL := leftExits hab ω u'
    let nR := rightExits hab ω u'
    (nL = 1 ∧ nR = 0 ∧ η' = fullConfig a b) ∨
    (nL = 0 ∧ nR = 1 ∧ η' = fullConfig a b) ∨
    (nL = 1 ∧ nR = 1 ∧ ∃! j : IntervalSite a b, η' = fullConfig a b - deltaConfig a b j.1) := by
  dsimp only
  set η₀ := fullConfig a b + deltaConfig a b k.1
  set η' := stabilizeConfig a b η₀ ω
  set u' := stabilizeOdom a b η₀ ω
  have hst_stab : IsStable (stabilizeState a b η₀ ω).1 := by
    rwa [← stabilizeConfig_def]
  obtain ⟨N, _, hdet⟩ := exists_detRun_eq_stabilizeState_of_isStable hst_stab
  obtain ⟨α, hlegα, heqα⟩ := exists_isLegalFrom_detRun a b ω η₀ N
  have hrun_st : runFrom a b ω (η₀, 0) α = stabilizeState a b η₀ ω := heqα.symm.trans hdet
  have hrun1 : (runFrom a b ω (η₀, 0) α).1 = η' := by
    rw [hrun_st, ← stabilizeConfig_def]
  have hrun2 : (runFrom a b ω (η₀, 0) α).2 = u' := by
    rw [hrun_st, ← stabilizeOdom_def]
  have hQ01 : ∀ j : ℤ, a - 1 ≤ j → j ≤ b →
      shiftedPrefixSum hab ω η' u' j = 0 ∨ shiftedPrefixSum hab ω η' u' j = 1 := by
    intro j hj1 hj2
    have h := shiftedPrefixSum_runFrom_full_add_delta_mem hab ω k hlegα hj1 hj2
    rwa [hrun1, hrun2] at h
  have hQa : shiftedPrefixSum hab ω η' u' (a - 1) = (leftExits hab ω u' : ℤ) :=
    shiftedPrefixSum_pred_a hab ω η' u'
  have hQb : shiftedPrefixSum hab ω η' u' b = 1 - (rightExits hab ω u' : ℤ) := by
    have h := shiftedPrefixSum_runFrom_full_add_delta_b hab ω k α
    rwa [hrun1, hrun2] at h
  have hanti : ∀ i j : ℤ, a - 1 ≤ i → i ≤ j → j ≤ b →
      shiftedPrefixSum hab ω η' u' j ≤ shiftedPrefixSum hab ω η' u' i := by
    intro i j hi hij hj
    suffices hnat : ∀ (n : ℕ) (x : ℤ), a - 1 ≤ x → x + n ≤ b →
        shiftedPrefixSum hab ω η' u' (x + n) ≤ shiftedPrefixSum hab ω η' u' x by
      have hcast : i + ((j - i).toNat : ℤ) = j := by omega
      have := hnat (j - i).toNat i hi (by omega)
      rwa [hcast] at this
    intro n
    induction n with
    | zero => intro x _ _; simp
    | succ n ih =>
      intro x hx hxb
      have hv_mem : x + n + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let v : IntervalSite a b := ⟨x + n + 1, hv_mem⟩
      have hdiff := shiftedPrefixSum_sub_pred hab ω η' u' v
      have hv_le : η' v ≤ 1 := (isStable_def η').mp hstab v
      have hstep : shiftedPrefixSum hab ω η' u' (x + (n + 1 : ℕ)) ≤
          shiftedPrefixSum hab ω η' u' (x + n) := by
        have h1 : (v.1 : ℤ) = x + (n + 1 : ℕ) := by dsimp [v]; ring
        have h2 : v.1 - 1 = x + n := by dsimp [v]; ring
        rw [h2, h1] at hdiff
        omega
      exact hstep.trans (ih x hx (by omega))
  have hQa01 := hQ01 (a - 1) le_rfl (by omega)
  have hQb01 := hQ01 b (by omega) le_rfl
  rcases hQa01 with hQa0 | hQa1 <;> rcases hQb01 with hQb0 | hQb1
  · right; left
    refine ⟨by omega, by omega, ?_⟩
    funext v
    have hv := Finset.mem_Icc.mp v.2
    have hqv : shiftedPrefixSum hab ω η' u' v.1 = 0 := by
      have h1 := hanti (a - 1) v.1 le_rfl (by omega) hv.2
      have h2 := hanti v.1 b (by omega) hv.2 le_rfl
      omega
    have hqpred : shiftedPrefixSum hab ω η' u' (v.1 - 1) = 0 := by
      have h1 := hanti (a - 1) (v.1 - 1) le_rfl (by omega) (by omega)
      have h2 := hanti (v.1 - 1) b (by omega) (by omega) le_rfl
      omega
    have hdiff := shiftedPrefixSum_sub_pred hab ω η' u' v
    rw [fullConfig_apply]
    omega
  · exfalso
    have h := hanti (a - 1) b le_rfl (by omega) le_rfl
    omega
  · right; right
    refine ⟨by omega, by omega, ?_⟩
    let S : Finset (IntervalSite a b) :=
      Finset.univ.filter (fun v ↦ shiftedPrefixSum hab ω η' u' v.1 = 0)
    have hS_ne : S.Nonempty := by
      refine ⟨rightSite hab, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rightSite_val]
      exact hQb0
    let j₀ : IntervalSite a b := S.min' hS_ne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS_ne
    have hj₀_val : shiftedPrefixSum hab ω η' u' j₀.1 = 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hlt_one : ∀ y : ℤ, a - 1 ≤ y → y < j₀.1 → shiftedPrefixSum hab ω η' u' y = 1 := by
      intro y hy1 hy2
      by_cases hya : y = a - 1
      · rwa [hya]
      · have hj₀_icc := Finset.mem_Icc.mp j₀.2
        let w : IntervalSite a b := ⟨y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hw_not : w ∉ S := by
          intro hwS
          have hle : j₀ ≤ w := Finset.min'_le S w hwS
          have hle' : j₀.1 ≤ y := hle
          omega
        have hw_ne0 : shiftedPrefixSum hab ω η' u' y ≠ 0 := by
          intro h0
          apply hw_not
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, w]
          exact h0
        rcases hQ01 y hy1 (by omega) with h0 | h1
        · exact absurd h0 hw_ne0
        · exact h1
    have hge_zero : ∀ y : ℤ, j₀.1 ≤ y → y ≤ b → shiftedPrefixSum hab ω η' u' y = 0 := by
      intro y hy1 hy2
      have hj₀_icc := Finset.mem_Icc.mp j₀.2
      have hle := hanti j₀.1 y (by omega) hy1 hy2
      rcases hQ01 y (by omega) hy2 with h0 | h1
      · exact h0
      · omega
    have hη'_eq : η' = fullConfig a b - deltaConfig a b j₀.1 := by
      funext v
      have hv := Finset.mem_Icc.mp v.2
      have hdiff := shiftedPrefixSum_sub_pred hab ω η' u' v
      simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply]
      rcases lt_trichotomy v.1 j₀.1 with hlt | heq | hgt
      · have h1 := hlt_one v.1 (by omega) hlt
        have h2 := hlt_one (v.1 - 1) (by omega) (by omega)
        have hne : v.1 ≠ j₀.1 := ne_of_lt hlt
        simp only [hne, ↓reduceIte]
        omega
      · have h1 := hge_zero v.1 (by omega) hv.2
        have h2 := hlt_one (v.1 - 1) (by omega) (by omega)
        simp only [heq, ↓reduceIte]
        omega
      · have h1 := hge_zero v.1 (by omega) hv.2
        have h2 := hge_zero (v.1 - 1) (by omega) (by omega)
        have hne : v.1 ≠ j₀.1 := ne_of_gt hgt
        simp only [hne, ↓reduceIte]
        omega
    exact ⟨j₀, hη'_eq, fun j hj ↦ fullConfig_sub_delta_inj (hj.symm.trans hη'_eq)⟩
  · left
    refine ⟨by omega, by omega, ?_⟩
    funext v
    have hv := Finset.mem_Icc.mp v.2
    have hqv : shiftedPrefixSum hab ω η' u' v.1 = 1 := by
      have h1 := hanti (a - 1) v.1 le_rfl (by omega) hv.2
      have h2 := hanti v.1 b (by omega) hv.2 le_rfl
      omega
    have hqpred : shiftedPrefixSum hab ω η' u' (v.1 - 1) = 1 := by
      have h1 := hanti (a - 1) (v.1 - 1) le_rfl (by omega) (by omega)
      have h2 := hanti (v.1 - 1) b (by omega) (by omega) le_rfl
      omega
    have hdiff := shiftedPrefixSum_sub_pred hab ω η' u' v
    rw [fullConfig_apply]
    omega

/-- At most one particle exits the left boundary when stabilizing `fullConfig + δ_k`. -/
theorem leftExits_le_one_of_full_add_delta {a b : ℤ} (hab : a ≤ b) (k : IntervalSite a b)
    (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω)) :
    leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) ≤ 1 := by
  rcases stabilize_full_add_delta_trichotomy hab k ω hstab with
    ⟨hL, _, _⟩ | ⟨hL, _, _⟩ | ⟨hL, _, _⟩ <;> omega

/-- At most one particle exits the right boundary when stabilizing `fullConfig + δ_k`. -/
theorem rightExits_le_one_of_full_add_delta {a b : ℤ} (hab : a ≤ b) (k : IntervalSite a b)
    (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω)) :
    rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) ≤ 1 := by
  rcases stabilize_full_add_delta_trichotomy hab k ω hstab with
    ⟨_, hR, _⟩ | ⟨_, hR, _⟩ | ⟨_, hR, _⟩ <;> omega

/-- Stabilizing `fullConfig + δ_k` returns `fullConfig` iff exactly one boundary emits one
particle. -/
theorem stabilizeConfig_full_add_delta_eq_full_iff {a b : ℤ} (hab : a ≤ b) (k : IntervalSite a b)
    (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω)) :
    stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω = fullConfig a b ↔
      (leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 1 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 0) ∨
      (leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 0 ∧
        rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 1) := by
  rcases stabilize_full_add_delta_trichotomy hab k ω hstab with
    ⟨hL, hR, hη⟩ | ⟨hL, hR, hη⟩ | ⟨hL, hR, j, hη, _⟩
  · simp [hL, hR, hη]
  · simp [hL, hR, hη]
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη) (fullConfig_ne_fullConfig_sub_delta j)
    · intro hex
      omega

/-- Stabilizing `fullConfig + δ_k` creates a single vacancy iff both boundaries emit one
particle. -/
theorem stabilizeConfig_full_add_delta_eq_vacant_iff {a b : ℤ} (hab : a ≤ b) (k : IntervalSite a b)
    (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω)) :
    (∃ j : IntervalSite a b,
        stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω =
          fullConfig a b - deltaConfig a b j.1) ↔
      leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 1 ∧
      rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 1 := by
  rcases stabilize_full_add_delta_trichotomy hab k ω hstab with
    ⟨hL, hR, hη⟩ | ⟨hL, hR, hη⟩ | ⟨hL, hR, j, hη, _⟩
  · constructor
    · rintro ⟨j, hj⟩
      exact absurd (hη.symm.trans hj) (fullConfig_ne_fullConfig_sub_delta j)
    · intro hex; omega
  · constructor
    · rintro ⟨j, hj⟩
      exact absurd (hη.symm.trans hj) (fullConfig_ne_fullConfig_sub_delta j)
    · intro hex; omega
  · exact ⟨fun _ ↦ ⟨hL, hR⟩, fun _ ↦ ⟨j, hη⟩⟩

/-- If stabilizing `fullConfig + δ_k` leaves a vacancy at `j`, then both boundaries emit `1`. -/
theorem exits_eq_one_one_of_stabilizeConfig_eq_vacant {a b : ℤ} (hab : a ≤ b)
    (k j : IntervalSite a b) (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω))
    (hvac : stabilizeConfig a b (fullConfig a b + deltaConfig a b k.1) ω =
      fullConfig a b - deltaConfig a b j.1) :
    leftExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 1 ∧
    rightExits hab ω (stabilizeOdom a b (fullConfig a b + deltaConfig a b k.1) ω) = 1 :=
  (stabilizeConfig_full_add_delta_eq_vacant_iff hab k ω hstab).mp ⟨j, hvac⟩

end PrefixSumAndTrichotomy

/-! ### 2. Stabilization of `fullConfig - δ_j + δ_i` and Absorbing-Hole Property -/

section VacantPlusParticle

/-- If `i < j` in `[[a, b]]`, then `a ≤ j - 1`. -/
theorem le_pred_of_lt_site {a b : ℤ} {i j : IntervalSite a b} (hij : i.1 < j.1) :
    a ≤ j.1 - 1 := by
  have := (Finset.mem_Icc.mp i.2).1
  omega

/-- For any `j ∈ [[a, b]]`, `j - 1 ≤ b`. -/
theorem pred_le_of_site {a b : ℤ} (j : IntervalSite a b) : j.1 - 1 ≤ b := by
  have := (Finset.mem_Icc.mp j.2).2
  omega

/-- For any `j ∈ [[a, b]]`, `a ≤ j + 1`. -/
theorem le_succ_of_site {a b : ℤ} (j : IntervalSite a b) : a ≤ j.1 + 1 := by
  have := (Finset.mem_Icc.mp j.2).1
  omega

/-- If `j < i` in `[[a, b]]`, then `j + 1 ≤ b`. -/
theorem succ_le_of_lt_site {a b : ℤ} {j i : IntervalSite a b} (hji : j.1 < i.1) :
    j.1 + 1 ≤ b := by
  have := (Finset.mem_Icc.mp i.2).2
  omega

private theorem sum_count_eq_length_site {a b : ℤ} (l : List (IntervalSite a b)) :
    ∑ x : IntervalSite a b, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.length_cons, ih]

/-- Pathwise stability transfer to any sub-segment `[[a', b']] ⊆ [[a, b]]`: if `η₀` stabilizes on
`[[a, b]]` under `ω`, then `restrictConfig ha hb η₀` stabilizes on `[[a', b']]` under
`restrictStack ha hb ω`. -/
theorem isStable_subsegment_of_isStable {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (ha'b' : a' ≤ b') (ω : StackSpace a b) (η₀ : Config a b)
    (hstab : IsStable (stabilizeConfig a b η₀ ω)) :
    IsStable (stabilizeConfig a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)) := by
  have hst : IsStable (stabilizeState a b η₀ ω).1 := by
    rwa [← stabilizeConfig_def]
  obtain ⟨N, hN, _⟩ := exists_detRun_eq_stabilizeState_of_isStable hst
  obtain ⟨β, hlegβ, heqβ⟩ := exists_isLegalFrom_detRun a b ω η₀ N
  have hstabβ : IsStabilizingFrom a b ω (η₀, 0) β := ⟨hlegβ, heqβ ▸ hN⟩
  set ω' := restrictStack ha hb ω
  set η₀' := restrictConfig ha hb η₀
  have hdet_stab : IsStable (detRun a' b' ω' η₀' (β.length + 1)).1 := by
    by_contra hunst
    have hex_exact : ∀ k : ℕ, ¬ IsStable (detRun a' b' ω' η₀' k).1 →
        ∃ α' : List (IntervalSite a' b'),
          α'.length = k ∧ IsLegalFrom a' b' ω' (η₀', 0) α' ∧
            detRun a' b' ω' η₀' k = runFrom a' b' ω' (η₀', 0) α' := by
      intro k
      induction k with
      | zero => intro _; exact ⟨[], rfl, trivial, rfl⟩
      | succ k ih =>
        intro hk
        have hk' : ¬ IsStable (detRun a' b' ω' η₀' k).1 := fun hst_k ↦
          hk (detRun_eq_of_isStable_of_le a' b' ω' η₀' hst_k (Nat.le_succ k) ▸ hst_k)
        obtain ⟨α', hlenα', hlegα', heqα'⟩ := ih hk'
        rw [detRun_succ, heqα', detStep_def]
        have hU : (unstableSites (runFrom a' b' ω' (η₀', 0) α').1).Nonempty := by
          rw [← not_isStable_iff_unstableSites_nonempty, ← heqα']
          exact hk'
        simp only [hU, ↓reduceDIte]
        set v := (unstableSites (runFrom a' b' ω' (η₀', 0) α').1).min' hU
        have hv : IsUnstableAt (runFrom a' b' ω' (η₀', 0) α').1 v :=
          mem_unstableSites_iff.mp (Finset.min'_mem _ hU)
        refine ⟨α' ++ [v], by simp [hlenα'],
          (isLegalFrom_append a' b' ω' (η₀', 0) α' [v]).mpr ⟨hlegα', ⟨hv, trivial⟩⟩, ?_⟩
        rw [runFrom_append, runFrom_cons, runFrom_nil]
    obtain ⟨α', hlenα', hlegα', _⟩ := hex_exact (β.length + 1) hunst
    have hleg_emb : IsLegalFrom a b ω (η₀, 0) (α'.map (embedSite ha hb)) :=
      (runFrom_embedSite ha hb ha'b' ω η₀ α').2 hlegα'
    have hcount_le : ∀ x : IntervalSite a b, (α'.map (embedSite ha hb)).count x ≤ β.count x :=
      wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω (η₀, 0) hleg_emb hstabβ
    have hsum_le :
        ∑ x : IntervalSite a b, (α'.map (embedSite ha hb)).count x ≤
          ∑ x : IntervalSite a b, β.count x :=
      Finset.sum_le_sum fun x _ ↦ hcount_le x
    rw [sum_count_eq_length_site, sum_count_eq_length_site, List.length_map, hlenα'] at hsum_le
    omega
  exact isStable_stabilizeConfig_of_isStable hdet_stab

private theorem stabilizeState_eq_of_subsegment_stable {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (ha'b' : a' ≤ b') (ω : StackSpace a b) (η₀ : Config a b)
    (hsub : IsStable (stabilizeConfig a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)))
    (hη₁ : IsStable (subsegmentConfig ha hb ha'b' ω η₀
      (stabilizeConfig a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))
      (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)))) :
    stabilizeConfig a b η₀ ω =
      subsegmentConfig ha hb ha'b' ω η₀
        (stabilizeConfig a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))
        (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)) ∧
    stabilizeOdom a b η₀ ω =
      embedOdom (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)) := by
  set η₁ := subsegmentConfig ha hb ha'b' ω η₀
    (stabilizeConfig a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))
    (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))
  set u₁ := embedOdom (a := a) (b := b)
    (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))
  have hsub' :
      IsStable (stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)).1 := by
    rwa [← stabilizeConfig_def]
  have hrem_eq : stabilizeState a b η₁ (shiftStack u₁ ω) = (η₁, 0) :=
    stabilizeState_of_isStable hη₁ (shiftStack u₁ ω)
  have hrem : IsStable (stabilizeState a b η₁ (shiftStack u₁ ω)).1 := by
    rw [hrem_eq]
    exact hη₁
  have hfac := stabilizeState_eq_of_subsegment ha hb ha'b' ω η₀ hsub' hrem
  dsimp only at hfac
  rcases hfac with ⟨hcfg, hodom⟩
  refine ⟨?_, ?_⟩
  · rw [hcfg, stabilizeConfig_def]
    have h := congrArg Prod.fst hrem_eq
    simpa only [η₁, u₁, stabilizeConfig_def, stabilizeOdom_def] using h
  · rw [hodom, stabilizeOdom_def]
    have h := congrArg Prod.snd hrem_eq
    have h0 :
        (stabilizeState a b
          (subsegmentConfig ha hb ha'b' ω η₀
            (stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)).1
            (stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)).2)
          (shiftStack (embedOdom (a := a) (b := b)
            (stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)).2) ω)).2 =
          0 := by
      simpa only [η₁, u₁, stabilizeConfig_def, stabilizeOdom_def] using h
    rw [h0, add_zero]
    dsimp only [u₁]
    rw [stabilizeOdom_def]

/-- Dropping a particle onto the unique vacancy immediately yields `(fullConfig a b, 0)`. -/
theorem stabilizeState_vacant_add_delta_eq {a b : ℤ} (j : IntervalSite a b) (ω : StackSpace a b) :
    stabilizeState a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b j.1) ω =
      (fullConfig a b, 0) := by
  rw [sub_add_cancel]
  exact stabilizeState_of_isStable (isStable_fullConfig a b) ω

/-- Dropping a particle onto the unique vacancy stabilizes to `fullConfig a b`. -/
theorem stabilizeConfig_vacant_add_delta_eq {a b : ℤ} (j : IntervalSite a b) (ω : StackSpace a b) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b j.1) ω =
      fullConfig a b := by
  rw [stabilizeConfig_def, stabilizeState_vacant_add_delta_eq]

private theorem restrictConfig_vacant_add_delta_lt {a b : ℤ} (j i : IntervalSite a b) :
    restrictConfig (le_rfl : a ≤ a) (pred_le_of_site j)
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) =
      fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1 := by
  funext v
  have hv := (Finset.mem_Icc.mp v.2).2
  have hne : v.1 ≠ j.1 := by omega
  simp only [restrictConfig_apply, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
    deltaConfig_apply, embedSite_coe, hne, ↓reduceIte, sub_zero]
  rfl

private theorem subsegmentConfig_vacant_add_delta_lt_eval {a b : ℤ} {j i : IntervalSite a b}
    (hij : i.1 < j.1) (ω : StackSpace a b) (η' : Config a (j.1 - 1)) (u' : Odom a (j.1 - 1))
    (v : IntervalSite a b) :
    subsegmentConfig (le_rfl : a ≤ a) (pred_le_of_site j) (le_pred_of_lt_site hij) ω
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) η' u' v =
      if hv : v.1 < j.1 then
        η' ⟨v.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp v.2).1, by omega⟩⟩
      else if v.1 = j.1 then
        (rightExits (le_pred_of_lt_site hij)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω) u' : ℤ)
      else
        1 := by
  have hv_icc := Finset.mem_Icc.mp v.2
  rw [subsegmentConfig_apply]
  by_cases hlt : v.1 < j.1
  · have hmem : a ≤ v.1 ∧ v.1 ≤ j.1 - 1 := ⟨hv_icc.1, by omega⟩
    simp only [hlt, hmem, and_self, ↓reduceDIte]
  · have hnot : ¬ (a ≤ v.1 ∧ v.1 ≤ j.1 - 1) := by omega
    have hnea : v.1 ≠ a - 1 := by omega
    simp only [hlt, hnot, hnea, ↓reduceDIte, ↓reduceIte]
    by_cases hvj : v.1 = j.1
    · have hsucc : j.1 - 1 + 1 = j.1 := by omega
      have hji : j.1 ≠ i.1 := by omega
      simp only [hvj, hsucc, ↓reduceIte, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
        deltaConfig_apply, hji, sub_self, zero_add]
    · have hnsucc : v.1 ≠ j.1 - 1 + 1 := by omega
      have hvi : v.1 ≠ i.1 := by omega
      simp only [hvj, hnsucc, hvi, ↓reduceIte, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
        deltaConfig_apply, sub_zero, add_zero]

private theorem subsegmentConfig_vacant_add_delta_lt_trichotomy {a b : ℤ} {j i : IntervalSite a b}
    (hij : i.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    let ω' := restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω
    let η' := stabilizeConfig a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1) ω'
    let u' := stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1) ω'
    let η₁ := subsegmentConfig (le_rfl : a ≤ a) (pred_le_of_site j) (le_pred_of_lt_site hij) ω
      (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) η' u'
    let nL := leftExits (le_pred_of_lt_site hij) ω' u'
    let nR := rightExits (le_pred_of_lt_site hij) ω' u'
    (nL = 1 ∧ nR = 0 ∧ η' = fullConfig a (j.1 - 1) ∧
      η₁ = fullConfig a b - deltaConfig a b j.1) ∨
    (nL = 0 ∧ nR = 1 ∧ η' = fullConfig a (j.1 - 1) ∧ η₁ = fullConfig a b) ∨
    (nL = 1 ∧ nR = 1 ∧ ∃! x' : IntervalSite a (j.1 - 1),
      η' = fullConfig a (j.1 - 1) - deltaConfig a (j.1 - 1) x'.1 ∧
      η₁ = fullConfig a b - deltaConfig a b x'.1) := by
  dsimp only
  let i' : IntervalSite a (j.1 - 1) :=
    ⟨i.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1, by omega⟩⟩
  rcases stabilize_full_add_delta_trichotomy (le_pred_of_lt_site hij) i'
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω) hstab' with
    ⟨hL, hR, hη⟩ | ⟨hL, hR, hη⟩ | ⟨hL, hR, x', hη, huniq⟩
  · dsimp only [i'] at hL hR hη
    left
    refine ⟨hL, hR, hη, ?_⟩
    funext v
    rw [subsegmentConfig_vacant_add_delta_lt_eval hij ω _ _ v]
    simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply]
    by_cases hlt : v.1 < j.1
    · have hne : v.1 ≠ j.1 := ne_of_lt hlt
      simp [hlt, hne, hη]
    · by_cases hvj : v.1 = j.1
      · simp [hvj, hR]
      · simp [hlt, hvj]
  · dsimp only [i'] at hL hR hη
    right; left
    refine ⟨hL, hR, hη, ?_⟩
    funext v
    rw [subsegmentConfig_vacant_add_delta_lt_eval hij ω _ _ v, fullConfig_apply]
    by_cases hlt : v.1 < j.1
    · simp [hlt, hη]
    · by_cases hvj : v.1 = j.1
      · simp [hvj, hR]
      · simp [hlt, hvj]
  · dsimp only [i'] at hL hR hη huniq
    right; right
    refine ⟨hL, hR, x', ⟨hη, ?_⟩, fun y hy ↦ huniq y hy.1⟩
    have hx' := (Finset.mem_Icc.mp x'.2).2
    funext v
    rw [subsegmentConfig_vacant_add_delta_lt_eval hij ω _ _ v]
    simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply]
    by_cases hlt : v.1 < j.1
    · simp [hlt, hη]
    · by_cases hvj : v.1 = j.1
      · have hne : j.1 ≠ x'.1 := by omega
        simp [hvj, hne, hR]
      · have hne : v.1 ≠ x'.1 := by omega
        simp [hlt, hvj, hne]

/-- When `i < j`, stabilizing `fullConfig - δ_j + δ_i` on the left sub-segment `[[a, j - 1]]`
already produces a stable configuration on all of `[[a, b]]`. -/
theorem isStable_subsegmentConfig_vacant_add_delta_lt {a b : ℤ} {j i : IntervalSite a b}
    (hij : i.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    IsStable (subsegmentConfig (le_rfl : a ≤ a) (pred_le_of_site j) (le_pred_of_lt_site hij) ω
      (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
      (stabilizeConfig a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))
      (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) := by
  rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
    ⟨_, _, _, hη₁⟩ | ⟨_, _, _, hη₁⟩ | ⟨_, _, x', ⟨_, hη₁⟩, _⟩ <;> rw [hη₁]
  · exact isStable_fullConfig_sub_deltaConfig a b j.1
  · exact isStable_fullConfig a b
  · exact isStable_fullConfig_sub_deltaConfig a b x'.1

/-- When `i < j`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` equals `subsegmentConfig` from
stabilizing `[[a, j - 1]]`, and `stabilizeOdom` equals `embedOdom` of the sub-segment odometer. -/
theorem stabilizeConfig_vacant_add_delta_lt {a b : ℤ} {j i : IntervalSite a b} (hij : i.1 < j.1)
    (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
      subsegmentConfig (le_rfl : a ≤ a) (pred_le_of_site j) (le_pred_of_lt_site hij) ω
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
        (stabilizeConfig a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))
        (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) ∧
    stabilizeOdom a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
      embedOdom (stabilizeOdom a (j.1 - 1)
        (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) := by
  have hres := restrictConfig_vacant_add_delta_lt j i
  have hsub : IsStable (stabilizeConfig a (j.1 - 1)
      (restrictConfig (le_rfl : a ≤ a) (pred_le_of_site j)
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1))
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) := by
    rwa [hres]
  have hη₁ : IsStable (subsegmentConfig (le_rfl : a ≤ a) (pred_le_of_site j)
      (le_pred_of_lt_site hij) ω (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
      (stabilizeConfig a (j.1 - 1)
        (restrictConfig (le_rfl : a ≤ a) (pred_le_of_site j)
          (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1))
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))
      (stabilizeOdom a (j.1 - 1)
        (restrictConfig (le_rfl : a ≤ a) (pred_le_of_site j)
          (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1))
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) := by
    rw [hres]
    exact isStable_subsegmentConfig_vacant_add_delta_lt hij ω hstab'
  have hfac := stabilizeState_eq_of_subsegment_stable (le_rfl : a ≤ a) (pred_le_of_site j)
    (le_pred_of_lt_site hij) ω (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) hsub hη₁
  rwa [hres] at hfac

/-- For `i < j`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` equals `fullConfig` iff the
sub-segment `[[a, j - 1]]` stabilizes to `fullConfig` with `rightExits = 1`. -/
theorem stabilizeConfig_vacant_add_delta_lt_eq_full_iff {a b : ℤ} {j i : IntervalSite a b}
    (hij : i.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b ↔
      stabilizeConfig a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω) = fullConfig a (j.1 - 1) ∧
      rightExits (le_pred_of_lt_site hij) (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)
        (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) = 1 := by
  rw [(stabilizeConfig_vacant_add_delta_lt hij ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
    ⟨_, hR, _, hη₁⟩ | ⟨_, hR, hη, hη₁⟩ | ⟨_, _, x', ⟨hη, hη₁⟩, _⟩
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη₁) (fullConfig_ne_fullConfig_sub_delta j)
    · rintro ⟨_, hR1⟩; omega
  · rw [hη₁]; simp [hη, hR]
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη₁)
        (fullConfig_ne_fullConfig_sub_delta (embedSite (le_rfl : a ≤ a) (pred_le_of_site j) x'))
    · rintro ⟨hfull', _⟩
      exact absurd (hfull'.symm.trans hη) (fullConfig_ne_fullConfig_sub_delta x')

/-- For `i < j`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` equals `fullConfig` iff the
sub-segment `[[a, j - 1]]` has `leftExits = 0` and `rightExits = 1`. -/
theorem stabilizeConfig_vacant_add_delta_lt_eq_full_iff_exits {a b : ℤ} {j i : IntervalSite a b}
    (hij : i.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b ↔
      leftExits (le_pred_of_lt_site hij) (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)
        (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) = 0 ∧
      rightExits (le_pred_of_lt_site hij) (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)
        (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) = 1 := by
  rw [(stabilizeConfig_vacant_add_delta_lt hij ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
    ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, x', ⟨_, hη₁⟩, _⟩
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη₁) (fullConfig_ne_fullConfig_sub_delta j)
    · intro hex; omega
  · simp [hη₁, hL, hR]
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη₁)
        (fullConfig_ne_fullConfig_sub_delta (embedSite (le_rfl : a ≤ a) (pred_le_of_site j) x'))
    · intro hex; omega

/-- For `i < j`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` preserves the vacancy at `j` iff
the sub-segment stabilizes to `fullConfig` with `leftExits = 1` and `rightExits = 0`. -/
theorem stabilizeConfig_vacant_add_delta_lt_eq_self_iff {a b : ℤ} {j i : IntervalSite a b}
    (hij : i.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b - deltaConfig a b j.1 ↔
      stabilizeConfig a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω) = fullConfig a (j.1 - 1) ∧
      leftExits (le_pred_of_lt_site hij) (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)
        (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) = 1 ∧
      rightExits (le_pred_of_lt_site hij) (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)
        (stabilizeOdom a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) = 0 := by
  rw [(stabilizeConfig_vacant_add_delta_lt hij ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
    ⟨hL, hR, hη, hη₁⟩ | ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, x', ⟨_, hη₁⟩, _⟩
  · rw [hη₁]; simp [hη, hL, hR]
  · constructor
    · intro hself
      exact absurd (hη₁.symm.trans hself) (fullConfig_ne_fullConfig_sub_delta j)
    · rintro ⟨_, _, hR0⟩; omega
  · constructor
    · intro hself
      have heq := fullConfig_sub_delta_inj
        (j₁ := embedSite (le_rfl : a ≤ a) (pred_le_of_site j) x') (j₂ := j) (hη₁.symm.trans hself)
      have hx' := (Finset.mem_Icc.mp x'.2).2
      have hval : x'.1 = j.1 := congrArg (fun v : IntervalSite a b ↦ v.1) heq
      omega
    · rintro ⟨_, _, hR0⟩; omega

/-- For `i < j` and `x < j`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` has a vacancy at `x`
iff the sub-segment `[[a, j - 1]]` stabilizes to `fullConfig - δ_x`. -/
theorem stabilizeConfig_vacant_add_delta_lt_eq_vacant_iff {a b : ℤ} {j i x : IntervalSite a b}
    (hij : i.1 < j.1) (hxj : x.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b - deltaConfig a b x.1 ↔
      stabilizeConfig a (j.1 - 1) (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
        (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω) =
        fullConfig a (j.1 - 1) - deltaConfig a (j.1 - 1) x.1 := by
  let x' : IntervalSite a (j.1 - 1) :=
    ⟨x.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.2).1, by omega⟩⟩
  rw [(stabilizeConfig_vacant_add_delta_lt hij ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
    ⟨_, _, hη, hη₁⟩ | ⟨_, _, hη, hη₁⟩ | ⟨_, _, y', ⟨hη, hη₁⟩, _⟩
  · constructor
    · intro hvac
      have heq := fullConfig_sub_delta_inj (hη₁.symm.trans hvac)
      have hval : j.1 = x.1 := congrArg (fun v : IntervalSite a b ↦ v.1) heq
      omega
    · intro hvac'
      exact absurd (hη.symm.trans hvac') (fullConfig_ne_fullConfig_sub_delta x')
  · constructor
    · intro hvac
      exact absurd (hη₁.symm.trans hvac) (fullConfig_ne_fullConfig_sub_delta x)
    · intro hvac'
      exact absurd (hη.symm.trans hvac') (fullConfig_ne_fullConfig_sub_delta x')
  · constructor
    · intro hvac
      have heq := fullConfig_sub_delta_inj
        (j₁ := embedSite (le_rfl : a ≤ a) (pred_le_of_site j) y') (j₂ := x) (hη₁.symm.trans hvac)
      have hval : y'.1 = x.1 := congrArg (fun v : IntervalSite a b ↦ v.1) heq
      rw [hη, hval]
    · intro hvac'
      have heq := fullConfig_sub_delta_inj (j₁ := y') (j₂ := x') (hη.symm.trans hvac')
      have hval : y'.1 = x.1 := congrArg (fun v : IntervalSite a (j.1 - 1) ↦ v.1) heq
      rw [hη₁, hval]

/-- Absorbing-hole property (left drop): for `i < j < x`, site `x` retains `1` particle upon
stabilizing `fullConfig - δ_j + δ_i`. -/
theorem stabilizeConfig_vacant_add_delta_lt_apply_gt {a b : ℤ} {j i x : IntervalSite a b}
    (hij : i.1 < j.1) (hjx : j.1 < x.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω x = 1 := by
  rw [(stabilizeConfig_vacant_add_delta_lt hij ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
    ⟨_, _, _, hη₁⟩ | ⟨_, _, _, hη₁⟩ | ⟨_, _, y', ⟨_, hη₁⟩, _⟩
  · have hne : x.1 ≠ j.1 := by omega
    rw [hη₁]; simp [hne]
  · rw [hη₁]; simp
  · have hy' := (Finset.mem_Icc.mp y'.2).2
    have hne : x.1 ≠ y'.1 := by omega
    rw [hη₁]; simp [hne]

/-- Absorbing-hole property (left drop): for `i < j < x`, stabilizing `fullConfig - δ_j + δ_i`
cannot create a vacancy at `x`. -/
theorem stabilizeConfig_vacant_add_delta_lt_ne_vacant_of_gt {a b : ℤ} {j i x : IntervalSite a b}
    (hij : i.1 < j.1) (hjx : j.1 < x.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig a (j.1 - 1)
      (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
      (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω ≠
      fullConfig a b - deltaConfig a b x.1 := by
  intro h
  have hx := congrFun h x
  rw [stabilizeConfig_vacant_add_delta_lt_apply_gt hij hjx ω hstab'] at hx
  simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply, ↓reduceIte] at hx
  omega

private theorem restrictConfig_vacant_add_delta_gt {a b : ℤ} (j i : IntervalSite a b) :
    restrictConfig (le_succ_of_site j) (le_rfl : b ≤ b)
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) =
      fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1 := by
  funext v
  have hv := (Finset.mem_Icc.mp v.2).1
  have hne : v.1 ≠ j.1 := by omega
  simp only [restrictConfig_apply, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
    deltaConfig_apply, embedSite_coe, hne, ↓reduceIte, sub_zero]
  rfl

private theorem subsegmentConfig_vacant_add_delta_gt_eval {a b : ℤ} {j i : IntervalSite a b}
    (hji : j.1 < i.1) (ω : StackSpace a b) (η' : Config (j.1 + 1) b) (u' : Odom (j.1 + 1) b)
    (v : IntervalSite a b) :
    subsegmentConfig (le_succ_of_site j) (le_rfl : b ≤ b) (succ_le_of_lt_site hji) ω
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) η' u' v =
      if hv : j.1 < v.1 then
        η' ⟨v.1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp v.2).2⟩⟩
      else if v.1 = j.1 then
        (leftExits (succ_le_of_lt_site hji)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω) u' : ℤ)
      else
        1 := by
  have hv_icc := Finset.mem_Icc.mp v.2
  rw [subsegmentConfig_apply]
  by_cases hgt : j.1 < v.1
  · have hmem : j.1 + 1 ≤ v.1 ∧ v.1 ≤ b := ⟨by omega, hv_icc.2⟩
    simp only [hgt, hmem, and_self, ↓reduceDIte]
  · have hnot : ¬ (j.1 + 1 ≤ v.1 ∧ v.1 ≤ b) := by omega
    simp only [hgt, hnot, ↓reduceDIte]
    by_cases hvj : v.1 = j.1
    · have hpred : j.1 + 1 - 1 = j.1 := by omega
      have hji' : j.1 ≠ i.1 := by omega
      simp only [hvj, hpred, ↓reduceIte, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
        deltaConfig_apply, hji', sub_self, zero_add]
    · have hnpred : v.1 ≠ j.1 + 1 - 1 := by omega
      have hnb : v.1 ≠ b + 1 := by omega
      have hvi : v.1 ≠ i.1 := by omega
      simp only [hvj, hnpred, hnb, hvi, ↓reduceIte, Pi.add_apply, Pi.sub_apply, fullConfig_apply,
        deltaConfig_apply, sub_zero, add_zero]

private theorem subsegmentConfig_vacant_add_delta_gt_trichotomy {a b : ℤ} {j i : IntervalSite a b}
    (hji : j.1 < i.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    let ω' := restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω
    let η' := stabilizeConfig (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1) ω'
    let u' := stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1) ω'
    let η₁ := subsegmentConfig (le_succ_of_site j) (le_rfl : b ≤ b) (succ_le_of_lt_site hji) ω
      (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) η' u'
    let nL := leftExits (succ_le_of_lt_site hji) ω' u'
    let nR := rightExits (succ_le_of_lt_site hji) ω' u'
    (nL = 1 ∧ nR = 0 ∧ η' = fullConfig (j.1 + 1) b ∧ η₁ = fullConfig a b) ∨
    (nL = 0 ∧ nR = 1 ∧ η' = fullConfig (j.1 + 1) b ∧
      η₁ = fullConfig a b - deltaConfig a b j.1) ∨
    (nL = 1 ∧ nR = 1 ∧ ∃! x' : IntervalSite (j.1 + 1) b,
      η' = fullConfig (j.1 + 1) b - deltaConfig (j.1 + 1) b x'.1 ∧
      η₁ = fullConfig a b - deltaConfig a b x'.1) := by
  dsimp only
  let i' : IntervalSite (j.1 + 1) b :=
    ⟨i.1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp i.2).2⟩⟩
  rcases stabilize_full_add_delta_trichotomy (succ_le_of_lt_site hji) i'
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω) hstab' with
    ⟨hL, hR, hη⟩ | ⟨hL, hR, hη⟩ | ⟨hL, hR, x', hη, huniq⟩
  · dsimp only [i'] at hL hR hη
    left
    refine ⟨hL, hR, hη, ?_⟩
    funext v
    rw [subsegmentConfig_vacant_add_delta_gt_eval hji ω _ _ v, fullConfig_apply]
    by_cases hgt : j.1 < v.1
    · simp [hgt, hη]
    · by_cases hvj : v.1 = j.1
      · simp [hvj, hL]
      · simp [hgt, hvj]
  · dsimp only [i'] at hL hR hη
    right; left
    refine ⟨hL, hR, hη, ?_⟩
    funext v
    rw [subsegmentConfig_vacant_add_delta_gt_eval hji ω _ _ v]
    simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply]
    by_cases hgt : j.1 < v.1
    · have hne : v.1 ≠ j.1 := by omega
      simp [hgt, hne, hη]
    · by_cases hvj : v.1 = j.1
      · simp [hvj, hL]
      · simp [hgt, hvj]
  · dsimp only [i'] at hL hR hη huniq
    right; right
    refine ⟨hL, hR, x', ⟨hη, ?_⟩, fun y hy ↦ huniq y hy.1⟩
    have hx' := (Finset.mem_Icc.mp x'.2).1
    funext v
    rw [subsegmentConfig_vacant_add_delta_gt_eval hji ω _ _ v]
    simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply]
    by_cases hgt : j.1 < v.1
    · simp [hgt, hη]
    · by_cases hvj : v.1 = j.1
      · have hne : j.1 ≠ x'.1 := by omega
        simp [hvj, hne, hL]
      · have hne : v.1 ≠ x'.1 := by omega
        simp [hgt, hvj, hne]

/-- When `j < i`, stabilizing `fullConfig - δ_j + δ_i` on the right sub-segment `[[j + 1, b]]`
already produces a stable configuration on all of `[[a, b]]`. -/
theorem isStable_subsegmentConfig_vacant_add_delta_gt {a b : ℤ} {j i : IntervalSite a b}
    (hji : j.1 < i.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    IsStable (subsegmentConfig (le_succ_of_site j) (le_rfl : b ≤ b) (succ_le_of_lt_site hji) ω
      (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
      (stabilizeConfig (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
        (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))
      (stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
        (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) := by
  rcases subsegmentConfig_vacant_add_delta_gt_trichotomy hji ω hstab' with
    ⟨_, _, _, hη₁⟩ | ⟨_, _, _, hη₁⟩ | ⟨_, _, x', ⟨_, hη₁⟩, _⟩ <;> rw [hη₁]
  · exact isStable_fullConfig a b
  · exact isStable_fullConfig_sub_deltaConfig a b j.1
  · exact isStable_fullConfig_sub_deltaConfig a b x'.1

/-- When `j < i`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` equals `subsegmentConfig` from
stabilizing `[[j + 1, b]]`, and `stabilizeOdom` equals `embedOdom` of the sub-segment odometer. -/
theorem stabilizeConfig_vacant_add_delta_gt {a b : ℤ} {j i : IntervalSite a b} (hji : j.1 < i.1)
    (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
      subsegmentConfig (le_succ_of_site j) (le_rfl : b ≤ b) (succ_le_of_lt_site hji) ω
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
        (stabilizeConfig (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))
        (stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) ∧
    stabilizeOdom a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
      embedOdom (stabilizeOdom (j.1 + 1) b
        (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
        (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) := by
  have hres := restrictConfig_vacant_add_delta_gt j i
  have hsub : IsStable (stabilizeConfig (j.1 + 1) b
      (restrictConfig (le_succ_of_site j) (le_rfl : b ≤ b)
        (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1))
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) := by
    rwa [hres]
  have hη₁ : IsStable (subsegmentConfig (le_succ_of_site j) (le_rfl : b ≤ b)
      (succ_le_of_lt_site hji) ω (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
      (stabilizeConfig (j.1 + 1) b
        (restrictConfig (le_succ_of_site j) (le_rfl : b ≤ b)
          (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1))
        (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))
      (stabilizeOdom (j.1 + 1) b
        (restrictConfig (le_succ_of_site j) (le_rfl : b ≤ b)
          (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1))
        (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) := by
    rw [hres]
    exact isStable_subsegmentConfig_vacant_add_delta_gt hji ω hstab'
  have hfac := stabilizeState_eq_of_subsegment_stable (le_succ_of_site j) (le_rfl : b ≤ b)
    (succ_le_of_lt_site hji) ω (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) hsub hη₁
  rwa [hres] at hfac

/-- For `j < i`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` equals `fullConfig` iff the
sub-segment `[[j + 1, b]]` has `leftExits = 1` and `rightExits = 0`. -/
theorem stabilizeConfig_vacant_add_delta_gt_eq_full_iff {a b : ℤ} {j i : IntervalSite a b}
    (hji : j.1 < i.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b ↔
      leftExits (succ_le_of_lt_site hji) (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)
        (stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) = 1 ∧
      rightExits (succ_le_of_lt_site hji) (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)
        (stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) = 0 := by
  rw [(stabilizeConfig_vacant_add_delta_gt hji ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_gt_trichotomy hji ω hstab' with
    ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, x', ⟨_, hη₁⟩, _⟩
  · simp [hη₁, hL, hR]
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη₁) (fullConfig_ne_fullConfig_sub_delta j)
    · intro hex; omega
  · constructor
    · intro hfull
      exact absurd (hfull.symm.trans hη₁)
        (fullConfig_ne_fullConfig_sub_delta (embedSite (le_succ_of_site j) (le_rfl : b ≤ b) x'))
    · intro hex; omega

/-- For `j < i`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` preserves the vacancy at `j` iff
the sub-segment `[[j + 1, b]]` has `leftExits = 0` and `rightExits = 1`. -/
theorem stabilizeConfig_vacant_add_delta_gt_eq_self_iff {a b : ℤ} {j i : IntervalSite a b}
    (hji : j.1 < i.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b - deltaConfig a b j.1 ↔
      leftExits (succ_le_of_lt_site hji) (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)
        (stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) = 0 ∧
      rightExits (succ_le_of_lt_site hji) (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)
        (stabilizeOdom (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) = 1 := by
  rw [(stabilizeConfig_vacant_add_delta_gt hji ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_gt_trichotomy hji ω hstab' with
    ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, _, hη₁⟩ | ⟨hL, hR, x', ⟨_, hη₁⟩, _⟩
  · constructor
    · intro hself
      exact absurd (hη₁.symm.trans hself) (fullConfig_ne_fullConfig_sub_delta j)
    · intro hex; omega
  · simp [hη₁, hL, hR]
  · constructor
    · intro hself
      have heq := fullConfig_sub_delta_inj
        (j₁ := embedSite (le_succ_of_site j) (le_rfl : b ≤ b) x') (j₂ := j) (hη₁.symm.trans hself)
      have hx' := (Finset.mem_Icc.mp x'.2).1
      have hval : x'.1 = j.1 := congrArg (fun v : IntervalSite a b ↦ v.1) heq
      omega
    · intro hex; omega

/-- For `j < i` and `j < x`, `stabilizeConfig` of `fullConfig - δ_j + δ_i` has a vacancy at `x`
iff the sub-segment `[[j + 1, b]]` stabilizes to `fullConfig - δ_x`. -/
theorem stabilizeConfig_vacant_add_delta_gt_eq_vacant_iff {a b : ℤ} {j i x : IntervalSite a b}
    (hji : j.1 < i.1) (hjx : j.1 < x.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω =
        fullConfig a b - deltaConfig a b x.1 ↔
      stabilizeConfig (j.1 + 1) b (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
        (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω) =
        fullConfig (j.1 + 1) b - deltaConfig (j.1 + 1) b x.1 := by
  let x' : IntervalSite (j.1 + 1) b :=
    ⟨x.1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp x.2).2⟩⟩
  rw [(stabilizeConfig_vacant_add_delta_gt hji ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_gt_trichotomy hji ω hstab' with
    ⟨_, _, hη, hη₁⟩ | ⟨_, _, hη, hη₁⟩ | ⟨_, _, y', ⟨hη, hη₁⟩, _⟩
  · constructor
    · intro hvac
      exact absurd (hη₁.symm.trans hvac) (fullConfig_ne_fullConfig_sub_delta x)
    · intro hvac'
      exact absurd (hη.symm.trans hvac') (fullConfig_ne_fullConfig_sub_delta x')
  · constructor
    · intro hvac
      have heq := fullConfig_sub_delta_inj (hη₁.symm.trans hvac)
      have hval : j.1 = x.1 := congrArg (fun v : IntervalSite a b ↦ v.1) heq
      omega
    · intro hvac'
      exact absurd (hη.symm.trans hvac') (fullConfig_ne_fullConfig_sub_delta x')
  · constructor
    · intro hvac
      have heq := fullConfig_sub_delta_inj
        (j₁ := embedSite (le_succ_of_site j) (le_rfl : b ≤ b) y') (j₂ := x) (hη₁.symm.trans hvac)
      have hval : y'.1 = x.1 := congrArg (fun v : IntervalSite a b ↦ v.1) heq
      rw [hη, hval]
    · intro hvac'
      have heq := fullConfig_sub_delta_inj (j₁ := y') (j₂ := x') (hη.symm.trans hvac')
      have hval : y'.1 = x.1 := congrArg (fun v : IntervalSite (j.1 + 1) b ↦ v.1) heq
      rw [hη₁, hval]

/-- Absorbing-hole property (right drop): for `x < j < i`, site `x` retains `1` particle upon
stabilizing `fullConfig - δ_j + δ_i`. -/
theorem stabilizeConfig_vacant_add_delta_gt_apply_lt {a b : ℤ} {j i x : IntervalSite a b}
    (hji : j.1 < i.1) (hxj : x.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω x = 1 := by
  rw [(stabilizeConfig_vacant_add_delta_gt hji ω hstab').1]
  rcases subsegmentConfig_vacant_add_delta_gt_trichotomy hji ω hstab' with
    ⟨_, _, _, hη₁⟩ | ⟨_, _, _, hη₁⟩ | ⟨_, _, y', ⟨_, hη₁⟩, _⟩
  · rw [hη₁]; simp
  · have hne : x.1 ≠ j.1 := by omega
    rw [hη₁]; simp [hne]
  · have hy' := (Finset.mem_Icc.mp y'.2).1
    have hne : x.1 ≠ y'.1 := by omega
    rw [hη₁]; simp [hne]

/-- Absorbing-hole property (right drop): for `x < j < i`, stabilizing `fullConfig - δ_j + δ_i`
cannot create a vacancy at `x`. -/
theorem stabilizeConfig_vacant_add_delta_gt_ne_vacant_of_lt {a b : ℤ} {j i x : IntervalSite a b}
    (hji : j.1 < i.1) (hxj : x.1 < j.1) (ω : StackSpace a b)
    (hstab' : IsStable (stabilizeConfig (j.1 + 1) b
      (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
      (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω))) :
    stabilizeConfig a b (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1) ω ≠
      fullConfig a b - deltaConfig a b x.1 := by
  intro h
  have hx := congrFun h x
  rw [stabilizeConfig_vacant_add_delta_gt_apply_lt hji hxj ω hstab'] at hx
  simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply, ↓reduceIte] at hx
  omega

/-- **Closure of recurrent configurations**: stabilizing `η + δ_i` for any full or single-vacancy
configuration `η` produces either the full configuration or a single-vacancy configuration. -/
theorem stabilizeConfig_mem_recurrent {a b : ℤ} {η : Config a b}
    (hη : η = fullConfig a b ∨ ∃ j : IntervalSite a b, η = fullConfig a b - deltaConfig a b j.1)
    (i : IntervalSite a b) (ω : StackSpace a b)
    (hstab : IsStable (stabilizeConfig a b (η + deltaConfig a b i.1) ω)) :
    stabilizeConfig a b (η + deltaConfig a b i.1) ω = fullConfig a b ∨
      ∃ j' : IntervalSite a b,
        stabilizeConfig a b (η + deltaConfig a b i.1) ω =
          fullConfig a b - deltaConfig a b j'.1 := by
  have hab : a ≤ b := le_trans (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2
  rcases hη with rfl | ⟨j, rfl⟩
  · rcases stabilize_full_add_delta_trichotomy hab i ω hstab with
      ⟨_, _, hfull⟩ | ⟨_, _, hfull⟩ | ⟨_, _, j', hvac, _⟩
    · exact Or.inl hfull
    · exact Or.inl hfull
    · exact Or.inr ⟨j', hvac⟩
  · rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · have hstab' : IsStable (stabilizeConfig a (j.1 - 1)
          (fullConfig a (j.1 - 1) + deltaConfig a (j.1 - 1) i.1)
          (restrictStack (le_rfl : a ≤ a) (pred_le_of_site j) ω)) := by
        have h := isStable_subsegment_of_isStable (le_rfl : a ≤ a) (pred_le_of_site j)
          (le_pred_of_lt_site hij) ω (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
          hstab
        rwa [restrictConfig_vacant_add_delta_lt j i] at h
      rw [(stabilizeConfig_vacant_add_delta_lt hij ω hstab').1]
      rcases subsegmentConfig_vacant_add_delta_lt_trichotomy hij ω hstab' with
        ⟨_, _, _, hη₁⟩ | ⟨_, _, _, hη₁⟩ | ⟨_, _, x', ⟨_, hη₁⟩, _⟩
      · exact Or.inr ⟨j, hη₁⟩
      · exact Or.inl hη₁
      · exact Or.inr ⟨embedSite (le_rfl : a ≤ a) (pred_le_of_site j) x', hη₁⟩
    · have heq : i = j := Subtype.ext hij
      subst heq
      exact Or.inl (stabilizeConfig_vacant_add_delta_eq i ω)
    · have hstab' : IsStable (stabilizeConfig (j.1 + 1) b
          (fullConfig (j.1 + 1) b + deltaConfig (j.1 + 1) b i.1)
          (restrictStack (le_succ_of_site j) (le_rfl : b ≤ b) ω)) := by
        have h := isStable_subsegment_of_isStable (le_succ_of_site j) (le_rfl : b ≤ b)
          (succ_le_of_lt_site hji) ω (fullConfig a b - deltaConfig a b j.1 + deltaConfig a b i.1)
          hstab
        rwa [restrictConfig_vacant_add_delta_gt j i] at h
      rw [(stabilizeConfig_vacant_add_delta_gt hji ω hstab').1]
      rcases subsegmentConfig_vacant_add_delta_gt_trichotomy hji ω hstab' with
        ⟨_, _, _, hη₁⟩ | ⟨_, _, _, hη₁⟩ | ⟨_, _, x', ⟨_, hη₁⟩, _⟩
      · exact Or.inl hη₁
      · exact Or.inr ⟨j, hη₁⟩
      · exact Or.inr ⟨embedSite (le_succ_of_site j) (le_rfl : b ≤ b) x', hη₁⟩

end VacantPlusParticle

end Papers.arxiv_2603_16304

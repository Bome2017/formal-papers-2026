module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Papers.arxiv_2609_33753.Defs
public import Papers.arxiv_2609_33753.UnconstrainedRounds
public import Papers.arxiv_2609_33753.ConstrainedRounds
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Low-Complexity Constant-Weight Schedule Design for `q = 1`

This module formalizes Section V-A (`subsec:q1_construction`) of Zhang and Shen
(`arXiv:2609.33753v1`, `CC_SMNR_v8.tex`) under standard Lean axioms: the smallest candidate
weight `w_R` (`\label{eq:smallest_weight_given_R}`), starting the round search at `R_\infty^\star`,
the load-balancing exchange loop (`\label{alg:q1_exchange}`), and optimality of Algorithm 1.

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section V-A (`subsec:q1_construction`,
  lines 699--754): Algorithm 1 (`\label{alg:q1_exchange}`) and `\label{eq:smallest_weight_given_R}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Finset

/-! ### Section V-A: Smallest Candidate Weight `w_R` (`\label{eq:smallest_weight_given_R}`) -/

/-- Smallest candidate weight `w_R ∈ {1, ..., ⌊R/2⌋}` satisfying `R.choose w ≥ M`
(`\label{eq:smallest_weight_given_R}`). -/
noncomputable def smallestWeightForRounds (R M : ℕ) : ℕ :=
  sInf {w : ℕ | w ∈ Icc 1 (R / 2) ∧ M ≤ R.choose w}

theorem smallestWeightForRounds_def (R M : ℕ) :
    smallestWeightForRounds R M = sInf {w : ℕ | w ∈ Icc 1 (R / 2) ∧ M ≤ R.choose w} := by
  rfl

/-- Symmetry reduction (`\label{subsec:q1_construction}`): for `2 ≤ R`, any weight
`w ∈ {1, ..., R}` either already lies in `{1, ..., ⌊R/2⌋}` or maps to a complementary weight
`w' ∈ {1, ..., ⌊R/2⌋}` with `R.choose w ≤ R.choose w'` and `M * w' < M * w` when `1 ≤ M`. -/
theorem choose_complement_reduction {R w M : ℕ} (hR : 2 ≤ R) (hw : w ∈ Icc 1 R) :
    (w ∈ Icc 1 (R / 2) ∧ R.choose w ≤ R.choose w ∧ M * w ≤ M * w) ∨
      ∃ w' ∈ Icc 1 (R / 2), R.choose w ≤ R.choose w' ∧
        (1 ≤ M → M * w' < M * w) := by
  rcases mem_Icc.mp hw with ⟨hw1, hwR⟩
  by_cases hhalf : w ≤ R / 2
  · exact Or.inl ⟨mem_Icc.mpr ⟨hw1, hhalf⟩, le_rfl, le_rfl⟩
  · by_cases hwR_eq : w = R
    · refine Or.inr ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.div_pos hR (by omega)⟩, ?_, fun hM ↦ ?_⟩
      · rw [hwR_eq, Nat.choose_self, Nat.choose_one_right]; omega
      · exact Nat.mul_lt_mul_of_pos_left (by omega : 1 < w) hM
    · refine Or.inr ⟨R - w, mem_Icc.mpr ⟨by omega, by omega⟩, ?_, fun hM ↦ ?_⟩
      · rw [Nat.choose_symm hwR]
      · exact Nat.mul_lt_mul_of_pos_left (by omega : R - w < w) hM

/-- Complement reduction for feasible `(R, w)` with `2 ≤ R`: if `w ∈ Icc 1 R` satisfies
`M ≤ R.choose w` and `M * w ≤ R * KMax`, then some `w' ∈ Icc 1 (R / 2)` also satisfies both. -/
theorem exists_half_weight_of_feasible {R w M KMax : ℕ} (hR : 2 ≤ R) (hw : w ∈ Icc 1 R)
    (hchoose : M ≤ R.choose w) (hMw : M * w ≤ R * KMax) :
    ∃ w' ∈ Icc 1 (R / 2), M ≤ R.choose w' ∧ M * w' ≤ R * KMax := by
  rcases choose_complement_reduction (M := M) hR hw with ⟨hw', _, _⟩ | ⟨w', hw', hch, hlt⟩
  · exact ⟨w, hw', hchoose, hMw⟩
  · refine ⟨w', hw', hchoose.trans hch, ?_⟩
    by_cases hM : M = 0
    · simp [hM]
    · exact (hlt (Nat.pos_of_ne_zero hM)).le.trans hMw

/-- Membership of `w_R = smallestWeightForRounds R M` when `2 ≤ R` and `M ≤ R.choose (R / 2)`. -/
theorem smallestWeightForRounds_mem_of_le_choose_half {R M : ℕ} (hR : 2 ≤ R)
    (hM : M ≤ R.choose (R / 2)) :
    smallestWeightForRounds R M ∈ Icc 1 (R / 2) ∧ M ≤ R.choose (smallestWeightForRounds R M) := by
  rw [smallestWeightForRounds_def]
  have hne : ({w : ℕ | w ∈ Icc 1 (R / 2) ∧ M ≤ R.choose w}).Nonempty :=
    ⟨R / 2, mem_Icc.mpr ⟨Nat.div_pos hR (by omega), le_rfl⟩, hM⟩
  exact Nat.sInf_mem hne

/-- Optimality of `w_R` (`\label{eq:smallest_weight_given_R}`): when `2 ≤ R` and some `w ∈ Icc 1 R`
satisfies `M ≤ R.choose w` and `M * w ≤ R * KMax`, `w_R = smallestWeightForRounds R M` also
satisfies both and lies in `Icc 1 (R / 2)`. -/
theorem smallestWeightForRounds_optimal {R M KMax : ℕ} (hR : 2 ≤ R)
    (hfeas : ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax) :
    smallestWeightForRounds R M ∈ Icc 1 (R / 2) ∧
      M ≤ R.choose (smallestWeightForRounds R M) ∧
      M * smallestWeightForRounds R M ≤ R * KMax := by
  rcases hfeas with ⟨w, hw, hch, hMw⟩
  rcases exists_half_weight_of_feasible hR hw hch hMw with ⟨w', hw', hch', hMw'⟩
  have hmem := smallestWeightForRounds_mem_of_le_choose_half hR
    (hch'.trans (Nat.choose_le_middle w' R))
  have hw_le : smallestWeightForRounds R M ≤ w' := by
    rw [smallestWeightForRounds_def]
    exact Nat.sInf_le ⟨hw', hch'⟩
  exact ⟨hmem.1, hmem.2, (Nat.mul_le_mul_left M hw_le).trans hMw'⟩

/-- Starting the search for `constantWeightMinRounds M KMax` from
`R_∞⋆ = unconstrainedMinRounds (M + 1)` yields the exact same optimal round count. -/
theorem unconstrainedMinRounds_le_constantWeightMinRounds {M KMax : ℕ} (hK : 1 ≤ KMax) :
    unconstrainedMinRounds (M + 1) ≤ constantWeightMinRounds M KMax := by
  obtain ⟨hR1, w, _, X, hbi, _, _⟩ := constantWeightMinRounds_mem (M := M) hK
  have hM : M ≤ (constantWeightMinRounds M KMax).choose (constantWeightMinRounds M KMax / 2) :=
    exists_bidirectionallyFeasible_iff_le_choose_half.mp ⟨X, hbi⟩
  exact unconstrainedMinRounds_le_of_le_choose_half hR1 (by simpa using hM)

theorem constantWeightMinRounds_eq_sInf_from_unconstrained {M KMax : ℕ} (hK : 1 ≤ KMax) :
    constantWeightMinRounds M KMax =
      sInf {R : ℕ | unconstrainedMinRounds (M + 1) ≤ R ∧
        ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax} := by
  have hge := unconstrainedMinRounds_le_constantWeightMinRounds (M := M) hK
  have h1 : 1 ≤ unconstrainedMinRounds (M + 1) := (unconstrainedMinRounds_mem (M + 1)).1
  have hcw : constantWeightMinRounds M KMax ∈
      {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax} := by
    rw [constantWeightMinRounds_def]
    have hne : ({R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax}).Nonempty := by
      by_cases hM0 : M = 0
      · exact ⟨1, le_rfl, 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [hM0], by simp [hM0]⟩
      · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
        exact ⟨M, hM1, 1, mem_Icc.mpr ⟨le_rfl, hM1⟩, by simp, Nat.mul_le_mul_left M hK⟩
    exact Nat.sInf_mem hne
  apply le_antisymm
  · rw [constantWeightMinRounds_def]
    exact le_csInf ⟨constantWeightMinRounds M KMax, hge, hcw.2⟩
      fun R ⟨hR, hw⟩ ↦ Nat.sInf_le ⟨h1.trans hR, hw⟩
  · exact Nat.sInf_le ⟨hge, hcw.2⟩

/-! ### Computable Parameter Search and Algorithm 1 (`alg:q1_exchange`) -/

/-- Computable smallest weight `w_R` in `[1, R / 2]` for fixed `(R, M)`, returning `none` when
`R.choose (R / 2) < M`. -/
def findSmallestWeight (R M : ℕ) : Option ℕ :=
  (List.range (R / 2)).findSome? fun k ↦
    let w := k + 1
    if M ≤ R.choose w then some w else none

theorem findSmallestWeight_eq_some_iff {R M w : ℕ} :
    findSmallestWeight R M = some w ↔
      w ∈ Icc 1 (R / 2) ∧ M ≤ R.choose w ∧ ∀ v ∈ Icc 1 (w - 1), R.choose v < M := by
  unfold findSmallestWeight
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨l₁, a, l₂, hl, ha, hnone⟩
    have hlen : (l₁ ++ a :: l₂).length = R / 2 := by rw [← hl, List.length_range]
    have ha_val : a = l₁.length := by
      have := congrArg (fun l : List ℕ ↦ l[l₁.length]?) hl
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        at this
      have hlt : l₁.length < R / 2 := by simp at hlen; omega
      simpa [List.getElem?_range hlt] using this.symm
    subst ha_val
    dsimp only at ha
    split_ifs at ha with hM
    · injection ha with ha_eq
      subst ha_eq
      refine ⟨mem_Icc.mpr ⟨by omega, by simp at hlen; omega⟩, hM, fun v hv ↦ ?_⟩
      rcases mem_Icc.mp hv with ⟨hv1, hv2⟩
      have hidx : v - 1 < l₁.length := by omega
      have hmem : v - 1 ∈ l₁ := by
        have hget : (l₁ ++ l₁.length :: l₂)[v - 1]? = some (v - 1) := by
          rw [← hl, List.getElem?_range (by simp at hlen; omega)]
        rw [List.getElem?_append_left hidx] at hget
        exact List.mem_of_getElem? hget
      have hnone_v := hnone (v - 1) hmem
      dsimp only at hnone_v
      split_ifs at hnone_v with hMv
      · have hveq : v - 1 + 1 = v := by omega
        rw [hveq] at hMv
        omega
  · rintro ⟨hw, hM, hmin⟩
    rcases mem_Icc.mp hw with ⟨hw1, hwR⟩
    refine ⟨List.range (w - 1), w - 1, (List.range (R / 2)).drop w, ?_, ?_, ?_⟩
    · have htake : List.take (w - 1) (List.range (R / 2)) = List.range (w - 1) := by
        rw [List.take_range, Nat.min_eq_left (by omega)]
      have hdrop : List.drop (w - 1) (List.range (R / 2)) =
          (w - 1) :: List.drop w (List.range (R / 2)) := by
        have hcons := List.drop_eq_getElem_cons (i := w - 1) (l := List.range (R / 2))
          (by simp; omega)
        rw [List.getElem_range] at hcons
        have hidx : w - 1 + 1 = w := by omega
        rwa [hidx] at hcons
      conv_lhs => rw [← List.take_append_drop (w - 1) (List.range (R / 2)), htake, hdrop]
    · have hweq : w - 1 + 1 = w := by omega
      dsimp only
      simp [hweq, hM]
    · intro x hx
      rw [List.mem_range] at hx
      have hlt := hmin (x + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      dsimp only
      simp [show ¬ M ≤ R.choose (x + 1) by omega]

theorem findSmallestWeight_eq_some_smallestWeight {R M w : ℕ}
    (h : findSmallestWeight R M = some w) : w = smallestWeightForRounds R M := by
  rcases findSmallestWeight_eq_some_iff.mp h with ⟨hw, hM, hmin⟩
  have hw1 := (mem_Icc.mp hw).1
  apply le_antisymm
  · by_contra hgt
    have hlt : smallestWeightForRounds R M < w := by omega
    have hne : ({v : ℕ | v ∈ Icc 1 (R / 2) ∧ M ≤ R.choose v}).Nonempty := ⟨w, hw, hM⟩
    have hmem : smallestWeightForRounds R M ∈ {v : ℕ | v ∈ Icc 1 (R / 2) ∧ M ≤ R.choose v} := by
      rw [smallestWeightForRounds_def]
      exact Nat.sInf_mem hne
    have hmem1 := mem_Icc.mp hmem.1
    have hw_lt : smallestWeightForRounds R M ≤ w - 1 := by omega
    have hcontra := hmin (smallestWeightForRounds R M) (mem_Icc.mpr ⟨hmem1.1, hw_lt⟩)
    exact absurd hmem.2 (not_le.mpr hcontra)
  · rw [smallestWeightForRounds_def]
    exact Nat.sInf_le ⟨hw, hM⟩

/-- Computable parameter search for Algorithm 1 (`alg:q1_exchange`): checks `R = 1` separately when
`M ≤ 1` (`w = 1`), and scans `R ∈ [max 2 R_lb, M]` using `findSmallestWeight R M`. -/
def algorithm1ParamSearch (M KMax : ℕ) : Option (ℕ × ℕ) :=
  if M = 0 then some (1, 1)
  else if M = 1 ∧ 1 ≤ KMax then some (1, 1)
  else
    let R_lb := (List.range (M + 1)).find? (fun R ↦ 1 ≤ R ∧ M ≤ R.choose (R / 2)) |>.getD M
    ((List.range (M + 1)).filter fun R ↦ max 2 R_lb ≤ R).findSome? fun R ↦
      match findSmallestWeight R M with
      | some w => if M * w ≤ R * KMax then some (R, w) else none
      | none => none

private theorem find_unconstrained_eq_some {M : ℕ} (hM : 1 ≤ M) :
    (List.range (M + 1)).find? (fun R ↦ 1 ≤ R ∧ M ≤ R.choose (R / 2)) =
      some (unconstrainedMinRounds (M + 1)) := by
  have hmem := unconstrainedMinRounds_mem (M + 1)
  have hle : unconstrainedMinRounds (M + 1) ≤ M := by
    refine unconstrainedMinRounds_le_of_le_choose_half hM ?_
    have hM1 : M ≤ M.choose 1 := by simp
    simpa using hM1.trans (Nat.choose_le_middle 1 M)
  let k : ℕ := unconstrainedMinRounds (M + 1)
  have hk_lt : k < M + 1 := by omega
  rw [List.find?_eq_some_iff_append]
  refine ⟨decide_eq_true (by simpa [k] using hmem),
    List.range k, (List.range (M + 1)).drop (k + 1), ?_, ?_⟩
  · have htake : (List.range (M + 1)).take k = List.range k := by
      rw [List.take_range, Nat.min_eq_left (by omega)]
    have hdrop : (List.range (M + 1)).drop k = k :: (List.range (M + 1)).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range]
    conv_lhs => rw [← List.take_append_drop k (List.range (M + 1)), htake, hdrop]
  · intro a ha
    rw [List.mem_range] at ha
    suffices a = 0 ∨ a.choose (a / 2) < M by simpa using this
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · exact Or.inr (choose_half_lt_of_lt_unconstrainedMinRounds (N := M + 1) (by omega) ha)

private lemma findSome?_eq_some_of_mem {α β : Type*} (f : α → Option β) :
    ∀ (l : List α), (∃ x ∈ l, (f x).isSome) → ∃ y, l.findSome? f = some y
  | [], ⟨_, hx, _⟩ => by simp at hx
  | a :: t, ⟨x, hx, hfx⟩ => by
    simp only [List.findSome?_cons]
    cases hfa : f a with
    | some y => exact ⟨y, rfl⟩
    | none =>
      rcases List.mem_cons.mp hx with rfl | hxt
      · simp [hfa] at hfx
      · exact findSome?_eq_some_of_mem f t ⟨x, hxt, hfx⟩

private lemma mem_left_of_lt_of_pairwise :
    ∀ {l : List ℕ} (_ : l.Pairwise (· < ·)) {l₁ l₂ : List ℕ} {a b : ℕ},
      l = l₁ ++ b :: l₂ → a ∈ l → a < b → a ∈ l₁
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | x :: xs, hp, [], l₂, a, b, h, ha, hab => by
    cases h
    rcases List.mem_cons.mp ha with rfl | haxs
    · omega
    · have := (List.pairwise_cons.mp hp).1 a haxs
      omega
  | x :: xs, hp, y :: ys, l₂, a, b, h, ha, hab => by
    injection h with hxy hxs
    subst hxy
    rcases List.mem_cons.mp ha with rfl | haxs
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (mem_left_of_lt_of_pairwise (List.pairwise_cons.mp hp).2 hxs haxs hab)

/-- Optimality and soundness of `algorithm1ParamSearch` (`alg:q1_exchange`): for `1 ≤ KMax`,
it returns `some (R, w)` where `R = constantWeightMinRounds M KMax`, `w ∈ Icc 1 R`,
`M ≤ R.choose w`, and `M * w ≤ R * KMax`. -/
theorem algorithm1ParamSearch_spec {M KMax : ℕ} (hK : 1 ≤ KMax) :
    ∃ R w : ℕ, algorithm1ParamSearch M KMax = some (R, w) ∧
      R = constantWeightMinRounds M KMax ∧
      w ∈ Icc 1 R ∧ M ≤ R.choose w ∧ M * w ≤ R * KMax := by
  by_cases hM0 : M = 0
  · subst hM0
    have hcw : constantWeightMinRounds 0 KMax = 1 := by
      rw [constantWeightMinRounds_def]
      have hne : ({R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, 0 ≤ R.choose w ∧ 0 * w ≤ R * KMax}).Nonempty :=
        ⟨1, le_rfl, 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp, by simp⟩
      apply le_antisymm
      · exact Nat.sInf_le ⟨le_rfl, 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp, by simp⟩
      · exact le_csInf hne fun R hR ↦ hR.1
    refine ⟨1, 1, ?_, hcw.symm, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp, by simp⟩
    simp [algorithm1ParamSearch]
  · by_cases hM1 : M = 1
    · subst hM1
      have hcw : constantWeightMinRounds 1 KMax = 1 := by
        rw [constantWeightMinRounds_def]
        have hne :
            ({R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, 1 ≤ R.choose w ∧ 1 * w ≤ R * KMax}).Nonempty :=
          ⟨1, le_rfl, 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp, by simpa using hK⟩
        apply le_antisymm
        · exact Nat.sInf_le ⟨le_rfl, 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp, by simpa using hK⟩
        · exact le_csInf hne fun R hR ↦ hR.1
      refine ⟨1, 1, ?_, hcw.symm, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp, by simpa using hK⟩
      simp [algorithm1ParamSearch, hK]
    · have hM2 : 2 ≤ M := by omega
      let R_star : ℕ := constantWeightMinRounds M KMax
      obtain ⟨hR1, w₀, hw₀, X₀, hbi₀, hcw₀, hload₀⟩ := constantWeightMinRounds_mem (M := M) hK
      obtain ⟨hM_ch₀, hMw₀⟩ := (exact_cw_feasibility R_star w₀ M KMax).mp ⟨X₀, hbi₀, hcw₀, hload₀⟩
      have hR2 : 2 ≤ R_star := by
        by_contra hlt
        have hR_eq1 : R_star = 1 := by omega
        have h1_ch : M ≤ Nat.choose 1 w₀ := hR_eq1 ▸ hM_ch₀
        have hw0_le : Nat.choose 1 w₀ ≤ 1 := by
          cases w₀ with
          | zero => simp
          | succ w' =>
            cases w' with
            | zero => simp
            | succ w'' =>
              rw [Nat.choose_eq_zero_of_lt (by omega)]
              exact Nat.zero_le 1
        omega
      have hR_ge_lb : unconstrainedMinRounds (M + 1) ≤ R_star :=
        unconstrainedMinRounds_le_constantWeightMinRounds hK
      have hR_le_M : R_star ≤ M := constantWeightMinRounds_le_self (by omega) hK
      obtain ⟨hw_mem, hw_ch, hw_Mw⟩ :=
        smallestWeightForRounds_optimal hR2 ⟨w₀, hw₀, hM_ch₀, hMw₀⟩
      let w_star : ℕ := smallestWeightForRounds R_star M
      have hfind_w : findSmallestWeight R_star M = some w_star := by
        rw [findSmallestWeight_eq_some_iff]
        refine ⟨hw_mem, hw_ch, fun v hv ↦ ?_⟩
        by_contra hle
        push Not at hle
        have hv1 := (mem_Icc.mp hv).1
        have hv2 := (mem_Icc.mp hv).2
        have hw_mem2 := (mem_Icc.mp hw_mem).2
        have hv_mem : v ∈ Icc 1 (R_star / 2) := mem_Icc.mpr ⟨hv1, by omega⟩
        have hle_sInf : w_star ≤ v := by
          dsimp only [w_star]
          rw [smallestWeightForRounds_def]
          exact Nat.sInf_le ⟨hv_mem, hle⟩
        omega
      let f : ℕ → Option (ℕ × ℕ) := fun R ↦
        match findSmallestWeight R M with
        | some w => if M * w ≤ R * KMax then some (R, w) else none
        | none => none
      have hf_star : f R_star = some (R_star, w_star) := by
        dsimp only [f]
        rw [hfind_w]
        simp [w_star, hw_Mw]
      let L : List ℕ :=
        (List.range (M + 1)).filter fun R ↦ max 2 (unconstrainedMinRounds (M + 1)) ≤ R
      have hR_in_L : R_star ∈ L := by
        simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, max_le hR2 hR_ge_lb⟩
      obtain ⟨⟨R, w⟩, hfindSome⟩ :=
        findSome?_eq_some_of_mem f L ⟨R_star, hR_in_L, by simp [hf_star]⟩
      obtain ⟨l₁, R', l₂, hL_split, hfR', hnone⟩ := List.findSome?_eq_some_iff.mp hfindSome
      have hR'_in_L : R' ∈ L := by
        rw [hL_split]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have hR'2 : 2 ≤ R' := by
        simp only [L, List.mem_filter, decide_eq_true_eq] at hR'_in_L
        exact (max_le_iff.mp hR'_in_L.2).1
      cases hfw : findSmallestWeight R' M with
      | none => simp [f, hfw] at hfR'
      | some w' =>
        simp only [f, hfw] at hfR'
        split_ifs at hfR' with hMw'
        injection hfR' with hp_eq
        injection hp_eq with hR_eq hw_eq
        subst hR_eq hw_eq
        obtain ⟨hw'_half, hch', _⟩ := findSmallestWeight_eq_some_iff.mp hfw
        have hw'_Icc : w' ∈ Icc 1 R' :=
          mem_Icc.mpr ⟨(mem_Icc.mp hw'_half).1,
            (mem_Icc.mp hw'_half).2.trans (Nat.div_le_self R' 2)⟩
        have hR_star_le : R_star ≤ R' := by
          dsimp only [R_star]
          rw [constantWeightMinRounds_def]
          exact Nat.sInf_le ⟨by omega, w', hw'_Icc, hch', hMw'⟩
        have hR'_le_star : R' ≤ R_star := by
          by_contra hgt
          have hlt : R_star < R' := by omega
          have hpw : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
          have hmem_l₁ := mem_left_of_lt_of_pairwise hpw hL_split hR_in_L hlt
          have := hnone R_star hmem_l₁
          rw [hf_star] at this
          contradiction
        refine ⟨R', w', ?_, by omega, hw'_Icc, hch', hMw'⟩
        simp only [algorithm1ParamSearch, hM0, hM1, ↓reduceIte,
          find_unconstrained_eq_some (by omega : 1 ≤ M), Option.getD_some]
        exact hfindSome

/-- Specific-element exchange step (`\label{app:proof_almost_regular_cw}`): if `A ∈ 𝒢` satisfies
`a ∈ A`, `b ∉ A`, `(A.erase a) ∪ {b} ∉ 𝒢`, and `K_b(𝒢) + 2 ≤ K_a(𝒢)`, then replacing `A` by
`(A.erase a) ∪ {b}` preserves weight `w` and `#𝒢` while decreasing `loadPotential` by at least
`2`. -/
private theorem exchange_potential_step {R w : ℕ} {𝒢 : Finset (Finset (Fin R))}
    (h𝒢 : 𝒢 ⊆ univ.powersetCard w) {a b : Fin R}
    (hload : familyRoundLoad 𝒢 b + 2 ≤ familyRoundLoad 𝒢 a)
    {A : Finset (Fin R)} (hA𝒢 : A ∈ 𝒢) (haA : a ∈ A) (hbA : b ∉ A)
    (hA'𝒢 : (A.erase a ∪ {b}) ∉ 𝒢) :
    let 𝒢' := 𝒢.erase A ∪ {A.erase a ∪ {b}}
    𝒢' ⊆ univ.powersetCard w ∧ #𝒢' = #𝒢 ∧ loadPotential 𝒢' + 2 ≤ loadPotential 𝒢 := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  let A' : Finset (Fin R) := A.erase a ∪ {b}
  let 𝒢' : Finset (Finset (Fin R)) := 𝒢.erase A ∪ {A'}
  have hA'eq : A' = insert b (A.erase a) := by simp [A']
  have h𝒢'eq : 𝒢' = insert A' (𝒢.erase A) := by simp [𝒢']
  have hAw : #A = w := (mem_powersetCard.mp (h𝒢 hA𝒢)).2
  have hbNotErase : b ∉ A.erase a := fun hb ↦ hbA (mem_of_mem_erase hb)
  have hA'card : #A' = w := by
    have h1 : 1 ≤ #A := card_pos.mpr ⟨a, haA⟩
    rw [hA'eq, card_insert_of_notMem hbNotErase, card_erase_of_mem haA]; omega
  have h𝒢'sub : 𝒢' ⊆ univ.powersetCard w := fun S hS ↦ by
    rw [h𝒢'eq] at hS
    rcases mem_insert.mp hS with rfl | hS'
    · exact mem_powersetCard.mpr ⟨subset_univ _, hA'card⟩
    · exact h𝒢 (mem_of_mem_erase hS')
  have hA'notErase : A' ∉ 𝒢.erase A := fun h ↦ hA'𝒢 (mem_of_mem_erase h)
  have h𝒢'card : #𝒢' = #𝒢 := by
    have h1 : 1 ≤ #𝒢 := card_pos.mpr ⟨A, hA𝒢⟩
    rw [h𝒢'eq, card_insert_of_notMem hA'notErase, card_erase_of_mem hA𝒢]; omega
  have hload_rel : ∀ r : Fin R,
      familyRoundLoad 𝒢' r + (if r ∈ A then 1 else 0) =
        familyRoundLoad 𝒢 r + (if r ∈ A' then 1 else 0) := fun r ↦ by
    have h1 : familyRoundLoad 𝒢 r =
        (if r ∈ A then 1 else 0) + ∑ S ∈ 𝒢.erase A, if r ∈ S then 1 else 0 := by
      rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter]
      exact (Finset.add_sum_erase 𝒢 (fun S ↦ if r ∈ S then 1 else 0) hA𝒢).symm
    have h2 : familyRoundLoad 𝒢' r =
        (if r ∈ A' then 1 else 0) + ∑ S ∈ 𝒢.erase A, if r ∈ S then 1 else 0 := by
      rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter, h𝒢'eq]
      exact Finset.sum_insert hA'notErase
    omega
  have haA' : a ∉ A' := by simp [A', hab]
  have hbA' : b ∈ A' := by simp [A']
  have hKa' : familyRoundLoad 𝒢' a = familyRoundLoad 𝒢 a - 1 := by
    have := hload_rel a; split_ifs at this; omega
  have hKb' : familyRoundLoad 𝒢' b = familyRoundLoad 𝒢 b + 1 := by
    have := hload_rel b; split_ifs at this; omega
  have hother : ∀ r : Fin R, r ≠ a → r ≠ b → familyRoundLoad 𝒢' r = familyRoundLoad 𝒢 r := by
    intro r hra hrb
    have hrA' : r ∈ A' ↔ r ∈ A := by simp [A', hra, hrb]
    have := hload_rel r; split_ifs at this <;> simp_all
  have hpot_split : ∀ ℋ : Finset (Finset (Fin R)),
      loadPotential ℋ = familyRoundLoad ℋ a ^ 2 + familyRoundLoad ℋ b ^ 2 +
        ∑ r ∈ (univ.erase a).erase b, familyRoundLoad ℋ r ^ 2 := fun ℋ ↦ by
    rw [loadPotential_apply,
      ← Finset.add_sum_erase univ (fun r ↦ familyRoundLoad ℋ r ^ 2) (mem_univ a),
      ← Finset.add_sum_erase (univ.erase a) (fun r ↦ familyRoundLoad ℋ r ^ 2)
        (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    ring
  have hsum_rest :
      ∑ r ∈ (univ.erase a).erase b, familyRoundLoad 𝒢' r ^ 2 =
        ∑ r ∈ (univ.erase a).erase b, familyRoundLoad 𝒢 r ^ 2 :=
    sum_congr rfl fun r hr ↦ by
      rw [hother r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1]
  have hpot :
      loadPotential 𝒢' + 2 * (familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b - 1) =
        loadPotential 𝒢 := by
    rw [hpot_split 𝒢', hpot_split 𝒢, hsum_rest, hKa', hKb']
    zify [show 1 ≤ familyRoundLoad 𝒢 a by omega,
      show familyRoundLoad 𝒢 b ≤ familyRoundLoad 𝒢 a by omega,
      show 1 ≤ familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b by omega]
    ring
  refine ⟨h𝒢'sub, h𝒢'card, ?_⟩
  have hpos : 2 ≤ 2 * (familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b - 1) := by omega
  dsimp only [𝒢', A'] at hpot ⊢
  linarith

/-- Exchange step for Algorithm 1 (`alg:q1_exchange`): given a constant-weight family `𝒢` whose
peak-to-minimum load difference exceeds `1`, picks max-load round `a`, min-load round `b`, and an
admissible codeword `A ∈ 𝒢` with `a ∈ A`, `b ∉ A`, `(A.erase a) ∪ {b} ∉ 𝒢`, replacing `A` with
`(A.erase a) ∪ {b}`. -/
noncomputable def balanceExchangeStep {R : ℕ} (hR : 1 ≤ R)
    (𝒢 : Finset (Finset (Fin R))) : Finset (Finset (Fin R)) :=
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  let a := (univ.filter fun r ↦ familyRoundLoad 𝒢 r = univ.sup' hne (familyRoundLoad 𝒢)).min'
    (by
      obtain ⟨r, _, hr⟩ := exists_mem_eq_sup' hne (familyRoundLoad 𝒢)
      exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr.symm⟩⟩)
  let b := (univ.filter fun r ↦ familyRoundLoad 𝒢 r = univ.inf' hne (familyRoundLoad 𝒢)).min'
    (by
      obtain ⟨r, _, hr⟩ := exists_mem_eq_inf' hne (familyRoundLoad 𝒢)
      exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr.symm⟩⟩)
  if hgap : familyRoundLoad 𝒢 b + 2 ≤ familyRoundLoad 𝒢 a then
    let cands := 𝒢.filter fun A ↦ a ∈ A ∧ b ∉ A ∧ (A.erase a ∪ {b}) ∉ 𝒢
    if hc : cands.Nonempty then
      let A := Classical.choose hc
      𝒢.erase A ∪ {A.erase a ∪ {b}}
    else 𝒢
  else 𝒢

/-- Properties of a single exchange step `balanceExchangeStep`: preserves weight `w` and family
size, and decreases `loadPotential` by at least `2` whenever the peak-to-minimum load gap is
`≥ 2`. -/
theorem balanceExchangeStep_spec {R w : ℕ} (hR : 1 ≤ R)
    {𝒢 : Finset (Finset (Fin R))} (h𝒢 : 𝒢 ⊆ univ.powersetCard w) :
    let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
    balanceExchangeStep hR 𝒢 ⊆ univ.powersetCard w ∧
      #(balanceExchangeStep hR 𝒢) = #𝒢 ∧
      (univ.inf' hne (familyRoundLoad 𝒢) + 2 ≤ univ.sup' hne (familyRoundLoad 𝒢) →
        loadPotential (balanceExchangeStep hR 𝒢) + 2 ≤ loadPotential 𝒢) := by
  dsimp only [balanceExchangeStep]
  set hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  set maxSet := univ.filter fun r ↦ familyRoundLoad 𝒢 r = univ.sup' hne (familyRoundLoad 𝒢)
  set minSet := univ.filter fun r ↦ familyRoundLoad 𝒢 r = univ.inf' hne (familyRoundLoad 𝒢)
  have hmax_ne : maxSet.Nonempty := by
    obtain ⟨r, _, hr⟩ := exists_mem_eq_sup' hne (familyRoundLoad 𝒢)
    exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr.symm⟩⟩
  have hmin_ne : minSet.Nonempty := by
    obtain ⟨r, _, hr⟩ := exists_mem_eq_inf' hne (familyRoundLoad 𝒢)
    exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr.symm⟩⟩
  set a := maxSet.min' hmax_ne
  set b := minSet.min' hmin_ne
  have ha_eq : familyRoundLoad 𝒢 a = univ.sup' hne (familyRoundLoad 𝒢) :=
    (mem_filter.mp (Finset.min'_mem maxSet hmax_ne)).2
  have hb_eq : familyRoundLoad 𝒢 b = univ.inf' hne (familyRoundLoad 𝒢) :=
    (mem_filter.mp (Finset.min'_mem minSet hmin_ne)).2
  split_ifs with hgap hc
  · have hA_in := Classical.choose_spec hc
    rcases mem_filter.mp hA_in with ⟨hA𝒢, haA, hbA, hA'𝒢⟩
    obtain ⟨hsub, hcard, hpot⟩ := exchange_potential_step h𝒢 hgap hA𝒢 haA hbA hA'𝒢
    exact ⟨hsub, hcard, fun _ ↦ hpot⟩
  · refine ⟨h𝒢, rfl, fun hinf ↦ ?_⟩
    exfalso
    have hload : familyRoundLoad 𝒢 b + 2 ≤ familyRoundLoad 𝒢 a := by omega
    obtain ⟨A₀, hA₀, ha₀, hb₀, hA₀', _⟩ := exchange_step_decreases_loadPotential h𝒢 hload
    exact hc ⟨A₀, mem_filter.mpr ⟨hA₀, ha₀, hb₀, hA₀'⟩⟩
  · refine ⟨h𝒢, rfl, fun hinf ↦ ?_⟩
    exfalso
    exact hgap (by omega)

/-- Well-founded iterative load-balancing exchange loop (`alg:q1_exchange`), terminating by
strict decrease of `loadPotential 𝒢`. -/
noncomputable def balanceLoop {R w : ℕ} (hR : 1 ≤ R)
    (𝒢 : Finset (Finset (Fin R))) (h𝒢 : 𝒢 ⊆ univ.powersetCard w) :
    Finset (Finset (Fin R)) :=
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  if hgap : univ.inf' hne (familyRoundLoad 𝒢) + 2 ≤ univ.sup' hne (familyRoundLoad 𝒢) then
    have hpot : loadPotential (balanceExchangeStep hR 𝒢) < loadPotential 𝒢 := by
      have h2 := (balanceExchangeStep_spec hR h𝒢).2.2 hgap
      omega
    balanceLoop hR (balanceExchangeStep hR 𝒢) (balanceExchangeStep_spec hR h𝒢).1
  else 𝒢
termination_by loadPotential 𝒢
decreasing_by exact hpot

/-- Invariants of `balanceLoop` (`alg:q1_exchange`): preserves weight `w` and family size `#𝒢`,
and terminates with pairwise round-load difference at most `1`. -/
theorem balanceLoop_spec {R w : ℕ} (hR : 1 ≤ R)
    (𝒢 : Finset (Finset (Fin R))) (h𝒢 : 𝒢 ⊆ univ.powersetCard w) :
    balanceLoop hR 𝒢 h𝒢 ⊆ univ.powersetCard w ∧
      #(balanceLoop hR 𝒢 h𝒢) = #𝒢 ∧
      ∀ r₁ r₂ : Fin R,
        familyRoundLoad (balanceLoop hR 𝒢 h𝒢) r₁ ≤
          familyRoundLoad (balanceLoop hR 𝒢 h𝒢) r₂ + 1 := by
  induction hn : loadPotential 𝒢 using Nat.strong_induction_on generalizing 𝒢 with
  | ind n ih =>
    rw [balanceLoop]
    dsimp only
    split_ifs with hgap
    · have hspec := balanceExchangeStep_spec hR h𝒢
      have hpot : loadPotential (balanceExchangeStep hR 𝒢) < n := by
        have h2 := hspec.2.2 hgap
        omega
      obtain ⟨hsub, hcard, hbal⟩ := ih (loadPotential (balanceExchangeStep hR 𝒢)) hpot
        (balanceExchangeStep hR 𝒢) hspec.1 rfl
      exact ⟨hsub, hcard.trans hspec.2.1, hbal⟩
    · refine ⟨h𝒢, rfl, fun r₁ r₂ ↦ ?_⟩
      let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
      have hr₁ := Finset.le_sup' (familyRoundLoad 𝒢) (mem_univ r₁)
      have hr₂ := Finset.inf'_le (familyRoundLoad 𝒢) (mem_univ r₂)
      omega

/-- Complete Algorithm 1 schedule constructor (`alg:q1_exchange`): finds optimal `(R, w)` via
`algorithm1ParamSearch`, selects `M` distinct weight-`w` subsets, balances per-round loads via
`balanceLoop`, and outputs the resulting `R × M` schedule matrix. -/
noncomputable def algorithm1Schedule (M KMax : ℕ) :
    Option ((R : ℕ) × ℕ × Matrix (Fin R) (Fin M) (Fin 2)) :=
  match algorithm1ParamSearch M KMax with
  | none => none
  | some (R, w) =>
    if h : 1 ≤ R ∧ M ≤ R.choose w then
      let layer : Finset (Finset (Fin R)) := (univ : Finset (Fin R)).powersetCard w
      have hlayer : M ≤ #layer := by simpa [layer] using h.2
      let 𝒢₀ := Classical.choose (Finset.exists_subset_card_eq hlayer)
      have h𝒢₀ : 𝒢₀ ⊆ layer ∧ #𝒢₀ = M :=
        Classical.choose_spec (Finset.exists_subset_card_eq hlayer)
      let 𝒢 := balanceLoop h.1 𝒢₀ h𝒢₀.1
      have h𝒢card : Fintype.card 𝒢 = M := by
        simpa [𝒢] using (balanceLoop_spec h.1 𝒢₀ h𝒢₀.1).2.1.trans h𝒢₀.2
      let e : Fin M ≃ {S : Finset (Fin R) // S ∈ 𝒢} :=
        (Fintype.equivFinOfCardEq h𝒢card).symm
      some ⟨R, w, scheduleOfSupports fun j ↦ (e j).1⟩
    else none

/-- Optimality and feasibility of `algorithm1Schedule` (`alg:q1_exchange`): for any `1 ≤ KMax`,
Algorithm 1 succeeds and returns `(R, w, X)` attaining `R = constantWeightMinRounds M KMax` with
constant codeword weight `w`, bidirectional feasibility, per-round load `≤ KMax`, and minimax
optimal peak load `⌈M * w / R⌉`. -/
theorem algorithm1Schedule_spec {M KMax : ℕ} (hK : 1 ≤ KMax) :
    ∃ R w : ℕ, ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      algorithm1Schedule M KMax = some ⟨R, w, X⟩ ∧
      R = constantWeightMinRounds M KMax ∧
      w ∈ Icc 1 R ∧
      IsConstantWeight w X ∧
      IsBidirectionallyFeasible X ∧
      (∀ r : Fin R, roundLoad X r ≤ KMax) ∧
      ∀ hne : (univ : Finset (Fin R)).Nonempty,
        univ.sup' hne (roundLoad X) = (M * w + R - 1) / R := by
  obtain ⟨R, w, hsearch, hR_opt, hw_Icc, hchoose, hMw⟩ := algorithm1ParamSearch_spec (M := M) hK
  have hR1 : 1 ≤ R := le_trans (mem_Icc.mp hw_Icc).1 (mem_Icc.mp hw_Icc).2
  have hcond : 1 ≤ R ∧ M ≤ R.choose w := ⟨hR1, hchoose⟩
  let layer : Finset (Finset (Fin R)) := (univ : Finset (Fin R)).powersetCard w
  have hlayer : M ≤ #layer := by simpa [layer] using hchoose
  let 𝒢₀ := Classical.choose (Finset.exists_subset_card_eq hlayer)
  have h𝒢₀ : 𝒢₀ ⊆ layer ∧ #𝒢₀ = M := Classical.choose_spec (Finset.exists_subset_card_eq hlayer)
  let 𝒢 := balanceLoop hR1 𝒢₀ h𝒢₀.1
  have hspec := balanceLoop_spec hR1 𝒢₀ h𝒢₀.1
  have h𝒢card : Fintype.card 𝒢 = M := by simpa [𝒢] using hspec.2.1.trans h𝒢₀.2
  let e : Fin M ≃ {S : Finset (Fin R) // S ∈ 𝒢} := (Fintype.equivFinOfCardEq h𝒢card).symm
  let A : Fin M → Finset (Fin R) := fun j ↦ (e j).1
  let X : Matrix (Fin R) (Fin M) (Fin 2) := scheduleOfSupports A
  have hA_inj : Function.Injective A := Subtype.val_injective.comp e.injective
  have hA_card : ∀ j : Fin M, #(A j) = w := fun j ↦ (mem_powersetCard.mp (hspec.1 (e j).2)).2
  have himg : univ.image A = 𝒢 := by
    ext S
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp [A]⟩⟩
  have hload_eq : roundLoad X = familyRoundLoad 𝒢 := by
    ext r
    rw [roundLoad_scheduleOfSupports_eq_familyRoundLoad hA_inj r, himg]
  have hpeak : ∀ hne : (univ : Finset (Fin R)).Nonempty,
      univ.sup' hne (roundLoad X) = (M * w + R - 1) / R := by
    intro hne
    rw [hload_eq]
    exact max_familyRoundLoad_eq_ceil_div_of_almost_regular hR1 hspec.1
      (hspec.2.1.trans h𝒢₀.2) hspec.2.2
  refine ⟨R, w, X, ?_, hR_opt, hw_Icc, ?_, ?_, ?_, hpeak⟩
  · simp [algorithm1Schedule, hsearch, hcond, 𝒢₀, 𝒢, e, A, X]
  · rw [isConstantWeight_iff]
    intro j
    rw [codewordSupport_nodeCodeword_scheduleOfSupports]
    exact hA_card j
  · exact isBidirectionallyFeasible_scheduleOfSupports_of_const_card hA_inj hA_card
  · intro r
    let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR1⟩, mem_univ _⟩
    have hle_sup := Finset.le_sup' (roundLoad X) (mem_univ r)
    rw [hpeak hne] at hle_sup
    have hceil_le : (M * w + R - 1) / R ≤ KMax := by
      have hadd : M * w + R - 1 = M * w + (R - 1) := by omega
      have hmul : (KMax + 1) * R = KMax * R + (R - 1) + 1 := by zify [hR1]; ring
      rw [hadd, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hR1, hmul]
      nlinarith [mul_comm R KMax]
    omega

end Papers.arxiv_2609_33753

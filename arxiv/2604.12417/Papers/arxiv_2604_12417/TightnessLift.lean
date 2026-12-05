module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.Greedy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 1): Additive-to-Submodular Lifting (`lem:additive-app`)

This module formalizes Lemma B.1 (`lem:additive-app`, `main.tex:847-879`) of Kimon Boehmer,
*Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- `lem_additive_app`: lifts any positive-weight additive instance `(P, J, modularSum w)` admitting
  an allocation of value `≥ 3 - δ` omitting an item `j₀` whose greedy runs above `2 + δ` allocate
  all items into a single monotone weighted-coverage (`weightedCoverage`) submodular instance
  `(P', J', f')` with `optMin ≥ 5` on which Algorithm 1 can achieve at most `2 + δ` for **every**
  threshold `τ > 0` (approximation ratio at most `(2 + δ) / 5`).
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Prefix-Preserving Greedy Trace Extension -/

section PrefixExtension

variable {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]

omit [Fintype P] [Fintype J] in
private theorem bundleAt_append_of_le (init : P ↪ J) (steps tail : List (J × P))
    (t : ℕ) (ht : t ≤ steps.length) (p : P) :
    bundleAt init (steps ++ tail) t p = bundleAt init steps t p := by
  induction t with
  | zero => rw [bundleAt_zero, bundleAt_zero]
  | succ t ih =>
    have hlt : t < steps.length := Nat.lt_of_succ_le ht
    have hlt' : t < (steps ++ tail).length := by simp; omega
    rw [bundleAt_succ init (steps ++ tail) t hlt' p, bundleAt_succ init steps t hlt p,
      List.getElem_append_left hlt, ih (Nat.le_of_lt hlt)]

omit [DecidableEq P] [Fintype J] in
private theorem allocatedAt_append_of_le (init : P ↪ J) (steps tail : List (J × P))
    (t : ℕ) (ht : t ≤ steps.length) :
    allocatedAt init (steps ++ tail) t = allocatedAt init steps t := by
  induction t with
  | zero => rw [allocatedAt_zero, allocatedAt_zero]
  | succ t ih =>
    have hlt : t < steps.length := Nat.lt_of_succ_le ht
    have hlt' : t < (steps ++ tail).length := by simp; omega
    rw [allocatedAt_succ init (steps ++ tail) t hlt', allocatedAt_succ init steps t hlt,
      List.getElem_append_left hlt, ih (Nat.le_of_lt hlt)]

/-- Extends any valid prefix of Phase-2 greedy steps to a complete terminating `GreedyTrace`
without altering the prefix. -/
private theorem extend_greedy_prefix (f : Finset J → ℝ) (τ : ℝ) (init : P ↪ J)
    (htop : ∀ (p : P) (j : J), j ∉ Finset.univ.image init → f {j} ≤ f {init p})
    (steps : List (J × P))
    (hfresh : ∀ t : Fin steps.length, steps[t.1].1 ∉ allocatedAt init steps t.1)
    (helig : ∀ t : Fin steps.length, f (bundleAt init steps t.1 steps[t.1].2) < τ)
    (hmax : ∀ (t : Fin steps.length) (j : J) (p : P),
      j ∉ allocatedAt init steps t.1 → f (bundleAt init steps t.1 p) < τ →
      marginalGain f (bundleAt init steps t.1 p) j ≤
        marginalGain f (bundleAt init steps t.1 steps[t.1].2) steps[t.1].1)
    (hcard : Fintype.card P + steps.length ≤ Fintype.card J) :
    ∃ T : GreedyTrace P J f τ (Fintype.card J),
      T.init = init ∧
      steps.length ≤ T.steps.length ∧
      (∀ t ≤ steps.length, allocatedAt T.init T.steps t = allocatedAt init steps t) ∧
      (∀ t ≤ steps.length, ∀ p, bundleAt T.init T.steps t p = bundleAt init steps t p) := by
  suffices h : ∀ r : ℕ, ∀ cur : List (J × P),
      Fintype.card J - (Fintype.card P + cur.length) = r →
      (∀ t : Fin cur.length, cur[t.1].1 ∉ allocatedAt init cur t.1) →
      (∀ t : Fin cur.length, f (bundleAt init cur t.1 cur[t.1].2) < τ) →
      (∀ (t : Fin cur.length) (j : J) (p : P),
        j ∉ allocatedAt init cur t.1 → f (bundleAt init cur t.1 p) < τ →
        marginalGain f (bundleAt init cur t.1 p) j ≤
          marginalGain f (bundleAt init cur t.1 cur[t.1].2) cur[t.1].1) →
      Fintype.card P + cur.length ≤ Fintype.card J →
      ∃ T : GreedyTrace P J f τ (Fintype.card J),
        T.init = init ∧
        cur.length ≤ T.steps.length ∧
        (∀ t ≤ cur.length, allocatedAt T.init T.steps t = allocatedAt init cur t) ∧
        (∀ t ≤ cur.length, ∀ p, bundleAt T.init T.steps t p = bundleAt init cur t p) from
    h (Fintype.card J - (Fintype.card P + steps.length)) steps rfl hfresh helig hmax hcard
  intro r
  induction r with
  | zero =>
    intro cur hr hfr hel hmx hcd
    exact ⟨⟨init, htop, cur, hfr, hel, hmx, hcd, Or.inl (by omega)⟩,
      rfl, le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | succ r ih =>
    intro cur hr hfr hel hmx hcd
    by_cases hall : ∀ j : J, j ∈ allocatedAt init cur cur.length
    · exact ⟨⟨init, htop, cur, hfr, hel, hmx, hcd, Or.inr (Or.inl hall)⟩,
        rfl, le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    · by_cases hdone : ∀ p : P, τ ≤ f (bundleAt init cur cur.length p)
      · exact ⟨⟨init, htop, cur, hfr, hel, hmx, hcd, Or.inr (Or.inr hdone)⟩,
          rfl, le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      · push Not at hall hdone
        obtain ⟨j₀, hj₀⟩ := hall
        obtain ⟨p₀, hp₀⟩ := hdone
        let remJ := Finset.univ.filter fun j : J ↦ j ∉ allocatedAt init cur cur.length
        let eligP := Finset.univ.filter fun p : P ↦ f (bundleAt init cur cur.length p) < τ
        have hne : (remJ ×ˢ eligP).Nonempty :=
          ⟨(j₀, p₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩⟩
        obtain ⟨⟨jstar, pstar⟩, hjp_mem, hjp_max⟩ := Finset.exists_max_image (remJ ×ˢ eligP)
          (fun s : J × P ↦ marginalGain f (bundleAt init cur cur.length s.2) s.1) hne
        have hjstar_fresh : jstar ∉ allocatedAt init cur cur.length :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hjp_mem).1).2
        have hpstar_elig : f (bundleAt init cur cur.length pstar) < τ :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hjp_mem).2).2
        let cur1 : List (J × P) := cur ++ [(jstar, pstar)]
        have hlen1 : cur1.length = cur.length + 1 := by simp [cur1]
        have hfr1 : ∀ t : Fin cur1.length, cur1[t.1].1 ∉ allocatedAt init cur1 t.1 := by
          intro t
          by_cases ht : t.1 < cur.length
          · rw [allocatedAt_append_of_le init cur [(jstar, pstar)] t.1 (Nat.le_of_lt ht),
              List.getElem_append_left ht]
            exact hfr ⟨t.1, ht⟩
          · have hteq : t.1 = cur.length := by omega
            have hget : cur1[t.1] = (jstar, pstar) := by simp [cur1, hteq]
            rw [hget, hteq, allocatedAt_append_of_le init cur [(jstar, pstar)] cur.length le_rfl]
            exact hjstar_fresh
        have hel1 : ∀ t : Fin cur1.length, f (bundleAt init cur1 t.1 cur1[t.1].2) < τ := by
          intro t
          by_cases ht : t.1 < cur.length
          · rw [List.getElem_append_left ht,
              bundleAt_append_of_le init cur [(jstar, pstar)] t.1 (Nat.le_of_lt ht)]
            exact hel ⟨t.1, ht⟩
          · have hteq : t.1 = cur.length := by omega
            have hget : cur1[t.1] = (jstar, pstar) := by simp [cur1, hteq]
            rw [hget, hteq, bundleAt_append_of_le init cur [(jstar, pstar)] cur.length le_rfl]
            exact hpstar_elig
        have hmx1 : ∀ (t : Fin cur1.length) (j : J) (p : P),
            j ∉ allocatedAt init cur1 t.1 → f (bundleAt init cur1 t.1 p) < τ →
            marginalGain f (bundleAt init cur1 t.1 p) j ≤
              marginalGain f (bundleAt init cur1 t.1 cur1[t.1].2) cur1[t.1].1 := by
          intro t j p hj hp
          by_cases ht : t.1 < cur.length
          · rw [List.getElem_append_left ht,
              bundleAt_append_of_le init cur [(jstar, pstar)] t.1 (Nat.le_of_lt ht),
              bundleAt_append_of_le init cur [(jstar, pstar)] t.1 (Nat.le_of_lt ht)]
            rw [allocatedAt_append_of_le init cur [(jstar, pstar)] t.1 (Nat.le_of_lt ht)] at hj
            rw [bundleAt_append_of_le init cur [(jstar, pstar)] t.1 (Nat.le_of_lt ht)] at hp
            exact hmx ⟨t.1, ht⟩ j p hj hp
          · have hteq : t.1 = cur.length := by omega
            have hget : cur1[t.1] = (jstar, pstar) := by simp [cur1, hteq]
            rw [hget, hteq, bundleAt_append_of_le init cur [(jstar, pstar)] cur.length le_rfl,
              bundleAt_append_of_le init cur [(jstar, pstar)] cur.length le_rfl]
            rw [hteq, allocatedAt_append_of_le init cur [(jstar, pstar)] cur.length le_rfl] at hj
            rw [hteq, bundleAt_append_of_le init cur [(jstar, pstar)] cur.length le_rfl] at hp
            exact hjp_max (j, p) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
        obtain ⟨T, hTinit, hTlen, hTal, hTbun⟩ := ih cur1 (by omega) hfr1 hel1 hmx1 (by omega)
        refine ⟨T, hTinit, by omega, fun t ht ↦ ?_, fun t ht p ↦ ?_⟩
        · rw [hTal t (by omega), allocatedAt_append_of_le init cur [(jstar, pstar)] t ht]
        · rw [hTbun t (by omega) p, bundleAt_append_of_le init cur [(jstar, pstar)] t ht p]

end PrefixExtension

/-! ### Lemma B.1 (`lem:additive-app`, `main.tex:847-879`) -/

section AdditiveLifting

/-- Coverage map for the lifted weighted-coverage instance in Lemma B.1. -/
private def liftCover {P J : Type*} [DecidableEq J] (K N : ℕ) :
    ((Fin K × J) ⊕ Option (Fin K × P × Fin N)) → Finset ((Fin K × J) ⊕ Fin N)
  | Sum.inl cj => {Sum.inl cj}
  | Sum.inr none => Finset.univ.image Sum.inr
  | Sum.inr (some (_, _, i)) => {Sum.inr i}

/-- Universe-element weights for the lifted weighted-coverage instance in Lemma B.1. -/
private def liftWeight {J : Type*} (K N : ℕ) (w : J → ℝ) (s' : ℝ) :
    ((Fin K × J) ⊕ Fin N) → ℝ
  | Sum.inl (_, j) => w j
  | Sum.inr _ => s'

/-- Tight-threshold helper: from complete additive greedy runs at every threshold `> 2 + δ`,
obtain at any `τ > 2 + δ` a complete additive greedy trace whose non-Phase-1 items all have weight
`≤ 2 + δ`. -/
private theorem tight_additive_trace {P J : Type*} [Fintype P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {w : J → ℝ} (hw_pos : ∀ j : J, 0 < w j) {δ τ : ℝ}
    (hτ : 2 + δ < τ)
    (hgreedy : ∀ τ' : ℝ, 2 + δ < τ' →
      ∃ T : GreedyTrace P J (modularSum w) τ' (Fintype.card J), T.toAllocation.IsComplete) :
    ∃ T : GreedyTrace P J (modularSum w) τ (Fintype.card J),
      T.toAllocation.IsComplete ∧
      ∀ j : J, j ∉ Finset.univ.image T.init → w j ≤ 2 + δ := by
  let bigSet : Finset J := Finset.univ.filter fun j ↦ 2 + δ < w j
  let ε : ℝ := if h : bigSet.Nonempty then
      min ((τ - (2 + δ)) / 2) ((bigSet.inf' h fun j ↦ w j - (2 + δ)) / 2)
    else (τ - (2 + δ)) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · refine lt_min (by linarith) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]
      intro j hj
      linarith [(Finset.mem_filter.mp hj).2]
    · linarith
  have hε_lt_τ : 2 + δ + ε < τ := by
    have hle : ε ≤ (τ - (2 + δ)) / 2 := by
      dsimp only [ε]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    linarith
  obtain ⟨T₀, hT₀_comp⟩ := hgreedy (2 + δ + ε) (by linarith)
  have houtside : ∀ j : J, j ∉ Finset.univ.image T₀.init → w j ≤ 2 + δ := by
    intro j hj_not_init
    have hj_alloc : j ∈ T₀.toAllocation.allocated := by
      rw [PartialAllocation.isComplete_iff_allocated_eq_univ.mp hT₀_comp]
      exact Finset.mem_univ j
    obtain ⟨p, hp⟩ := PartialAllocation.mem_allocated.mp hj_alloc
    rcases T₀.mem_bundle_iff.mp hp with rfl | ⟨t, ht⟩
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hj_not_init
    · have hp_elig : modularSum w (bundleAt T₀.init T₀.steps t.1 T₀.steps[t.1].2) < 2 + δ + ε :=
        T₀.step_elig t
      have hinit_sub : {T₀.init T₀.steps[t.1].2} ⊆
          bundleAt T₀.init T₀.steps t.1 T₀.steps[t.1].2 := by
        have := bundleAt_mono T₀.init T₀.steps (Nat.zero_le t.1) T₀.steps[t.1].2
        rwa [bundleAt_zero] at this
      have hinit_lt : w (T₀.init T₀.steps[t.1].2) < 2 + δ + ε := by
        have hm := monotone_modularSum (fun x ↦ (hw_pos x).le) hinit_sub
        simpa [modularSum] using lt_of_le_of_lt hm hp_elig
      have hwj_lt : w j < 2 + δ + ε :=
        lt_of_le_of_lt (by simpa [modularSum] using T₀.init_top T₀.steps[t.1].2 j hj_not_init)
          hinit_lt
      by_contra hgt
      have hj_big : j ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩
      have hne_big : bigSet.Nonempty := ⟨j, hj_big⟩
      have hε_le : ε ≤ (w j - (2 + δ)) / 2 := by
        dsimp only [ε]
        rw [dite_eq_left_of_eq_true (eq_true hne_big)]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
          (Finset.inf'_le (fun x : J ↦ w x - (2 + δ)) hj_big) (by norm_num))
      linarith
  let T_tau : GreedyTrace P J (modularSum w) τ (Fintype.card J) :=
    { init := T₀.init
      init_top := T₀.init_top
      steps := T₀.steps
      step_fresh := T₀.step_fresh
      step_elig := fun t ↦ (T₀.step_elig t).trans hε_lt_τ
      step_max := fun t j p hj _ ↦ by
        have hmg : ∀ (S : Finset J) (x : J),
            marginalGain (modularSum w) S x = if x ∈ S then 0 else w x := fun S x ↦ by
          unfold marginalGain modularSum
          by_cases hx : x ∈ S
          · simp [Finset.insert_eq_of_mem hx, hx]
          · simp [Finset.sum_insert hx, hx]
        have hj_not_p : j ∉ bundleAt T₀.init T₀.steps t.1 p := fun hm ↦
          hj ((mem_allocatedAt_iff T₀.init T₀.steps t.1 j).mpr ⟨p, hm⟩)
        have hstep_not : T₀.steps[t.1].1 ∉ bundleAt T₀.init T₀.steps t.1 T₀.steps[t.1].2 :=
          fun hm ↦ T₀.step_fresh t ((mem_allocatedAt_iff T₀.init T₀.steps t.1 _).mpr ⟨_, hm⟩)
        have h0 := T₀.step_max t j T₀.steps[t.1].2 hj (T₀.step_elig t)
        have hj_not_r : j ∉ bundleAt T₀.init T₀.steps t.1 T₀.steps[t.1].2 := fun hm ↦
          hj ((mem_allocatedAt_iff T₀.init T₀.steps t.1 j).mpr ⟨_, hm⟩)
        rw [hmg, hmg, ite_eq_right hj_not_p, ite_eq_right hstep_not]
        rw [hmg, hmg, ite_eq_right hj_not_r, ite_eq_right hstep_not] at h0
        exact h0
      card_le := T₀.card_le
      terminated := Or.inr (Or.inl fun j ↦ by
        rw [← T₀.toAllocation_allocated,
          PartialAllocation.isComplete_iff_allocated_eq_univ.mp hT₀_comp]
        exact Finset.mem_univ j) }
  have hcomp_tau : T_tau.toAllocation.IsComplete := by
    rw [PartialAllocation.isComplete_iff_allocated_eq_univ]
    ext j
    simp only [Finset.mem_univ, iff_true, GreedyTrace.toAllocation_allocated]
    change j ∈ allocatedAt T₀.init T₀.steps T₀.steps.length
    rw [← T₀.toAllocation_allocated,
      PartialAllocation.isComplete_iff_allocated_eq_univ.mp hT₀_comp]
    exact Finset.mem_univ j
  exact ⟨T_tau, hcomp_tau, houtside⟩

/-- Parallel-simulation helper for Case 2 (`2 + δ < τ`) of Lemma B.1. -/
private theorem lem_additive_app_gt {P J : Type*} [Fintype P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {w : J → ℝ} (hw_pos : ∀ j : J, 0 < w j)
    {δ s' τ : ℝ} {K N : ℕ} (hK_pos : 0 < K) (hN_pos : 0 < N)
    (hs'_pos : 0 < s') (hs'_le : ∀ j : J, s' ≤ w j) (hN_mul_s' : (N : ℝ) * s' = 2 + δ)
    (T₀ : GreedyTrace P J (modularSum w) τ (Fintype.card J))
    (hT₀_comp : T₀.toAllocation.IsComplete)
    (houtside : ∀ j : J, j ∉ Finset.univ.image T₀.init → w j ≤ 2 + δ) :
    let f' := weightedCoverage (liftCover (P := P) (J := J) K N) (liftWeight K N w s')
    ∃ T' : GreedyTrace (Option (Fin K × P)) ((Fin K × J) ⊕ Option (Fin K × P × Fin N)) f' τ
        (Fintype.card ((Fin K × J) ⊕ Option (Fin K × P × Fin N))),
      T'.toAllocation.fMin f' ≤ 2 + δ := by
  intro f'
  let P' := Option (Fin K × P)
  let J' := (Fin K × J) ⊕ Option (Fin K × P × Fin N)
  let U := (Fin K × J) ⊕ Fin N
  have huW_nonneg : ∀ u : U, 0 ≤ liftWeight K N w s' u := fun u ↦ by
    rcases u with ⟨_, j⟩ | i
    · exact (hw_pos j).le
    · exact hs'_pos.le
  have hf'_sub : IsSubmodular f' := isSubmodular_weightedCoverage _ huW_nonneg
  have hf'_mono : Monotone f' := monotone_weightedCoverage _ huW_nonneg
  have hf'_0 : f' ∅ = 0 := weightedCoverage_empty _ _
  have hf'_singleton_inl : ∀ cj : Fin K × J, f' {Sum.inl cj} = w cj.2 := fun ⟨c, j⟩ ↦ by
    simp [f', weightedCoverage, liftCover, liftWeight]
  have hf'_singleton_zStar : f' {Sum.inr none} = 2 + δ := by
    simp only [f', weightedCoverage, Finset.singleton_biUnion, liftCover]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    simp [liftWeight, hN_mul_s']
  have hf'_singleton_z : ∀ cpi : Fin K × P × Fin N, f' {Sum.inr (some cpi)} = s' :=
    fun ⟨c, p, i⟩ ↦ by simp [f', weightedCoverage, liftCover, liftWeight]
  have hmg_inl : ∀ (S : Finset J') (cj : Fin K × J),
      marginalGain f' S (Sum.inl cj) = if Sum.inl cj ∈ S then 0 else w cj.2 := by
    intro S ⟨c, j⟩
    by_cases hmem : Sum.inl (c, j) ∈ S
    · rw [ite_eq_left hmem, marginalGain_of_mem hmem]
    · rw [ite_eq_right hmem]
      have hnotU : (Sum.inl (c, j) : U) ∉ S.biUnion (liftCover K N) := by
        intro hu
        obtain ⟨x, hxS, hxU⟩ := Finset.mem_biUnion.mp hu
        rcases x with ⟨c', j'⟩ | (_ | ⟨c', p', i'⟩)
        · simp only [liftCover, Finset.mem_singleton] at hxU
          cases hxU
          exact hmem hxS
        · simp [liftCover] at hxU
        · simp [liftCover] at hxU
      unfold marginalGain f' weightedCoverage
      rw [Finset.biUnion_insert,
        show liftCover (P := P) K N (Sum.inl (c, j)) = {Sum.inl (c, j)} from rfl,
        Finset.singleton_union, Finset.sum_insert hnotU]
      simp only [liftWeight]
      ring
  have hmg_z_le : ∀ (S : Finset J') (cpi : Fin K × P × Fin N),
      marginalGain f' S (Sum.inr (some cpi)) ≤ s' := fun S cpi ↦ by
    have h := hf'_sub.marginalGain_le_of_monotone hf'_mono (Sum.inr (some cpi))
      (Finset.empty_subset S)
    rw [marginalGain_empty_of_map_empty hf'_0, hf'_singleton_z] at h
    exact h
  have hf'_inr_bound : ∀ S : Finset J',
      (∀ x ∈ S, ∃ y, x = Sum.inr y) → f' S ≤ 2 + δ := by
    intro S hS
    have hsub : S.biUnion (liftCover K N) ⊆ Finset.univ.image Sum.inr := by
      intro u hu
      obtain ⟨x, hxS, hxu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨y, rfl⟩ := hS x hxS
      rcases y with _ | ⟨c, p, i⟩
      · simpa [liftCover] using hxu
      · simp only [liftCover, Finset.mem_singleton] at hxu
        subst hxu
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    calc f' S = ∑ u ∈ S.biUnion (liftCover K N), liftWeight K N w s' u := rfl
      _ ≤ ∑ u ∈ Finset.univ.image Sum.inr, liftWeight K N w s' u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ huW_nonneg u
      _ = 2 + δ := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
          simp [liftWeight, hN_mul_s']
  let init' : P' ↪ J' :=
    ⟨fun p' ↦ match p' with
        | none => Sum.inr none
        | some (c, p) => Sum.inl (c, T₀.init p),
      fun a b heq ↦ by
        rcases a with _ | ⟨c₁, p₁⟩ <;> rcases b with _ | ⟨c₂, p₂⟩
        · rfl
        · cases heq
        · cases heq
        · injection heq with hp
          have hc : c₁ = c₂ := congrArg Prod.fst hp
          have hpe : p₁ = p₂ := T₀.init.injective (congrArg Prod.snd hp)
          rw [hc, hpe]⟩
  have hinit'_top : ∀ (p' : P') (x : J'),
      x ∉ Finset.univ.image init' → f' {x} ≤ f' {init' p'} := by
    intro p' x hx
    rcases x with ⟨c, j⟩ | (_ | ⟨c, r, i⟩)
    · have hj_not : j ∉ Finset.univ.image T₀.init := by
        intro hmem
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
        exact hx (Finset.mem_image.mpr ⟨some (c, q), Finset.mem_univ _, rfl⟩)
      rw [hf'_singleton_inl]
      rcases p' with _ | ⟨c', q'⟩
      · rw [show init' none = Sum.inr none from rfl, hf'_singleton_zStar]
        exact houtside j hj_not
      · rw [show init' (some (c', q')) = Sum.inl (c', T₀.init q') from rfl, hf'_singleton_inl]
        simpa [modularSum] using T₀.init_top q' j hj_not
    · exact absurd (Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩) hx
    · rw [hf'_singleton_z]
      rcases p' with _ | ⟨c', q'⟩
      · rw [show init' none = Sum.inr none from rfl, hf'_singleton_zStar, ← hN_mul_s']
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        nlinarith
      · rw [show init' (some (c', q')) = Sum.inl (c', T₀.init q') from rfl, hf'_singleton_inl]
        exact hs'_le _
  let parSteps : List (J' × P') :=
    List.ofFn fun idx : Fin (T₀.steps.length * K) ↦
      let t : ℕ := idx.1 / K
      let c : Fin K := ⟨idx.1 % K, Nat.mod_lt idx.1 hK_pos⟩
      have ht : t < T₀.steps.length :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (mul_comm _ _))
      (Sum.inl (c, T₀.steps[t].1), some (c, T₀.steps[t].2))
  have hpar_len : parSteps.length = T₀.steps.length * K := by simp [parSteps]
  have hpar_get : ∀ (idx : ℕ) (hidx : idx < parSteps.length),
      let t := idx / K
      let c : Fin K := ⟨idx % K, Nat.mod_lt idx hK_pos⟩
      have ht : t < T₀.steps.length :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hpar_len ▸ hidx) (mul_comm _ _))
      parSteps[idx]'hidx = (Sum.inl (c, T₀.steps[t].1), some (c, T₀.steps[t].2)) := by
    intro idx hidx
    simp [parSteps]
  have hpar_bundle_none : ∀ m ≤ parSteps.length,
      bundleAt init' parSteps m none = {Sum.inr none} := by
    intro m
    induction m with
    | zero => intro _; rw [bundleAt_zero]; rfl
    | succ m ih =>
      intro hm
      have hlt : m < parSteps.length := Nat.lt_of_succ_le hm
      rw [bundleAt_succ init' parSteps m hlt none, hpar_get m hlt]
      simp [ih (Nat.le_of_lt hlt)]
  have hpar_bundle_some : ∀ m ≤ parSteps.length, ∀ (c : Fin K) (p : P),
      bundleAt init' parSteps m (some (c, p)) =
        (bundleAt T₀.init T₀.steps (if c.1 < m % K then m / K + 1 else m / K) p).image
          (fun j ↦ Sum.inl (c, j)) := by
    intro m
    induction m with
    | zero =>
      intro _ c p
      simp only [Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.zero_div]
      rw [bundleAt_zero, bundleAt_zero]
      change {Sum.inl (c, T₀.init p)} = _
      simp
    | succ m ih =>
      intro hm c p
      have hlt : m < parSteps.length := Nat.lt_of_succ_le hm
      have ht : m / K < T₀.steps.length :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hpar_len ▸ hlt) (mul_comm _ _))
      rw [bundleAt_succ init' parSteps m hlt (some (c, p)), hpar_get m hlt, ih (Nat.le_of_lt hlt)]
      have hstep_div :
          (if c.1 < (m + 1) % K then (m + 1) / K + 1 else (m + 1) / K) =
            if c.1 = m % K then m / K + 1 else (if c.1 < m % K then m / K + 1 else m / K) := by
        by_cases hwrap : m % K + 1 = K
        · have hmod : (m + 1) % K = 0 := by
            have h1 : m + 1 = K * (m / K + 1) := by
              have hdm := Nat.div_add_mod m K
              linarith
            rw [h1, Nat.mul_mod_right]
          have hdiv : (m + 1) / K = m / K + 1 := by
            have h1 := Nat.div_add_mod m K
            have h2 := Nat.div_add_mod (m + 1) K
            rw [hmod] at h2
            have : K * ((m + 1) / K) = K * (m / K + 1) := by nlinarith
            exact Nat.eq_of_mul_eq_mul_left hK_pos this
          have hc_lt : c.1 < K := c.2
          by_cases hce : c.1 = m % K
          · simp [hmod, hdiv, hce]
          · have hcl : c.1 < m % K := by omega
            simp [hmod, hdiv, hce, hcl]
        · have hmod : (m + 1) % K = m % K + 1 := by
            have hltK : m % K + 1 < K := by
              have := Nat.mod_lt m hK_pos
              omega
            have h1 : m + 1 = K * (m / K) + (m % K + 1) := by
              have hdm := Nat.div_add_mod m K
              linarith
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hltK]
          have hdiv : (m + 1) / K = m / K := by
            have h1 := Nat.div_add_mod m K
            have h2 := Nat.div_add_mod (m + 1) K
            rw [hmod] at h2
            have : K * ((m + 1) / K) = K * (m / K) := by nlinarith
            exact Nat.eq_of_mul_eq_mul_left hK_pos this
          by_cases hce : c.1 = m % K
          · simp [hmod, hdiv, hce]
          · by_cases hcl : c.1 < m % K
            · have hcl' : c.1 < m % K + 1 := by omega
              simp [hmod, hdiv, hce, hcl, hcl']
            · have hcl' : ¬ (c.1 < m % K + 1) := by omega
              simp [hmod, hdiv, hce, hcl, hcl']
      rw [hstep_div]
      by_cases hce : (⟨m % K, Nat.mod_lt m hK_pos⟩ : Fin K) = c
      · have hce_val : c.1 = m % K := (congrArg Fin.val hce).symm
        simp only [hce_val, lt_irrefl, ↓reduceIte]
        by_cases hpe : T₀.steps[m / K].2 = p
        · have hpair_eq : some (⟨m % K, Nat.mod_lt m hK_pos⟩, T₀.steps[m / K].2) =
              some (c, p) := by rw [hce, hpe]
          rw [ite_eq_left hpair_eq, hce, bundleAt_succ T₀.init T₀.steps (m / K) ht p,
            ite_eq_left hpe, Finset.image_insert]
        · have hpair_ne : some (⟨m % K, Nat.mod_lt m hK_pos⟩, T₀.steps[m / K].2) ≠
              some (c, p) := by
            intro h; injection h with hp; exact hpe (congrArg Prod.snd hp)
          rw [ite_eq_right hpair_ne, bundleAt_succ T₀.init T₀.steps (m / K) ht p,
            ite_eq_right hpe]
      · have hce_val : c.1 ≠ m % K := fun h ↦ hce (Fin.ext h.symm)
        have hpair_ne : some (⟨m % K, Nat.mod_lt m hK_pos⟩, T₀.steps[m / K].2) ≠
            some (c, p) := by
          intro h; injection h with hp; exact hce (congrArg Prod.fst hp)
        simp only [hce_val, ↓reduceIte, ite_eq_right hpair_ne]
  have hf'_image_inl : ∀ (c : Fin K) (S : Finset J),
      f' (S.image fun j ↦ Sum.inl (c, j)) = modularSum w S := by
    intro c S
    have hbi : (S.image fun j ↦ (Sum.inl (c, j) : J')).biUnion (liftCover K N) =
        S.image fun j ↦ (Sum.inl (c, j) : U) := by
      ext u; simp [liftCover, eq_comm]
    change ∑ u ∈ (S.image fun j ↦ (Sum.inl (c, j) : J')).biUnion (liftCover K N),
        liftWeight K N w s' u = ∑ j ∈ S, w j
    rw [hbi, Finset.sum_image (fun a _ b _ h ↦ by injection h with hp; exact congrArg Prod.snd hp)]
    rfl
  have hpar_alloc_inl : ∀ m ≤ parSteps.length, ∀ (c : Fin K) (j : J),
      Sum.inl (c, j) ∈ allocatedAt init' parSteps m ↔
        j ∈ allocatedAt T₀.init T₀.steps (if c.1 < m % K then m / K + 1 else m / K) := by
    intro m hm c j
    rw [mem_allocatedAt_iff, mem_allocatedAt_iff]
    constructor
    · rintro ⟨p', hp'⟩
      rcases p' with _ | ⟨c', q⟩
      · rw [hpar_bundle_none m hm] at hp'; simp at hp'
      · rw [hpar_bundle_some m hm c' q] at hp'
        obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hp'
        injection heq with hp
        cases congrArg Prod.fst hp
        cases congrArg Prod.snd hp
        exact ⟨q, hj'⟩
    · rintro ⟨q, hq⟩
      refine ⟨some (c, q), ?_⟩
      rw [hpar_bundle_some m hm c q]
      exact Finset.mem_image_of_mem _ hq
  have hpar_fresh : ∀ m : Fin parSteps.length,
      parSteps[m.1].1 ∉ allocatedAt init' parSteps m.1 := by
    intro m
    rw [hpar_get m.1 m.2]
    dsimp only
    rw [hpar_alloc_inl m.1 (Nat.le_of_lt m.2)]
    simp only [lt_irrefl, ↓reduceIte]
    have ht : m.1 / K < T₀.steps.length :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hpar_len ▸ m.2) (mul_comm _ _))
    exact T₀.step_fresh ⟨m.1 / K, ht⟩
  have hpar_elig : ∀ m : Fin parSteps.length,
      f' (bundleAt init' parSteps m.1 parSteps[m.1].2) < τ := by
    intro m
    rw [hpar_get m.1 m.2]
    dsimp only
    rw [hpar_bundle_some m.1 (Nat.le_of_lt m.2)]
    simp only [lt_irrefl, ↓reduceIte, hf'_image_inl]
    have ht : m.1 / K < T₀.steps.length :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hpar_len ▸ m.2) (mul_comm _ _))
    exact T₀.step_elig ⟨m.1 / K, ht⟩
  have hpar_max : ∀ (m : Fin parSteps.length) (x : J') (p' : P'),
      x ∉ allocatedAt init' parSteps m.1 →
      f' (bundleAt init' parSteps m.1 p') < τ →
      marginalGain f' (bundleAt init' parSteps m.1 p') x ≤
        marginalGain f' (bundleAt init' parSteps m.1 parSteps[m.1].2) parSteps[m.1].1 := by
    intro m x p' hx _
    have ht : m.1 / K < T₀.steps.length :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hpar_len ▸ m.2) (mul_comm _ _))
    have hrhs : marginalGain f' (bundleAt init' parSteps m.1 parSteps[m.1].2) parSteps[m.1].1 =
        w T₀.steps[m.1 / K].1 := by
      rw [hpar_get m.1 m.2]
      dsimp only
      rw [hmg_inl, ite_eq_right]
      intro hmem
      have hfr := hpar_fresh m
      rw [hpar_get m.1 m.2] at hfr
      exact hfr ((mem_allocatedAt_iff init' parSteps m.1 _).mpr ⟨_, hmem⟩)
    rw [hrhs]
    rcases x with ⟨c, j⟩ | (_ | ⟨c, r, i⟩)
    · rw [hmg_inl]
      have hj_not : j ∉ allocatedAt T₀.init T₀.steps (m.1 / K) := by
        intro hmem
        apply hx
        rw [hpar_alloc_inl m.1 (Nat.le_of_lt m.2) c j]
        split_ifs
        · exact allocatedAt_mono T₀.init T₀.steps (Nat.le_succ _) hmem
        · exact hmem
      have hstep_le : w j ≤ w T₀.steps[m.1 / K].1 := by
        have h0 := T₀.step_max ⟨m.1 / K, ht⟩ j T₀.steps[m.1 / K].2 hj_not
          (T₀.step_elig ⟨m.1 / K, ht⟩)
        have hmg_mod : ∀ (S : Finset J) (y : J),
            marginalGain (modularSum w) S y = if y ∈ S then 0 else w y := fun S y ↦ by
          unfold marginalGain modularSum
          by_cases hy : y ∈ S
          · simp [Finset.insert_eq_of_mem hy, hy]
          · simp [Finset.sum_insert hy, hy]
        have h1 : j ∉ bundleAt T₀.init T₀.steps (m.1 / K) T₀.steps[m.1 / K].2 := fun hm ↦
          hj_not ((mem_allocatedAt_iff T₀.init T₀.steps (m.1 / K) j).mpr ⟨_, hm⟩)
        have h2 : T₀.steps[m.1 / K].1 ∉
            bundleAt T₀.init T₀.steps (m.1 / K) T₀.steps[m.1 / K].2 := fun hm ↦
          T₀.step_fresh ⟨m.1 / K, ht⟩
            ((mem_allocatedAt_iff T₀.init T₀.steps (m.1 / K) _).mpr ⟨_, hm⟩)
        rw [hmg_mod, hmg_mod, ite_eq_right h1, ite_eq_right h2] at h0
        exact h0
      split_ifs
      · exact (hw_pos _).le
      · exact hstep_le
    · exact absurd (allocatedAt_mono init' parSteps (Nat.zero_le m.1) (by
        rw [allocatedAt_zero]
        exact Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩)) hx
    · exact (hmg_z_le _ _).trans (hs'_le _)
  have hpar_card : Fintype.card P' + parSteps.length ≤ Fintype.card J' := by
    have halloc_card : ∀ t ≤ parSteps.length,
        (allocatedAt init' parSteps t).card = Fintype.card P' + t := by
      intro t
      induction t with
      | zero => intro _; simp [allocatedAt_zero, Finset.card_image_of_injective _ init'.injective]
      | succ t ih =>
        intro ht
        have hlt : t < parSteps.length := Nat.lt_of_succ_le ht
        rw [allocatedAt_succ init' parSteps t hlt,
          Finset.card_insert_of_notMem (hpar_fresh ⟨t, hlt⟩), ih (Nat.le_of_lt hlt)]
        omega
    rw [← halloc_card parSteps.length le_rfl]
    exact Finset.card_le_univ _
  obtain ⟨T', hT'init, _, hT'al, hT'bun⟩ :=
    extend_greedy_prefix f' τ init' hinit'_top parSteps hpar_fresh hpar_elig hpar_max hpar_card
  have hall_inl_alloc : ∀ (c : Fin K) (j : J),
      Sum.inl (c, j) ∈ allocatedAt T'.init T'.steps parSteps.length := by
    intro c j
    rw [hT'al parSteps.length le_rfl, hpar_alloc_inl parSteps.length le_rfl c j]
    have hmod0 : parSteps.length % K = 0 := by rw [hpar_len]; exact Nat.mul_mod_left _ _
    have hdiv : parSteps.length / K = T₀.steps.length := by
      rw [hpar_len]; exact Nat.mul_div_cancel _ hK_pos
    simp only [hmod0, Nat.not_lt_zero, ↓reduceIte, hdiv]
    rw [← T₀.toAllocation_allocated,
      PartialAllocation.isComplete_iff_allocated_eq_univ.mp hT₀_comp]
    exact Finset.mem_univ j
  have hnone_only_inr : ∀ x ∈ T'.toAllocation.bundle none, ∃ y, x = Sum.inr y := by
    intro x hx
    rw [T'.toAllocation_bundle] at hx
    rcases x with ⟨c, j⟩ | y
    · exfalso
      have hstep_mem := T'.mem_bundle_iff.mp (by rwa [T'.toAllocation_bundle])
      rcases hstep_mem with hinit | ⟨t, ht⟩
      · rw [hT'init] at hinit; cases hinit
      · by_cases htle : t.1 < parSteps.length
        · have hsub : bundleAt T'.init T'.steps (t.1 + 1) none ⊆
              bundleAt T'.init T'.steps parSteps.length none :=
            bundleAt_mono T'.init T'.steps (by omega) none
          have hin : Sum.inl (c, j) ∈ bundleAt T'.init T'.steps (t.1 + 1) none := by
            rw [bundleAt_succ T'.init T'.steps t.1 t.2 none, congrArg Prod.snd ht,
              ite_eq_left rfl, congrArg Prod.fst ht]
            exact Finset.mem_insert_self _ _
          have hpar_eq : bundleAt T'.init T'.steps parSteps.length none = {Sum.inr none} := by
            rw [hT'bun parSteps.length le_rfl none, hpar_bundle_none parSteps.length le_rfl]
          have := hsub hin
          rw [hpar_eq] at this
          simp at this
        · have hge : parSteps.length ≤ t.1 := Nat.le_of_not_lt htle
          have hmem_at : Sum.inl (c, j) ∈ allocatedAt T'.init T'.steps t.1 :=
            allocatedAt_mono T'.init T'.steps hge (hall_inl_alloc c j)
          exact T'.step_fresh t ((congrArg Prod.fst ht).symm ▸ hmem_at)
    · exact ⟨y, rfl⟩
  exact ⟨T', (T'.toAllocation.fMin_le f' none).trans (hf'_inr_bound _ hnone_only_inr)⟩

/-- Lemma B.1 (`lem:additive-app`, `main.tex:847-879`): given a positive-weight additive instance
`(P, J, modularSum w)` and `0 ≤ δ` with an allocation `Astar` of value `≥ 3 - δ` omitting an item
`j₀` such that for every threshold `τ > 2 + δ` greedy can allocate all items, there exists a single
finite monotone submodular (weighted-coverage) instance `(P', J', f')` with `optMin ≥ 5` such that
for **every** threshold `τ > 0`, Algorithm 1 admits a valid trace `T'` achieving
`T'.toAllocation.fMin f' ≤ 2 + δ` (and hence approximation ratio at most `(2 + δ) / 5`). -/
theorem lem_additive_app {P J : Type*} [Fintype P] [DecidableEq P]
    [Fintype J] [DecidableEq J] {w : J → ℝ} (hw_pos : ∀ j : J, 0 < w j)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (Astar : PartialAllocation P J) {j₀ : J} (hj₀ : j₀ ∉ Astar.allocated)
    (hAstar : ∀ p : P, 3 - δ ≤ modularSum w (Astar.bundle p))
    (hgreedy : ∀ τ : ℝ, 2 + δ < τ →
      ∃ T : GreedyTrace P J (modularSum w) τ (Fintype.card J), T.toAllocation.IsComplete) :
    ∃ (K N : ℕ) (_ : 0 < K) (_ : 0 < N)
      (f' : Finset ((Fin K × J) ⊕ Option (Fin K × P × Fin N)) → ℝ),
      IsSubmodular f' ∧ Monotone f' ∧ f' ∅ = 0 ∧
      5 ≤ optMin (Option (Fin K × P)) ((Fin K × J) ⊕ Option (Fin K × P × Fin N)) f' ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ T' : GreedyTrace (Option (Fin K × P)) ((Fin K × J) ⊕ Option (Fin K × P × Fin N)) f' τ
            (Fintype.card ((Fin K × J) ⊕ Option (Fin K × P × Fin N))),
          T'.toAllocation.fMin f' ≤ 2 + δ := by
  have hJ_ne : (Finset.univ : Finset J).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  let s : ℝ := Finset.univ.inf' hJ_ne w
  have hs_pos : 0 < s := by
    rw [Finset.lt_inf'_iff]
    exact fun j _ ↦ hw_pos j
  have hs_le : ∀ j : J, s ≤ w j := fun j ↦ Finset.inf'_le w (Finset.mem_univ j)
  let K : ℕ := max 1 (Nat.ceil (5 / w j₀))
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_ge : 5 ≤ (K : ℝ) * w j₀ := by
    have h1 : 5 / w j₀ ≤ (Nat.ceil (5 / w j₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (5 / w j₀) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
    have hmul := mul_le_mul_of_nonneg_right (h1.trans h2) (hw_pos j₀).le
    rwa [div_mul_cancel₀ _ (hw_pos j₀).ne'] at hmul
  let N : ℕ := max 1 (Nat.ceil ((2 + δ) / s))
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let s' : ℝ := (2 + δ) / (N : ℝ)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hs'_pos : 0 < s' := div_pos (by linarith) hN_real_pos
  have hs'_le_s : s' ≤ s := by
    rw [div_le_iff₀ hN_real_pos]
    have h1 : (2 + δ) / s ≤ (Nat.ceil ((2 + δ) / s) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 + δ) / s) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 _
    have hmul := mul_le_mul_of_nonneg_right (h1.trans h2) hs_pos.le
    rw [div_mul_cancel₀ _ hs_pos.ne'] at hmul
    linarith
  have hN_mul_s' : (N : ℝ) * s' = 2 + δ := mul_div_cancel₀ _ hN_real_pos.ne'
  let U := (Fin K × J) ⊕ Fin N
  let J' := (Fin K × J) ⊕ Option (Fin K × P × Fin N)
  let P' := Option (Fin K × P)
  let f' : Finset J' → ℝ := weightedCoverage (liftCover (P := P) (J := J) K N) (liftWeight K N w s')
  have huW_nonneg : ∀ u : U, 0 ≤ liftWeight K N w s' u := fun u ↦ by
    rcases u with ⟨_, j⟩ | i
    · exact (hw_pos j).le
    · exact hs'_pos.le
  have hf'_sub : IsSubmodular f' := isSubmodular_weightedCoverage _ huW_nonneg
  have hf'_mono : Monotone f' := monotone_weightedCoverage _ huW_nonneg
  have hf'_0 : f' ∅ = 0 := weightedCoverage_empty _ _
  have hf'_singleton_inl : ∀ cj : Fin K × J, f' {Sum.inl cj} = w cj.2 := fun ⟨c, j⟩ ↦ by
    simp [f', weightedCoverage, liftCover, liftWeight]
  have hf'_singleton_zStar : f' {Sum.inr none} = 2 + δ := by
    simp only [f', weightedCoverage, Finset.singleton_biUnion, liftCover]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    simp [liftWeight, hN_mul_s']
  have hf'_singleton_z : ∀ cpi : Fin K × P × Fin N, f' {Sum.inr (some cpi)} = s' :=
    fun ⟨c, p, i⟩ ↦ by simp [f', weightedCoverage, liftCover, liftWeight]
  have hopt_ge5 : 5 ≤ optMin P' J' f' := by
    let Bstar : PartialAllocation P' J' :=
      { bundle := fun p' ↦ match p' with
          | none => Finset.univ.image fun c : Fin K ↦ Sum.inl (c, j₀)
          | some (c, p) =>
              (Astar.bundle p).image (fun j ↦ Sum.inl (c, j)) ∪
                Finset.univ.image (fun i : Fin N ↦ Sum.inr (some (c, p, i)))
        pairwiseDisjoint := fun p₁ p₂ hne ↦ by
          dsimp only
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases p₁ with _ | ⟨c₁, q₁⟩ <;> rcases p₂ with _ | ⟨c₂, q₂⟩
          · exact hne rfl
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx₁
            rcases Finset.mem_union.mp hx₂ with hL | hR
            · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hL
              injection heq with hpair
              have hj_eq : j = j₀ := congrArg Prod.snd hpair
              exact hj₀ (PartialAllocation.mem_allocated.mpr ⟨q₂, hj_eq ▸ hj⟩)
            · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hR
              cases heq
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx₂
            rcases Finset.mem_union.mp hx₁ with hL | hR
            · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hL
              injection heq with hpair
              have hj_eq : j = j₀ := congrArg Prod.snd hpair
              exact hj₀ (PartialAllocation.mem_allocated.mpr ⟨q₁, hj_eq ▸ hj⟩)
            · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hR
              cases heq
          · rcases Finset.mem_union.mp hx₁ with hL₁ | hR₁ <;>
              rcases Finset.mem_union.mp hx₂ with hL₂ | hR₂
            · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hL₁
              obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hL₂
              injection heq with hpair
              have hc : c₂ = c₁ := congrArg Prod.fst hpair
              have hj : j₂ = j₁ := congrArg Prod.snd hpair
              have hq : q₁ = q₂ := Astar.eq_of_mem_bundle hj₁ (hj ▸ hj₂)
              exact hne (by rw [hc, hq])
            · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hL₁
              obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hR₂
              cases heq
            · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hR₁
              obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hL₂
              cases heq
            · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hR₁
              obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hR₂
              injection heq with hopt
              injection hopt with htriple
              cases htriple
              exact hne rfl }
    have hBstar_ge5 : 5 ≤ Bstar.fMin f' := by
      rw [PartialAllocation.le_fMin_iff]
      intro p'
      rcases p' with _ | ⟨c, p⟩
      · have hbi : (Bstar.bundle none).biUnion (liftCover K N) =
            Finset.univ.image (fun c : Fin K ↦ (Sum.inl (c, j₀) : U)) := by
          ext u
          simp [Bstar, liftCover, eq_comm]
        change 5 ≤ ∑ u ∈ (Bstar.bundle none).biUnion (liftCover K N), liftWeight K N w s' u
        rw [hbi,
          Finset.sum_image (fun a _ b _ h ↦ by injection h with hp; exact congrArg Prod.fst hp)]
        simp only [liftWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact hK_ge
      · have hbi : (Bstar.bundle (some (c, p))).biUnion (liftCover K N) =
            (Astar.bundle p).image (fun j ↦ (Sum.inl (c, j) : U)) ∪
              Finset.univ.image (fun i : Fin N ↦ (Sum.inr i : U)) := by
          ext u
          simp only [Bstar, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, (⟨j, hj, rfl⟩ | ⟨i, rfl⟩), hxu⟩
            · simp only [liftCover, Finset.mem_singleton] at hxu
              exact Or.inl ⟨j, hj, hxu.symm⟩
            · simp only [liftCover, Finset.mem_singleton] at hxu
              exact Or.inr ⟨i, hxu.symm⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨i, rfl⟩)
            · exact ⟨Sum.inl (c, j), Or.inl ⟨j, hj, rfl⟩, by simp [liftCover]⟩
            · exact ⟨Sum.inr (some (c, p, i)), Or.inr ⟨i, rfl⟩, by simp [liftCover]⟩
        have hdisjU : Disjoint
            ((Astar.bundle p).image (fun j ↦ (Sum.inl (c, j) : U)))
            (Finset.univ.image (fun i : Fin N ↦ (Sum.inr i : U))) := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu₁
          obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hu₂
          cases heq
        change 5 ≤ ∑ u ∈ (Bstar.bundle (some (c, p))).biUnion (liftCover K N),
          liftWeight K N w s' u
        rw [hbi, Finset.sum_union hdisjU,
          Finset.sum_image (fun a _ b _ h ↦ by injection h with hp; exact congrArg Prod.snd hp),
          Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
        simp only [liftWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hN_mul_s']
        have hAp := hAstar p
        unfold modularSum at hAp
        linarith
    exact hBstar_ge5.trans (fMin_le_optMin_of_monotone hf'_mono Bstar)
  refine ⟨K, N, hK_pos, hN_pos, f', hf'_sub, hf'_mono, hf'_0, hopt_ge5, fun τ hτpos ↦ ?_⟩
  by_cases hτ_le : τ ≤ 2 + δ
  · obtain ⟨T₀, _, houtside⟩ :=
      tight_additive_trace hw_pos (by linarith : 2 + δ < 2 + δ + 1) hgreedy
    let init' : P' ↪ J' :=
      ⟨fun p' ↦ match p' with
          | none => Sum.inr none
          | some (c, p) => Sum.inl (c, T₀.init p),
        fun a b heq ↦ by
          rcases a with _ | ⟨c₁, p₁⟩ <;> rcases b with _ | ⟨c₂, p₂⟩
          · rfl
          · cases heq
          · cases heq
          · injection heq with hp
            have hc : c₁ = c₂ := congrArg Prod.fst hp
            have hpe : p₁ = p₂ := T₀.init.injective (congrArg Prod.snd hp)
            rw [hc, hpe]⟩
    have hinit'_top : ∀ (p' : P') (x : J'),
        x ∉ Finset.univ.image init' → f' {x} ≤ f' {init' p'} := by
      intro p' x hx
      rcases x with ⟨c, j⟩ | (_ | ⟨c, r, i⟩)
      · have hj_not : j ∉ Finset.univ.image T₀.init := by
          intro hmem
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
          exact hx (Finset.mem_image.mpr ⟨some (c, q), Finset.mem_univ _, rfl⟩)
        rw [hf'_singleton_inl]
        rcases p' with _ | ⟨c', q'⟩
        · rw [show init' none = Sum.inr none from rfl, hf'_singleton_zStar]
          exact houtside j hj_not
        · rw [show init' (some (c', q')) = Sum.inl (c', T₀.init q') from rfl, hf'_singleton_inl]
          simpa [modularSum] using T₀.init_top q' j hj_not
      · exact absurd (Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩) hx
      · rw [hf'_singleton_z]
        rcases p' with _ | ⟨c', q'⟩
        · rw [show init' none = Sum.inr none from rfl, hf'_singleton_zStar, ← hN_mul_s']
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
          nlinarith
        · rw [show init' (some (c', q')) = Sum.inl (c', T₀.init q') from rfl, hf'_singleton_inl]
          exact hs'_le_s.trans (hs_le _)
    have hcard0 : Fintype.card P' + ([] : List (J' × P')).length ≤ Fintype.card J' := by
      simpa using Fintype.card_le_of_injective init' init'.injective
    obtain ⟨T', hT'init, _, _, _⟩ := extend_greedy_prefix f' τ init' hinit'_top []
      (fun t ↦ absurd t.2 (by simp)) (fun t ↦ absurd t.2 (by simp))
      (fun t ↦ absurd t.2 (by simp)) hcard0
    have hnone_eq : T'.toAllocation.bundle none = {Sum.inr none} := by
      have h0 : bundleAt T'.init T'.steps 0 none = {Sum.inr none} := by
        rw [bundleAt_zero, hT'init]; rfl
      have hall : ∀ t ≤ T'.steps.length, bundleAt T'.init T'.steps t none = {Sum.inr none} := by
        intro t
        induction t with
        | zero => intro _; exact h0
        | succ t ih =>
          intro ht
          have hlt : t < T'.steps.length := Nat.lt_of_succ_le ht
          have hprev := ih (Nat.le_of_lt hlt)
          rw [bundleAt_succ T'.init T'.steps t hlt none]
          have hne : T'.steps[t].2 ≠ none := by
            intro heq
            have hel := T'.step_elig ⟨t, hlt⟩
            rw [heq, hprev, hf'_singleton_zStar] at hel
            linarith
          rw [ite_eq_right hne, hprev]
      rw [T'.toAllocation_bundle]
      exact hall T'.steps.length le_rfl
    exact ⟨T', (T'.toAllocation.fMin_le f' none).trans (by rw [hnone_eq, hf'_singleton_zStar])⟩
  · have hτ_gt : 2 + δ < τ := lt_of_not_ge hτ_le
    obtain ⟨T₀, hT₀_comp, houtside⟩ := tight_additive_trace hw_pos hτ_gt hgreedy
    exact lem_additive_app_gt hw_pos hK_pos hN_pos hs'_pos
      (fun j ↦ hs'_le_s.trans (hs_le j)) hN_mul_s' T₀ hT₀_comp houtside

end AdditiveLifting

end Papers.arxiv_2604_12417

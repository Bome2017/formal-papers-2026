module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.ChainExamples

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Complete `(2, 1)` Classification, Worked Examples, and Second Main Theorem

This module formalizes:

* Spectral helper `betaAbs_lt_one_of_h_one` and `errTerm_one_eq_one` for `h = 1`.
* Section 4.4 worked algorithm traces `example_alg_steps_long_2_1` (`exm:(4,6,7)`) and
  `example_alg_steps_short_2_1` (`exm:short-circuit`).
* Section 4.5 & Appendix Table 1: `nonUniquePairs21`, `table1Prefixes`, and `prop_list_A` giving
  the complete reduced-prefix characterization of non-unique expansions for `(g, h) = (2, 1)`.
* Section 5.3 `example_2_1_details`: the algebraic cancellation `eq:=1` (`p = 1`) and explicit
  non-expandable integer witnesses (`1` at `(3, 2)`, `3` at `(4, 1)`, and `3, 4` at `(5, 1)`).
* `main_theorem_2_part1` and the unified `main_theorem_2` (`thm:main-2` Parts (1), (2), and (3)).
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Part 1: Error Term Simplification for `h = 1` and Basic Helpers -/

/-- When `h = 1` and `0 < g`, the conjugate root magnitude satisfies `betaAbs g 1 < 1`. -/
theorem betaAbs_lt_one_of_h_one {g : ℕ} (hg : 0 < g) : betaAbs g 1 < 1 := by
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hprod := charRootAlpha_mul_charRootBeta g 1
  norm_num at hprod
  have hβ := betaAbs_eq_neg_charRootBeta (g := g) hh
  have hα : 1 < charRootAlpha g 1 := one_lt_charRootAlpha hg hh
  have hb_pos : 0 < betaAbs g 1 := betaAbs_pos hh
  nlinarith

/-- When `h = 1` and `0 < g`, the error function simplifies identically to `errTerm g 1 X = 1`. -/
theorem errTerm_one_eq_one {g : ℕ} (hg : 0 < g) : errTerm g 1 = fun _ ↦ 1 := by
  ext X
  rw [errTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd (betaAbs_lt_one_of_h_one hg) h)]

/-- Any sequence `G` satisfying `IsRecurrenceSeq g h G` equals `recSeq g h (G 0) (G 1)`. -/
theorem eq_recSeq_of_isRecurrenceSeq {g h : ℕ} {G : ℕ → ℕ} (hrec : IsRecurrenceSeq g h G) :
    G = recSeq g h (G 0) (G 1) := by
  ext k
  induction k using Nat.twoStepInduction with
  | zero => rw [recSeq_zero]
  | one => rw [recSeq_one]
  | more k ih0 ih1 => rw [isRecurrenceSeq_iff.mp hrec k, recSeq_add_two, ih0, ih1]

/-! ### Part 2: `(g, h) = (2, 1)` Step Algebra and Section 4.4 Worked Examples -/

private theorem lub_e_2_1_cases :
    (∀ y ∈ Ep 2 1, lub (E 2 1) (prependList [0] y) = prependList [1] y) ∧
    (∀ y ∈ Ep 2 1, lub (E 2 1) (prependList [1] y) = prependList [2] y) ∧
    (∀ v ∈ Ep 2 1, lub (E 2 1) (prependList [0, 2] v) = prependList [0, 0] (lub (E 2 1) v)) := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  refine ⟨fun y hyEp ↦ lub_e_prepend_single hg hh hg hyEp,
    fun y hyEp ↦ lub_e_prepend_single hg hh Nat.one_lt_two hyEp,
    fun v hv ↦ lub_e_prepend_pair_max hg hh hv⟩

private theorem lub_e_2_1_zero_mem_ep {y : ℕ →₀ ℕ} (hy : y ∈ E 2 1) :
    lub (E 2 1) (prependList [0] y) ∈ Ep 2 1 := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  rcases e_cases_left hy with hyEp | ⟨v, hv, rfl⟩
  · rw [lub_e_2_1_cases.1 y hyEp]
    exact prependList_mem_ep (isEpList_cons_single Nat.one_lt_two .nil) hyEp
  · have h02 : prependList [0] (prependList [2] v) = prependList [0, 2] v := by
      rw [show [0, 2] = [0] ++ [2] from rfl, prependList_append]
    rw [h02, lub_e_2_1_cases.2.2 v hv, show [0, 0] = [0] ++ [0] from rfl, prependList_append]
    exact prependList_mem_ep (isEpList_cons_single hg .nil)
      (prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) v))

private theorem lub_eo_2_1_steps {G : ℕ → ℕ} (hrec : IsRecurrenceSeq 2 1 G) :
    (∀ w ∈ Ep 2 1,
      lub (Eo 2 1) (prependList [0, 0] w) = prependList [0, 1] w ∧
      evalSeq G (prependList [0, 1] w) = G 1 + evalSeq G (prependList [0, 0] w)) ∧
    (∀ w ∈ Ep 2 1,
      lub (Eo 2 1) (prependList [0, 1] w) = prependList [0, 2] w ∧
      evalSeq G (prependList [0, 2] w) = G 1 + evalSeq G (prependList [0, 1] w)) ∧
    (∀ w ∈ Ep 2 1,
      lub (Eo 2 1) (prependList [0, 2] w) = prependList [0, 0] (lub (E 2 1) w) ∧
      evalSeq G (prependList [0, 0] (lub (E 2 1) w)) = G 0 + evalSeq G (prependList [0, 2] w)) ∧
    (∀ w ∈ Ep 2 1,
      lub (Eo 2 1) (prependList [0, 0, 2] w) =
        prependList [0, 0] (prependList [0] (lub (E 2 1) w)) ∧
      evalSeq G (prependList [0, 0] (prependList [0] (lub (E 2 1) w))) =
        G 1 + evalSeq G (prependList [0, 0, 2] w)) := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hsh : prependList [0] w ∈ Ep 2 1 := prependList_mem_ep (isEpList_cons_single hg .nil) hw
    have heo : prependList [0, 0] w ∈ Eo 2 1 := by
      rw [show [0, 0] = [0] ++ [0] from rfl, prependList_append]
      exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl hsh))
    have hit : lub (Eo 2 1) (prependList [0, 0] w) = prependList [0, 1] w := by
      rw [lub_eo_eq_prependList_lub_e hg hh heo, show [0, 0] = 0 :: [0] from rfl,
        shiftLeft_prependList_cons, lub_e_2_1_cases.1 w hw,
        show [0, 1] = [0] ++ [1] from rfl, prependList_append]
    have hev := evalSeq_lub_eo_of_ep hg hh hrec heo
      (by rw [show [0, 0] = 0 :: [0] from rfl, shiftLeft_prependList_cons]; exact hsh)
    exact ⟨hit, hit ▸ hev⟩
  · have hsh : prependList [1] w ∈ Ep 2 1 :=
      prependList_mem_ep (isEpList_cons_single Nat.one_lt_two .nil) hw
    have heo : prependList [0, 1] w ∈ Eo 2 1 := by
      rw [show [0, 1] = [0] ++ [1] from rfl, prependList_append]
      exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl hsh))
    have hit : lub (Eo 2 1) (prependList [0, 1] w) = prependList [0, 2] w := by
      rw [lub_eo_eq_prependList_lub_e hg hh heo, show [0, 1] = 0 :: [1] from rfl,
        shiftLeft_prependList_cons, lub_e_2_1_cases.2.1 w hw,
        show [0, 2] = [0] ++ [2] from rfl, prependList_append]
    have hev := evalSeq_lub_eo_of_ep hg hh hrec heo
      (by rw [show [0, 1] = 0 :: [1] from rfl, shiftLeft_prependList_cons]; exact hsh)
    exact ⟨hit, hit ▸ hev⟩
  · have hsh : prependList [2] w ∈ Em 2 1 := prependList_mem_em hw
    have heo : prependList [0, 2] w ∈ Eo 2 1 := by
      rw [show [0, 2] = [0] ++ [2] from rfl, prependList_append]
      exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inr hsh))
    have hit : lub (Eo 2 1) (prependList [0, 2] w) = prependList [0, 0] (lub (E 2 1) w) := by
      rw [lub_eo_eq_prependList_lub_e hg hh heo, show [0, 2] = 0 :: [2] from rfl,
        shiftLeft_prependList_cons, lub_em_eq hg hh hw,
        show [0, 0] = [0] ++ [0] from rfl, prependList_append]
    have hev := evalSeq_lub_eo_of_em hg hh hrec heo
      (by rw [show [0, 2] = 0 :: [2] from rfl, shiftLeft_prependList_cons]; exact hsh)
    simp only [one_mul] at hev
    exact ⟨hit, hit ▸ hev⟩
  · have hsh : prependList [0, 2] w ∈ Ep 2 1 :=
      prependList_mem_ep (isEpList_cons_pair hh .nil) hw
    have heo : prependList [0, 0, 2] w ∈ Eo 2 1 := by
      rw [show [0, 0, 2] = [0] ++ [0, 2] from rfl, prependList_append]
      exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl hsh))
    have hit : lub (Eo 2 1) (prependList [0, 0, 2] w) =
        prependList [0, 0] (prependList [0] (lub (E 2 1) w)) := by
      rw [lub_eo_eq_prependList_lub_e hg hh heo, show [0, 0, 2] = 0 :: [0, 2] from rfl,
        shiftLeft_prependList_cons, lub_e_2_1_cases.2.2 w hw,
        show [0, 0] = [0] ++ [0] from rfl, prependList_append, prependList_append]
    have hev := evalSeq_lub_eo_of_ep hg hh hrec heo
      (by rw [show [0, 0, 2] = 0 :: [0, 2] from rfl, shiftLeft_prependList_cons]; exact hsh)
    exact ⟨hit, hit ▸ hev⟩

/-- Worked trace of the step algorithm on `ε = ofList [0, 0, 0, 0, 2]` (`exm:(4,6,7)`): the five
iterates `n = 1, ..., 5` of `lub (Eo 2 1)` land at `[0, 1, 0, 0, 2]`, `[0, 2, 0, 0, 2]`,
`[0, 0, 1, 0, 2]`, `[0, 1, 1, 0, 2]`, and `[0, 2, 1, 0, 2]`, with `ofList [1, 2, 0, 0, 2] ∉ E 2 1`.
-/
theorem example_alg_steps_long_2_1 :
    let ε := ofList [0, 0, 0, 0, 2]
    ε ∈ Eo 2 1 ∧
      (lub (Eo 2 1))^[1] ε = ofList [0, 1, 0, 0, 2] ∧
      (lub (Eo 2 1))^[2] ε = ofList [0, 2, 0, 0, 2] ∧
      (lub (Eo 2 1))^[3] ε = ofList [0, 0, 1, 0, 2] ∧
      (lub (Eo 2 1))^[4] ε = ofList [0, 1, 1, 0, 2] ∧
      (lub (Eo 2 1))^[5] ε = ofList [0, 2, 1, 0, 2] ∧
      ofList [1, 2, 0, 0, 2] ∉ E 2 1 := by
  dsimp only
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have mk_eo : ∀ a b : ℕ, a ≤ 2 → b < 2 → ofList [0, a, b, 0, 2] ∈ Eo 2 1 := by
    intro a b ha hb
    have htail : ofList [b, 0, 2] ∈ Ep 2 1 :=
      (ofList_mem_ep_iff hg hh _).mpr (isEpList_cons_single hb (isEpList_cons_pair hh .nil))
    have hmid : ofList [a, b, 0, 2] ∈ E 2 1 := by
      have heq : ofList [a, b, 0, 2] = prependList [a] (ofList [b, 0, 2]) := by
        ext k; rcases k with _ | _ | _ | _ | _ | k <;> simp
      rw [heq]
      rcases lt_or_eq_of_le ha with hlt | rfl
      · exact mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) htail))
      · exact mem_e_iff.mpr (.inr (prependList_mem_em htail))
    have heq0 : ofList [0, a, b, 0, 2] = prependList [0] (ofList [a, b, 0, 2]) := by
      ext k; rcases k with _ | _ | _ | _ | _ | _ | k <;> simp
    rw [heq0]; exact prependList_zero_mem_eo hg hh hmid
  have h00 : ofList [0, 0, 0, 0, 2] ∈ Eo 2 1 := mk_eo 0 0 (by omega) (by omega)
  have h10 : ofList [0, 1, 0, 0, 2] ∈ Eo 2 1 := mk_eo 1 0 (by omega) (by omega)
  have h20 : ofList [0, 2, 0, 0, 2] ∈ Eo 2 1 := mk_eo 2 0 (by omega) (by omega)
  have h01 : ofList [0, 0, 1, 0, 2] ∈ Eo 2 1 := mk_eo 0 1 (by omega) (by omega)
  have h11 : ofList [0, 1, 1, 0, 2] ∈ Eo 2 1 := mk_eo 1 1 (by omega) (by omega)
  have h21 : ofList [0, 2, 1, 0, 2] ∈ Eo 2 1 := mk_eo 2 1 (by omega) (by omega)
  have hit_chk : ∀ (n : ℕ) (l : List ℕ) (hl : ofList l ∈ Eo 2 1),
      evalSeq (HSeq 2 1) (shiftLeft (ofList l)) =
        evalSeq (HSeq 2 1) (shiftLeft (ofList [0, 0, 0, 0, 2])) + n →
      (lub (Eo 2 1))^[n] (ofList [0, 0, 0, 0, 2]) = ofList l :=
    fun n l hl hev ↦ (iterate_lub_eo_eq_iff_evalH hg hh h00 hl n).mpr hev
  have hsh_ev : ∀ a b : ℕ,
      evalSeq (HSeq 2 1) (shiftLeft (ofList [0, a, b, 0, 2])) = a + 3 * b + 34 := by
    intro a b
    have hsh : shiftLeft (ofList [0, a, b, 0, 2]) = ofList [a, b, 0, 2] := by
      ext k; rcases k with _ | _ | _ | _ | _ | k <;> simp
    rw [hsh, evalSeq_eq_sum_range (ord_ofList_le [a, b, 0, 2])]
    have hh2 : HSeq 2 1 2 = 7 := by rw [HSeq_add_two, HSeq_one, HSeq_zero]
    have hh3 : HSeq 2 1 3 = 17 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, HSeq_add_two, hh2, HSeq_one]
    simp only [List.length_cons, List.length_nil]
    simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, hh2, hh3]; ring
  refine ⟨h00,
    hit_chk 1 _ h10 (by rw [hsh_ev, hsh_ev]),
    hit_chk 2 _ h20 (by rw [hsh_ev, hsh_ev]),
    hit_chk 3 _ h01 (by rw [hsh_ev, hsh_ev]),
    hit_chk 4 _ h11 (by rw [hsh_ev, hsh_ev]),
    hit_chk 5 _ h21 (by rw [hsh_ev, hsh_ev]), ?_⟩
  intro hmem
  rcases e_cases_left hmem with hEp | ⟨w, _, heq⟩
  · rcases ep_cases_left hEp with hz | ⟨c, _, w, hw, heq⟩ | ⟨c, hc, _, _, heq⟩
    · have := congrArg (· 0) hz; simp at this
    · have hw1 : 2 = w 0 := by simpa using congrArg (· 1) heq
      rcases ep_cases_left hw with rfl | ⟨d, hd, _, _, hweq⟩ | ⟨d, hd, _, _, hweq⟩
      · simp at hw1
      · have : w 0 = d := by simpa using congrArg (· 0) hweq
        omega
      · have : w 0 = d := by simpa using congrArg (· 0) hweq
        omega
    · have hc1 : 1 = c := by simpa using congrArg (· 0) heq
      omega
  · have := congrArg (· 0) heq; simp at this

/-- Worked trace on the short-circuit prefix `ε = ofList [0, 0, 0, 2]` (`exm:short-circuit`):
the five iterates `n = 1, ..., 5` of `lub (Eo 2 1)` land at `[0, 1, 0, 2]`, `[0, 2, 0, 2]`,
`[0, 0, 0, 0, 1]`, `[0, 1, 0, 0, 1]`, and `[0, 2, 0, 0, 1]`. -/
theorem example_alg_steps_short_2_1 :
    let ε := ofList [0, 0, 0, 2]
    ε ∈ Eo 2 1 ∧
      (lub (Eo 2 1))^[1] ε = ofList [0, 1, 0, 2] ∧
      (lub (Eo 2 1))^[2] ε = ofList [0, 2, 0, 2] ∧
      (lub (Eo 2 1))^[3] ε = ofList [0, 0, 0, 0, 1] ∧
      (lub (Eo 2 1))^[4] ε = ofList [0, 1, 0, 0, 1] ∧
      (lub (Eo 2 1))^[5] ε = ofList [0, 2, 0, 0, 1] := by
  dsimp only
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have mk_eo2 : ∀ a : ℕ, a ≤ 2 → ofList [0, a, 0, 2] ∈ Eo 2 1 := by
    intro a ha
    have htail : ofList [0, 2] ∈ Ep 2 1 :=
      (ofList_mem_ep_iff hg hh _).mpr (isEpList_cons_pair hh .nil)
    have hmid : ofList [a, 0, 2] ∈ E 2 1 := by
      have heq : ofList [a, 0, 2] = prependList [a] (ofList [0, 2]) := by
        ext k; rcases k with _ | _ | _ | _ | k <;> simp
      rw [heq]
      rcases lt_or_eq_of_le ha with hlt | rfl
      · exact mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) htail))
      · exact mem_e_iff.mpr (.inr (prependList_mem_em htail))
    have heq0 : ofList [0, a, 0, 2] = prependList [0] (ofList [a, 0, 2]) := by
      ext k; rcases k with _ | _ | _ | _ | _ | k <;> simp
    rw [heq0]; exact prependList_zero_mem_eo hg hh hmid
  have mk_eo1 : ∀ a : ℕ, a ≤ 2 → ofList [0, a, 0, 0, 1] ∈ Eo 2 1 := by
    intro a ha
    have htail : ofList [0, 0, 1] ∈ Ep 2 1 :=
      (ofList_mem_ep_iff hg hh _).mpr
        (isEpList_cons_single hg (isEpList_cons_single hg
          (isEpList_cons_single Nat.one_lt_two .nil)))
    have hmid : ofList [a, 0, 0, 1] ∈ E 2 1 := by
      have heq : ofList [a, 0, 0, 1] = prependList [a] (ofList [0, 0, 1]) := by
        ext k; rcases k with _ | _ | _ | _ | _ | k <;> simp
      rw [heq]
      rcases lt_or_eq_of_le ha with hlt | rfl
      · exact mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) htail))
      · exact mem_e_iff.mpr (.inr (prependList_mem_em htail))
    have heq0 : ofList [0, a, 0, 0, 1] = prependList [0] (ofList [a, 0, 0, 1]) := by
      ext k; rcases k with _ | _ | _ | _ | _ | _ | k <;> simp
    rw [heq0]; exact prependList_zero_mem_eo hg hh hmid
  have h02 := mk_eo2 0 (by omega)
  have hh2 : HSeq 2 1 2 = 7 := by rw [HSeq_add_two, HSeq_one, HSeq_zero]
  have hh3 : HSeq 2 1 3 = 17 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, HSeq_add_two, hh2, HSeq_one]
  have hsh_ev2 : ∀ a : ℕ,
      evalSeq (HSeq 2 1) (shiftLeft (ofList [0, a, 0, 2])) = a + 14 := by
    intro a
    have hsh : shiftLeft (ofList [0, a, 0, 2]) = ofList [a, 0, 2] := by
      ext k; rcases k with _ | _ | _ | _ | k <;> simp
    rw [hsh, evalSeq_eq_sum_range (ord_ofList_le [a, 0, 2])]
    simp only [List.length_cons, List.length_nil]
    simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, hh2]
  have hsh_ev1 : ∀ a : ℕ,
      evalSeq (HSeq 2 1) (shiftLeft (ofList [0, a, 0, 0, 1])) = a + 17 := by
    intro a
    have hsh : shiftLeft (ofList [0, a, 0, 0, 1]) = ofList [a, 0, 0, 1] := by
      ext k; rcases k with _ | _ | _ | _ | _ | k <;> simp
    rw [hsh, evalSeq_eq_sum_range (ord_ofList_le [a, 0, 0, 1])]
    simp only [List.length_cons, List.length_nil]
    simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, hh2, hh3]
  refine ⟨h02,
    (iterate_lub_eo_eq_iff_evalH hg hh h02 (mk_eo2 1 (by omega)) 1).mpr (by rw [hsh_ev2, hsh_ev2]),
    (iterate_lub_eo_eq_iff_evalH hg hh h02 (mk_eo2 2 (by omega)) 2).mpr (by rw [hsh_ev2, hsh_ev2]),
    (iterate_lub_eo_eq_iff_evalH hg hh h02 (mk_eo1 0 (by omega)) 3).mpr (by rw [hsh_ev1, hsh_ev2]),
    (iterate_lub_eo_eq_iff_evalH hg hh h02 (mk_eo1 1 (by omega)) 4).mpr (by rw [hsh_ev1, hsh_ev2]),
    (iterate_lub_eo_eq_iff_evalH hg hh h02 (mk_eo1 2 (by omega)) 5).mpr (by rw [hsh_ev1, hsh_ev2])⟩

/-! ### Part 3: Appendix Table 1 Reduced Prefixes and Complete `(2, 1)` Classification -/

/-- The finite exceptional initial-value set
`I = {(1, 2), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1)}` for `(g, h) = (2, 1)`. -/
def nonUniquePairs21 : Finset (ℕ × ℕ) :=
  {(1, 2), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1)}

/-- Unfolding equation for `nonUniquePairs21`. -/
theorem nonUniquePairs21_def :
    nonUniquePairs21 = {(1, 2), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1)} := by
  rfl

/-- Reduced colliding prefix sets `table1Prefixes x y` from Appendix Table 1 for `(g, h) = (2, 1)`
and initial values `(G 0, G 1) = (x, y)`. -/
def table1Prefixes (x y : ℕ) : Finset (List ℕ) :=
  if (x, y) = (1, 2) then {[2]}
  else if (x, y) = (2, 1) then {[1, 0], [2, 0], [2, 1], [1, 0, 2], [2, 0, 2]}
  else if (x, y) = (3, 1) then {[2], [1, 0, 2]}
  else if (x, y) = (3, 2) then {[2, 0, 2]}
  else if (x, y) = (4, 1) then {[2, 0], [2, 1, 1], [2, 0, 2]}
  else if (x, y) = (5, 1) then {[2, 0, 1], [2, 0, 2]}
  else ∅

/-- Unfolding equation for `table1Prefixes`. -/
theorem table1Prefixes_def (x y : ℕ) :
    table1Prefixes x y =
      if (x, y) = (1, 2) then {[2]}
      else if (x, y) = (2, 1) then {[1, 0], [2, 0], [2, 1], [1, 0, 2], [2, 0, 2]}
      else if (x, y) = (3, 1) then {[2], [1, 0, 2]}
      else if (x, y) = (3, 2) then {[2, 0, 2]}
      else if (x, y) = (4, 1) then {[2, 0], [2, 1, 1], [2, 0, 2]}
      else if (x, y) = (5, 1) then {[2, 0, 1], [2, 0, 2]}
      else ∅ := by
  rfl

private theorem pConst_eq_of_reduced_prefixes {G : ℕ → ℕ} (hG : InHClass 2 1 G)
    (P : Finset (List ℕ))
    (hP_props : ∀ v ∈ P, IsEList 2 1 v ∧ 1 ≤ v.length)
    (hP_inj : ∀ v₁ ∈ P, ∀ v₂ ∈ P, ∀ w₁ ∈ Ep 2 1, ∀ w₂ ∈ Ep 2 1,
      prependList v₁ w₁ = prependList v₂ w₂ → v₁ = v₂ ∧ w₁ = w₂)
    (hP_iff : ∀ ε ∈ E 2 1, HasCollision 2 1 G ε ↔ ∃ v ∈ P, ∃ w ∈ Ep 2 1, ε = prependList v w) :
    pConst 2 1 G (vCountByLen 2 1 G) =
      (rConst 2 1 G / (1 + omegaConst 2 1)) *
        (1 + omegaConst 2 1 - ∑ v ∈ P, omegaConst 2 1 ^ v.length) := by
  classical
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  obtain ⟨hpos, hrec, _, _⟩ := inHClass_def.mp hG
  have hG0 := hpos 0; have hG1 := hpos 1
  have hcard_eq : ∀ X : ℕ,
      (VStarSet 2 1 G ∩ SSet 2 1 G X).ncard = ∑ v ∈ P, svCard 2 1 G v X := fun X ↦ by
    have hunion : VStarSet 2 1 G ∩ SSet 2 1 G X = ⋃ v ∈ P, SVSet 2 1 G v X := by
      ext ε
      simp only [Set.mem_inter_iff, mem_sSet_iff, Set.mem_iUnion, mem_svSet_iff]
      rw [mem_vStarSet_iff_hasCollision hg hh hG]
      refine ⟨fun ⟨⟨hE, hcol⟩, _, hX⟩ ↦ ?_, fun ⟨v, hv, hE, hX, w, hw, heq⟩ ↦ ?_⟩
      · obtain ⟨v, hv, w, hw, heq⟩ := (hP_iff ε hE).mp hcol
        exact ⟨v, hv, hE, hX, w, hw, heq⟩
      · exact ⟨⟨hE, (hP_iff ε hE).mpr ⟨v, hv, w, hw, heq⟩⟩, hE, hX⟩
    rw [hunion]
    have hdisj : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ → Disjoint (SVSet 2 1 G v₁ X) (SVSet 2 1 G v₂ X) :=
      fun v₁ hv₁ v₂ hv₂ hne ↦ Set.disjoint_left.mpr fun ε h₁ h₂ ↦ by
        rcases (mem_svSet_iff.mp h₁).2.2 with ⟨w₁, hw₁, rfl⟩
        rcases (mem_svSet_iff.mp h₂).2.2 with ⟨w₂, hw₂, heq⟩
        exact hne (hP_inj v₁ hv₁ v₂ hv₂ w₁ hw₁ w₂ hw₂ heq).1
    have hind : ∀ Q : Finset (List ℕ), Q ⊆ P →
        (⋃ v ∈ Q, SVSet 2 1 G v X).Finite ∧
          (⋃ v ∈ Q, SVSet 2 1 G v X).ncard = ∑ v ∈ Q, svCard 2 1 G v X := by
      intro Q hQP
      induction Q using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ih' := ih (Finset.Subset.trans (Finset.subset_insert a s) hQP)
        have hfa := svSet_finite hg hh hrec hG0 hG1 a X
        have hda : Disjoint (SVSet 2 1 G a X) (⋃ v ∈ s, SVSet 2 1 G v X) :=
          Set.disjoint_iUnion₂_right.mpr fun v hv ↦
            hdisj a (hQP (Finset.mem_insert_self a s)) v
              (hQP (Finset.mem_insert_of_mem hv)) (fun h ↦ ha (h ▸ hv))
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact ⟨hfa.union ih'.1, by rw [Set.ncard_union_eq hda hfa ih'.1, ih'.2, svCard_def]⟩
    exact (hind P Finset.Subset.rfl).2
  let q := (rConst 2 1 G / (1 + omegaConst 2 1)) *
    (1 + omegaConst 2 1 - ∑ v ∈ P, omegaConst 2 1 ^ v.length)
  have h1ω : 1 + omegaConst 2 1 ≠ 0 := by linarith [omegaConst_pos (g := 2) hh]
  have hq_sub : q = rConst 2 1 G -
      ∑ v ∈ P, vConst 2 1 * rConst 2 1 G * omegaConst 2 1 ^ v.length := by
    dsimp [q]; rw [vConst_def, ← Finset.mul_sum]; field_simp
  have hbo : (fun X : ℕ ↦ (rCard 2 1 G X : ℝ) - q * (X : ℝ)) =O[Filter.atTop] errTerm 2 1 := by
    have hrew : (fun X : ℕ ↦ (rCard 2 1 G X : ℝ) - q * (X : ℝ)) =
        (fun X : ℕ ↦ (((sCard 2 1 G X : ℝ) - rConst 2 1 G * (X : ℝ)) - 1) -
          ∑ v ∈ P, ((svCard 2 1 G v X : ℝ) -
            vConst 2 1 * rConst 2 1 G * omegaConst 2 1 ^ v.length * (X : ℝ))) := by
      ext X
      have hR := (rCard_add_one_eq_sCard_sub_vStar hg hh hG X).1
      rw [hcard_eq X] at hR
      have hRc : (rCard 2 1 G X : ℝ) + 1 + ∑ v ∈ P, (svCard 2 1 G v X : ℝ) =
          (sCard 2 1 G X : ℝ) := by exact_mod_cast hR
      rw [hq_sub, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]; linarith
    have hsum : (fun X : ℕ ↦ ∑ v ∈ P, ((svCard 2 1 G v X : ℝ) -
        vConst 2 1 * rConst 2 1 G * omegaConst 2 1 ^ v.length * (X : ℝ))) =O[Filter.atTop]
          errTerm 2 1 := by
      have hfn := Asymptotics.IsBigO.sum (s := P) fun v hv ↦
        svCard_isBigO_errTerm hg hh hrec hG0 hG1 (hP_props v hv).1 (hP_props v hv).2
      have hfun : (fun X : ℕ ↦ ∑ v ∈ P, ((svCard 2 1 G v X : ℝ) -
          vConst 2 1 * rConst 2 1 G * omegaConst 2 1 ^ v.length * (X : ℝ))) =
          ∑ v ∈ P, fun X : ℕ ↦ (svCard 2 1 G v X : ℝ) -
            vConst 2 1 * rConst 2 1 G * omegaConst 2 1 ^ v.length * (X : ℝ) :=
        funext fun X ↦ by simp [Finset.sum_apply]
      rwa [hfun]
    rw [hrew]
    exact ((sCard_isBigO_errTerm hg hh hrec hG0 hG1).sub (one_isBigO_errTerm 2 1)).sub hsum
  have ht_q : Filter.Tendsto (fun X : ℕ ↦ (rCard 2 1 G X : ℝ) / (X : ℝ)) Filter.atTop (nhds q) := by
    have hlo := hbo.trans_isLittleO (errTerm_isLittleO_id hg hh)
    have hadd := tendsto_const_nhds (x := q).add hlo.tendsto_div_nhds_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  exact tendsto_nhds_unique (tendsto_rCard_div_atTop hg hh hG) ht_q

private theorem gains_2_1 {G : ℕ → ℕ} (hrec : IsRecurrenceSeq 2 1 G) :
    (∀ w ∈ Ep 2 1,
      evalSeq G ((lub (Eo 2 1))^[1] (prependList [0, 0] w)) =
        evalSeq G (prependList [0, 0] w) + G 1 ∧
      evalSeq G ((lub (Eo 2 1))^[2] (prependList [0, 0] w)) =
        evalSeq G (prependList [0, 0] w) + 2 * G 1 ∧
      evalSeq G ((lub (Eo 2 1))^[3] (prependList [0, 0] w)) =
        evalSeq G (prependList [0, 0] w) + (2 * G 1 + G 0) ∧
      evalSeq G ((lub (Eo 2 1))^[4] (prependList [0, 0] w)) =
        evalSeq G (prependList [0, 0] w) + (3 * G 1 + G 0) ∧
      evalSeq G ((lub (Eo 2 1))^[5] (prependList [0, 0] w)) =
        evalSeq G (prependList [0, 0] w) + (4 * G 1 + G 0)) ∧
    (∀ w ∈ Ep 2 1,
      evalSeq G ((lub (Eo 2 1))^[1] (prependList [0, 1] w)) =
        evalSeq G (prependList [0, 1] w) + G 1 ∧
      evalSeq G ((lub (Eo 2 1))^[2] (prependList [0, 1] w)) =
        evalSeq G (prependList [0, 1] w) + (G 1 + G 0) ∧
      evalSeq G ((lub (Eo 2 1))^[3] (prependList [0, 1] w)) =
        evalSeq G (prependList [0, 1] w) + (2 * G 1 + G 0) ∧
      evalSeq G ((lub (Eo 2 1))^[4] (prependList [0, 1] w)) =
        evalSeq G (prependList [0, 1] w) + (3 * G 1 + G 0)) ∧
    (∀ w ∈ Ep 2 1,
      (lub (Eo 2 1))^[2] (prependList [0, 0, 2] w) =
        prependList [0, 1] (prependList [0] (lub (E 2 1) w)) ∧
      evalSeq G ((lub (Eo 2 1))^[1] (prependList [0, 0, 2] w)) =
        evalSeq G (prependList [0, 0, 2] w) + G 1 ∧
      evalSeq G ((lub (Eo 2 1))^[2] (prependList [0, 0, 2] w)) =
        evalSeq G (prependList [0, 0, 2] w) + 2 * G 1 ∧
      evalSeq G ((lub (Eo 2 1))^[3] (prependList [0, 0, 2] w)) =
        evalSeq G (prependList [0, 0, 2] w) + 3 * G 1 ∧
      evalSeq G ((lub (Eo 2 1))^[4] (prependList [0, 0, 2] w)) =
        evalSeq G (prependList [0, 0, 2] w) + (3 * G 1 + G 0) ∧
      evalSeq G ((lub (Eo 2 1))^[5] (prependList [0, 0, 2] w)) =
        evalSeq G (prependList [0, 0, 2] w) + (4 * G 1 + G 0) ∧
      evalSeq G ((lub (Eo 2 1))^[6] (prependList [0, 0, 2] w)) =
        evalSeq G (prependList [0, 0, 2] w) + (5 * G 1 + G 0)) := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  obtain ⟨s00, s01, s02, s002⟩ := lub_eo_2_1_steps hrec
  have hstep_z2 : ∀ z : ℕ →₀ ℕ, z ∈ E 2 1 →
      ∃ w'' ∈ Ep 2 1,
        lub (Eo 2 1) (prependList [0, 0] z) = prependList [0] w'' ∧
        evalSeq G (prependList [0] w'') = G 1 + evalSeq G (prependList [0, 0] z) ∧
        evalSeq G (lub (Eo 2 1) (prependList [0] w'')) = G 1 + evalSeq G (prependList [0] w'') := by
    intro z hz
    have h0z_ep : prependList [0] z ∈ Ep 2 1 := prependList_zero_mem_ep hg hh hz
    have h00z_eo : prependList [0, 0] z ∈ Eo 2 1 := by
      rw [show [0, 0] = [0] ++ [0] from rfl, prependList_append]
      exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl h0z_ep))
    let w'' := lub (E 2 1) (prependList [0] z)
    have hw''_ep : w'' ∈ Ep 2 1 := lub_e_2_1_zero_mem_ep hz
    have hlub1 : lub (Eo 2 1) (prependList [0, 0] z) = prependList [0] w'' := by
      rw [lub_eo_eq_prependList_lub_e hg hh h00z_eo, show [0, 0] = 0 :: [0] from rfl,
        shiftLeft_prependList_cons]
    have hev1 := evalSeq_lub_eo_of_ep hg hh hrec h00z_eo
      (by rw [show [0, 0] = 0 :: [0] from rfl, shiftLeft_prependList_cons]; exact h0z_ep)
    have h0w''_eo : prependList [0] w'' ∈ Eo 2 1 :=
      prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl hw''_ep))
    have hev2 := evalSeq_lub_eo_of_ep hg hh hrec h0w''_eo (by simpa using hw''_ep)
    exact ⟨w'', hw''_ep, hlub1, hlub1 ▸ hev1, hev2⟩
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨h1, e1⟩ := s00 w hw
    obtain ⟨h2, e2⟩ := s01 w hw
    obtain ⟨h3, e3⟩ := s02 w hw
    have hlubw : lub (E 2 1) w ∈ E 2 1 := lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) w
    obtain ⟨w'', _, h4, e4, e5⟩ := hstep_z2 (lub (E 2 1) w) hlubw
    have it1 : (lub (Eo 2 1))^[1] (prependList [0, 0] w) = prependList [0, 1] w := h1
    have it2 : (lub (Eo 2 1))^[2] (prependList [0, 0] w) = prependList [0, 2] w := by
      rw [Function.iterate_succ_apply', it1, h2]
    have it3 : (lub (Eo 2 1))^[3] (prependList [0, 0] w) = prependList [0, 0] (lub (E 2 1) w) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', it2, h3]
    have it4 : (lub (Eo 2 1))^[4] (prependList [0, 0] w) = prependList [0] w'' := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', it3, h4]
    have it5 : (lub (Eo 2 1))^[5] (prependList [0, 0] w) = lub (Eo 2 1) (prependList [0] w'') := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', it4]
    rw [it1, it2, it3, it4, it5]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨h1, e1⟩ := s01 w hw
    obtain ⟨h2, e2⟩ := s02 w hw
    have hlubw : lub (E 2 1) w ∈ E 2 1 := lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) w
    obtain ⟨w'', _, h3, e3, e4⟩ := hstep_z2 (lub (E 2 1) w) hlubw
    have it1 : (lub (Eo 2 1))^[1] (prependList [0, 1] w) = prependList [0, 2] w := h1
    have it2 : (lub (Eo 2 1))^[2] (prependList [0, 1] w) = prependList [0, 0] (lub (E 2 1) w) := by
      rw [Function.iterate_succ_apply', it1, h2]
    have it3 : (lub (Eo 2 1))^[3] (prependList [0, 1] w) = prependList [0] w'' := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', it2, h3]
    have it4 : (lub (Eo 2 1))^[4] (prependList [0, 1] w) = lub (Eo 2 1) (prependList [0] w'') := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', it3]
    rw [it1, it2, it3, it4]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · obtain ⟨h1, e1⟩ := s002 w hw
    let w₁ := prependList [0] (lub (E 2 1) w)
    have hw₁ : w₁ ∈ Ep 2 1 :=
      prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) w)
    obtain ⟨h2, e2⟩ := s00 w₁ hw₁
    obtain ⟨h3, e3⟩ := s01 w₁ hw₁
    obtain ⟨h4, e4⟩ := s02 w₁ hw₁
    have hlubw₁ : lub (E 2 1) w₁ ∈ E 2 1 := lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) w₁
    obtain ⟨w₂, _, h5, e5, e6⟩ := hstep_z2 (lub (E 2 1) w₁) hlubw₁
    have it1 : (lub (Eo 2 1))^[1] (prependList [0, 0, 2] w) = prependList [0, 0] w₁ := h1
    have it2 : (lub (Eo 2 1))^[2] (prependList [0, 0, 2] w) = prependList [0, 1] w₁ := by
      rw [Function.iterate_succ_apply', it1, h2]
    have it3 : (lub (Eo 2 1))^[3] (prependList [0, 0, 2] w) = prependList [0, 2] w₁ := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', it2, h3]
    have it4 : (lub (Eo 2 1))^[4] (prependList [0, 0, 2] w) =
        prependList [0, 0] (lub (E 2 1) w₁) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', it3, h4]
    have it5 : (lub (Eo 2 1))^[5] (prependList [0, 0, 2] w) = prependList [0] w₂ := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', it4, h5]
    have it6 : (lub (Eo 2 1))^[6] (prependList [0, 0, 2] w) =
        lub (Eo 2 1) (prependList [0] w₂) := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply', it5]
    rw [it1, it2, it3, it4, it5, it6]
    dsimp only [w₁] at e2 e3 e4 e5 ⊢
    exact ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem hasCollision_of_eo_iterate_gain {G : ℕ → ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ E 2 1)
    {n t₁ : ℕ} (hn : 1 ≤ n) (ht : t₁ < ε 0)
    (hδ_mem : Finsupp.single 0 t₁ + (lub (Eo 2 1))^[n] (tailTuple ε) ∈ E 2 1)
    (hgain : evalSeq G ((lub (Eo 2 1))^[n] (tailTuple ε)) =
      evalSeq G (tailTuple ε) + (ε 0 - t₁) * G 0) :
    HasCollision 2 1 G ε := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hcolex := toColex_lt_single_zero_add_iterate_lub_eo hg hh hε hn t₁
  have hε_decomp : Finsupp.single 0 (ε 0) + tailTuple ε = ε := by
    rw [← headTuple_def, headTuple_add_tailTuple]
  refine (hasCollision_def 2 1 G ε).mpr
    ⟨Finsupp.single 0 t₁ + (lub (Eo 2 1))^[n] (tailTuple ε), hδ_mem, hcolex, ?_⟩
  conv_lhs => rw [← hε_decomp]
  rw [evalSeq_add, evalSeq_single, evalSeq_add, evalSeq_single, hgain]
  have hmul : t₁ * G 0 + (ε 0 - t₁) * G 0 = ε 0 * G 0 := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ht.le]
  omega

private theorem ep_2_1_cases {u : ℕ →₀ ℕ} (hu : u ∈ Ep 2 1) :
    (∃ w ∈ Ep 2 1, u = prependList [0] w) ∨
      (∃ w ∈ Ep 2 1, u = prependList [1] w) ∨
      (∃ w ∈ Ep 2 1, u = prependList [0, 2] w) := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  rcases ep_cases_left hu with rfl | ⟨c, hc, w, hw, rfl⟩ | ⟨c, hc, w, hw, rfl⟩
  · exact .inl ⟨0, zero_mem_ep hg hh, by ext k; cases k <;> simp⟩
  · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · exact .inl ⟨w, hw, rfl⟩
    · exact .inr (.inl ⟨w, hw, rfl⟩)
  · obtain rfl : c = 0 := by omega
    exact .inr (.inr ⟨w, hw, rfl⟩)

/-- Complete reduced-prefix characterization of non-unique expansions for `(g, h) = (2, 1)`
(`prop:list-A` and Appendix Table 1): for each `(x, y) ∈ nonUniquePairs21` and
`G = recSeq 2 1 x y`, `table1Prefixes x y` has pairwise disjoint `Ep 2 1`-extensions and
`HasCollision 2 1 G ε ↔ ∃ v ∈ table1Prefixes x y, ∃ w ∈ Ep 2 1, ε = prependList v w`. -/
theorem prop_list_A {x y : ℕ} (hxy : (x, y) ∈ nonUniquePairs21) :
    let G := recSeq 2 1 x y
    let P := table1Prefixes x y
    (∀ v ∈ P, IsEList 2 1 v ∧ 1 ≤ v.length) ∧
      (∀ v₁ ∈ P, ∀ v₂ ∈ P, ∀ w₁ ∈ Ep 2 1, ∀ w₂ ∈ Ep 2 1,
        prependList v₁ w₁ = prependList v₂ w₂ → v₁ = v₂ ∧ w₁ = w₂) ∧
      (∀ ε ∈ E 2 1,
        HasCollision 2 1 G ε ↔ ∃ v ∈ P, ∃ w ∈ Ep 2 1, ε = prependList v w) := by
  dsimp only
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have h1lt2 : 1 < (2 : ℕ) := Nat.one_lt_two
  set G := recSeq 2 1 x y with hG_def
  have hrec : IsRecurrenceSeq 2 1 G := isRecurrenceSeq_recSeq 2 1 x y
  obtain ⟨g00, g01, g002⟩ := gains_2_1 hrec
  obtain ⟨s00, s01, s02, _⟩ := lub_eo_2_1_steps hrec
  have heL_2 : IsEList 2 1 [2] := (isEList_def 2 1 [2]).mpr (.inr ⟨[], rfl, .nil⟩)
  have heL_10 : IsEList 2 1 [1, 0] :=
    (isEList_def 2 1 _).mpr (.inl (isEpList_cons_single h1lt2 (isEpList_cons_single hg .nil)))
  have heL_20 : IsEList 2 1 [2, 0] :=
    (isEList_def 2 1 _).mpr (.inr ⟨[0], rfl, isEpList_cons_single hg .nil⟩)
  have heL_21 : IsEList 2 1 [2, 1] :=
    (isEList_def 2 1 _).mpr (.inr ⟨[1], rfl, isEpList_cons_single h1lt2 .nil⟩)
  have heL_102 : IsEList 2 1 [1, 0, 2] :=
    (isEList_def 2 1 _).mpr (.inl (isEpList_cons_single h1lt2 (isEpList_cons_pair hh .nil)))
  have heL_202 : IsEList 2 1 [2, 0, 2] :=
    (isEList_def 2 1 _).mpr (.inr ⟨[0, 2], rfl, isEpList_cons_pair hh .nil⟩)
  have heL_211 : IsEList 2 1 [2, 1, 1] :=
    (isEList_def 2 1 _).mpr (.inr
      ⟨[1, 1], rfl, isEpList_cons_single h1lt2 (isEpList_cons_single h1lt2 .nil)⟩)
  have heL_201 : IsEList 2 1 [2, 0, 1] :=
    (isEList_def 2 1 _).mpr (.inr
      ⟨[0, 1], rfl, isEpList_cons_single hg (isEpList_cons_single h1lt2 .nil)⟩)
  have hit_mem_e : ∀ (ε : ℕ →₀ ℕ), ε ∈ E 2 1 → ∀ n : ℕ,
      Finsupp.single 0 0 + (lub (Eo 2 1))^[n] (tailTuple ε) ∈ E 2 1 := by
    intro ε hε n; simp only [Finsupp.single_zero, zero_add]
    exact (mem_eo_iff.mp (iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε) n)).1
  have ht2 : ∀ a b : ℕ, ∀ w : ℕ →₀ ℕ, tailTuple (prependList [a, b] w) = prependList [0, b] w := by
    intro a b w; ext k; rcases k with _ | _ | k <;> simp [tailTuple_def]
  have ht3 : ∀ a b c : ℕ, ∀ w : ℕ →₀ ℕ,
      tailTuple (prependList [a, b, c] w) = prependList [0, b, c] w := by
    intro a b c w; ext k; rcases k with _ | _ | _ | k <;> simp [tailTuple_def]
  have hdisj_20_a02 : ∀ (a b : ℕ) {w₁ w₂ : ℕ →₀ ℕ}, w₁ ∈ Ep 2 1 → w₂ ∈ Ep 2 1 →
      prependList [a, 0] w₁ ≠ prependList [b, 0, 2] w₂ := by
    intro a b w₁ w₂ hw₁ hw₂ heq
    have hs2 : w₁ = prependList [2] w₂ := by
      simpa only [shiftLeft_prependList_cons, prependList_nil] using
        congrArg (fun f ↦ shiftLeft (shiftLeft f)) heq
    exact Set.disjoint_left.mp (ep_disjoint_em 2 1) hw₁ (hs2 ▸ prependList_mem_em hw₂)
  have hcol_split : ∀ (hG : InHClass 2 1 G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E 2 1),
      HasCollision 2 1 G ε →
      ∃ n m ℓ δ, 0 < n ∧ δ ∈ E 2 1 ∧ δ 0 < ε 0 ∧ (ε 0 = 1 ∨ ε 0 = 2) ∧
        0 < m ∧ G 0 ≤ m ∧ ℓ ≤ 1 ∧ n = m + ℓ ∧
        (ℓ = 0 → m ≤ 3) ∧ (ℓ = 1 → m ≤ 5) ∧
        (m : ℝ) ≤ (G 0 : ℝ) / (G 1 : ℝ) * (2 - (ℓ : ℝ)) ∧
        (ε 0 - δ 0) * G 0 = m * G 1 + ℓ * G 0 ∧
        evalSeq G ((lub (Eo 2 1))^[n] (tailTuple ε)) =
          evalSeq G (tailTuple ε) + (ε 0 - δ 0) * G 0 ∧
        ∃ u ∈ Ep 2 1, ε = prependList [ε 0] u := by
    intro hG ε hε hcol
    obtain ⟨δ, hδ, hlt, heq⟩ := (hasCollision_def 2 1 G ε).mp hcol
    obtain ⟨n, γ, hn_pos, hn_eq, hlen, hm_pos, _, _, hw_eval, _, hd_eq_w⟩ :=
      (initial_values_iff hg hh hG hε hδ hlt).mp heq
    have hb := ell_bounds hg hh hG hε hδ hlt heq hm_pos hw_eval
    have hb1 := hb.2.2.2.2.2.2.1 (by omega : 1 ≤ 2)
    let m := countG2 γ
    let ℓ := countHG1 γ
    have hℓ_le1 : ℓ ≤ 1 := by have := hb1.2.2.2.2.1; omega
    have hm_ge : G 0 ≤ m := hb.2.2.2.2.1
    have hlen' : n = m + ℓ := by
      have := pathLength_eq_countG2_add_countHG1 γ; omega
    have hm0 : ℓ = 0 → m ≤ 3 := fun hz ↦ by have := hb.2.2.2.2.2.1; omega
    have hm1 : ℓ = 1 → m ≤ 5 := fun h1' ↦ by have := hb.2.2.2.2.2.1; omega
    have hm_real : (m : ℝ) ≤ (G 0 : ℝ) / (G 1 : ℝ) * (2 - (ℓ : ℝ)) := by
      simpa using (le_min_iff.mp hb1.2.2.2.2.2.2.1).1
    have hwt : pathWeight 2 1 G γ = m * G 1 + ℓ * G 0 := by
      simpa [m, ℓ] using pathWeight_eq 2 1 G γ
    have hpos_wt : 0 < pathWeight 2 1 G γ := by
      rw [hwt]; exact Nat.add_pos_left (Nat.mul_pos hm_pos ((inHClass_def.mp hG).1 1)) _
    have h0lt : δ 0 < ε 0 := by
      by_contra hge
      rw [show ε 0 - δ 0 = 0 by omega, zero_mul] at hd_eq_w; omega
    have hε0_bd : ε 0 ≤ 2 := by
      have := mem_nnb_iff.mp (mem_e_mem_nnb hε) 0; rw [baseBound_def] at this; omega
    have hε_u : ∃ u ∈ Ep 2 1, ε = prependList [ε 0] u := by
      rcases e_cases_left hε with hEp | ⟨u, hu, heq_u⟩
      · rcases ep_cases_left hEp with rfl | ⟨c, _, u, hu, heq_u⟩ | ⟨c, hc, _, _, heq_u⟩
        · simp at h0lt
        · have hc_eq : ε 0 = c := by simpa using congrArg (· 0) heq_u
          exact ⟨u, hu, hc_eq ▸ heq_u⟩
        · have hc0 : ε 0 = 0 := by have := congrArg (· 0) heq_u; simp at this; omega
          omega
      · have h2 : ε 0 = 2 := by simpa using congrArg (· 0) heq_u
        exact ⟨u, hu, h2 ▸ heq_u⟩
    have hev_eq : evalSeq G ((lub (Eo 2 1))^[n] (tailTuple ε)) =
        evalSeq G (tailTuple ε) + (ε 0 - δ 0) * G 0 := by
      have hdecomp_ε : Finsupp.single 0 (ε 0) + tailTuple ε = ε := by
        rw [← headTuple_def, headTuple_add_tailTuple]
      have hdecomp_δ : Finsupp.single 0 (δ 0) + tailTuple δ = δ := by
        rw [← headTuple_def, headTuple_add_tailTuple]
      have heq' := heq
      rw [← hdecomp_ε, ← hdecomp_δ, evalSeq_add, evalSeq_single, evalSeq_add, evalSeq_single,
        ← hn_eq] at heq'
      have hmul : δ 0 * G 0 + (ε 0 - δ 0) * G 0 = ε 0 * G 0 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le h0lt.le]
      omega
    rw [hwt] at hd_eq_w
    exact ⟨n, m, ℓ, δ, hn_pos, hδ, h0lt, by omega, hm_pos, hm_ge, hℓ_le1, hlen', hm0, hm1,
      hm_real, hd_eq_w, hev_eq, hε_u⟩
  have h01_step2 : ∀ v' ∈ Ep 2 1,
      (lub (Eo 2 1))^[2] (prependList [0, 1] v') = prependList [0, 0] (lub (E 2 1) v') ∧
      evalSeq G ((lub (Eo 2 1))^[2] (prependList [0, 1] v')) =
        evalSeq G (prependList [0, 1] v') + (G 1 + G 0) := by
    intro v' hv'
    obtain ⟨h1, e1⟩ := s01 v' hv'
    obtain ⟨h2, e2⟩ := s02 v' hv'
    have hit : (lub (Eo 2 1))^[2] (prependList [0, 1] v') =
        prependList [0, 0] (lub (E 2 1) v') := by
      rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
    exact ⟨hit, by rw [hit]; omega⟩
  have h00_step3 : ∀ v' ∈ Ep 2 1,
      (lub (Eo 2 1))^[3] (prependList [0, 0] v') = prependList [0, 0] (lub (E 2 1) v') ∧
      evalSeq G ((lub (Eo 2 1))^[3] (prependList [0, 0] v')) =
        evalSeq G (prependList [0, 0] v') + (2 * G 1 + G 0) := by
    intro v' hv'
    obtain ⟨h1, e1⟩ := s00 v' hv'
    obtain ⟨h2, e2⟩ := s01 v' hv'
    obtain ⟨h3, e3⟩ := s02 v' hv'
    have hit : (lub (Eo 2 1))^[3] (prependList [0, 0] v') =
        prependList [0, 0] (lub (E 2 1) v') := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_one, h1, h2, h3]
    exact ⟨hit, by rw [hit]; omega⟩
  have hlub_non1_ep : ∀ v' : ℕ →₀ ℕ,
      ((∃ w ∈ Ep 2 1, v' = prependList [0] w) ∨ (∃ w ∈ Ep 2 1, v' = prependList [0, 2] w)) →
      lub (E 2 1) v' ∈ Ep 2 1 := by
    rintro v' (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [lub_e_2_1_cases.1 w hw]; exact prependList_mem_ep (isEpList_cons_single h1lt2 .nil) hw
    · rw [lub_e_2_1_cases.2.2 w hw, show [0, 0] = [0] ++ [0] from rfl, prependList_append]
      exact prependList_mem_ep (isEpList_cons_single hg .nil)
        (prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) w))
  simp only [nonUniquePairs21, Finset.mem_insert, Finset.mem_singleton] at hxy
  rcases hxy with h12 | h21 | h32 | h31 | h41 | h51
  · -- Case `(1, 2)`
    injection h12 with hx hy; subst hx; subst hy
    have hG : InHClass 2 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩,
        by omega⟩
    have hP : table1Prefixes 1 2 = {[2]} := by simp [table1Prefixes]
    rw [hP]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · intro v hv; rw [Finset.mem_singleton.mp hv]; exact ⟨heL_2, by simp⟩
    · intro v₁ hv₁ v₂ hv₂ w₁ _ w₂ _ heq
      rw [Finset.mem_singleton.mp hv₁, Finset.mem_singleton.mp hv₂] at heq ⊢
      exact ⟨rfl, (prependList_inj_right [2]).mp heq⟩
    · simp only [Finset.mem_singleton, exists_eq_left]
      refine ⟨fun hcol ↦ ?_, fun ⟨w, hw, hε_eq⟩ ↦ ?_⟩
      · obtain ⟨_, m, ℓ, δ, _, _, h0lt, _, hm_pos, _, _, _, _, _, _, hd_eq, _, u, hu, hε_eq⟩ :=
          hcol_split hG hε hcol
        have hG0 : G 0 = 1 := by rw [hG_def, recSeq_zero]
        have hG1 : G 1 = 2 := by rw [hG_def, recSeq_one]
        rw [hG0, hG1] at hd_eq
        have hε2 : ε 0 = 2 := by omega
        exact ⟨u, hu, hε2 ▸ hε_eq⟩
      · subst hε_eq
        have hG0 : G 0 = 1 := by rw [hG_def, recSeq_zero]
        have hG1 : G 1 = 2 := by rw [hG_def, recSeq_one]
        rcases ep_2_1_cases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · have heq : prependList [2] (prependList [0] u) = prependList [2, 0] u := by
            rw [show [2, 0] = [2] ++ [0] from rfl, prependList_append]
          rw [heq] at hε ⊢
          exact hasCollision_of_eo_iterate_gain hε le_rfl (t₁ := 0) (by simp)
            (hit_mem_e _ hε 1) (by rw [ht2, (g00 u hu).1, hG0, hG1]; simp)
        · have heq : prependList [2] (prependList [1] u) = prependList [2, 1] u := by
            rw [show [2, 1] = [2] ++ [1] from rfl, prependList_append]
          rw [heq] at hε ⊢
          exact hasCollision_of_eo_iterate_gain hε le_rfl (t₁ := 0) (by simp)
            (hit_mem_e _ hε 1) (by rw [ht2, (g01 u hu).1, hG0, hG1]; simp)
        · have heq : prependList [2] (prependList [0, 2] u) = prependList [2, 0, 2] u := by
            rw [show [2, 0, 2] = [2] ++ [0, 2] from rfl, prependList_append]
          rw [heq] at hε ⊢
          exact hasCollision_of_eo_iterate_gain hε le_rfl (t₁ := 0) (by simp)
            (hit_mem_e _ hε 1) (by rw [ht3, (g002 u hu).2.1, hG0, hG1]; simp)
  · -- Case `(2, 1)`
    injection h21 with hx hy; subst hx; subst hy
    have hG : InHClass 2 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩,
        by omega⟩
    have hG0 : G 0 = 2 := by rw [hG_def, recSeq_zero]
    have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
    have hP : table1Prefixes 2 1 = {[1, 0], [2, 0], [2, 1], [1, 0, 2], [2, 0, 2]} := by
      simp [table1Prefixes]
    rw [hP]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨heL_10, by simp⟩
      · exact ⟨heL_20, by simp⟩
      · exact ⟨heL_21, by simp⟩
      · exact ⟨heL_102, by simp⟩
      · exact ⟨heL_202, by simp⟩
    · intro v₁ hv₁ v₂ hv₂ w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv₂ with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, (prependList_inj_right [1, 0]).mp heq⟩
      · have := congrArg (· 0) heq; simp at this
      · have := congrArg (· 0) heq; simp at this
      · exact absurd heq (hdisj_20_a02 1 1 hw₁ hw₂)
      · exact absurd heq (hdisj_20_a02 1 2 hw₁ hw₂)
      · have := congrArg (· 0) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [2, 0]).mp heq⟩
      · have := congrArg (· 1) heq; simp at this
      · exact absurd heq (hdisj_20_a02 2 1 hw₁ hw₂)
      · exact absurd heq (hdisj_20_a02 2 2 hw₁ hw₂)
      · have := congrArg (· 0) heq; simp at this
      · have := congrArg (· 1) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [2, 1]).mp heq⟩
      · have := congrArg (· 1) heq; simp at this
      · have := congrArg (· 1) heq; simp at this
      · exact absurd heq.symm (hdisj_20_a02 1 1 hw₂ hw₁)
      · exact absurd heq.symm (hdisj_20_a02 2 1 hw₂ hw₁)
      · have := congrArg (· 1) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [1, 0, 2]).mp heq⟩
      · have := congrArg (· 0) heq; simp at this
      · exact absurd heq.symm (hdisj_20_a02 1 2 hw₂ hw₁)
      · exact absurd heq.symm (hdisj_20_a02 2 2 hw₂ hw₁)
      · have := congrArg (· 1) heq; simp at this
      · have := congrArg (· 0) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [2, 0, 2]).mp heq⟩
    · refine ⟨fun hcol ↦ ?_, fun ⟨v, hv, w, hw, hε_eq⟩ ↦ ?_⟩
      · obtain ⟨n, m, ℓ, δ, _, _, h0lt, hε012, _, _, hℓ1, hlen', _, _, _, hd_eq, hev_n,
          u, hu, hε_eq⟩ := hcol_split hG hε hcol
        rw [hG0, hG1] at hd_eq; rw [hG0] at hev_n
        rcases ep_2_1_cases hu with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · rcases hε012 with h1 | h2
          · refine ⟨[1, 0], by simp, w, hw, ?_⟩
            rw [h1] at hε_eq; simpa [← prependList_append] using hε_eq
          · refine ⟨[2, 0], by simp, w, hw, ?_⟩
            rw [h2] at hε_eq; simpa [← prependList_append] using hε_eq
        · rcases hε012 with h1 | h2
          · exfalso
            have hn2 : n = 2 ∧ δ 0 = 0 := by omega
            have hε11 : ε = prependList [1, 1] w := by
              rw [h1] at hε_eq; simpa [← prependList_append] using hε_eq
            rw [hn2.1, h1, hn2.2, hε11, ht2, (g01 w hw).2.1, hG0, hG1] at hev_n
            omega
          · refine ⟨[2, 1], by simp, w, hw, ?_⟩
            rw [h2] at hε_eq; simpa [← prependList_append] using hε_eq
        · rcases hε012 with h1 | h2
          · refine ⟨[1, 0, 2], by simp, w, hw, ?_⟩
            rw [h1] at hε_eq; simpa [← prependList_append] using hε_eq
          · refine ⟨[2, 0, 2], by simp, w, hw, ?_⟩
            rw [h2] at hε_eq; simpa [← prependList_append] using hε_eq
      · subst hε_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact hasCollision_of_eo_iterate_gain hε (n := 2) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 2) (by rw [ht2, (g00 w hw).2.1, hG0, hG1]; simp)
        · exact hasCollision_of_eo_iterate_gain hε (n := 3) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 3) (by rw [ht2, (g00 w hw).2.2.1, hG0, hG1]; simp)
        · exact hasCollision_of_eo_iterate_gain hε (n := 3) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 3) (by rw [ht2, (g01 w hw).2.2.1, hG0, hG1]; simp)
        · exact hasCollision_of_eo_iterate_gain hε (n := 2) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 2) (by rw [ht3, (g002 w hw).2.2.1, hG0, hG1]; simp)
        · have hδ1_mem : Finsupp.single 0 1 +
              (lub (Eo 2 1))^[2] (tailTuple (prependList [2, 0, 2] w)) ∈ E 2 1 := by
            rw [ht3, (g002 w hw).1]
            have hw₁ : prependList [0] (lub (E 2 1) w) ∈ Ep 2 1 :=
              prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb 2 1) (e_infinite hg hh) w)
            have heq1 : Finsupp.single 0 1 + prependList [0, 1] (prependList [0] (lub (E 2 1) w)) =
                prependList [1, 1] (prependList [0] (lub (E 2 1) w)) := by
              ext k; rcases k with _ | _ | k <;> simp
            rw [heq1]
            exact prependList_mem_e_of_isEList
              ((isEList_def 2 1 _).mpr
                (.inl (isEpList_cons_single h1lt2 (isEpList_cons_single h1lt2 .nil)))) hw₁
          exact hasCollision_of_eo_iterate_gain hε (n := 2) (by omega) (t₁ := 1) (by simp)
            hδ1_mem (by rw [ht3, (g002 w hw).2.2.1, hG0, hG1]; simp)
  · -- Case `(3, 2)`
    injection h32 with hx hy; subst hx; subst hy
    have hG : InHClass 2 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩,
        by omega⟩
    have hG0 : G 0 = 3 := by rw [hG_def, recSeq_zero]
    have hG1 : G 1 = 2 := by rw [hG_def, recSeq_one]
    have hP : table1Prefixes 3 2 = {[2, 0, 2]} := by simp [table1Prefixes]
    rw [hP]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · intro v hv; rw [Finset.mem_singleton.mp hv]; exact ⟨heL_202, by simp⟩
    · intro v₁ hv₁ v₂ hv₂ w₁ _ w₂ _ heq
      rw [Finset.mem_singleton.mp hv₁, Finset.mem_singleton.mp hv₂] at heq ⊢
      exact ⟨rfl, (prependList_inj_right [2, 0, 2]).mp heq⟩
    · simp only [Finset.mem_singleton, exists_eq_left]
      refine ⟨fun hcol ↦ ?_, fun ⟨w, hw, hε_eq⟩ ↦ ?_⟩
      · obtain ⟨n, m, ℓ, δ, _, _, h0lt, _, _, hm_ge, hℓ1, hlen', hm0, _, hm_real, hd_eq, hev_n,
          u, hu, hε_eq⟩ := hcol_split hG hε hcol
        rw [hG0] at hm_ge hev_n; rw [hG0, hG1] at hm_real hd_eq
        have hℓ0 : ℓ = 0 := by
          rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
          · rfl
          · have hm_lt : (m : ℝ) < 3 := by norm_num at hm_real; linarith
            have hm_ge' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
            linarith
        have hm3 : m = 3 := by have := hm0 hℓ0; omega
        have hn3 : n = 3 ∧ ε 0 = 2 ∧ δ 0 = 0 := by omega
        rw [hn3.1, hn3.2.1, hn3.2.2] at hev_n; rw [hn3.2.1] at hε_eq
        rcases ep_2_1_cases hu with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · exfalso
          have hε20 : ε = prependList [2, 0] w := by simpa [← prependList_append] using hε_eq
          rw [hε20, ht2, (g00 w hw).2.2.1, hG0, hG1] at hev_n; omega
        · exfalso
          have hε21 : ε = prependList [2, 1] w := by simpa [← prependList_append] using hε_eq
          rw [hε21, ht2, (g01 w hw).2.2.1, hG0, hG1] at hev_n; omega
        · exact ⟨w, hw, by simpa [← prependList_append] using hε_eq⟩
      · subst hε_eq
        exact hasCollision_of_eo_iterate_gain hε (n := 3) (by omega) (t₁ := 0) (by simp)
          (hit_mem_e _ hε 3) (by rw [ht3, (g002 w hw).2.2.2.1, hG0, hG1]; simp)
  · -- Case `(3, 1)`
    injection h31 with hx hy; subst hx; subst hy
    have hG : InHClass 2 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩,
        by omega⟩
    have hG0 : G 0 = 3 := by rw [hG_def, recSeq_zero]
    have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
    have hP : table1Prefixes 3 1 = {[2], [1, 0, 2]} := by simp [table1Prefixes]
    rw [hP]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨heL_2, by simp⟩
      · exact ⟨heL_102, by simp⟩
    · intro v₁ hv₁ v₂ hv₂ w₁ _ w₂ _ heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact ⟨rfl, (prependList_inj_right [2]).mp heq⟩
      · have := congrArg (· 0) heq; simp at this
      · have := congrArg (· 0) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [1, 0, 2]).mp heq⟩
    · refine ⟨fun hcol ↦ ?_, fun ⟨v, hv, w, hw, hε_eq⟩ ↦ ?_⟩
      · obtain ⟨n, m, ℓ, δ, _, _, h0lt, hε012, _, hm_ge, hℓ1, hlen', _, _, _, hd_eq, hev_n,
          u, hu, hε_eq⟩ := hcol_split hG hε hcol
        rw [hG0] at hm_ge hev_n; rw [hG0, hG1] at hd_eq
        rcases hε012 with h1 | h2
        · have hn3 : n = 3 ∧ δ 0 = 0 := by omega
          rw [hn3.1, h1, hn3.2] at hev_n; rw [h1] at hε_eq
          rcases ep_2_1_cases hu with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · exfalso
            have hε10 : ε = prependList [1, 0] w := by simpa [← prependList_append] using hε_eq
            rw [hε10, ht2, (g00 w hw).2.2.1, hG0, hG1] at hev_n; omega
          · exfalso
            have hε11 : ε = prependList [1, 1] w := by simpa [← prependList_append] using hε_eq
            rw [hε11, ht2, (g01 w hw).2.2.1, hG0, hG1] at hev_n; omega
          · exact ⟨[1, 0, 2], by simp, w, hw, by simpa [← prependList_append] using hε_eq⟩
        · exact ⟨[2], by simp, u, hu, h2 ▸ hε_eq⟩
      · subst hε_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · rcases ep_2_1_cases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          · have heq : prependList [2] (prependList [0] u) = prependList [2, 0] u := by
              rw [show [2, 0] = [2] ++ [0] from rfl, prependList_append]
            rw [heq] at hε ⊢
            exact hasCollision_of_eo_iterate_gain hε (n := 4) (by omega) (t₁ := 0) (by simp)
              (hit_mem_e _ hε 4) (by rw [ht2, (g00 u hu).2.2.2.1, hG0, hG1]; simp)
          · have heq : prependList [2] (prependList [1] u) = prependList [2, 1] u := by
              rw [show [2, 1] = [2] ++ [1] from rfl, prependList_append]
            rw [heq] at hε ⊢
            exact hasCollision_of_eo_iterate_gain hε (n := 4) (by omega) (t₁ := 0) (by simp)
              (hit_mem_e _ hε 4) (by rw [ht2, (g01 u hu).2.2.2, hG0, hG1]; simp)
          · have heq : prependList [2] (prependList [0, 2] u) = prependList [2, 0, 2] u := by
              rw [show [2, 0, 2] = [2] ++ [0, 2] from rfl, prependList_append]
            rw [heq] at hε ⊢
            exact hasCollision_of_eo_iterate_gain hε (n := 4) (by omega) (t₁ := 0) (by simp)
              (hit_mem_e _ hε 4) (by rw [ht3, (g002 u hu).2.2.2.2.1, hG0, hG1]; simp)
        · exact hasCollision_of_eo_iterate_gain hε (n := 3) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 3) (by rw [ht3, (g002 w hw).2.2.2.1, hG0, hG1]; simp)
  · -- Case `(4, 1)`
    injection h41 with hx hy; subst hx; subst hy
    have hG : InHClass 2 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩,
        by omega⟩
    have hG0 : G 0 = 4 := by rw [hG_def, recSeq_zero]
    have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
    have hP : table1Prefixes 4 1 = {[2, 0], [2, 1, 1], [2, 0, 2]} := by simp [table1Prefixes]
    rw [hP]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨heL_20, by simp⟩
      · exact ⟨heL_211, by simp⟩
      · exact ⟨heL_202, by simp⟩
    · intro v₁ hv₁ v₂ hv₂ w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl
      · exact ⟨rfl, (prependList_inj_right [2, 0]).mp heq⟩
      · have := congrArg (· 1) heq; simp at this
      · exact absurd heq (hdisj_20_a02 2 2 hw₁ hw₂)
      · have := congrArg (· 1) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [2, 1, 1]).mp heq⟩
      · have := congrArg (· 1) heq; simp at this
      · exact absurd heq.symm (hdisj_20_a02 2 2 hw₂ hw₁)
      · have := congrArg (· 1) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [2, 0, 2]).mp heq⟩
    · refine ⟨fun hcol ↦ ?_, fun ⟨v, hv, w, hw, hε_eq⟩ ↦ ?_⟩
      · obtain ⟨n, m, ℓ, δ, _, _, h0lt, _, _, hm_ge, hℓ1, hlen', hm0, _, _, hd_eq, hev_n,
          u, hu, hε_eq⟩ := hcol_split hG hε hcol
        rw [hG0] at hm_ge hev_n; rw [hG0, hG1] at hd_eq
        have hℓ_eq1 : ℓ = 1 := by by_contra hz; have := hm0 (by omega); omega
        have hn5 : n = 5 ∧ ε 0 = 2 ∧ δ 0 = 0 := by omega
        rw [hn5.1, hn5.2.1, hn5.2.2] at hev_n; rw [hn5.2.1] at hε_eq
        rcases ep_2_1_cases hu with ⟨w, hw, rfl⟩ | ⟨v', hv', rfl⟩ | ⟨w, hw, rfl⟩
        · exact ⟨[2, 0], by simp, w, hw, by simpa [← prependList_append] using hε_eq⟩
        · rcases ep_2_1_cases hv' with ⟨w, hw, hv'_eq⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, hv'_eq⟩
          · exfalso
            have hz_ep : lub (E 2 1) v' ∈ Ep 2 1 := hlub_non1_ep v' (.inl ⟨w, hw, hv'_eq⟩)
            have hε21 : ε = prependList [2, 1] v' := by simpa [← prependList_append] using hε_eq
            have hit5 : (lub (Eo 2 1))^[5] (prependList [0, 1] v') =
                (lub (Eo 2 1))^[3] (prependList [0, 0] (lub (E 2 1) v')) := by
              rw [show (5 : ℕ) = 3 + 2 from rfl, Function.iterate_add_apply, (h01_step2 v' hv').1]
            rw [hε21, ht2, hit5, (g00 _ hz_ep).2.2.1, ← (h01_step2 v' hv').1,
              (h01_step2 v' hv').2, hG0, hG1] at hev_n
            omega
          · refine ⟨[2, 1, 1], by simp, w, hw, ?_⟩
            simpa [← prependList_append] using hε_eq
          · exfalso
            have hz_ep : lub (E 2 1) v' ∈ Ep 2 1 := hlub_non1_ep v' (.inr ⟨w, hw, hv'_eq⟩)
            have hε21 : ε = prependList [2, 1] v' := by simpa [← prependList_append] using hε_eq
            have hit5 : (lub (Eo 2 1))^[5] (prependList [0, 1] v') =
                (lub (Eo 2 1))^[3] (prependList [0, 0] (lub (E 2 1) v')) := by
              rw [show (5 : ℕ) = 3 + 2 from rfl, Function.iterate_add_apply, (h01_step2 v' hv').1]
            rw [hε21, ht2, hit5, (g00 _ hz_ep).2.2.1, ← (h01_step2 v' hv').1,
              (h01_step2 v' hv').2, hG0, hG1] at hev_n
            omega
        · exact ⟨[2, 0, 2], by simp, w, hw, by simpa [← prependList_append] using hε_eq⟩
      · subst hε_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hasCollision_of_eo_iterate_gain hε (n := 5) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 5) (by rw [ht2, (g00 w hw).2.2.2.2, hG0, hG1]; simp)
        · have hv' : prependList [1] w ∈ Ep 2 1 :=
            prependList_mem_ep (isEpList_cons_single h1lt2 .nil) hw
          have h011 : prependList [0, 1, 1] w = prependList [0, 1] (prependList [1] w) := by
            rw [show [0, 1, 1] = [0, 1] ++ [1] from rfl, prependList_append]
          have h002 : prependList [0, 0] (lub (E 2 1) (prependList [1] w)) =
              prependList [0, 0, 2] w := by
            rw [lub_e_2_1_cases.2.1 w hw, show [0, 0, 2] = [0, 0] ++ [2] from rfl,
              prependList_append]
          have hit5 : (lub (Eo 2 1))^[5] (prependList [0, 1, 1] w) =
              (lub (Eo 2 1))^[3] (prependList [0, 0, 2] w) := by
            rw [h011, show (5 : ℕ) = 3 + 2 from rfl, Function.iterate_add_apply,
              (h01_step2 _ hv').1, h002]
          exact hasCollision_of_eo_iterate_gain hε (n := 5) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 5) (by
              have hev2 := (h01_step2 _ hv').2
              rw [(h01_step2 _ hv').1, h002, ← h011] at hev2
              rw [ht3, hit5, (g002 w hw).2.2.2.1, hev2, hG0, hG1]; simp)
        · exact hasCollision_of_eo_iterate_gain hε (n := 5) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 5) (by rw [ht3, (g002 w hw).2.2.2.2.2.1, hG0, hG1]; simp)
  · -- Case `(5, 1)`
    injection h51 with hx hy; subst hx; subst hy
    have hG : InHClass 2 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩,
        by omega⟩
    have hG0 : G 0 = 5 := by rw [hG_def, recSeq_zero]
    have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
    have hP : table1Prefixes 5 1 = {[2, 0, 1], [2, 0, 2]} := by simp [table1Prefixes]
    rw [hP]
    refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨heL_201, by simp⟩
      · exact ⟨heL_202, by simp⟩
    · intro v₁ hv₁ v₂ hv₂ w₁ _ w₂ _ heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact ⟨rfl, (prependList_inj_right [2, 0, 1]).mp heq⟩
      · have := congrArg (· 2) heq; simp at this
      · have := congrArg (· 2) heq; simp at this
      · exact ⟨rfl, (prependList_inj_right [2, 0, 2]).mp heq⟩
    · refine ⟨fun hcol ↦ ?_, fun ⟨v, hv, w, hw, hε_eq⟩ ↦ ?_⟩
      · obtain ⟨n, m, ℓ, δ, _, _, h0lt, _, _, hm_ge, hℓ1, hlen', hm0, hm1, _, hd_eq, hev_n,
          u, hu, hε_eq⟩ := hcol_split hG hε hcol
        rw [hG0] at hm_ge hev_n; rw [hG0, hG1] at hd_eq
        have hℓ_eq1 : ℓ = 1 := by by_contra hz; have := hm0 (by omega); omega
        have hm_eq5 : m = 5 := by have := hm1 hℓ_eq1; omega
        have hn6 : n = 6 ∧ ε 0 = 2 ∧ δ 0 = 0 := by omega
        rw [hn6.1, hn6.2.1, hn6.2.2] at hev_n; rw [hn6.2.1] at hε_eq
        rcases ep_2_1_cases hu with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨w, hw, rfl⟩
        · rcases ep_2_1_cases hv' with ⟨w, hw, hv'_eq⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, hv'_eq⟩
          · exfalso
            have hz_ep : lub (E 2 1) v' ∈ Ep 2 1 := hlub_non1_ep v' (.inl ⟨w, hw, hv'_eq⟩)
            have hε20 : ε = prependList [2, 0] v' := by simpa [← prependList_append] using hε_eq
            have hit6 : (lub (Eo 2 1))^[6] (prependList [0, 0] v') =
                (lub (Eo 2 1))^[3] (prependList [0, 0] (lub (E 2 1) v')) := by
              rw [show (6 : ℕ) = 3 + 3 from rfl, Function.iterate_add_apply, (h00_step3 v' hv').1]
            rw [hε20, ht2, hit6, (g00 _ hz_ep).2.2.1, ← (h00_step3 v' hv').1,
              (h00_step3 v' hv').2, hG0, hG1] at hev_n
            omega
          · exact ⟨[2, 0, 1], by simp, w, hw, by simpa [← prependList_append] using hε_eq⟩
          · exfalso
            have hz_ep : lub (E 2 1) v' ∈ Ep 2 1 := hlub_non1_ep v' (.inr ⟨w, hw, hv'_eq⟩)
            have hε20 : ε = prependList [2, 0] v' := by simpa [← prependList_append] using hε_eq
            have hit6 : (lub (Eo 2 1))^[6] (prependList [0, 0] v') =
                (lub (Eo 2 1))^[3] (prependList [0, 0] (lub (E 2 1) v')) := by
              rw [show (6 : ℕ) = 3 + 3 from rfl, Function.iterate_add_apply, (h00_step3 v' hv').1]
            rw [hε20, ht2, hit6, (g00 _ hz_ep).2.2.1, ← (h00_step3 v' hv').1,
              (h00_step3 v' hv').2, hG0, hG1] at hev_n
            omega
        · exfalso
          have hε21 : ε = prependList [2, 1] v' := by simpa [← prependList_append] using hε_eq
          rcases ep_2_1_cases hv' with ⟨w, hw, hv'_eq⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, hv'_eq⟩
          · have hz_ep : lub (E 2 1) v' ∈ Ep 2 1 := hlub_non1_ep v' (.inl ⟨w, hw, hv'_eq⟩)
            have hit6 : (lub (Eo 2 1))^[6] (prependList [0, 1] v') =
                (lub (Eo 2 1))^[4] (prependList [0, 0] (lub (E 2 1) v')) := by
              rw [show (6 : ℕ) = 4 + 2 from rfl, Function.iterate_add_apply, (h01_step2 v' hv').1]
            rw [hε21, ht2, hit6, (g00 _ hz_ep).2.2.2.1, ← (h01_step2 v' hv').1,
              (h01_step2 v' hv').2, hG0, hG1] at hev_n
            omega
          · have h002 : prependList [0, 0] (lub (E 2 1) (prependList [1] w)) =
                prependList [0, 0, 2] w := by
              rw [lub_e_2_1_cases.2.1 w hw, show [0, 0, 2] = [0, 0] ++ [2] from rfl,
                prependList_append]
            have hit6 : (lub (Eo 2 1))^[6] (prependList [0, 1] (prependList [1] w)) =
                (lub (Eo 2 1))^[4] (prependList [0, 0, 2] w) := by
              rw [show (6 : ℕ) = 4 + 2 from rfl, Function.iterate_add_apply,
                (h01_step2 _ hv').1, h002]
            have hev2 := (h01_step2 _ hv').2
            rw [(h01_step2 _ hv').1, h002] at hev2
            rw [hε21, ht2, hit6, (g002 w hw).2.2.2.2.1, hev2, hG0, hG1] at hev_n
            omega
          · have hz_ep : lub (E 2 1) v' ∈ Ep 2 1 := hlub_non1_ep v' (.inr ⟨w, hw, hv'_eq⟩)
            have hit6 : (lub (Eo 2 1))^[6] (prependList [0, 1] v') =
                (lub (Eo 2 1))^[4] (prependList [0, 0] (lub (E 2 1) v')) := by
              rw [show (6 : ℕ) = 4 + 2 from rfl, Function.iterate_add_apply, (h01_step2 v' hv').1]
            rw [hε21, ht2, hit6, (g00 _ hz_ep).2.2.2.1, ← (h01_step2 v' hv').1,
              (h01_step2 v' hv').2, hG0, hG1] at hev_n
            omega
        · exact ⟨[2, 0, 2], by simp, w, hw, by simpa [← prependList_append] using hε_eq⟩
      · subst hε_eq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · have hv' : prependList [1] w ∈ Ep 2 1 :=
            prependList_mem_ep (isEpList_cons_single h1lt2 .nil) hw
          have h001 : prependList [0, 0, 1] w = prependList [0, 0] (prependList [1] w) := by
            rw [show [0, 0, 1] = [0, 0] ++ [1] from rfl, prependList_append]
          have h002 : prependList [0, 0] (lub (E 2 1) (prependList [1] w)) =
              prependList [0, 0, 2] w := by
            rw [lub_e_2_1_cases.2.1 w hw, show [0, 0, 2] = [0, 0] ++ [2] from rfl,
              prependList_append]
          have hit6 : (lub (Eo 2 1))^[6] (prependList [0, 0, 1] w) =
              (lub (Eo 2 1))^[3] (prependList [0, 0, 2] w) := by
            rw [h001, show (6 : ℕ) = 3 + 3 from rfl, Function.iterate_add_apply,
              (h00_step3 _ hv').1, h002]
          exact hasCollision_of_eo_iterate_gain hε (n := 6) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 6) (by
              have hev3 := (h00_step3 _ hv').2
              rw [(h00_step3 _ hv').1, h002, ← h001] at hev3
              rw [ht3, hit6, (g002 w hw).2.2.2.1, hev3, hG0, hG1]; simp)
        · exact hasCollision_of_eo_iterate_gain hε (n := 6) (by omega) (t₁ := 0) (by simp)
            (hit_mem_e _ hε 6) (by rw [ht3, (g002 w hw).2.2.2.2.2.2, hG0, hG1]; simp)

/-! ### Part 4: Worked Algebraic Miracle (`exm:(2,1)`) and Second Main Theorem (`thm:main-2`) -/

/-- Worked details of `exm:(2,1)` for `(g, h) = (2, 1)`:
1. For `(G 0, G 1) = (2, 1)`, the sum of `ω ^ v.length` over the five reduced prefixes in
   `table1Prefixes 2 1` equals `3 ω ^ 2 + 2 ω ^ 3 = ω + ω ^ 2 + ω ^ 3`, `1 + ω - (ω + ω ^ 2 +
   ω ^ 3) = ω (1 + 2 ω)`, and `(r / (1 + ω)) * (1 + ω - ∑ ω ^ v.length) = 1`.
2. Missing positive integers: `1 ∉ RSet 2 1 (recSeq 2 1 3 2)`, `3 ∉ RSet 2 1 (recSeq 2 1 4 1)`,
   and `3, 4 ∉ RSet 2 1 (recSeq 2 1 5 1)`. -/
theorem example_2_1_details :
    let ω := omegaConst 2 1
    let G21 := recSeq 2 1 2 1
    (∑ v ∈ table1Prefixes 2 1, ω ^ v.length = 3 * ω ^ 2 + 2 * ω ^ 3) ∧
      3 * ω ^ 2 + 2 * ω ^ 3 = ω + ω ^ 2 + ω ^ 3 ∧
      1 + ω - (ω + ω ^ 2 + ω ^ 3) = ω * (1 + 2 * ω) ∧
      rConst 2 1 G21 = (3 + ω) / (1 + 2 * ω) ∧
      (rConst 2 1 G21 / (1 + ω)) * (1 + ω - ∑ v ∈ table1Prefixes 2 1, ω ^ v.length) = 1 ∧
      1 ∉ RSet 2 1 (recSeq 2 1 3 2) ∧
      3 ∉ RSet 2 1 (recSeq 2 1 4 1) ∧
      3 ∉ RSet 2 1 (recSeq 2 1 5 1) ∧
      4 ∉ RSet 2 1 (recSeq 2 1 5 1) := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hω_pos : 0 < omegaConst 2 1 := omegaConst_pos hh
  have hquad : 1 = 2 * omegaConst 2 1 + omegaConst 2 1 ^ 2 := by
    simpa using omegaConst_nat_pow_rec (g := 2) hh 0
  have hP : table1Prefixes 2 1 = {[1, 0], [2, 0], [2, 1], [1, 0, 2], [2, 0, 2]} := by
    simp [table1Prefixes]
  have hsum : ∑ v ∈ table1Prefixes 2 1, omegaConst 2 1 ^ v.length =
      3 * omegaConst 2 1 ^ 2 + 2 * omegaConst 2 1 ^ 3 := by
    rw [hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [List.length_cons, List.length_nil]; ring
  have hid1 : 3 * omegaConst 2 1 ^ 2 + 2 * omegaConst 2 1 ^ 3 =
      omegaConst 2 1 + omegaConst 2 1 ^ 2 + omegaConst 2 1 ^ 3 := by
    linear_combination -omegaConst 2 1 * hquad
  have hid2 : 1 + omegaConst 2 1 - (omegaConst 2 1 + omegaConst 2 1 ^ 2 + omegaConst 2 1 ^ 3) =
      omegaConst 2 1 * (1 + 2 * omegaConst 2 1) := by
    linear_combination (omegaConst 2 1 + 1) * hquad
  have hr : rConst 2 1 (recSeq 2 1 2 1) =
      (3 + omegaConst 2 1) / (1 + 2 * omegaConst 2 1) := by
    rw [rConst_eq_omega hh, recSeq_zero, recSeq_one]; norm_num
  have hp1 : (rConst 2 1 (recSeq 2 1 2 1) / (1 + omegaConst 2 1)) *
      (1 + omegaConst 2 1 - ∑ v ∈ table1Prefixes 2 1, omegaConst 2 1 ^ v.length) = 1 := by
    rw [hsum, hid1, hid2, hr]
    have h1ω : 1 + omegaConst 2 1 ≠ 0 := by linarith
    have h12ω : 1 + 2 * omegaConst 2 1 ≠ 0 := by linarith
    field_simp
    linear_combination -hquad
  have hmiss32 : 1 ∉ RSet 2 1 (recSeq 2 1 3 2) := by
    intro hmem
    rcases mem_rSet_iff.mp hmem with ⟨_, ε, _, hev⟩
    have hge2 : ∀ k, 2 ≤ recSeq 2 1 3 2 k := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => rw [recSeq_zero]; omega
      | one => rw [recSeq_one]
      | more k ih0 ih1 => rw [recSeq_add_two]; omega
    have hne : ε ≠ 0 := fun hz ↦ by simp [hz] at hev
    have hm1 : 1 ≤ ε (ord ε - 1) := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
    have h2 : 2 ≤ recSeq 2 1 3 2 (ord ε - 1) := hge2 (ord ε - 1)
    rw [evalSeq_eq_sum_range (le_refl (ord ε))] at hev
    have hpos_ord : ord ε - 1 < ord ε := by have := ord_pos_iff.mpr hne; omega
    have hle_s : ε (ord ε - 1) * recSeq 2 1 3 2 (ord ε - 1) ≤ 1 :=
      (Finset.single_le_sum (f := fun k ↦ ε k * recSeq 2 1 3 2 k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hpos_ord)).trans hev.le
    have : 2 ≤ ε (ord ε - 1) * recSeq 2 1 3 2 (ord ε - 1) := by nlinarith
    omega
  have hmiss_q1 : ∀ (q t : ℕ), 4 ≤ q → t < q → 3 ≤ t → t ∉ RSet 2 1 (recSeq 2 1 q 1) := by
    intro q t hq4 htq ht3 hmem
    rcases mem_rSet_iff.mp hmem with ⟨_, ε, hε, hev⟩
    have hge_q : ∀ k ≥ 2, q + 2 ≤ recSeq 2 1 q 1 k := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      induction m with
      | zero => rw [recSeq_add_two, recSeq_one, recSeq_zero]; omega
      | succ m ih =>
        have hpos : 0 < recSeq 2 1 q 1 (m + 1) := by
          clear ih; generalize m + 1 = j
          induction j using Nat.twoStepInduction with
          | zero => rw [recSeq_zero]; omega
          | one => rw [recSeq_one]; omega
          | more j j0 j1 => rw [recSeq_add_two]; omega
        rw [show m + 1 + 2 = (m + 1) + 2 from rfl, recSeq_add_two,
          show m + 1 + 1 = m + 2 from rfl]
        have := ih (by omega)
        omega
    have hord : ord ε ≤ 2 := by
      by_contra hgt
      have hne : ε ≠ 0 := ord_pos_iff.mp (by omega)
      have hm1 : 1 ≤ ε (ord ε - 1) := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
      have hbig : q + 2 ≤ recSeq 2 1 q 1 (ord ε - 1) := hge_q (ord ε - 1) (by omega)
      rw [evalSeq_eq_sum_range (le_refl (ord ε))] at hev
      have hle_s := Finset.single_le_sum (f := fun k ↦ ε k * recSeq 2 1 q 1 k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : ord ε - 1 < ord ε))
      have : q + 2 ≤ ε (ord ε - 1) * recSeq 2 1 q 1 (ord ε - 1) := by nlinarith
      omega
    rw [evalSeq_eq_sum_range hord] at hev
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, recSeq_zero,
      recSeq_one] at hev
    have hb1 : ε 1 < 3 := by
      have := mem_nnb_iff.mp (mem_e_mem_nnb hε) 1; rw [baseBound_def] at this; omega
    rcases (by omega : ε 0 = 0 ∨ 1 ≤ ε 0) with h0 | h0
    · rw [h0] at hev; omega
    · have : q ≤ ε 0 * q := by nlinarith
      omega
  exact ⟨hsum, hid1, hid2, hr, hp1, hmiss32,
    hmiss_q1 4 3 (by omega) (by omega) (by omega),
    hmiss_q1 5 3 (by omega) (by omega) (by omega),
    hmiss_q1 5 4 (by omega) (by omega) (by omega)⟩

/-- Complete classification for `(g, h) = (2, 1)` (`thm:main-2` Part (1)):
`G ∈ HClass 2 1` has the unique expansion property iff `(G 0, G 1) ∉ nonUniquePairs21`;
for `(G 0, G 1) ∈ nonUniquePairs21`, `p = 1` and `rCard 2 1 G X = X + O(1)`, while for
`(G 0, G 1) ∉ nonUniquePairs21`, `p = rConst 2 1 G`. -/
theorem main_theorem_2_part1 {G : ℕ → ℕ} (hG : InHClass 2 1 G) :
    let p := pConst 2 1 G (vCountByLen 2 1 G)
    (HasUniqueExpansion 2 1 G ↔ (G 0, G 1) ∉ nonUniquePairs21) ∧
      ((G 0, G 1) ∈ nonUniquePairs21 →
        p = 1 ∧ (fun X : ℕ ↦ (rCard 2 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ)) ∧
      ((G 0, G 1) ∉ nonUniquePairs21 → p = rConst 2 1 G) := by
  dsimp only
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  obtain ⟨hpos, hrec, hne01, hcop⟩ := inHClass_def.mp hG
  have hG_eq : G = recSeq 2 1 (G 0) (G 1) := eq_recSeq_of_isRecurrenceSeq hrec
  have hiff : HasUniqueExpansion 2 1 G ↔ (G 0, G 1) ∉ nonUniquePairs21 := by
    constructor
    · intro huniq hmem
      have hA := prop_list_A hmem
      have hne_P : (table1Prefixes (G 0) (G 1)).Nonempty := by
        simp only [nonUniquePairs21, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h <;>
          (injection h with h0 h1; rw [h0, h1]; simp [table1Prefixes])
      obtain ⟨v, hv⟩ := hne_P
      have hvE : prependList v 0 ∈ E 2 1 :=
        prependList_mem_e_of_isEList (hA.1 v hv).1 (zero_mem_ep hg hh)
      have hcol : HasCollision 2 1 G (prependList v 0) := by
        rw [hG_eq]
        exact (hA.2.2 _ hvE).mpr ⟨v, hv, 0, zero_mem_ep hg hh, rfl⟩
      exact hasUniqueExpansion_iff_forall_not_hasCollision.mp huniq _ hvE hcol
    · intro hnotMem
      by_contra hnotUniq
      rw [hasUniqueExpansion_iff_forall_not_hasCollision] at hnotUniq
      obtain ⟨ε, hcol'⟩ := not_forall.mp hnotUniq
      have hε : ε ∈ E 2 1 := Classical.not_not.mp fun hn ↦ hcol' fun h ↦ absurd h hn
      have hcol : HasCollision 2 1 G ε := Classical.not_not.mp fun hn ↦ hcol' fun _ ↦ hn
      obtain ⟨δ, hδ, hlt, heq⟩ := (hasCollision_def 2 1 G ε).mp hcol
      obtain ⟨_, γ, _, _, _, hm_pos, _, _, hw_eval, _, _⟩ :=
        (initial_values_iff hg hh hG hε hδ hlt).mp heq
      have hb := ell_bounds hg hh hG hε hδ hlt heq hm_pos hw_eval
      have hb1 := hb.2.2.2.2.2.2.1 (by omega : 1 ≤ 2)
      have hG1_le2 : G 1 ≤ 2 := by have := hb.1; omega
      have hG1_pos : 0 < G 1 := hpos 1
      have hG0_pos : 0 < G 0 := hpos 0
      have hℓ_le1 : countHG1 γ ≤ 1 := by have := hb1.2.2.2.2.1; omega
      have hm_ge : G 0 ≤ countG2 γ := hb.2.2.2.2.1
      have hm_le5 : countG2 γ ≤ 5 := by have := hb.2.2.2.2.2.1; omega
      rcases (by omega : G 1 = 1 ∨ G 1 = 2) with h1 | h2
      · rcases (by omega : G 0 = 2 ∨ G 0 = 3 ∨ G 0 = 4 ∨ G 0 = 5) with h0 | h0 | h0 | h0 <;>
          exact hnotMem (by rw [h0, h1]; simp [nonUniquePairs21])
      · have hnot2 : G 0 ≠ 2 ∧ G 0 ≠ 4 := by
          refine ⟨by omega, fun h4 ↦ ?_⟩
          rw [h4, h2] at hcop; revert hcop; decide
        rcases (by omega : G 0 = 1 ∨ G 0 = 3 ∨ G 0 = 5) with h0 | h0 | h0
        · exact hnotMem (by rw [h0, h2]; simp [nonUniquePairs21])
        · exact hnotMem (by rw [h0, h2]; simp [nonUniquePairs21])
        · rcases (by omega : countHG1 γ = 0 ∨ countHG1 γ = 1) with hz | h1'
          · have hm_le3 : countG2 γ ≤ 3 := by have := hb.2.2.2.2.2.1; omega
            omega
          · have hm_real : (countG2 γ : ℝ) ≤
                (G 0 : ℝ) / (G 1 : ℝ) * (2 - (countHG1 γ : ℝ)) := by
              simpa using (le_min_iff.mp hb1.2.2.2.2.2.2.1).1
            rw [h0, h2, h1'] at hm_real
            have hm_ge5 : (5 : ℝ) ≤ (countG2 γ : ℝ) := by exact_mod_cast (h0 ▸ hm_ge)
            norm_num at hm_real
            linarith
  refine ⟨hiff, fun hmem ↦ ?_, fun hnotMem ↦
    (uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).2.mp (hiff.mpr hnotMem)⟩
  have hp1 : pConst 2 1 G (vCountByLen 2 1 G) = 1 := by
    have hA := prop_list_A hmem
    have hP_iff : ∀ ε ∈ E 2 1,
        HasCollision 2 1 G ε ↔
          ∃ v ∈ table1Prefixes (G 0) (G 1), ∃ w ∈ Ep 2 1, ε = prependList v w := by
      intro ε hε; conv_lhs => rw [hG_eq]
      exact hA.2.2 ε hε
    rw [pConst_eq_of_reduced_prefixes hG _ hA.1 hA.2.1 hP_iff, rConst_eq_omega hh]
    have hω_pos : 0 < omegaConst 2 1 := omegaConst_pos hh
    have hquad : 1 = 2 * omegaConst 2 1 + omegaConst 2 1 ^ 2 := by
      simpa using omegaConst_nat_pow_rec (g := 2) hh 0
    have h1ω : 1 + omegaConst 2 1 ≠ 0 := by linarith
    simp only [nonUniquePairs21, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · injection h with h0 h1; rw [h0, h1]
      have hP : table1Prefixes 1 2 = {[2]} := by simp [table1Prefixes]
      rw [hP, Finset.sum_singleton]
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat, Nat.cast_one]
      have hden : (2 : ℝ) + 1 * 1 * omegaConst 2 1 ≠ 0 := by positivity
      field_simp
      linear_combination hquad
    · injection h with h0 h1; rw [h0, h1]
      have hP : table1Prefixes 2 1 = {[1, 0], [2, 0], [2, 1], [1, 0, 2], [2, 0, 2]} := by
        simp [table1Prefixes]
      rw [hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat, Nat.cast_one]
      have hden : (1 : ℝ) + 1 * 2 * omegaConst 2 1 ≠ 0 := by positivity
      field_simp
      linear_combination (2 * omegaConst 2 1 ^ 2 + 5 * omegaConst 2 1 + 2) * hquad
    · injection h with h0 h1; rw [h0, h1]
      have hP : table1Prefixes 3 2 = {[2, 0, 2]} := by simp [table1Prefixes]
      rw [hP, Finset.sum_singleton]
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat, Nat.cast_one]
      have hden : (2 : ℝ) + 1 * 3 * omegaConst 2 1 ≠ 0 := by positivity
      field_simp
      linear_combination (omegaConst 2 1 ^ 2 + omegaConst 2 1 + 1) * hquad
    · injection h with h0 h1; rw [h0, h1]
      have hP : table1Prefixes 3 1 = {[2], [1, 0, 2]} := by simp [table1Prefixes]
      rw [hP, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat, Nat.cast_one]
      have hden : (1 : ℝ) + 1 * 3 * omegaConst 2 1 ≠ 0 := by positivity
      field_simp
      linear_combination (omegaConst 2 1 ^ 2 + omegaConst 2 1 + 2) * hquad
    · injection h with h0 h1; rw [h0, h1]
      have hP : table1Prefixes 4 1 = {[2, 0], [2, 1, 1], [2, 0, 2]} := by simp [table1Prefixes]
      rw [hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat, Nat.cast_one]
      have hden : (1 : ℝ) + 1 * 4 * omegaConst 2 1 ≠ 0 := by positivity
      field_simp
      linear_combination (2 * omegaConst 2 1 ^ 2 + 3 * omegaConst 2 1 + 2) * hquad
    · injection h with h0 h1; rw [h0, h1]
      have hP : table1Prefixes 5 1 = {[2, 0, 1], [2, 0, 2]} := by simp [table1Prefixes]
      rw [hP, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat, Nat.cast_one]
      have hden : (1 : ℝ) + 1 * 5 * omegaConst 2 1 ≠ 0 := by positivity
      field_simp
      linear_combination (2 * omegaConst 2 1 ^ 2 + 2 * omegaConst 2 1 + 2) * hquad
  refine ⟨hp1, ?_⟩
  have hbo := rCard_sub_pConst_isBigO_errTerm hg hh hG
  rw [hp1, errTerm_one_eq_one hg] at hbo
  simpa [one_mul] using hbo

/-- Second main theorem (`thm:main-2`) combining the complete classifications for `(g, h) = (2, 1)`,
`(g, h) = (1, 2)`, and `(g, h) = (1, 3)`. -/
theorem main_theorem_2 :
    (∀ G, InHClass 2 1 G →
      let p := pConst 2 1 G (vCountByLen 2 1 G)
      (HasUniqueExpansion 2 1 G ↔ (G 0, G 1) ∉ nonUniquePairs21) ∧
        ((G 0, G 1) ∈ nonUniquePairs21 →
          p = 1 ∧ (fun X : ℕ ↦ (rCard 2 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ)) ∧
        ((G 0, G 1) ∉ nonUniquePairs21 → p = rConst 2 1 G)) ∧
    (∀ G, InHClass 1 2 G →
      let p := pConst 1 2 G (vCountByLen 1 2 G)
      (HasUniqueExpansion 1 2 G ↔ (G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1)) ∧
        ((G 0, G 1) = (2, 1) → p = 5 / 6) ∧
        ((G 0, G 1) = (3, 1) → p = 11 / 16) ∧
        ((G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) → p = rConst 1 2 G)) ∧
    (∀ G, InHClass 1 3 G →
      let p := pConst 1 3 G (vCountByLen 1 3 G)
      let ω := omegaConst 1 3
      (HasUniqueExpansion 1 3 G ↔
        (G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) ∧ (G 0, G 1) ≠ (4, 1)) ∧
        ((G 0, G 1) = (2, 1) → p = (9 + 2 * ω) / 13) ∧
        ((G 0, G 1) = (3, 1) → p = (41 + 25 * ω) / 87) ∧
        ((G 0, G 1) = (4, 1) → p = (55 + 50 * ω) / 153) ∧
        ((G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) ∧ (G 0, G 1) ≠ (4, 1) →
          p = rConst 1 3 G)) :=
  ⟨fun _ hG ↦ main_theorem_2_part1 hG,
   fun _ hG ↦
     let h := main_theorem_2_part2 hG
     ⟨h.1, fun e ↦ (h.2.1 e).2, fun e ↦ (h.2.2.1 e).2, h.2.2.2⟩,
   fun _ hG ↦
     let h := main_theorem_2_part3 hG
     ⟨h.1, fun e ↦ (h.2.1 e).2, fun e ↦ (h.2.2.1 e).2, fun e ↦ (h.2.2.2.1 e).2, h.2.2.2.2⟩⟩

end Papers.arxiv_2609_06795

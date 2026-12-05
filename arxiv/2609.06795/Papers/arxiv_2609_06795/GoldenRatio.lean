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

public import Papers.arxiv_2609_06795.SmallParameters

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# The `g`-Golden Ratio Recurrence (`h = 1`)

This module formalizes the complete classification for the `g`-golden ratio recurrence
`G (k + 2) = g * G (k + 1) + G k` (`h = 1`, `0 < g`) from `arXiv:2609.06795`:

* Case II (`(G 0, G 1) = (1, q)`): successor evaluation identities `eq_case_2` and complete
  classification `golden_case_two` (`1 ≤ q ≤ g → rCard = X`, `g < q → HasUniqueExpansion`).
* Case I (`(G 0, G 1) = (q, 1)`): successor evaluation identities `eq_case_1`, small-`q`
  classification `golden_case_one_small` (`2 ≤ q ≤ g + 1 → rCard = X`), extended-chain telescoping
  and backtracking `prop_zero_g`, and complete classification `golden_case_one`
  (`2 ≤ q ≤ g ^ 2 + 1 → rCard = X + O(1)`, `g ^ 2 + 1 < q → HasUniqueExpansion`).
* Complete `g`-golden classification `main_theorem_3` across all `0 < g`, together with the
  explicit boundary counterexample `thm_g_golden_r_lt_one_counterexample` at
  `(G 0, G 1) = (1, g + 1)`.

## Main declarations

* `Papers.arxiv_2609_06795.eq_case_2`: successor evaluation identities for `(G 0, G 1) = (1, q)`.
* `Papers.arxiv_2609_06795.golden_case_two`: Case II expandability and unique expansion.
* `Papers.arxiv_2609_06795.eq_case_1`: successor evaluation identities for `(G 0, G 1) = (q, 1)`.
* `Papers.arxiv_2609_06795.golden_case_one_small`: Case I expandability for `2 ≤ q ≤ g + 1`.
* `Papers.arxiv_2609_06795.prop_zero_g`: inductive `[0, g]` successor step for
  `g + 2 ≤ q ≤ g ^ 2 + 1`.
* `Papers.arxiv_2609_06795.golden_case_one`: complete Case I classification for `3 ≤ g`.
* `Papers.arxiv_2609_06795.main_theorem_3`: complete classification for `G ∈ HClass g 1`.
* `Papers.arxiv_2609_06795.thm_g_golden_r_lt_one_counterexample`: boundary counterexample showing
  `p = r = 1` at `(G 0, G 1) = (1, g + 1)`.

## Source correspondence

* `Zec-Expansions-2nd-Order-6-arXiv.tex` (`arXiv:2609.06795`):
  * `thm:g-golden` (`main_theorem_3`, `thm_g_golden_r_lt_one_counterexample`)
  * `sec:g-golden`, `eq:case-2` (`eq_case_2`, `golden_case_two`)
  * `eq:case-1` (`eq_case_1`, `golden_case_one_small`)
  * `prop:[0,g]` (`prop_zero_g`, `golden_case_one`)

## Formalization Notes

* In `thm:g-golden` (`Zec-Expansions-2nd-Order-6-arXiv.tex:391`), the second bullet states
  `p = r < 1` whenever `G₁ = 1` and `G₂ > g`. At the boundary `(G₁, G₂) = (1, g + 1)`, `G` is the
  fundamental sequence `HSeq g 1 ∈ HClass g 1` and satisfies `p = r = 1` (as noted in the paper's
  own remark on lines 398–403 that `G = H` when `(G₁, G₂) = (1, g + 1)` and `p < 1` for
  `G₂ ≥ g + 2`). `main_theorem_3` states the sharp condition `r ≤ 1 ∧ (r < 1 ↔ g + 2 ≤ G 1)`, and
  `thm_g_golden_r_lt_one_counterexample` exhibits the boundary witness `HSeq g 1`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Part 1: Cardinality Helpers and Case II (`(G 0, G 1) = (1, q)`) -/

private theorem rCard_le_self (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : rCard g h G X ≤ X := by
  have hsub : RSet g h G ∩ Set.Iic X ⊆ (Finset.Icc 1 X : Set ℕ) := by
    intro n hn
    rw [Set.mem_inter_iff, mem_rSet_iff, Set.mem_Iic] at hn
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hn.1.1, hn.2⟩
  rw [rCard_def]
  calc
    (RSet g h G ∩ Set.Iic X).ncard ≤ ((Finset.Icc 1 X : Finset ℕ) : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.Icc 1 X).card := Set.ncard_coe_finset _
    _ = X := by simp

private theorem rCard_eq_self_of_forall_mem {g h : ℕ} {G : ℕ → ℕ}
    (hall : ∀ m ≥ 1, m ∈ RSet g h G) (X : ℕ) : rCard g h G X = X := by
  have hset : RSet g h G ∩ Set.Iic X = ((Finset.Icc 1 X : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨fun ⟨hn, hle⟩ ↦ ⟨(mem_rSet_iff.mp hn).1, hle⟩, fun ⟨h1, hle⟩ ↦ ⟨hall n h1, hle⟩⟩
  rw [rCard_def, hset, Set.ncard_coe_finset]
  simp

private theorem rCard_sub_id_isBigO_one_of_forall_ge {g h N : ℕ} {G : ℕ → ℕ}
    (hall : ∀ m ≥ N, m ∈ RSet g h G) :
    (fun X : ℕ ↦ (rCard g h G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (N : ℝ) (Filter.Eventually.of_forall fun X ↦ ?_)
  have hle : rCard g h G X ≤ X := rCard_le_self g h G X
  have hge : X - N ≤ rCard g h G X := by
    by_cases hXN : N ≤ X
    · by_cases hX1 : max 1 N ≤ X
      · have hsub : ((Finset.Icc (max 1 N) X : Finset ℕ) : Set ℕ) ⊆ RSet g h G ∩ Set.Iic X := by
          intro m hm
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨hall m (by omega), hm.2⟩
        have hfin : (RSet g h G ∩ Set.Iic X).Finite :=
          (Finset.finite_toSet (Finset.Icc 1 X)).subset fun m hm ↦ by
            simp only [Set.mem_inter_iff, mem_rSet_iff, Set.mem_Iic, Finset.mem_coe,
              Finset.mem_Icc] at hm ⊢
            exact ⟨hm.1.1, hm.2⟩
        have hcard := Set.ncard_le_ncard hsub hfin
        rw [Set.ncard_coe_finset, Nat.card_Icc, ← rCard_def] at hcard
        omega
      · omega
    · omega
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  have hle' : (rCard g h G X : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
  have hge' : (X : ℝ) - (N : ℝ) ≤ (rCard g h G X : ℝ) := by
    have hsub_cast : ((X - N : ℕ) : ℝ) ≤ (rCard g h G X : ℝ) := by exact_mod_cast hge
    by_cases hNX : N ≤ X
    · rwa [Nat.cast_sub hNX] at hsub_cast
    · have hXN : (X : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hNX)
      have h0 : (0 : ℝ) ≤ (rCard g h G X : ℝ) := Nat.cast_nonneg _
      linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem evalSeq_cons₂ (G : ℕ → ℕ) (a b : ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList [a, b] w) = a * G 0 + b * G 1 + evalSeq (fun k ↦ G (k + 2)) w := by
  rw [show [a, b] = [a] ++ [b] from rfl, prependList_append, evalSeq_cons, evalSeq_cons,
    ← Nat.add_assoc]

private theorem evalSeq_cons₃ (G : ℕ → ℕ) (a b c : ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList [a, b, c] w) =
      a * G 0 + b * G 1 + c * G 2 + evalSeq (fun k ↦ G (k + 3)) w := by
  rw [show [a, b, c] = [a] ++ [b, c] from rfl, prependList_append, evalSeq_cons, evalSeq_cons₂]
  ring

private theorem prependList_le_g_mem_e {g a : ℕ} (ha : a ≤ g) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g 1) :
    prependList [a] w ∈ E g 1 := by
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) hw))
  · exact mem_e_iff.mpr (.inr (prependList_mem_em hw))

/-- Successor evaluation identities for Case II `(G 0, G 1) = (1, q)` with `h = 1`, `0 < g`, and
`1 ≤ q`. -/
theorem eq_case_2 {g q : ℕ} (hg : 0 < g) (hq1 : 1 ≤ q) :
    let G := recSeq g 1 1 q
    (∀ w ∈ Ep g 1,
      1 + evalSeq G w = evalSeq G (lub (E g 1) w) ∧ 1 + evalSeq G w ∈ RSet g 1 G) ∧
    (q ≤ g + 1 → ∀ b < g - 1, ∀ w ∈ Ep g 1,
      1 + evalSeq G (prependList [g, b] w) =
        evalSeq G (prependList [g + 1 - q, b + 1] w) ∧
      1 + evalSeq G (prependList [g, b] w) ∈ RSet g 1 G) ∧
    (q ≤ g → ∀ w ∈ Ep g 1,
      1 + evalSeq G (prependList [g, g - 1] w) =
        evalSeq G (prependList [g - q, 0] (lub (E g 1) w)) ∧
      1 + evalSeq G (prependList [g, g - 1] w) ∈ RSet g 1 G) ∧
    (q ≤ g + 1 → ∀ w ∈ Ep g 1,
      1 + evalSeq G (prependList [g, 0, g] w) =
        evalSeq G (prependList [g + 1 - q, 0, 0] (lub (E g 1) w)) ∧
      1 + evalSeq G (prependList [g, 0, g] w) ∈ RSet g 1 G) := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 1 q with hG_def
  have hrec : IsRecurrenceSeq g 1 G := isRecurrenceSeq_recSeq g 1 1 q
  have hG0 : G 0 = 1 := by rw [hG_def, recSeq_zero]
  have hG1 : G 1 = q := by rw [hG_def, recSeq_one]
  have hG2 : G 2 = g * q + 1 := by rw [hG_def, recSeq_add_two, recSeq_one, recSeq_zero, mul_one]
  refine ⟨fun w hw ↦ ?_, fun hq b hb w hw ↦ ?_, fun hq w hw ↦ ?_, fun hq w hw ↦ ?_⟩
  · have hev : 1 + evalSeq G w = evalSeq G (lub (E g 1) w) := by
      rw [evalSeq_lub_ep hg hh hrec hw, hG0]
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, lub (E g 1) w,
      lub_mem (e_subset_nnb g 1) (e_infinite hg hh) w, hev.symm⟩⟩
  · have hmem : prependList [g + 1 - q, b + 1] w ∈ E g 1 := by
      rw [show [g + 1 - q, b + 1] = [g + 1 - q] ++ [b + 1] from rfl, prependList_append]
      exact prependList_le_g_mem_e (by omega)
        (prependList_mem_ep (isEpList_cons_single (by omega) .nil) hw)
    have hev : 1 + evalSeq G (prependList [g, b] w) =
        evalSeq G (prependList [g + 1 - q, b + 1] w) := by
      rw [evalSeq_cons₂, evalSeq_cons₂, hG0, hG1]
      have hsub : (g + 1 - q) * 1 + (b + 1) * q = 1 + g * 1 + b * q := by
        rw [mul_one, mul_one, Nat.add_mul, one_mul]; omega
      omega
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, _, hmem, hev.symm⟩⟩
  · have hlub_mem : prependList [0] (lub (E g 1) w) ∈ Ep g 1 :=
      prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g 1) (e_infinite hg hh) w)
    have hmem : prependList [g - q, 0] (lub (E g 1) w) ∈ E g 1 := by
      rw [show [g - q, 0] = [g - q] ++ [0] from rfl, prependList_append]
      exact prependList_le_g_mem_e (by omega) hlub_mem
    have hadd := add_gn_prepend_zeros (n := 2) hg hh hrec hw
    have h00_lhs : evalSeq G (prependList [0, 0] w) = evalSeq (fun k ↦ G (k + 2)) w := by
      rw [evalSeq_cons₂]; simp
    have h00_rhs : evalSeq G (prependList [0, 0] (lub (E g 1) w)) =
        evalSeq (fun k ↦ G (k + 2)) (lub (E g 1) w) := by
      rw [evalSeq_cons₂]; simp
    change G 2 + evalSeq G (prependList [0, 0] w) =
      evalSeq G (prependList [0, 0] (lub (E g 1) w)) at hadd
    rw [h00_lhs, h00_rhs] at hadd
    have hev : 1 + evalSeq G (prependList [g, g - 1] w) =
        evalSeq G (prependList [g - q, 0] (lub (E g 1) w)) := by
      rw [evalSeq_cons₂, evalSeq_cons₂, ← hadd, hG0, hG1, hG2]
      have hgm : g * q = (g - 1) * q + q := by
        conv_lhs => rw [show g = (g - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, _, hmem, hev.symm⟩⟩
  · have hlub_mem : prependList [0, 0] (lub (E g 1) w) ∈ Ep g 1 := by
      rw [show [0, 0] = [0] ++ [0] from rfl, prependList_append]
      exact prependList_mem_ep (isEpList_cons_single hg .nil)
        (prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g 1) (e_infinite hg hh) w))
    have hmem : prependList [g + 1 - q, 0, 0] (lub (E g 1) w) ∈ E g 1 := by
      rw [show [g + 1 - q, 0, 0] = [g + 1 - q] ++ [0, 0] from rfl, prependList_append]
      exact prependList_le_g_mem_e (by omega) hlub_mem
    have hadd := add_gn_prepend_zeros (n := 3) hg hh hrec hw
    have h000_lhs : evalSeq G (prependList [0, 0, 0] w) = evalSeq (fun k ↦ G (k + 3)) w := by
      rw [evalSeq_cons₃]; simp
    have h000_rhs : evalSeq G (prependList [0, 0, 0] (lub (E g 1) w)) =
        evalSeq (fun k ↦ G (k + 3)) (lub (E g 1) w) := by
      rw [evalSeq_cons₃]; simp
    change G 3 + evalSeq G (prependList [0, 0, 0] w) =
      evalSeq G (prependList [0, 0, 0] (lub (E g 1) w)) at hadd
    rw [h000_lhs, h000_rhs] at hadd
    have hG3 : G 3 = g * G 2 + q := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, isRecurrenceSeq_iff.mp hrec 1, hG1, one_mul]
    have hev : 1 + evalSeq G (prependList [g, 0, g] w) =
        evalSeq G (prependList [g + 1 - q, 0, 0] (lub (E g 1) w)) := by
      rw [evalSeq_cons₃, evalSeq_cons₃, ← hadd, hG0, hG1, hG3]; omega
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, _, hmem, hev.symm⟩⟩

/-- Case II classification for the `g`-golden recurrence `(G 0, G 1) = (1, q)`: if `1 ≤ q ≤ g`,
every positive integer is expandable and `rCard g 1 G X = X`; if `g < q`, `G` has the unique
expansion property. -/
theorem golden_case_two {g q : ℕ} (hg : 0 < g) :
    let G := recSeq g 1 1 q
    (1 ≤ q → q ≤ g → (∀ m ≥ 1, m ∈ RSet g 1 G) ∧ ∀ X : ℕ, rCard g 1 G X = X) ∧
      (g < q → HasUniqueExpansion g 1 G) := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 1 q with hG_def
  refine ⟨fun hq1 hqg ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := eq_case_2 (q := q) hg hq1
    rw [← hG_def] at c1 c2 c3 c4
    have hall : ∀ m ≥ 1, m ∈ RSet g 1 G := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      induction k with
      | zero =>
        refine mem_rSet_iff.mpr ⟨by omega, Finsupp.single 0 1, mem_e_single hg hh, ?_⟩
        rw [evalSeq_single, hG_def, recSeq_zero, mul_one]
      | succ k ih =>
        obtain ⟨_, δ, hδ, hev⟩ := mem_rSet_iff.mp (ih (by omega))
        rw [show k + 1 + 1 = 1 + (k + 1) from by omega, ← hev]
        rcases e_cases_left hδ with hEp | ⟨u, hu, rfl⟩
        · exact (c1 δ hEp).2
        · rcases ep_cases_left hu with rfl | ⟨b, hb, w, hw, rfl⟩ | ⟨b, hb, w, hw, rfl⟩
          · have hu0 : prependList [g] (0 : ℕ →₀ ℕ) = prependList [g, 0] 0 := by
              ext j; rcases j with _ | _ | j <;> simp
            rw [hu0]
            rcases (by omega : 0 < g - 1 ∨ g - 1 = 0) with hlt | heq0
            · exact (c2 (by omega) 0 hlt 0 (zero_mem_ep hg hh)).2
            · rw [← heq0]; exact (c3 hqg 0 (zero_mem_ep hg hh)).2
          · have hub : prependList [g] (prependList [b] w) = prependList [g, b] w := by
              rw [show [g, b] = [g] ++ [b] from rfl, prependList_append]
            rw [hub]
            rcases lt_or_eq_of_le (by omega : b ≤ g - 1) with hlt | rfl
            · exact (c2 (by omega) b hlt w hw).2
            · exact (c3 hqg w hw).2
          · obtain rfl : b = 0 := by omega
            have hu0g : prependList [g] (prependList [0, g] w) = prependList [g, 0, g] w := by
              rw [show [g, 0, g] = [g] ++ [0, g] from rfl, prependList_append]
            rw [hu0g]
            exact (c4 (by omega) w hw).2
    exact ⟨hall, rCard_eq_self_of_forall_mem hall⟩
  · have hG : InHClass g 1 G := by
      rw [hG_def]
      exact (inHClass_recSeq_iff hg).mpr
        ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, Nat.coprime_one_left q⟩, by omega⟩
    exact hasUniqueExpansion_of_gt_max hg hh hG
      (by rw [hG_def, recSeq_one, Nat.sub_self, Nat.max_zero]; exact hgt)

/-! ### Part 2: Case I Small `q` (`2 ≤ q ≤ g + 1`) -/

/-- Successor evaluation identities for Case I `(G 0, G 1) = (q, 1)` with `h = 1` and `0 < g`. -/
theorem eq_case_1 {g q : ℕ} (hg : 0 < g) :
    let G := recSeq g 1 q 1
    (∀ a ≤ g, ∀ w ∈ Ep g 1, (¬ ∃ v ∈ Ep g 1, w = prependList [g - 1] v) →
      1 + evalSeq G (prependList [a] w) = evalSeq G (prependList [a] (lub (E g 1) w)) ∧
      1 + evalSeq G (prependList [a] w) ∈ RSet g 1 G) ∧
    (∀ a, 0 < a → a ≤ g → ∀ w ∈ Ep g 1,
      1 + evalSeq G (prependList [a, g - 1] w) =
        evalSeq G (prependList [a - 1, 0] (lub (E g 1) w)) ∧
      1 + evalSeq G (prependList [a, g - 1] w) ∈ RSet g 1 G) ∧
    (∀ w ∈ Ep g 1,
      1 + evalSeq G (prependList [0, g - 1] w) = evalSeq G (prependList [0, g] w) ∧
      1 + evalSeq G (prependList [0, g - 1] w) ∈ RSet g 1 G) := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 q 1 with hG_def
  have hrec : IsRecurrenceSeq g 1 G := isRecurrenceSeq_recSeq g 1 q 1
  have hG0 : G 0 = q := by rw [hG_def, recSeq_zero]
  have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
  have hG2 : G 2 = g + q := by
    rw [hG_def, recSeq_add_two, recSeq_one, recSeq_zero]; ring
  have hrec_sh1 : IsRecurrenceSeq g 1 (fun k ↦ G (k + 1)) :=
    isRecurrenceSeq_iff.mpr fun k ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 2 1] using isRecurrenceSeq_iff.mp hrec (k + 1)
  refine ⟨fun a ha w hw hnot ↦ ?_, fun a ha0 ha w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hlub_ep : lub (E g 1) w ∈ Ep g 1 := by
      rcases ep_cases_left hw with rfl | ⟨c, hc, v, hv, rfl⟩ | ⟨c, hc, v, hv, rfl⟩
      · have hg2 : 1 < g := by
          by_contra hg1
          have h0_eq : (0 : ℕ →₀ ℕ) = prependList [g - 1] 0 := by
            obtain rfl : g = 1 := by omega
            ext k; cases k <;> simp
          exact hnot ⟨0, zero_mem_ep hg hh, h0_eq⟩
        rw [lub_e_zero hg hh]
        exact mem_ep_single hg hh hg2
      · have hc_ne : c ≠ g - 1 := fun hce ↦ hnot ⟨v, hv, hce ▸ rfl⟩
        rw [lub_e_prepend_single hg hh hc hv]
        exact prependList_mem_ep (isEpList_cons_single (by omega) .nil) hv
      · obtain rfl : c = 0 := by omega
        rw [lub_e_prepend_pair_max hg hh hv, show [0, 0] = [0] ++ [0] from rfl, prependList_append]
        exact prependList_mem_ep (isEpList_cons_single hg .nil)
          (prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g 1) (e_infinite hg hh) v))
    have hmem : prependList [a] (lub (E g 1) w) ∈ E g 1 := prependList_le_g_mem_e ha hlub_ep
    have hev : 1 + evalSeq G (prependList [a] w) =
        evalSeq G (prependList [a] (lub (E g 1) w)) := by
      rw [evalSeq_cons, evalSeq_cons, evalSeq_lub_ep hg hh hrec_sh1 hw, hG1]
      omega
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, _, hmem, hev.symm⟩⟩
  · have hlub_mem : prependList [0] (lub (E g 1) w) ∈ Ep g 1 :=
      prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g 1) (e_infinite hg hh) w)
    have hmem : prependList [a - 1, 0] (lub (E g 1) w) ∈ E g 1 := by
      rw [show [a - 1, 0] = [a - 1] ++ [0] from rfl, prependList_append]
      exact prependList_mem_e_of_isEList
        ((isEList_def g 1 _).mpr (.inl (isEpList_cons_single (by omega) .nil))) hlub_mem
    have hadd := add_gn_prepend_zeros (n := 2) hg hh hrec hw
    have h00_lhs : evalSeq G (prependList [0, 0] w) = evalSeq (fun k ↦ G (k + 2)) w := by
      rw [evalSeq_cons₂]; simp
    have h00_rhs : evalSeq G (prependList [0, 0] (lub (E g 1) w)) =
        evalSeq (fun k ↦ G (k + 2)) (lub (E g 1) w) := by
      rw [evalSeq_cons₂]; simp
    change G 2 + evalSeq G (prependList [0, 0] w) =
      evalSeq G (prependList [0, 0] (lub (E g 1) w)) at hadd
    rw [h00_lhs, h00_rhs] at hadd
    have hev : 1 + evalSeq G (prependList [a, g - 1] w) =
        evalSeq G (prependList [a - 1, 0] (lub (E g 1) w)) := by
      rw [evalSeq_cons₂, evalSeq_cons₂, ← hadd, hG0, hG1, hG2]
      have haq : a * q = (a - 1) * q + q := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, _, hmem, hev.symm⟩⟩
  · have hmem : prependList [0, g] w ∈ E g 1 :=
      mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_pair hh .nil) hw))
    have hev : 1 + evalSeq G (prependList [0, g - 1] w) = evalSeq G (prependList [0, g] w) := by
      rw [evalSeq_cons₂, evalSeq_cons₂, hG0, hG1]; omega
    exact ⟨hev, mem_rSet_iff.mpr ⟨by omega, _, hmem, hev.symm⟩⟩

private theorem step_non_zero_g_case_1 {g q : ℕ} (hg : 0 < g) {δ : ℕ →₀ ℕ}
    (hδ : δ ∈ E g 1) (hnot0g : ¬ ∃ w ∈ Ep g 1, δ = prependList [0, g] w) :
    1 + evalSeq (recSeq g 1 q 1) δ ∈ RSet g 1 (recSeq g 1 q 1) := by
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  obtain ⟨c1, c2, c3⟩ := eq_case_1 (q := q) hg
  have hδ_a : ∃ a ≤ g, ∃ u ∈ Ep g 1, δ = prependList [a] u := by
    rcases e_cases_left hδ with hEp | ⟨u, hu, rfl⟩
    · rcases ep_cases_left hEp with rfl | ⟨a, ha, u, hu, rfl⟩ | ⟨a, ha, u, hu, rfl⟩
      · exact ⟨0, by omega, 0, zero_mem_ep hg hh, by ext k; cases k <;> simp⟩
      · exact ⟨a, ha.le, u, hu, rfl⟩
      · obtain rfl : a = 0 := by omega
        exact absurd ⟨u, hu, rfl⟩ hnot0g
    · exact ⟨g, le_rfl, u, hu, rfl⟩
  obtain ⟨a, ha, u, hu, rfl⟩ := hδ_a
  by_cases hgm1 : ∃ w ∈ Ep g 1, u = prependList [g - 1] w
  · obtain ⟨w, hw, rfl⟩ := hgm1
    have haw : prependList [a] (prependList [g - 1] w) = prependList [a, g - 1] w := by
      rw [show [a, g - 1] = [a] ++ [g - 1] from rfl, prependList_append]
    rw [haw]
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hapos
    · exact (c3 w hw).2
    · exact (c2 a hapos ha w hw).2
  · exact (c1 a ha u hu hgm1).2

/-- Case I for small `q` (`2 ≤ q ≤ g + 1`): every positive integer is expandable and
`rCard g 1 (recSeq g 1 q 1) X = X`. -/
theorem golden_case_one_small {g q : ℕ} (hg : 0 < g) (hq2 : 2 ≤ q) (hq_le : q ≤ g + 1) :
    let G := recSeq g 1 q 1
    (∀ m ≥ 1, m ∈ RSet g 1 G) ∧ ∀ X : ℕ, rCard g 1 G X = X := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 q 1 with hG_def
  have hall : ∀ m ≥ 1, m ∈ RSet g 1 G := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero =>
      refine mem_rSet_iff.mpr ⟨by omega, Finsupp.single 1 1, mem_e_single hg hh, ?_⟩
      rw [evalSeq_single, hG_def, recSeq_one, mul_one]
    | succ k ih =>
      obtain ⟨_, δ, hδ, hev⟩ := mem_rSet_iff.mp (ih (by omega))
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, ← hev]
      by_cases h0g : ∃ w ∈ Ep g 1, δ = prependList [0, g] w
      · obtain ⟨w, hw, rfl⟩ := h0g
        have hmem : prependList [1, g + 1 - q] w ∈ E g 1 := by
          rw [show [1, g + 1 - q] = [1] ++ [g + 1 - q] from rfl, prependList_append]
          exact prependList_le_g_mem_e hg
            (prependList_mem_ep (isEpList_cons_single (by omega) .nil) hw)
        have heq : 1 + evalSeq G (prependList [0, g] w) =
            evalSeq G (prependList [1, g + 1 - q] w) := by
          rw [evalSeq_cons₂, evalSeq_cons₂, hG_def, recSeq_zero, recSeq_one]; omega
        exact mem_rSet_iff.mpr ⟨by omega, _, hmem, heq.symm⟩
      · rw [hG_def]
        exact step_non_zero_g_case_1 hg hδ h0g
  exact ⟨hall, rCard_eq_self_of_forall_mem hall⟩

/-! ### Part 3: Extended-Chain Telescoping, Inductive `[0, g]` Step, and Case I Classification -/

private noncomputable def zeroGCount (g : ℕ) (u : ℕ →₀ ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k ↦ pair23 ((lub (Eo g 1))^[k] u) = (0, g)).card

private theorem zeroGCount_zero (g : ℕ) (u : ℕ →₀ ℕ) : zeroGCount g u 0 = 0 := by
  simp [zeroGCount]

private theorem zeroGCount_succ (g : ℕ) (u : ℕ →₀ ℕ) (n : ℕ) :
    zeroGCount g u (n + 1) =
      zeroGCount g u n + if pair23 ((lub (Eo g 1))^[n] u) = (0, g) then 1 else 0 := by
  rw [zeroGCount, zeroGCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private theorem zeroGCount_add (g : ℕ) (u : ℕ →₀ ℕ) (a : ℕ) :
    ∀ b : ℕ, zeroGCount g u (a + b) =
      zeroGCount g u a + zeroGCount g ((lub (Eo g 1))^[a] u) b
  | 0 => by simp [zeroGCount_zero]
  | b + 1 => by
    rw [Nat.add_succ, zeroGCount_succ, zeroGCount_succ, zeroGCount_add g u a b,
      Nat.add_comm a b, Function.iterate_add_apply]
    omega

private theorem countHG1_pathOfIterateLubEo_mono {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) {a b : ℕ} (hab : a ≤ b) :
    countHG1 (pathOfIterateLubEo hg hh hε a) ≤ countHG1 (pathOfIterateLubEo hg hh hε b) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [pathOfIterateLubEo_add_counts]
  omega

private theorem countHG1_segment_le {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) {a d n : ℕ} (hadn : a + d ≤ n) :
    countHG1 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hε a) d) ≤
      countHG1 (pathOfIterateLubEo hg hh hε n) := by
  have hmono := countHG1_pathOfIterateLubEo_mono hg hh hε hadn
  rw [pathOfIterateLubEo_add_counts] at hmono
  omega

private theorem countG2_pathOfIterateLubEo_mono {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) {a b : ℕ} (hab : a ≤ b) :
    countG2 (pathOfIterateLubEo hg hh hε a) ≤ countG2 (pathOfIterateLubEo hg hh hε b) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [pathOfIterateLubEo_add_countG2]
  omega

private theorem eo_head1_le_g {g : ℕ} (hg : 0 < g) {x : ℕ →₀ ℕ} (hx : x ∈ Eo g 1) :
    x 1 ≤ g := by
  have hb := mem_nnb_iff.mp (mem_e_mem_nnb (mem_eo_iff.mp hx).1) 1
  rw [baseBound_def] at hb
  omega

private theorem ep_head0_lt_g {g : ℕ} (hg : 0 < g) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g 1) :
    w 0 < g := by
  rcases ep_cases_left hw with rfl | ⟨c, hc, _, _, rfl⟩ | ⟨c, hc, _, _, rfl⟩
  · simpa using hg
  · simpa using hc
  · obtain rfl : c = 0 := by omega
    simpa using hg

private theorem eo_pair23_eq_zero_g_iff {g : ℕ} (hg : 0 < g) {x : ℕ →₀ ℕ} (hx : x ∈ Eo g 1) :
    pair23 x = (0, g) ↔ ∃ w ∈ Ep g 1, x = prependList [0, 0, g] w := by
  refine ⟨fun hp ↦ ?_, by rintro ⟨w, _, rfl⟩; simp⟩
  have hx0 : x 0 = 0 := (mem_eo_iff.mp hx).2
  have hx1 : x 1 = 0 := by simpa [pair23_apply] using congrArg Prod.fst hp
  have hx2 : x 2 = g := by simpa [pair23_apply] using congrArg Prod.snd hp
  have hsh : shiftLeft x ∈ E g 1 := shiftLeft_mem_e_of_eo hx
  rcases e_cases_left hsh with hEp | ⟨w, _, hsh_eq⟩
  · rcases ep_cases_left hEp with h0 | ⟨c, _, w, hw, hsh_eq⟩ | ⟨c, hc, w, hw, hsh_eq⟩
    · have : x 2 = 0 := by simpa [shiftLeft_apply] using congrArg (· 1) h0
      omega
    · have hw0 : w 0 = g := by
        have hsh1 : shiftLeft x 1 = w 0 := by simpa using congrArg (· 1) hsh_eq
        rw [shiftLeft_apply, hx2] at hsh1
        exact hsh1.symm
      exact absurd hw0 (ep_head0_lt_g hg hw).ne
    · obtain rfl : c = 0 := by omega
      refine ⟨w, hw, ?_⟩
      rw [← prependList_head_shiftLeft x, hx0, hsh_eq,
        show [0, 0, g] = [0] ++ [0, g] from rfl, prependList_append]
  · have : x 1 = g := by simpa [shiftLeft_apply] using congrArg (· 0) hsh_eq
    omega

private theorem eo_step_telescoping {g : ℕ} (hg : 0 < g) (hh : 0 < 1) {u : ℕ →₀ ℕ}
    (hu : u ∈ Eo g 1) :
    ∀ n : ℕ,
      countG2 (pathOfIterateLubEo hg hh hu n) + u 1 =
        g * countHG1 (pathOfIterateLubEo hg hh hu n) +
          zeroGCount g u n + ((lub (Eo g 1))^[n] u) 1
  | 0 => by
    rw [countG2_pathOfIterateLubEo_zero, countHG1_pathOfIterateLubEo_zero, zeroGCount_zero,
      Function.iterate_zero_apply]
    omega
  | n + 1 => by
    have ih := eo_step_telescoping hg hh hu n
    have hcnt := counts_pathOfIterateLubEo_succ hg hh hu n
    set m₀ := countG2 (pathOfIterateLubEo hg hh hu n)
    set ℓ₀ := countHG1 (pathOfIterateLubEo hg hh hu n)
    set m₁ := countG2 (pathOfIterateLubEo hg hh hu (n + 1))
    set ℓ₁ := countHG1 (pathOfIterateLubEo hg hh hu (n + 1))
    let x := (lub (Eo g 1))^[n] u
    have ih_x : m₀ + u 1 = g * ℓ₀ + zeroGCount g u n + x 1 := ih
    have hzc : zeroGCount g u (n + 1) =
        zeroGCount g u n + if pair23 x = (0, g) then 1 else 0 := zeroGCount_succ g u n
    have hx : x ∈ Eo g 1 := iterate_lub_eo_mem hg hh hu n
    have hit_n1 : ((lub (Eo g 1))^[n + 1] u) 1 = (lub (Eo g 1) x) 1 := by
      rw [Function.iterate_succ_apply']
    rw [hzc, hit_n1]
    have hsh : shiftLeft x ∈ E g 1 := shiftLeft_mem_e_of_eo hx
    have hlub_x : lub (Eo g 1) x = prependList [0] (lub (E g 1) (shiftLeft x)) :=
      lub_eo_eq_prependList_lub_e hg hh hx
    rcases e_cases_left hsh with hEp | ⟨w, hw, hsh_eq⟩
    · have hnotEm : shiftLeft x ∉ Em g 1 := Set.disjoint_left.mp (ep_disjoint_em g 1) hEp
      obtain ⟨hg2, hhg1⟩ := hcnt.2 hnotEm
      rcases ep_cases_left hEp with h0 | ⟨c, hc, w, hw, hsh_eq⟩ | ⟨c, hc, w, hw, hsh_eq⟩
      · have hx1 : x 1 = 0 := by simpa [shiftLeft_apply] using congrArg (· 0) h0
        have hx2 : x 2 = 0 := by simpa [shiftLeft_apply] using congrArg (· 1) h0
        have hp : pair23 x ≠ (0, g) := fun h ↦ by
          have h2 : 0 = g := by simpa [pair23_apply, hx2] using congrArg Prod.snd h
          omega
        have hx'1 : (lub (Eo g 1) x) 1 = 1 := by rw [hlub_x, h0, lub_e_zero hg hh]; simp
        rw [hx1] at ih_x
        simp only [hp, ↓reduceIte]
        rw [hg2, hhg1, hx'1]
        omega
      · have hx1 : x 1 = c := by simpa [shiftLeft_apply] using congrArg (· 0) hsh_eq
        have hx2 : x 2 = w 0 := by simpa [shiftLeft_apply] using congrArg (· 1) hsh_eq
        have hp : pair23 x ≠ (0, g) := fun h ↦ by
          have h2 : w 0 = g := by simpa [pair23_apply, hx2] using congrArg Prod.snd h
          exact (ep_head0_lt_g hg hw).ne h2
        have hx'1 : (lub (Eo g 1) x) 1 = c + 1 := by
          rw [hlub_x, hsh_eq, lub_e_prepend_single hg hh hc hw]; simp
        rw [hx1] at ih_x
        simp only [hp, ↓reduceIte]
        rw [hg2, hhg1, hx'1]
        omega
      · obtain rfl : c = 0 := by omega
        have hx1 : x 1 = 0 := by simpa [shiftLeft_apply] using congrArg (· 0) hsh_eq
        have hx2 : x 2 = g := by simpa [shiftLeft_apply] using congrArg (· 1) hsh_eq
        have hp : pair23 x = (0, g) := by simp [pair23_apply, hx1, hx2]
        have hx'1 : (lub (Eo g 1) x) 1 = 0 := by
          rw [hlub_x, hsh_eq, lub_e_prepend_pair_max hg hh hw]; simp
        rw [hx1] at ih_x
        simp only [hp, ↓reduceIte]
        rw [hg2, hhg1, hx'1]
        omega
    · have hEm : shiftLeft x ∈ Em g 1 := hsh_eq ▸ prependList_mem_em hw
      obtain ⟨hg2, hhg1⟩ := hcnt.1 hEm
      have hx1 : x 1 = g := by simpa [shiftLeft_apply] using congrArg (· 0) hsh_eq
      have hp : pair23 x ≠ (0, g) := fun h ↦ by
        have h1 : g = 0 := by simpa [pair23_apply, hx1] using congrArg Prod.fst h
        omega
      have hx'1 : (lub (Eo g 1) x) 1 = 0 := by
        rw [hlub_x, hsh_eq, lub_em_eq hg hh hw]; simp
      rw [hx1] at ih_x
      simp only [hp, ↓reduceIte]
      rw [hg2, hhg1, hx'1, Nat.mul_add, mul_one]
      omega

private theorem zeroGCount_le_one_of_countHG1_lt {g : ℕ} (hg : 0 < g) (hh : 0 < 1)
    {u : ℕ →₀ ℕ} (hu : u ∈ Eo g 1) {n : ℕ}
    (hℓ : countHG1 (pathOfIterateLubEo hg hh hu n) < g) :
    zeroGCount g u n ≤ 1 := by
  have hno2 : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → k₂ < n →
      pair23 ((lub (Eo g 1))^[k₁] u) = (0, g) →
      pair23 ((lub (Eo g 1))^[k₂] u) = (0, g) → False := by
    intro k₁ k₂ h12 hk2n hp1 hp2
    have hx_eo : (lub (Eo g 1))^[k₁] u ∈ Eo g 1 := iterate_lub_eo_mem hg hh hu k₁
    have hy_eo : (lub (Eo g 1))^[k₂] u ∈ Eo g 1 := iterate_lub_eo_mem hg hh hu k₂
    obtain ⟨w₁, hw₁, hx_eq⟩ := (eo_pair23_eq_zero_g_iff hg hx_eo).mp hp1
    obtain ⟨w₂, hw₂, hy_eq⟩ := (eo_pair23_eq_zero_g_iff hg hy_eo).mp hp2
    set z := lub (E g 1) w₁ with hz_def
    have hzE : z ∈ E g 1 := lub_mem (e_subset_nnb g 1) (e_infinite hg hh) w₁
    set x' := (lub (Eo g 1))^[k₁ + 1] u with hx'_def
    have hx'_eo : x' ∈ Eo g 1 := iterate_lub_eo_mem hg hh hu (k₁ + 1)
    have hx'_eq : x' = prependList [0, 0, 0] z := by
      rw [hx'_def, Function.iterate_succ_apply', lub_eo_eq_prependList_lub_e hg hh hx_eo,
        hx_eq, show [0, 0, g] = 0 :: [0, g] from rfl, shiftLeft_prependList_cons,
        lub_e_prepend_pair_max hg hh hw₁, ← hz_def, ← prependList_append]
      rfl
    set d := k₂ - (k₁ + 1) with hd_def
    have hy_it : (lub (Eo g 1))^[k₂] u = (lub (Eo g 1))^[d] x' := by
      rw [hx'_def, ← Function.iterate_add_apply, show d + (k₁ + 1) = k₂ by omega]
    have hcolex_xy : toColex x' ≤ toColex ((lub (Eo g 1))^[k₂] u) := by
      rw [hy_it]
      rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd_pos
      · rw [← hd0]; simp
      · have hlt_eo : ∀ m ≥ 1, toColex x' < toColex ((lub (Eo g 1))^[m] x') := by
          intro m hm
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          induction j with
          | zero => simpa using lt_lub_eo hg hh x'
          | succ j ih =>
            rw [Function.iterate_succ_apply']
            exact lt_trans (ih (by omega)) (lt_lub_eo hg hh _)
        exact (hlt_eo d hd_pos).le
    have hcolex_zw : toColex z ≤ toColex w₂ := by
      by_contra hgt
      obtain ⟨m, hm_lt, hm_eq⟩ := toColex_lt_iff.mp (not_le.mp hgt)
      have hlt_yx : toColex (prependList [0, 0, g] w₂) < toColex (prependList [0, 0, 0] z) := by
        refine toColex_lt_iff.mpr ⟨m + 3, by simpa using hm_lt, fun k hk ↦ ?_⟩
        have hk3 : ¬ k < 3 := by omega
        simpa [prependList_apply, hk3] using hm_eq (k - 3) (by omega)
      rw [← hy_eq, ← hx'_eq] at hlt_yx
      exact not_lt_of_ge hcolex_xy hlt_yx
    set A := recSeq g 1 1 0 with hA_def
    set C := fun k ↦ A (k + 3) with hC_def
    have hA_rec : IsRecurrenceSeq g 1 A := by rw [hA_def]; exact isRecurrenceSeq_recSeq g 1 1 0
    have hA0 : A 0 = 1 := by rw [hA_def, recSeq_zero]
    have hA1 : A 1 = 0 := by rw [hA_def, recSeq_one]
    have hA2 : A 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, isRecurrenceSeq_iff.mp hA_rec 0, hA1, hA0]; ring
    have hA3 : A 3 = g := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, isRecurrenceSeq_iff.mp hA_rec 1, hA2, hA1]; ring
    have hA4 : A 4 = g ^ 2 + 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, isRecurrenceSeq_iff.mp hA_rec 2, hA3, hA2]; ring
    have hC0 : C 0 = g := by simpa [hC_def] using hA3
    have hC1 : C 1 = g ^ 2 + 1 := by simpa [hC_def] using hA4
    have hC_rec : IsRecurrenceSeq g 1 C :=
      isRecurrenceSeq_iff.mpr fun k ↦ by
        dsimp [C]
        have hk := isRecurrenceSeq_iff.mp hA_rec (k + 3)
        rwa [show k + 3 + 2 = k + 2 + 3 by omega, show k + 3 + 1 = k + 1 + 3 by omega] at hk
    have hC_pos : ∀ k, 0 < C k := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => rw [hC0]; exact hg
      | one => rw [hC1]; positivity
      | more k _ ih1 =>
        rw [isRecurrenceSeq_iff.mp hC_rec k]
        exact Nat.add_pos_left (Nat.mul_pos hg ih1) _
    have hC_init : g * C 0 < C 1 := by rw [hC0, hC1, sq]; omega
    have hev_C : evalSeq C z ≤ evalSeq C w₂ :=
      (toColex_le_iff_evalSeq_le_of_initial_lt hg hh hC_pos hC_rec hC_init hzE
        (mem_e_iff.mpr (.inl hw₂))).mp hcolex_zw
    have hev_d := mul_countHG1_pathOfIterateLubEo_eq hg hh hx'_eo d
    have hev_it_eq : evalSeq (recSeq g 1 1 0) ((lub (Eo g 1))^[d] x') =
        evalSeq A ((lub (Eo g 1))^[k₂] u) := by
      rw [← hA_def, hy_it]
    rw [one_mul, hev_it_eq, ← hA_def] at hev_d
    have hev_x' : evalSeq A x' = evalSeq C z := by
      rw [hx'_eq, evalSeq_cons₃, ← hC_def]; simp
    have hev_y : evalSeq A ((lub (Eo g 1))^[k₂] u) = g + evalSeq C w₂ := by
      rw [hy_eq, evalSeq_cons₃, hA2, ← hC_def]; simp
    rw [hev_x', hev_y] at hev_d
    have hge_g : g ≤ countHG1 (pathOfIterateLubEo hg hh hx'_eo d) := by omega
    have hseg_le : countHG1 (pathOfIterateLubEo hg hh hx'_eo d) ≤
        countHG1 (pathOfIterateLubEo hg hh hu n) :=
      countHG1_segment_le hg hh hu (a := k₁ + 1) (d := d) (by omega)
    omega
  rw [zeroGCount]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hno2 hab hb.1 ha.2 hb.2
  · exact hno2 hba ha.1 hb.2 ha.2

private theorem prop_zero_g_aux {g q M : ℕ} (hg3 : 3 ≤ g) (hq_lo : g + 2 ≤ q)
    (hq_hi : q ≤ g ^ 2 + 1) {δ : ℕ →₀ ℕ} (hδ1 : δ 1 = g) (hM_ge : g ^ 2 + g < M)
    {u : ℕ → ℕ →₀ ℕ} (hu_eo : ∀ B, u B ∈ Eo g 1)
    (hu_step : ∀ B ≤ g ^ 2 + g - 1, lub (Eo g 1) (u (B + 1)) = u B)
    (hu_it : ∀ B ≤ M, (lub (Eo g 1))^[B] (u B) = δ) :
    1 + evalSeq (recSeq g 1 q 1) δ ∈ RSet g 1 (recSeq g 1 q 1) := by
  have hg : 0 < g := by omega
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 q 1 with hG_def
  have hrec : IsRecurrenceSeq g 1 G := isRecurrenceSeq_recSeq g 1 q 1
  have hG0 : G 0 = q := by rw [hG_def, recSeq_zero]
  have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
  have hg2_pos : 1 ≤ g ^ 2 := Nat.one_le_pow 2 g hg
  have hB_props : ∀ B ≤ g ^ 2 + g - 1,
      (u B) 1 ≤ g ∧
      countHG1 (pathOfIterateLubEo hg hh (hu_eo B) B) < g ∧
      zeroGCount g (u B) B ≤ 1 ∧
      B + (u B) 1 =
        (g + 1) * countHG1 (pathOfIterateLubEo hg hh (hu_eo B) B) + zeroGCount g (u B) B + g ∧
      evalSeq G δ = evalSeq G (u B) +
        (B - countHG1 (pathOfIterateLubEo hg hh (hu_eo B) B)) +
        countHG1 (pathOfIterateLubEo hg hh (hu_eo B) B) * q := by
    intro B hB
    have hBM : B ≤ M := by omega
    set γ := pathOfIterateLubEo hg hh (hu_eo B) B with hγ_def
    have hlen : B = countG2 γ + countHG1 γ := by
      rw [← pathLength_eq_countG2_add_countHG1, pathLength_pathOfIterateLubEo]
    have htel := eo_step_telescoping hg hh (hu_eo B) B
    have hit_δ1 : ((lub (Eo g 1))^[B] (u B)) 1 = g := by rw [hu_it B hBM, hδ1]
    rw [← hγ_def, hit_δ1] at htel
    have hc_le : (u B) 1 ≤ g := eo_head1_le_g hg (hu_eo B)
    have hB_eq : B + (u B) 1 = (g + 1) * countHG1 γ + zeroGCount g (u B) B + g := by
      have hmul_g1 : (g + 1) * countHG1 γ = g * countHG1 γ + countHG1 γ := by ring
      omega
    have hℓ_lt : countHG1 γ < g := by
      by_contra hge
      have hmul : (g + 1) * g ≤ (g + 1) * countHG1 γ := Nat.mul_le_mul_left _ (by omega)
      have hgg : (g + 1) * g = g ^ 2 + g := by ring
      omega
    have hS_le : zeroGCount g (u B) B ≤ 1 := zeroGCount_le_one_of_countHG1_lt hg hh (hu_eo B) hℓ_lt
    have hev_B := evalSeq_iterate_lub_eo hg hh hrec (hu_eo B) B
    have hev_lhs : evalSeq G ((lub (Eo g 1))^[B] (u B)) = evalSeq G δ := by rw [hu_it B hBM]
    rw [hev_lhs, ← hγ_def, pathWeight_eq, hG0, hG1, mul_one, one_mul] at hev_B
    exact ⟨hc_le, hℓ_lt, hS_le, hB_eq, by omega⟩
  have hmk_rSet : ∀ (B a : ℕ), 1 ≤ a → a ≤ g → (u B) 1 < g →
      evalSeq G δ = evalSeq G (u B) + (a * q - 1) → 1 + evalSeq G δ ∈ RSet g 1 G := by
    intro B a ha1 hag hc_lt hev_δ
    have hsh_ep : shiftLeft (u B) ∈ Ep g 1 := by
      rcases e_cases_left (shiftLeft_mem_e_of_eo (hu_eo B)) with hEp | ⟨v, _, heq⟩
      · exact hEp
      · have : (u B) 1 = g := by simpa [shiftLeft_apply] using congrArg (· 0) heq
        omega
    set ε := prependList [a] (shiftLeft (u B)) with hε_def
    have hε_mem : ε ∈ E g 1 := prependList_le_g_mem_e hag hsh_ep
    have hev_uB : evalSeq G (u B) = evalSeq (fun k ↦ G (k + 1)) (shiftLeft (u B)) := by
      conv_lhs => rw [← prependList_head_shiftLeft (u B), (mem_eo_iff.mp (hu_eo B)).2,
        evalSeq_cons]
      simp
    have hev_ε : evalSeq G ε = a * q + evalSeq G (u B) := by
      rw [hε_def, evalSeq_cons, hG0, ← hev_uB]
    have haq_pos : 1 ≤ a * q := Nat.mul_pos ha1 (by omega)
    exact mem_rSet_iff.mpr ⟨by omega, ε, hε_mem, by omega⟩
  have hsolve_W : ∀ (L W a : ℕ), L ≤ g - 1 → 2 ≤ W → W ≤ g → 1 ≤ a → a ≤ g →
      a * q = L * (g + q) + W + 1 → 1 + evalSeq G δ ∈ RSet g 1 G := by
    intro L W a hL hW2 hWg ha1 hag heq_aq
    set B := L * (g + 1) + W with hB_def
    have hB_le : B ≤ g ^ 2 + g - 1 := by
      have hL_mul : L * (g + 1) ≤ (g - 1) * (g + 1) := Nat.mul_le_mul_right _ hL
      have hexp : (g - 1) * (g + 1) + g = g ^ 2 + g - 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
        change (m + 2) * (m + 3 + 1) + (m + 3) = (m + 3) ^ 2 + (m + 3) - 1
        have h1 : (m + 2) * (m + 3 + 1) + (m + 3) + 1 = (m + 3) ^ 2 + (m + 3) := by ring
        omega
      omega
    obtain ⟨hc_le, _, hS_le, hB_eq, hev_δ⟩ := hB_props B hB_le
    set ℓ := countHG1 (pathOfIterateLubEo hg hh (hu_eo B) B) with hℓ_def
    have hB_comm : B = (g + 1) * L + W := by rw [hB_def]; ring
    have hℓ_eq : ℓ = L := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : (g + 1) * (ℓ + 1) ≤ (g + 1) * L := Nat.mul_le_mul_left _ hlt
        rw [Nat.mul_add, mul_one] at hle1; omega
      · have hge1 : (g + 1) * (L + 1) ≤ (g + 1) * ℓ := Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_add, mul_one] at hge1; omega
    have hc_lt : (u B) 1 < g := by rw [hℓ_eq] at hB_eq; omega
    refine hmk_rSet B a ha1 hag hc_lt ?_
    rw [hℓ_eq] at hev_δ
    have hBL : B - L + L * q = L * (g + q) + W := by
      have hB_sub : B - L = L * g + W := by
        have : B = L * g + W + L := by rw [hB_def]; ring
        omega
      rw [hB_sub, Nat.mul_add]; ring
    omega
  rcases (by omega : q = g ^ 2 ∨ q = g ^ 2 + 1 ∨ q ≤ g ^ 2 - 1) with rfl | rfl | hq_lt
  · exact hsolve_W (g - 1) (g - 1) g le_rfl (by omega) (by omega) (by omega) le_rfl (by
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      change (m + 3) * (m + 3) ^ 2 = (m + 2) * (m + 3 + (m + 3) ^ 2) + (m + 2) + 1
      ring)
  · exact hsolve_W (g - 1) g g le_rfl (by omega) le_rfl (by omega) le_rfl (by
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      change (m + 3) * ((m + 3) ^ 2 + 1) =
        (m + 2) * (m + 3 + ((m + 3) ^ 2 + 1)) + (m + 3) + 1
      ring)
  · obtain ⟨ℓ', r', hqr, hr_lt⟩ : ∃ ℓ' r', q = g * ℓ' + r' ∧ r' < g :=
      ⟨q / g, q % g, (Nat.div_add_mod q g).symm, Nat.mod_lt q hg⟩
    have hℓ'_pos : 1 ≤ ℓ' := by
      by_contra h0
      obtain rfl : ℓ' = 0 := by omega
      rw [mul_zero, zero_add] at hqr
      omega
    have hℓ'_le : ℓ' ≤ g - 1 := by
      by_contra hge
      have hmul : g * g ≤ g * ℓ' := Nat.mul_le_mul_left g (by omega)
      rw [← sq] at hmul; omega
    rcases (by omega : r' ≤ 1 ∨ r' = 2 ∨ 3 ≤ r') with hr01 | hr2 | hr3
    · have hℓ'_ge2 : 2 ≤ ℓ' := by
        by_contra hlt2
        obtain rfl : ℓ' = 1 := by omega
        rw [mul_one] at hqr; omega
      exact hsolve_W (ℓ' - 1) (g + r' - 1) ℓ' (by omega) (by omega) (by omega)
        (by omega) (by omega) (by
          obtain ⟨k, hk⟩ : ∃ k, ℓ' = k + 1 := ⟨ℓ' - 1, by omega⟩
          rw [hk, Nat.add_sub_cancel]
          have hsub : g + r' - 1 + 1 = g + r' := by omega
          rw [Nat.add_assoc _ (g + r' - 1) 1, hsub, hqr, hk]
          ring)
    · set B₂ := ℓ' * (g + 1) with hB₂_def
      set B₁ := B₂ + 1 with hB₁_def
      have hB₂_le : B₂ ≤ g ^ 2 + g - 2 := by
        have hmul : ℓ' * (g + 1) ≤ (g - 1) * (g + 1) := Nat.mul_le_mul_right _ hℓ'_le
        have hexp : (g - 1) * (g + 1) ≤ g ^ 2 + g - 2 := by
          obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
          change (m + 2) * (m + 3 + 1) ≤ (m + 3) ^ 2 + (m + 3) - 2
          have h1 : (m + 2) * (m + 3 + 1) + (m + 2) + 2 = (m + 3) ^ 2 + (m + 3) := by ring
          omega
        omega
      have hB₁_le : B₁ ≤ g ^ 2 + g - 1 := by omega
      obtain ⟨hc1_le, _, hS1_le, hB1_eq, hev1⟩ := hB_props B₁ hB₁_le
      obtain ⟨hc2_le, _, hS2_le, hB2_eq, hev2⟩ := hB_props B₂ (by omega)
      rcases (by omega : zeroGCount g (u B₁) B₁ = 0 ∨ zeroGCount g (u B₁) B₁ = 1) with hS0 | hS1
      · set ℓ₁ := countHG1 (pathOfIterateLubEo hg hh (hu_eo B₁) B₁) with hℓ₁_def
        have hB1_comm : B₁ = (g + 1) * ℓ' + 1 := by rw [hB₁_def, hB₂_def]; ring
        have hℓ1_eq : ℓ₁ = ℓ' := by
          rw [hS0] at hB1_eq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle1 : (g + 1) * (ℓ₁ + 1) ≤ (g + 1) * ℓ' := Nat.mul_le_mul_left _ hlt
            rw [Nat.mul_add, mul_one] at hle1; omega
          · have hge1 : (g + 1) * (ℓ' + 1) ≤ (g + 1) * ℓ₁ := Nat.mul_le_mul_left _ hgt
            rw [Nat.mul_add, mul_one] at hge1; omega
        have hc1_lt : (u B₁) 1 < g := by rw [hS0, hℓ1_eq] at hB1_eq; omega
        refine hmk_rSet B₁ (ℓ' + 1) (by omega) (by omega) hc1_lt ?_
        rw [hℓ1_eq] at hev1
        have hsub1 : B₁ - ℓ' = ℓ' * g + 1 := by
          have : B₁ = ℓ' * g + 1 + ℓ' := by rw [hB₁_def, hB₂_def]; ring
          omega
        rw [hsub1] at hev1
        have hcalc : (ℓ' + 1) * q = ℓ' * g + 1 + ℓ' * q + 1 := by
          rw [hqr, hr2]; ring
        omega
      · have hu1_step : (lub (Eo g 1))^[1] (u B₁) = u B₂ := by
          rw [Function.iterate_one, hB₁_def]
          exact hu_step B₂ (by omega)
        have hS_split : zeroGCount g (u B₁) B₁ =
            (if pair23 (u B₁) = (0, g) then 1 else 0) + zeroGCount g (u B₂) B₂ := by
          have hzc1 : zeroGCount g (u B₁) 1 = if pair23 (u B₁) = (0, g) then 1 else 0 := by
            rw [zeroGCount_succ, zeroGCount_zero, zero_add, Function.iterate_zero_apply]
          have hadd := zeroGCount_add g (u B₁) 1 B₂
          rw [show 1 + B₂ = B₁ from by omega, hzc1, hu1_step] at hadd
          exact hadd
        have hp_ne : pair23 (u B₁) ≠ (0, g) := by
          intro hp
          have hc1_0 : (u B₁) 1 = 0 := by simpa [pair23_apply] using congrArg Prod.fst hp
          set ℓ₁ := countHG1 (pathOfIterateLubEo hg hh (hu_eo B₁) B₁) with hℓ₁_def
          rw [hc1_0, hS1] at hB1_eq
          have hmod1 : (B₁ + 0) % (g + 1) = 1 := by
            rw [hB₁_def, hB₂_def, Nat.add_zero, Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega)]
          have hmod2 : ((g + 1) * ℓ₁ + 1 + g) % (g + 1) = 0 := by
            rw [show (g + 1) * ℓ₁ + 1 + g = (ℓ₁ + 1) * (g + 1) by ring, Nat.mul_mod_left]
          have hcongr := congrArg (· % (g + 1)) hB1_eq
          rw [hmod1, hmod2] at hcongr
          exact Nat.one_ne_zero hcongr
        have hS2_eq1 : zeroGCount g (u B₂) B₂ = 1 := by
          simp only [hp_ne, ↓reduceIte, zero_add] at hS_split
          omega
        set ℓ₂ := countHG1 (pathOfIterateLubEo hg hh (hu_eo B₂) B₂) with hℓ₂_def
        have hB2_mul : B₂ = (g + 1) * ℓ' := by rw [hB₂_def]; ring
        have hℓ2_eq : ℓ₂ + 1 = ℓ' ∧ (u B₂) 1 = 0 := by
          rw [hS2_eq1, show (g + 1) * ℓ₂ + 1 + g = (g + 1) * (ℓ₂ + 1) by ring] at hB2_eq
          have hℓ_succ : ℓ₂ + 1 = ℓ' := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle1 : (g + 1) * (ℓ₂ + 1 + 1) ≤ (g + 1) * ℓ' := Nat.mul_le_mul_left _ hlt
              rw [Nat.mul_add, mul_one] at hle1; omega
            · have hge1 : (g + 1) * (ℓ' + 1) ≤ (g + 1) * (ℓ₂ + 1) := Nat.mul_le_mul_left _ hgt
              rw [Nat.mul_add, mul_one] at hge1; omega
          refine ⟨hℓ_succ, ?_⟩
          rw [hℓ_succ] at hB2_eq
          omega
        refine hmk_rSet B₂ ℓ' hℓ'_pos (by omega) (by omega) ?_
        obtain ⟨k, hk⟩ : ∃ k, ℓ' = k + 1 := ⟨ℓ₂, hℓ2_eq.1.symm⟩
        have hℓ2_k : ℓ₂ = k := by omega
        rw [hℓ2_k] at hev2
        rw [hk]
        have hsub2 : B₂ - k = k * g + g + 1 := by
          have : B₂ = k * g + g + 1 + k := by rw [hB₂_def, hk]; ring
          omega
        rw [hsub2] at hev2
        have hcalc : (k + 1) * q = k * g + g + 1 + k * q + 1 := by
          rw [hqr, hr2, hk]; ring
        omega
    · exact hsolve_W ℓ' (r' - 1) (ℓ' + 1) hℓ'_le (by omega) (by omega)
        (by omega) (by omega) (by
          have hsub : r' - 1 + 1 = r' := by omega
          rw [Nat.add_assoc _ (r' - 1) 1, hsub, hqr]
          ring)

/-- Key Case I induction step: when `3 ≤ g`, `g + 2 ≤ q ≤ g ^ 2 + 1`, `w ∈ Ep g 1`, and
`G 3 ≤ evalSeq G (prependList [0, 0] w)` for `G = recSeq g 1 q 1`, the integer
`1 + evalSeq G (prependList [0, g] w)` belongs to `RSet g 1 G`. -/
theorem prop_zero_g {g q : ℕ} (hg3 : 3 ≤ g) (hq_lo : g + 2 ≤ q) (hq_hi : q ≤ g ^ 2 + 1)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g 1)
    (hlarge : recSeq g 1 q 1 3 ≤ evalSeq (recSeq g 1 q 1) (prependList [0, 0] w)) :
    1 + evalSeq (recSeq g 1 q 1) (prependList [0, g] w) ∈ RSet g 1 (recSeq g 1 q 1) := by
  have hg : 0 < g := by omega
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 q 1 with hG_def
  have hrec : IsRecurrenceSeq g 1 G := isRecurrenceSeq_recSeq g 1 q 1
  have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
  have hG3 : G 3 = g * G 2 + 1 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, isRecurrenceSeq_iff.mp hrec 1, hG1, mul_one]
  have hord_w : 2 ≤ ord w := by
    by_contra hlt2
    have hord1 : ord w ≤ 1 := by omega
    have hw0_lt : w 0 < g := ep_head0_lt_g hg hw
    have hev00 : evalSeq G (prependList [0, 0] w) = w 0 * G 2 := by
      rw [evalSeq_cons₂, evalSeq_eq_sum_range hord1]
      simp
    rw [hev00, hG3] at hlarge
    have hmul : w 0 * G 2 ≤ (g - 1) * G 2 := Nat.mul_le_mul_right _ (by omega)
    have hgm : g * G 2 = (g - 1) * G 2 + G 2 := by
      conv_lhs => rw [show g = (g - 1) + 1 by omega, Nat.add_mul, one_mul]
    omega
  set δ := prependList [0, g] w with hδ_def
  have hδ_eo : δ ∈ Eo g 1 := by
    rw [hδ_def, show [0, g] = [0] ++ [g] from rfl, prependList_append]
    exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inr (prependList_mem_em hw)))
  set M := evalSeq (HSeq g 1) (shiftLeft δ) with hM_def
  have hM_ge : g ^ 2 + g < M := by
    have hsh_δ : shiftLeft δ = prependList [g] w := by
      rw [hδ_def, show [0, g] = 0 :: [g] from rfl, shiftLeft_prependList_cons]
    have hw_ne : w ≠ 0 := ord_pos_iff.mp (by omega)
    have hm1 : 1 ≤ w (ord w - 1) := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hw_ne)
    have hH2_le : g ^ 2 + g + 1 ≤ HSeq g 1 (ord w) := by
      have hH2 : HSeq g 1 2 = g ^ 2 + g + 1 := by
        rw [HSeq_add_two, HSeq_one, HSeq_zero]; ring
      rw [← hH2]
      rcases eq_or_lt_of_le hord_w with h2 | hgt2
      · rw [← h2]
      · exact (strictMono_HSeq hg hh hgt2).le
    have hev_sh : M = g * 1 + evalSeq (fun k ↦ HSeq g 1 (k + 1)) w := by
      rw [hM_def, hsh_δ, evalSeq_cons, HSeq_zero]
    have hterm : HSeq g 1 (ord w) ≤ evalSeq (fun k ↦ HSeq g 1 (k + 1)) w := by
      rw [evalSeq_eq_sum_range (le_refl (ord w))]
      have hle_s := Finset.single_le_sum (f := fun k ↦ w k * HSeq g 1 (k + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : ord w - 1 < ord w))
      rw [show ord w - 1 + 1 = ord w by omega] at hle_s
      have h1mul : 1 * HSeq g 1 (ord w) ≤ w (ord w - 1) * HSeq g 1 (ord w) :=
        Nat.mul_le_mul_right _ hm1
      rw [one_mul] at h1mul
      omega
    omega
  have hM_it : (lub (Eo g 1))^[M] 0 = δ := by
    refine (iterate_lub_eo_eq_iff_evalH hg hh (zero_mem_eo hg hh) hδ_eo M).mpr ?_
    simp [hM_def]
  exact prop_zero_g_aux hg3 hq_lo hq_hi (by rw [hδ_def]; simp) hM_ge
    (u := fun B ↦ (lub (Eo g 1))^[M - B] 0)
    (fun B ↦ iterate_lub_eo_mem hg hh (zero_mem_eo hg hh) (M - B))
    (fun B hB ↦ by
      rw [← Function.iterate_succ_apply' (lub (Eo g 1)) (M - (B + 1)) 0, Nat.succ_eq_add_one,
        show M - (B + 1) + 1 = M - B by omega])
    (fun B hBM ↦ by
      rw [← Function.iterate_add_apply, show B + (M - B) = M by omega, hM_it])

private theorem hasUniqueExpansion_golden_case_one_gt {g q : ℕ} (hg : 0 < g)
    (hq : g ^ 2 + 1 < q) : HasUniqueExpansion g 1 (recSeq g 1 q 1) := by
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 q 1 with hG_def
  have hG : InHClass g 1 G := by
    rw [hG_def]
    exact (inHClass_recSeq_iff hg).mpr
      ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, Nat.coprime_one_right q⟩, by omega⟩
  have hrec : IsRecurrenceSeq g 1 G := isRecurrenceSeq_recSeq g 1 q 1
  have hG0 : G 0 = q := by rw [hG_def, recSeq_zero]
  have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
  by_contra hnot
  rw [hasUniqueExpansion_iff_forall_not_hasCollision] at hnot
  obtain ⟨ε, hcol'⟩ := not_forall.mp hnot
  have hε : ε ∈ E g 1 := Classical.not_not.mp fun hn ↦ hcol' fun h ↦ absurd h hn
  have hcol : HasCollision g 1 G ε := Classical.not_not.mp fun hn ↦ hcol' fun _ ↦ hn
  obtain ⟨δ, hδ, hlt, heq⟩ := (hasCollision_def g 1 G ε).mp hcol
  obtain ⟨n, _, hn_pos, hn_eq, _, _, _, _, _, _, _⟩ :=
    (initial_values_iff hg hh hG hε hδ hlt).mp heq
  set u₁ := tailTuple ε with hu1_def
  set u₂ := tailTuple δ with hu2_def
  have hu₁ : u₁ ∈ Eo g 1 := tailTuple_mem_eo hε
  have hu₂ : u₂ ∈ Eo g 1 := tailTuple_mem_eo hδ
  set γ := pathOfIterateLubEo hg hh hu₁ n with hγ_def
  have hev_it := evalSeq_iterate_lub_eo hg hh hrec hu₁ n
  have hev_u2 : evalSeq G ((lub (Eo g 1))^[n] u₁) = evalSeq G u₂ := by rw [hn_eq]
  rw [hev_u2, ← hγ_def, pathWeight_eq, hG0, hG1, mul_one, one_mul] at hev_it
  have hdecomp_ε : Finsupp.single 0 (ε 0) + u₁ = ε := by
    rw [hu1_def, ← headTuple_def, headTuple_add_tailTuple]
  have hdecomp_δ : Finsupp.single 0 (δ 0) + u₂ = δ := by
    rw [hu2_def, ← headTuple_def, headTuple_add_tailTuple]
  have heq' := heq
  rw [← hdecomp_ε, ← hdecomp_δ, evalSeq_add, evalSeq_single, evalSeq_add, evalSeq_single,
    hG0] at heq'
  have hpos_wt : 0 < countG2 γ + countHG1 γ * q := by
    have hlen : n = countG2 γ + countHG1 γ := by
      rw [← pathLength_eq_countG2_add_countHG1, pathLength_pathOfIterateLubEo]
    by_cases hm0 : countG2 γ = 0
    · have hℓ_pos : 0 < countHG1 γ := by omega
      exact Nat.add_pos_right _ (Nat.mul_pos hℓ_pos (by omega))
    · exact Nat.add_pos_left (by omega) _
  have hmul_lt : δ 0 * q < ε 0 * q := by omega
  have h0lt : δ 0 < ε 0 := (Nat.mul_lt_mul_right (by omega : 0 < q)).mp hmul_lt
  have hε0_le : ε 0 ≤ g := by
    have hb := mem_nnb_iff.mp (mem_e_mem_nnb hε) 0
    rw [baseBound_def] at hb; omega
  have hd_eq : (ε 0 - δ 0) * q = countG2 γ + countHG1 γ * q := by
    have hmul : δ 0 * q + (ε 0 - δ 0) * q = ε 0 * q := by
      rw [← Nat.add_mul, Nat.add_sub_of_le h0lt.le]
    omega
  have hu1_lt_g : u₁ 1 < g := by
    rw [hu1_def, show (1 : ℕ) = 0 + 1 from rfl, tailTuple_succ_apply]
    change ε 1 < g
    rcases e_cases_left hε with hEp | ⟨w, hw, rfl⟩
    · rcases ep_cases_left hEp with rfl | ⟨c, _, w, hw, rfl⟩ | ⟨c, hc, _, _, rfl⟩
      · simp at h0lt
      · simpa using ep_head0_lt_g hg hw
      · obtain rfl : c = 0 := by omega
        simp at h0lt
    · simpa using ep_head0_lt_g hg hw
  have hm_pos : 0 < countG2 γ := by
    have hstep0 := (counts_pathOfIterateLubEo_succ hg hh hu₁ 0).2
    have hnotEm0 : shiftLeft u₁ ∉ Em g 1 := by
      intro hEm
      have : u₁ 1 = g := by simpa [shiftLeft_apply] using (mem_em_def.mp hEm).2.2.1
      omega
    have hm1 : countG2 (pathOfIterateLubEo hg hh hu₁ 1) = 1 := by
      rw [(hstep0 hnotEm0).1, countG2_pathOfIterateLubEo_zero, zero_add]
    have hmono := countG2_pathOfIterateLubEo_mono hg hh hu₁ hn_pos
    rw [hm1, ← hγ_def] at hmono
    omega
  have hℓ_lt_g : countHG1 γ < g := by
    have hle_gq : countG2 γ + countHG1 γ * q ≤ g * q := by
      calc
        countG2 γ + countHG1 γ * q = (ε 0 - δ 0) * q := hd_eq.symm
        _ ≤ g * q := Nat.mul_le_mul_right q (by omega)
    by_contra hge
    have : g * q ≤ countHG1 γ * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hm_ge_q : q ≤ countG2 γ := by
    have hsub : countG2 γ = (ε 0 - δ 0 - countHG1 γ) * q := by
      rw [Nat.sub_mul]
      have : countHG1 γ * q ≤ (ε 0 - δ 0) * q := by omega
      omega
    have hpos_k : 1 ≤ ε 0 - δ 0 - countHG1 γ := by
      by_contra h0; obtain hz : ε 0 - δ 0 - countHG1 γ = 0 := by omega
      rw [hz, zero_mul] at hsub; omega
    have h1q : 1 * q ≤ (ε 0 - δ 0 - countHG1 γ) * q := Nat.mul_le_mul_right q hpos_k
    rw [one_mul] at h1q
    omega
  have htel := eo_step_telescoping hg hh hu₁ n
  have hS_le : zeroGCount g u₁ n ≤ 1 := zeroGCount_le_one_of_countHG1_lt hg hh hu₁ hℓ_lt_g
  have hu2_le : ((lub (Eo g 1))^[n] u₁) 1 ≤ g := by
    rw [hn_eq]; exact eo_head1_le_g hg hu₂
  have hℓ_mul : g * countHG1 γ ≤ g * (g - 1) := Nat.mul_le_mul_left g (by omega)
  have hg_sq : g * (g - 1) + 1 + g = g ^ 2 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    simp only [Nat.add_sub_cancel_right]
    ring
  rw [← hγ_def] at htel
  omega

/-- Case I complete classification for `3 ≤ g` and `(G 0, G 1) = (q, 1)`: if `2 ≤ q ≤ g ^ 2 + 1`,
`rCard g 1 G X = X + O(1)`; if `g ^ 2 + 1 < q`, `G` has the unique expansion property. -/
theorem golden_case_one {g q : ℕ} (hg3 : 3 ≤ g) :
    let G := recSeq g 1 q 1
    (2 ≤ q → q ≤ g ^ 2 + 1 →
      (fun X : ℕ ↦ (rCard g 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ)) ∧
    (g ^ 2 + 1 < q → HasUniqueExpansion g 1 G) := by
  dsimp only
  have hg : 0 < g := by omega
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  set G := recSeq g 1 q 1 with hG_def
  refine ⟨fun hq2 hq_hi ↦ ?_, fun hq_gt ↦ hasUniqueExpansion_golden_case_one_gt hg hq_gt⟩
  rcases le_or_gt q (g + 1) with hq_sm | hq_lg
  · have hall := (golden_case_one_small hg hq2 hq_sm).1
    rw [← hG_def] at hall
    exact rCard_sub_id_isBigO_one_of_forall_ge hall
  · have hrec : IsRecurrenceSeq g 1 G := isRecurrenceSeq_recSeq g 1 q 1
    have hG1 : G 1 = 1 := by rw [hG_def, recSeq_one]
    have hG2 : G 2 = g + q := by
      rw [hG_def, recSeq_add_two, recSeq_one, recSeq_zero]; ring
    have hG4_ge : g + G 3 ≤ G 4 := by
      have h4 : G 4 = g * G 3 + G 2 := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, isRecurrenceSeq_iff.mp hrec 2, one_mul]
      have : 1 * G 3 ≤ g * G 3 := Nat.mul_le_mul_right _ hg
      omega
    have hall_G4 : ∀ m ≥ G 4, m ∈ RSet g 1 G := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + G 4 := ⟨m - G 4, by omega⟩
      induction k with
      | zero =>
        rw [zero_add]
        refine mem_rSet_iff.mpr ⟨by omega, Finsupp.single 4 1, mem_e_single hg hh, ?_⟩
        rw [evalSeq_single, one_mul]
      | succ k ih =>
        obtain ⟨_, δ, hδ, hev⟩ := mem_rSet_iff.mp (ih (by omega))
        rw [show k + 1 + G 4 = 1 + (k + G 4) from by omega, ← hev]
        by_cases h0g : ∃ w ∈ Ep g 1, δ = prependList [0, g] w
        · obtain ⟨w, hw, rfl⟩ := h0g
          have hev_0g : evalSeq G (prependList [0, g] w) =
              g + evalSeq G (prependList [0, 0] w) := by
            rw [evalSeq_cons₂, evalSeq_cons₂, hG1]; omega
          have hlarge : G 3 ≤ evalSeq G (prependList [0, 0] w) := by omega
          rw [hG_def] at hlarge ⊢
          exact prop_zero_g hg3 (by omega) hq_hi hw hlarge
        · rw [hG_def]
          exact step_non_zero_g_case_1 hg hδ h0g
    exact rCard_sub_id_isBigO_one_of_forall_ge hall_G4

/-! ### Part 4: Complete `g`-Golden Classification and Boundary Counterexample -/

/-- Complete classification for the `g`-golden ratio recurrence (`h = 1`, `0 < g`):
for any `G ∈ HClass g 1` with limiting ratio `p = pConst g 1 G (vCountByLen g 1 G)` and
`r = rConst g 1 G`:
1. If `G 0 = 1` and `G 1 ≤ g`, then `rCard g 1 G X = X` for all `X` and `p = 1`.
2. If `G 0 = 1` and `g < G 1`, then `G` has the unique expansion property and `p = r ≤ 1`, with
   `r < 1 ↔ g + 2 ≤ G 1` (at `G 1 = g + 1`, `G = HSeq g 1` and `p = r = 1`).
3. If `G 1 = 1` and `G 0 ≤ g ^ 2 + 1`, then `rCard g 1 G X = X + O(1)` and `p = 1`.
4. If `G 1 = 1` and `g ^ 2 + 1 < G 0`, then `G` has the unique expansion property and `p = r < 1`.
-/
theorem main_theorem_3 {g : ℕ} (hg : 0 < g) {G : ℕ → ℕ} (hG : InHClass g 1 G) :
    let p := pConst g 1 G (vCountByLen g 1 G)
    let r := rConst g 1 G
    (G 0 = 1 → G 1 ≤ g → (∀ X : ℕ, rCard g 1 G X = X) ∧ p = 1) ∧
    (G 0 = 1 → g < G 1 →
      HasUniqueExpansion g 1 G ∧ p = r ∧ r ≤ 1 ∧ (r < 1 ↔ g + 2 ≤ G 1)) ∧
    (G 1 = 1 → G 0 ≤ g ^ 2 + 1 →
      ((fun X : ℕ ↦ (rCard g 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ)) ∧ p = 1) ∧
    (G 1 = 1 → g ^ 2 + 1 < G 0 →
      HasUniqueExpansion g 1 G ∧ p = r ∧ r < 1) := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  obtain ⟨hpos, hrec, hne01, _⟩ := inHClass_def.mp hG
  have hG_eq : G = recSeq g 1 (G 0) (G 1) := eq_recSeq_of_isRecurrenceSeq hrec
  have hα_pos : 0 < charRootAlpha g 1 := charRootAlpha_pos hh
  have hp_one_of_bigO :
      ((fun X : ℕ ↦ (rCard g 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ)) →
        pConst g 1 G (vCountByLen g 1 G) = 1 := by
    intro hbo
    have hbo' : (fun X : ℕ ↦ (rCard g 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] errTerm g 1 := by
      rwa [errTerm_one_eq_one hg]
    have hlo := hbo'.trans_isLittleO (errTerm_isLittleO_id hg hh)
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add hlo.tendsto_div_nhds_zero
    rw [add_zero] at hadd
    have ht1 : Filter.Tendsto (fun X : ℕ ↦ (rCard g 1 G X : ℝ) / (X : ℝ))
        Filter.atTop (nhds 1) := by
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    exact tendsto_nhds_unique (tendsto_rCard_div_atTop hg hh hG) ht1
  refine ⟨fun h0 h1_le ↦ ?_, fun h0 h1_gt ↦ ?_, fun h1 h0_le ↦ ?_, fun h1 h0_gt ↦ ?_⟩
  · have hq1 : 1 ≤ G 1 := hpos 1
    have hr_eq : ∀ X : ℕ, rCard g 1 G X = X := fun X ↦ by
      rw [hG_eq, h0]
      exact ((golden_case_two (g := g) (q := G 1) hg).1 hq1 h1_le).2 X
    have hbo : (fun X : ℕ ↦ (rCard g 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ) := by
      simp only [hr_eq, sub_self]
      exact Asymptotics.isBigO_zero _ _
    exact ⟨hr_eq, hp_one_of_bigO hbo⟩
  · have huniq : HasUniqueExpansion g 1 G := by
      rw [hG_eq, h0]
      exact (golden_case_two (g := g) (q := G 1) hg).2 h1_gt
    have hp_eq : pConst g 1 G (vCountByLen g 1 G) = rConst g 1 G :=
      (uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).2.mp huniq
    have hr_form : rConst g 1 G =
        (((g : ℝ) + 1) * charRootAlpha g 1 + 1) / ((G 1 : ℝ) * charRootAlpha g 1 + 1) := by
      rw [rConst_def, h0]; simp
    have hden_pos : 0 < (G 1 : ℝ) * charRootAlpha g 1 + 1 := by positivity
    have hg1_ge : ((g : ℝ) + 1) ≤ (G 1 : ℝ) := by exact_mod_cast (by omega : g + 1 ≤ G 1)
    have hr_le1 : rConst g 1 G ≤ 1 := by
      rw [hr_form, div_le_one hden_pos]
      nlinarith
    have hr_lt_iff : rConst g 1 G < 1 ↔ g + 2 ≤ G 1 := by
      rw [hr_form, div_lt_one hden_pos]
      constructor
      · intro hlt
        have hlt_cast : (g : ℝ) + 1 < (G 1 : ℝ) := by nlinarith
        have hlt_nat : g + 1 < G 1 := by exact_mod_cast hlt_cast
        omega
      · intro hge2
        have hgt_cast : (g : ℝ) + 1 < (G 1 : ℝ) := by exact_mod_cast (by omega : g + 1 < G 1)
        nlinarith
    exact ⟨huniq, hp_eq, hr_le1, hr_lt_iff⟩
  · have h0_ge2 : 2 ≤ G 0 := by have := hpos 0; omega
    have hbo : (fun X : ℕ ↦ (rCard g 1 G X : ℝ) - (X : ℝ)) =O[Filter.atTop] fun _ ↦ (1 : ℝ) := by
      rcases (by omega : g = 1 ∨ g = 2 ∨ 3 ≤ g) with rfl | rfl | hg3
      · obtain h02 : G 0 = 2 := by omega
        have hr_eq : ∀ X : ℕ, rCard 1 1 G X = X := fun X ↦ by
          rw [hG_eq, h02, h1]
          exact (golden_case_one_small (g := 1) (q := 2) hg (by omega) (by omega)).2 X
        simp only [hr_eq, sub_self]
        exact Asymptotics.isBigO_zero _ _
      · have hmem : (G 0, G 1) ∈ nonUniquePairs21 := by
          rw [nonUniquePairs21_def]
          rcases (by omega : G 0 = 2 ∨ G 0 = 3 ∨ G 0 = 4 ∨ G 0 = 5) with e | e | e | e <;>
            (rw [e, h1]; decide)
        exact ((main_theorem_2_part1 hG).2.1 hmem).2
      · rw [hG_eq, h1]
        exact (golden_case_one (g := g) (q := G 0) hg3).1 h0_ge2 h0_le
    exact ⟨hbo, hp_one_of_bigO hbo⟩
  · have huniq : HasUniqueExpansion g 1 G := by
      rw [hG_eq, h1]
      exact hasUniqueExpansion_golden_case_one_gt (g := g) (q := G 0) hg h0_gt
    have hp_eq : pConst g 1 G (vCountByLen g 1 G) = rConst g 1 G :=
      (uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).2.mp huniq
    have hr_form : rConst g 1 G =
        (((g : ℝ) + 1) * charRootAlpha g 1 + 1) / (charRootAlpha g 1 + (G 0 : ℝ)) := by
      rw [rConst_def, h1]; simp
    have hden_pos : 0 < charRootAlpha g 1 + (G 0 : ℝ) := by positivity
    have hsqrt_lt : (g : ℝ) * Real.sqrt ((g : ℝ) ^ 2 + 4) < (g : ℝ) ^ 2 + 2 := by
      have hsq_lhs : ((g : ℝ) * Real.sqrt ((g : ℝ) ^ 2 + 4)) ^ 2 =
          (g : ℝ) ^ 4 + 4 * (g : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hlt_sq : ((g : ℝ) * Real.sqrt ((g : ℝ) ^ 2 + 4)) ^ 2 < ((g : ℝ) ^ 2 + 2) ^ 2 := by
        rw [hsq_lhs]; linarith
      nlinarith [Real.sqrt_nonneg ((g : ℝ) ^ 2 + 4)]
    have hgα_lt : (g : ℝ) * charRootAlpha g 1 < (g : ℝ) ^ 2 + 1 := by
      rw [charRootAlpha_def]
      norm_num
      linarith
    have hG0_ge : (g : ℝ) ^ 2 + 2 ≤ (G 0 : ℝ) := by
      exact_mod_cast (by omega : g ^ 2 + 2 ≤ G 0)
    have hr_lt1 : rConst g 1 G < 1 := by
      rw [hr_form, div_lt_one hden_pos]
      linarith
    exact ⟨huniq, hp_eq, hr_lt1⟩

/-- Explicit boundary witness showing that for every `0 < g`, the fundamental sequence
`G = HSeq g 1` satisfies `InHClass g 1 G`, `G 0 = 1`, `g < G 1` (`G 1 = g + 1`), and
`HasUniqueExpansion g 1 G`, while `pConst g 1 G (vCountByLen g 1 G) = 1` and `rConst g 1 G = 1`
(rather than `r < 1`). -/
theorem thm_g_golden_r_lt_one_counterexample {g : ℕ} (hg : 0 < g) :
    let G := HSeq g 1
    InHClass g 1 G ∧
      G 0 = 1 ∧
      g < G 1 ∧
      HasUniqueExpansion g 1 G ∧
      pConst g 1 G (vCountByLen g 1 G) = 1 ∧
      rConst g 1 G = 1 ∧
      ∀ X : ℕ, rCard g 1 G X = X := by
  dsimp only
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hG : InHClass g 1 (HSeq g 1) := by
    rw [HSeq_def]
    exact (inHClass_recSeq_iff hg).mpr
      ⟨mem_nprmSet_iff.mpr ⟨by omega, by omega, Nat.coprime_one_left (g + 1)⟩, by omega⟩
  have h0 : HSeq g 1 0 = 1 := HSeq_zero g 1
  have h1 : HSeq g 1 1 = g + 1 := HSeq_one g 1
  have hm3 := (main_theorem_3 hg hG).2.1 h0 (by omega)
  have hr1 : rConst g 1 (HSeq g 1) = 1 := by
    rw [rConst_def, h0, h1]
    have hα : 0 < charRootAlpha g 1 := charRootAlpha_pos hh
    have hden : ((g + 1 : ℕ) : ℝ) * charRootAlpha g 1 + (1 : ℕ) * (1 : ℕ) ≠ 0 := by positivity
    push_cast at hden ⊢
    field_simp
  have hfund := isFundamentalSeq_def.mp (isFundamentalSeq_HSeq hg hh)
  have hall : ∀ m ≥ 1, m ∈ RSet g 1 (HSeq g 1) := by
    intro m hm
    obtain ⟨ε, hε, hev⟩ := hfund.surjOn (Set.mem_univ m)
    exact mem_rSet_iff.mpr ⟨hm, ε, hε, hev⟩
  exact ⟨hG, h0, by omega, hm3.1, hm3.2.1.trans hr1, hr1, rCard_eq_self_of_forall_mem hall⟩

end Papers.arxiv_2609_06795

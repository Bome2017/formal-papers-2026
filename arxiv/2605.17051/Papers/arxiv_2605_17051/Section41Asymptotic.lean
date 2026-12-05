module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Darya Melnyk, Maciej Pacut,
   Stefan Schmid, "Online Graph Embedding in Star Graphs", arXiv:2605.17051,
   https://arxiv.org/abs/2605.17051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.DataStructure.Online.Randomized
public import Papers.arxiv_2605_17051.RandomizedLower
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic `11/9` Lower Bound on the Section 4.1 Markov Distribution

This module completes the analysis of the Section 4.1 Pattern 1 / Pattern 2 Markov distribution
(`section41Dist`) of Julien Dallot, Darya Melnyk, Maciej Pacut, and Stefan Schmid,
*Online Graph Embedding in Star Graphs* (`arXiv:2605.17051`):

* For `n ≥ 9` and Pattern 1 probability `p = 2/3`, every pair after the first incurs conditional
  expected cost at least `11/3 - 2 / (n - 4)` for any online algorithm (deterministic, mixed
  `RandStrategy`, or behavioural `BehavioralStrategy`), while the offline schedule `OFF` pays at
  most `3` per pair.
* Consequently, for any competitive ratio `c < 11/9` and any finite additive constant `b < ∞`,
  once `n` is sufficiently large (`9 ≤ n` and `2 / (n - 4) < 11/3 - 3 * c.toReal`), no randomized
  online algorithm (`RandStrategy` or `BehavioralStrategy`) is `(c, b)`-competitive.
* Also collects concrete intended-domain non-vacuity witnesses (`main_theorems_nonvacuity_witness`)
  for all main theorems of the paper.

## Main results

* `Papers.arxiv_2605_17051.section41_asymptotic_lower_bound_behavioral`: asymptotic `(c, b)`
  lower bound on `section41Dist` for `BehavioralStrategy`.
* `Papers.arxiv_2605_17051.section41_asymptotic_lower_bound`: asymptotic `(c, b)` lower bound on
  `section41Dist` for `RandStrategy`.
* `Papers.arxiv_2605_17051.main_theorems_nonvacuity_witness`: concrete joint non-vacuity witness
  for Theorems 1–4 and the asymptotic Section 4.1 bound.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2605_17051

open Cslib.DataStructure.Online
open Cslib.Probability

section AsymptoticLowerBound

variable {X H : Type}

private theorem two_thirds_le_one : (2 / 3 : ℝ≥0∞) ≤ 1 := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem one_sub_two_thirds : (1 : ℝ≥0∞) - (2 / 3 : ℝ≥0∞) = (1 / 3 : ℝ≥0∞) := by
  have hadd : (1 / 3 : ℝ≥0∞) + (2 / 3 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hne : (2 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  exact ENNReal.sub_eq_of_eq_add hne hadd.symm

private theorem uniformDistinctTriple_symm [DecidableEq X] (U : Finset X) (hU : 3 ≤ U.card)
    (f : X × X × X → ℝ≥0∞) :
    (∑' t, uniformDistinctTriple U hU t * f t) =
      ∑' t, uniformDistinctTriple U hU t * f (t.2.1, t.1, t.2.2) := by
  let swap12 : X × X × X ≃ X × X × X :=
    { toFun := fun t ↦ (t.2.1, t.1, t.2.2)
      invFun := fun t ↦ (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.tsum_eq swap12]
  refine tsum_congr fun ⟨u, v, w⟩ ↦ ?_
  change uniformDistinctTriple U hU (v, u, w) * f (v, u, w) =
    uniformDistinctTriple U hU (u, v, w) * f (v, u, w)
  rw [uniformDistinctTriple_apply hU v u w, uniformDistinctTriple_apply hU u v w]
  have hiff : (v ∈ U ∧ u ∈ U ∧ w ∈ U ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w) ↔
      (u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
    tauto
  simp only [hiff]

/-- Single-pair conditional lower bound on `section41Step` with `p = 2/3` for any behavioural
strategy `B` from any memory `m` when `9 ≤ Fintype.card X`:
the expected cost of serving the next pair `(req₁, req₂)` is at least `11/3 - 2 / (n - 4)`. -/
private theorem section41Step_behavioral_pair_ge [Fintype X] [Finite H] [DecidableEq X]
    [DecidableEq H] (r : H) (hcard : 9 ≤ Fintype.card X)
    (B : BehavioralStrategy (starEmbeddingProblem (X := X) r))
    (st : Section41State X) (m : B.Mem) :
    ENNReal.ofReal (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4)) ≤
      ∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞) two_thirds_le_one st s *
        B.expectedCostFrom m [s.1, s.2.1] := by
  set U : Finset X := Finset.univ \ st.used
  have hU_card_eq : U.card = Fintype.card X - st.used.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hU5 : 5 ≤ U.card := by have := st.card_used_le; omega
  have hU3 : 3 ≤ U.card := by omega
  set x := (B.project m).symm r
  -- Lower bound each pair cost by `step1(m, req₁) + E_{m₁}[2 - 1_{c₁ ∈ req₂}]`
  have hpair_lb : ∀ (req₁ req₂ : Request X),
      (∑' m₁, B.step m req₁ m₁ *
          ((if x ∈ req₁ then (1 : ℝ≥0∞) else 2) +
            (if (B.project m₁).symm r ∈ req₂ then (1 : ℝ≥0∞) else 2))) ≤
        B.expectedCostFrom m [req₁, req₂] := by
    intro req₁ req₂
    rw [BehavioralStrategy.expectedCostFrom_cons]
    refine tsum_le_tsum fun m₁ ↦ ?_
    gcongr
    · exact_mod_cast stepCost_ge_of_start r (B.project m) (B.project m₁) req₁
    · rw [BehavioralStrategy.expectedCostFrom_cons_eq_add]
      refine le_trans ?_ le_self_add
      rw [BehavioralStrategy.stepExpectedCost]
      calc (if (B.project m₁).symm r ∈ req₂ then (1 : ℝ≥0∞) else 2)
          = ∑' m₂, B.step m₁ req₂ m₂ *
              (if (B.project m₁).symm r ∈ req₂ then (1 : ℝ≥0∞) else 2) := by
            rw [ENNReal.tsum_mul_right, (B.step m₁ req₂).tsum_coe, one_mul]
        _ ≤ ∑' m₂, B.step m₁ req₂ m₂ *
              ((starEmbeddingProblem (X := X) r).stepCost (B.project m₁) req₂ (B.project m₂) :
                ℝ≥0∞) := by
            refine tsum_le_tsum fun m₂ ↦ ?_
            gcongr
            exact_mod_cast stepCost_ge_of_start r (B.project m₁) (B.project m₂) req₂
  -- Expand `section41Step` over `uniformDistinctTriple U hU3` and `coinPMF (2/3)`
  let g : X × X × X → ℝ≥0∞ := fun t ↦
    if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ st.pivot ≠ t.2.2 then
      (2 / 3 : ℝ≥0∞) *
          (∑' m₁, B.step m (Request.mkPair ht.1) m₁ *
            ((if x ∈ Request.mkPair ht.1 then (1 : ℝ≥0∞) else 2) +
              (if (B.project m₁).symm r ∈ Request.mkPair ht.2.1 then (1 : ℝ≥0∞) else 2))) +
        (1 / 3 : ℝ≥0∞) *
          (∑' m₁, B.step m (Request.mkPair ht.1) m₁ *
            ((if x ∈ Request.mkPair ht.1 then (1 : ℝ≥0∞) else 2) +
              (if (B.project m₁).symm r ∈ Request.mkPair ht.2.2 then (1 : ℝ≥0∞) else 2)))
    else 0
  have hstep_ge_g :
      (∑' t, uniformDistinctTriple U hU3 t * g t) ≤
        ∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞) two_thirds_le_one st s *
          B.expectedCostFrom m [s.1, s.2.1] := by
    rw [section41Step_tsum]
    refine tsum_le_tsum fun t ↦ ?_
    by_cases ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ st.pivot ≠ t.2.2
    · gcongr
      dsimp only [g]
      rw [dite_eq_left ht, dite_eq_left ht, one_sub_two_thirds]
      simp only [mkNextPair_true_fst, mkNextPair_true_snd_fst, mkNextPair_false_fst,
        mkNextPair_false_snd_fst]
      exact add_le_add (mul_le_mul_of_nonneg_left (hpair_lb _ _) zero_le)
        (mul_le_mul_of_nonneg_left (hpair_lb _ _) zero_le)
    · dsimp only [g]
      rw [dite_eq_right ht, mul_zero]
      exact zero_le
  -- Symmetrize `(u, v)` via `uniformDistinctTriple_symm`: `2 * E[g] = E[g(u,v,w) + g(v,u,w)]`
  have h2g :
      2 * (∑' t, uniformDistinctTriple U hU3 t * g t) =
        ∑' t, uniformDistinctTriple U hU3 t * (g t + g (t.2.1, t.1, t.2.2)) := by
    rw [two_mul]
    nth_rw 2 [uniformDistinctTriple_symm U hU3 g]
    rw [← tsum_add]
    refine tsum_congr fun t ↦ ?_
    ring
  -- Bound `E_w[g(u,v,w) + g(v,u,w)]` for each fixed distinct pair `u, v ∈ U`
  have hpair_inner :
      ∀ (u : X) (hu : u ∈ U) (v : X) (hv : v ∈ U.erase u),
        (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)) ≤
          ∑' w, PMF.uniformOfFinset ((U.erase u).erase v) (by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
              omega) w *
            (g (u, v, w) + g (v, u, w)) := by
    intro u hu v hv
    set W := (U.erase u).erase v
    have hW_ne : W.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    have hW_card : 3 ≤ W.card := by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    obtain ⟨hvu, hvU⟩ := Finset.mem_erase.mp hv
    have huv : u ≠ v := hvu.symm
    have hreq_eq : Request.mkPair hvu = Request.mkPair huv := (Request.mkPair_comm huv).symm
    -- Pull `∑' m₁, B.step m (mkPair huv) m₁ * ...` outside the sum over `w ∈ W`
    have hexpand :
        (∑' w, PMF.uniformOfFinset W hW_ne w * (g (u, v, w) + g (v, u, w))) =
          ∑' m₁, B.step m (Request.mkPair huv) m₁ *
            (∑' w, PMF.uniformOfFinset W hW_ne w *
              if hw : w ∈ W then
                2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                  ((2 / 3 : ℝ≥0∞) *
                    ((if (B.project m₁).symm r = u ∨ (B.project m₁).symm r = w then 1 else 2) +
                     (if (B.project m₁).symm r = v ∨ (B.project m₁).symm r = w then 1 else 2)) +
                   (2 / 3 : ℝ≥0∞) *
                    (if (B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w
                      then 1 else 2))
              else 0) := by
      have hterm_w : ∀ w,
          PMF.uniformOfFinset W hW_ne w * (g (u, v, w) + g (v, u, w)) =
            ∑' m₁, B.step m (Request.mkPair huv) m₁ *
              (PMF.uniformOfFinset W hW_ne w *
                if hw : w ∈ W then
                  2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                    ((2 / 3 : ℝ≥0∞) *
                      ((if (B.project m₁).symm r = u ∨ (B.project m₁).symm r = w then 1 else 2) +
                       (if (B.project m₁).symm r = v ∨ (B.project m₁).symm r = w then 1 else 2)) +
                     (2 / 3 : ℝ≥0∞) *
                      (if (B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w
                        then 1 else 2))
                else 0) := by
        intro w
        by_cases hw : w ∈ W
        · obtain ⟨hvw, hw1⟩ := Finset.mem_erase.mp hw
          obtain ⟨huw, hwU⟩ := Finset.mem_erase.mp hw1
          have hpw : st.pivot ≠ w := fun heq ↦ (Finset.mem_sdiff.mp hwU).2 (heq ▸ st.pivot_mem)
          have hc1 : u ≠ v ∧ u ≠ w ∧ st.pivot ≠ w := ⟨huv, huw.symm, hpw⟩
          have hc2 : v ≠ u ∧ v ≠ w ∧ st.pivot ≠ w := ⟨hvu, hvw.symm, hpw⟩
          have hg1 : g (u, v, w) =
              (2 / 3 : ℝ≥0∞) *
                (∑' m₁, B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ Request.mkPair huv then (1 : ℝ≥0∞) else 2) +
                    (if (B.project m₁).symm r ∈ Request.mkPair huw.symm then 1 else 2))) +
              (1 / 3 : ℝ≥0∞) *
                (∑' m₁, B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ Request.mkPair huv then (1 : ℝ≥0∞) else 2) +
                    (if (B.project m₁).symm r ∈ Request.mkPair hpw then 1 else 2))) := by
            dsimp only [g]
            rw [dite_eq_left hc1]
          have hg2 : g (v, u, w) =
              (2 / 3 : ℝ≥0∞) *
                (∑' m₁, B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ Request.mkPair huv then (1 : ℝ≥0∞) else 2) +
                    (if (B.project m₁).symm r ∈ Request.mkPair hvw.symm then 1 else 2))) +
              (1 / 3 : ℝ≥0∞) *
                (∑' m₁, B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ Request.mkPair huv then (1 : ℝ≥0∞) else 2) +
                    (if (B.project m₁).symm r ∈ Request.mkPair hpw then 1 else 2))) := by
            dsimp only [g]
            rw [dite_eq_left hc2, hreq_eq]
          rw [hg1, hg2]
          simp only [hw, ↓reduceDIte]
          simp_rw [← ENNReal.tsum_mul_left]
          rw [← tsum_add, ← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun m₁ ↦ ?_
          have hx_iff : (x ∈ Request.mkPair huv) ↔ (x ∈ ({u, v} : Finset X)) := by
            simp [Request.mem_mkPair]
          have hmu : ((B.project m₁).symm r ∈ Request.mkPair huw.symm) ↔
              ((B.project m₁).symm r = u ∨ (B.project m₁).symm r = w) := Request.mem_mkPair _
          have hmv : ((B.project m₁).symm r ∈ Request.mkPair hvw.symm) ↔
              ((B.project m₁).symm r = v ∨ (B.project m₁).symm r = w) := Request.mem_mkPair _
          have hmp : ((B.project m₁).symm r ∈ Request.mkPair hpw) ↔
              ((B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w) := Request.mem_mkPair _
          simp only [hx_iff, hmu, hmv, hmp]
          have h23 : (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = 1 := by
            rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
            exact ENNReal.div_self (by norm_num) (by norm_num)
          have h13 : (1 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) := by
            rw [← ENNReal.add_div]; norm_num
          calc PMF.uniformOfFinset W hW_ne w *
              ((2 / 3 : ℝ≥0∞) * (B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                    if (B.project m₁).symm r = u ∨ (B.project m₁).symm r = w then 1 else 2)) +
                (1 / 3 : ℝ≥0∞) * (B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                    if (B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w
                      then 1 else 2)) +
                ((2 / 3 : ℝ≥0∞) * (B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                    if (B.project m₁).symm r = v ∨ (B.project m₁).symm r = w then 1 else 2)) +
                (1 / 3 : ℝ≥0∞) * (B.step m (Request.mkPair huv) m₁ *
                  ((if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                    if (B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w
                      then 1 else 2))))
              = B.step m (Request.mkPair huv) m₁ * (PMF.uniformOfFinset W hW_ne w *
                  ((((2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞)) + ((2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞))) *
                    (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                    ((2 / 3 : ℝ≥0∞) *
                      ((if (B.project m₁).symm r = u ∨ (B.project m₁).symm r = w then 1 else 2) +
                       (if (B.project m₁).symm r = v ∨ (B.project m₁).symm r = w then 1 else 2)) +
                     ((1 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞)) *
                      (if (B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w
                        then 1 else 2)))) := by ring
            _ = _ := by rw [h23, h13, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
        · rw [PMF.uniformOfFinset_apply, ite_eq_right hw, zero_mul]
          simp [hw]
      simp_rw [hterm_w]
      rw [tsum_comm]
      refine tsum_congr fun m₁ ↦ ?_
      rw [ENNReal.tsum_mul_left]
    rw [hexpand]
    -- Pointwise lower bound for every `m₁`: the `w`-expectation is at least `2*step1 + 10/3`
    have hm₁_ge : ∀ m₁ : B.Mem,
        (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)) ≤
          ∑' w, PMF.uniformOfFinset W hW_ne w *
            if hw : w ∈ W then
              2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                ((2 / 3 : ℝ≥0∞) *
                  ((if (B.project m₁).symm r = u ∨ (B.project m₁).symm r = w then 1 else 2) +
                   (if (B.project m₁).symm r = v ∨ (B.project m₁).symm r = w then 1 else 2)) +
                 (2 / 3 : ℝ≥0∞) *
                  (if (B.project m₁).symm r = st.pivot ∨ (B.project m₁).symm r = w
                    then 1 else 2))
            else 0 := by
      intro m₁
      set c₁ := (B.project m₁).symm r
      have hsec :
          (10 / 3 : ℝ≥0∞) ≤
            ∑' w, PMF.uniformOfFinset W hW_ne w *
              if hw : w ∈ W then
                (2 / 3 : ℝ≥0∞) *
                  ((if c₁ = u ∨ c₁ = w then 1 else 2) + (if c₁ = v ∨ c₁ = w then 1 else 2)) +
                (2 / 3 : ℝ≥0∞) * (if c₁ = st.pivot ∨ c₁ = w then 1 else 2)
              else 0 := by
        rw [tsum_eq_sum (s := W) (fun w hw ↦ by simp [hw])]
        have hterm : ∀ w ∈ W,
            PMF.uniformOfFinset W hW_ne w *
              (if hw : w ∈ W then
                (2 / 3 : ℝ≥0∞) *
                  ((if c₁ = u ∨ c₁ = w then 1 else 2) + (if c₁ = v ∨ c₁ = w then 1 else 2)) +
                (2 / 3 : ℝ≥0∞) * (if c₁ = st.pivot ∨ c₁ = w then 1 else 2)
              else 0) =
            (W.card : ℝ≥0∞)⁻¹ * (2 / 3 : ℝ≥0∞) *
              ((if c₁ = u ∨ c₁ = w then (1 : ℝ≥0∞) else 2) +
                (if c₁ = v ∨ c₁ = w then (1 : ℝ≥0∞) else 2) +
                (if c₁ = st.pivot ∨ c₁ = w then (1 : ℝ≥0∞) else 2)) := by
          intro w hw
          rw [PMF.uniformOfFinset_apply, ite_eq_left hw, dite_eq_left hw]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hsum5 : ((5 * W.card : ℕ) : ℝ≥0∞) ≤
            ∑ w ∈ W,
              ((if c₁ = u ∨ c₁ = w then (1 : ℝ≥0∞) else 2) +
                (if c₁ = v ∨ c₁ = w then (1 : ℝ≥0∞) else 2) +
                (if c₁ = st.pivot ∨ c₁ = w then (1 : ℝ≥0∞) else 2)) := by
          have hnat : 5 * W.card ≤
              ∑ w ∈ W,
                ((if c₁ = u ∨ c₁ = w then 1 else 2) +
                  (if c₁ = v ∨ c₁ = w then 1 else 2) +
                  (if c₁ = st.pivot ∨ c₁ = w then 1 else 2)) := by
            by_cases hcW : c₁ ∈ W
            · have hcu : c₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hcW).2).1
              have hcv : c₁ ≠ v := (Finset.mem_erase.mp hcW).1
              have hcp : c₁ ≠ st.pivot := by
                intro heq
                have hcU : c₁ ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hcW).2).2
                exact (Finset.mem_sdiff.mp hcU).2 (heq ▸ st.pivot_mem)
              rw [← Finset.add_sum_erase _ _ hcW]
              have hrest : ∑ w ∈ W.erase c₁,
                  ((if c₁ = u ∨ c₁ = w then 1 else 2) +
                    (if c₁ = v ∨ c₁ = w then 1 else 2) +
                    (if c₁ = st.pivot ∨ c₁ = w then 1 else 2)) = 6 * (W.card - 1) := by
                have h6 : ∀ w ∈ W.erase c₁,
                    (if c₁ = u ∨ c₁ = w then 1 else 2) +
                      (if c₁ = v ∨ c₁ = w then 1 else 2) +
                      (if c₁ = st.pivot ∨ c₁ = w then 1 else 2) = 6 := by
                  intro w hw
                  have hcw : c₁ ≠ w := (Finset.mem_erase.mp hw).1.symm
                  simp [hcu, hcv, hcp, hcw]
                rw [Finset.sum_congr rfl h6, Finset.sum_const, Finset.card_erase_of_mem hcW]
                simp [mul_comm]
              rw [hrest]
              have h1 : (if c₁ = u ∨ c₁ = c₁ then 1 else 2) +
                  (if c₁ = v ∨ c₁ = c₁ then 1 else 2) +
                  (if c₁ = st.pivot ∨ c₁ = c₁ then 1 else 2) = 3 := by simp
              rw [h1]
              omega
            · have hup : u ≠ st.pivot := fun heq ↦ (Finset.mem_sdiff.mp hu).2 (heq ▸ st.pivot_mem)
              have hvp : v ≠ st.pivot := fun heq ↦ (Finset.mem_sdiff.mp hvU).2 (heq ▸ st.pivot_mem)
              have hge5 : ∀ w ∈ W,
                  5 ≤ (if c₁ = u ∨ c₁ = w then 1 else 2) +
                    (if c₁ = v ∨ c₁ = w then 1 else 2) +
                    (if c₁ = st.pivot ∨ c₁ = w then 1 else 2) := by
                intro w hw
                have hcw : c₁ ≠ w := fun heq ↦ hcW (heq ▸ hw)
                by_cases hcu : c₁ = u
                · subst hcu; simp [huv, hup, hcw]
                · by_cases hcv : c₁ = v
                  · subst hcv; simp [hvu, hvp, hcw]
                  · simp [hcu, hcv, hcw]; split_ifs <;> omega
              calc 5 * W.card = ∑ _w ∈ W, 5 := by simp [mul_comm]
                _ ≤ _ := Finset.sum_le_sum hge5
          exact_mod_cast hnat
        calc (10 / 3 : ℝ≥0∞)
            = (W.card : ℝ≥0∞)⁻¹ * (2 / 3 : ℝ≥0∞) * ((5 * W.card : ℕ) : ℝ≥0∞) := by
              rw [Nat.cast_mul, Nat.cast_ofNat]
              have hW_ne0 : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hW_top : (W.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
              calc (10 / 3 : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) * 5 := by
                    rw [← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_ofNat 3,
                      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 5,
                      ← ENNReal.ofReal_div_of_pos (by norm_num),
                      ← ENNReal.ofReal_div_of_pos (by norm_num),
                      ← ENNReal.ofReal_mul (by norm_num)]
                    congr 1; norm_num
                _ = ((W.card : ℝ≥0∞)⁻¹ * (W.card : ℝ≥0∞)) * ((2 / 3 : ℝ≥0∞) * 5) := by
                    rw [ENNReal.inv_mul_cancel hW_ne0 hW_top, one_mul]
                _ = (W.card : ℝ≥0∞)⁻¹ * (2 / 3 : ℝ≥0∞) * (5 * (W.card : ℝ≥0∞)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum5 zero_le
      have hsplit :
          (∑' w, PMF.uniformOfFinset W hW_ne w *
            if hw : w ∈ W then
              2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
                ((2 / 3 : ℝ≥0∞) *
                  ((if c₁ = u ∨ c₁ = w then 1 else 2) + (if c₁ = v ∨ c₁ = w then 1 else 2)) +
                 (2 / 3 : ℝ≥0∞) * (if c₁ = st.pivot ∨ c₁ = w then 1 else 2))
            else 0) =
          2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) +
            ∑' w, PMF.uniformOfFinset W hW_ne w *
              if hw : w ∈ W then
                (2 / 3 : ℝ≥0∞) *
                  ((if c₁ = u ∨ c₁ = w then 1 else 2) + (if c₁ = v ∨ c₁ = w then 1 else 2)) +
                (2 / 3 : ℝ≥0∞) * (if c₁ = st.pivot ∨ c₁ = w then 1 else 2)
              else 0 := by
        have h1 :
            2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) =
              ∑' w, PMF.uniformOfFinset W hW_ne w *
                (if hw : w ∈ W then 2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2)
                  else 0) := by
          have hcongr : ∀ w,
              PMF.uniformOfFinset W hW_ne w *
                (if hw : w ∈ W then 2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2)
                  else 0) =
              PMF.uniformOfFinset W hW_ne w *
                (2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2)) := by
            intro w
            by_cases hw : w ∈ W
            · simp only [hw, ↓reduceDIte]
            · rw [PMF.uniformOfFinset_apply, ite_eq_right hw, zero_mul, zero_mul]
          simp_rw [hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        nth_rw 2 [h1]
        rw [← tsum_add]
        refine tsum_congr fun w ↦ ?_
        by_cases hw : w ∈ W
        · simp only [hw, ↓reduceDIte, mul_add]
        · simp only [hw, ↓reduceDIte, mul_zero, add_zero]
      rw [hsplit]
      have hconst :
          (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)) =
            2 * (if x ∈ ({u, v} : Finset X) then (1 : ℝ≥0∞) else 2) + (10 / 3 : ℝ≥0∞) := by
        by_cases hx : x ∈ ({u, v} : Finset X)
        · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
          rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_ofNat 3,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num),
            ← ENNReal.ofReal_div_of_pos (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          congr 1; norm_num
        · rw [ite_eq_right hx, ite_eq_right hx]
          rw [← ENNReal.ofReal_ofNat 22, ← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_ofNat 3,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num),
            ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          congr 1; norm_num
      rw [hconst]
      exact add_le_add_right hsec _
    calc (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞))
        = ∑' m₁, B.step m (Request.mkPair huv) m₁ *
            (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_right, (B.step m (Request.mkPair huv)).tsum_coe, one_mul]
      _ ≤ _ := tsum_le_tsum fun m₁ ↦ mul_le_mul_of_nonneg_left (hm₁_ge m₁) zero_le
  -- Integrate `hpair_inner` over `(u, v)` to bound `2 * E[g]`
  have h2g_ge :
      ENNReal.ofReal (22 / 3 - 4 / (U.card : ℝ)) ≤
        ∑' t, uniformDistinctTriple U hU3 t * (g t + g (t.2.1, t.1, t.2.2)) := by
    rw [uniformDistinctTriple_tsum U hU3]
    have hge_uv :
        (∑' u, PMF.uniformOfFinset U (Finset.card_pos.mp (by omega)) u *
            if hu : u ∈ U then
              ∑' v, PMF.uniformOfFinset (U.erase u) (by
                  rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
                if hv : v ∈ U.erase u then
                  (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞))
                else 0
            else 0) ≤
          ∑' u, PMF.uniformOfFinset U (Finset.card_pos.mp (by omega)) u *
            if hu : u ∈ U then
              ∑' v, PMF.uniformOfFinset (U.erase u) (by
                  rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
                if hv : v ∈ U.erase u then
                  ∑' w, PMF.uniformOfFinset ((U.erase u).erase v) (by
                      rw [← Finset.card_pos, Finset.card_erase_of_mem hv,
                        Finset.card_erase_of_mem hu]; omega) w *
                    (g (u, v, w) + g (v, u, w))
                else 0
            else 0 := by
      refine tsum_le_tsum fun u ↦ ?_
      by_cases hu : u ∈ U
      · simp only [hu, ↓reduceDIte]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine tsum_le_tsum fun v ↦ ?_
        by_cases hv : v ∈ U.erase u
        · simp only [hv, ↓reduceDIte]
          exact mul_le_mul_of_nonneg_left (hpair_inner u hu v hv) zero_le
        · simp only [hv, ↓reduceDIte, mul_zero, le_rfl]
      · simp only [hu, ↓reduceDIte, mul_zero, le_rfl]
    refine le_trans ?_ hge_uv
    rw [tsum_eq_sum (s := U) (fun u hu ↦ by simp [hu])]
    have hinner_u : ∀ (u : X) (hu : u ∈ U),
        (∑' v, PMF.uniformOfFinset (U.erase u) (by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
          if hv : v ∈ U.erase u then
            (if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞))
          else 0) =
        if x = u then (16 / 3 : ℝ≥0∞)
        else if x ∈ U then
          ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ((16 / 3 : ℝ≥0∞) + ((U.card - 2 : ℕ) : ℝ≥0∞) * (22 / 3 : ℝ≥0∞))
        else (22 / 3 : ℝ≥0∞) := by
      intro u hu
      rw [tsum_eq_sum (s := U.erase u) (fun v hv ↦ by simp [hv])]
      by_cases hxu : x = u
      · subst hxu
        have h1 : ∀ v ∈ U.erase x,
            PMF.uniformOfFinset (U.erase x) (by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
              (if hv : v ∈ U.erase x then
                if x ∈ ({x, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)
              else 0) =
            ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ * (16 / 3 : ℝ≥0∞) := by
          intro v hv
          rw [PMF.uniformOfFinset_apply, ite_eq_left hv, dite_eq_left hv,
            Finset.card_erase_of_mem hu]
          simp
        rw [ite_eq_left rfl, Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem hu, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
          one_mul]
      · rw [ite_eq_right hxu]
        by_cases hxU : x ∈ U
        · rw [ite_eq_left hxU]
          have hx_er : x ∈ U.erase u := Finset.mem_erase.mpr ⟨hxu, hxU⟩
          rw [← Finset.add_sum_erase _ _ hx_er]
          have hterm_x :
              PMF.uniformOfFinset (U.erase u) (by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) x *
                (if hv : x ∈ U.erase u then
                  if x ∈ ({u, x} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)
                else 0) = ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ * (16 / 3 : ℝ≥0∞) := by
            rw [PMF.uniformOfFinset_apply, ite_eq_left hx_er, dite_eq_left hx_er,
              Finset.card_erase_of_mem hu]
            simp
          have hterm_rest : ∀ v ∈ (U.erase u).erase x,
              PMF.uniformOfFinset (U.erase u) (by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
                (if hv : v ∈ U.erase u then
                  if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)
                else 0) = ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ * (22 / 3 : ℝ≥0∞) := by
            intro v hv
            have hv_er : v ∈ U.erase u := (Finset.mem_erase.mp hv).2
            have hxv : x ≠ v := (Finset.mem_erase.mp hv).1.symm
            rw [PMF.uniformOfFinset_apply, ite_eq_left hv_er, dite_eq_left hv_er,
              Finset.card_erase_of_mem hu]
            simp [hxu, hxv]
          rw [hterm_x, Finset.sum_congr rfl hterm_rest, Finset.sum_const,
            Finset.card_erase_of_mem hx_er, Finset.card_erase_of_mem hu, nsmul_eq_mul,
            show U.card - 1 - 1 = U.card - 2 by omega]
          ring
        · rw [ite_eq_right hxU]
          have hterm_all : ∀ v ∈ U.erase u,
              PMF.uniformOfFinset (U.erase u) (by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
                (if hv : v ∈ U.erase u then
                  if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)
                else 0) = ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ * (22 / 3 : ℝ≥0∞) := by
            intro v hv
            have hvU : v ∈ U := (Finset.mem_erase.mp hv).2
            have hxv : x ≠ v := fun heq ↦ hxU (heq ▸ hvU)
            rw [PMF.uniformOfFinset_apply, ite_eq_left hv, dite_eq_left hv,
              Finset.card_erase_of_mem hu]
            simp [hxu, hxv]
          rw [Finset.sum_congr rfl hterm_all, Finset.sum_const, Finset.card_erase_of_mem hu,
            nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
            one_mul]
    have hterm_u : ∀ u ∈ U,
        PMF.uniformOfFinset U (Finset.card_pos.mp (by omega)) u *
          (if hu : u ∈ U then
            ∑' v, PMF.uniformOfFinset (U.erase u) (by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega) v *
              if hv : v ∈ U.erase u then
                if x ∈ ({u, v} : Finset X) then (16 / 3 : ℝ≥0∞) else (22 / 3 : ℝ≥0∞)
              else 0
          else 0) =
        (U.card : ℝ≥0∞)⁻¹ *
          (if x = u then (16 / 3 : ℝ≥0∞)
            else if x ∈ U then
              ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ((16 / 3 : ℝ≥0∞) + ((U.card - 2 : ℕ) : ℝ≥0∞) * (22 / 3 : ℝ≥0∞))
            else (22 / 3 : ℝ≥0∞)) := by
      intro u hu
      rw [PMF.uniformOfFinset_apply, ite_eq_left hu, dite_eq_left hu, hinner_u u hu]
    rw [Finset.sum_congr rfl hterm_u, ← Finset.mul_sum]
    by_cases hxU : x ∈ U
    · rw [← Finset.add_sum_erase _ _ hxU, ite_eq_left rfl]
      have hrest : ∀ u ∈ U.erase x,
          (if x = u then (16 / 3 : ℝ≥0∞)
            else if x ∈ U then
              ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ((16 / 3 : ℝ≥0∞) + ((U.card - 2 : ℕ) : ℝ≥0∞) * (22 / 3 : ℝ≥0∞))
            else (22 / 3 : ℝ≥0∞)) =
          ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ((16 / 3 : ℝ≥0∞) + ((U.card - 2 : ℕ) : ℝ≥0∞) * (22 / 3 : ℝ≥0∞)) := by
        intro u hu
        rw [ite_eq_right (Finset.mem_erase.mp hu).1.symm, ite_eq_left hxU]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hxU,
        nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
        one_mul]
      have hrhs_ne : (U.card : ℝ≥0∞)⁻¹ *
          ((16 / 3 : ℝ≥0∞) + ((16 / 3 : ℝ≥0∞) + ((U.card - 2 : ℕ) : ℝ≥0∞) * (22 / 3 : ℝ≥0∞))) ≠
            ∞ := by
        refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))) ?_
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
          ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.div_ne_top (by norm_num) (by norm_num))⟩⟩
      rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hrhs_ne]
      have hpos_lhs : 0 ≤ (22 / 3 : ℝ) - 4 / (U.card : ℝ) := by
        have hU_r : (5 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU5
        have : (4 : ℝ) / (U.card : ℝ) ≤ 4 / 5 := by gcongr
        linarith
      rw [ENNReal.toReal_ofReal hpos_lhs, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast,
        ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.div_ne_top (by norm_num) (by norm_num))⟩),
        ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.div_ne_top (by norm_num) (by norm_num))),
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_div]
      have hsub2 : ((U.card - 2 : ℕ) : ℝ) = (U.card : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub2]
      have hU_ne0 : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      norm_num
      field_simp [hU_ne0]
      linarith
    · have hall : ∀ u ∈ U,
          (if x = u then (16 / 3 : ℝ≥0∞)
            else if x ∈ U then
              ((U.card - 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ((16 / 3 : ℝ≥0∞) + ((U.card - 2 : ℕ) : ℝ≥0∞) * (22 / 3 : ℝ≥0∞))
            else (22 / 3 : ℝ≥0∞)) = (22 / 3 : ℝ≥0∞) := by
        intro u hu
        have hne : x ≠ u := fun heq ↦ hxU (heq ▸ hu)
        rw [ite_eq_right hne, ite_eq_right hxU]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
        one_mul]
      have hle22 : (22 / 3 : ℝ) - 4 / (U.card : ℝ) ≤ 22 / 3 := by
        have : (0 : ℝ) ≤ 4 / (U.card : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
        linarith
      calc ENNReal.ofReal (22 / 3 - 4 / (U.card : ℝ))
          ≤ ENNReal.ofReal (22 / 3) := ENNReal.ofReal_le_ofReal hle22
        _ = (22 / 3 : ℝ≥0∞) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  -- Conclude `ofReal (11/3 - 2/(n - 4)) ≤ E[g] ≤ E[pair cost]`
  have hmono : (11 / 3 : ℝ) - 2 / ((Fintype.card X : ℝ) - 4) ≤ 11 / 3 - 2 / (U.card : ℝ) := by
    have hU_ge : ((Fintype.card X : ℝ) - 4) ≤ (U.card : ℝ) := by
      have h1 : Fintype.card X - 4 ≤ U.card := by have := st.card_used_le; omega
      have h2 : ((Fintype.card X - 4 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at h2
    have hpos : (0 : ℝ) < (Fintype.card X : ℝ) - 4 := by
      have : (9 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcard
      linarith
    have hdiv : 2 / (U.card : ℝ) ≤ 2 / ((Fintype.card X : ℝ) - 4) := by gcongr
    linarith
  have h2_bound :
      (2 : ℝ≥0∞) * ENNReal.ofReal (11 / 3 - 2 / (U.card : ℝ)) ≤
        (2 : ℝ≥0∞) * (∑' t, uniformDistinctTriple U hU3 t * g t) := by
    rw [h2g]
    refine le_trans ?_ h2g_ge
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have heq2 : (2 : ℝ) * (11 / 3 - 2 / (U.card : ℝ)) = 22 / 3 - 4 / (U.card : ℝ) := by ring
    exact heq2.le
  have hg_bound :
      ENNReal.ofReal (11 / 3 - 2 / (U.card : ℝ)) ≤ ∑' t, uniformDistinctTriple U hU3 t * g t := by
    by_contra hlt
    push Not at hlt
    have hmul := ENNReal.mul_lt_mul_right (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hlt
    exact (lt_of_le_of_lt h2_bound hmul).false
  exact le_trans (ENNReal.ofReal_le_ofReal hmono) (le_trans hg_bound hstep_ge_g)

/-- Multi-pair expected cost lower bound for any `BehavioralStrategy` under `section41Dist` with
`p = 2/3` and `n ≥ 9`: on `T + 1` pairs, expected cost is at least `T * (11/3 - 2 / (n - 4))`. -/
private theorem section41Dist_behavioral_cost_ge [Fintype X] [Finite H] [DecidableEq X]
    [DecidableEq H] (r : H) (φ₀ : X ≃ H) (hcard : 9 ≤ Fintype.card X)
    (B : BehavioralStrategy (starEmbeddingProblem (X := X) r)) (T : ℕ) :
    (T : ℝ≥0∞) * ENNReal.ofReal (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4)) ≤
      ∑' reqs, section41Dist (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞) two_thirds_le_one T
          reqs * B.expectedCost φ₀ reqs := by
  set δ : ℝ≥0∞ := ENNReal.ofReal (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4))
  rw [section41Dist_eq_map_fst, Cslib.Probability.PMF.tsum_map_mul]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [section41TraceDist_succ, Cslib.Probability.PMF.tsum_bind_mul]
    have hstep_split : ∀ z : List (Request X) × Section41State X,
        (∑' z', ((section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
            two_thirds_le_one z.2).map fun step ↦
            (z.1 ++ [step.1, step.2.1], step.2.2)) z' * B.expectedCost φ₀ z'.1) =
          B.expectedCost φ₀ z.1 +
            ∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
              two_thirds_le_one z.2 s *
              B.expectedCostDist (B.runMemDist (PMF.pure (B.init φ₀)) z.1) [s.1, s.2.1] := by
      intro z
      rw [Cslib.Probability.PMF.tsum_map_mul]
      have hterm : ∀ s : Request X × Request X × Section41State X,
          section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞) two_thirds_le_one z.2 s *
              B.expectedCost φ₀ (z.1 ++ [s.1, s.2.1]) =
            section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞) two_thirds_le_one z.2 s *
                B.expectedCost φ₀ z.1 +
              section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞) two_thirds_le_one z.2 s *
                B.expectedCostDist (B.runMemDist (PMF.pure (B.init φ₀)) z.1) [s.1, s.2.1] := by
        intro s
        have happ : B.expectedCost φ₀ (z.1 ++ [s.1, s.2.1]) =
            B.expectedCost φ₀ z.1 +
              B.expectedCostDist (B.runMemDist (PMF.pure (B.init φ₀)) z.1) [s.1, s.2.1] := by
          have h1 : B.expectedCost φ₀ (z.1 ++ [s.1, s.2.1]) =
              B.expectedCostDist (PMF.pure (B.init φ₀)) (z.1 ++ [s.1, s.2.1]) := by
            rw [BehavioralStrategy.expectedCostDist_pure]; rfl
          have h2 : B.expectedCost φ₀ z.1 = B.expectedCostDist (PMF.pure (B.init φ₀)) z.1 := by
            rw [BehavioralStrategy.expectedCostDist_pure]; rfl
          rw [h1, h2, BehavioralStrategy.expectedCostDist_append]
        rw [happ, mul_add]
      simp_rw [hterm]
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hstep_split, mul_add]
    rw [tsum_add]
    have hδ_pair : ∀ z : List (Request X) × Section41State X,
        δ ≤ ∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
          two_thirds_le_one z.2 s *
          B.expectedCostDist (B.runMemDist (PMF.pure (B.init φ₀)) z.1) [s.1, s.2.1] := by
      intro z
      set μ := B.runMemDist (PMF.pure (B.init φ₀)) z.1
      calc δ = ∑' m, μ m * δ := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        _ ≤ ∑' m, μ m *
              (∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
                two_thirds_le_one z.2 s * B.expectedCostFrom m [s.1, s.2.1]) :=
            tsum_le_tsum fun m ↦
              mul_le_mul_of_nonneg_left (section41Step_behavioral_pair_ge r hcard B z.2 m) zero_le
        _ = ∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
              two_thirds_le_one z.2 s * B.expectedCostDist μ [s.1, s.2.1] := by
            simp_rw [← ENNReal.tsum_mul_left]
            rw [tsum_comm]
            refine tsum_congr fun s ↦ ?_
            rw [BehavioralStrategy.expectedCostDist, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun m ↦ by ring
    have htail :
        δ ≤ ∑' z, section41TraceDist (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
            two_thirds_le_one T z *
          ∑' s, section41Step (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
            two_thirds_le_one z.2 s *
            B.expectedCostDist (B.runMemDist (PMF.pure (B.init φ₀)) z.1) [s.1, s.2.1] := by
      calc δ = ∑' z, section41TraceDist (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
              two_thirds_le_one T z * δ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := tsum_le_tsum fun z ↦ mul_le_mul_of_nonneg_left (hδ_pair z) zero_le
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih htail

/-- Asymptotic `(c, b)` lower bound for `BehavioralStrategy` on the Section 4.1 Markov
distribution: for any competitive ratio `c < 11/9` and any finite additive constant `b < ∞`,
whenever the host star size `n = Nat.card H` satisfies `9 ≤ n` and
`2 / (n - 4) < 11/3 - 3 * c.toReal`, no behavioural randomized online algorithm is
`(c, b)`-competitive. -/
theorem section41_asymptotic_lower_bound_behavioral [Finite X] [Finite H] [DecidableEq H] (r : H)
    (hne : Nonempty (X ≃ H)) (hcard : 9 ≤ Nat.card H)
    (B : BehavioralStrategy (starEmbeddingProblem (X := X) r))
    {c b : ℝ≥0∞} (hc : c < 11 / 9) (hb : b ≠ ∞)
    (hn : (2 : ℝ) / ((Nat.card H : ℝ) - 4) < 11 / 3 - 3 * c.toReal) :
    ¬ B.IsCompetitive c b := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype H := Fintype.ofFinite H
  intro hcomp
  obtain ⟨φ₀⟩ := hne
  have hcardX_eq : Fintype.card X = Nat.card H := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr φ₀]
  have hcardX : 9 ≤ Fintype.card X := by omega
  set gap : ℝ := (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4)) - 3 * c.toReal
  have hgap : (0 : ℝ) < gap := by simp only [gap, hcardX_eq]; linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((3 * c.toReal + b.toReal) / gap)
  set ν := section41Dist (X := X) (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
    two_thirds_le_one T
  have hlow := section41Dist_behavioral_cost_ge r φ₀ hcardX B T
  have hhigh :
      (∑' reqs, ν reqs * B.expectedCost φ₀ reqs) ≤ c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b := by
    calc ∑' reqs, ν reqs * B.expectedCost φ₀ reqs
        ≤ ∑' reqs, ν reqs * (c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b) := by
          refine tsum_le_tsum fun reqs ↦ ?_
          by_cases hmem : reqs ∈ ν.support
          · gcongr
            obtain ⟨offStates, hv, hoff⟩ :=
              (section41Dist_support_opt r φ₀ (by omega) (2 / 3 : ℝ≥0∞)
                two_thirds_le_one T hmem).2
            calc B.expectedCost φ₀ reqs
                ≤ c * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞) +
                    b := hcomp φ₀ trivial reqs offStates hv
              _ ≤ c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b := by gcongr
          · rw [(PMF.apply_eq_zero_iff ν reqs).mpr hmem, zero_mul, zero_mul]
      _ = c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b := by
          rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
  have hle_enn :
      (T : ℝ≥0∞) * ENNReal.ofReal (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4)) ≤
        c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b :=
    le_trans hlow hhigh
  have hc_ne : c ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hc le_top)
  have hlhs_ne :
      (T : ℝ≥0∞) * ENNReal.ofReal (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hrhs_ne : c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc_ne (ENNReal.natCast_ne_top _), hb⟩
  have hgap_def : gap = 11 / 3 - 2 / ((Fintype.card X : ℝ) - 4) - 3 * c.toReal := rfl
  have hnn_lhs : 0 ≤ 11 / 3 - 2 / ((Fintype.card X : ℝ) - 4) := by
    have : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    linarith [hgap, hgap_def]
  rw [← ENNReal.toReal_le_toReal hlhs_ne hrhs_ne, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnn_lhs,
    ENNReal.toReal_add (ENNReal.mul_ne_top hc_ne (ENNReal.natCast_ne_top _)) hb,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_enn
  have hT_mul : 3 * c.toReal + b.toReal < (T : ℝ) * gap := by
    rwa [div_lt_iff₀ hgap] at hT
  have hcast : ((3 * (T + 1) : ℕ) : ℝ) = 3 * ((T : ℝ) + 1) := by push_cast; ring
  rw [hcast] at hle_enn
  rw [hgap_def] at hT_mul
  linarith

/-- Asymptotic `(c, b)` lower bound for `RandStrategy` on the Section 4.1 Markov distribution,
proved via Yao's principle (`RandStrategy.exists_le_mul_expectedCost`). -/
theorem section41_asymptotic_lower_bound [Finite X] [Finite H] [DecidableEq H] (r : H)
    (hne : Nonempty (X ≃ H)) (hcard : 9 ≤ Nat.card H)
    (μ : RandStrategy (starEmbeddingProblem (X := X) r))
    {c b : ℝ≥0∞} (hc : c < 11 / 9) (hb : b ≠ ∞)
    (hn : (2 : ℝ) / ((Nat.card H : ℝ) - 4) < 11 / 3 - 3 * c.toReal) :
    ¬ μ.IsCompetitive c b := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype H := Fintype.ofFinite H
  intro hcomp
  obtain ⟨φ₀⟩ := hne
  have hcardX_eq : Fintype.card X = Nat.card H := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr φ₀]
  have hcardX : 9 ≤ Fintype.card X := by omega
  set gap : ℝ := (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4)) - 3 * c.toReal
  have hgap : (0 : ℝ) < gap := by simp only [gap, hcardX_eq]; linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((3 * c.toReal + b.toReal) / gap)
  set ν := section41Dist (X := X) (by omega : 7 ≤ Fintype.card X) (2 / 3 : ℝ≥0∞)
    two_thirds_le_one T
  set gVal : ℝ≥0∞ := (T : ℝ≥0∞) * ENNReal.ofReal (11 / 3 - 2 / ((Fintype.card X : ℝ) - 4))
  have hg_ne : (∑' reqs, ν reqs * gVal) ≠ ∞ := by
    rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hyao : ∀ A : DetStrategy (starEmbeddingProblem (X := X) r),
      (∑' reqs, ν reqs * gVal) ≤ 1 * ∑' reqs, ν reqs * (A.cost φ₀ reqs : ℝ≥0∞) := by
    intro A
    rw [one_mul, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    have hB := section41Dist_behavioral_cost_ge r φ₀ hcardX (BehavioralStrategy.ofDetStrategy A) T
    have heq : ∀ reqs,
        (BehavioralStrategy.ofDetStrategy A).expectedCost φ₀ reqs = (A.cost φ₀ reqs : ℝ≥0∞) :=
      fun reqs ↦ BehavioralStrategy.expectedCost_ofDetStrategy A trivial reqs
    simpa [heq] using hB
  obtain ⟨reqs, hmem, hge⟩ :=
    RandStrategy.exists_le_mul_expectedCost ν φ₀ id (fun _ ↦ gVal) 1 hg_ne hyao μ
  rw [one_mul] at hge
  obtain ⟨offStates, hv, hoff⟩ :=
    (section41Dist_support_opt r φ₀ (by omega) (2 / 3 : ℝ≥0∞) two_thirds_le_one T hmem).2
  have hle_enn : gVal ≤ c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b := by
    calc gVal ≤ μ.expectedCost φ₀ reqs := hge
      _ ≤ c * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞) + b :=
        hcomp φ₀ trivial reqs offStates hv
      _ ≤ c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b := by gcongr
  have hc_ne : c ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hc le_top)
  have hlhs_ne : gVal ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hrhs_ne : c * ((3 * (T + 1) : ℕ) : ℝ≥0∞) + b ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc_ne (ENNReal.natCast_ne_top _), hb⟩
  have hgap_def : gap = 11 / 3 - 2 / ((Fintype.card X : ℝ) - 4) - 3 * c.toReal := rfl
  have hnn_lhs : 0 ≤ 11 / 3 - 2 / ((Fintype.card X : ℝ) - 4) := by
    have : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    linarith [hgap, hgap_def]
  rw [← ENNReal.toReal_le_toReal hlhs_ne hrhs_ne, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnn_lhs,
    ENNReal.toReal_add (ENNReal.mul_ne_top hc_ne (ENNReal.natCast_ne_top _)) hb,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_enn
  have hT_mul : 3 * c.toReal + b.toReal < (T : ℝ) * gap := by
    rwa [div_lt_iff₀ hgap] at hT
  have hcast : ((3 * (T + 1) : ℕ) : ℝ) = 3 * ((T : ℝ) + 1) := by push_cast; ring
  rw [hcast] at hle_enn
  rw [hgap_def] at hT_mul
  linarith

end AsymptoticLowerBound

/-! ### Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for the deterministic theorems (Theorems 1–2) on the
3-node star `Fin 3`, for the randomized theorems (Theorems 3–4) on `Fin 10`, and for the
asymptotic Section 4.1 bound on `Fin 20` with `c = 1` and `b = 5`. -/
theorem main_theorems_nonvacuity_witness :
    (∀ A : DetStrategy (starEmbeddingProblem (X := Fin 3) (0 : Fin 3)),
        ∀ (b : ℕ), ¬ A.IsCompetitive 1 b) ∧
      ((BehavioralStrategy.ofDetStrategy
          (deterministicPivotTracking (X := Fin 3) (0 : Fin 3))).IsCompetitive (3 / 2) 0) ∧
      ((randomizedPivotTracking (X := Fin 10) (0 : Fin 10)).IsCompetitive (11 / 9) 0) ∧
      (∀ μ : RandStrategy (starEmbeddingProblem (X := Fin 10) (0 : Fin 10)),
        ¬ μ.IsCompetitive 1 0) ∧
      (∀ B : BehavioralStrategy (starEmbeddingProblem (X := Fin 10) (0 : Fin 10)),
        ¬ B.IsCompetitive 1 0) ∧
      (∀ B : BehavioralStrategy (starEmbeddingProblem (X := Fin 20) (0 : Fin 20)),
        ¬ B.IsCompetitive 1 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A b hcomp
    have h1lt : (1 : ℝ≥0∞) < 3 / 2 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact deterministic_lower_bound (X := Fin 3) (0 : Fin 3) (Equiv.refl (Fin 3))
      (by simp) A (c := 1) (b := b) h1lt (ENNReal.natCast_ne_top b)
      (by
        simpa using ((BehavioralStrategy.isCompetitive_ofDetStrategy_iff A 1 b).mpr hcomp)
          (Equiv.refl (Fin 3)) trivial)
  · exact deterministicPivotTracking_isCompetitive (X := Fin 3) (0 : Fin 3)
  · exact randomizedPivotTracking_isCompetitive (X := Fin 10) (0 : Fin 10)
  · intro μ
    exact randomized_lower_bound (X := Fin 10) (0 : Fin 10) ⟨Equiv.refl _⟩ (by simp) μ
      (by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 11, ← ENNReal.ofReal_ofNat 9,
          ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  · intro B
    exact randomized_lower_bound_behavioral (X := Fin 10) (0 : Fin 10) ⟨Equiv.refl _⟩ (by simp) B
      (by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 11, ← ENNReal.ofReal_ofNat 9,
          ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  · intro B
    exact section41_asymptotic_lower_bound_behavioral (X := Fin 20) (0 : Fin 20) ⟨Equiv.refl _⟩
      (by simp) B (c := 1) (b := 5)
      (by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 11, ← ENNReal.ofReal_ofNat 9,
          ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
      (by simp) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2605_17051

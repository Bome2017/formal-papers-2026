module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, "Separating Words with
   Automata in the Half-adversarial Case", arXiv:2608.28385, https://arxiv.org/abs/2608.28385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_28385.Defs
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_28385.Chernoff
import Papers.arxiv_2608_28385.NumberTheory
import Papers.arxiv_2608_28385.Sparse

/-!
# Random Words, Block Transducers, and Main Theorem (Sections 4.2–4.3)

This module formalizes the probabilistic core and main theorem of Gabriel Bathie,
*"Separating Words with Automata in the Half-adversarial Case"* (`arXiv:2608.28385`):

- **Lemma 4.3** (`lemma_random`, `main.tex` `\label{lemma:random}`, L384–388): with probability at
  least `1 - 1 / n ^ C`, a uniformly random binary word `u` of length `n ≥ 16` is mapped to a
  `⌊(C + 1) log₂ n⌋`-sparse word by every block transducer `blockTransducer w` of block length
  `k = ⌊log₂ n⌋`.
- **Lemma 4.4** (`lemma:distinct`, `main.tex` L415–418): counterexample
  `lemma_distinct_counterexample` showing that the unguarded statement fails when `k ∤ n`
  (`n = 3, k = 2`), together with the sharp repaired statements `lemma_distinct_of_diff_lt` (when
  `u` and `v` differ inside the first `k * (n / k)` positions) and `lemma_distinct_of_dvd`
  (when `k ∣ n`).
- **Theorem 1.1** (`thm_main_le` and unrestricted `thm_main`, `main.tex` `\label{thm:main}`,
  L78–81 & §4.3 L428–435): with probability at least `1 - 1 / n ^ C`, a uniformly random binary
  word `u` of length `n ≥ 4` can be separated from every other word `v ≠ u` by a DFA of size
  `O((log₂ n)^(7/3) · (log₂ log₂ n)^3)`.
-/

public section

namespace Papers.arxiv_2608_28385

open Cslib.BitString Cslib.Probability

section LogHelpers

private theorem logb2_ge_one {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_one]
  exact_mod_cast hn

private theorem logb2_ge_two {n : ℕ} (hn : 4 ≤ n) : (2 : ℝ) ≤ Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h4]
  exact_mod_cast hn

private theorem logb2_ge_four {n : ℕ} (hn : 16 ≤ n) : (4 : ℝ) ≤ Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
  have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  rw [h16]
  exact_mod_cast hn

/-- Helper used in theorem statements to witness `0 < ⌊log₂ n⌋` for `n ≥ 2`. -/
theorem floor_logb2_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Nat.floor (Real.logb 2 n) :=
  Nat.le_floor (by simpa using logb2_ge_one hn)

private theorem toOuterMeasure_univ_eq_one {α : Type*} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 := by
  have h := PMF.toOuterMeasure_add_compl_ennreal p Set.univ
  simpa using h

end LogHelpers

section BlockTransducerRandom

/-- `splitBlocks k u` coincides with `Cslib.BitString.listRows (u.length / k) k` applied to the
full-block prefix `u.take ((u.length / k) * k)`. -/
private theorem splitBlocks_eq_listRows (k : ℕ) (hk : 0 < k) (u : List Bool) :
    splitBlocks k u = listRows (u.length / k) k (u.take ((u.length / k) * k)) := by
  apply List.ext_getElem
  · rw [splitBlocks_length, length_listRows]
  · intro q hq1 hq2
    rw [splitBlocks_length] at hq1
    rw [splitBlocks_getElem k u hq1]
    have hmul_le : (q + 1) * k ≤ (u.length / k) * k := Nat.mul_le_mul_right k (by omega)
    have hmul_u : (u.length / k) * k ≤ u.length := Nat.div_mul_le_self u.length k
    have hrow_eq : (listRows (u.length / k) k (u.take ((u.length / k) * k)))[q]'hq2 =
        listRow k q (u.take ((u.length / k) * k)) := by
      simp only [listRows_eq_ofFn, List.getElem_ofFn]
      rw [listRow_eq_ofFn (count := u.length / k) k ⟨q, hq1⟩]
    rw [hrow_eq]
    apply List.ext_getElem
    · rw [length_listRow, List.length_take, List.length_drop]
      have : q * k + k = (q + 1) * k := by ring
      omega
    · intro i hi1 hi2
      rw [length_listRow] at hi2
      rw [List.getElem_take, List.getElem_drop, getElem_listRow hi2]
      have hidx_lt : q * k + i < (u.take ((u.length / k) * k)).length := by
        rw [List.length_take_of_le hmul_u]
        have : q * k + k = (q + 1) * k := by ring
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
        List.getElem_take]

/-- Probability that a uniformly random word of length `k` equals a fixed word `w` of length `k`
is `2 ^ (-k)`. -/
private theorem uniformList_eq_word_prob (k : ℕ) (w : List Bool) (hw : w.length = k) :
    (((uniformList k).map (fun b => decide (b = w))) true).toReal = 1 / (2 : ℝ) ^ k := by
  rw [uniformList_map_apply]
  have hcard : (Finset.univ.filter fun r : Fin k → Bool =>
      decide (List.ofFn r = w) = true).card = 1 := by
    let r₀ : Fin k → Bool := fun i => w[i.val]'(by omega)
    have hset : (Finset.univ.filter fun r : Fin k → Bool =>
        decide (List.ofFn r = w) = true) = {r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton]
      constructor
      · intro h
        funext i
        have := congrArg (fun l => l[i.val]?) h
        simpa [r₀, List.getElem?_eq_getElem (show i.val < w.length by omega)] using this
      · intro h
        subst h
        apply List.ext_getElem (by simp [hw])
        intro i hi1 hi2
        simp [r₀]
    rw [hset, Finset.card_singleton]
  rw [hcard, Nat.cast_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow]
  norm_num

/-- Number of `true` entries in `List.ofFn v` equals the cardinality of `{i | v i = true}`. -/
private theorem count_true_ofFn {m : ℕ} (v : Fin m → Bool) :
    (List.ofFn v).count true = (Finset.univ.filter fun i : Fin m => v i = true).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => v i.succ)]
    have hcard : (Finset.univ.filter fun i : Fin (m + 1) => v i = true).card =
        (Finset.univ.filter fun i : Fin m => v i.succ = true).card +
          if v 0 = true then 1 else 0 := by
      have hbi : (Finset.univ.filter fun i : Fin (m + 1) => v i = true) =
          (Finset.univ.filter fun i : Fin m => v i.succ = true).map
            ⟨Fin.succ, Fin.succ_injective m⟩ ∪
          (if v 0 = true then {0} else ∅) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ ?_ i
        · split_ifs with h0 <;> simp [h0]
        · intro j
          split_ifs with h0 <;> simp
      rw [hbi, Finset.card_union_of_disjoint, Finset.card_map]
      · split_ifs <;> simp
      · split_ifs
        · simp [Finset.disjoint_singleton_right]
        · simp
    rw [hcard]
    cases v 0 <;> simp

/-- For a single fixed block `w` of length `k = ⌊log₂ n⌋` (`n ≥ 16`), the probability that
`(blockTransducer w _).transduce u` is NOT `⌊(C + 1) log₂ n⌋`-sparse is at most
`1 / n ^ (C + 1)`. -/
private theorem prob_single_block_not_sparse_le {n : ℕ} (hn : 16 ≤ n) {C : ℝ} (hC : 0 < C)
    (w : List Bool) (hw : w.length = Nat.floor (Real.logb 2 n)) :
    let k := Nat.floor (Real.logb 2 n)
    let t := Nat.floor ((C + 1) * Real.logb 2 n)
    have hk_pos : 0 < k := floor_logb2_pos (by omega)
    ((uniformList n).toOuterMeasure
      {u | ¬ IsSparse t ((blockTransducer w (by omega)).transduce u)}).toReal ≤
      1 / (n : ℝ) ^ (C + 1) := by
  intro k t hk_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 n := logb2_ge_four hn
  have hk_ge4 : 4 ≤ k := Nat.le_floor hlog_ge4
  let m : ℕ := n / k
  let R : ℝ := (C + 1) * Real.logb 2 n
  have hR_nonneg : 0 ≤ R := by positivity
  let f : List Bool → List Bool :=
    fun u => (listRows m k (u.take (m * k))).map (fun b => decide (b = w))
  have hmap_eq : (uniformList n).map f =
      (PMF.iid ((uniformList k).map (fun b => decide (b = w))) m).map List.ofFn := by
    have hmk_le : m * k ≤ n := Nat.div_mul_le_self n k
    have hcomp : f =
        (fun u' => (listRows m k u').map (fun b => decide (b = w))) ∘ List.take (m * k) := rfl
    rw [hcomp, ← PMF.map_comp, uniformList_take hmk_le, uniformList_map_listRows]
  have hset_eq : (uniformList n).toOuterMeasure
      {u | ¬ IsSparse t ((blockTransducer w (by omega)).transduce u)} =
      (PMF.iid ((uniformList k).map (fun b => decide (b = w))) m).toOuterMeasure
        {v : Fin m → Bool | R < ((Finset.univ.filter fun i => v i = true).card : ℝ)} := by
    have h1 : (uniformList n).toOuterMeasure
        {u | ¬ IsSparse t ((blockTransducer w (by omega)).transduce u)} =
        (uniformList n).toOuterMeasure {u | ¬ IsSparse t (f u)} := by
      apply le_antisymm
      · apply PMF.toOuterMeasure_mono (uniformList n)
        intro u ⟨hu_ev, hu_supp⟩
        have hulen : u.length = n := length_of_mem_support_uniformList hu_supp
        have htrans : (blockTransducer w (by omega)).transduce u = f u := by
          rw [blockTransducer_transduce_eq]
          dsimp [f]
          rw [hw, splitBlocks_eq_listRows k hk_pos u, hulen]
        change ¬ IsSparse t ((blockTransducer w (by omega)).transduce u) at hu_ev
        change ¬ IsSparse t (f u)
        rwa [← htrans]
      · apply PMF.toOuterMeasure_mono (uniformList n)
        intro u ⟨hu_ev, hu_supp⟩
        have hulen : u.length = n := length_of_mem_support_uniformList hu_supp
        have htrans : (blockTransducer w (by omega)).transduce u = f u := by
          rw [blockTransducer_transduce_eq]
          dsimp [f]
          rw [hw, splitBlocks_eq_listRows k hk_pos u, hulen]
        change ¬ IsSparse t (f u) at hu_ev
        change ¬ IsSparse t ((blockTransducer w (by omega)).transduce u)
        rwa [htrans]
    rw [h1]
    have h2 : (uniformList n).toOuterMeasure {u | ¬ IsSparse t (f u)} =
        ((uniformList n).map f).toOuterMeasure {ys : List Bool | R < (ys.count true : ℝ)} := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, isSparse_iff, not_le]
      exact Nat.floor_lt hR_nonneg
    rw [h2, hmap_eq, PMF.toOuterMeasure_map_apply]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, count_true_ofFn]
  rw [hset_eq]
  let q : PMF Bool := (uniformList k).map (fun b => decide (b = w))
  have hq_prob : (q true).toReal = 1 / (2 : ℝ) ^ k := uniformList_eq_word_prob k w hw
  have h6mp : 6 * ((m : ℝ) * (q true).toReal) ≤ R := by
    rw [hq_prob]
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hm_le : (m : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n k
    have h2k_gt : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hlt : Real.logb 2 n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 n) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      rw [h1]
      have h2 : (2 : ℝ) ^ (Real.logb 2 n) ≤ (2 : ℝ) ^ ((k : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt)
      have h3 : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 * (2 : ℝ) ^ k := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
        ring
      linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hinv_le : 1 / (2 : ℝ) ^ k ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ h2k_pos hn_pos]
      linarith
    have hmk_div : (m : ℝ) ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos_r).mpr hm_le
    have hprod : 6 * ((m : ℝ) * (1 / (2 : ℝ) ^ k)) ≤ 12 / (k : ℝ) := by
      calc 6 * ((m : ℝ) * (1 / (2 : ℝ) ^ k))
          ≤ 6 * (((n : ℝ) / (k : ℝ)) * (2 / (n : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul hmk_div hinv_le (by positivity) (by positivity)
        _ = 12 / (k : ℝ) := by field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos_r]; ring
    have h12k : 12 / (k : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hk_pos_r]
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
      linarith
    have hR_ge4 : 4 ≤ R := by
      dsimp [R]
      nlinarith
    linarith
  have hch := pmf_iid_chernoff q m h6mp
  have h2R_eq : (2 : ℝ) ^ (-R) = 1 / (n : ℝ) ^ (C + 1) := by
    dsimp [R]
    rw [show -((C + 1) * Real.logb 2 n) = Real.logb 2 n * -(C + 1) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
      Real.rpow_neg (le_of_lt hn_pos), one_div]
  rwa [h2R_eq] at hch

/-- **Lemma 4.3** (`main.tex` `\label{lemma:random}`, L384–388):
for any `C > 0`, there exists `N₀ ≥ 2` (in fact `N₀ = 16`) such that for any `n ≥ N₀`, letting
`k = ⌊log₂ n⌋` and `t = ⌊(C + 1) * log₂ n⌋`, a uniformly random binary word `u` of length `n`
satisfies that `(blockTransducer w _).transduce u` is `t`-sparse for every `w` of length `k`,
with probability at least `1 - 1 / n ^ C`. -/
theorem lemma_random {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, ∃ (hN₀ : 2 ≤ N₀), ∀ n : ℕ, (hn : N₀ ≤ n) →
      let k := Nat.floor (Real.logb 2 n)
      let t := Nat.floor ((C + 1) * Real.logb 2 n)
      1 - 1 / (n : ℝ) ^ C ≤
        ((uniformList n).toOuterMeasure
          {u | ∀ w : List Bool, (hw : w.length = k) →
            IsSparse t ((blockTransducer w (by
              have := floor_logb2_pos (le_trans hN₀ hn)
              omega)).transduce u)}).toReal := by
  refine ⟨16, by omega, fun n hn => ?_⟩
  intro k t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 n := logb2_ge_four hn
  have hk_pos : 0 < k := floor_logb2_pos (by omega)
  let good : Set (List Bool) :=
    {u | ∀ w : List Bool, (hw : w.length = k) →
      IsSparse t ((blockTransducer w (by omega)).transduce u)}
  suffices hbad : ((uniformList n).toOuterMeasure goodᶜ).toReal ≤ 1 / (n : ℝ) ^ C by
    have hadd := PMF.toOuterMeasure_toReal_add_compl (uniformList n) good
    linarith
  let badEvent : (Fin k → Bool) → Set (List Bool) := fun r =>
    {u | ¬ IsSparse t ((blockTransducer (List.ofFn r) (by simp [hk_pos])).transduce u)}
  have hsub : goodᶜ ⊆ ⋃ r : Fin k → Bool, badEvent r := by
    intro u hu
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hu
    obtain ⟨w, hw, hnot⟩ := hu
    let r₀ : Fin k → Bool := fun i => w[i.val]'(by omega)
    refine Set.mem_iUnion.mpr ⟨r₀, ?_⟩
    have hof : List.ofFn r₀ = w := by
      apply List.ext_getElem (by simp [hw])
      intro i hi1 hi2
      simp [r₀]
    have htr : (blockTransducer (List.ofFn r₀) (by simp [hk_pos])).transduce u =
        (blockTransducer w (by omega)).transduce u := by
      rw [blockTransducer_transduce_eq, blockTransducer_transduce_eq, hof]
    change ¬ IsSparse t ((blockTransducer (List.ofFn r₀) (by simp [hk_pos])).transduce u)
    rwa [htr]
  have hunion_enn : (uniformList n).toOuterMeasure goodᶜ ≤
      ∑ r : Fin k → Bool, (uniformList n).toOuterMeasure (badEvent r) := by
    calc (uniformList n).toOuterMeasure goodᶜ
        ≤ (uniformList n).toOuterMeasure (⋃ r : Fin k → Bool, badEvent r) :=
          (uniformList n).toOuterMeasure.mono hsub
      _ ≤ ∑' r : Fin k → Bool, (uniformList n).toOuterMeasure (badEvent r) :=
          MeasureTheory.measure_iUnion_le _
      _ = ∑ r : Fin k → Bool, (uniformList n).toOuterMeasure (badEvent r) :=
          tsum_fintype _
  have hunion_real : ((uniformList n).toOuterMeasure goodᶜ).toReal ≤
      ∑ r : Fin k → Bool, ((uniformList n).toOuterMeasure (badEvent r)).toReal := by
    have hne_top : ∀ r : Fin k → Bool, (uniformList n).toOuterMeasure (badEvent r) ≠ ⊤ :=
      fun _ => PMF.toOuterMeasure_ne_top _ _
    have hsum_ne_top : (∑ r : Fin k → Bool, (uniformList n).toOuterMeasure (badEvent r)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun r _ => hne_top r
    calc ((uniformList n).toOuterMeasure goodᶜ).toReal
        ≤ (∑ r : Fin k → Bool, (uniformList n).toOuterMeasure (badEvent r)).toReal :=
          ENNReal.toReal_mono hsum_ne_top hunion_enn
      _ = ∑ r : Fin k → Bool, ((uniformList n).toOuterMeasure (badEvent r)).toReal :=
          ENNReal.toReal_sum fun r _ => hne_top r
  have h2k_le : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by
    have hle : (k : ℝ) ≤ Real.logb 2 n := Nat.floor_le (by linarith)
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  calc ((uniformList n).toOuterMeasure goodᶜ).toReal
      ≤ ∑ r : Fin k → Bool, ((uniformList n).toOuterMeasure (badEvent r)).toReal :=
        hunion_real
    _ ≤ ∑ _r : Fin k → Bool, (1 / (n : ℝ) ^ (C + 1)) :=
        Finset.sum_le_sum fun r _ => prob_single_block_not_sparse_le hn hC (List.ofFn r)
          (by simp [k])
    _ = ((Fintype.card (Fin k → Bool) : ℕ) : ℝ) * (1 / (n : ℝ) ^ (C + 1)) := by
        simp [Finset.sum_const]
    _ = (2 : ℝ) ^ k * (1 / (n : ℝ) ^ (C + 1)) := by
        simp [Fintype.card_bool, Fintype.card_fin]
    _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ (C + 1)) :=
        mul_le_mul_of_nonneg_right h2k_le (by positivity)
    _ = 1 / (n : ℝ) ^ C := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
        field_simp [ne_of_gt hn_pos, ne_of_gt (Real.rpow_pos_of_pos hn_pos C)]

end BlockTransducerRandom

section DistinctBlocks

/-- **Counterexample to unguarded Lemma 4.4** (`main.tex` `\label{lemma:distinct}`, L415–418):
when `k ∤ n`, distinct words of length `n` that agree on their first `k * (n / k)` positions and
differ only in the trailing `n % k` positions are mapped to the exact same output by every
`T_w ∈ ℱ_k` (`n = 3, k = 2, u = [true, true, false], v = [true, true, true]`). -/
theorem lemma_distinct_counterexample :
    ∃ u v : List Bool, u.length = 3 ∧ v.length = 3 ∧ u ≠ v ∧
      ∀ w : List Bool, (hw : w.length = 2) →
        (blockTransducer w (by omega)).transduce u =
          (blockTransducer w (by omega)).transduce v := by
  refine ⟨[true, true, false], [true, true, true], rfl, rfl, by decide, fun w hw => ?_⟩
  rw [blockTransducer_transduce_eq, blockTransducer_transduce_eq, hw]
  congr 1
  apply List.ext_getElem
  · rw [splitBlocks_length, splitBlocks_length]; rfl
  · intro q hq1 hq2
    rw [splitBlocks_length] at hq1
    have hq0 : q = 0 := by simp at hq1; omega
    subst hq0
    rw [splitBlocks_getElem 2 [true, true, false] hq1,
      splitBlocks_getElem 2 [true, true, true] hq1]
    decide

/-- **Sharp repair of Lemma 4.4** (`main.tex` `\label{lemma:distinct}`, L415–418):
if `0 < k`, `u` and `v` have length `n`, and they differ at some index `i < k * (n / k)` inside
the full `k`-blocks, then there exists `w` of length `k` such that
`(blockTransducer w _).transduce u ≠ (blockTransducer w _).transduce v`. -/
theorem lemma_distinct_of_diff_lt {n k : ℕ} (hk : 0 < k) {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n)
    (hdiff : ∃ i, ∃ (_ : i < k * (n / k)),
      u[i]'(by have := Nat.mul_div_le n k; omega) ≠
      v[i]'(by have := Nat.mul_div_le n k; omega)) :
    ∃ w : List Bool, ∃ (hw : w.length = k),
      (blockTransducer w (by omega)).transduce u ≠
        (blockTransducer w (by omega)).transduce v := by
  obtain ⟨i, hi_blk, hne_i⟩ := hdiff
  let q := i / k
  have hq_lt : q < n / k := by
    by_contra hge
    have h1 : k * (n / k) ≤ k * q := Nat.mul_le_mul_left k (by omega)
    have h2 : k * q ≤ i := Nat.mul_div_le i k
    omega
  have hq_u : q < (splitBlocks k u).length := by rw [splitBlocks_length, hu]; exact hq_lt
  have hq_v : q < (splitBlocks k v).length := by rw [splitBlocks_length, hv]; exact hq_lt
  let w := (splitBlocks k u)[q]'hq_u
  have hw_len : w.length = k := by
    dsimp [w]
    rw [splitBlocks_getElem k u (by rw [hu]; exact hq_lt), List.length_take, List.length_drop, hu]
    have h1 : (q + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k (by omega)
    have h2 : (n / k) * k ≤ n := Nat.div_mul_le_self n k
    have h3 : q * k + k = (q + 1) * k := by ring
    omega
  refine ⟨w, hw_len, ?_⟩
  intro heq
  rw [blockTransducer_transduce_eq, blockTransducer_transduce_eq, hw_len] at heq
  have hget := congrArg (fun l => l[q]?) heq
  have hqu_map : q < ((splitBlocks k u).map (fun b => decide (b = w))).length := by
    rw [List.length_map]; exact hq_u
  have hqv_map : q < ((splitBlocks k v).map (fun b => decide (b = w))).length := by
    rw [List.length_map]; exact hq_v
  rw [List.getElem?_eq_getElem hqu_map, List.getElem?_eq_getElem hqv_map, Option.some.injEq,
    List.getElem_map, List.getElem_map] at hget
  have hw_ne_v : (splitBlocks k v)[q]'hq_v ≠ w := by
    intro hbv
    have hmod_lt : i % k < k := Nat.mod_lt i hk
    have hget_blk := congrArg (fun l => l[i % k]?) hbv
    rw [splitBlocks_getElem k v (by rw [hv]; exact hq_lt),
      show w = (u.drop (q * k)).take k from splitBlocks_getElem k u (by rw [hu]; exact hq_lt)]
      at hget_blk
    have hmul_le : (q + 1) * k ≤ n := by
      have h1 : (q + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k (by omega)
      exact le_trans h1 (Nat.div_mul_le_self n k)
    have h3 : q * k + k = (q + 1) * k := by ring
    have hv_len_b : ((v.drop (q * k)).take k).length = k := by
      rw [List.length_take, List.length_drop, hv]; omega
    have hu_len_b : ((u.drop (q * k)).take k).length = k := by
      rw [List.length_take, List.length_drop, hu]; omega
    rw [List.getElem?_eq_getElem (by omega : i % k < ((v.drop (q * k)).take k).length),
      List.getElem?_eq_getElem (by omega : i % k < ((u.drop (q * k)).take k).length),
      Option.some.injEq, List.getElem_take, List.getElem_take,
      List.getElem_drop, List.getElem_drop] at hget_blk
    have hdiv_mod : q * k + i % k = i := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_add_mod]
    apply hne_i
    convert hget_blk.symm using 2 <;> exact hdiv_mod.symm
  have h1 : decide ((splitBlocks k u)[q]'hq_u = w) = true := by simp [w]
  have h2 : decide ((splitBlocks k v)[q]'hq_v = w) = false := decide_eq_false hw_ne_v
  rw [h1, h2] at hget
  exact Bool.noConfusion hget

/-- **Lemma 4.4 under the exact divisibility hypothesis `k ∣ n`**:
if `0 < k`, `k ∣ n`, and `u, v` are distinct words of length `n`, then there exists `w` of length
`k` such that `(blockTransducer w _).transduce u ≠ (blockTransducer w _).transduce v`. -/
theorem lemma_distinct_of_dvd {n k : ℕ} (hk : 0 < k) (hdvd : k ∣ n) {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (hne : u ≠ v) :
    ∃ w : List Bool, ∃ (hw : w.length = k),
      (blockTransducer w (by omega)).transduce u ≠
        (blockTransducer w (by omega)).transduce v := by
  apply lemma_distinct_of_diff_lt hk hu hv
  by_contra hall
  push Not at hall
  apply hne
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
  exact hall i (by omega)

end DistinctBlocks

section NoRepeatedFactors

/-- A binary word `u` has no repeated factor of length `r` if all length-`r` subwords occur at
distinct starting positions. -/
def HasNoRepeatedFactor (u : List Bool) (r : ℕ) : Prop :=
  ∀ i j : ℕ, i + r ≤ u.length → j + r ≤ u.length →
    (u.drop i).take r = (u.drop j).take r → i = j

/-- Any word `u` with no repeated length-`r` factor (`1 ≤ r ≤ u.length`) can be separated from
EVERY distinct word `v ≠ u` (of ANY length, even `v.length > u.length`) by a DFA with at most
`r + 3` states. -/
theorem sep_le_of_no_repeated_factor {u v : List Bool} {r : ℕ}
    (hr1 : 1 ≤ r) (hru : r ≤ u.length)
    (hnorep : HasNoRepeatedFactor u r) (hne : v ≠ u) :
    sep u v ≤ r + 3 := by
  by_cases hv_short : v.length < r
  · rw [sep_comm]
    exact le_trans (sep_le_length_add_two hne) (by omega)
  have hrv : r ≤ v.length := by omega
  by_cases hpref : u.take r ≠ v.take r
  · exact le_trans (sep_le_of_prefix_ne hru hpref) (by omega)
  push Not at hpref
  by_cases hsuf : u.drop (u.length - r) ≠ v.drop (v.length - r)
  · exact le_trans (sep_le_of_suffix_ne hru hsuf) (by omega)
  push Not at hsuf
  by_cases hforb : ∃ t : ℕ, t + (r + 1) ≤ v.length ∧
      ¬ (((v.drop t).take (r + 1)) <:+: u)
  · obtain ⟨t, ht, hnot_in_u⟩ := hforb
    set f := (v.drop t).take (r + 1)
    have hf_len : f.length = r + 1 := by rw [List.length_take, List.length_drop]; omega
    have hf_in_v : f <:+: v := (List.take_prefix (r + 1) (v.drop t)).isInfix.trans
      (List.drop_suffix t v).isInfix
    rw [sep_comm]
    have hsep := sep_le_of_infix_ne hf_in_v hnot_in_u
    omega
  push Not at hforb
  exfalso
  have hwalk : ∀ t : ℕ, t + r ≤ v.length →
      t + r ≤ u.length ∧ (v.drop t).take r = (u.drop t).take r := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using And.intro hru hpref.symm
    | succ t ih =>
      intro ht
      obtain ⟨htu, hprev⟩ := ih (by omega)
      have hinf := hforb t (by omega)
      obtain ⟨p, s, hps⟩ := hinf
      let j := p.length
      have hj_le : j + (r + 1) ≤ u.length := by
        have hlen := congrArg List.length hps
        have hfl : ((v.drop t).take (r + 1)).length = r + 1 := by
          rw [List.length_take, List.length_drop]; omega
        simp only [List.length_append, hfl] at hlen
        omega
      have hj_slice : (u.drop j).take (r + 1) = (v.drop t).take (r + 1) := by
        rw [← hps, List.append_assoc, List.drop_left, List.take_left']
        rw [List.length_take, List.length_drop]
        omega
      have hj_r : (u.drop j).take r = (u.drop t).take r := by
        have h1 : ((u.drop j).take (r + 1)).take r = ((v.drop t).take (r + 1)).take r :=
          congrArg (List.take r) hj_slice
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1
        exact h1.trans hprev
      have hjt : j = t := hnorep j t (by omega) htu hj_r
      subst hjt
      refine ⟨by omega, ?_⟩
      have hdrop1 : ((v.drop j).take (r + 1)).drop 1 = ((u.drop j).take (r + 1)).drop 1 :=
        congrArg (List.drop 1) hj_slice.symm
      rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop] at hdrop1
      simpa [Nat.add_comm] using hdrop1
  obtain ⟨hv_le_u, hlast⟩ := hwalk (v.length - r) (by omega)
  have hlast_eq : (u.drop (v.length - r)).take r = (u.drop (u.length - r)).take r := by
    rw [← hlast]
    have hv_suf : (v.drop (v.length - r)).take r = v.drop (v.length - r) :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    have hu_suf : (u.drop (u.length - r)).take r = u.drop (u.length - r) :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [hv_suf, hu_suf, hsuf]
  have hsub_eq : v.length - r = u.length - r :=
    hnorep (v.length - r) (u.length - r) (by omega) (by omega) hlast_eq
  have hlen_eq : v.length = u.length := by omega
  apply hne
  apply List.ext_getElem hlen_eq
  intro k hkv hku
  by_cases hkr : k < r
  · have h1 : (v.take r)[k]'(by rw [List.length_take]; omega) = v[k]'hkv := List.getElem_take
    have h2 : (u.take r)[k]'(by rw [List.length_take]; omega) = u[k]'hku := List.getElem_take
    rw [← h1, ← h2]
    simp [hpref]
  · let t := k + 1 - r
    have ht_le : t + r ≤ v.length := by omega
    have ht_eq := (hwalk t ht_le).2
    have h1 : ((v.drop t).take r)[r - 1]'(by rw [List.length_take, List.length_drop]; omega) =
        v[t + (r - 1)]'(by omega) := by rw [List.getElem_take, List.getElem_drop]
    have h2 : ((u.drop t).take r)[r - 1]'(by rw [List.length_take, List.length_drop]; omega) =
        u[t + (r - 1)]'(by omega) := by rw [List.getElem_take, List.getElem_drop]
    have hidx : t + (r - 1) = k := by omega
    have heq_el : ((v.drop t).take r)[r - 1]'(by rw [List.length_take, List.length_drop]; omega) =
        ((u.drop t).take r)[r - 1]'(by rw [List.length_take, List.length_drop]; omega) := by
      simp [ht_eq]
    rw [h1, h2] at heq_el
    convert heq_el using 2 <;> exact hidx.symm

/-- For any fixed `0 ≤ i < j` with `j + r ≤ n`, the number of binary strings `x : Fin n → Bool`
whose length-`r` factors at positions `i` and `j` coincide is at most `2 ^ (n - r)`. -/
private theorem card_equal_factor_pair_le {n r i j : ℕ}
    (hij : i < j) (hjr : j + r ≤ n) :
    (Finset.univ.filter fun x : Fin n → Bool =>
      ((List.ofFn x).drop i).take r = ((List.ofFn x).drop j).take r).card ≤ 2 ^ (n - r) := by
  let shift : ℕ := j - i
  have hshift_pos : 0 < shift := by omega
  let Φ : (Fin n → Bool) → (Fin n → Bool) := fun x k =>
    if hk : j ≤ k.val ∧ k.val < j + r then
      Bool.xor (x k) (x ⟨k.val - shift, by omega⟩)
    else
      x k
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ heq
    funext k
    suffices h : ∀ m : ℕ, ∀ (hm : m < n), x₁ ⟨m, hm⟩ = x₂ ⟨m, hm⟩ from h k.val k.isLt
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hkm := congrFun heq ⟨m, hm⟩
      dsimp [Φ] at hkm
      split_ifs at hkm with hcond
      · have hprev : x₁ ⟨m - shift, by omega⟩ = x₂ ⟨m - shift, by omega⟩ :=
          ih (m - shift) (by omega) (by omega)
        rw [hprev] at hkm
        cases a : x₁ ⟨m, hm⟩ <;> cases b : x₂ ⟨m, hm⟩ <;> cases c : x₂ ⟨m - shift, by omega⟩ <;>
          simp_all
      · exact hkm
  let T : Finset (Fin n → Bool) :=
    Finset.univ.filter fun y : Fin n → Bool =>
      ∀ k : Fin n, j ≤ k.val → k.val < j + r → y k = false
  have hmaps : ∀ x ∈ (Finset.univ.filter fun x : Fin n → Bool =>
      ((List.ofFn x).drop i).take r = ((List.ofFn x).drop j).take r), Φ x ∈ T := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk1 hk2
    dsimp [Φ]
    simp only [hk1, hk2, and_self]
    let t := k.val - j
    have ht : t < r := by omega
    have hget := congrArg (fun l => l[t]?) hx
    have hli : (((List.ofFn x).drop i).take r).length = r := by
      rw [List.length_take, List.length_drop, List.length_ofFn]; omega
    have hlj : (((List.ofFn x).drop j).take r).length = r := by
      rw [List.length_take, List.length_drop, List.length_ofFn]; omega
    rw [List.getElem?_eq_getElem (by omega : t < (((List.ofFn x).drop i).take r).length),
      List.getElem?_eq_getElem (by omega : t < (((List.ofFn x).drop j).take r).length),
      Option.some.injEq, List.getElem_take, List.getElem_take,
      List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn] at hget
    have h1 : (⟨j + t, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only [t]; omega)
    have h2 : (⟨i + t, by omega⟩ : Fin n) = ⟨k.val - shift, by omega⟩ :=
      Fin.ext (by dsimp only [t, shift]; omega)
    rw [h1, h2] at hget
    rw [hget]
    exact Bool.xor_self _
  have hcard_le : (Finset.univ.filter fun x : Fin n → Bool =>
      ((List.ofFn x).drop i).take r = ((List.ofFn x).drop j).take r).card ≤ T.card :=
    Finset.card_le_card_of_injOn Φ hmaps (fun _ _ _ _ h => hΦ_inj h)
  let Free := {k : Fin n // ¬ (j ≤ k.val ∧ k.val < j + r)}
  have hT_le : T.card ≤ Fintype.card (Free → Bool) := by
    let proj : (Fin n → Bool) → (Free → Bool) := fun y k => y k.val
    have hinj : Set.InjOn proj (T : Set (Fin n → Bool)) := by
      intro y₁ hy₁ y₂ hy₂ hpeq
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      funext k
      by_cases hk : j ≤ k.val ∧ k.val < j + r
      · rw [hy₁ k hk.1 hk.2, hy₂ k hk.1 hk.2]
      · exact congrFun hpeq ⟨k, hk⟩
    simpa [Finset.card_univ] using
      Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
  have hFree_card : Fintype.card Free = n - r := by
    have hcompl := Fintype.card_subtype_compl (fun k : Fin n => j ≤ k.val ∧ k.val < j + r)
    have hwin : Fintype.card {k : Fin n // j ≤ k.val ∧ k.val < j + r} = r := by
      let e : Fin r ≃ {k : Fin n // j ≤ k.val ∧ k.val < j + r} :=
        { toFun := fun t => ⟨⟨j + t.val, by have := t.isLt; omega⟩,
            ⟨by simp, by simp [t.isLt]⟩⟩
          invFun := fun k => ⟨k.val.val - j, by have := k.2; omega⟩
          left_inv := fun t => Fin.ext (by simp)
          right_inv := fun k => Subtype.ext (Fin.ext (by dsimp; have := k.2; omega)) }
      rw [← Fintype.card_congr e, Fintype.card_fin]
    rw [Fintype.card_fin, hwin] at hcompl
    exact hcompl
  calc (Finset.univ.filter fun x : Fin n → Bool =>
        ((List.ofFn x).drop i).take r = ((List.ofFn x).drop j).take r).card
      ≤ T.card := hcard_le
    _ ≤ Fintype.card (Free → Bool) := hT_le
    _ = 2 ^ (n - r) := by rw [Fintype.card_fun, Fintype.card_bool, hFree_card]

/-- Union bound: the probability that a uniformly random binary word of length `n` has a repeated
length-`r` factor (`r ≤ n`) is at most `n ^ 2 / 2 ^ r`. -/
theorem prob_repeated_factor_le {n r : ℕ} (hrn : r ≤ n) :
    ((uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u r}).toReal ≤
      (n : ℝ) ^ 2 / (2 : ℝ) ^ r := by
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : (uniformList 0).toOuterMeasure {u | ¬ HasNoRepeatedFactor u 0} = 0 := by
        apply le_antisymm _ (bot_le)
        have hsub : {u | ¬ HasNoRepeatedFactor u 0} ∩ (uniformList 0).support ⊆ ∅ := by
          intro u ⟨hnot, hsupp⟩
          have hulen : u.length = 0 := length_of_mem_support_uniformList hsupp
          apply hnot
          intro i j hi hj _
          omega
        simpa using PMF.toOuterMeasure_mono (uniformList 0) hsub
      rw [hemp]
      simp
    · have hle1 : ((uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u 0}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (by norm_num) (PMF.toOuterMeasure_le_one (uniformList n) _)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      simpa using le_trans hle1 hsq
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2 ∧ p.2 + r ≤ n
  have hsub : {u | ¬ HasNoRepeatedFactor u r} ∩ (uniformList n).support ⊆
      ⋃ p ∈ pairs, {u | (u.drop p.1).take r = (u.drop p.2).take r} := by
    intro u ⟨hnot, hsupp⟩
    have hulen : u.length = n := length_of_mem_support_uniformList hsupp
    unfold HasNoRepeatedFactor at hnot
    push Not at hnot
    obtain ⟨i, j, hi, hj, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine Set.mem_biUnion (x := (i, j)) ?_ heq
      simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, hij, by omega⟩
    · refine Set.mem_biUnion (x := (j, i)) ?_ heq.symm
      simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, hji, by omega⟩
  have henn : (uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u r} ≤
      ∑ p ∈ pairs, (uniformList n).toOuterMeasure
        {u | (u.drop p.1).take r = (u.drop p.2).take r} := by
    calc (uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u r}
        ≤ (uniformList n).toOuterMeasure
            (⋃ p ∈ pairs, {u | (u.drop p.1).take r = (u.drop p.2).take r}) :=
          PMF.toOuterMeasure_mono (uniformList n) hsub
      _ ≤ ∑ p ∈ pairs, (uniformList n).toOuterMeasure
            {u | (u.drop p.1).take r = (u.drop p.2).take r} :=
          MeasureTheory.measure_biUnion_finset_le _ _
  have hreal : ((uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u r}).toReal ≤
      ∑ p ∈ pairs, ((uniformList n).toOuterMeasure
        {u | (u.drop p.1).take r = (u.drop p.2).take r}).toReal := by
    have hne : ∀ p ∈ pairs, (uniformList n).toOuterMeasure
        {u | (u.drop p.1).take r = (u.drop p.2).take r} ≠ ⊤ :=
      fun _ _ => PMF.toOuterMeasure_ne_top _ _
    calc ((uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u r}).toReal
        ≤ (∑ p ∈ pairs, (uniformList n).toOuterMeasure
            {u | (u.drop p.1).take r = (u.drop p.2).take r}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) henn
      _ = ∑ p ∈ pairs, ((uniformList n).toOuterMeasure
            {u | (u.drop p.1).take r = (u.drop p.2).take r}).toReal :=
          ENNReal.toReal_sum hne
  have hpair_prob : ∀ p ∈ pairs, ((uniformList n).toOuterMeasure
      {u | (u.drop p.1).take r = (u.drop p.2).take r}).toReal ≤ 1 / (2 : ℝ) ^ r := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hmap := toOuterMeasure_map_uniformList_toReal id n
      {u | (u.drop p.1).take r = (u.drop p.2).take r}
    rw [PMF.map_id] at hmap
    rw [hmap]
    simp only [id_eq, Set.mem_ofPred_eq]
    have hcard := card_equal_factor_pair_le hp.2.1 hp.2.2
    have hcast : ((Finset.univ.filter fun x : Fin n → Bool =>
        ((List.ofFn x).drop p.1).take r = ((List.ofFn x).drop p.2).take r).card : ℝ) ≤
        (2 : ℝ) ^ (n - r) := by exact_mod_cast hcard
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrn]
    calc ((Finset.univ.filter fun x : Fin n → Bool =>
            ((List.ofFn x).drop p.1).take r = ((List.ofFn x).drop p.2).take r).card : ℝ) /
          (2 : ℝ) ^ n
        ≤ (2 : ℝ) ^ (n - r) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hcast (by positivity)
      _ = 1 / (2 : ℝ) ^ r := by
          rw [hpow]
          field_simp [show (2 : ℝ) ^ (n - r) ≠ 0 by positivity, show (2 : ℝ) ^ r ≠ 0 by positivity]
  have hpairs_card : pairs.card ≤ n ^ 2 := by
    calc pairs.card ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
      _ = n * n := by simp
      _ = n ^ 2 := by ring
  calc ((uniformList n).toOuterMeasure {u | ¬ HasNoRepeatedFactor u r}).toReal
      ≤ ∑ p ∈ pairs, ((uniformList n).toOuterMeasure
          {u | (u.drop p.1).take r = (u.drop p.2).take r}).toReal := hreal
    _ ≤ ∑ _p ∈ pairs, (1 / (2 : ℝ) ^ r) := Finset.sum_le_sum hpair_prob
    _ = (pairs.card : ℝ) * (1 / (2 : ℝ) ^ r) := by simp [Finset.sum_const]
    _ ≤ (n : ℝ) ^ 2 * (1 / (2 : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpairs_card) (by positivity)
    _ = (n : ℝ) ^ 2 / (2 : ℝ) ^ r := by ring

end NoRepeatedFactors

section MainTheorem

/-- Deterministic §4.3 composition step (`main.tex` L428–435): if `u` of length `n ≥ 16` is
mapped to a `t`-sparse word by every block transducer of block length `k = ⌊log₂ n⌋` (where
`t = ⌊(C + 1) * log₂ n⌋`), then `u` can be separated from every distinct `v` of length `≤ n`
using `O((log₂ n)^(7/3) · (log₂ log₂ n)^3)` states. -/
private theorem sep_bound_of_all_blocks_sparse {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, (hn : 16 ≤ n) →
      let k := Nat.floor (Real.logb 2 n)
      let t := Nat.floor ((C + 1) * Real.logb 2 n)
      ∀ u : List Bool, u.length = n →
        (∀ w : List Bool, (hw : w.length = k) →
          IsSparse t ((blockTransducer w (by
            have := floor_logb2_pos (by omega : 2 ≤ n)
            omega)).transduce u)) →
        ∀ v : List Bool, v.length ≤ n → v ≠ u →
          (sep u v : ℝ) ≤
            D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by
  obtain ⟨Cs, hCs_pos, hsparse⟩ := lemma_sparse_explicit
  let Cp : ℝ := ((32 ^ 4 + 4 : ℕ) : ℝ)
  let K : ℝ := max (C + 2) 2
  have hK_ge2 : 2 ≤ K := le_max_right _ _
  have hlogK_ge1 : 1 ≤ Real.logb 2 K := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hK_ge2
  let D : ℝ := max (2 * Cp) (2 * Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3)
  refine ⟨D, by positivity, fun n hn => ?_⟩
  intro k t u hu hall_sp v hv hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 n := logb2_ge_four hn
  have hloglog_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h4]
    exact hlog_ge4
  have hk_ge4 : 4 ≤ k := Nat.le_floor hlog_ge4
  have hk_pos : 0 < k := by omega
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 n := Nat.floor_le (by linarith)
  have h2k_le_n : 2 * k ≤ n := by
    have h2m_pow : ∀ m : ℕ, 2 * m ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        cases m with
        | zero => decide
        | succ m' =>
          have hpow : 2 ^ (m' + 1 + 1) = 2 * 2 ^ (m' + 1) := by ring
          omega
    have h2k_pow : 2 * k ≤ 2 ^ k := h2m_pow k
    have h2k_le : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le_log
        _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    have h2k_nat : 2 ^ k ≤ n := by exact_mod_cast h2k_le
    omega
  have hlog73_ge : Real.logb 2 n ≤ (Real.logb 2 n) ^ ((7 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one (Real.logb 2 n)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hloglog3_ge1 : (1 : ℝ) ≤ (Real.logb 2 (Real.logb 2 n)) ^ 3 :=
    one_le_pow₀ (by linarith)
  have hsmall : (sep u v : ℝ) ≤ 2 * Cp * Real.logb 2 n →
      (sep u v : ℝ) ≤
        D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by
    intro hle
    have hD1 : 2 * Cp ≤ D := le_max_left _ _
    calc (sep u v : ℝ) ≤ 2 * Cp * Real.logb 2 n := hle
      _ ≤ D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) :=
          mul_le_mul hD1 hlog73_ge (by linarith) (by positivity)
      _ ≤ D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by
          have : 0 ≤ D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) := by positivity
          nlinarith
  by_cases hlen : u.length ≠ v.length
  · apply hsmall
    have h1 := sep_of_length_ne (by omega : 2 ≤ n) (le_of_eq hu) hv hlen
    nlinarith [show (0 : ℝ) ≤ Cp * Real.logb 2 n by positivity]
  push Not at hlen
  have hv_len : v.length = n := hlen.symm.trans hu
  by_cases hblk : ∃ i, ∃ (_ : i < k * (n / k)),
      u[i]'(by have := Nat.mul_div_le n k; omega) ≠
      v[i]'(by have := Nat.mul_div_le n k; omega)
  · obtain ⟨w, hw, htrans_ne⟩ := lemma_distinct_of_diff_lt hk_pos hu hv_len hblk
    let Tw := blockTransducer w (by omega)
    set u' := Tw.transduce u
    set v' := Tw.transduce v
    have hu'_len : u'.length = n / k := by
      dsimp [u', Tw]
      rw [blockTransducer_transduce_eq, List.length_map, hw, splitBlocks_length, hu]
    have hv'_len : v'.length = n / k := by
      dsimp [v', Tw]
      rw [blockTransducer_transduce_eq, List.length_map, hw, splitBlocks_length, hv_len]
    have hsp_u' : IsSparse t u' := hall_sp w hw
    have hdiv_le_n : n / k ≤ n := Nat.div_le_self n k
    have hnk_ge2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
    have hsep_uv' := hsparse (n / k) hnk_ge2 t u' v' hu'_len (le_of_eq hv'_len) htrans_ne hsp_u'
    have hcomp : sep u v ≤ (2 * k - 1) * sep u' v' := by
      have h1 := DFT.sep_le_transduce_mul Tw htrans_ne
      have hcard : Fintype.card (BlockState w.length) = 2 * k - 1 := by
        rw [card_blockState (by omega), hw]
      rw [hcard, Nat.mul_comm] at h1
      exact h1
    have hcomp_real : (sep u v : ℝ) ≤ (2 * (k : ℝ)) * (sep u' v' : ℝ) := by
      have hle : sep u v ≤ (2 * k) * sep u' v' := le_trans hcomp (Nat.mul_le_mul_right _ (by omega))
      exact_mod_cast hle
    set T : ℕ := max t 2
    have hT_le : (T : ℝ) ≤ K * Real.logb 2 n := by
      have ht_le : (t : ℝ) ≤ (C + 1) * Real.logb 2 n := Nat.floor_le (by positivity)
      have hK1 : C + 1 ≤ K := by have : C + 2 ≤ K := le_max_left _ _; linarith
      have h1 : (t : ℝ) ≤ K * Real.logb 2 n := by nlinarith
      have h2 : (2 : ℝ) ≤ K * Real.logb 2 n := by nlinarith
      have hcast : (T : ℝ) = max (t : ℝ) 2 := by exact_mod_cast rfl
      rw [hcast]
      exact max_le h1 h2
    have hT_pow : (T : ℝ) ^ ((1 : ℝ) / 3) ≤
        K ^ ((1 : ℝ) / 3) * (Real.logb 2 n) ^ ((1 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hT_le (by norm_num)
    have hT_log : Real.logb 2 (T : ℝ) ≤ (Real.logb 2 K + 1) * Real.logb 2 (Real.logb 2 n) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have h1 : Real.logb 2 (T : ℝ) ≤ Real.logb 2 (K * Real.logb 2 n) :=
        Real.logb_le_logb_of_le (by norm_num) hT_pos hT_le
      rw [Real.logb_mul (by positivity) (by linarith)] at h1
      nlinarith
    have hT_log_nonneg : 0 ≤ Real.logb 2 (T : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ T))
    have hT_log3 : (Real.logb 2 (T : ℝ)) ^ 3 ≤
        (Real.logb 2 K + 1) ^ 3 * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by
      calc (Real.logb 2 (T : ℝ)) ^ 3
          ≤ ((Real.logb 2 K + 1) * Real.logb 2 (Real.logb 2 n)) ^ 3 :=
            pow_le_pow_left₀ hT_log_nonneg hT_log 3
        _ = (Real.logb 2 K + 1) ^ 3 * (Real.logb 2 (Real.logb 2 n)) ^ 3 := mul_pow _ _ 3
    have hlog_div_le : Real.logb 2 ((n / k : ℕ) : ℝ) ≤ Real.logb 2 n :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n / k))
        (by exact_mod_cast hdiv_le_n)
    have hD2 : 2 * Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3 ≤ D := le_max_right _ _
    have hlog_exp : Real.logb 2 n * (Real.logb 2 n * (Real.logb 2 n) ^ ((1 : ℝ) / 3)) =
        (Real.logb 2 n) ^ ((7 : ℝ) / 3) := by
      have hpos : 0 < Real.logb 2 n := by linarith
      calc Real.logb 2 n * (Real.logb 2 n * (Real.logb 2 n) ^ ((1 : ℝ) / 3))
          = (Real.logb 2 n) ^ (1 : ℝ) *
              ((Real.logb 2 n) ^ (1 : ℝ) * (Real.logb 2 n) ^ ((1 : ℝ) / 3)) := by
              rw [Real.rpow_one]
        _ = (Real.logb 2 n) ^ (1 + (1 + (1 : ℝ) / 3)) := by
              rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        _ = (Real.logb 2 n) ^ ((7 : ℝ) / 3) := by norm_num
    have hsep_uv'_ub : (sep u' v' : ℝ) ≤
        Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3 *
          (Real.logb 2 n * (Real.logb 2 n) ^ ((1 : ℝ) / 3)) *
          (Real.logb 2 (Real.logb 2 n)) ^ 3 := by
      have h1 : Real.logb 2 ((n / k : ℕ) : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 3) ≤
          Real.logb 2 n * (K ^ ((1 : ℝ) / 3) * (Real.logb 2 n) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul hlog_div_le hT_pow (by positivity) (by linarith)
      have h2 : Real.logb 2 ((n / k : ℕ) : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.logb 2 (T : ℝ)) ^ 3 ≤
          (Real.logb 2 n * (K ^ ((1 : ℝ) / 3) * (Real.logb 2 n) ^ ((1 : ℝ) / 3))) *
            ((Real.logb 2 K + 1) ^ 3 * (Real.logb 2 (Real.logb 2 n)) ^ 3) :=
        mul_le_mul h1 hT_log3 (pow_nonneg hT_log_nonneg 3) (by positivity)
      calc (sep u' v' : ℝ)
          ≤ Cs * (Real.logb 2 ((n / k : ℕ) : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 3) *
              (Real.logb 2 (T : ℝ)) ^ 3) := by linarith
        _ ≤ Cs * ((Real.logb 2 n * (K ^ ((1 : ℝ) / 3) * (Real.logb 2 n) ^ ((1 : ℝ) / 3))) *
              ((Real.logb 2 K + 1) ^ 3 * (Real.logb 2 (Real.logb 2 n)) ^ 3)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt hCs_pos)
        _ = Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3 *
              (Real.logb 2 n * (Real.logb 2 n) ^ ((1 : ℝ) / 3)) *
              (Real.logb 2 (Real.logb 2 n)) ^ 3 := by ring
    calc (sep u v : ℝ)
        ≤ (2 * (k : ℝ)) * (sep u' v' : ℝ) := hcomp_real
      _ ≤ (2 * Real.logb 2 n) *
            (Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3 *
              (Real.logb 2 n * (Real.logb 2 n) ^ ((1 : ℝ) / 3)) *
              (Real.logb 2 (Real.logb 2 n)) ^ 3) :=
          mul_le_mul (by linarith) hsep_uv'_ub (by positivity) (by positivity)
      _ = (2 * Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3) *
            (Real.logb 2 n * (Real.logb 2 n * (Real.logb 2 n) ^ ((1 : ℝ) / 3))) *
            (Real.logb 2 (Real.logb 2 n)) ^ 3 := by ring
      _ = (2 * Cs * K ^ ((1 : ℝ) / 3) * (Real.logb 2 K + 1) ^ 3) *
            ((Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3) := by
          rw [hlog_exp]; ring
      _ ≤ D * ((Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3) :=
          mul_le_mul_of_nonneg_right hD2 (by positivity)
      _ = D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by ring
  · push Not at hblk
    have hsuf_ne : u.drop (u.length - k) ≠ v.drop (v.length - k) := by
      intro heq
      apply hne
      apply List.ext_getElem (by omega)
      intro i hiv hiu
      by_cases hi_blk : i < k * (n / k)
      · exact (hblk i hi_blk).symm
      · have hrem : n - k ≤ i := by
          have := Nat.div_add_mod n k
          have := Nat.mod_lt n hk_pos
          omega
        have h1 : (u.drop (u.length - k))[i - (n - k)]'(by rw [List.length_drop, hu]; omega) =
            u[i]'hiu := by
          rw [List.getElem_drop]
          congr 1; omega
        have h2 : (v.drop (v.length - k))[i - (n - k)]'(by rw [List.length_drop, hv_len]; omega) =
            v[i]'hiv := by
          rw [List.getElem_drop]
          congr 1; omega
        rw [← h1, ← h2]
        simp [heq]
    have hsep := sep_le_of_suffix_ne (by omega : k ≤ u.length) hsuf_ne
    apply hsmall
    have hcast : (sep u v : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hsep
    have hCp_ge2 : (2 : ℝ) ≤ Cp := by dsimp [Cp]; norm_num
    nlinarith

/-- **Theorem 1.1 (bounded adversary length `|v| ≤ n`, Section 2.2 + Section 4.3)**
(`main.tex` `\label{thm:main}`, L78–81 & L428–435):
for every `C > 0`, there exist `D > 0` and `d : ℕ` (here `d = 3`) such that for every `n ≥ 4`,
a uniformly random binary word `u` of length `n` can be separated from EVERY other binary word
`v` of length at most `n` by a DFA with at most
`D * (log₂ n)^(7/3) * (log₂ log₂ n)^d` states, with probability at least `1 - 1 / n ^ C`. -/
theorem thm_main_le {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∃ d : ℕ, ∀ n : ℕ, 4 ≤ n →
      1 - 1 / (n : ℝ) ^ C ≤
        ((uniformList n).toOuterMeasure
          {u | ∀ v : List Bool, v.length ≤ n → v ≠ u →
            (sep u v : ℝ) ≤
              D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) *
                (Real.logb 2 (Real.logb 2 n)) ^ d}).toReal := by
  obtain ⟨D₀, hD₀_pos, hdet⟩ := sep_bound_of_all_blocks_sparse hC
  obtain ⟨N₀, _, hrand⟩ := lemma_random hC
  let M : ℕ := max N₀ 16
  let D : ℝ := max D₀ ((M + 2 : ℕ) : ℝ)
  refine ⟨D, by positivity, 3, fun n hn => ?_⟩
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 n := logb2_ge_two hn
  have hloglog_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hlog_ge2
  have hfactor_ge1 : (1 : ℝ) ≤
      (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ ((7 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.logb 2 (Real.logb 2 n)) ^ 3 := one_le_pow₀ hloglog_ge1
    nlinarith
  by_cases hsmall : n < M
  · have huniv : (uniformList n).toOuterMeasure
        {u | ∀ v : List Bool, v.length ≤ n → v ≠ u →
          (sep u v : ℝ) ≤
            D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3} = 1 := by
      apply le_antisymm (PMF.toOuterMeasure_le_one _ _)
      rw [← toOuterMeasure_univ_eq_one (uniformList n)]
      apply PMF.toOuterMeasure_mono (uniformList n)
      intro u ⟨_, hsupp⟩
      have hu : u.length = n := length_of_mem_support_uniformList hsupp
      intro v _ hne
      have htriv : sep u v ≤ M + 2 := le_trans (sep_le_length_add_two hne.symm) (by omega)
      have hcast : (sep u v : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast htriv
      have hD_ge : ((M + 2 : ℕ) : ℝ) ≤ D := le_max_right _ _
      have hD_pos : 0 < D := by positivity
      calc (sep u v : ℝ) ≤ D := le_trans hcast hD_ge
        _ = D * 1 := (mul_one D).symm
        _ ≤ D * ((Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3) :=
            mul_le_mul_of_nonneg_left hfactor_ge1 (le_of_lt hD_pos)
        _ = D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3 := by ring
    rw [huniv, ENNReal.toReal_one]
    have hpos : 0 ≤ 1 / (n : ℝ) ^ C := by positivity
    linarith
  have h16 : 16 ≤ n := by omega
  have hN0 : N₀ ≤ n := by omega
  have hr := hrand n hN0
  have hmono_enn : (uniformList n).toOuterMeasure
      {u | ∀ w : List Bool, (hw : w.length = Nat.floor (Real.logb 2 n)) →
        IsSparse (Nat.floor ((C + 1) * Real.logb 2 n))
          ((blockTransducer w (by
            have := floor_logb2_pos (by omega : 2 ≤ n)
            omega)).transduce u)} ≤
      (uniformList n).toOuterMeasure
        {u | ∀ v : List Bool, v.length ≤ n → v ≠ u →
          (sep u v : ℝ) ≤
            D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ 3} := by
    apply PMF.toOuterMeasure_mono (uniformList n)
    intro u ⟨hu_good, hsupp⟩
    have hu : u.length = n := length_of_mem_support_uniformList hsupp
    intro v hv hne
    have h1 := hdet n h16 u hu hu_good v hv hne
    have hD_ge : D₀ ≤ D := le_max_left _ _
    have hfac_nonneg : 0 ≤ (Real.logb 2 n) ^ ((7 : ℝ) / 3) *
        (Real.logb 2 (Real.logb 2 n)) ^ 3 := by positivity
    nlinarith
  have hmono_real := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmono_enn
  exact le_trans hr hmono_real

/-- **Theorem 1.1 (unrestricted adversary word `v ≠ u`)**
(`main.tex` `\label{thm:main}`, L78–81):
for every `C > 0`, there exist `D > 0` and `d : ℕ` (here `d = 3`) such that for every `n ≥ 4`,
a uniformly random binary word `u` of length `n` can be separated from EVERY other binary word
`v ≠ u` (of arbitrary length) by a DFA with at most
`D * (log₂ n)^(7/3) * (log₂ log₂ n)^d` states, with probability at least `1 - 1 / n ^ C`.

The proof wires directly through Bathie's Section 4.3 argument (`thm_main_le`, using Lemma 4.2,
Lemma 4.3, and repaired Lemma 4.4) for all `v` with `v.length ≤ n`, and pairs it with the
no-repeated-factor bound (`sep_le_of_no_repeated_factor`, `prob_repeated_factor_le`) for `v`
with `v.length > n`. -/
theorem thm_main {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∃ d : ℕ, ∀ n : ℕ, 4 ≤ n →
      1 - 1 / (n : ℝ) ^ C ≤
        ((uniformList n).toOuterMeasure
          {u | ∀ v : List Bool, v ≠ u →
            (sep u v : ℝ) ≤
              D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) *
                (Real.logb 2 (Real.logb 2 n)) ^ d}).toReal := by
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨D₁, hD₁_pos, d, hmain_le⟩ := thm_main_le hC1
  let N₁ : ℕ := max 16 (Nat.ceil ((4 * (C + 4)) ^ 2) + 1)
  let D : ℝ := max (max D₁ (C + 8)) ((N₁ + 2 : ℕ) : ℝ)
  refine ⟨D, by positivity, d, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 n := logb2_ge_two hn
  have hloglog_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hlog_ge2
  have hlog73_ge : Real.logb 2 n ≤ (Real.logb 2 n) ^ ((7 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one (Real.logb 2 n)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hloglogd_ge1 : (1 : ℝ) ≤ (Real.logb 2 (Real.logb 2 n)) ^ d := one_le_pow₀ hloglog_ge1
  have hfactor_ge1 : (1 : ℝ) ≤
      (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d := by
    have h1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ ((7 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  by_cases hsmall : n < N₁
  · have huniv : (uniformList n).toOuterMeasure
        {u | ∀ v : List Bool, v ≠ u →
          (sep u v : ℝ) ≤
            D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d} = 1 := by
      apply le_antisymm (PMF.toOuterMeasure_le_one _ _)
      rw [← toOuterMeasure_univ_eq_one (uniformList n)]
      apply PMF.toOuterMeasure_mono (uniformList n)
      intro u ⟨_, hsupp⟩
      have hu : u.length = n := length_of_mem_support_uniformList hsupp
      intro v hne
      have htriv : sep u v ≤ N₁ + 2 := le_trans (sep_le_length_add_two hne.symm) (by omega)
      have hcast : (sep u v : ℝ) ≤ ((N₁ + 2 : ℕ) : ℝ) := by exact_mod_cast htriv
      have hD_ge : ((N₁ + 2 : ℕ) : ℝ) ≤ D := le_max_right _ _
      have hD_pos : 0 < D := by positivity
      calc (sep u v : ℝ) ≤ D := le_trans hcast hD_ge
        _ = D * 1 := (mul_one D).symm
        _ ≤ D * ((Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d) :=
            mul_le_mul_of_nonneg_left hfactor_ge1 (le_of_lt hD_pos)
        _ = D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d := by ring
    rw [huniv, ENNReal.toReal_one]
    have : 0 ≤ 1 / (n : ℝ) ^ C := by positivity
    linarith
  let r : ℕ := Nat.ceil ((C + 3) * Real.logb 2 n)
  have hr_pos : 1 ≤ r := by
    have : (1 : ℝ) ≤ (C + 3) * Real.logb 2 n := by nlinarith
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have hr_le_n : r ≤ n := by
    have hsqrt_le : 4 * (C + 4) ≤ Real.sqrt (n : ℝ) := by
      have h1 : (4 * (C + 4)) ^ 2 ≤ (n : ℝ) := by
        have hceil : (4 * (C + 4)) ^ 2 ≤ (Nat.ceil ((4 * (C + 4)) ^ 2) : ℝ) := Nat.le_ceil _
        have hn_ge : Nat.ceil ((4 * (C + 4)) ^ 2) + 1 ≤ n := by
          have : Nat.ceil ((4 * (C + 4)) ^ 2) + 1 ≤ N₁ := le_max_right _ _
          omega
        have hn_cast : ((Nat.ceil ((4 * (C + 4)) ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hn_ge
        push_cast at hn_cast
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (C + 4))]
      exact Real.sqrt_le_sqrt h1
    have hlog_le_sqrt : Real.logb 2 n ≤ 4 * Real.sqrt (n : ℝ) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        have := Real.add_one_le_exp (Real.sqrt (n : ℝ))
        have hle : Real.sqrt (n : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ)) := by linarith
        have := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hle
        rwa [Real.log_exp] at this
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hn_pos)]
        rw [Real.log_pow]
        norm_num
      rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith
    have hr_ub : (r : ℝ) ≤ (C + 3) * Real.logb 2 n + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hmul : (C + 3) * (4 * Real.sqrt (n : ℝ)) + 1 ≤ (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      have h4 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith
    have hfinal : (r : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hfinal
  let E₁ : Set (List Bool) :=
    {u | ∀ v : List Bool, v.length ≤ n → v ≠ u →
      (sep u v : ℝ) ≤
        D₁ * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d}
  let E₂ : Set (List Bool) := {u | HasNoRepeatedFactor u r}
  let E : Set (List Bool) :=
    {u | ∀ v : List Bool, v ≠ u →
      (sep u v : ℝ) ≤
        D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d}
  have hbad1 : ((uniformList n).toOuterMeasure E₁ᶜ).toReal ≤ 1 / (n : ℝ) ^ (C + 1) := by
    have h1 := hmain_le n hn
    have hadd := PMF.toOuterMeasure_toReal_add_compl (uniformList n) E₁
    linarith
  have hbad2 : ((uniformList n).toOuterMeasure E₂ᶜ).toReal ≤ 1 / (n : ℝ) ^ (C + 1) := by
    have h1 := prob_repeated_factor_le (n := n) (r := r) hr_le_n
    have h2r_ge : (n : ℝ) ^ (C + 3) ≤ (2 : ℝ) ^ r := by
      have hceil : (C + 3) * Real.logb 2 n ≤ (r : ℝ) := Nat.le_ceil _
      calc (n : ℝ) ^ (C + 3)
          = ((2 : ℝ) ^ (Real.logb 2 n)) ^ (C + 3) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        _ = (2 : ℝ) ^ (Real.logb 2 n * (C + 3)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
    have hdiv : (n : ℝ) ^ 2 / (2 : ℝ) ^ r ≤ 1 / (n : ℝ) ^ (C + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℝ) ^ 2 * (n : ℝ) ^ (C + 1)
          = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (C + 1) := by norm_cast
        _ = (n : ℝ) ^ (2 + (C + 1)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (C + 3) := by ring_nf
        _ ≤ 1 * (2 : ℝ) ^ r := by linarith
    exact le_trans h1 hdiv
  have hsub : Eᶜ ∩ (uniformList n).support ⊆ E₁ᶜ ∪ E₂ᶜ := by
    intro u ⟨hu_notE, hsupp⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    obtain ⟨hu1, hu2⟩ := hnot
    apply hu_notE
    intro v hne
    by_cases hv : v.length ≤ n
    · have h1 := hu1 v hv hne
      have hD_ge : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
      have hfac_nonneg : 0 ≤ (Real.logb 2 n) ^ ((7 : ℝ) / 3) *
          (Real.logb 2 (Real.logb 2 n)) ^ d := by positivity
      nlinarith
    · have hu_len : u.length = n := length_of_mem_support_uniformList hsupp
      have hsep := sep_le_of_no_repeated_factor hr_pos (by omega) hu2 hne
      have hcast : (sep u v : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast hsep
      have hr_ub : (r : ℝ) ≤ (C + 3) * Real.logb 2 n + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have hD_ge : C + 8 ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
      have h1 : (sep u v : ℝ) ≤ (C + 8) * Real.logb 2 n := by nlinarith
      calc (sep u v : ℝ) ≤ (C + 8) * Real.logb 2 n := h1
        _ ≤ D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) :=
            mul_le_mul hD_ge hlog73_ge (by linarith) (by positivity)
        _ ≤ D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) * (Real.logb 2 (Real.logb 2 n)) ^ d := by
            have : 0 ≤ D * (Real.logb 2 n) ^ ((7 : ℝ) / 3) := by positivity
            nlinarith
  have hbad_enn : (uniformList n).toOuterMeasure Eᶜ ≤
      (uniformList n).toOuterMeasure E₁ᶜ + (uniformList n).toOuterMeasure E₂ᶜ :=
    le_trans (PMF.toOuterMeasure_mono (uniformList n) hsub) (MeasureTheory.measure_union_le E₁ᶜ E₂ᶜ)
  have hbad_real : ((uniformList n).toOuterMeasure Eᶜ).toReal ≤
      ((uniformList n).toOuterMeasure E₁ᶜ).toReal +
        ((uniformList n).toOuterMeasure E₂ᶜ).toReal := by
    have h1 := PMF.toOuterMeasure_ne_top (uniformList n) E₁ᶜ
    have h2 := PMF.toOuterMeasure_ne_top (uniformList n) E₂ᶜ
    calc ((uniformList n).toOuterMeasure Eᶜ).toReal
        ≤ ((uniformList n).toOuterMeasure E₁ᶜ + (uniformList n).toOuterMeasure E₂ᶜ).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hbad_enn
      _ = ((uniformList n).toOuterMeasure E₁ᶜ).toReal +
            ((uniformList n).toOuterMeasure E₂ᶜ).toReal := ENNReal.toReal_add h1 h2
  have htwo_le : 2 / (n : ℝ) ^ (C + 1) ≤ 1 / (n : ℝ) ^ C := by
    rw [Real.rpow_add hn_pos, Real.rpow_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith [Real.rpow_pos_of_pos hn_pos C]
  have hbad : ((uniformList n).toOuterMeasure Eᶜ).toReal ≤ 1 / (n : ℝ) ^ C := by
    linarith [show 1 / (n : ℝ) ^ (C + 1) + 1 / (n : ℝ) ^ (C + 1) = 2 / (n : ℝ) ^ (C + 1) by ring]
  have hadd := PMF.toOuterMeasure_toReal_add_compl (uniformList n) E
  linarith

end MainTheorem

section NonVacuityWitnesses

/-- Concrete non-vacuity witness showing that `IsSparse`, `blockTransducer`, and `sep` are
simultaneously inhabited on non-degenerate binary words (`n = 4, k = 2`). -/
theorem witness_blockTransducer_sparse_and_distinct :
    let u : List Bool := [true, false, false, false]
    let v : List Bool := [false, false, false, false]
    let w : List Bool := [true, false]
    u.length = 4 ∧ v.length = 4 ∧ u ≠ v ∧
      IsSparse 1 ((blockTransducer w (by decide)).transduce u) ∧
      (blockTransducer w (by decide)).transduce u ≠
        (blockTransducer w (by decide)).transduce v ∧
      sep u v ≤ 3 := by
  have hbu : splitBlocks 2 [true, false, false, false] = [[true, false], [false, false]] := by
    apply List.ext_getElem (by rw [splitBlocks_length]; rfl)
    intro i hi1 _
    rw [splitBlocks_length] at hi1
    rw [splitBlocks_getElem 2 [true, false, false, false] hi1]
    have : i = 0 ∨ i = 1 := by simp at hi1; omega
    rcases this with rfl | rfl <;> rfl
  have hbv : splitBlocks 2 [false, false, false, false] = [[false, false], [false, false]] := by
    apply List.ext_getElem (by rw [splitBlocks_length]; rfl)
    intro i hi1 _
    rw [splitBlocks_length] at hi1
    rw [splitBlocks_getElem 2 [false, false, false, false] hi1]
    have : i = 0 ∨ i = 1 := by simp at hi1; omega
    rcases this with rfl | rfl <;> rfl
  have htu : (blockTransducer [true, false] (by decide)).transduce [true, false, false, false] =
      [true, false] := by
    rw [blockTransducer_transduce_eq]
    change (splitBlocks 2 [true, false, false, false]).map
      (fun b => decide (b = [true, false])) = _
    rw [hbu]; decide
  have htv : (blockTransducer [true, false] (by decide)).transduce [false, false, false, false] =
      [false, false] := by
    rw [blockTransducer_transduce_eq]
    change (splitBlocks 2 [false, false, false, false]).map
      (fun b => decide (b = [true, false])) = _
    rw [hbv]; decide
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_⟩
  · rw [htu, isSparse_iff]; decide
  · rw [htu, htv]; decide
  · exact sep_le_of_getElem_ne (i := 0) (by decide) (by decide) (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2608_28385

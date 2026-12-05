module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17224.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Identical Valuations: Tight `α`-TEFX Approximation, Algorithm 5 Audit, and TMMS Impossibility

Formalization of Section 5 (`\label{sec:identicalval}`, `main.tex:594-614`) and Appendices
A.4–A.5 (`main.tex:848-917`) of Kui-Wang Choi and Minming Li, *Temporal Fair Division of
Indivisible Goods with Structured Constraints* (`arXiv:2607.17224`).

## Main definitions

* `minPosWeight`, `maxWeight`: minimum positive item value and maximum item value under
  identical valuations.
* `alg5UnitSteps`, `alg5UnitAlloc`, `alg5Alloc`: faithful formalization of **Algorithm 5
  (`\label{alg:atefxidenticalvaluation}`, `main.tex:849-870`)**.
* `alg5Counterexample`: 2-agent, 4-round unit-round identical-valuation instance with weights
  `[0, 101, 100, 1000]` refuting Algorithm 5 in the presence of zero-valued goods.
* `identicalValUnitAlloc`, `identicalValAlphaTEFXAlloc`: repaired linear-time algorithm assigning
  zero-valued goods to agent `n - 1` and positive-valued goods cyclically (`0, 1, …, n - 1`) in
  arrival order.
* `tmmsIdenticalValInstance`: 2-agent, 3-good, `T`-round (`T ≥ 2`) identical-valuation
  (and bi-valued `{1, 2}`) instance admitting no TMMS allocation (`main.tex:914`).

## Main results

* `alg5Alloc_diff_le_maxWeight`: **Lemma (`\label{lemma:atefxidenticalvaluation1}`,
  `main.tex:880-883`)**, Algorithm 5 maintains `|v(A^t_i) - v(A^t_j)| ≤ v(g_max)`.
* `alg5Alloc_isEFX_of_exists_zero_val`: **Lemma (`\label{lemma:atefxidenticalvaluation2}`,
  `main.tex:900-903`)**, Algorithm 5 maintains exact `EFX` while any agent has value `0`.
* `alg5Alloc_isAlphaTEFX_of_pos`: Algorithm 5 is `(minPosWeight / maxWeight)`-TEFX when all
  goods have strictly positive value.
* `alg5_not_alphaTEFX_counterexample`: refutes Algorithm 5's `(minPosWeight / maxWeight)`-TEFX
  claim when zero-valued goods are present (`[0, 101, 100, 1000]`).
* `card_range_filter_mod_eq`: exact residue-class cardinality in `Finset.range q`.
* `isComplete_identicalValAlphaTEFXAlloc`, `isAlphaTEFX_identicalValAlphaTEFXAlloc`,
  `thm_atefxidenticalvaluation`, `thm_atefxidenticalvaluation_all_zero`,
  `thm_atefxidenticalvaluation_tight`: **Theorem 5 (`\label{thm:atefxidenticalvaluation}`,
  `main.tex:601-604`)** and its tightness.
* `not_exists_tmms_tmmsIdenticalValInstance`, `thm_tmmsidenticalvaluation`: **Theorem 6
  (`\label{thm:tmmsidenticalvaluation}`, `main.tex:610-613`)**.
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Minimum positive weight and maximum weight -/

section WeightExtrema

variable {n m T : ℕ}

/-- The finset of goods having strictly positive value to agent `0`. -/
noncomputable def posGoods (I : TemporalInstance n m T ℝ) (hn : 0 < n) : Finset (Fin m) :=
  Finset.univ.filter fun g => 0 < I.val.weight ⟨0, hn⟩ g

/-- Minimum positive item value `min_{g ∈ O, v(g) > 0} v(g)` (`main.tex:603`). -/
noncomputable def minPosWeight (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) : ℝ :=
  have hne : ((posGoods I hn).image (I.val.weight ⟨0, hn⟩)).Nonempty := by
    obtain ⟨g, hg⟩ := hpos
    exact ⟨I.val.weight ⟨0, hn⟩ g,
      Finset.mem_image_of_mem (I.val.weight ⟨0, hn⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩)⟩
  ((posGoods I hn).image (I.val.weight ⟨0, hn⟩)).min' hne

/-- Maximum item value `max_{g ∈ O} v(g)` (`main.tex:603`). -/
noncomputable def maxWeight (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) : ℝ :=
  have hne : (Finset.univ.image (I.val.weight ⟨0, hn⟩)).Nonempty := by
    obtain ⟨g, _⟩ := hpos
    exact ⟨I.val.weight ⟨0, hn⟩ g,
      Finset.mem_image_of_mem (I.val.weight ⟨0, hn⟩) (Finset.mem_univ g)⟩
  (Finset.univ.image (I.val.weight ⟨0, hn⟩)).max' hne

theorem minPosWeight_pos (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) :
    0 < minPosWeight I hn hpos := by
  unfold minPosWeight
  have hmem := Finset.min'_mem ((posGoods I hn).image (I.val.weight ⟨0, hn⟩)) (by
    obtain ⟨g, hg⟩ := hpos
    exact ⟨I.val.weight ⟨0, hn⟩ g,
      Finset.mem_image_of_mem (I.val.weight ⟨0, hn⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩)⟩)
  obtain ⟨g, hg, hval⟩ := Finset.mem_image.1 hmem
  rw [← hval]
  exact (Finset.mem_filter.1 hg).2

theorem minPosWeight_le (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) {g : Fin m}
    (hg : 0 < I.val.weight ⟨0, hn⟩ g) :
    minPosWeight I hn hpos ≤ I.val.weight ⟨0, hn⟩ g := by
  unfold minPosWeight
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem (I.val.weight ⟨0, hn⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩))

theorem le_maxWeight (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) (g : Fin m) :
    I.val.weight ⟨0, hn⟩ g ≤ maxWeight I hn hpos := by
  unfold maxWeight
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (I.val.weight ⟨0, hn⟩) (Finset.mem_univ g))

theorem minPosWeight_le_maxWeight (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) :
    minPosWeight I hn hpos ≤ maxWeight I hn hpos := by
  have ⟨g, hg⟩ := hpos
  exact (minPosWeight_le I hn hpos hg).trans (le_maxWeight I hn hpos g)

theorem maxWeight_pos (I : TemporalInstance n m T ℝ) (hn : 0 < n)
    (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) :
    0 < maxWeight I hn hpos :=
  lt_of_lt_of_le (minPosWeight_pos I hn hpos) (minPosWeight_le_maxWeight I hn hpos)

end WeightExtrema

/-! ### Part 2: Literal Algorithm 5, Appendix A.4 Lemmas, Positive-Only Correctness & Refutation -/

section Algorithm5

variable {n m T : ℕ}

/-- Selects the smallest-index agent minimizing current bundle value under `W.bundleVal ⟨0, hn⟩`. -/
noncomputable def minBundleAgent (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (A : BundleAllocation n m) : Fin n :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : Fin n → ℝ := fun i => W.bundleVal ⟨0, hn⟩ (A.bundle i)
  let minV : ℝ := (Finset.univ.image f).min' (Finset.univ_nonempty.image f)
  have hne : (Finset.univ.filter fun i : Fin n => f i = minV).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.min'_mem _ (Finset.univ_nonempty.image f))
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  (Finset.univ.filter fun i : Fin n => f i = minV).min' hne

private theorem minBundleAgent_le (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (A : BundleAllocation n m) (j : Fin n) :
    W.bundleVal ⟨0, hn⟩ (A.bundle (minBundleAgent W hn A)) ≤
      W.bundleVal ⟨0, hn⟩ (A.bundle j) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : Fin n → ℝ := fun i => W.bundleVal ⟨0, hn⟩ (A.bundle i)
  let minV : ℝ := (Finset.univ.image f).min' (Finset.univ_nonempty.image f)
  have hne : (Finset.univ.filter fun i : Fin n => f i = minV).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.min'_mem _ (Finset.univ_nonempty.image f))
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  change f ((Finset.univ.filter fun i : Fin n => f i = minV).min' hne) ≤ f j
  have hmem := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  rw [hmem]
  exact Finset.min'_le (Finset.univ.image f) (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))

private theorem minBundleAgent_le_of_eq (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (A : BundleAllocation n m) {j : Fin n}
    (hj : ∀ k : Fin n, W.bundleVal ⟨0, hn⟩ (A.bundle j) ≤ W.bundleVal ⟨0, hn⟩ (A.bundle k)) :
    minBundleAgent W hn A ≤ j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : Fin n → ℝ := fun i => W.bundleVal ⟨0, hn⟩ (A.bundle i)
  let minV : ℝ := (Finset.univ.image f).min' (Finset.univ_nonempty.image f)
  have hne : (Finset.univ.filter fun i : Fin n => f i = minV).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.min'_mem _ (Finset.univ_nonempty.image f))
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  change (Finset.univ.filter fun i : Fin n => f i = minV).min' hne ≤ j
  apply Finset.min'_le
  refine Finset.mem_filter.2 ⟨Finset.mem_univ j, le_antisymm ?_ ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.min'_mem _ (Finset.univ_nonempty.image f))
    change f j ≤ (Finset.univ.image f).min' _
    rw [← hk]
    exact hj k
  · exact Finset.min'_le (Finset.univ.image f) (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))

/-- Executes the first `k` item steps of **Algorithm 5 (`\label{alg:atefxidenticalvaluation}`,
`main.tex:849-870`)** on goods ordered by `Fin m` (`0, 1, …, k - 1`): zero-valued goods go to
agent `n - 1`, and positive goods go to the minimum-value agent (breaking ties by smallest index).
-/
noncomputable def alg5UnitSteps (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    ∀ k ≤ m, BundleAllocation n m
  | 0, _ => BundleAllocation.empty
  | k + 1, hk =>
    let A := alg5UnitSteps W hn k (Nat.le_of_succ_le hk)
    let g : Fin m := ⟨k, hk⟩
    if hg : g ∉ A.allocatedGoods then
      let target : Fin n :=
        if W.weight ⟨0, hn⟩ g = 0 then ⟨n - 1, by omega⟩ else minBundleAgent W hn A
      A.giveGood target g hg
    else
      A

/-- Full allocation produced by **Algorithm 5** on a unit-round valuation `W`. -/
noncomputable def alg5UnitAlloc (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  alg5UnitSteps W hn m le_rfl

/-- Full allocation produced by **Algorithm 5** on an arbitrary temporal instance `I` (processing
rounds in order `0, …, T - 1` via `toUnitRoundInstance I`). -/
noncomputable def alg5Alloc (I : TemporalInstance n m T ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  pullBackUnitRoundAlloc I (alg5UnitAlloc (toUnitRoundInstance I).val hn)

private theorem alg5UnitSteps_allocatedGoods (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m),
      x ∈ (alg5UnitSteps W hn k hk).allocatedGoods ↔ x.val < k
  | 0, _, x => by simp [alg5UnitSteps]
  | k + 1, hk, x => by
    have ih := alg5UnitSteps_allocatedGoods W hn k (Nat.le_of_succ_le hk)
    set A := alg5UnitSteps W hn k (Nat.le_of_succ_le hk)
    have hg : (⟨k, hk⟩ : Fin m) ∉ A.allocatedGoods := by rw [ih]; dsimp only; omega
    dsimp only [alg5UnitSteps]
    rw [dite_eq_left hg, BundleAllocation.allocatedGoods_giveGood, Finset.mem_insert, ih,
      Fin.ext_iff]
    dsimp only
    omega

private theorem alg5UnitSteps_succ (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (k : ℕ) (hk : k + 1 ≤ m) :
    alg5UnitSteps W hn (k + 1) hk =
      (alg5UnitSteps W hn k (Nat.le_of_succ_le hk)).giveGood
        (if W.weight ⟨0, hn⟩ ⟨k, hk⟩ = 0 then ⟨n - 1, by omega⟩
         else minBundleAgent W hn (alg5UnitSteps W hn k (Nat.le_of_succ_le hk)))
        ⟨k, hk⟩
        (by rw [alg5UnitSteps_allocatedGoods W hn k (Nat.le_of_succ_le hk)]
            dsimp only; omega) := by
  have hg : (⟨k, hk⟩ : Fin m) ∉ (alg5UnitSteps W hn k (Nat.le_of_succ_le hk)).allocatedGoods := by
    rw [alg5UnitSteps_allocatedGoods W hn k (Nat.le_of_succ_le hk)]; dsimp only; omega
  change (if h : (⟨k, hk⟩ : Fin m) ∉ (alg5UnitSteps W hn k (Nat.le_of_succ_le hk)).allocatedGoods
    then _ else _) = _
  rw [dite_eq_left hg]

private theorem alg5UnitSteps_prefix_eq (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j ≤ m) (hkj : k ≤ j) (i : Fin n) (x : Fin m)
    (hx : x.val < k) :
    x ∈ (alg5UnitSteps W hn j hj).bundle i ↔ x ∈ (alg5UnitSteps W hn k hk).bundle i := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; omega
  | succ j ih =>
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · rfl
    · have hle : k ≤ j := by omega
      have hjm : j ≤ m := Nat.le_of_succ_le hj
      set A := alg5UnitSteps W hn j hjm
      have hg : (⟨j, hj⟩ : Fin m) ∉ A.allocatedGoods := by
        rw [alg5UnitSteps_allocatedGoods W hn j hjm]; dsimp only; omega
      dsimp only [alg5UnitSteps]
      rw [dite_eq_left hg]
      have hne : x ≠ ⟨j, hj⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      by_cases hi : i = (if W.weight ⟨0, hn⟩ ⟨j, hj⟩ = 0 then ⟨n - 1, by omega⟩
          else minBundleAgent W hn A)
      · rw [hi, BundleAllocation.giveGood_bundle_self, Finset.mem_insert, or_iff_right hne, ← hi]
        exact ih hjm hle
      · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hi]
        exact ih hjm hle

private theorem alg5Alloc_prefix_eq_step (I : TemporalInstance n m T ℝ) (hn : 0 < n) (t : Fin T) :
    ∃ (k : ℕ) (hk : k ≤ m),
      I.prefixAlloc (alg5Alloc I hn) t =
        reindexAlloc (unitRoundEquiv I) (alg5UnitSteps (toUnitRoundInstance I).val hn k hk) := by
  let U := toUnitRoundInstance I
  rcases prefixAlloc_pullBack_eq_empty_or_reindex I (alg5UnitAlloc U.val hn) t with hemp | ⟨k₀, hre⟩
  · refine ⟨0, Nat.zero_le m, ?_⟩
    rw [alg5Alloc, hemp]
    ext i g
    simp [alg5UnitSteps, mem_reindexAlloc_bundle]
  · refine ⟨k₀.val + 1, k₀.isLt, ?_⟩
    rw [alg5Alloc, hre]
    congr 1
    ext i x
    simp only [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter,
      TemporalInstance.mem_prefixGoods, U, toUnitRoundInstance_arrival, Fin.le_iff_val_le_val,
      alg5UnitAlloc]
    constructor
    · rintro ⟨hxA, hxk⟩
      exact (alg5UnitSteps_prefix_eq (toUnitRoundInstance I).val hn (k₀.val + 1) k₀.isLt m
        le_rfl k₀.isLt i x (Nat.lt_succ_of_le hxk)).1 hxA
    · intro hxA
      have hlt : x.val < k₀.val + 1 :=
        (alg5UnitSteps_allocatedGoods (toUnitRoundInstance I).val hn (k₀.val + 1) k₀.isLt x).1
          (BundleAllocation.mem_allocatedGoods.2 ⟨i, hxA⟩)
      exact ⟨(alg5UnitSteps_prefix_eq (toUnitRoundInstance I).val hn (k₀.val + 1) k₀.isLt m
        le_rfl k₀.isLt i x hlt).2 hxA, Nat.le_of_lt_succ hlt⟩

/-- **Lemma (`\label{lemma:atefxidenticalvaluation1}`, `main.tex:880-883`)** (step form): at every
step `k ≤ m` of Algorithm 5, any two agents' bundle values differ by at most `M`, where `M` is any
upper bound on item weights. -/
theorem alg5UnitSteps_diff_le (W : AdditiveValuation n m ℝ) (hn : 0 < n) (M : ℝ)
    (hM_nn : 0 ≤ M) (hM : ∀ g : Fin m, W.weight ⟨0, hn⟩ g ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ m) (i j : Fin n),
      W.bundleVal ⟨0, hn⟩ ((alg5UnitSteps W hn k hk).bundle i) -
        W.bundleVal ⟨0, hn⟩ ((alg5UnitSteps W hn k hk).bundle j) ≤ M
  | 0, _, i, j => by simp [alg5UnitSteps, hM_nn]
  | k + 1, hk, i, j => by
    have ih := alg5UnitSteps_diff_le W hn M hM_nn hM k (Nat.le_of_succ_le hk)
    set A := alg5UnitSteps W hn k (Nat.le_of_succ_le hk)
    set g : Fin m := ⟨k, hk⟩
    have hg : g ∉ A.allocatedGoods := by
      rw [alg5UnitSteps_allocatedGoods W hn k (Nat.le_of_succ_le hk)]; dsimp only [g]; omega
    dsimp only [alg5UnitSteps]
    rw [dite_eq_left hg]
    have hg_not (a : Fin n) : g ∉ A.bundle a := fun hm =>
      hg (BundleAllocation.mem_allocatedGoods.2 ⟨a, hm⟩)
    by_cases hw0 : W.weight ⟨0, hn⟩ g = 0
    · rw [ite_eq_left hw0]
      have hval (a : Fin n) :
          W.bundleVal ⟨0, hn⟩ ((A.giveGood ⟨n - 1, by omega⟩ g hg).bundle a) =
            W.bundleVal ⟨0, hn⟩ (A.bundle a) := by
        rcases eq_or_ne a ⟨n - 1, by omega⟩ with rfl | hne
        · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not _), hw0, add_zero]
        · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hne]
      rw [hval i, hval j]
      exact ih i j
    · rw [ite_eq_right hw0]
      set t := minBundleAgent W hn A
      have hmin := minBundleAgent_le W hn A
      have hwg_nn : 0 ≤ W.weight ⟨0, hn⟩ g := W.weight_nonneg ⟨0, hn⟩ g
      have hwg_le : W.weight ⟨0, hn⟩ g ≤ M := hM g
      rcases eq_or_ne i t with rfl | hit <;> rcases eq_or_ne j t with hjt | hjt
      · subst hjt; linarith
      · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not t),
          BundleAllocation.giveGood_bundle_of_ne _ _ hg hjt]
        linarith [hmin j]
      · subst hjt
        rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hit,
          BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not t)]
        linarith [ih i t]
      · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hit,
          BundleAllocation.giveGood_bundle_of_ne _ _ hg hjt]
        exact ih i j

/-- **Lemma (`\label{lemma:atefxidenticalvaluation1}`, `main.tex:880-883`)**: at every round `t`,
for all agents `i, j`, `|v_i(A^t_i) - v_j(A^t_j)| ≤ max_{g ∈ O} v(g)` under Algorithm 5. -/
theorem alg5Alloc_diff_le_maxWeight {I : TemporalInstance n m T ℝ} (hn : 0 < n)
    (hid : I.IsIdenticalValuation) (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g)
    (t : Fin T) (i j : Fin n) :
    |I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) -
      I.val.bundleVal j ((I.prefixAlloc (alg5Alloc I hn) t).bundle j)| ≤
      maxWeight I hn hpos := by
  have hid' := (TemporalInstance.isIdenticalValuation_iff I).1 hid
  obtain ⟨k, hk, hpref⟩ := alg5Alloc_prefix_eq_step I hn t
  let U := toUnitRoundInstance I
  have hM_nn : 0 ≤ maxWeight I hn hpos := le_of_lt (maxWeight_pos I hn hpos)
  have hM_U : ∀ x : Fin m, U.val.weight ⟨0, hn⟩ x ≤ maxWeight I hn hpos := fun x =>
    le_maxWeight I hn hpos (unitRoundEquiv I x)
  have hval_eq (a : Fin n) :
      I.val.bundleVal a ((I.prefixAlloc (alg5Alloc I hn) t).bundle a) =
        U.val.bundleVal ⟨0, hn⟩ ((alg5UnitSteps U.val hn k hk).bundle a) := by
    rw [hpref, reindexAlloc_bundle, bundleVal_map_unitRoundEquiv]
    exact Finset.sum_congr rfl fun x _ => hid' (unitRoundEquiv I x) a ⟨0, hn⟩
  rw [hval_eq i, hval_eq j, abs_le]
  exact ⟨by linarith [alg5UnitSteps_diff_le U.val hn _ hM_nn hM_U k hk j i],
    alg5UnitSteps_diff_le U.val hn _ hM_nn hM_U k hk i j⟩

/-- Structural invariant of Algorithm 5 while any agent has bundle value `0`: agents `j < n - 1`
hold at most one good, and agent `n - 1` has bundle value `0`. -/
private theorem alg5UnitSteps_zero_phase (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let A := alg5UnitSteps W hn k hk
      (∀ i : Fin n, 0 < W.bundleVal ⟨0, hn⟩ (A.bundle i)) ∨
      ((∀ j : Fin n, j.val < n - 1 → (A.bundle j).card ≤ 1) ∧
        W.bundleVal ⟨0, hn⟩ (A.bundle ⟨n - 1, by omega⟩) = 0)
  | 0, _ => Or.inr ⟨fun _ _ => by simp [alg5UnitSteps], by simp [alg5UnitSteps]⟩
  | k + 1, hk => by
    have ih := alg5UnitSteps_zero_phase W hn k (Nat.le_of_succ_le hk)
    set A := alg5UnitSteps W hn k (Nat.le_of_succ_le hk)
    set g : Fin m := ⟨k, hk⟩
    have hg : g ∉ A.allocatedGoods := by
      rw [alg5UnitSteps_allocatedGoods W hn k (Nat.le_of_succ_le hk)]; dsimp only [g]; omega
    have hg_not (a : Fin n) : g ∉ A.bundle a := fun hm =>
      hg (BundleAllocation.mem_allocatedGoods.2 ⟨a, hm⟩)
    dsimp only [alg5UnitSteps]
    rw [dite_eq_left hg]
    rcases ih with hall_pos | ⟨hcard_lt, hlast0⟩
    · left
      intro i
      by_cases hw0 : W.weight ⟨0, hn⟩ g = 0
      · rw [ite_eq_left hw0]
        rcases eq_or_ne i ⟨n - 1, by omega⟩ with rfl | hne
        · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not _), hw0, add_zero]
          exact hall_pos _
        · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hne]
          exact hall_pos i
      · rw [ite_eq_right hw0]
        rcases eq_or_ne i (minBundleAgent W hn A) with rfl | hne
        · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not _)]
          linarith [hall_pos (minBundleAgent W hn A), W.weight_nonneg ⟨0, hn⟩ g]
        · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hne]
          exact hall_pos i
    · by_cases hw0 : W.weight ⟨0, hn⟩ g = 0
      · rw [ite_eq_left hw0]
        right
        refine ⟨fun j hj => ?_, ?_⟩
        · have hne : j ≠ ⟨n - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hne]
          exact hcard_lt j hj
        · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not _), hw0, add_zero]
          exact hlast0
      · rw [ite_eq_right hw0]
        have hwg_pos : 0 < W.weight ⟨0, hn⟩ g :=
          lt_of_le_of_ne (W.weight_nonneg ⟨0, hn⟩ g) (Ne.symm hw0)
        set t := minBundleAgent W hn A
        have ht0 : W.bundleVal ⟨0, hn⟩ (A.bundle t) = 0 :=
          le_antisymm ((minBundleAgent_le W hn A ⟨n - 1, by omega⟩).trans (le_of_eq hlast0))
            (W.bundleVal_nonneg ⟨0, hn⟩ _)
        by_cases ht_last : t = ⟨n - 1, by omega⟩
        · left
          intro i
          rcases eq_or_ne i t with rfl | hit
          · rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert (hg_not _)]
            linarith [W.bundleVal_nonneg ⟨0, hn⟩ (A.bundle t)]
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hit]
            by_contra hle
            push Not at hle
            have hi0 : W.bundleVal ⟨0, hn⟩ (A.bundle i) = 0 :=
              le_antisymm hle (W.bundleVal_nonneg ⟨0, hn⟩ _)
            have hmin_i : ∀ a : Fin n, W.bundleVal ⟨0, hn⟩ (A.bundle i) ≤
                W.bundleVal ⟨0, hn⟩ (A.bundle a) := fun a =>
              hi0 ▸ W.bundleVal_nonneg ⟨0, hn⟩ (A.bundle a)
            have hti : t ≤ i := minBundleAgent_le_of_eq W hn A hmin_i
            have hlt : i.val < n - 1 := by
              have hne : i ≠ ⟨n - 1, by omega⟩ := ht_last ▸ hit
              have : i.val ≠ n - 1 := fun e => hne (Fin.ext e)
              omega
            have : t.val ≤ i.val := hti
            rw [ht_last] at this
            dsimp at this
            omega
        · right
          have ht_lt : t.val < n - 1 := by
            have : t.val ≠ n - 1 := fun e => ht_last (Fin.ext e)
            omega
          have ht_empty : A.bundle t = ∅ := by
            by_contra hne
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
            have hwx_zero : W.weight ⟨0, hn⟩ x = 0 := by
              have hle : W.weight ⟨0, hn⟩ x ≤ W.bundleVal ⟨0, hn⟩ (A.bundle t) :=
                Finset.single_le_sum (fun y _ => W.weight_nonneg ⟨0, hn⟩ y) hx
              linarith [W.weight_nonneg ⟨0, hn⟩ x]
            have hno_zero : ∀ (r : ℕ) (hr : r ≤ m) (a : Fin n), a.val < n - 1 →
                ∀ y ∈ (alg5UnitSteps W hn r hr).bundle a, 0 < W.weight ⟨0, hn⟩ y := by
              intro r
              induction r with
              | zero => intro _ _ _ y hy; simp [alg5UnitSteps] at hy
              | succ r ihr =>
                intro hr a ha y hy
                set B := alg5UnitSteps W hn r (Nat.le_of_succ_le hr)
                have hgr : (⟨r, hr⟩ : Fin m) ∉ B.allocatedGoods := by
                  rw [alg5UnitSteps_allocatedGoods W hn r (Nat.le_of_succ_le hr)]
                  dsimp only; omega
                dsimp only [alg5UnitSteps] at hy
                rw [dite_eq_left hgr] at hy
                by_cases hwr : W.weight ⟨0, hn⟩ ⟨r, hr⟩ = 0
                · rw [ite_eq_left hwr] at hy
                  have hane : a ≠ ⟨n - 1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  rw [BundleAllocation.giveGood_bundle_of_ne _ _ hgr hane] at hy
                  exact ihr (Nat.le_of_succ_le hr) a ha y hy
                · rw [ite_eq_right hwr] at hy
                  rcases eq_or_ne a (minBundleAgent W hn B) with rfl | hane
                  · rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert] at hy
                    rcases hy with rfl | hyold
                    · exact lt_of_le_of_ne (W.weight_nonneg ⟨0, hn⟩ _) (Ne.symm hwr)
                    · exact ihr (Nat.le_of_succ_le hr) _ ha y hyold
                  · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hgr hane] at hy
                    exact ihr (Nat.le_of_succ_le hr) a ha y hy
            exact (ne_of_gt (hno_zero k (Nat.le_of_succ_le hk) t ht_lt x hx)) hwx_zero
          refine ⟨fun j hj => ?_, ?_⟩
          · rcases eq_or_ne j t with rfl | hjt
            · rw [BundleAllocation.giveGood_bundle_self, ht_empty]
              simp
            · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg hjt]
              exact hcard_lt j hj
          · rw [BundleAllocation.giveGood_bundle_of_ne _ _ hg (Ne.symm ht_last)]
            exact hlast0

/-- **Lemma (`\label{lemma:atefxidenticalvaluation2}`, `main.tex:900-903`)**: whenever some agent
still has cumulative value `0` at round `t` under Algorithm 5, the prefix allocation at round `t`
is exact `EFX`. -/
theorem alg5Alloc_isEFX_of_exists_zero_val {I : TemporalInstance n m T ℝ} (hn : 0 < n)
    (hid : I.IsIdenticalValuation) (t : Fin T)
    (hz : ∃ i : Fin n, I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) = 0) :
    IsEFX I.val (I.prefixAlloc (alg5Alloc I hn) t) := by
  have hid' := (TemporalInstance.isIdenticalValuation_iff I).1 hid
  obtain ⟨k, hk, hpref⟩ := alg5Alloc_prefix_eq_step I hn t
  let U := toUnitRoundInstance I
  have hval_eq (a b : Fin n) (S : Finset (Fin m)) :
      I.val.bundleVal a (S.map (unitRoundEquiv I).toEmbedding) = U.val.bundleVal b S := by
    rw [bundleVal_map_unitRoundEquiv]
    exact Finset.sum_congr rfl fun x _ => hid' (unitRoundEquiv I x) a b
  have hnot_all_pos : ¬ ∀ i : Fin n,
      0 < U.val.bundleVal ⟨0, hn⟩ ((alg5UnitSteps U.val hn k hk).bundle i) := by
    intro hall
    obtain ⟨i, hi⟩ := hz
    rw [hpref, reindexAlloc_bundle, hval_eq i ⟨0, hn⟩] at hi
    exact ne_of_gt (hall i) hi
  obtain ⟨hcard_lt, hlast0⟩ := (alg5UnitSteps_zero_phase U.val hn k hk).resolve_left hnot_all_pos
  intro i j g hg
  simp only [AdditiveValuation.toMonotoneValuation_val]
  rw [hpref, reindexAlloc_bundle] at hg ⊢
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
  have hsdiff : ((alg5UnitSteps U.val hn k hk).bundle j).map (unitRoundEquiv I).toEmbedding \
      {(unitRoundEquiv I).toEmbedding x} =
      (((alg5UnitSteps U.val hn k hk).bundle j) \ {x}).map (unitRoundEquiv I).toEmbedding := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hne⟩
      exact ⟨a, ⟨ha, fun h => hne (congrArg (unitRoundEquiv I) h)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun h => hne ((unitRoundEquiv I).injective h)⟩
  rw [hsdiff, reindexAlloc_bundle, hval_eq i ⟨0, hn⟩, hval_eq i ⟨0, hn⟩]
  by_cases hj : j.val < n - 1
  · have hle1 := hcard_lt j hj
    have hcard_eq1 : ((alg5UnitSteps U.val hn k hk).bundle j).card = 1 :=
      le_antisymm hle1 (Finset.card_pos.2 ⟨x, hx⟩)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hcard_eq1
    have hxy : x = y := by rw [hy, Finset.mem_singleton] at hx; exact hx
    rw [hy, hxy, Finset.sdiff_self, AdditiveValuation.bundleVal_empty]
    exact U.val.bundleVal_nonneg ⟨0, hn⟩ _
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    have hmono : U.val.bundleVal ⟨0, hn⟩
        ((alg5UnitSteps U.val hn k hk).bundle ⟨n - 1, by omega⟩ \ {x}) ≤
        U.val.bundleVal ⟨0, hn⟩ ((alg5UnitSteps U.val hn k hk).bundle ⟨n - 1, by omega⟩) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
        U.val.weight_nonneg ⟨0, hn⟩ _
    rw [hlast0] at hmono
    exact hmono.trans (U.val.bundleVal_nonneg ⟨0, hn⟩ _)

/-- **Positive-only correctness of Algorithm 5**: when every good has strictly positive value,
Algorithm 5 indeed outputs a complete `(minPosWeight / maxWeight)`-TEFX allocation. -/
theorem alg5Alloc_isAlphaTEFX_of_pos {I : TemporalInstance n m T ℝ} (hn : 0 < n)
    (hid : I.IsIdenticalValuation) (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g)
    (hall : ∀ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) :
    I.IsAlphaTEFX (minPosWeight I hn hpos / maxWeight I hn hpos) (alg5Alloc I hn) := by
  have hid' := (TemporalInstance.isIdenticalValuation_iff I).1 hid
  set m₀ := minPosWeight I hn hpos
  set M := maxWeight I hn hpos
  have hm₀_pos : 0 < m₀ := minPosWeight_pos I hn hpos
  have hM_pos : 0 < M := maxWeight_pos I hn hpos
  have hm₀_le_M : m₀ ≤ M := minPosWeight_le_maxWeight I hn hpos
  have hα_le1 : m₀ / M ≤ 1 := (div_le_one hM_pos).2 hm₀_le_M
  rw [TemporalInstance.isAlphaTEFX_iff]
  intro t
  by_cases hz : ∃ i : Fin n, I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) = 0
  · have hEFX := alg5Alloc_isEFX_of_exists_zero_val hn hid t hz
    rw [isAlphaEFX_iff]
    intro i j g hg
    have hle := hEFX i j g hg
    simp only [AdditiveValuation.toMonotoneValuation_val] at hle
    have hnn := I.val.bundleVal_nonneg i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j \ {g})
    have hmul : (m₀ / M) * I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j \ {g}) ≤
        1 * I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j \ {g}) :=
      mul_le_mul_of_nonneg_right hα_le1 hnn
    linarith
  · push Not at hz
    rw [isAlphaEFX_iff]
    intro i j g hg
    have hvi_pos : 0 < I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) :=
      lt_of_le_of_ne (I.val.bundleVal_nonneg i _) (Ne.symm (hz i))
    have hbi_ne : ((I.prefixAlloc (alg5Alloc I hn) t).bundle i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, AdditiveValuation.bundleVal_empty] at hvi_pos
      exact lt_irrefl 0 hvi_pos
    obtain ⟨gᵢ, hgᵢ⟩ := hbi_ne
    have hvi_ge_m₀ : m₀ ≤ I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) := by
      have h1 : m₀ ≤ I.val.weight i gᵢ := by
        rw [hid' gᵢ i ⟨0, hn⟩]
        exact minPosWeight_le I hn hpos (hall gᵢ)
      exact h1.trans (Finset.single_le_sum (fun x _ => I.val.weight_nonneg i x) hgᵢ)
    have hwg_ge_m₀ : m₀ ≤ I.val.weight i g := by
      rw [hid' g i ⟨0, hn⟩]
      exact minPosWeight_le I hn hpos (hall g)
    have hdiff := (abs_le.1 (alg5Alloc_diff_le_maxWeight hn hid hpos t j i)).2
    have hsame_j : I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j) =
        I.val.bundleVal j ((I.prefixAlloc (alg5Alloc I hn) t).bundle j) :=
      Finset.sum_congr rfl fun x _ => hid' x i j
    have hadd := I.val.bundleVal_sdiff_singleton_add (i := i) hg
    have hrem_le : I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j \ {g}) ≤
        I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) + (M - m₀) := by
      linarith
    have hnonneg : 0 ≤ (M - m₀) *
        (I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) - m₀) :=
      mul_nonneg (by linarith) (by linarith)
    have hmul_le : m₀ * I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j \ {g}) ≤
        M * I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) := by
      have h1 : m₀ * I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle j \ {g}) ≤
          m₀ * (I.val.bundleVal i ((I.prefixAlloc (alg5Alloc I hn) t).bundle i) + (M - m₀)) :=
        mul_le_mul_of_nonneg_left hrem_le (le_of_lt hm₀_pos)
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    linarith

/-- Concrete 2-agent, 4-round identical-valuation counterexample to Algorithm 5 when zero-valued
goods are allowed: unit-round weights `[0, 101, 100, 1000]`. -/
def alg5Counterexample : TemporalInstance 2 4 4 ℝ where
  val :=
    { weight := fun _ g =>
        match g.val with
        | 0 => 0
        | 1 => 101
        | 2 => 100
        | _ => 1000
      weight_nonneg := fun _ g => by
        fin_cases g <;> norm_num }
  arrival g := g

theorem alg5Counterexample_isIdenticalValuation : alg5Counterexample.IsIdenticalValuation := by
  rw [TemporalInstance.isIdenticalValuation_iff]
  intro _ _ _; rfl

theorem alg5Counterexample_exists_pos :
    ∃ g : Fin 4, 0 < alg5Counterexample.val.weight ⟨0, by decide⟩ g :=
  ⟨1, by norm_num [alg5Counterexample]⟩

theorem alg5Counterexample_minPosWeight :
    minPosWeight alg5Counterexample (by decide) alg5Counterexample_exists_pos = 100 := by
  apply le_antisymm
  · exact minPosWeight_le alg5Counterexample (by decide) alg5Counterexample_exists_pos (g := 2)
      (by norm_num [alg5Counterexample])
  · unfold minPosWeight
    apply Finset.le_min'
    intro y hy
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    have hgpos := (Finset.mem_filter.1 hg).2
    fin_cases g
    · norm_num [alg5Counterexample] at hgpos
    · norm_num [alg5Counterexample]
    · norm_num [alg5Counterexample]
    · norm_num [alg5Counterexample]

theorem alg5Counterexample_maxWeight :
    maxWeight alg5Counterexample (by decide) alg5Counterexample_exists_pos = 1000 := by
  apply le_antisymm
  · unfold maxWeight
    apply Finset.max'_le
    intro y hy
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
    fin_cases g <;> norm_num [alg5Counterexample]
  · exact le_maxWeight alg5Counterexample (by decide) alg5Counterexample_exists_pos 3

private theorem alg5Counterexample_unitRoundEquiv :
    unitRoundEquiv alg5Counterexample = Equiv.refl (Fin 4) := by
  let I := alg5Counterexample
  have hstrict : StrictMono (unitRoundEquiv I) := fun a b hab => by
    have hle : I.arrival (unitRoundEquiv I a) ≤ I.arrival (unitRoundEquiv I b) :=
      arrival_unitRoundEquiv_mono I (le_of_lt hab)
    have hne : unitRoundEquiv I a ≠ unitRoundEquiv I b :=
      fun h => ne_of_lt hab ((unitRoundEquiv I).injective h)
    exact lt_of_le_of_ne hle hne
  have h01 : (unitRoundEquiv I 0).val < (unitRoundEquiv I 1).val := hstrict (by decide)
  have h12 : (unitRoundEquiv I 1).val < (unitRoundEquiv I 2).val := hstrict (by decide)
  have h23 : (unitRoundEquiv I 2).val < (unitRoundEquiv I 3).val := hstrict (by decide)
  have h3lt : (unitRoundEquiv I 3).val < 4 := (unitRoundEquiv I 3).isLt
  have hfin4 (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    rcases x with ⟨v, hv⟩
    rcases Nat.eq_zero_or_pos v with rfl | h1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h1e | h2
      · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with h2e | h3
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp; omega))))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp; omega))))
  ext g
  rcases hfin4 g with rfl | rfl | rfl | rfl
  · change (unitRoundEquiv I 0).val = 0; omega
  · change (unitRoundEquiv I 1).val = 1; omega
  · change (unitRoundEquiv I 2).val = 2; omega
  · change (unitRoundEquiv I 3).val = 3; omega

private theorem alg5Counterexample_unitSteps_eval (hn : 0 < 2) :
    let W := alg5Counterexample.val
    let A := alg5UnitSteps W hn 4 le_rfl
    (0 : Fin 4) ∈ A.bundle 1 ∧ W.bundleVal 0 (A.bundle 0) = 101 ∧
      W.bundleVal 0 (A.bundle 1) = 1100 := by
  let I := alg5Counterexample
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
    rcases x with ⟨v, hv⟩
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (Fin.ext (by dsimp; omega))
  have hs1 : alg5UnitSteps I.val hn 1 (by decide) =
      BundleAllocation.empty.giveGood 1 0 (by simp) := by
    rw [alg5UnitSteps_succ]
    have hw0 : I.val.weight ⟨0, hn⟩ ⟨0, by decide⟩ = 0 := rfl
    rw [ite_eq_left hw0]; rfl
  have hmin1 : minBundleAgent I.val hn (alg5UnitSteps I.val hn 1 (by decide)) = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    apply minBundleAgent_le_of_eq
    intro k
    rw [hs1]
    rcases hfin2 k with rfl | rfl
    · exact le_rfl
    · simp [BundleAllocation.giveGood_bundle_self, BundleAllocation.giveGood_bundle_of_ne,
        I, alg5Counterexample, AdditiveValuation.bundleVal]
  have hs2 : alg5UnitSteps I.val hn 2 (by decide) =
      (alg5UnitSteps I.val hn 1 (by decide)).giveGood 0 1
        (by rw [alg5UnitSteps_allocatedGoods]; decide) := by
    rw [alg5UnitSteps_succ]
    have hw1 : I.val.weight ⟨0, hn⟩ ⟨1, by decide⟩ ≠ 0 := by
      norm_num [I, alg5Counterexample]
    rw [ite_eq_right hw1, hmin1]; rfl
  have hval2_0 : I.val.bundleVal 0 ((alg5UnitSteps I.val hn 2 (by decide)).bundle 0) = 101 := by
    rw [hs2, BundleAllocation.giveGood_bundle_self, hs1,
      BundleAllocation.giveGood_bundle_of_ne _ _ _ (by decide)]
    simp [I, alg5Counterexample, AdditiveValuation.bundleVal]
  have hval2_1 : I.val.bundleVal 0 ((alg5UnitSteps I.val hn 2 (by decide)).bundle 1) = 0 := by
    rw [hs2, BundleAllocation.giveGood_bundle_of_ne _ _ _ (by decide), hs1,
      BundleAllocation.giveGood_bundle_self]
    simp [I, alg5Counterexample, AdditiveValuation.bundleVal]
  have hmin2 : minBundleAgent I.val hn (alg5UnitSteps I.val hn 2 (by decide)) = 1 := by
    have hle := minBundleAgent_le I.val hn (alg5UnitSteps I.val hn 2 (by decide)) 1
    generalize hm2 : minBundleAgent I.val hn (alg5UnitSteps I.val hn 2 (by decide)) = m2 at hle ⊢
    rcases hfin2 m2 with rfl | rfl
    · change I.val.bundleVal 0 _ ≤ I.val.bundleVal 0 _ at hle
      rw [hval2_0, hval2_1] at hle; linarith
    · rfl
  have hs3 : alg5UnitSteps I.val hn 3 (by decide) =
      (alg5UnitSteps I.val hn 2 (by decide)).giveGood 1 2
        (by rw [alg5UnitSteps_allocatedGoods]; decide) := by
    rw [alg5UnitSteps_succ]
    have hw2 : I.val.weight ⟨0, hn⟩ ⟨2, by decide⟩ ≠ 0 := by
      norm_num [I, alg5Counterexample]
    rw [ite_eq_right hw2, hmin2]; rfl
  have hval3_0 : I.val.bundleVal 0 ((alg5UnitSteps I.val hn 3 (by decide)).bundle 0) = 101 := by
    rw [hs3, BundleAllocation.giveGood_bundle_of_ne _ _ _ (by decide), hval2_0]
  have hval3_1 : I.val.bundleVal 0 ((alg5UnitSteps I.val hn 3 (by decide)).bundle 1) = 100 := by
    rw [hs3, BundleAllocation.giveGood_bundle_self, I.val.bundleVal_insert
      (fun hm => by have := BundleAllocation.mem_allocatedGoods.2 ⟨1, hm⟩
                    rw [alg5UnitSteps_allocatedGoods] at this; exact absurd this (by decide)),
      hval2_1]
    norm_num [I, alg5Counterexample]
  have hmin3 : minBundleAgent I.val hn (alg5UnitSteps I.val hn 3 (by decide)) = 1 := by
    have hle := minBundleAgent_le I.val hn (alg5UnitSteps I.val hn 3 (by decide)) 1
    generalize hm3 : minBundleAgent I.val hn (alg5UnitSteps I.val hn 3 (by decide)) = m3 at hle ⊢
    rcases hfin2 m3 with rfl | rfl
    · change I.val.bundleVal 0 _ ≤ I.val.bundleVal 0 _ at hle
      rw [hval3_0, hval3_1] at hle; linarith
    · rfl
  have hs4 : alg5UnitSteps I.val hn 4 le_rfl =
      (alg5UnitSteps I.val hn 3 (by decide)).giveGood 1 3
        (by rw [alg5UnitSteps_allocatedGoods]; decide) := by
    rw [alg5UnitSteps_succ]
    have hw3 : I.val.weight ⟨0, hn⟩ ⟨3, by decide⟩ ≠ 0 := by
      norm_num [I, alg5Counterexample]
    rw [ite_eq_right hw3, hmin3]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs4, BundleAllocation.giveGood_bundle_self]
    refine Finset.mem_insert_of_mem ?_
    rw [hs3, BundleAllocation.giveGood_bundle_self]
    refine Finset.mem_insert_of_mem ?_
    rw [hs2, BundleAllocation.giveGood_bundle_of_ne _ _ _ (by decide), hs1,
      BundleAllocation.giveGood_bundle_self]
    exact Finset.mem_insert_self 0 _
  · rw [hs4, BundleAllocation.giveGood_bundle_of_ne _ _ _ (by decide), hval3_0]
  · rw [hs4, BundleAllocation.giveGood_bundle_self, I.val.bundleVal_insert
      (fun hm => by have := BundleAllocation.mem_allocatedGoods.2 ⟨1, hm⟩
                    rw [alg5UnitSteps_allocatedGoods] at this; exact absurd this (by decide)),
      hval3_1]
    norm_num [I, alg5Counterexample]

private theorem alg5Counterexample_prefix3 (hn : 0 < 2) :
    alg5Counterexample.prefixAlloc (alg5Alloc alg5Counterexample hn) 3 =
      alg5UnitSteps alg5Counterexample.val hn 4 le_rfl := by
  let I := alg5Counterexample
  have heq_id : unitRoundEquiv I = Equiv.refl (Fin 4) := alg5Counterexample_unitRoundEquiv
  have hU_eq : (toUnitRoundInstance I).val = I.val := by
    have hw : (toUnitRoundInstance I).val.weight = I.val.weight := by
      funext a g
      change I.val.weight a (unitRoundEquiv I g) = I.val.weight a g
      rw [heq_id]; rfl
    cases h1 : (toUnitRoundInstance I).val with
    | mk w1 p1 =>
      cases h2 : I.val with
      | mk w2 p2 =>
        rw [h1, h2] at hw
        dsimp only at hw
        subst hw
        rfl
  have hp3 : I.prefixGoods 3 = Finset.univ := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.mem_univ, iff_true, I, alg5Counterexample]
    exact Fin.le_iff_val_le_val.2 (by omega)
  ext k g
  rw [TemporalInstance.prefixAlloc_bundle, hp3, Finset.inter_univ, alg5Alloc,
    mem_pullBackUnitRoundAlloc_bundle, heq_id, Equiv.refl_symm, Equiv.refl_apply,
    alg5UnitAlloc, hU_eq]

/-- **Refutation of Algorithm 5 in the presence of
zero-valued goods**: on `alg5Counterexample` (`[0, 101, 100, 1000]`), Algorithm 5 allocates
`A₀ = {g₁}` (value `101`) and `A₁ = {g₀, g₂, g₃}` (value `1100`), so removing `g₀` (value `0`)
leaves `1100`, violating `(100 / 1000)`-EFX because `(100 / 1000) * 1100 = 110 > 101`. -/
theorem alg5_not_alphaTEFX_counterexample :
    let I := alg5Counterexample
    let α := minPosWeight I (by decide) alg5Counterexample_exists_pos /
      maxWeight I (by decide) alg5Counterexample_exists_pos
    I.IsIdenticalValuation ∧ α = 100 / 1000 ∧
      ¬ I.IsAlphaTEFX α (alg5Alloc I (by decide)) := by
  let I := alg5Counterexample
  have hα : minPosWeight I (by decide) alg5Counterexample_exists_pos /
      maxWeight I (by decide) alg5Counterexample_exists_pos = 100 / 1000 := by
    rw [alg5Counterexample_minPosWeight, alg5Counterexample_maxWeight]
  refine ⟨alg5Counterexample_isIdenticalValuation, hα, ?_⟩
  rw [hα, TemporalInstance.isAlphaTEFX_iff]
  intro hTEFX
  have hEFX3_all := (isAlphaEFX_iff _ _ _).1 (hTEFX 3)
  rw [alg5Counterexample_prefix3] at hEFX3_all
  obtain ⟨hg0, hval0, hval1⟩ := alg5Counterexample_unitSteps_eval _
  have hEFX3 := hEFX3_all 0 1 0 hg0
  have hadd := I.val.bundleVal_sdiff_singleton_add (i := 0) hg0
  have hw0 : I.val.weight 0 0 = 0 := rfl
  linarith

end Algorithm5

/-! ### Part 3: Repaired Linear-Time Algorithm & Theorem 5 -/

section Theorem5

variable {n m T : ℕ}

/-- Exact count of integers `r < q` satisfying `r % n = k` for `k < n`:
`q / n + (if k < q % n then 1 else 0)`. -/
theorem card_range_filter_mod_eq {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) (q : ℕ) :
    ((Finset.range q).filter fun r => r % n = k).card =
      q / n + if k < q % n then 1 else 0 := by
  symm
  rw [← Finset.card_range (q / n + if k < q % n then 1 else 0)]
  refine Finset.card_bij (fun a _ => a * n + k) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
    · have hdm : (q / n) * n + q % n = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q n
      by_cases hlt : k < q % n
      · rw [ite_eq_left hlt] at ha
        have ha_le : a ≤ q / n := Nat.le_of_lt_succ ha
        rcases eq_or_lt_of_le ha_le with rfl | hal
        · omega
        · have hmul : (a + 1) * n ≤ (q / n) * n := Nat.mul_le_mul_right n hal
          have hs : (a + 1) * n = a * n + n := Nat.succ_mul a n
          omega
      · rw [ite_eq_right hlt] at ha
        have hmul : (a + 1) * n ≤ (q / n) * n := Nat.mul_le_mul_right n ha
        have hs : (a + 1) * n = a * n + n := Nat.succ_mul a n
        omega
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
  · intro a₁ _ a₂ _ h
    have hmul : a₁ * n = a₂ * n := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right hn hmul
  · intro r hr
    obtain ⟨hrq, hrmod⟩ := Finset.mem_filter.1 hr
    rw [Finset.mem_range] at hrq
    have hdm_r : (r / n) * n + r % n = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r n
    have hdm_q : (q / n) * n + q % n = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q n
    have hmod_lt : q % n < n := Nat.mod_lt q hn
    refine ⟨r / n, Finset.mem_range.2 ?_, by omega⟩
    by_cases hlt : k < q % n
    · rw [ite_eq_left hlt]
      by_contra hge
      push Not at hge
      have hmul : (q / n + 1) * n ≤ (r / n) * n := Nat.mul_le_mul_right n hge
      nlinarith
    · rw [ite_eq_right hlt]
      by_contra hge
      push Not at hge
      have hmul : (q / n) * n ≤ (r / n) * n := Nat.mul_le_mul_right n hge
      nlinarith

/-- Unit-round core of the repaired linear-time algorithm for **Theorem 5**: assigns zero-valued
goods to agent `n - 1` and strictly positive goods cyclically (`0, 1, …, n - 1`) in index order. -/
noncomputable def identicalValUnitAlloc (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  BundleAllocation.ofAssignment fun g : Fin m =>
    if W.weight ⟨0, hn⟩ g = 0 then
      ⟨n - 1, by omega⟩
    else
      let r : ℕ :=
        (Finset.univ.filter fun g' : Fin m =>
          0 < W.weight ⟨0, hn⟩ g' ∧ g'.val < g.val).card
      ⟨r % n, Nat.mod_lt r hn⟩

/-- Repaired linear-time algorithm for **Theorem 5**:
assigns every zero-valued good to agent `n - 1` and assigns strictly positive goods cyclically
(`0, 1, …, n - 1`) in arrival order (`unitRoundEquiv I`). -/
noncomputable def identicalValAlphaTEFXAlloc (I : TemporalInstance n m T ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  pullBackUnitRoundAlloc I (identicalValUnitAlloc (toUnitRoundInstance I).val hn)

theorem isComplete_identicalValAlphaTEFXAlloc (I : TemporalInstance n m T ℝ) (hn : 0 < n) :
    (identicalValAlphaTEFXAlloc I hn).IsComplete :=
  isComplete_pullBackUnitRoundAlloc I (BundleAllocation.isComplete_ofAssignment _)

/-- Correctness of the repaired linear-time algorithm: produces a complete
`(minPosWeight / maxWeight)`-TEFX allocation for every identical-valuation instance with at least
one positive-valued good (including instances with arbitrary zero-valued goods). -/
theorem isAlphaTEFX_identicalValAlphaTEFXAlloc {I : TemporalInstance n m T ℝ} (hn : 0 < n)
    (hid : I.IsIdenticalValuation) (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) :
    I.IsAlphaTEFX (minPosWeight I hn hpos / maxWeight I hn hpos)
      (identicalValAlphaTEFXAlloc I hn) := by
  apply isAlphaTEFX_pullBackUnitRoundAlloc I
  set U := toUnitRoundInstance I
  have hidU : ∀ (x : Fin m) (a b : Fin n), U.val.weight a x = U.val.weight b x :=
    (TemporalInstance.isIdenticalValuation_iff U).1 (toUnitRoundInstance_isIdenticalValuation hid)
  set m₀ := minPosWeight I hn hpos
  set M := maxWeight I hn hpos
  have hm₀_pos : 0 < m₀ := minPosWeight_pos I hn hpos
  have hM_pos : 0 < M := maxWeight_pos I hn hpos
  have hm₀_le (x : Fin m) (hx : 0 < U.val.weight ⟨0, hn⟩ x) : m₀ ≤ U.val.weight ⟨0, hn⟩ x :=
    minPosWeight_le I hn hpos hx
  have hle_M (x : Fin m) : U.val.weight ⟨0, hn⟩ x ≤ M :=
    le_maxWeight I hn hpos (unitRoundEquiv I x)
  let A := identicalValUnitAlloc U.val hn
  let posRank (g : Fin m) : ℕ :=
    (Finset.univ.filter fun g' : Fin m => 0 < U.val.weight ⟨0, hn⟩ g' ∧ g'.val < g.val).card
  rw [TemporalInstance.isAlphaTEFX_iff]
  intro t
  rw [isAlphaEFX_iff]
  intro i j g hg
  let Pset : Finset (Fin m) := (U.prefixGoods t).filter fun x => 0 < U.val.weight ⟨0, hn⟩ x
  let P : ℕ := Pset.card
  have hrank_lt : ∀ x ∈ Pset, posRank x < P := fun x hx => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy => ?_, fun heq => ?_⟩
    · obtain ⟨hy_pos, hy_lt⟩ := (Finset.mem_filter.1 hy).2
      refine Finset.mem_filter.2 ⟨?_, hy_pos⟩
      have hx_t : x.val ≤ t.val :=
        (TemporalInstance.mem_prefixGoods U t x).1 (Finset.mem_filter.1 hx).1
      exact (TemporalInstance.mem_prefixGoods U t y).2 (by change y.val ≤ t.val; omega)
    · have hnot : x ∉ Finset.univ.filter (fun g' : Fin m =>
          0 < U.val.weight ⟨0, hn⟩ g' ∧ g'.val < x.val) := by simp
      exact hnot (heq ▸ hx)
  have hrank_inj : Set.InjOn posRank (Pset : Set (Fin m)) := by
    intro x hx y hy hxy
    by_contra hne
    have hneq_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
    have hlt_lt : ∀ a b : Fin m, a ∈ Pset → b ∈ Pset → a.val < b.val → posRank a < posRank b := by
      intro a b ha _ hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · obtain ⟨hzp, hza⟩ := (Finset.mem_filter.1 hz).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ z, hzp, lt_trans hza hab⟩
      · have ha_in : a ∈ Finset.univ.filter (fun g' : Fin m =>
            0 < U.val.weight ⟨0, hn⟩ g' ∧ g'.val < b.val) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ a, (Finset.mem_filter.1 ha).2, hab⟩
        have ha_not : a ∉ Finset.univ.filter (fun g' : Fin m =>
            0 < U.val.weight ⟨0, hn⟩ g' ∧ g'.val < a.val) := by simp
        exact ha_not (heq ▸ ha_in)
    rcases lt_or_gt_of_ne hneq_val with hlt | hgt
    · exact ne_of_lt (hlt_lt x y hx hy hlt) hxy
    · exact ne_of_gt (hlt_lt y x hy hx hgt) hxy
  have hrank_img : Pset.image posRank = Finset.range P :=
    Finset.eq_of_subset_of_card_le
      (fun r hr => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
                      exact Finset.mem_range.2 (hrank_lt x hx))
      (by rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj])
  let posHeld (k : Fin n) : Finset (Fin m) :=
    ((U.prefixAlloc A t).bundle k).filter fun x => 0 < U.val.weight ⟨0, hn⟩ x
  have hposHeld_card (k : Fin n) :
      (posHeld k).card = P / n + if k.val < P % n then 1 else 0 := by
    have hbij : (posHeld k).image posRank = (Finset.range P).filter fun r => r % n = k.val := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hxA, hxpos⟩ := Finset.mem_filter.1 hx
        rw [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter] at hxA
        have hxP : x ∈ Pset := Finset.mem_filter.2 ⟨hxA.2, hxpos⟩
        have hmemA := BundleAllocation.mem_ofAssignment.1 hxA.1
        rw [ite_eq_right (ne_of_gt hxpos)] at hmemA
        exact ⟨hrank_lt x hxP, congrArg Fin.val hmemA⟩
      · rintro ⟨hrP, hrmod⟩
        have hr_in : r ∈ Pset.image posRank := hrank_img ▸ Finset.mem_range.2 hrP
        obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.1 hr_in
        obtain ⟨hxt, hxpos⟩ := Finset.mem_filter.1 hxP
        refine ⟨x, Finset.mem_filter.2 ⟨?_, hxpos⟩, rfl⟩
        rw [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter]
        refine ⟨BundleAllocation.mem_ofAssignment.2 ?_, hxt⟩
        rw [ite_eq_right (ne_of_gt hxpos)]
        exact Fin.ext hrmod
    rw [← card_range_filter_mod_eq hn k.isLt P, ← hbij, Finset.card_image_of_injOn]
    exact hrank_inj.mono fun x hx => by
      obtain ⟨hxA, hxpos⟩ := Finset.mem_filter.1 hx
      rw [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter] at hxA
      exact Finset.mem_filter.2 ⟨hxA.2, hxpos⟩
  have hvi_lb : ((posHeld i).card : ℝ) * m₀ ≤ U.val.bundleVal i ((U.prefixAlloc A t).bundle i) := by
    calc ((posHeld i).card : ℝ) * m₀
        = ∑ _x ∈ posHeld i, m₀ := by simp
      _ ≤ ∑ x ∈ posHeld i, U.val.weight i x := Finset.sum_le_sum fun x hx => by
          rw [hidU x i ⟨0, hn⟩]
          exact hm₀_le x (Finset.mem_filter.1 hx).2
      _ ≤ U.val.bundleVal i ((U.prefixAlloc A t).bundle i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            U.val.weight_nonneg i _
  have hvj_ub : U.val.bundleVal i ((U.prefixAlloc A t).bundle j \ {g}) ≤
      ((posHeld i).card : ℝ) * M := by
    have hsum_pos (S : Finset (Fin m)) :
        U.val.bundleVal i S =
          ∑ x ∈ S.filter (fun y => 0 < U.val.weight ⟨0, hn⟩ y), U.val.weight i x := by
      rw [AdditiveValuation.bundleVal,
        ← Finset.sum_filter_add_sum_filter_not S (fun y => 0 < U.val.weight ⟨0, hn⟩ y)]
      have hz : ∑ x ∈ S.filter (fun y => ¬ 0 < U.val.weight ⟨0, hn⟩ y), U.val.weight i x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [hidU x i ⟨0, hn⟩]
          exact le_antisymm (not_lt.1 (Finset.mem_filter.1 hx).2) (U.val.weight_nonneg ⟨0, hn⟩ x)
      rw [hz, add_zero]
    rw [hsum_pos]
    set Spos := ((U.prefixAlloc A t).bundle j \ {g}).filter fun y => 0 < U.val.weight ⟨0, hn⟩ y
    have hcard_le : Spos.card ≤ (posHeld i).card := by
      by_cases hj_last : j = ⟨n - 1, by omega⟩
      · have hsub : Spos ⊆ posHeld j := fun x hx => by
          obtain ⟨hxs, hxpos⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hxs).1, hxpos⟩
        have h1 : Spos.card ≤ (posHeld j).card := Finset.card_le_card hsub
        rw [hposHeld_card j, hj_last] at h1
        rw [hposHeld_card i]
        have hmod_lt : P % n < n := Nat.mod_lt P hn
        have hnot_lt : ¬ (n - 1 < P % n) := by omega
        dsimp only at h1
        rw [ite_eq_right hnot_lt] at h1
        omega
      · have hg_pos : 0 < U.val.weight ⟨0, hn⟩ g := by
          rw [TemporalInstance.prefixAlloc_bundle, Finset.mem_inter] at hg
          have hmemA := BundleAllocation.mem_ofAssignment.1 hg.1
          by_contra hle
          have hw0 : U.val.weight ⟨0, hn⟩ g = 0 :=
            le_antisymm (not_lt.1 hle) (U.val.weight_nonneg ⟨0, hn⟩ g)
          rw [ite_eq_left hw0] at hmemA
          exact hj_last hmemA.symm
        have hSpos_eq : Spos = posHeld j \ {g} := by
          ext x
          simp only [Spos, posHeld, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
          tauto
        have hg_in : g ∈ posHeld j := Finset.mem_filter.2 ⟨hg, hg_pos⟩
        have hpos_j : 0 < (posHeld j).card := Finset.card_pos.2 ⟨g, hg_in⟩
        rw [hposHeld_card j] at hpos_j
        rw [hSpos_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg_in),
          Finset.card_singleton, hposHeld_card j, hposHeld_card i]
        split_ifs at hpos_j ⊢ <;> omega
    calc ∑ x ∈ Spos, U.val.weight i x
        ≤ ∑ _x ∈ Spos, M := Finset.sum_le_sum fun x _ => by rw [hidU x i ⟨0, hn⟩]; exact hle_M x
      _ = (Spos.card : ℝ) * M := by simp
      _ ≤ ((posHeld i).card : ℝ) * M := by
          have hle_r : (Spos.card : ℝ) ≤ ((posHeld i).card : ℝ) := by exact_mod_cast hcard_le
          exact mul_le_mul_of_nonneg_right hle_r (le_of_lt hM_pos)
  calc (m₀ / M) * U.val.bundleVal i ((U.prefixAlloc A t).bundle j \ {g})
      ≤ (m₀ / M) * (((posHeld i).card : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hvj_ub (div_nonneg (le_of_lt hm₀_pos) (le_of_lt hM_pos))
    _ = ((posHeld i).card : ℝ) * m₀ := by
        rw [mul_left_comm, div_mul_cancel₀ _ (ne_of_gt hM_pos)]
    _ ≤ U.val.bundleVal i ((U.prefixAlloc A t).bundle i) := hvi_lb

/-- **Theorem 5 (`\label{thm:atefxidenticalvaluation}`, `main.tex:601-604`)**: under identical
valuations with at least one positive-valued good, a complete
`(min_{v(g) > 0} v(g) / max v(g))`-TEFX allocation exists and is computed in polynomial (linear)
time by `identicalValAlphaTEFXAlloc`. -/
theorem thm_atefxidenticalvaluation {I : TemporalInstance n m T ℝ} (hn : 0 < n)
    (hid : I.IsIdenticalValuation) (hpos : ∃ g : Fin m, 0 < I.val.weight ⟨0, hn⟩ g) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧
      I.IsAlphaTEFX (minPosWeight I hn hpos / maxWeight I hn hpos) A :=
  ⟨identicalValAlphaTEFXAlloc I hn, isComplete_identicalValAlphaTEFXAlloc I hn,
    isAlphaTEFX_identicalValAlphaTEFXAlloc hn hid hpos⟩

/-- Special case of **Theorem 5** (`main.tex:875`): if every good has value `0`, then every
allocation is exact `TEFX`. -/
theorem thm_atefxidenticalvaluation_all_zero {I : TemporalInstance n m T ℝ}
    (hzero : ∀ i g, I.val.weight i g = 0) (A : BundleAllocation n m) :
    I.IsTEFX A := by
  rw [TemporalInstance.isTEFX_iff]
  intro t i j g _
  simp only [AdditiveValuation.toMonotoneValuation_val, AdditiveValuation.bundleVal]
  rw [Finset.sum_eq_zero fun x _ => hzero i x, Finset.sum_eq_zero fun x _ => hzero i x]

/-- **Tightness of Theorem 5 (`\label{thm:atefxidenticalvaluation}`, `main.tex:601-604`, `873`)**:
for any `0 < a ≤ b` and any `α > a / b`, there exists a 2-agent, 3-good, 3-round identical-
valuation instance with `minPosWeight = a` and `maxWeight = b` admitting no complete `α`-TEFX
allocation. -/
theorem thm_atefxidenticalvaluation_tight {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα : a / b < α) :
    ∃ (I : TemporalInstance 2 3 3 ℝ) (hpos : ∃ g : Fin 3, 0 < I.val.weight ⟨0, by decide⟩ g),
      I.IsIdenticalValuation ∧
        minPosWeight I (by decide) hpos = a ∧
        maxWeight I (by decide) hpos = b ∧
        ¬ ∃ A : BundleAllocation 2 3, A.IsComplete ∧ I.IsAlphaTEFX α A := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let I : TemporalInstance 2 3 3 ℝ :=
    { val :=
        { weight := fun _ g => if g.val < 2 then a else b
          weight_nonneg := fun _ g => by split_ifs <;> linarith }
      arrival := fun g => g }
  have hpos : ∃ g : Fin 3, 0 < I.val.weight ⟨0, by decide⟩ g := ⟨0, by simpa [I] using ha⟩
  have hid : I.IsIdenticalValuation := by
    rw [TemporalInstance.isIdenticalValuation_iff]
    intro _ _ _; rfl
  have hmin : minPosWeight I (by decide) hpos = a := by
    apply le_antisymm
    · exact minPosWeight_le I (by decide) hpos (g := 0) (by simpa [I] using ha)
    · unfold minPosWeight
      apply Finset.le_min'
      intro y hy
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      fin_cases g <;> simp [I, hab]
  have hmax : maxWeight I (by decide) hpos = b := by
    apply le_antisymm
    · unfold maxWeight
      apply Finset.max'_le
      intro y hy
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      fin_cases g <;> simp [I, hab]
    · exact le_maxWeight I (by decide) hpos 2
  refine ⟨I, hpos, hid, hmin, hmax, ?_⟩
  rintro ⟨A, hcomp, hTEFX⟩
  rw [TemporalInstance.isAlphaTEFX_iff] at hTEFX
  have hα_pos : 0 < α := lt_trans (div_pos ha hb) hα
  have hmem (g : Fin 3) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨k, hk⟩ := hcomp g
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have hdisj {g : Fin 3} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have hp1 : I.prefixGoods 1 = {0, 1} := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.mem_insert, Finset.mem_singleton, I]
    fin_cases g <;> decide
  have hp2 : I.prefixGoods 2 = Finset.univ := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Finset.mem_univ, iff_true, I]
    fin_cases g <;> decide
  have hdiff_01 : (0 ∈ A.bundle 0 ∧ 1 ∈ A.bundle 1) ∨ (0 ∈ A.bundle 1 ∧ 1 ∈ A.bundle 0) := by
    rcases hmem 0 with h00 | h01 <;> rcases hmem 1 with h10 | h11
    · exfalso
      have h0_in : (0 : Fin 3) ∈ (I.prefixAlloc A 1).bundle 0 := by
        rw [TemporalInstance.prefixAlloc_bundle, hp1]; exact Finset.mem_inter.2 ⟨h00, by decide⟩
      have h1_in : (1 : Fin 3) ∈ (I.prefixAlloc A 1).bundle 0 \ {0} := by
        rw [Finset.mem_sdiff, TemporalInstance.prefixAlloc_bundle, hp1]
        exact ⟨Finset.mem_inter.2 ⟨h10, by decide⟩, by decide⟩
      have hle := (isAlphaEFX_iff _ _ _).1 (hTEFX 1) 1 0 0 h0_in
      have hb1_empty : (I.prefixAlloc A 1).bundle 1 = ∅ := by
        ext x
        simp only [TemporalInstance.prefixAlloc_bundle, hp1, Finset.mem_inter,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hx h01x
        rcases h01x with rfl | rfl
        · exact hdisj h00 hx
        · exact hdisj h10 hx
      rw [hb1_empty, AdditiveValuation.bundleVal_empty] at hle
      have hge : a ≤ I.val.bundleVal 1 ((I.prefixAlloc A 1).bundle 0 \ {0}) :=
        Finset.single_le_sum (fun x _ => I.val.weight_nonneg 1 x) h1_in
      have hpos_prod : 0 < α * I.val.bundleVal 1 ((I.prefixAlloc A 1).bundle 0 \ {0}) :=
        mul_pos hα_pos (lt_of_lt_of_le ha hge)
      linarith
    · exact Or.inl ⟨h00, h11⟩
    · exact Or.inr ⟨h01, h10⟩
    · exfalso
      have h0_in : (0 : Fin 3) ∈ (I.prefixAlloc A 1).bundle 1 := by
        rw [TemporalInstance.prefixAlloc_bundle, hp1]; exact Finset.mem_inter.2 ⟨h01, by decide⟩
      have h1_in : (1 : Fin 3) ∈ (I.prefixAlloc A 1).bundle 1 \ {0} := by
        rw [Finset.mem_sdiff, TemporalInstance.prefixAlloc_bundle, hp1]
        exact ⟨Finset.mem_inter.2 ⟨h11, by decide⟩, by decide⟩
      have hle := (isAlphaEFX_iff _ _ _).1 (hTEFX 1) 0 1 0 h0_in
      have hb0_empty : (I.prefixAlloc A 1).bundle 0 = ∅ := by
        ext x
        simp only [TemporalInstance.prefixAlloc_bundle, hp1, Finset.mem_inter,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hx h01x
        rcases h01x with rfl | rfl
        · exact hdisj hx h01
        · exact hdisj hx h11
      rw [hb0_empty, AdditiveValuation.bundleVal_empty] at hle
      have hge : a ≤ I.val.bundleVal 0 ((I.prefixAlloc A 1).bundle 1 \ {0}) :=
        Finset.single_le_sum (fun x _ => I.val.weight_nonneg 0 x) h1_in
      have hpos_prod : 0 < α * I.val.bundleVal 0 ((I.prefixAlloc A 1).bundle 1 \ {0}) :=
        mul_pos hα_pos (lt_of_lt_of_le ha hge)
      linarith
  have hcontra : ∀ (i j : Fin 2) (g₀ g₁ : Fin 3),
      g₀ ≠ g₁ → g₀ ≠ 2 → g₁ ≠ 2 → g₀.val < 2 → g₁.val < 2 →
      g₀ ∈ A.bundle j → g₁ ∈ A.bundle i → (2 : Fin 3) ∈ A.bundle j → i ≠ j → False := by
    intro i j g₀ g₁ hne01 hne02 hne12 hg0_lt hg1_lt hg0j hg1i h2j hij
    have hg0_in : g₀ ∈ (I.prefixAlloc A 2).bundle j := by
      rw [TemporalInstance.prefixAlloc_bundle, hp2, Finset.inter_univ]; exact hg0j
    have h2_in : (2 : Fin 3) ∈ (I.prefixAlloc A 2).bundle j \ {g₀} := by
      rw [Finset.mem_sdiff, TemporalInstance.prefixAlloc_bundle, hp2, Finset.inter_univ]
      exact ⟨h2j, by simpa using hne02.symm⟩
    have hbi_eq : (I.prefixAlloc A 2).bundle i = {g₁} := by
      ext x
      rw [TemporalInstance.prefixAlloc_bundle, hp2, Finset.inter_univ, Finset.mem_singleton]
      refine ⟨fun hx => ?_, fun h => h ▸ hg1i⟩
      have hx_ne : ∀ y ∈ A.bundle j, x ≠ y := fun y hy e =>
        hij (A.eq_of_mem_bundle (e ▸ hx) hy)
      have hx0 : x ≠ g₀ := hx_ne g₀ hg0j
      have hx2 : x ≠ 2 := hx_ne 2 h2j
      fin_cases x <;> fin_cases g₀ <;> fin_cases g₁ <;> simp_all
    have hle := (isAlphaEFX_iff _ _ _).1 (hTEFX 2) i j g₀ hg0_in
    have hvi : I.val.bundleVal i ((I.prefixAlloc A 2).bundle i) = a := by
      rw [hbi_eq, AdditiveValuation.bundleVal, Finset.sum_singleton]
      simp [I, hg1_lt]
    have hvj : b ≤ I.val.bundleVal i ((I.prefixAlloc A 2).bundle j \ {g₀}) := by
      have hw2 : I.val.weight i 2 = b := by simp [I]
      rw [← hw2]
      exact Finset.single_le_sum (fun x _ => I.val.weight_nonneg i x) h2_in
    have hαb_gt : a < α * b := (div_lt_iff₀ hb).1 hα
    have hmul : α * b ≤ α * I.val.bundleVal i ((I.prefixAlloc A 2).bundle j \ {g₀}) :=
      mul_le_mul_of_nonneg_left hvj (le_of_lt hα_pos)
    linarith
  rcases hdiff_01 with ⟨h00, h11⟩ | ⟨h01, h10⟩ <;> rcases hmem 2 with h20 | h21
  · exact hcontra 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) h00 h11 h20
      (by decide)
  · exact hcontra 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) h11 h00 h21
      (by decide)
  · exact hcontra 1 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) h10 h01 h20
      (by decide)
  · exact hcontra 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) h01 h10 h21
      (by decide)

end Theorem5

/-! ### Part 4: Theorem 6 (`\label{thm:tmmsidenticalvaluation}`, `main.tex:610-613` & A.5) -/

section Theorem6

/-- 2-agent, 3-good, `T`-round (`T ≥ 2`) instance from Appendix A.5 (`main.tex:914`):
`O_0 = {g₀, g₁}` with `v(g₀) = v(g₁) = 1`, `O_t = ∅` for `0 < t < T - 1`, and `O_{T-1} = {g₂}`
with `v(g₂) = 2`. This instance is both identical-valuation and bi-valued (`{1, 2}`). -/
def tmmsIdenticalValInstance (T : ℕ) (hT : 2 ≤ T) : TemporalInstance 2 3 T ℝ where
  val :=
    { weight := fun _ g => if g.val < 2 then 1 else 2
      weight_nonneg := fun _ g => by split_ifs <;> norm_num }
  arrival g := if g.val < 2 then ⟨0, by omega⟩ else ⟨T - 1, by omega⟩

theorem tmmsIdenticalValInstance_isIdenticalValuation (T : ℕ) (hT : 2 ≤ T) :
    (tmmsIdenticalValInstance T hT).IsIdenticalValuation := by
  rw [TemporalInstance.isIdenticalValuation_iff]
  intro _ _ _; rfl

theorem tmmsIdenticalValInstance_isBiValued (T : ℕ) (hT : 2 ≤ T) :
    (tmmsIdenticalValInstance T hT).IsBiValued 1 2 := by
  rw [TemporalInstance.isBiValued_iff]
  refine ⟨by norm_num, by norm_num, fun _ g => ?_⟩
  fin_cases g <;> simp [tmmsIdenticalValInstance]

/-- **Theorem 6 (`\label{thm:tmmsidenticalvaluation}`, `main.tex:610-613`)**: for every `T ≥ 2`,
`tmmsIdenticalValInstance T hT` admits no complete TMMS allocation. -/
theorem not_exists_tmms_tmmsIdenticalValInstance (T : ℕ) (hT : 2 ≤ T) :
    ¬ ∃ A : BundleAllocation 2 3, A.IsComplete ∧
      (tmmsIdenticalValInstance T hT).IsTMMS (by decide) A := by
  let I := tmmsIdenticalValInstance T hT
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
    rcases x with ⟨v, hv⟩
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (Fin.ext (by dsimp; omega))
  rintro ⟨A, hcomp, hTMMS⟩
  rw [TemporalInstance.isTMMS_iff] at hTMMS
  have hfin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
    rcases x with ⟨v, hv⟩
    rcases Nat.eq_zero_or_pos v with rfl | h1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h1eq | h2
      · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
  have hp0 : I.prefixGoods ⟨0, by omega⟩ = {0, 1} := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Fin.le_iff_val_le_val, Finset.mem_insert,
      Finset.mem_singleton, I, tmmsIdenticalValInstance]
    rcases hfin3 g with rfl | rfl | rfl
    · simp
    · simp
    · simp only [Fin.val_two, show ¬ ((2 : ℕ) < 2) by decide, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, or_self, iff_false]
      omega
  have hpLast : I.prefixGoods ⟨T - 1, by omega⟩ = Finset.univ := by
    ext g
    simp only [TemporalInstance.mem_prefixGoods, Fin.le_iff_val_le_val, Finset.mem_univ, iff_true,
      I, tmmsIdenticalValInstance]
    rcases hfin3 g with rfl | rfl | rfl
    · simp
    · simp
    · simp only [Fin.val_two, show ¬ ((2 : ℕ) < 2) by decide, ↓reduceIte]; exact le_rfl
  have hmms0 (i : Fin 2) :
      (1 : ℝ) ≤ maximinShare I.val (by decide) i (I.prefixGoods ⟨0, by omega⟩) := by
    rw [le_maximinShare_iff]
    let B : BundleAllocation 2 3 :=
      I.prefixAlloc (BundleAllocation.ofAssignment fun g => if g = 0 then 0 else 1) ⟨0, by omega⟩
    refine ⟨B, allocatedGoods_restrictAlloc_of_isComplete
      (BundleAllocation.isComplete_ofAssignment _) _, fun k => ?_⟩
    change 1 ≤ I.val.bundleVal i (B.bundle k)
    rcases hfin2 k with rfl | rfl
    · have h0 : (0 : Fin 3) ∈ B.bundle 0 := by
        simp [B, TemporalInstance.prefixAlloc_bundle, hp0, BundleAllocation.mem_ofAssignment]
      have hw : I.val.weight i 0 = 1 := by simp [I, tmmsIdenticalValInstance]
      rw [← hw]
      exact Finset.single_le_sum (fun x _ => I.val.weight_nonneg i x) h0
    · have h1 : (1 : Fin 3) ∈ B.bundle 1 := by
        simp [B, TemporalInstance.prefixAlloc_bundle, hp0, BundleAllocation.mem_ofAssignment]
      have hw : I.val.weight i 1 = 1 := by simp [I, tmmsIdenticalValInstance]
      rw [← hw]
      exact Finset.single_le_sum (fun x _ => I.val.weight_nonneg i x) h1
  have hmmsLast (i : Fin 2) :
      (2 : ℝ) ≤ maximinShare I.val (by decide) i (I.prefixGoods ⟨T - 1, by omega⟩) := by
    rw [le_maximinShare_iff]
    let B : BundleAllocation 2 3 :=
      I.prefixAlloc (BundleAllocation.ofAssignment fun g => if g.val < 2 then 0 else 1)
        ⟨T - 1, by omega⟩
    refine ⟨B, allocatedGoods_restrictAlloc_of_isComplete
      (BundleAllocation.isComplete_ofAssignment _) _, fun k => ?_⟩
    change 2 ≤ I.val.bundleVal i (B.bundle k)
    rcases hfin2 k with rfl | rfl
    · have hB0 : B.bundle 0 = {0, 1} := by
        ext g
        simp only [B, TemporalInstance.prefixAlloc_bundle, hpLast, Finset.inter_univ,
          BundleAllocation.mem_ofAssignment, Finset.mem_insert, Finset.mem_singleton]
        fin_cases g <;> decide
      rw [hB0, AdditiveValuation.bundleVal, Finset.sum_pair (by decide)]
      norm_num [I, tmmsIdenticalValInstance]
    · have hB1 : B.bundle 1 = {2} := by
        ext g
        simp only [B, TemporalInstance.prefixAlloc_bundle, hpLast, Finset.inter_univ,
          BundleAllocation.mem_ofAssignment, Finset.mem_singleton]
        fin_cases g <;> decide
      rw [hB1, AdditiveValuation.bundleVal, Finset.sum_singleton]
      norm_num [I, tmmsIdenticalValInstance]
  have h0_ge (i : Fin 2) : 1 ≤ I.val.bundleVal i ((I.prefixAlloc A ⟨0, by omega⟩).bundle i) :=
    (hmms0 i).trans ((isMMSOn_iff _ _ _ _).1 (hTMMS ⟨0, by omega⟩) i)
  have hLast_ge (i : Fin 2) :
      2 ≤ I.val.bundleVal i ((I.prefixAlloc A ⟨T - 1, by omega⟩).bundle i) :=
    (hmmsLast i).trans ((isMMSOn_iff _ _ _ _).1 (hTMMS ⟨T - 1, by omega⟩) i)
  have hmem (g : Fin 3) : g ∈ A.bundle 0 ∨ g ∈ A.bundle 1 := by
    obtain ⟨k, hk⟩ := hcomp g
    rcases hfin2 k with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  have hdisj {g : Fin 3} (h0 : g ∈ A.bundle 0) (h1 : g ∈ A.bundle 1) : False :=
    absurd (A.eq_of_mem_bundle h0 h1) (by decide)
  have hval_p0 (i : Fin 2) :
      I.val.bundleVal i ((I.prefixAlloc A ⟨0, by omega⟩).bundle i) =
        (if (0 : Fin 3) ∈ A.bundle i then 1 else 0) +
        (if (1 : Fin 3) ∈ A.bundle i then 1 else 0) := by
    have h1 : (I.prefixAlloc A ⟨0, by omega⟩).bundle i =
        ({0, 1} : Finset (Fin 3)).filter (· ∈ A.bundle i) := by
      ext x; rw [TemporalInstance.prefixAlloc_bundle, hp0, Finset.mem_inter, Finset.mem_filter,
        and_comm]
    rw [AdditiveValuation.bundleVal, h1, Finset.sum_filter, Finset.sum_pair (by decide)]
    simp [I, tmmsIdenticalValInstance]
  have hval_pLast (i : Fin 2) :
      I.val.bundleVal i ((I.prefixAlloc A ⟨T - 1, by omega⟩).bundle i) =
        (if (0 : Fin 3) ∈ A.bundle i then 1 else 0) +
        (if (1 : Fin 3) ∈ A.bundle i then 1 else 0) +
        (if (2 : Fin 3) ∈ A.bundle i then 2 else 0) := by
    have h1 : (I.prefixAlloc A ⟨T - 1, by omega⟩).bundle i =
        ({0, 1, 2} : Finset (Fin 3)).filter (· ∈ A.bundle i) := by
      ext x
      rw [TemporalInstance.prefixAlloc_bundle, hpLast, Finset.inter_univ, Finset.mem_filter]
      have : x ∈ ({0, 1, 2} : Finset (Fin 3)) := by fin_cases x <;> decide
      simp [this]
    rw [AdditiveValuation.bundleVal, h1, Finset.sum_filter,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [I, tmmsIdenticalValInstance]
    have hw0 : (if (0 : Fin 3).val < 2 then (1 : ℝ) else 2) = 1 := by norm_num
    have hw1 : (if (1 : Fin 3).val < 2 then (1 : ℝ) else 2) = 1 := by norm_num
    have hw2 : (if (2 : Fin 3).val < 2 then (1 : ℝ) else 2) = 2 := by norm_num
    rw [hw0, hw1, hw2]
    linarith
  have h00 := h0_ge 0
  have h01 := h0_ge 1
  have hl0 := hLast_ge 0
  have hl1 := hLast_ge 1
  rw [hval_p0 0] at h00
  rw [hval_p0 1] at h01
  rw [hval_pLast 0] at hl0
  rw [hval_pLast 1] at hl1
  rcases hmem 0 with g00 | g01 <;> rcases hmem 1 with g10 | g11 <;>
    rcases hmem 2 with g20 | g21
  · have n01 : (0 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g00 x
    have n11 : (1 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g10 x
    simp only [n01, n11, ↓reduceIte] at h01; linarith
  · have n01 : (0 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g00 x
    have n11 : (1 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g10 x
    simp only [n01, n11, ↓reduceIte] at h01; linarith
  · have n01 : (0 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g00 x
    have n21 : (2 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g20 x
    simp only [n01, g11, n21, ↓reduceIte] at hl1; linarith
  · have n10 : (1 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g11
    have n20 : (2 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g21
    simp only [g00, n10, n20, ↓reduceIte] at hl0; linarith
  · have n11 : (1 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g10 x
    have n21 : (2 : Fin 3) ∉ A.bundle 1 := fun x => hdisj g20 x
    simp only [g01, n11, n21, ↓reduceIte] at hl1; linarith
  · have n00 : (0 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g01
    have n20 : (2 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g21
    simp only [n00, g10, n20, ↓reduceIte] at hl0; linarith
  · have n00 : (0 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g01
    have n10 : (1 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g11
    simp only [n00, n10, ↓reduceIte] at h00; linarith
  · have n00 : (0 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g01
    have n10 : (1 : Fin 3) ∉ A.bundle 0 := fun x => hdisj x g11
    simp only [n00, n10, ↓reduceIte] at h00; linarith

/-- **Theorem 6 (`\label{thm:tmmsidenticalvaluation}`, `main.tex:610-613`)**: for every `T ≥ 2`,
there exists a 2-agent identical-valuation temporal fair division instance admitting no complete
TMMS allocation. -/
theorem thm_tmmsidenticalvaluation (T : ℕ) (hT : 2 ≤ T) :
    ∃ (m : ℕ) (I : TemporalInstance 2 m T ℝ),
      I.IsIdenticalValuation ∧
        ¬ ∃ A : BundleAllocation 2 m, A.IsComplete ∧ I.IsTMMS (by decide) A :=
  ⟨3, tmmsIdenticalValInstance T hT, tmmsIdenticalValInstance_isIdenticalValuation T hT,
    not_exists_tmms_tmmsIdenticalValInstance T hT⟩

end Theorem6

end Papers.arxiv_2607_17224

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carfagna, Giovanni Manzini,
   "Solving Square-Submatrix Equation Systems", arXiv:2608.13408,
   https://arxiv.org/abs/2608.13408. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import Papers.arxiv_2608_13408.Defs
public import Papers.arxiv_2608_13408.SpecialDigits
public import Papers.arxiv_2608_13408.MSFReduce
public import Papers.arxiv_2608_13408.Splitting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`Shorten`), Lemma 3, and Theorem 1 (`Solving SSES`)

Formalizes the main recursive shortening algorithm and end-to-end SSES solver of
*Solving Square-Submatrix Equation Systems* (`arXiv:2608.13408`):

* **`WorkCost`**: two-component additive cost monoid `{ splitSteps : ℕ; msfEdges : ℕ }` used with
  `Cslib.Algorithms.Lean.TimeM WorkCost` so every elementary splitting/reduction step is counted
  in `splitSteps` and every edge passed to the four type-`t` MSF calls (`Reduce`) across all
  recursion levels is counted honestly in `msfEdges` (reflecting the paper's delegation of
  linear-time Word-RAM MSF to Fredman–Willard 1994).
* **Algorithm 1 (`alg:shorten`, `main.tex:389-407`) & Lemma 3 (`lemma:shorten`,
  `main.tex:409-430`)**: `shortenM` computes an equivalent `k`-short, `k`-special, type-acyclic
  system `F''` with `splitSteps ≤ 1239516 * (m * n)` and `msfEdges ≤ 78516 * (m * n)`.
* **Theorem 1 (`theorem: main`, `main.tex:201-203, 447-452`)**: `solveSSESM` converts an arbitrary
  system `E` into an equivalent `0`-short, type-acyclic system `E''` (`|E''| ≤ 4 m n`, every
  equation of side `≤ 2`) with `splitSteps ≤ 4 * |E| + 1239516 * (m * n)` and
  `msfEdges ≤ |E| + 78516 * (m * n)`, then builds the symmetric CSR adjacency graph
  `posGraphCSR E''` of `G_{pos}(E'')` with `n = m * n` vertices and `≤ 32 m n` directed arcs and
  extracts a generic solution `compMatrix E''` via `Cslib.Algorithms.WordRAM.DFS.sccProgram`,
  whose Word-RAM runtime is proved unconditionally to be `≤ 256 * (33 * m * n + 1)` instructions
  via `Cslib.Algorithms.WordRAM.DFS.computesListInTime_sccProgram`.

All declarations live in `namespace Papers.arxiv_2608_13408` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_13408

open Finset Cslib.Algorithms.Lean

/-! ## Two-Component Additive Cost Model -/

/-- Additive cost monoid separating elementary non-MSF steps (`splitSteps`) from total edges
passed into `Reduce` / MSF across all calls (`msfEdges`). -/
@[ext]
structure WorkCost where
  /-- Elementary operations in `findSpecialShift`, `SpecialSplit`, `SimpleSplit`, and `Reduce`
  bookkeeping. -/
  splitSteps : ℕ
  /-- Total edges `∑ t : Fin 4, |E_t| = |E|` fed to the four type-`t` MSF calls across all
  `Reduce` invocations. -/
  msfEdges : ℕ
deriving DecidableEq, Repr

instance : Zero WorkCost where
  zero := ⟨0, 0⟩

instance : Add WorkCost where
  add a b := ⟨a.splitSteps + b.splitSteps, a.msfEdges + b.msfEdges⟩

instance : AddCommMonoid WorkCost where
  zero_add a := by ext <;> exact Nat.zero_add _
  add_zero a := by ext <;> exact Nat.add_zero _
  add_assoc a b c := by ext <;> exact Nat.add_assoc _ _ _
  add_comm a b := by ext <;> exact Nat.add_comm _ _
  nsmul := nsmulRec

@[simp] theorem WorkCost.zero_splitSteps : (0 : WorkCost).splitSteps = 0 := by rfl
@[simp] theorem WorkCost.zero_msfEdges : (0 : WorkCost).msfEdges = 0 := by rfl
@[simp] theorem WorkCost.add_splitSteps (a b : WorkCost) :
    (a + b).splitSteps = a.splitSteps + b.splitSteps := by rfl
@[simp] theorem WorkCost.add_msfEdges (a b : WorkCost) :
    (a + b).msfEdges = a.msfEdges + b.msfEdges := by rfl

/-- Lift an elementary-step `TimeM ℕ` computation into `TimeM WorkCost`. -/
def liftStepsM {α : Type*} (c : TimeM ℕ α) : TimeM WorkCost α :=
  ⟨c.ret, ⟨c.time, 0⟩⟩

@[simp] theorem liftStepsM_ret {α : Type*} (c : TimeM ℕ α) : (liftStepsM c).ret = c.ret := by rfl
@[simp] theorem liftStepsM_time {α : Type*} (c : TimeM ℕ α) :
    (liftStepsM c).time = ⟨c.time, 0⟩ := by rfl

/-- Monadic wrapper for `Reduce(E)` charging `|E|` bookkeeping steps and `|E|` MSF input edges
(matching `sum_card_typeSlice E : ∑ t : Fin 4, (typeSlice E t).card = E.card`). -/
noncomputable def reduceM {m n : ℕ} (E : Finset (TypedEquation m n)) :
    TimeM WorkCost (Finset (TypedEquation m n)) :=
  ⟨reduce E, ⟨E.card, E.card⟩⟩

@[simp] theorem reduceM_ret {m n : ℕ} (E : Finset (TypedEquation m n)) :
    (reduceM E).ret = reduce E := by rfl
@[simp] theorem reduceM_time {m n : ℕ} (E : Finset (TypedEquation m n)) :
    (reduceM E).time = ⟨E.card, E.card⟩ := by rfl

/-! ## Finite Geometric-Series Bounds -/

private theorem card_le_of_isKSpecial_of_isTypeAcyclic {m n k : ℕ}
    {E : Finset (TypedEquation m n)} (hspec : SysIsKSpecial k E) (hacyc : IsTypeAcyclic E) :
    (E.card : ℝ) ≤ 4 * (15 / 16 : ℝ) ^ (2 * k) * (m * n) := by
  by_cases hm : 0 < m
  · by_cases hn : 0 < n
    · exact le_of_lt (card_lt_of_isKSpecial_of_isTypeAcyclic hm hn hspec hacyc)
    · have hempty : E = ∅ := by
        ext e
        simp only [notMem_empty, iff_false]
        intro he
        have hc := e.c₁_bound.lt_bound e.len_pos
        omega
      subst hempty
      simp only [card_empty, Nat.cast_zero]
      positivity
  · have hempty : E = ∅ := by
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      have hr := e.r₁_bound.lt_bound e.len_pos
      omega
    subst hempty
    simp only [card_empty, Nat.cast_zero]
    positivity

private theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r]
  have hid : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hid]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith

private theorem weighted_geom_sum_le_inv_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have h1r2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  rw [le_div_iff₀ h1r2]
  have hid : (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * r ^ j) * (1 - r) ^ 2 =
      1 - r ^ N * (1 + (N : ℝ) * (1 - r)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  rw [hid]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hfac : 0 ≤ 1 + (N : ℝ) * (1 - r) := by positivity
  nlinarith

private theorem ico_geom_sum_le_nine (k fuel : ℕ) :
    ∑ j ∈ Finset.Ico k (k + fuel), ((15 / 16 : ℝ) ^ 2) ^ j ≤ 9 := by
  set r : ℝ := (15 / 16 : ℝ) ^ 2
  have hsub : Finset.Ico k (k + fuel) ⊆ Finset.range (k + fuel) := by
    intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    exact hx.2
  have hle1 : ∑ j ∈ Finset.Ico k (k + fuel), r ^ j ≤ ∑ j ∈ Finset.range (k + fuel), r ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 : ∑ j ∈ Finset.range (k + fuel), r ^ j ≤ 1 / (1 - r) :=
    geom_sum_le_inv (by norm_num [r]) (by norm_num [r]) (k + fuel)
  have h9 : 1 / (1 - r) ≤ 9 := by norm_num [r]
  exact hle1.trans (hle2.trans h9)

private theorem ico_weighted_geom_sum_le_69 (k fuel : ℕ) :
    ∑ j ∈ Finset.Ico k (k + fuel), ((j + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) ^ 2) ^ j ≤ 69 := by
  set r : ℝ := (15 / 16 : ℝ) ^ 2
  have hsub : Finset.Ico k (k + fuel) ⊆ Finset.range (k + fuel) := by
    intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    exact hx.2
  have hle1 : ∑ j ∈ Finset.Ico k (k + fuel), ((j + 1 : ℕ) : ℝ) * r ^ j ≤
      ∑ j ∈ Finset.range (k + fuel), ((j + 1 : ℕ) : ℝ) * r ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 : ∑ j ∈ Finset.range (k + fuel), ((j + 1 : ℕ) : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 :=
    weighted_geom_sum_le_inv_sq (by norm_num [r]) (by norm_num [r]) (k + fuel)
  have h69 : 1 / (1 - r) ^ 2 ≤ 69 := by norm_num [r]
  exact hle1.trans (hle2.trans h69)

/-! ## Algorithm 1 (`alg:shorten`, `main.tex:389-407`) & Lemma 3 (`lemma:shorten`) -/

/-- Recursion depth bound `⌊log₁₆(min(m, n))⌋ + 2` from the base case of Lemma 3
(`main.tex:414`). -/
def shortenDepth (m n : ℕ) : ℕ := Nat.log 16 (min m n) + 2

/-- Fuel-indexed recursive implementation of **Algorithm 1 (`Shorten(E, k)`,
`main.tex:389-407`)**. On `k`-special systems with `k + fuel ≥ shortenDepth m n`, fuel exhaustion
coincides with `E = ∅` by `eq_empty_of_isKSpecial_of_log_le`. -/
noncomputable def shortenFuel {m n : ℕ} :
    ℕ → Finset (TypedEquation m n) → ℕ → TimeM WorkCost (Finset (TypedEquation m n))
  | 0, _, _ => pure ∅
  | fuel + 1, E, k =>
    if E = ∅ then pure ∅
    else do
      let (E₁, E₂) ← liftStepsM (specialSplitM k E.toList)
      let E₂' ← reduceM E₂.toFinset
      let F ← shortenFuel fuel E₂' (k + 1)
      let F' ← liftStepsM (simpleSplitM k (E₁.toFinset ∪ F).toList)
      reduceM F'.toFinset

/-- **Algorithm 1 (`Shorten(E, k)`, `main.tex:389-407`)**: given a `k`-special, type-acyclic
system `E`, returns an equivalent `k`-short, `k`-special, type-acyclic system `F''`. -/
noncomputable def shortenM {m n : ℕ} (E : Finset (TypedEquation m n)) (k : ℕ) :
    TimeM WorkCost (Finset (TypedEquation m n)) :=
  shortenFuel (shortenDepth m n - k) E k

private theorem shortenFuel_spec {m n : ℕ} :
    ∀ (fuel k : ℕ) (E : Finset (TypedEquation m n)),
      shortenDepth m n ≤ k + fuel →
      SysIsKSpecial k E →
      IsTypeAcyclic E →
      let res := shortenFuel fuel E k
      SysIsKShort k res.ret ∧
      SysIsKSpecial k res.ret ∧
      IsTypeAcyclic res.ret ∧
      TypedEquiv res.ret E ∧
      (res.time.splitSteps : ℝ) ≤
        17964 * (∑ j ∈ Finset.Ico k (k + fuel), ((j + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) ^ 2) ^ j) *
          (m * n) ∧
      (res.time.msfEdges : ℝ) ≤
        8724 * (∑ j ∈ Finset.Ico k (k + fuel), ((15 / 16 : ℝ) ^ 2) ^ j) * (m * n)
  | 0, k, E, hdepth, hspec, _ => by
    have hlog : Nat.log 16 (min m n) + 2 ≤ k := by dsimp [shortenDepth] at hdepth; omega
    have hempty : E = ∅ := eq_empty_of_isKSpecial_of_log_le hspec hlog
    subst hempty
    have hred0 : reduce (∅ : Finset (TypedEquation m n)) = ∅ :=
      Finset.subset_empty.mp (reduce_subset ∅)
    have hacyc0 : IsTypeAcyclic (∅ : Finset (TypedEquation m n)) :=
      hred0 ▸ reduce_isTypeAcyclic ∅
    refine ⟨sysIsKShort_iff.mpr (by simp [shortenFuel]),
      sysIsKSpecial_iff.mpr (by simp [shortenFuel]),
      by simpa [shortenFuel] using hacyc0,
      by simp only [shortenFuel, TimeM.ret_pure]; exact TypedEquiv.refl _,
      by simp [shortenFuel],
      by simp [shortenFuel]⟩
  | fuel + 1, k, E, hdepth, hspec, hacyc => by
    unfold shortenFuel
    split_ifs with hE
    · subst hE
      have hsum1 : 0 ≤ ∑ j ∈ Finset.Ico k (k + (fuel + 1)),
          ((j + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) ^ 2) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsum2 : 0 ≤ ∑ j ∈ Finset.Ico k (k + (fuel + 1)), ((15 / 16 : ℝ) ^ 2) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      refine ⟨sysIsKShort_iff.mpr (by simp),
        sysIsKSpecial_iff.mpr (by simp),
        by simpa using hacyc,
        by simp only [TimeM.ret_pure]; exact TypedEquiv.refl _,
        by simp only [TimeM.time_pure, WorkCost.zero_splitSteps, Nat.cast_zero]; positivity,
        by simp only [TimeM.time_pure, WorkCost.zero_msfEdges, Nat.cast_zero]; positivity⟩
    · have hspecL : ∀ e ∈ E.toList, IsKSpecialEq k e := fun e he =>
        (sysIsKSpecial_iff.mp hspec) e (Finset.mem_toList.mp he)
      have hsp := lemma_specialsplit k E.toList hspecL
      set sp := specialSplitM k E.toList
      set E₁ := sp.ret.1
      set E₂ := sp.ret.2
      have hElen : E.toList.length = E.card := Finset.length_toList E
      have hEtoF : E.toList.toFinset = E := Finset.toList_toFinset E
      rcases hsp with ⟨hsp_t, hE₁_len, hE₂_len, hE₁_short, hE₁_spec, hE₂_spec, hsp_eq⟩
      rw [hElen] at hsp_t hE₁_len hE₂_len
      rw [hEtoF] at hsp_eq
      set E₂' := reduce E₂.toFinset
      have hE₂'_spec : SysIsKSpecial (k + 1) E₂' := reduce_isKSpecial hE₂_spec
      have hE₂'_acyc : IsTypeAcyclic E₂' := reduce_isTypeAcyclic E₂.toFinset
      have hE₂'_eq : TypedEquiv E₂' E₂.toFinset := reduce_equiv E₂.toFinset
      have hih := shortenFuel_spec fuel (k + 1) E₂' (by omega) hE₂'_spec hE₂'_acyc
      set recRes := shortenFuel fuel E₂' (k + 1)
      set F := recRes.ret
      rcases hih with ⟨hF_short, hF_spec1, hF_acyc, hF_eq, hrec_steps, hrec_msf⟩
      have hF_spec : SysIsKSpecial k F := sysIsKSpecial_iff.mpr fun e he => by
        rcases isKSpecialEq_iff.mp ((sysIsKSpecial_iff.mp hF_spec1) e he) with
          ⟨hr1, hc1, hr2, hc2⟩
        exact isKSpecialEq_iff.mpr ⟨isKSpecial_mono (Nat.le_succ k) hr1,
          isKSpecial_mono (Nat.le_succ k) hc1, isKSpecial_mono (Nat.le_succ k) hr2,
          isKSpecial_mono (Nat.le_succ k) hc2⟩
      set U := E₁.toFinset ∪ F
      have hU_spec : ∀ e ∈ U.toList, IsKSpecialEq k e := fun e he => by
        have hm := Finset.mem_toList.mp he
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (sysIsKSpecial_iff.mp hE₁_spec) e h1
        · exact (sysIsKSpecial_iff.mp hF_spec) e h2
      have hU_short : ∀ e ∈ U.toList, IsKShort (k + 1) e := fun e he => by
        have hm := Finset.mem_toList.mp he
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (sysIsKShort_iff.mp hE₁_short) e h1
        · exact (sysIsKShort_iff.mp hF_short) e h2
      have hsimp := lemma_simplesplit k U.toList hU_spec hU_short
      set simRes := simpleSplitM k U.toList
      set F' := simRes.ret
      have hUlen : U.toList.length = U.card := Finset.length_toList U
      have hUtoF : U.toList.toFinset = U := Finset.toList_toFinset U
      rcases hsimp with ⟨hsim_t, hF'_len, hF'_spec, hF'_short, hF'_eq⟩
      rw [hUlen] at hsim_t hF'_len
      rw [hUtoF] at hF'_eq
      set F'' := reduce F'.toFinset
      have hret : (do
          let x ← liftStepsM (specialSplitM k E.toList)
          let E₂' ← reduceM x.2.toFinset
          let F ← shortenFuel fuel E₂' (k + 1)
          let F' ← liftStepsM (simpleSplitM k (x.1.toFinset ∪ F).toList)
          reduceM F'.toFinset).ret = F'' := by
        simp only [TimeM.ret_bind, liftStepsM_ret, reduceM_ret, F'', F', simRes, U, F, recRes,
          E₂', E₁, E₂, sp]
      have htime : (do
          let x ← liftStepsM (specialSplitM k E.toList)
          let E₂' ← reduceM x.2.toFinset
          let F ← shortenFuel fuel E₂' (k + 1)
          let F' ← liftStepsM (simpleSplitM k (x.1.toFinset ∪ F).toList)
          reduceM F'.toFinset).time =
          ⟨sp.time, 0⟩ + ⟨E₂.toFinset.card, E₂.toFinset.card⟩ + recRes.time +
          ⟨simRes.time, 0⟩ + ⟨F'.toFinset.card, F'.toFinset.card⟩ := by
        simp only [TimeM.time_bind, liftStepsM_time, liftStepsM_ret, reduceM_time, reduceM_ret,
          add_assoc, F', simRes, U, F, recRes, E₂', E₁, E₂, sp]
      have hE_card : (E.card : ℝ) ≤ 4 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n) := by
        have h1 := card_le_of_isKSpecial_of_isTypeAcyclic hspec hacyc
        rwa [pow_mul] at h1
      have hF_card : (F.card : ℝ) ≤ 4 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n) := by
        have h1 := card_le_of_isKSpecial_of_isTypeAcyclic hF_spec1 hF_acyc
        rw [pow_mul] at h1
        have hmono : ((15 / 16 : ℝ) ^ 2) ^ (k + 1) ≤ ((15 / 16 : ℝ) ^ 2) ^ k := by
          rw [pow_succ]
          have hnn : 0 ≤ ((15 / 16 : ℝ) ^ 2) ^ k := by positivity
          nlinarith
        have hmn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
        nlinarith
      have hE₁_card : E₁.toFinset.card ≤ E.card := (List.toFinset_card_le E₁).trans hE₁_len
      have hE₂_card : E₂.toFinset.card ≤ 3 * E.card := (List.toFinset_card_le E₂).trans hE₂_len
      have hU_card : U.card ≤ E.card + F.card :=
        (Finset.card_union_le E₁.toFinset F).trans (Nat.add_le_add_right hE₁_card F.card)
      have hF'_card : F'.toFinset.card ≤ 1089 * U.card :=
        (List.toFinset_card_le F').trans hF'_len
      have hmax_le : max k 1 ≤ k + 1 := Nat.max_le.mpr ⟨Nat.le_succ k, Nat.succ_pos k⟩
      have hsim_t' : simRes.time ≤ 1153 * (k + 1) * U.card :=
        hsim_t.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax_le))
      have hico_split : ∀ (f : ℕ → ℝ),
          ∑ j ∈ Finset.Ico k (k + (fuel + 1)), f j =
          f k + ∑ j ∈ Finset.Ico (k + 1) (k + 1 + fuel), f j := by
        intro f
        have h1 : k + (fuel + 1) = (k + 1) + fuel := by omega
        rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hret]; exact reduce_isKShort hF'_short
      · rw [hret]; exact reduce_isKSpecial hF'_spec
      · rw [hret]; exact reduce_isTypeAcyclic F'.toFinset
      · rw [hret]
        exact (reduce_equiv F'.toFinset).trans
          (hF'_eq.trans (((TypedEquiv.refl E₁.toFinset).union (hF_eq.trans hE₂'_eq)).trans hsp_eq))
      · conv_lhs => rw [htime]; simp only [WorkCost.add_splitSteps, Nat.cast_add]
        have hstep_sp : (sp.time : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) * (E.card : ℝ) := by
          exact_mod_cast hsp_t
        have hstep_e2 : (E₂.toFinset.card : ℝ) ≤ 3 * (E.card : ℝ) := by exact_mod_cast hE₂_card
        have hstep_u : (U.card : ℝ) ≤ (E.card : ℝ) + (F.card : ℝ) := by exact_mod_cast hU_card
        have hstep_sim : (simRes.time : ℝ) ≤ 1153 * ((k + 1 : ℕ) : ℝ) * (U.card : ℝ) := by
          exact_mod_cast hsim_t'
        have hstep_f' : (F'.toFinset.card : ℝ) ≤ 1089 * (U.card : ℝ) := by
          exact_mod_cast hF'_card
        have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hE_nn : (0 : ℝ) ≤ (E.card : ℝ) := by positivity
        have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
        have hU_bound : (U.card : ℝ) ≤ 8 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n) := by
          linarith only [hstep_u, hE_card, hF_card]
        have h1_le : (E₂.toFinset.card : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) * (E.card : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hk1_ge hE_nn
          linarith only [hstep_e2, h]
        have h2_le : (F'.toFinset.card : ℝ) ≤ 1089 * ((k + 1 : ℕ) : ℝ) * (U.card : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hk1_ge hU_nn
          linarith only [hstep_f', h]
        have hlevel : (sp.time : ℝ) + (E₂.toFinset.card : ℝ) + (simRes.time : ℝ) +
            (F'.toFinset.card : ℝ) ≤
            17964 * (((k + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) ^ 2) ^ k) * (m * n) := by
          have hk1_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
          have hE_mul : ((k + 1 : ℕ) : ℝ) * (E.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (4 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n)) :=
            mul_le_mul_of_nonneg_left hE_card hk1_nn
          have hU_mul : ((k + 1 : ℕ) : ℝ) * (U.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (8 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n)) :=
            mul_le_mul_of_nonneg_left hU_bound hk1_nn
          linarith only [hstep_sp, h1_le, hstep_sim, h2_le, hE_mul, hU_mul]
        rw [hico_split (fun j => ((j + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) ^ 2) ^ j)]
        linarith only [hlevel, hrec_steps]
      · rw [htime]
        simp only [WorkCost.add_msfEdges, zero_add, add_zero, Nat.cast_add]
        have hstep_e2 : (E₂.toFinset.card : ℝ) ≤ 3 * (E.card : ℝ) := by exact_mod_cast hE₂_card
        have hstep_u : (U.card : ℝ) ≤ (E.card : ℝ) + (F.card : ℝ) := by exact_mod_cast hU_card
        have hstep_f' : (F'.toFinset.card : ℝ) ≤ 1089 * (U.card : ℝ) := by
          exact_mod_cast hF'_card
        have hU_bound : (U.card : ℝ) ≤ 8 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n) := by
          linarith only [hstep_u, hE_card, hF_card]
        have hlevel : (E₂.toFinset.card : ℝ) + (F'.toFinset.card : ℝ) ≤
            8724 * ((15 / 16 : ℝ) ^ 2) ^ k * (m * n) := by
          linarith only [hstep_e2, hE_card, hstep_f', hU_bound]
        rw [hico_split (fun j => ((15 / 16 : ℝ) ^ 2) ^ j)]
        linarith only [hlevel, hrec_msf]

/-- **Lemma 3 (`lemma:shorten`, `main.tex:409-430`)**: on any `k`-special, type-acyclic equation
system `E`, `shortenM E k` computes an equivalent `k`-short, `k`-special, type-acyclic system
`F''` with `O(m * n)` elementary steps (`≤ 1239516 * (m * n)`) and `O(m * n)` total MSF input
edges (`≤ 78516 * (m * n)`). -/
theorem lemma_shorten {m n k : ℕ} {E : Finset (TypedEquation m n)}
    (hspec : SysIsKSpecial k E) (hacyc : IsTypeAcyclic E) :
    let res := shortenM E k
    SysIsKShort k res.ret ∧
    SysIsKSpecial k res.ret ∧
    IsTypeAcyclic res.ret ∧
    TypedEquiv res.ret E ∧
    res.time.splitSteps ≤ 1239516 * (m * n) ∧
    res.time.msfEdges ≤ 78516 * (m * n) := by
  have h := shortenFuel_spec (shortenDepth m n - k) k E (by omega) hspec hacyc
  rcases h with ⟨hsh, hsp, hac, heq, hst, hmsf⟩
  refine ⟨hsh, hsp, hac, heq, ?_, ?_⟩
  · unfold shortenM
    have h69 := ico_weighted_geom_sum_le_69 k (shortenDepth m n - k)
    have hmn : (0 : ℝ) ≤ (m * n : ℝ) := by positivity
    have hr : ((shortenFuel (shortenDepth m n - k) E k).time.splitSteps : ℝ) ≤
        (1239516 * (m * n) : ℕ) := by
      push_cast
      have : 17964 * (∑ j ∈ Finset.Ico k (k + (shortenDepth m n - k)),
          ((j + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) ^ 2) ^ j) * (m * n) ≤
          17964 * 69 * (m * n) := by nlinarith
      linarith
    exact_mod_cast hr
  · unfold shortenM
    have h9 := ico_geom_sum_le_nine k (shortenDepth m n - k)
    have hmn : (0 : ℝ) ≤ (m * n : ℝ) := by positivity
    have hr : ((shortenFuel (shortenDepth m n - k) E k).time.msfEdges : ℝ) ≤
        (78516 * (m * n) : ℕ) := by
      push_cast
      have : 8724 * (∑ j ∈ Finset.Ico k (k + (shortenDepth m n - k)),
          ((15 / 16 : ℝ) ^ 2) ^ j) * (m * n) ≤ 8724 * 9 * (m * n) := by nlinarith
      linarith
    exact_mod_cast hr

/-! ## Word-RAM Linear-Time Connected Components on `G_{pos}(E'')` -/

/-- Flattened vertex index `(r, c) ↦ r * n + c` for CSR graph representation. -/
def cellIndex (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv

/-- All directed arcs `(cell₁ u v, cell₂ u v)` and `(cell₂ u v, cell₁ u v)` emitted by a single
equation `e` (`2 * e.len^2` arcs). -/
def eqDirEdges {m n : ℕ} (e : Equation m n) : List (Fin (m * n) × Fin (m * n)) :=
  (List.finRange e.len).flatMap fun u =>
    (List.finRange e.len).flatMap fun v =>
      let p : Fin (m * n) := cellIndex m n (⟨e.r₁ + u.val, by have := e.r₁_bound; omega⟩,
        ⟨e.c₁ + v.val, by have := e.c₁_bound; omega⟩)
      let q : Fin (m * n) := cellIndex m n (⟨e.r₂ + u.val, by have := e.r₂_bound; omega⟩,
        ⟨e.c₂ + v.val, by have := e.c₂_bound; omega⟩)
      [(p, q), (q, p)]

private theorem eqDirEdges_length {m n : ℕ} (e : Equation m n) :
    (eqDirEdges e).length = 2 * (e.len * e.len) := by
  simp only [eqDirEdges, List.length_flatMap, List.length_cons, List.length_nil]
  simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

private theorem mem_eqDirEdges_iff {m n : ℕ} (e : Equation m n) (x y : Fin (m * n)) :
    (x, y) ∈ eqDirEdges e ↔ e.Pairs ((cellIndex m n).symm x) ((cellIndex m n).symm y) := by
  rw [Equation.pairs_iff]
  simp only [eqDirEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨u.val, v.val, u.isLt, v.isLt, Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩
    · exact ⟨u.val, v.val, u.isLt, v.isLt, Or.inr ⟨by simp, by simp, by simp, by simp⟩⟩
  · rintro ⟨u, v, hu, hv, hdir⟩
    refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_⟩
    rcases hdir with ⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩
    · left
      refine ⟨(cellIndex m n).symm.injective ?_, (cellIndex m n).symm.injective ?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact Prod.ext (Fin.ext (by simpa using hx1)) (Fin.ext (by simpa using hx2))
      · simp only [Equiv.symm_apply_apply]
        exact Prod.ext (Fin.ext (by simpa using hy1)) (Fin.ext (by simpa using hy2))
    · right
      refine ⟨(cellIndex m n).symm.injective ?_, (cellIndex m n).symm.injective ?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact Prod.ext (Fin.ext (by simpa using hx1)) (Fin.ext (by simpa using hx2))
      · simp only [Equiv.symm_apply_apply]
        exact Prod.ext (Fin.ext (by simpa using hy1)) (Fin.ext (by simpa using hy2))

/-- Symmetric adjacency list for `G_{pos}(E)` on `Fin (m * n)`. -/
noncomputable def posGraphCSRAdj {m n : ℕ} (E : Finset (Equation m n)) :
    Fin (m * n) → List (Fin (m * n)) := fun u =>
  (E.toList.flatMap eqDirEdges).filterMap fun e => if e.1 = u then some e.2 else none

/-- Symmetric CSR graph representation of `G_{pos}(E)` on `m * n` vertices for
`Cslib.Algorithms.WordRAM.DFS.sccProgram`. Exposed so `(posGraphCSR E).n = m * n` reduces
definitionally in dependent types `Fin (posGraphCSR E).n`. -/
@[expose] noncomputable def posGraphCSR {m n : ℕ} (E : Finset (Equation m n)) :
    Cslib.Algorithms.WordRAM.DFS.Graph where
  n := m * n
  adj := posGraphCSRAdj E

private theorem sum_length_filterMap_eq {N : ℕ} (L : List (Fin N × Fin N)) :
    ∑ u : Fin N, (L.filterMap fun p => if p.1 = u then some p.2 else none).length = L.length := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hsplit : ∀ u : Fin N,
        ((p :: ps).filterMap fun q => if q.1 = u then some q.2 else none).length =
        (if p.1 = u then 1 else 0) +
          (ps.filterMap fun q => if q.1 = u then some q.2 else none).length := by
      intro u
      by_cases h : p.1 = u
      · simp [h, Nat.add_comm]
      · simp [h]
    simp only [hsplit, Finset.sum_add_distrib, ih, List.length_cons, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    omega

private theorem posGraphCSR_m_eq {m n : ℕ} (E : Finset (Equation m n)) :
    (posGraphCSR E).m = ∑ e ∈ E, 2 * (e.len * e.len) := by
  change Cslib.Algorithms.WordRAM.DFS.csrOffset (posGraphCSRAdj E) (m * n) = _
  rw [Cslib.Algorithms.WordRAM.DFS.csrOffset_eq_outDegreeSum]
  have hout : Cslib.Algorithms.Lean.DFS.outDegreeSum (posGraphCSRAdj E) (List.finRange (m * n)) =
      ∑ u : Fin (m * n), (posGraphCSRAdj E u).length := by
    have h1 : ∀ l : List (Fin (m * n)),
        Cslib.Algorithms.Lean.DFS.outDegreeSum (posGraphCSRAdj E) l =
        (l.map fun u => (posGraphCSRAdj E u).length).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs _ => simp [Cslib.Algorithms.Lean.DFS.outDegreeSum]
    rw [h1]
    have hfin : (Finset.univ : Finset (Fin (m * n))) = (List.finRange (m * n)).toFinset := by
      ext x; simp
    rw [hfin, List.sum_toFinset _ (List.nodup_finRange _)]
  rw [hout]
  dsimp only [posGraphCSRAdj]
  rw [sum_length_filterMap_eq, List.length_flatMap]
  have hmap : (E.toList.map fun e => (eqDirEdges e).length) =
      E.toList.map fun e => 2 * (e.len * e.len) := by
    congr 1; ext e; exact eqDirEdges_length e
  rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList E), Finset.toList_toFinset]

private theorem posGraphCSR_m_le_of_zeroShort {m n : ℕ} {E : Finset (TypedEquation m n)}
    (hshort : SysIsKShort 0 E) :
    (posGraphCSR (E.image TypedEquation.toEquation)).m ≤ 8 * E.card := by
  rw [posGraphCSR_m_eq]
  have hle : ∀ eq ∈ E.image TypedEquation.toEquation, 2 * (eq.len * eq.len) ≤ 8 := by
    intro eq heq
    rcases Finset.mem_image.mp heq with ⟨e, heE, rfl⟩
    have hlen := isKShort_iff.mp ((sysIsKShort_iff.mp hshort) e heE)
    simp only [pow_zero, mul_one] at hlen
    rw [TypedEquation.toEquation_len]
    nlinarith
  calc
    ∑ eq ∈ E.image TypedEquation.toEquation, 2 * (eq.len * eq.len)
        ≤ ∑ _eq ∈ E.image TypedEquation.toEquation, 8 := Finset.sum_le_sum hle
    _ = (E.image TypedEquation.toEquation).card * 8 := by simp
    _ ≤ E.card * 8 := Nat.mul_le_mul_right 8 Finset.card_image_le
    _ = 8 * E.card := by ring

private theorem edge_posGraphCSR_iff {m n : ℕ} (E : Finset (Equation m n))
    (u v : Fin (m * n)) :
    Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj u v ↔
      ∃ e ∈ E, e.Pairs ((cellIndex m n).symm u) ((cellIndex m n).symm v) := by
  change v ∈ posGraphCSRAdj E u ↔ _
  simp only [posGraphCSRAdj, List.mem_filterMap, List.mem_flatMap, Finset.mem_toList]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨e, heE, hab⟩, hcond⟩
    split_ifs at hcond with hau
    cases hcond
    subst hau
    exact ⟨e, heE, (mem_eqDirEdges_iff e a b).mp hab⟩
  · rintro ⟨e, heE, hp⟩
    refine ⟨(u, v), ⟨e, heE, (mem_eqDirEdges_iff e u v).mpr hp⟩, by simp⟩

private theorem stronglyConnected_posGraphCSR_iff {m n : ℕ} (E : Finset (Equation m n))
    (u v : Fin (m * n)) :
    Cslib.Algorithms.Lean.DFS.StronglyConnected (posGraphCSR E).adj u v ↔
      (posGraph E).Reachable ((cellIndex m n).symm u) ((cellIndex m n).symm v) := by
  have hsymm : ∀ a b : Fin (m * n),
      Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj a b →
      Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj b a := by
    intro a b hab
    rw [edge_posGraphCSR_iff] at hab ⊢
    rcases hab with ⟨e, he, hp⟩
    exact ⟨e, he, hp.symm⟩
  have hrt_symm : ∀ a b : Fin (m * n),
      Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj) a b →
      Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih
  have hrt_iff : Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj) u v ↔
      (posGraph E).Reachable ((cellIndex m n).symm u) ((cellIndex m n).symm v) := by
    constructor
    · intro h
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        rw [edge_posGraphCSR_iff] at hbc
        rcases hbc with ⟨e, heE, hp⟩
        by_cases hEq : (cellIndex m n).symm b = (cellIndex m n).symm c
        · rwa [← hEq]
        · exact ih.trans (SimpleGraph.Adj.reachable (posGraph_adj_iff.mpr ⟨hEq, e, heE, hp⟩))
    · intro h
      have h' : (posGraph E).Reachable ((cellIndex m n).symm u) ((cellIndex m n).symm v) := h
      obtain ⟨w⟩ := h'
      have hwalk : ∀ {p q : Fin m × Fin n}, (posGraph E).Walk p q →
          Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj)
            (cellIndex m n p) (cellIndex m n q) := by
        intro p q wl
        induction wl with
        | nil => exact Relation.ReflTransGen.refl
        | @cons a b c hab _ ih =>
          rcases posGraph_adj_iff.mp hab with ⟨_, e, heE, hp⟩
          have hedge : Cslib.Algorithms.Lean.DFS.Edge (posGraphCSR E).adj
              (cellIndex m n a) (cellIndex m n b) := by
            rw [edge_posGraphCSR_iff]
            exact ⟨e, heE, by simpa using hp⟩
          exact Relation.ReflTransGen.head hedge ih
      have hres := hwalk w
      simpa using hres
  constructor
  · intro hsc
    exact hrt_iff.mp hsc.1
  · intro hr
    have h1 := hrt_iff.mpr hr
    exact ⟨h1, hrt_symm u v h1⟩

/-- Component-label matrix extracted from `Cslib.Algorithms.WordRAM.DFS.sccWords (posGraphCSR E)`.
For every `r : Fin m`, `c : Fin n`, `compMatrix E r c` is the component index output by
`Cslib.Algorithms.WordRAM.DFS.sccProgram` at position `(cellIndex m n (r, c)).val`. -/
noncomputable def compMatrix {m n : ℕ} (E : Finset (Equation m n)) :
    Matrix (Fin m) (Fin n) ℕ :=
  fun r c =>
    (Cslib.Algorithms.WordRAM.DFS.sccWords (posGraphCSR E)).getD (cellIndex m n (r, c)).val 0

/-- Generic solution equality is equivalent to reachability in `G_{pos}(E)`. -/
theorem genericSolution_eq_iff_reachable {m n : ℕ} (E : Finset (Equation m n))
    (p q : Fin m × Fin n) :
    genericSolution E p.1 p.2 = genericSolution E q.1 q.2 ↔ (posGraph E).Reachable p q := by
  constructor
  · intro heq
    let A : Matrix (Fin m) (Fin n) Prop := fun r c => (posGraph E).Reachable p (r, c)
    have hA : IsSolution E A := isSolution_iff_reachable_eq.mpr fun a b hab =>
      propext ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
    obtain ⟨f, hf⟩ := (isSolution_iff_exists_remap E A).mp hA
    have hp : A p.1 p.2 := SimpleGraph.Reachable.refl p
    have hAq : A q.1 q.2 = A p.1 p.2 := by
      rw [hf]
      change f (genericSolution E q.1 q.2) = f (genericSolution E p.1 p.2)
      rw [heq]
    have hq : A q.1 q.2 := hAq.symm ▸ hp
    exact hq
  · exact fun h => (isSolution_iff_reachable_eq.mp (genericSolution_isSolution E)) p q h

private theorem compMatrix_eq_indexComponents {m n : ℕ} (E : Finset (Equation m n))
    (x : Fin m × Fin n) :
    compMatrix E x.1 x.2 =
      Cslib.Algorithms.Lean.DFS.indexComponents
        (Cslib.Algorithms.Lean.DFS.sccs (posGraphCSRAdj E) (List.finRange (m * n)))
        (cellIndex m n x) := by
  rcases x with ⟨r, c⟩
  change ((List.finRange (m * n)).map
    (Cslib.Algorithms.Lean.DFS.indexComponents
      (Cslib.Algorithms.Lean.DFS.sccs (posGraphCSRAdj E) (List.finRange (m * n))))).getD
    (cellIndex m n (r, c)).val 0 = _
  have hlt : (cellIndex m n (r, c)).val <
      ((List.finRange (m * n)).map
        (Cslib.Algorithms.Lean.DFS.indexComponents
          (Cslib.Algorithms.Lean.DFS.sccs (posGraphCSRAdj E) (List.finRange (m * n))))).length := by
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

/-- `compMatrix E` assigns equal labels to two cells if and only if they lie in the same connected
component of `G_{pos}(E)` (equivalently, `genericSolution E r₁ c₁ = genericSolution E r₂ c₂`). -/
theorem compMatrix_eq_iff_genericSolution_eq {m n : ℕ} (E : Finset (Equation m n))
    (p q : Fin m × Fin n) :
    compMatrix E p.1 p.2 = compMatrix E q.1 q.2 ↔
      genericSolution E p.1 p.2 = genericSolution E q.1 q.2 := by
  rw [compMatrix_eq_indexComponents E p, compMatrix_eq_indexComponents E q]
  have hscc := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := posGraphCSRAdj E)
    (vs := List.finRange (m * n)) (fun v => List.mem_finRange v)
  rw [hscc.indexComponents_eq_iff]
  have hsc : Cslib.Algorithms.Lean.DFS.StronglyConnected (posGraphCSRAdj E)
      (cellIndex m n p) (cellIndex m n q) ↔
      (posGraph E).Reachable ((cellIndex m n).symm (cellIndex m n p))
        ((cellIndex m n).symm (cellIndex m n q)) :=
    stronglyConnected_posGraphCSR_iff E (cellIndex m n p) (cellIndex m n q)
  rw [hsc]
  simp only [Equiv.symm_apply_apply]
  exact (genericSolution_eq_iff_reachable E p q).symm

/-- `compMatrix E` is a solution of `E`. -/
theorem compMatrix_isSolution {m n : ℕ} (E : Finset (Equation m n)) :
    IsSolution E (compMatrix E) := by
  rw [isSolution_iff]
  intro e heE
  rw [Equation.satisfies_iff]
  intro u v hu hv
  have h1 := compMatrix_eq_iff_genericSolution_eq E
    (⟨e.r₁ + u, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu e.r₁) e.r₁_bound⟩,
     ⟨e.c₁ + v, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv e.c₁) e.c₁_bound⟩)
    (⟨e.r₂ + u, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu e.r₂) e.r₂_bound⟩,
     ⟨e.c₂ + v, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv e.c₂) e.c₂_bound⟩)
  exact h1.mpr ((Equation.satisfies_iff.mp
    ((isSolution_iff.mp (genericSolution_isSolution E)) e heE)) u v hu hv)

/-- Every label in `compMatrix E` is strictly less than `m * n`. -/
theorem compMatrix_lt {m n : ℕ} (E : Finset (Equation m n)) (r : Fin m) (c : Fin n) :
    compMatrix E r c < m * n := by
  rw [compMatrix_eq_indexComponents E (r, c)]
  have hscc := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := posGraphCSRAdj E)
    (vs := List.finRange (m * n)) (fun v => List.mem_finRange v)
  have h1 := hscc.indexComponents_lt (cellIndex m n (r, c))
  have h2 : (Cslib.Algorithms.Lean.DFS.sccs (posGraphCSRAdj E) (List.finRange (m * n))).length ≤
      m * n := by
    simpa [Fintype.card_fin] using hscc.length_le_card
  omega

/-- `compMatrix E` is a **generic solution** of `E`: any matrix `A` over any alphabet `α`
(including possibly empty alphabets when `m * n = 0`) is a solution of `E` if and only if it
factors through `compMatrix E` via a relabeling `f : Fin (m * n) → α`. -/
theorem isSolution_iff_exists_remap_compMatrix {m n : ℕ} {α : Type*}
    (E : Finset (Equation m n)) (A : Matrix (Fin m) (Fin n) α) :
    IsSolution E A ↔ ∃ f : Fin (m * n) → α,
      ∀ r c, A r c = f ⟨compMatrix E r c, compMatrix_lt E r c⟩ := by
  constructor
  · intro hA
    obtain ⟨g, hg⟩ := (isSolution_iff_exists_remap E A).mp hA
    classical
    refine ⟨fun k =>
      if h : ∃ p : Fin m × Fin n, compMatrix E p.1 p.2 = k.val then
        g (genericSolution E h.choose.1 h.choose.2)
      else
        let p0 := (cellIndex m n).symm k
        g (genericSolution E p0.1 p0.2), ?_⟩
    intro r c
    have hex : ∃ p : Fin m × Fin n, compMatrix E p.1 p.2 = compMatrix E r c := ⟨(r, c), rfl⟩
    simp only [dite_eq_left hex]
    rw [hg]
    change g (genericSolution E r c) = g (genericSolution E hex.choose.1 hex.choose.2)
    congr 1
    exact (compMatrix_eq_iff_genericSolution_eq E hex.choose (r, c)).mp hex.choose_spec |>.symm
  · rintro ⟨f, hf⟩
    rw [isSolution_iff]
    intro e heE
    rw [Equation.satisfies_iff]
    intro u v hu hv
    rw [hf, hf]
    have hval := (Equation.satisfies_iff.mp
      ((isSolution_iff.mp (compMatrix_isSolution E)) e heE)) u v hu hv
    exact congrArg f (Fin.ext hval)

/-! ## Theorem 1 (`theorem: main`, `main.tex:201-203, 447-452`): Optimal SSES Solver -/

/-- Full SSES solver (`main.tex:447-452`): converts an untyped equation system `E` to `0`-special
typed equations (corner `0`), runs `Reduce` (Lemma 2), runs `Shorten(·, 0)` (Lemma 3) to obtain an
equivalent `0`-short, type-acyclic system `E''` of size `< 4 m n`, and returns both `E''` and the
generic solution `compMatrix (E''.image TypedEquation.toEquation)`. -/
noncomputable def solveSSESM {m n : ℕ} (E : Finset (Equation m n)) :
    TimeM WorkCost (Finset (TypedEquation m n) × Matrix (Fin m) (Fin n) ℕ) := do
  let Etyped := E.image fun e => e.toTyped 0
  let E' ← reduceM Etyped
  let E'' ← shortenM E' 0
  let Φ := compMatrix (E''.image TypedEquation.toEquation)
  pure (E'', Φ)

/-- Every component index produced by `solveSSESM E` is strictly less than `m * n`. -/
theorem solveSSESM_ret_snd_lt {m n : ℕ} (E : Finset (Equation m n)) (r : Fin m) (c : Fin n) :
    (solveSSESM E).ret.2 r c < m * n := by
  simp only [solveSSESM, TimeM.ret_bind, reduceM_ret, TimeM.ret_pure]
  exact compMatrix_lt _ r c

/-- **Theorem 1 (`theorem: main`, `main.tex:201-203, 447-452`)**: given any square-submatrix
equation system `E` on an `m × n` matrix, `solveSSESM E` produces an equivalent `0`-short,
type-acyclic system `E''` (`|E''| ≤ 4 m n`) and a generic solution `Φ = compMatrix E''` of `E`
such that:
1. `E''` is equivalent to `E`, `0`-short (every equation has side `≤ 2`), and type-acyclic;
2. `Φ` is a generic solution of `E` (`Φ p = Φ q ↔ genericSolution E p = genericSolution E q`, and
   for every alphabet `α`, `IsSolution E A ↔ ∃ f, ∀ r c, A r c = f (Φ r c)`);
3. total elementary steps satisfy `splitSteps ≤ |E| + 1239516 * (m * n)` and total MSF input edges
   satisfy `msfEdges ≤ |E| + 78516 * (m * n)`;
4. the symmetric CSR graph `G := posGraphCSR (E''.image TypedEquation.toEquation)` of `G_{pos}(E'')`
   has `G.n = m * n` vertices and `G.m ≤ 32 * (m * n)` directed arcs, and
   `Cslib.Algorithms.WordRAM.DFS.sccProgram` computes `sccWords G` (which defines `Φ`) on the
   Word RAM in at most `256 * (33 * (m * n) + 1)` instructions for every word width `w` satisfying
   `Fits w G.wordBound`. -/
theorem theorem_main {m n : ℕ} (E : Finset (Equation m n)) :
    let res := solveSSESM E
    let E'' := res.ret.1
    let Φ := res.ret.2
    let G := posGraphCSR (E''.image TypedEquation.toEquation)
    Equiv (E''.image TypedEquation.toEquation) E ∧
    SysIsKShort 0 E'' ∧
    IsTypeAcyclic E'' ∧
    E''.card ≤ 4 * (m * n) ∧
    (∀ p q : Fin m × Fin n, Φ p.1 p.2 = Φ q.1 q.2 ↔
      genericSolution E p.1 p.2 = genericSolution E q.1 q.2) ∧
    IsSolution E Φ ∧
    res.time.splitSteps ≤ E.card + 1239516 * (m * n) ∧
    res.time.msfEdges ≤ E.card + 78516 * (m * n) ∧
    G.n = m * n ∧
    G.m ≤ 32 * (m * n) ∧
    ∀ w : ℕ, Cslib.WordRAM.Fits w G.wordBound →
      ∃ y, Cslib.WordRAM.ExecWithin w Cslib.Algorithms.WordRAM.DFS.sccCode
        (Cslib.WordRAM.Data.init G.encodeCSR) y (256 * (33 * (m * n) + 1) - 1) ∧
        Cslib.WordRAM.outputList y.mem
          (y.regs Cslib.Algorithms.WordRAM.DFS.Reg.outReg) =
            Cslib.Algorithms.WordRAM.DFS.sccWords G := by
  set Etyped := E.image fun e => e.toTyped 0
  have htyped_eq : Etyped.image TypedEquation.toEquation = E := by
    ext eq
    simp only [Etyped, Finset.mem_image]
    constructor
    · rintro ⟨t, ⟨e, he, rfl⟩, rfl⟩
      simpa using he
    · intro he
      exact ⟨eq.toTyped 0, ⟨eq, he, rfl⟩, eq.toTyped_toEquation 0⟩
  have hspec0 : SysIsKSpecial 0 (reduce Etyped) := sysIsKSpecial_iff.mpr fun e _ =>
    isKSpecialEq_iff.mpr ⟨isKSpecial_zero _, isKSpecial_zero _,
      isKSpecial_zero _, isKSpecial_zero _⟩
  have hsh := lemma_shorten hspec0 (reduce_isTypeAcyclic Etyped)
  rcases hsh with ⟨hshort, hspec', hacyc, hteq, hsteps, hmsf⟩
  set E'' := (shortenM (reduce Etyped) 0).ret
  have hret1 : (solveSSESM E).ret.1 = E'' := by
    simp [solveSSESM, E'', Etyped]
  have hret2 : (solveSSESM E).ret.2 = compMatrix (E''.image TypedEquation.toEquation) := by
    simp [solveSSESM, E'', Etyped]
  have hequiv : Equiv (E''.image TypedEquation.toEquation) E := by
    have h1 : TypedEquiv E'' Etyped := hteq.trans (reduce_equiv Etyped)
    rw [typedEquiv_iff, htyped_eq] at h1
    exact h1
  have hcard : E''.card ≤ 4 * (m * n) := by
    have hr := card_le_of_isKSpecial_of_isTypeAcyclic hspec' hacyc
    simp only [mul_zero, pow_zero, mul_one] at hr
    have hr' : (E''.card : ℝ) ≤ ((4 * (m * n) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr'
  have hGm : (posGraphCSR (E''.image TypedEquation.toEquation)).m ≤ 32 * (m * n) := by
    have h1 := posGraphCSR_m_le_of_zeroShort hshort
    omega
  have hΦ_iff : ∀ p q : Fin m × Fin n,
      compMatrix (E''.image TypedEquation.toEquation) p.1 p.2 =
        compMatrix (E''.image TypedEquation.toEquation) q.1 q.2 ↔
      genericSolution E p.1 p.2 = genericSolution E q.1 q.2 := by
    intro p q
    rw [compMatrix_eq_iff_genericSolution_eq]
    rw [genericSolution_eq_iff_reachable, genericSolution_eq_iff_reachable]
    exact (equiv_iff.mp hequiv) p q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hret1]; exact hequiv
  · rw [hret1]; exact hshort
  · rw [hret1]; exact hacyc
  · rw [hret1]; exact hcard
  · rw [hret2]; exact hΦ_iff
  · rw [hret2]
    exact (equiv_iff_isSolution_iff.mp hequiv _).mp (compMatrix_isSolution _)
  · simp only [solveSSESM, TimeM.time_bind, reduceM_time, reduceM_ret, TimeM.time_pure, add_zero,
      WorkCost.add_splitSteps]
    have hcard_typed : Etyped.card ≤ E.card := Finset.card_image_le
    dsimp only [Etyped] at hsteps hcard_typed ⊢
    omega
  · simp only [solveSSESM, TimeM.time_bind, reduceM_time, reduceM_ret, TimeM.time_pure, add_zero,
      WorkCost.add_msfEdges]
    have hcard_typed : Etyped.card ≤ E.card := Finset.card_image_le
    dsimp only [Etyped] at hmsf hcard_typed ⊢
    omega
  · rfl
  · rw [hret1]; exact hGm
  · intro w hfit
    rw [hret1] at hfit ⊢
    obtain ⟨y, hex, hout, _⟩ :=
      Cslib.Algorithms.WordRAM.DFS.sccCode_spec (posGraphCSR (E''.image TypedEquation.toEquation))
        hfit
    refine ⟨y, hex.mono ?_, hout⟩
    have hGn : (posGraphCSR (E''.image TypedEquation.toEquation)).n = m * n := rfl
    omega

end Papers.arxiv_2608_13408

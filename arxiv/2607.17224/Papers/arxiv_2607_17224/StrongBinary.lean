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
import Mathlib.Tactic.Ring

/-!
# Strong Binary Valuations: TEFX and TMMS Existence (Theorem 1 & Corollary 1)

Formalization of Section 3 (`\label{sec:strongbinval}`, `main.tex:191-561`) of
Kui-Wang Choi and Minming Li, *Temporal Fair Division of Indivisible Goods with Structured
Constraints* (`arXiv:2607.17224`).

We formalize Example 1 (`main.tex:215-225`), prove **Theorem 1** (`\label{thm:tefxbinval}`,
`main.tex:261-263`) via a computable finite-time algorithm minimizing prefix squared-utility
potentials lexicographically over positive-only assignments, and derive **Corollary 1**
(`\label{cor:tmms_existence}`, `main.tex:556-558`). The analysis of Algorithms 1 and 2, including
their valid invariants and compiling counterexamples to `\label{lemma:tefxgenbival-efx}` and
`\label{lemma:tefxgenbival-term}`, is isolated in `Papers.arxiv_2607_17224.StrongBinaryAlg2`.

## Main definitions

* `strongBinaryExample`: the 2-agent, 2-good example from `main.tex:215-225`.
* `prefixCount`, `prefixSqPotential`, `lexPotentialLT`, `bestPositiveAssign`,
  `strongBinaryUnitTEFXAlloc`, `strongBinaryTEFXAlloc`: computable finite-time TEFX allocation
  algorithm under strong binary valuations.

## Main results

* `strongBinaryExample_greedy_not_tefx`, `strongBinaryExample_backtracked_isTEFX`:
  verification of Example 1 (`main.tex:215-225`).
* `strongBinaryUnitTEFXAlloc_isTEFX`, `isComplete_strongBinaryTEFXAlloc`,
  `isTEFX_strongBinaryTEFXAlloc`, `thm_tefxbinval`: **Theorem 1 (`\label{thm:tefxbinval}`,
  `main.tex:261-263`)**.
* `isMMSOn_of_isEFX_of_binary`, `isTMMS_of_isTEFX_of_strongBinary`, `cor_tmms_existence`:
  **Corollary 1 (`\label{cor:tmms_existence}`, `main.tex:556-558`)**.
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Example (`main.tex:215-225`) -/

section Example1

/-- The 2-agent, 2-good strong binary instance from `main.tex:215-225`:
`v₁(g₀) = v₂(g₀) = 1`, `v₁(g₁) = 1`, `v₂(g₁) = 0`. -/
def strongBinaryExample : TemporalInstance 2 2 2 ℝ where
  val :=
    { weight := fun i g =>
        if i = 1 ∧ g = 1 then 0 else 1
      weight_nonneg := fun i g => by
        split_ifs <;> norm_num }
  arrival := id

theorem strongBinaryExample_isStrongBinary : strongBinaryExample.IsStrongBinary := by
  rw [TemporalInstance.isStrongBinary_iff]
  refine ⟨fun i g => ?_, fun g => ⟨0, ?_⟩⟩
  · dsimp only [strongBinaryExample]
    split_ifs <;> simp
  · simp [strongBinaryExample]

/-- Giving both goods to agent 0 fails EFX at round 2 (`main.tex:220`). -/
theorem strongBinaryExample_greedy_not_tefx :
    ¬ strongBinaryExample.IsTEFX (BundleAllocation.ofAssignment fun _ : Fin 2 => (0 : Fin 2)) := by
  rw [TemporalInstance.isTEFX_iff]
  intro hTEFX
  have h1 := hTEFX 1 1 0 1 (by simp [strongBinaryExample])
  have hB0 : (strongBinaryExample.prefixAlloc
      (BundleAllocation.ofAssignment fun _ : Fin 2 => (0 : Fin 2)) 1).bundle 0 = {0, 1} := by
    ext g; fin_cases g <;> simp [strongBinaryExample]
  have hB1 : (strongBinaryExample.prefixAlloc
      (BundleAllocation.ofAssignment fun _ : Fin 2 => (0 : Fin 2)) 1).bundle 1 = ∅ := by
    ext g; simp [strongBinaryExample]
  have hsdiff : ({0, 1} : Finset (Fin 2)) \ {1} = {0} := by decide
  simp only [AdditiveValuation.toMonotoneValuation_val] at h1
  rw [hB0, hB1, hsdiff] at h1
  simp only [AdditiveValuation.bundleVal_singleton, AdditiveValuation.bundleVal_empty,
    strongBinaryExample] at h1
  norm_num at h1

/-- Backtracking to assign `g₀` to agent 1 and `g₁` to agent 0 is complete and TEFX
(`main.tex:222-224`). -/
theorem strongBinaryExample_backtracked_isTEFX :
    let A := BundleAllocation.ofAssignment (fun g : Fin 2 => if g = 0 then (1 : Fin 2) else 0)
    A.IsComplete ∧ strongBinaryExample.IsTEFX A := by
  dsimp only
  set A := BundleAllocation.ofAssignment (fun g : Fin 2 => if g = 0 then (1 : Fin 2) else 0)
  refine ⟨BundleAllocation.isComplete_ofAssignment _, ?_⟩
  rw [TemporalInstance.isTEFX_iff]
  have h00 : (strongBinaryExample.prefixAlloc A 0).bundle 0 = ∅ := by
    ext g; fin_cases g <;> simp [A, strongBinaryExample]
  have h01 : (strongBinaryExample.prefixAlloc A 0).bundle 1 = {0} := by
    ext g; fin_cases g <;> simp [A, strongBinaryExample]
  have h10 : (strongBinaryExample.prefixAlloc A 1).bundle 0 = {1} := by
    ext g; fin_cases g <;> simp [A, strongBinaryExample]
  have h11 : (strongBinaryExample.prefixAlloc A 1).bundle 1 = {0} := by
    ext g; fin_cases g <;> simp [A, strongBinaryExample]
  intro t i j g hg
  simp only [AdditiveValuation.toMonotoneValuation_val]
  have hsingle : ∀ t j : Fin 2, ((strongBinaryExample.prefixAlloc A t).bundle j).card ≤ 1 := by
    intro t' j'
    fin_cases t' <;> fin_cases j'
    · change ((strongBinaryExample.prefixAlloc A 0).bundle 0).card ≤ 1; rw [h00]; decide
    · change ((strongBinaryExample.prefixAlloc A 0).bundle 1).card ≤ 1; rw [h01]; decide
    · change ((strongBinaryExample.prefixAlloc A 1).bundle 0).card ≤ 1; rw [h10]; decide
    · change ((strongBinaryExample.prefixAlloc A 1).bundle 1).card ≤ 1; rw [h11]; decide
  have hle1 := hsingle t j
  have hemp : (strongBinaryExample.prefixAlloc A t).bundle j \ {g} = ∅ := by
    rw [Finset.sdiff_singleton_eq_erase]
    have hcard : (((strongBinaryExample.prefixAlloc A t).bundle j).erase g).card = 0 := by
      rw [Finset.card_erase_of_mem hg]; omega
    exact Finset.card_eq_zero.1 hcard
  rw [hemp, AdditiveValuation.bundleVal_empty]
  exact strongBinaryExample.val.bundleVal_nonneg i _

end Example1

/-! ### Part 2: Lexicographic Prefix Squared-Utility Minimization (Theorem 1) -/

section PotentialDefs

variable {n m T : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]

/-- An item-to-agent assignment is positive-only when every item goes to an agent valuing it at
`1`. -/
def IsPositiveAssign (W : AdditiveValuation n m R) (a : Fin m → Fin n) : Prop :=
  ∀ g : Fin m, W.weight (a g) g = 1

instance instDecidableIsPositiveAssign (W : AdditiveValuation n m R) (a : Fin m → Fin n) :
    Decidable (IsPositiveAssign W a) :=
  inferInstanceAs (Decidable (∀ g : Fin m, W.weight (a g) g = 1))

/-- Number of goods arriving up to round `r` assigned to agent `k` under `a`. -/
@[expose] def prefixCount (a : Fin m → Fin n) (k : Fin n) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun g : Fin m => g ≤ r ∧ a g = k).card

/-- Squared-utility potential `Φ_a(r) = ∑_k (prefixCount a k r)²` at round `r`. -/
@[expose] def prefixSqPotential (a : Fin m → Fin n) (r : Fin m) : ℕ :=
  ∑ k : Fin n, (prefixCount a k r) ^ 2

/-- Strict lexicographic comparison on prefix squared-utility potential sequences
`(Φ_a(0), …, Φ_a(m - 1))`. -/
def lexPotentialLT (a b : Fin m → Fin n) : Prop :=
  ∃ r : Fin m,
    (∀ s : Fin m, s < r → prefixSqPotential a s = prefixSqPotential b s) ∧
      prefixSqPotential a r < prefixSqPotential b r

instance instDecidableLexPotentialLT (a b : Fin m → Fin n) : Decidable (lexPotentialLT a b) :=
  inferInstanceAs (Decidable (∃ r : Fin m,
    (∀ s : Fin m, s < r → prefixSqPotential a s = prefixSqPotential b s) ∧
      prefixSqPotential a r < prefixSqPotential b r))

private theorem lexPotentialLT_irrefl (a : Fin m → Fin n) : ¬ lexPotentialLT a a := by
  rintro ⟨r, _, hlt⟩
  exact lt_irrefl _ hlt

private theorem lexPotentialLT_trans {a b c : Fin m → Fin n}
    (hab : lexPotentialLT a b) (hbc : lexPotentialLT b c) : lexPotentialLT a c := by
  obtain ⟨r₁, heq₁, hlt₁⟩ := hab
  obtain ⟨r₂, heq₂, hlt₂⟩ := hbc
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · refine ⟨r₁, fun s hs => (heq₁ s hs).trans (heq₂ s (hs.trans h)), ?_⟩
    rwa [← heq₂ r₁ h]
  · exact ⟨r₁, fun s hs => (heq₁ s hs).trans (heq₂ s hs), hlt₁.trans hlt₂⟩
  · refine ⟨r₂, fun s hs => (heq₁ s (hs.trans h)).trans (heq₂ s hs), ?_⟩
    rwa [heq₁ r₂ h]

private theorem lexPotentialLT_of_le_of_lt {a b : Fin m → Fin n} {t : Fin m}
    (hle : ∀ r : Fin m, r ≤ t → prefixSqPotential a r ≤ prefixSqPotential b r)
    (hlt : prefixSqPotential a t < prefixSqPotential b t) :
    lexPotentialLT a b := by
  let D : Finset (Fin m) := Finset.univ.filter fun r =>
    r ≤ t ∧ prefixSqPotential a r ≠ prefixSqPotential b r
  have hDne : D.Nonempty := ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, le_rfl, hlt.ne⟩⟩
  let r₀ := D.min' hDne
  have hr₀ := (Finset.mem_filter.1 (D.min'_mem hDne)).2
  refine ⟨r₀, fun s hs => ?_, lt_of_le_of_ne (hle r₀ hr₀.1) hr₀.2⟩
  by_contra hne
  have hmem : s ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ s, hs.le.trans hr₀.1, hne⟩
  exact not_lt_of_ge (D.min'_le s hmem) hs

/-- Computable selection of a lexicographic-potential-minimal assignment from a nonempty list. -/
@[expose] def minLexAssign : (xs : List (Fin m → Fin n)) → xs ≠ [] → (Fin m → Fin n)
  | [], h => absurd rfl h
  | [a], _ => a
  | a :: b :: rest, _ =>
    let best := minLexAssign (b :: rest) (List.cons_ne_nil _ _)
    if lexPotentialLT a best then a else best

private theorem minLexAssign_mem :
    ∀ (xs : List (Fin m → Fin n)) (h : xs ≠ []), minLexAssign xs h ∈ xs
  | [], h => absurd rfl h
  | [a], _ => List.mem_singleton_self a
  | a :: b :: rest, _ => by
    dsimp only [minLexAssign]
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (minLexAssign_mem (b :: rest) (List.cons_ne_nil _ _))

private theorem minLexAssign_le :
    ∀ (xs : List (Fin m → Fin n)) (h : xs ≠ []) (x : Fin m → Fin n),
      x ∈ xs → ¬ lexPotentialLT x (minLexAssign xs h)
  | [], h, _, _ => absurd rfl h
  | [a], _, x, hx => by
    rw [List.mem_singleton.1 hx]
    exact lexPotentialLT_irrefl a
  | a :: b :: rest, _, x, hx => by
    have ih := minLexAssign_le (b :: rest) (List.cons_ne_nil _ _)
    dsimp only [minLexAssign]
    set best := minLexAssign (b :: rest) (List.cons_ne_nil _ _)
    split_ifs with hab
    · rcases List.mem_cons.1 hx with rfl | hrest
      · exact lexPotentialLT_irrefl x
      · intro hxa
        exact ih x hrest (lexPotentialLT_trans hxa hab)
    · rcases List.mem_cons.1 hx with rfl | hrest
      · exact hab
      · exact ih x hrest

/-- Computable list of all positive-only assignments for `W`. -/
@[expose] def positiveAssignments (W : AdditiveValuation n m R) : List (Fin m → Fin n) :=
  (BundleAllocation.allAssignments n m).filter (fun a => decide (IsPositiveAssign W a))

/-- Under strong binary valuations, at least one positive-only assignment exists. -/
theorem positiveAssignments_ne_nil (W : AdditiveValuation n m R)
    (hSB : (∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) ∧ ∀ g, ∃ i, 0 < W.weight i g) :
    positiveAssignments W ≠ [] := by
  have hex : ∀ g : Fin m, (Finset.univ.filter fun i : Fin n => W.weight i g = 1).Nonempty := by
    intro g
    obtain ⟨i, hi⟩ := hSB.2 g
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
    rcases hSB.1 i g with h0 | h1
    · exact absurd (h0 ▸ hi) (lt_irrefl 0)
    · exact h1
  let a : Fin m → Fin n := fun g =>
    (Finset.univ.filter fun i : Fin n => W.weight i g = 1).min' (hex g)
  have ha : IsPositiveAssign W a := fun g =>
    (Finset.mem_filter.1 (Finset.min'_mem _ (hex g))).2
  have hmem : a ∈ positiveAssignments W :=
    List.mem_filter.2 ⟨BundleAllocation.mem_allAssignments a, decide_eq_true ha⟩
  exact List.ne_nil_of_mem hmem

/-- Computable lexicographic-potential-minimal positive-only assignment under strong binary
valuations. -/
@[expose] def bestPositiveAssign (W : AdditiveValuation n m R)
    (hSB : (∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) ∧ ∀ g, ∃ i, 0 < W.weight i g) :
    Fin m → Fin n :=
  minLexAssign (positiveAssignments W) (positiveAssignments_ne_nil W hSB)

theorem bestPositiveAssign_isPositive (W : AdditiveValuation n m R)
    (hSB : (∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) ∧ ∀ g, ∃ i, 0 < W.weight i g) :
    IsPositiveAssign W (bestPositiveAssign W hSB) := by
  have hmem : bestPositiveAssign W hSB ∈ positiveAssignments W :=
    minLexAssign_mem (positiveAssignments W) (positiveAssignments_ne_nil W hSB)
  exact of_decide_eq_true (List.mem_filter.1 hmem).2

theorem bestPositiveAssign_min (W : AdditiveValuation n m R)
    (hSB : (∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) ∧ ∀ g, ∃ i, 0 < W.weight i g)
    {b : Fin m → Fin n} (hb : IsPositiveAssign W b) :
    ¬ lexPotentialLT b (bestPositiveAssign W hSB) :=
  minLexAssign_le _ _ b
    (List.mem_filter.2 ⟨BundleAllocation.mem_allAssignments b, decide_eq_true hb⟩)

/-- Computable finite-time TEFX allocation for a canonical unit-round strong binary instance
(`arrival = id`). -/
@[expose] def strongBinaryUnitTEFXAlloc (I : TemporalInstance n m m R) (hSB : I.IsStrongBinary) :
    BundleAllocation n m :=
  BundleAllocation.ofAssignment
    (bestPositiveAssign I.val ((TemporalInstance.isStrongBinary_iff I).1 hSB))

/-- Computable finite-time TEFX allocation for any strong binary temporal fair division instance
(generalizing from unit-round to arbitrary multi-item rounds via Lemma 2). -/
@[expose] def strongBinaryTEFXAlloc (I : TemporalInstance n m T R) (hSB : I.IsStrongBinary) :
    BundleAllocation n m :=
  pullBackUnitRoundAlloc I
    (strongBinaryUnitTEFXAlloc (toUnitRoundInstance I) (toUnitRoundInstance_isStrongBinary hSB))

theorem isComplete_strongBinaryTEFXAlloc (I : TemporalInstance n m T R) (hSB : I.IsStrongBinary) :
    (strongBinaryTEFXAlloc I hSB).IsComplete :=
  isComplete_pullBackUnitRoundAlloc I (BundleAllocation.isComplete_ofAssignment _)

/-- Under binary valuations, agent `i`'s valuation of `S` equals the cardinality of the goods in
`S` valued `1` by `i`. -/
theorem bundleVal_eq_card_filter_one {W : AdditiveValuation n m R}
    (hbin : ∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) (i : Fin n) (S : Finset (Fin m)) :
    W.bundleVal i S = ((S.filter fun g => W.weight i g = 1).card : R) := by
  rw [AdditiveValuation.bundleVal,
    ← Finset.sum_filter_add_sum_filter_not S (fun g => W.weight i g = 1)]
  have h0 : ∑ g ∈ S.filter (fun g => ¬ W.weight i g = 1), W.weight i g = 0 :=
    Finset.sum_eq_zero fun g hg => (hbin i g).resolve_right (Finset.mem_filter.1 hg).2
  have h1 : ∑ g ∈ S.filter (fun g => W.weight i g = 1), W.weight i g =
      ((S.filter fun g => W.weight i g = 1).card : R) := by
    calc ∑ g ∈ S.filter (fun g => W.weight i g = 1), W.weight i g
        = ∑ _g ∈ S.filter (fun g => W.weight i g = 1), (1 : R) :=
          Finset.sum_congr rfl fun g hg => (Finset.mem_filter.1 hg).2
      _ = ((S.filter fun g => W.weight i g = 1).card : R) := by simp
  rw [h0, add_zero, h1]

private theorem bundleVal_own_eq_prefixCount {I : TemporalInstance n m m R} {a : Fin m → Fin n}
    (hpos : IsPositiveAssign I.val a) (harr : I.arrival = id) (k : Fin n) (r : Fin m) :
    I.val.bundleVal k ((I.prefixAlloc (BundleAllocation.ofAssignment a) r).bundle k) =
      (prefixCount a k r : R) := by
  have hset : (I.prefixAlloc (BundleAllocation.ofAssignment a) r).bundle k =
      Finset.univ.filter fun g : Fin m => g ≤ r ∧ a g = k := by
    ext g
    simp [TemporalInstance.prefixAlloc_bundle, harr, and_comm]
  rw [hset, AdditiveValuation.bundleVal]
  calc ∑ g ∈ Finset.univ.filter (fun g : Fin m => g ≤ r ∧ a g = k), I.val.weight k g
      = ∑ _g ∈ Finset.univ.filter (fun g : Fin m => g ≤ r ∧ a g = k), (1 : R) :=
        Finset.sum_congr rfl fun g hg => by
          have hak : a g = k := (Finset.mem_filter.1 hg).2.2
          rw [← hak]
          exact hpos g
    _ = (prefixCount a k r : R) := by simp [prefixCount]

private theorem prefixCount_mono (a : Fin m → Fin n) (k : Fin n) {r₁ r₂ : Fin m}
    (hr : r₁ ≤ r₂) : prefixCount a k r₁ ≤ prefixCount a k r₂ :=
  Finset.card_le_card fun _ hg => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.1.trans hr, hg.2⟩

private theorem prefixCount_update_self {a : Fin m → Fin n} {s r : Fin m} {i j : Fin n}
    (hij : i ≠ j) (has : a s = j) (hsr : s ≤ r) :
    prefixCount (Function.update a s i) i r = prefixCount a i r + 1 := by
  have hset : (Finset.univ.filter fun g : Fin m => g ≤ r ∧ Function.update a s i g = i) =
      insert s (Finset.univ.filter fun g : Fin m => g ≤ r ∧ a g = i) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne g s with rfl | hgs
    · simp [hsr]
    · simp [hgs]
  have hsnot : s ∉ Finset.univ.filter (fun g : Fin m => g ≤ r ∧ a g = i) := by
    simp [has, hij.symm]
  rw [prefixCount, hset, Finset.card_insert_of_notMem hsnot, prefixCount]

private theorem prefixCount_update_old {a : Fin m → Fin n} {s r : Fin m} {i j : Fin n}
    (hij : i ≠ j) (has : a s = j) (hsr : s ≤ r) :
    prefixCount (Function.update a s i) j r + 1 = prefixCount a j r := by
  have hset : (Finset.univ.filter fun g : Fin m => g ≤ r ∧ a g = j) =
      insert s (Finset.univ.filter fun g : Fin m => g ≤ r ∧ Function.update a s i g = j) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne g s with rfl | hgs
    · simp [hsr, has]
    · simp [hgs]
  have hsnot : s ∉ Finset.univ.filter (fun g : Fin m => g ≤ r ∧ Function.update a s i g = j) := by
    simp [hij]
  rw [prefixCount, prefixCount, hset, Finset.card_insert_of_notMem hsnot]

private theorem prefixCount_update_other {a : Fin m → Fin n} {s r : Fin m} {i j k : Fin n}
    (has : a s = j) (hki : k ≠ i) (hkj : k ≠ j) :
    prefixCount (Function.update a s i) k r = prefixCount a k r := by
  rw [prefixCount, prefixCount]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases eq_or_ne g s with rfl | hgs
  · simp [has, hki.symm, hkj.symm]
  · rw [Function.update_of_ne hgs]

private theorem prefixSqPotential_update_lt_of_lt {a : Fin m → Fin n} {s r : Fin m} {i j : Fin n}
    (hij : i ≠ j) (has : a s = j) (hsr : s ≤ r)
    (hgap : prefixCount a i r + 2 ≤ prefixCount a j r) :
    prefixSqPotential (Function.update a s i) r < prefixSqPotential a r := by
  set b := Function.update a s i
  have hbi : prefixCount b i r = prefixCount a i r + 1 := prefixCount_update_self hij has hsr
  have hbj : prefixCount b j r + 1 = prefixCount a j r := prefixCount_update_old hij has hsr
  have hbo : ∀ k : Fin n, k ≠ i → k ≠ j → prefixCount b k r = prefixCount a k r :=
    fun k hki hkj => prefixCount_update_other has hki hkj
  have hsplit (f : Fin n → ℕ) :
      ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    have hj_er : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f hj_er, add_assoc]
  rw [prefixSqPotential, prefixSqPotential, hsplit, hsplit]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, prefixCount b k r ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, prefixCount a k r ^ 2 :=
    Finset.sum_congr rfl fun k hk => by
      rw [hbo k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]
  rw [hrest, hbi, ← hbj]
  have hsq : (prefixCount a i r + 1) ^ 2 + prefixCount b j r ^ 2 <
      prefixCount a i r ^ 2 + (prefixCount b j r + 1) ^ 2 := by
    have hlt : prefixCount a i r < prefixCount b j r := by omega
    nlinarith
  omega

private theorem prefixSqPotential_update_le_of_le {a : Fin m → Fin n} {s r : Fin m} {i j : Fin n}
    (hij : i ≠ j) (has : a s = j) (hsr : s ≤ r)
    (hgap : prefixCount a i r + 1 ≤ prefixCount a j r) :
    prefixSqPotential (Function.update a s i) r ≤ prefixSqPotential a r := by
  set b := Function.update a s i
  have hbi : prefixCount b i r = prefixCount a i r + 1 := prefixCount_update_self hij has hsr
  have hbj : prefixCount b j r + 1 = prefixCount a j r := prefixCount_update_old hij has hsr
  have hbo : ∀ k : Fin n, k ≠ i → k ≠ j → prefixCount b k r = prefixCount a k r :=
    fun k hki hkj => prefixCount_update_other has hki hkj
  have hsplit (f : Fin n → ℕ) :
      ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    have hj_er : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f hj_er, add_assoc]
  rw [prefixSqPotential, prefixSqPotential, hsplit, hsplit]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, prefixCount b k r ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, prefixCount a k r ^ 2 :=
    Finset.sum_congr rfl fun k hk => by
      rw [hbo k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]
  rw [hrest, hbi, ← hbj]
  have hsq : (prefixCount a i r + 1) ^ 2 + prefixCount b j r ^ 2 ≤
      prefixCount a i r ^ 2 + (prefixCount b j r + 1) ^ 2 := by
    have hle : prefixCount a i r ≤ prefixCount b j r := by omega
    nlinarith
  omega

end PotentialDefs

section Theorem1Proof

variable {n m T : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Core correctness theorem for unit-round strong binary instances: minimizing the prefix
squared-utility potential sequence lexicographically produces a complete TEFX allocation. -/
theorem strongBinaryUnitTEFXAlloc_isTEFX (I : TemporalInstance n m m R) (harr : I.arrival = id)
    (hSB : I.IsStrongBinary) :
    I.IsTEFX (strongBinaryUnitTEFXAlloc I hSB) := by
  have hSB' := (TemporalInstance.isStrongBinary_iff I).1 hSB
  set a := bestPositiveAssign I.val hSB'
  have hpos : IsPositiveAssign I.val a := bestPositiveAssign_isPositive I.val hSB'
  have hmin : ∀ b, IsPositiveAssign I.val b → ¬ lexPotentialLT b a :=
    fun _ hb => bestPositiveAssign_min I.val hSB' hb
  rw [TemporalInstance.isTEFX_iff]
  intro t i j g₀ hg₀
  by_contra hlt_real
  push Not at hlt_real
  simp only [AdditiveValuation.toMonotoneValuation_val, strongBinaryUnitTEFXAlloc] at hlt_real
  have hij : i ≠ j := by
    rintro rfl
    exact not_lt_of_ge (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun _ _ _ => I.val.weight_nonneg i _) hlt_real
  have hg₀' : g₀ ∈ (I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j := hg₀
  have hBj_eq : (I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j =
      Finset.univ.filter fun g : Fin m => g ≤ t ∧ a g = j := by
    ext g
    simp [TemporalInstance.prefixAlloc_bundle, harr, and_comm]
  have hui : I.val.bundleVal i ((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle i) =
      (prefixCount a i t : R) := bundleVal_own_eq_prefixCount hpos harr i t
  have hrem : I.val.bundleVal i
      ((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}) =
      ((((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}).filter
        fun g => I.val.weight i g = 1).card : R) :=
    bundleVal_eq_card_filter_one hSB'.1 i _
  rw [hui, hrem] at hlt_real
  have hlt_nat : prefixCount a i t <
      (((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}).filter
        fun g => I.val.weight i g = 1).card := Nat.cast_lt.1 hlt_real
  let S : Finset (Fin m) :=
    ((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j).filter
      fun g => I.val.weight i g = 1
  have hrem_le_S : (((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}).filter
      fun g => I.val.weight i g = 1).card ≤ S.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hrem_le_uj : (((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}).filter
      fun g => I.val.weight i g = 1).card ≤ prefixCount a j t - 1 := by
    calc (((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}).filter
          fun g => I.val.weight i g = 1).card
        ≤ ((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j \ {g₀}).card :=
          Finset.card_filter_le _ _
      _ = ((I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j).card - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg₀'),
            Finset.card_singleton]
      _ = prefixCount a j t - 1 := by rw [hBj_eq, prefixCount]
  have hgap_t : prefixCount a i t + 2 ≤ prefixCount a j t := by omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  let s : Fin m := S.max' hSne
  have hsS : s ∈ S := S.max'_mem hSne
  have hs_mem : s ∈ (I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j :=
    (Finset.mem_filter.1 hsS).1
  have hsi_one : I.val.weight i s = 1 := (Finset.mem_filter.1 hsS).2
  have hs_le_t : s ≤ t := by
    rw [hBj_eq] at hs_mem
    exact (Finset.mem_filter.1 hs_mem).2.1
  have has_j : a s = j := by
    rw [hBj_eq] at hs_mem
    exact (Finset.mem_filter.1 hs_mem).2.2
  have hS_sub_s : S ⊆ Finset.univ.filter (fun g : Fin m => g ≤ s ∧ a g = j) := by
    intro g hg
    have hg_le_s : g ≤ s := S.le_max' g hg
    have hg_Bj : g ∈ (I.prefixAlloc (BundleAllocation.ofAssignment a) t).bundle j :=
      (Finset.mem_filter.1 hg).1
    rw [hBj_eq] at hg_Bj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ g, hg_le_s, (Finset.mem_filter.1 hg_Bj).2.2⟩
  have hS_le_ujs : S.card ≤ prefixCount a j s := Finset.card_le_card hS_sub_s
  let b := Function.update a s i
  have hb_pos : IsPositiveAssign I.val b := fun g => by
    rcases eq_or_ne g s with rfl | hgs
    · simp [b, hsi_one]
    · simp [b, Function.update_of_ne hgs, hpos g]
  have hlex : lexPotentialLT b a := by
    refine lexPotentialLT_of_le_of_lt (t := t) (fun r hrt => ?_) ?_
    · rcases lt_or_ge r s with hrs | hsr
      · have heq : prefixSqPotential b r = prefixSqPotential a r := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [prefixCount, prefixCount]
          congr 2
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hgr, hbg⟩
            have hgs : g ≠ s := (lt_of_le_of_lt hgr hrs).ne
            exact ⟨hgr, by simpa [b, Function.update_of_ne hgs] using hbg⟩
          · rintro ⟨hgr, hag⟩
            have hgs : g ≠ s := (lt_of_le_of_lt hgr hrs).ne
            exact ⟨hgr, by simp [b, Function.update_of_ne hgs, hag]⟩
        exact heq.le
      · have hgap_r : prefixCount a i r + 1 ≤ prefixCount a j r := by
          have hi_le : prefixCount a i r ≤ prefixCount a i t := prefixCount_mono a i hrt
          have hj_ge : prefixCount a j s ≤ prefixCount a j r := prefixCount_mono a j hsr
          omega
        exact prefixSqPotential_update_le_of_le hij has_j hsr hgap_r
    · exact prefixSqPotential_update_lt_of_lt hij has_j hs_le_t hgap_t
  exact hmin b hb_pos hlex

theorem isTEFX_strongBinaryTEFXAlloc (I : TemporalInstance n m T R) (hSB : I.IsStrongBinary) :
    I.IsTEFX (strongBinaryTEFXAlloc I hSB) :=
  isTEFX_pullBackUnitRoundAlloc I
    (strongBinaryUnitTEFXAlloc_isTEFX (toUnitRoundInstance I) rfl
      (toUnitRoundInstance_isStrongBinary hSB))

/-- **Theorem 1 (`\label{thm:tefxbinval}`, `main.tex:261-263`)**: every strong binary valuation
temporal fair division instance admits a complete TEFX allocation computable in finite time. -/
theorem thm_tefxbinval (I : TemporalInstance n m T R) (hSB : I.IsStrongBinary) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ I.IsTEFX A :=
  ⟨strongBinaryTEFXAlloc I hSB,
    isComplete_strongBinaryTEFXAlloc I hSB,
    isTEFX_strongBinaryTEFXAlloc I hSB⟩

end Theorem1Proof

/-! ### Part 3: Corollary 1 (`\label{cor:tmms_existence}`, `main.tex:556-561`) -/

section Corollary1

variable {n m T : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Under binary valuations, any EFX allocation of `S` is also MMS on `S`. -/
theorem isMMSOn_of_isEFX_of_binary {W : AdditiveValuation n m R} (hn : 0 < n)
    (hbin : ∀ i g, W.weight i g = 0 ∨ W.weight i g = 1)
    {S : Finset (Fin m)} {A : BundleAllocation n m}
    (hS : A.allocatedGoods = S) (hEFX : IsEFX W A) :
    IsMMSOn W hn S A := by
  rw [isMMSOn_iff]
  intro i
  rw [maximinShare_le_iff]
  intro B hB
  let u (X : Finset (Fin m)) : ℕ := (X.filter fun g => W.weight i g = 1).card
  have hval (X : Finset (Fin m)) : W.bundleVal i X = (u X : R) :=
    bundleVal_eq_card_filter_one hbin i X
  have hsum_eq (C : BundleAllocation n m) (hC : C.allocatedGoods = S) :
      ∑ k : Fin n, u (C.bundle k) = u S := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (fun k => (C.bundle k).filter fun g => W.weight i g = 1) := by
      intro x _ y _ hxy
      exact (C.pairwiseDisjoint hxy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [← hC, BundleAllocation.mem_allocatedGoods]
    exact ⟨fun ⟨k, hk, hw⟩ => ⟨⟨k, hk⟩, hw⟩, fun ⟨⟨k, hk⟩, hw⟩ => ⟨k, hk, hw⟩⟩
  have hEFX_u (j : Fin n) : u (A.bundle j) ≤ u (A.bundle i) + 1 := by
    rcases (A.bundle j).eq_empty_or_nonempty with hemp | ⟨g, hg⟩
    · simp [u, hemp]
    · have hle := hEFX i j g hg
      simp only [AdditiveValuation.toMonotoneValuation_val] at hle
      have hadd := W.bundleVal_sdiff_singleton_add (i := i) hg
      have hwg : W.weight i g ≤ 1 := by
        rcases hbin i g with h0 | h1
        · rw [h0]; exact zero_le_one
        · rw [h1]
      have hbound : W.bundleVal i (A.bundle j) ≤ W.bundleVal i (A.bundle i) + 1 := by
        rw [← hadd]
        exact add_le_add hle hwg
      rw [hval, hval] at hbound
      exact Nat.cast_le (α := R).1 (by simpa [Nat.cast_add, Nat.cast_one] using hbound)
  have hsumA_le : ∑ j : Fin n, u (A.bundle j) ≤ n * u (A.bundle i) + (n - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => u (A.bundle j)) (Finset.mem_univ i)]
    have her : ∑ j ∈ Finset.univ.erase i, u (A.bundle j) ≤ (n - 1) * (u (A.bundle i) + 1) := by
      calc ∑ j ∈ Finset.univ.erase i, u (A.bundle j)
          ≤ ∑ _j ∈ Finset.univ.erase i, (u (A.bundle i) + 1) :=
            Finset.sum_le_sum fun j _ => hEFX_u j
        _ = (Finset.univ.erase i).card * (u (A.bundle i) + 1) := by simp
        _ = (n - 1) * (u (A.bundle i) + 1) := by simp
    have hmul : u (A.bundle i) + (n - 1) * (u (A.bundle i) + 1) = n * u (A.bundle i) + (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.succ_mul]; ring
    omega
  by_contra hno
  push Not at hno
  have hsumB_ge : n * (u (A.bundle i) + 1) ≤ ∑ k : Fin n, u (B.bundle k) := by
    calc n * (u (A.bundle i) + 1)
        = ∑ _k : Fin n, (u (A.bundle i) + 1) := by simp
      _ ≤ ∑ k : Fin n, u (B.bundle k) := Finset.sum_le_sum fun k _ => by
          have hlt := hno k
          rw [hval, hval] at hlt
          exact Nat.cast_lt.1 hlt
  have heq_sums : ∑ k : Fin n, u (B.bundle k) = ∑ j : Fin n, u (A.bundle j) :=
    (hsum_eq B hB).trans (hsum_eq A hS).symm
  rw [Nat.mul_add_one] at hsumB_ge
  omega

/-- **Corollary 1 (`\label{cor:tmms_existence}`, first claim, `main.tex:556-558`)**: under strong
binary valuations, every complete TEFX allocation is also TMMS. -/
theorem isTMMS_of_isTEFX_of_strongBinary (I : TemporalInstance n m T R) (hn : 0 < n)
    (hSB : I.IsStrongBinary) {A : BundleAllocation n m} (hcomp : A.IsComplete)
    (hTEFX : I.IsTEFX A) :
    I.IsTMMS hn A := by
  rw [TemporalInstance.isTMMS_iff]
  intro t
  exact isMMSOn_of_isEFX_of_binary hn ((TemporalInstance.isStrongBinary_iff I).1 hSB).1
    (I.allocatedGoods_prefixAlloc_of_isComplete hcomp t)
    ((TemporalInstance.isTEFX_iff I A).1 hTEFX t)

/-- **Corollary 1 (`\label{cor:tmms_existence}`, existence claim, `main.tex:556-558`)**: under
strong binary valuations, a complete TMMS allocation exists and is computed in finite time by
`strongBinaryTEFXAlloc`. -/
theorem cor_tmms_existence (I : TemporalInstance n m T R) (hn : 0 < n) (hSB : I.IsStrongBinary) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ I.IsTMMS hn A :=
  ⟨strongBinaryTEFXAlloc I hSB,
    isComplete_strongBinaryTEFXAlloc I hSB,
    isTMMS_of_isTEFX_of_strongBinary I hn hSB
      (isComplete_strongBinaryTEFXAlloc I hSB)
      (isTEFX_strongBinaryTEFXAlloc I hSB)⟩

end Corollary1

end Papers.arxiv_2607_17224

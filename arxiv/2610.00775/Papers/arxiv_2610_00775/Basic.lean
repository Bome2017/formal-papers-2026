module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralTrinomial
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.Motzkin

import PaperLib.Combinatorics.Enumerative.Lukasiewicz

/-!
# Motzkin Prefixes and OEIS A005773: Combinatorial Foundations

Combinatorial definitions, bijections with Motzkin excursions and nonnegative ternary walks,
exponential bounds, last-zero-visit decompositions, and initial evaluations for the Motzkin-prefix
sequence $\mathcal{MP}_n$ and the shifted perfect lattice sequence $a_n$ (OEIS A005773) studied in
Section 1 of Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`).

## Main declarations

- **Motzkin path height bounds**: `motzkinPath_le_add`, `motzkinPath_le_of_zero_left`,
  `motzkinPath_le_of_nonempty`, `motzkinPath_isEmpty_of_lt`.
- **Motzkin prefixes and OEIS A005773**: `MotzkinPrefix`, `motzkinPrefixEquivFin`,
  `instFintypeMotzkinPrefix`, `motzkinPrefixCount`, `perfectLatticeCount`,
  `motzkinPrefixCount_eq_sum_card`, `card_motzkinPath_zero_zero`,
  `motzkinPrefixCount_eq_nonnegTernaryWalkCount`, `two_mul_motzkinPrefixCount`,
  `motzkinPrefixCount_pos`, `perfectLatticeCount_pos`, `motzkinPrefixCount_le_three_pow`,
  `perfectLatticeCount_le_three_pow`.
- **Last-zero-visit decomposition and initial values**:
  `motzkinPrefixCount_eq_sum_motzkin_mul`, `perfectLatticeCount_succ_eq_sum_motzkin_mul`,
  `motzkinPrefixCount_zero`..`motzkinPrefixCount_two`,
  `perfectLatticeCount_zero`..`perfectLatticeCount_three`.

## Source correspondence

Source: `Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Section 1, lines 94–108, and Section 3, Proposition 3.2):
- Motzkin prefixes $\mathcal{MP}_n$ and OEIS A005773 $a_n$: `MotzkinPrefix`, `motzkinPrefixCount`,
  `perfectLatticeCount`, `perfectLatticeCount_zero`, `perfectLatticeCount_succ`.
- Initial values $\mathcal{MP}_n = 1, 2, 5$ and $a_n = 1, 1, 2, 5$ (with
  $\mathcal{MP}_3..\mathcal{MP}_8$ and $a_4..a_9$ in `GeneratingFunctions.lean`):
  `motzkinPrefixCount_zero`..`_two` and `perfectLatticeCount_zero`..`_three`.
- Last-zero-visit convolution $a_{n+1} = \sum_{k=0}^n M_k a_{n-k}$:
  `motzkinPrefixCount_eq_sum_motzkin_mul`, `perfectLatticeCount_succ_eq_sum_motzkin_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2610_00775

open Combinatorics

/-- Final height bound `l ≤ j + p` for any `Combinatorics.MotzkinPath p j l`. -/
theorem motzkinPath_le_add {p j l : ℕ} (ω : MotzkinPath p j l) : l ≤ j + p := by
  induction ω with
  | nil _ => omega
  | @cons _ j _ _ s hs _ ih =>
    cases s with
    | up => obtain rfl := Option.some.inj hs; omega
    | level => obtain rfl := Option.some.inj hs; omega
    | down => cases j with | zero => simp at hs | succ _ => obtain rfl := Option.some.inj hs; omega

/-- A Motzkin path of length `n` from height `0` ends at height `l ≤ n`. -/
theorem motzkinPath_le_of_zero_left {n l : ℕ} (ω : MotzkinPath n 0 l) : l ≤ n := by
  simpa using motzkinPath_le_add ω

/-- If `Combinatorics.MotzkinPath n 0 l` is nonempty, then `l ≤ n`. -/
theorem motzkinPath_le_of_nonempty {n l : ℕ} (h : Nonempty (MotzkinPath n 0 l)) : l ≤ n :=
  let ⟨ω⟩ := h; motzkinPath_le_of_zero_left ω

/-- When `n < l`, `Combinatorics.MotzkinPath n 0 l` is empty. -/
theorem motzkinPath_isEmpty_of_lt {n l : ℕ} (h : n < l) : IsEmpty (MotzkinPath n 0 l) :=
  ⟨fun ω ↦ absurd (motzkinPath_le_of_zero_left ω) (not_le.mpr h)⟩

/-- A **Motzkin prefix** of length `n`: a lattice path of length `n` starting at `(0, 0)` with
steps `(1, 1)`, `(1, 0)`, `(1, -1)` that never goes below the horizontal axis, paired with its
final height `l : ℕ`. -/
abbrev MotzkinPrefix (n : ℕ) : Type := Σ l : ℕ, MotzkinPath n 0 l

/-- Canonical equivalence bounding the final height `l` of a `MotzkinPrefix n` by `Fin (n + 1)`. -/
def motzkinPrefixEquivFin (n : ℕ) :
    MotzkinPrefix n ≃ Σ l : Fin (n + 1), MotzkinPath n 0 l.val :=
  { toFun := fun x ↦ ⟨⟨x.1, Nat.lt_succ_of_le (motzkinPath_le_of_zero_left x.2)⟩, x.2⟩
    invFun := fun y ↦ ⟨y.1.val, y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp, grind =] theorem motzkinPrefixEquivFin_apply {n : ℕ} (x : MotzkinPrefix n) :
    motzkinPrefixEquivFin n x = ⟨⟨x.1, Nat.lt_succ_of_le (motzkinPath_le_of_zero_left x.2)⟩, x.2⟩ :=
  rfl

@[simp, grind =] theorem motzkinPrefixEquivFin_symm_apply {n : ℕ}
    (y : Σ l : Fin (n + 1), MotzkinPath n 0 l.val) :
    (motzkinPrefixEquivFin n).symm y = ⟨y.1.val, y.2⟩ := rfl

/-- Finite enumeration instance on `MotzkinPrefix n`. -/
instance instFintypeMotzkinPrefix (n : ℕ) : Fintype (MotzkinPrefix n) :=
  Fintype.ofEquiv _ (motzkinPrefixEquivFin n).symm

/-- The number $\mathcal{MP}_n$ of Motzkin prefixes of length `n`. -/
def motzkinPrefixCount (n : ℕ) : ℕ := Fintype.card (MotzkinPrefix n)

/-- Unfolding formula for `motzkinPrefixCount`. -/
theorem motzkinPrefixCount_def (n : ℕ) : motzkinPrefixCount n = Fintype.card (MotzkinPrefix n) :=
  rfl

/-- Decomposition of `motzkinPrefixCount n` by final height `l ∈ {0, ..., n}`. -/
theorem motzkinPrefixCount_eq_sum_card (n : ℕ) :
    motzkinPrefixCount n = ∑ l ∈ Finset.range (n + 1), Fintype.card (MotzkinPath n 0 l) := by
  rw [motzkinPrefixCount_def, Fintype.card_congr (motzkinPrefixEquivFin n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun l ↦ Fintype.card (MotzkinPath n 0 l))]

/-- The `n`-th perfect lattice number $a_n$ (OEIS A005773), defined by $a_0 = 1$ and
$a_{n + 1} = \mathcal{MP}_n$. -/
def perfectLatticeCount : ℕ → ℕ | 0 => 1 | n + 1 => motzkinPrefixCount n

/-- Pattern-matching characterization of `perfectLatticeCount`. -/
theorem perfectLatticeCount_def (n : ℕ) :
    perfectLatticeCount n = match n with | 0 => 1 | m + 1 => motzkinPrefixCount m := by
  cases n <;> rfl

/-- Initial term $a_0 = 1$ of OEIS A005773. -/
@[simp, grind =] theorem perfectLatticeCount_zero : perfectLatticeCount 0 = 1 := rfl

/-- Shift relation $a_{n + 1} = \mathcal{MP}_n$ between OEIS A005773 and Motzkin-prefix counts. -/
@[simp, grind =] theorem perfectLatticeCount_succ (n : ℕ) :
    perfectLatticeCount (n + 1) = motzkinPrefixCount n := rfl

section StepWords

private def stepDelta : MotzkinStep → ℤ | .up => 1 | .level => 0 | .down => -1
private lemma stepDelta_bounds (s : MotzkinStep) : -1 ≤ stepDelta s ∧ stepDelta s ≤ 1 := by
  cases s <;> decide
private def deltaToStep (z : ℤ) : MotzkinStep :=
  if z = 1 then .up else if z = 0 then .level else .down
private lemma deltaToStep_stepDelta (s : MotzkinStep) : deltaToStep (stepDelta s) = s := by
  cases s <;> rfl
private lemma stepDelta_deltaToStep {z : ℤ} (h1 : -1 ≤ z) (h2 : z ≤ 1) :
    stepDelta (deltaToStep z) = z := by
  unfold deltaToStep; rcases (show z = 1 ∨ z = 0 ∨ z = -1 by omega) with rfl | rfl | rfl <;> rfl
private lemma nextHeight?_eq_some_stepDelta {y y' : ℕ} {s : MotzkinStep}
    (h : s.nextHeight? y = some y') : (y' : ℤ) = (y : ℤ) + stepDelta s := by
  cases s with
  | up => obtain rfl := Option.some.inj h; simp [stepDelta]
  | level => obtain rfl := Option.some.inj h; simp [stepDelta]
  | down =>
    cases y with | zero => simp at h | succ _ => obtain rfl := Option.some.inj h; simp [stepDelta]

private def stepSum {p : ℕ} (w : Fin p → MotzkinStep) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < t), stepDelta (w i)
private lemma stepSum_zero {p : ℕ} (w : Fin p → MotzkinStep) : stepSum w 0 = 0 := by simp [stepSum]
private lemma stepSum_succ {p : ℕ} (w : Fin p → MotzkinStep) {t : ℕ} (ht : t < p) :
    stepSum w (t + 1) = stepSum w t + stepDelta (w ⟨t, ht⟩) := by
  have hset : Finset.univ.filter (fun i : Fin p ↦ i.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin p ↦ i.val < t)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold stepSum; rw [hset, Finset.sum_insert (by simp), add_comm]
private lemma height_eq_stepSum {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin (p + 1)) :
    (ω.height t : ℤ) = (j : ℤ) + stepSum ω.step t.val := by
  induction t using Fin.induction with
  | zero => simp [stepSum_zero]
  | succ i ih =>
    rw [nextHeight?_eq_some_stepDelta (ω.nextHeight?_height_castSucc i), ih, Fin.val_castSucc,
      Fin.val_succ, add_assoc, ← stepSum_succ ω.step i.isLt]
private lemma stepSum_tail {p : ℕ} (w : Fin (p + 1) → MotzkinStep) {t : ℕ} (ht : t ≤ p) :
    stepSum w (t + 1) = stepDelta (w 0) + stepSum (fun i : Fin p ↦ w i.succ) t := by
  induction t with
  | zero =>
    rw [stepSum_succ w (Nat.succ_pos p), stepSum_zero, stepSum_zero, zero_add, add_zero]; rfl
  | succ t ih =>
    have htp : t < p := Nat.lt_of_succ_le ht
    rw [stepSum_succ w (Nat.succ_lt_succ htp), ih htp.le,
      stepSum_succ (fun i : Fin p ↦ w i.succ) htp, add_assoc]; rfl

private def pathOfSteps : ∀ {p j l : ℕ} (w : Fin p → MotzkinStep),
    (∀ t ≤ p, 0 ≤ (j : ℤ) + stepSum w t) → (j : ℤ) + stepSum w p = (l : ℤ) →
    {ω : MotzkinPath p j l // ω.step = w}
  | 0, j, l, w, _, hend => by
    obtain rfl : j = l := Int.ofNat.inj (by simpa [stepSum_zero] using hend)
    exact ⟨.nil j, funext fun i ↦ i.elim0⟩
  | p + 1, j, l, w, hnn, hend => by
    have h1 : 0 ≤ (j : ℤ) + stepDelta (w 0) := by
      have h := hnn 1 (Nat.succ_le_succ (Nat.zero_le p))
      rwa [stepSum_tail w (Nat.zero_le p), stepSum_zero, add_zero] at h
    let w' : Fin p → MotzkinStep := fun i ↦ w i.succ
    cases hs0 : w 0 with
    | up =>
      obtain ⟨tail, htail⟩ := pathOfSteps (j := j + 1) (l := l) w'
        (fun t ht ↦ by
          have h := hnn (t + 1) (Nat.succ_le_succ ht)
          rw [stepSum_tail w ht, hs0] at h; dsimp [stepDelta, w'] at h ⊢; linarith)
        (by
          have h := hend; rw [stepSum_tail w le_rfl, hs0] at h; dsimp [stepDelta, w'] at h ⊢
          linarith)
      exact ⟨.cons .up rfl tail, funext (Fin.cases hs0.symm fun i ↦ congrFun htail i)⟩
    | level =>
      obtain ⟨tail, htail⟩ := pathOfSteps (j := j) (l := l) w'
        (fun t ht ↦ by
          have h := hnn (t + 1) (Nat.succ_le_succ ht)
          rw [stepSum_tail w ht, hs0] at h; simpa [stepDelta, w'] using h)
        (by have h := hend; rw [stepSum_tail w le_rfl, hs0] at h; simpa [stepDelta, w'] using h)
      exact ⟨.cons .level rfl tail, funext (Fin.cases hs0.symm fun i ↦ congrFun htail i)⟩
    | down =>
      cases j with
      | zero => rw [hs0] at h1; simp [stepDelta] at h1
      | succ j' =>
        obtain ⟨tail, htail⟩ := pathOfSteps (j := j') (l := l) w'
          (fun t ht ↦ by
            have h := hnn (t + 1) (Nat.succ_le_succ ht)
            rw [stepSum_tail w ht, hs0] at h; dsimp [stepDelta, w'] at h ⊢; linarith)
          (by
            have h := hend; rw [stepSum_tail w le_rfl, hs0] at h; dsimp [stepDelta, w'] at h ⊢
            linarith)
        exact ⟨.cons .down rfl tail, funext (Fin.cases hs0.symm fun i ↦ congrFun htail i)⟩

private def excursionWords (n : ℕ) : Finset (Fin n → MotzkinStep) :=
  Finset.univ.filter fun w ↦ (∀ t ≤ n, 0 ≤ stepSum w t) ∧ stepSum w n = 0
private def prefixWords (n : ℕ) : Finset (Fin n → MotzkinStep) :=
  Finset.univ.filter fun w ↦ ∀ t ≤ n, 0 ≤ stepSum w t

private lemma card_motzkinPath_zero_zero_eq_excursionWords (n : ℕ) :
    Fintype.card (MotzkinPath n 0 0) = (excursionWords n).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ω ↦ ⟨ω.step, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      invFun := fun w ↦
        (pathOfSteps w.1 (fun t ht ↦ by simpa using (Finset.mem_filter.mp w.2).2.1 t ht)
          (by simpa using (Finset.mem_filter.mp w.2).2.2)).1
      left_inv := fun ω ↦ MotzkinPath.step_injective (pathOfSteps ω.step _ _).2
      right_inv := fun w ↦ Subtype.ext (pathOfSteps w.1 _ _).2 }
  · intro t ht
    have h := height_eq_stepSum ω ⟨t, Nat.lt_succ_of_le ht⟩
    simp only [Nat.cast_zero, zero_add] at h
    linarith [Int.natCast_nonneg (ω.height ⟨t, Nat.lt_succ_of_le ht⟩)]
  · simpa using (height_eq_stepSum ω (Fin.last n)).symm

/-- **Motzkin excursion enumeration:** the number of Motzkin paths of length `n` starting and
ending at height `0` equals `Nat.motzkin n`. -/
theorem card_motzkinPath_zero_zero (n : ℕ) :
    Fintype.card (MotzkinPath n 0 0) = Nat.motzkin n := by
  rw [card_motzkinPath_zero_zero_eq_excursionWords, ← _root_.card_motzkinPath n,
    ← Fintype.card_coe]; symm
  refine Fintype.card_congr
    { toFun := fun p ↦ ⟨fun i ↦ deltaToStep (p.1.steps i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      invFun := fun w ↦
        let hw := (Finset.mem_filter.mp w.2).2
        ⟨{ steps := fun i ↦ stepDelta (w.1 i), step_ge := fun i ↦ (stepDelta_bounds (w.1 i)).1
           prefix_nonneg := fun k hk ↦ by rw [← Finset.sum_filter]; exact hw.1 k hk
           final_zero := by
             have hn := hw.2; unfold stepSum at hn
             rwa [show Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ by
               ext i; simp] at hn },
          fun i ↦ (stepDelta_bounds (w.1 i)).2⟩
      left_inv := fun p ↦ Subtype.ext <| LukasiewiczPath.ext <| funext fun i ↦
        stepDelta_deltaToStep (p.1.step_ge i) (p.2 i)
      right_inv := fun w ↦ Subtype.ext <| funext fun i ↦ deltaToStep_stepDelta (w.1 i) }
  · intro t ht; unfold stepSum
    simp_rw [stepDelta_deltaToStep (p.1.step_ge _) (p.2 _), Finset.sum_filter]
    exact p.1.prefix_nonneg t ht
  · unfold stepSum; simp_rw [stepDelta_deltaToStep (p.1.step_ge _) (p.2 _)]
    rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ by ext i; simp]
    exact p.1.final_zero

private lemma prefix_ext_step {n : ℕ} {x y : MotzkinPrefix n} (h : x.2.step = y.2.step) : x = y :=
  by
  rcases x with ⟨l₁, ω₁⟩; rcases y with ⟨l₂, ω₂⟩
  obtain rfl : l₁ = l₂ := by
    have h1 := height_eq_stepSum ω₁ (Fin.last n); have h2 := height_eq_stepSum ω₂ (Fin.last n)
    simp only [MotzkinPath.height_last, Fin.val_last, Nat.cast_zero, zero_add] at h1 h2
    exact Int.ofNat.inj ((h1.trans (by rw [h])).trans h2.symm)
  exact Sigma.ext rfl (heq_of_eq (MotzkinPath.step_injective h))

private lemma motzkinPrefixCount_eq_card_prefixWords (n : ℕ) :
    motzkinPrefixCount n = (prefixWords n).card := by
  rw [motzkinPrefixCount_def, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.2.step, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ ?_⟩⟩
      invFun := fun w ↦
        let hw := (Finset.mem_filter.mp w.2).2
        ⟨(stepSum w.1 n).toNat, (pathOfSteps w.1 (fun t ht ↦ by simpa using hw t ht)
          (by simp [Int.toNat_of_nonneg (hw n le_rfl)])).1⟩
      left_inv := fun x ↦ prefix_ext_step (pathOfSteps x.2.step _ _).2
      right_inv := fun w ↦ Subtype.ext (pathOfSteps w.1 _ _).2 }
  have h := height_eq_stepSum x.2 ⟨t, Nat.lt_succ_of_le ht⟩
  simp only [Nat.cast_zero, zero_add] at h
  linarith [Int.natCast_nonneg (x.2.height ⟨t, Nat.lt_succ_of_le ht⟩)]

private def stepToFin3 : MotzkinStep → Fin 3 | .up => 0 | .level => 1 | .down => 2
private def fin3ToStep (d : Fin 3) : MotzkinStep :=
  match d.val with | 0 => .up | 1 => .level | _ => .down
private lemma fin3ToStep_stepToFin3 (s : MotzkinStep) : fin3ToStep (stepToFin3 s) = s := by
  cases s <;> rfl
private lemma stepToFin3_fin3ToStep (d : Fin 3) : stepToFin3 (fin3ToStep d) = d := by
  rcases d with ⟨_ | _ | _ | _, hd⟩ <;> try rfl
  omega
private lemma stepDelta_eq_one_sub (s : MotzkinStep) :
    stepDelta s = (1 : ℤ) - ((stepToFin3 s : Fin 3) : ℤ) := by cases s <;> rfl

/-- **Bijection with nonnegative-prefix ternary walks:** $\mathcal{MP}_n$ equals
`Nat.nonnegTernaryWalkCount n`. -/
theorem motzkinPrefixCount_eq_nonnegTernaryWalkCount (n : ℕ) :
    motzkinPrefixCount n = Nat.nonnegTernaryWalkCount n := by
  rw [motzkinPrefixCount_eq_card_prefixWords, Nat.nonnegTernaryWalkCount_def]
  refine Finset.card_bij (fun w _ i ↦ stepToFin3 (w i)) ?_ ?_ ?_
  · intro w hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    have hj := (Finset.mem_filter.mp hw).2 (j.val + 1) (Nat.succ_le_of_lt j.isLt)
    have hset : Finset.univ.filter (· ≤ j) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < j.val + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
    rw [hset]; simpa only [stepSum, stepDelta_eq_one_sub] using hj
  · intro w₁ _ w₂ _ h; exact funext fun i ↦ by
      simpa only [fin3ToStep_stepToFin3] using congrArg fin3ToStep (congrFun h i)
  · intro v hv
    refine ⟨fun i ↦ fin3ToStep (v i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ ?_⟩,
      funext fun i ↦ stepToFin3_fin3ToStep (v i)⟩
    cases t with
    | zero => simp [stepSum_zero]
    | succ m =>
      have hm : m < n := Nat.lt_of_succ_le ht
      have hj := (Finset.mem_filter.mp hv).2 ⟨m, hm⟩
      have hset : Finset.univ.filter (fun i : Fin n ↦ i.val < m + 1) =
          Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
      unfold stepSum; rw [hset]; simpa only [stepDelta_eq_one_sub, stepToFin3_fin3ToStep] using hj

/-- Reflection relation $2\,\mathcal{MP}_n = C_n + C_{n + 1}$ with central trinomial coefficients.
-/
theorem two_mul_motzkinPrefixCount (n : ℕ) :
    2 * motzkinPrefixCount n = Nat.centralTrinomial n + Nat.centralTrinomial (n + 1) := by
  rw [motzkinPrefixCount_eq_nonnegTernaryWalkCount, Nat.two_mul_nonnegTernaryWalkCount]

/-- Every Motzkin-prefix count $\mathcal{MP}_n$ is strictly positive. -/
theorem motzkinPrefixCount_pos (n : ℕ) : 0 < motzkinPrefixCount n :=
  motzkinPrefixCount_eq_nonnegTernaryWalkCount n ▸ Nat.nonnegTernaryWalkCount_pos n

/-- Every perfect lattice number $a_n$ (OEIS A005773) is strictly positive. -/
theorem perfectLatticeCount_pos (n : ℕ) : 0 < perfectLatticeCount n := by
  cases n with | zero => decide | succ n => exact motzkinPrefixCount_pos n

/-- Exponential upper bound $\mathcal{MP}_n \le 3^n$ for all $n \in \mathbb{N}$. -/
theorem motzkinPrefixCount_le_three_pow (n : ℕ) : motzkinPrefixCount n ≤ 3 ^ n := by
  rw [motzkinPrefixCount_eq_nonnegTernaryWalkCount, Nat.nonnegTernaryWalkCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Shifted exponential upper bound $a_{n + 1} \le 3^n$ for all $n \in \mathbb{N}$. -/
theorem perfectLatticeCount_succ_le_three_pow (n : ℕ) : perfectLatticeCount (n + 1) ≤ 3 ^ n :=
  motzkinPrefixCount_le_three_pow n

/-- Exponential upper bound $a_n \le 3^n$ for all $n \in \mathbb{N}$. -/
theorem perfectLatticeCount_le_three_pow (n : ℕ) : perfectLatticeCount n ≤ 3 ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    exact (perfectLatticeCount_succ_le_three_pow n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

private def gluePrefix {n k : ℕ} (hk : k < n)
    (w₁ : Fin k → MotzkinStep) (w₂ : Fin (n - 1 - k) → MotzkinStep) : Fin n → MotzkinStep
  | ⟨ival, _⟩ =>
    if h1 : ival < k then w₁ ⟨ival, h1⟩
    else if _ : ival = k then .up
    else w₂ ⟨ival - (k + 1), by omega⟩

private lemma stepSum_gluePrefix {n k : ℕ} (hk : k < n)
    (w₁ : Fin k → MotzkinStep) (w₂ : Fin (n - 1 - k) → MotzkinStep)
    (hw₁ : stepSum w₁ k = 0) {t : ℕ} (ht : t ≤ n) :
    stepSum (gluePrefix hk w₁ w₂) t =
      if t ≤ k then stepSum w₁ t else 1 + stepSum w₂ (t - (k + 1)) := by
  induction t with
  | zero => simp [stepSum_zero]
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le ht
    rw [stepSum_succ (gluePrefix hk w₁ w₂) hm, ih hm.le]
    by_cases hmk : m < k
    · simp only [hmk.le, show m + 1 ≤ k from hmk, ↓reduceIte]
      have hglue : gluePrefix hk w₁ w₂ ⟨m, hm⟩ = w₁ ⟨m, hmk⟩ := by simp [gluePrefix, hmk]
      rw [hglue, stepSum_succ w₁ hmk]
    · by_cases hne : m = k
      · subst m
        have hglue : gluePrefix hk w₁ w₂ ⟨k, hm⟩ = .up := by simp [gluePrefix]
        rw [hglue]; simp [show ¬ k + 1 ≤ k by omega, stepDelta, hw₁, stepSum_zero]
      · simp only [show ¬ m ≤ k by omega, show ¬ m + 1 ≤ k by omega, ↓reduceIte]
        have hglue : gluePrefix hk w₁ w₂ ⟨m, hm⟩ = w₂ ⟨m - (k + 1), by omega⟩ := by
          simp [gluePrefix, hmk, hne]
        have hstep := stepSum_succ w₂ (t := m - (k + 1)) (by omega)
        rw [show m - (k + 1) + 1 = m + 1 - (k + 1) by omega] at hstep
        rw [hglue, hstep, add_assoc]

/-- **Last-zero-visit decomposition of Motzkin prefixes:**
$\mathcal{MP}_n = \sum_{k=0}^n M_k\, a_{n - k}$ for all $n \in \mathbb{N}$. -/
theorem motzkinPrefixCount_eq_sum_motzkin_mul (n : ℕ) :
    motzkinPrefixCount n =
      ∑ k ∈ Finset.range (n + 1), Nat.motzkin k * perfectLatticeCount (n - k) := by
  rw [motzkinPrefixCount_eq_card_prefixWords]
  let Z (w : Fin n → MotzkinStep) : Finset ℕ :=
    (Finset.range (n + 1)).filter fun r ↦ stepSum w r = 0
  have hZ_ne : ∀ w : Fin n → MotzkinStep, (Z w).Nonempty := fun w ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), stepSum_zero w⟩⟩
  let lastZero (w : Fin n → MotzkinStep) : ℕ := (Z w).max' (hZ_ne w)
  have hlast_mem : ∀ w ∈ prefixWords n, lastZero w ∈ Finset.range (n + 1) := fun w _ ↦
    (Finset.mem_filter.mp (Finset.max'_mem (Z w) (hZ_ne w))).1
  rw [Finset.card_eq_sum_card_fiberwise hlast_mem]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← card_motzkinPath_zero_zero, card_motzkinPath_zero_zero_eq_excursionWords]
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkn : k = n
  · subst hkn; rw [Nat.sub_self, perfectLatticeCount_zero, mul_one]; congr 1; ext w
    simp only [Finset.mem_filter, prefixWords, excursionWords, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hnn, hmax⟩ ↦ ⟨hnn, ?_⟩, fun ⟨hnn, hend⟩ ↦ ⟨hnn, le_antisymm
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.max'_mem (Z w) (hZ_ne w))).1))
      (Finset.le_max' (Z w) k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k),
        hend⟩))⟩⟩
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem (Z w) (hZ_ne w))).2
    have hmax' : (Z w).max' (hZ_ne w) = k := hmax; rwa [hmax'] at hmem
  · have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
    rw [show n - k = (n - 1 - k) + 1 by omega, perfectLatticeCount_succ,
      motzkinPrefixCount_eq_card_prefixWords, ← Finset.card_product]; symm
    refine Finset.card_bij (fun p _ ↦ gluePrefix hk_lt p.1 p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hnn1, hend1⟩ := (Finset.mem_filter.mp hp1).2
      have hnn2 := (Finset.mem_filter.mp hp2).2
      set w := gluePrefix hk_lt p.1 p.2
      have hwP : w ∈ prefixWords n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ by
        rw [stepSum_gluePrefix hk_lt p.1 p.2 hend1 ht]; split_ifs with htk
        · exact hnn1 t htk
        · have := hnn2 (t - (k + 1)) (by omega); omega⟩
      refine Finset.mem_filter.mpr ⟨hwP, le_antisymm ?_ (Finset.le_max' (Z w) k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rw [stepSum_gluePrefix hk_lt p.1 p.2 hend1 hk_lt.le]; simp [hend1]⟩))⟩
      set r := (Z w).max' (hZ_ne w)
      have hr_mem := Finset.mem_filter.mp (Finset.max'_mem (Z w) (hZ_ne w))
      have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
      have hr_zero := hr_mem.2
      rw [stepSum_gluePrefix hk_lt p.1 p.2 hend1 hr_le] at hr_zero
      by_contra hgt; simp only [show ¬ r ≤ k from hgt, ↓reduceIte] at hr_zero
      have := hnn2 (r - (k + 1)) (by omega); omega
    · intro p₁ _ p₂ _ h; ext i
      · simpa [gluePrefix, i.isLt] using congrFun h ⟨i.val, by omega⟩
      · simpa [gluePrefix, show ¬ i.val + (k + 1) < k by omega, show i.val + (k + 1) ≠ k by omega,
          show i.val + (k + 1) - (k + 1) = i.val by omega] using
          congrFun h ⟨i.val + (k + 1), by have := i.isLt; omega⟩
    · intro w hw
      obtain ⟨hwP, hmax⟩ := Finset.mem_filter.mp hw
      have hnn := (Finset.mem_filter.mp hwP).2
      have hk_zero : stepSum w k = 0 := by
        have hmem := (Finset.mem_filter.mp (Finset.max'_mem (Z w) (hZ_ne w))).2
        have hmax' : (Z w).max' (hZ_ne w) = k := hmax; rwa [hmax'] at hmem
      have hpos_after : ∀ r, k + 1 ≤ r → r ≤ n → 1 ≤ stepSum w r := fun r hr1 hr2 ↦ by
        have hnn_r := hnn r hr2
        have hne0 : stepSum w r ≠ 0 := fun hz ↦ by
          have hmem_r : r ∈ Z w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
          have := Finset.le_max' (Z w) r hmem_r
          have hmax' : (Z w).max' (hZ_ne w) = k := hmax; omega
        omega
      have hk_step := stepSum_succ w hk_lt
      have hk1_eq : stepSum w (k + 1) = 1 := by
        have := hpos_after (k + 1) le_rfl hk_lt; have := stepDelta_bounds (w ⟨k, hk_lt⟩); linarith
      have hwk_up : w ⟨k, hk_lt⟩ = .up := by
        cases hs : w ⟨k, hk_lt⟩
        · rfl
        · rw [hs] at hk_step; simp [stepDelta, hk_zero, hk1_eq] at hk_step
        · rw [hs] at hk_step; simp [stepDelta, hk_zero, hk1_eq] at hk_step
      let w₁ : Fin k → MotzkinStep := fun i ↦ w ⟨i.val, by omega⟩
      let w₂ : Fin (n - 1 - k) → MotzkinStep :=
        fun i ↦ w ⟨i.val + (k + 1), by have := i.isLt; omega⟩
      have hsum1 : ∀ t ≤ k, stepSum w t = stepSum w₁ t := fun t ht ↦ by
        induction t with
        | zero => simp [stepSum_zero]
        | succ r ihr => rw [stepSum_succ w (by omega), ihr (by omega), stepSum_succ w₁ (by omega)]
      have hsum2 : ∀ t ≤ n - 1 - k, stepSum w (t + (k + 1)) = 1 + stepSum w₂ t := fun t ht ↦ by
        induction t with
        | zero => simp [hk1_eq, stepSum_zero]
        | succ r ihr => rw [show r + 1 + (k + 1) = (r + (k + 1)) + 1 by omega,
            stepSum_succ w (by omega), ihr (by omega), stepSum_succ w₂ (by omega), add_assoc]
      refine ⟨(w₁, w₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun t ht ↦ hsum1 t ht ▸ hnn t (ht.trans hk_lt.le), hsum1 k le_rfl ▸ hk_zero⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ by
          linarith [hpos_after (t + (k + 1)) (by omega) (by omega), hsum2 t ht]⟩⟩,
        funext fun ⟨ival, _⟩ ↦ ?_⟩
      dsimp [gluePrefix]
      by_cases hik : ival < k
      · simp [hik, w₁]
      · by_cases hik_eq : ival = k
        · subst ival; simp [hwk_up]
        · simp only [hik, hik_eq, ↓reduceDIte, w₂]; congr 1; apply Fin.ext; dsimp; omega

end StepWords

/-- Convolution recurrence $a_{n + 1} = \sum_{k=0}^n M_k\, a_{n - k}$ for OEIS A005773. -/
theorem perfectLatticeCount_succ_eq_sum_motzkin_mul (n : ℕ) :
    perfectLatticeCount (n + 1) =
      ∑ k ∈ Finset.range (n + 1), Nat.motzkin k * perfectLatticeCount (n - k) := by
  rw [perfectLatticeCount_succ, motzkinPrefixCount_eq_sum_motzkin_mul]

/-- Initial Motzkin-prefix count $\mathcal{MP}_0 = 1$. -/
@[simp, grind =] theorem motzkinPrefixCount_zero : motzkinPrefixCount 0 = 1 := by
  rw [motzkinPrefixCount_eq_nonnegTernaryWalkCount, Nat.nonnegTernaryWalkCount_zero]
/-- Evaluation $\mathcal{MP}_1 = 2$. -/
theorem motzkinPrefixCount_one : motzkinPrefixCount 1 = 2 := by
  rw [motzkinPrefixCount_eq_nonnegTernaryWalkCount, Nat.nonnegTernaryWalkCount_one]
/-- Evaluation $\mathcal{MP}_2 = 5$. -/
theorem motzkinPrefixCount_two : motzkinPrefixCount 2 = 5 := by
  rw [motzkinPrefixCount_eq_nonnegTernaryWalkCount, Nat.nonnegTernaryWalkCount_two]
/-- Evaluation $a_1 = 1$. -/
theorem perfectLatticeCount_one : perfectLatticeCount 1 = 1 := motzkinPrefixCount_zero
/-- Evaluation $a_2 = 2$. -/
theorem perfectLatticeCount_two : perfectLatticeCount 2 = 2 := motzkinPrefixCount_one
/-- Evaluation $a_3 = 5$. -/
theorem perfectLatticeCount_three : perfectLatticeCount 3 = 5 := motzkinPrefixCount_two

end Papers.arxiv_2610_00775

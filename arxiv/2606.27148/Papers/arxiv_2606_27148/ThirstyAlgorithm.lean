module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Dykhuis, Lauren Keough, Sydney
   Lipton, "Hypercups: Flipping Cups With More Than Two Sides", arXiv:2606.27148,
   https://arxiv.org/abs/2606.27148v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27148.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Thirsty Algorithm and Existence of Balanced Reset Counts

Formalization of The Thirsty Algorithm and the sufficiency ingredients for the $(n, m, k)$ hypercup
problem from Micah Dykhuis, Lauren Keough, and Sydney Lipton, *Hypercups: Flipping Cups With More
Than Two Sides* (`arXiv:2606.27148v1`).

Given a nonnegative reset budget $j$, The Thirsty Algorithm assigns each hypercup an initial thirst
of $(k - 1) + k z_c$ with $z_c \in \{\lceil j / n \rceil, \lceil j / n \rceil - 1\}$ summing to
$n(k - 1) + j k$, and on each move rotates $m$ hypercups of maximum remaining thirst while
decrementing their thirsts by $1$. Whenever $j$ satisfies both `DivisibilityCondition` and
`ResetCondition`, every greedy tie-breaking run of length $(n(k - 1) + j k) / m$ (and in
particular the canonical deterministic move sequence `thirstyMoves`) reduces all thirsts to $0$
without underflow and solves the $(n, m, k)$ hypercup problem. Moreover, whenever
$\gcd(m, k) \mid n$, Bézout's identity produces a nonnegative $j$ satisfying both conditions.

## Main declarations

- **Balanced initial thirst assignments**: `Hypercup.IsBalancedThirst`,
  `Hypercup.IsBalancedThirst.le_max`, `Hypercup.IsBalancedThirst.mod_eq`,
  `Hypercup.initialResets`, `Hypercup.sum_initialResets`,
  `Hypercup.initialResets_eq_ceil_or_sub_one`, `Hypercup.initialThirst`,
  `Hypercup.sum_initialThirst`, `Hypercup.isBalancedThirst_initialThirst`.
- **Greedy top-$m$ thirst moves and canonical execution**: `Hypercup.IsTopThirstySet`,
  `Hypercup.decrementThirst`, `Hypercup.thirstyAfter`, `Hypercup.IsGreedyMoveSeq`,
  `Hypercup.IsThirstyRun`, `Hypercup.thirstySet`, `Hypercup.thirstySet_spec`,
  `Hypercup.thirstySet_eq_iff`, `Hypercup.isTopThirstySet_thirstySet`, `Hypercup.thirstySteps`,
  `Hypercup.thirstyMoves`.
- **Worked $(5, 3, 2)$ trace**: `Hypercup.initialThirst_5_3_2`, `Hypercup.thirstyMoves_5_3_2`,
  `Hypercup.thirstyAfter_5_3_2_step1`, `Hypercup.thirstyAfter_5_3_2_step2`,
  `Hypercup.thirstyAfter_5_3_2_step3`, `Hypercup.applyMoves_5_3_2_step1`,
  `Hypercup.applyMoves_5_3_2_step2`, `Hypercup.applyMoves_5_3_2_step3`,
  `Hypercup.solves_thirstyMoves_5_3_2`.
- **Correctness of The Thirsty Algorithm**: `Hypercup.card_pos_thirst_ge_of_sum_eq`,
  `Hypercup.IsTopThirstySet.pos_of_mem`, `Hypercup.IsTopThirstySet.sum_decrementThirst`,
  `Hypercup.IsTopThirstySet.decrementThirst_le_sub_one`,
  `Hypercup.IsGreedyMoveSeq.isThirstyRun_and_cupRotations_eq`,
  `Hypercup.IsGreedyMoveSeq.solves_of_balanced`, `Hypercup.isThirstyRun_thirstyMoves`,
  `Hypercup.cupRotations_thirstyMoves`, `Hypercup.solves_thirstyMoves`,
  `Hypercup.solvesIn_of_divisibility_and_reset`, `Hypercup.isSolvable_of_divisibility_and_reset`.
- **Existence of reset counts under $\gcd(m, k) \mid n$**:
  `Hypercup.exists_divisibility_and_reset_of_gcd_dvd`.

## Source correspondence

- `\label{tab:thirstyalg}` (The Thirsty Algorithm definition and $(5, 3, 2)$ execution trace):
  `Hypercup.IsBalancedThirst`, `Hypercup.initialResets`, `Hypercup.initialThirst`,
  `Hypercup.IsTopThirstySet`, `Hypercup.decrementThirst`, `Hypercup.IsThirstyRun`,
  `Hypercup.thirstySet`, `Hypercup.thirstySteps`, `Hypercup.thirstyMoves`,
  `Hypercup.initialThirst_5_3_2`, `Hypercup.thirstyMoves_5_3_2`,
  `Hypercup.solves_thirstyMoves_5_3_2`.
- `\label{lem:thirstyworks}` (termination and correctness of The Thirsty Algorithm under the
  divisibility and reset conditions): `Hypercup.IsGreedyMoveSeq.solves_of_balanced`,
  `Hypercup.isThirstyRun_thirstyMoves`, `Hypercup.solves_thirstyMoves`,
  `Hypercup.solvesIn_of_divisibility_and_reset`.
- `\label{lem:jsigexists}` (existence of $j_\sigma$ satisfying the divisibility and reset
  conditions when $\gcd(m, k) \mid n$): `Hypercup.exists_divisibility_and_reset_of_gcd_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Hypercup

/-! ### Initial thirst assignment and balanced reset distribution -/

/-- A thirst vector `t₀ : Fin n → ℕ` is a balanced initial thirst assignment for `k`-hypercups with
`j` total resets when the sum of all initial thirsts is `n * (k - 1) + j * k` and every hypercup
has initial thirst `(k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊` or
`(k - 1) + k * (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1)`. -/
def IsBalancedThirst (n k j : ℕ) (t₀ : Fin n → ℕ) : Prop :=
  (∑ c : Fin n, t₀ c = n * (k - 1) + j * k) ∧
    ∀ c : Fin n,
      t₀ c = (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ∨
        t₀ c = (k - 1) + k * (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1)

/-- Definitional unfolding of `IsBalancedThirst`. -/
theorem isBalancedThirst_def (n k j : ℕ) (t₀ : Fin n → ℕ) :
    IsBalancedThirst n k j t₀ ↔
      (∑ c : Fin n, t₀ c = n * (k - 1) + j * k) ∧
        ∀ c : Fin n,
          t₀ c = (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ∨
            t₀ c = (k - 1) + k * (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1) :=
  Iff.rfl

/-- Decidability of `IsBalancedThirst n k j t₀`. -/
instance instDecidableIsBalancedThirst (n k j : ℕ) (t₀ : Fin n → ℕ) :
    Decidable (IsBalancedThirst n k j t₀) :=
  inferInstanceAs
    (Decidable
      ((∑ c : Fin n, t₀ c = n * (k - 1) + j * k) ∧
        ∀ c : Fin n,
          t₀ c = (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ∨
            t₀ c = (k - 1) + k * (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1)))

/-- In any balanced initial thirst vector, every hypercup has thirst at most
`(k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊`. -/
theorem IsBalancedThirst.le_max {n k j : ℕ} {t₀ : Fin n → ℕ}
    (ht : IsBalancedThirst n k j t₀) (c : Fin n) :
    t₀ c ≤ (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ := by
  rcases ht.2 c with hc | hc <;> rw [hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.sub_le _ 1)) (k - 1)

/-- For $1 \le k$, every hypercup in a balanced initial thirst vector has initial thirst congruent
to $k - 1$ modulo $k$. -/
theorem IsBalancedThirst.mod_eq {n k j : ℕ} {t₀ : Fin n → ℕ} (hk : 1 ≤ k)
    (ht : IsBalancedThirst n k j t₀) (c : Fin n) :
    t₀ c % k = k - 1 := by
  rcases ht.2 c with hc | hc <;>
    rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Canonical balanced reset count assigned to hypercup `c : Fin n` for `j` total resets, giving
`j / n + 1` resets to the first `j % n` hypercups and `j / n` resets to the rest. -/
def initialResets (n j : ℕ) (c : Fin n) : ℕ :=
  j / n + if c.val < j % n then 1 else 0

/-- Definitional unfolding of `initialResets`. -/
theorem initialResets_def (n j : ℕ) (c : Fin n) :
    initialResets n j c = j / n + if c.val < j % n then 1 else 0 :=
  rfl

@[grind =]
theorem initialResets_apply (n j : ℕ) (c : Fin n) :
    initialResets n j c = j / n + if c.val < j % n then 1 else 0 :=
  rfl

@[simp, grind =]
theorem initialResets_of_lt {n j : ℕ} {c : Fin n} (hc : c.val < j % n) :
    initialResets n j c = j / n + 1 := by
  simp [initialResets, hc]

@[simp, grind =]
theorem initialResets_of_ge {n j : ℕ} {c : Fin n} (hc : j % n ≤ c.val) :
    initialResets n j c = j / n := by
  have hnot : ¬ c.val < j % n := Nat.not_lt.mpr hc
  simp [initialResets, hnot]

@[simp, grind =]
theorem initialResets_zero_right (n : ℕ) (c : Fin n) :
    initialResets n 0 c = 0 := by
  simp [initialResets]

/-- For $1 \le n$, the canonical reset counts `initialResets n j` sum to `j` across all `n`
hypercups. -/
theorem sum_initialResets {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∑ c : Fin n, initialResets n j c = j := by
  have hmod : j % n < n := Nat.mod_lt j hn
  have hcard : (Finset.univ.filter (fun c : Fin n ↦ c.val < j % n)).card = j % n := by
    have hmap : (Finset.univ.filter (fun c : Fin n ↦ c.val < j % n)).map Fin.valEmbedding =
        Finset.range (j % n) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      exact ⟨fun ⟨c, hc, hcx⟩ ↦ hcx ▸ hc, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]
  have hite : (∑ c : Fin n, if c.val < j % n then 1 else 0) = j % n := by
    rw [← Finset.sum_filter]; simp [hcard]
  calc
    ∑ c : Fin n, initialResets n j c
      = (∑ _c : Fin n, j / n) + ∑ c : Fin n, if c.val < j % n then 1 else 0 := by
          simp only [initialResets_def, Finset.sum_add_distrib]
    _ = n * (j / n) + j % n := by simp [hite]
    _ = j := Nat.div_add_mod j n

/-- For $1 \le n$, every hypercup's canonical reset count `initialResets n j c` equals either
`⌈(j : ℚ) / (n : ℚ)⌉₊` or `⌈(j : ℚ) / (n : ℚ)⌉₊ - 1`. -/
theorem initialResets_eq_ceil_or_sub_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (c : Fin n) :
    initialResets n j c = ⌈(j : ℚ) / (n : ℚ)⌉₊ ∨
      initialResets n j c = ⌈(j : ℚ) / (n : ℚ)⌉₊ - 1 := by
  have hdiv : n * (j / n) + j % n = j := Nat.div_add_mod j n
  have hmul : (j / n) * n = n * (j / n) := Nat.mul_comm _ _
  by_cases hrem : j % n = 0
  · have hceil : ⌈(j : ℚ) / (n : ℚ)⌉₊ = j / n := by
      apply le_antisymm
      · rw [nat_ceil_div_le_iff hn]
        omega
      · have hle := le_nat_ceil_div_mul (j := j) hn
        have hjn : (j / n) * n ≤ ⌈(j : ℚ) / (n : ℚ)⌉₊ * n := by omega
        exact Nat.le_of_mul_le_mul_right hjn hn
    left
    rw [initialResets_of_ge (by omega), hceil]
  · have hmod_lt : j % n < n := Nat.mod_lt j hn
    have hceil : ⌈(j : ℚ) / (n : ℚ)⌉₊ = j / n + 1 := by
      apply le_antisymm
      · rw [nat_ceil_div_le_iff hn]
        have hsucc : (j / n + 1) * n = (j / n) * n + n := Nat.succ_mul (j / n) n
        omega
      · have hlt : j / n < ⌈(j : ℚ) / (n : ℚ)⌉₊ := by
          rw [lt_nat_ceil_div_iff hn]
          omega
        omega
    by_cases hc : c.val < j % n
    · left
      rw [initialResets_of_lt hc, hceil]
    · right
      rw [initialResets_of_ge (Nat.not_lt.mp hc), hceil]
      rfl

/-- Canonical initial thirst assigned to hypercup `c : Fin n` for `k`-hypercups with `j` total
resets: `(k - 1) + k * initialResets n j c`. -/
def initialThirst (n k j : ℕ) (c : Fin n) : ℕ :=
  (k - 1) + k * initialResets n j c

/-- Definitional unfolding of `initialThirst`. -/
theorem initialThirst_def (n k j : ℕ) (c : Fin n) :
    initialThirst n k j c = (k - 1) + k * initialResets n j c :=
  rfl

@[grind =]
theorem initialThirst_apply (n k j : ℕ) (c : Fin n) :
    initialThirst n k j c = (k - 1) + k * initialResets n j c :=
  rfl

/-- For $1 \le n$, the canonical initial thirsts `initialThirst n k j` sum to
`n * (k - 1) + j * k`. -/
theorem sum_initialThirst {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    ∑ c : Fin n, initialThirst n k j c = n * (k - 1) + j * k := by
  calc
    ∑ c : Fin n, initialThirst n k j c
      = (∑ _c : Fin n, (k - 1)) + ∑ c : Fin n, k * initialResets n j c := by
          simp only [initialThirst_def, Finset.sum_add_distrib]
    _ = n * (k - 1) + k * ∑ c : Fin n, initialResets n j c := by
          rw [← Finset.mul_sum]
          simp
    _ = n * (k - 1) + k * j := by rw [sum_initialResets hn j]
    _ = n * (k - 1) + j * k := by ring

/-- For $1 \le n$, `initialThirst n k j` satisfies `IsBalancedThirst n k j`. -/
theorem isBalancedThirst_initialThirst {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    IsBalancedThirst n k j (initialThirst n k j) :=
  ⟨sum_initialThirst hn k j, fun c ↦
    (initialResets_eq_ceil_or_sub_one hn j c).imp (fun h ↦ by rw [initialThirst_def, h])
      (fun h ↦ by rw [initialThirst_def, h])⟩

/-! ### Greedy top-`m` thirst moves, arbitrary tie-breaking runs, and canonical execution -/

/-- A subset `S : Finset (Fin n)` is a top-`m` thirstiest move for thirst vector `t` when `S` has
cardinality `m` and every hypercup inside `S` has thirst at least that of every hypercup outside
`S`. -/
def IsTopThirstySet {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = m ∧ ∀ c ∈ S, ∀ d ∉ S, t d ≤ t c

/-- Definitional unfolding of `IsTopThirstySet`. -/
theorem isTopThirstySet_def {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (S : Finset (Fin n)) :
    IsTopThirstySet m t S ↔ S.card = m ∧ ∀ c ∈ S, ∀ d ∉ S, t d ≤ t c :=
  Iff.rfl

/-- Decidability of `IsTopThirstySet m t S`. -/
instance instDecidableIsTopThirstySet {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (S : Finset (Fin n)) :
    Decidable (IsTopThirstySet m t S) :=
  inferInstanceAs (Decidable (S.card = m ∧ ∀ c ∈ S, ∀ d ∉ S, t d ≤ t c))

/-- Decrease the thirst of each hypercup in `S` by `1` (truncated at `0` in `ℕ`), leaving all
hypercups outside `S` unchanged. -/
def decrementThirst {n : ℕ} (t : Fin n → ℕ) (S : Finset (Fin n)) (c : Fin n) : ℕ :=
  if c ∈ S then t c - 1 else t c

/-- Definitional unfolding of `decrementThirst`. -/
theorem decrementThirst_def {n : ℕ} (t : Fin n → ℕ) (S : Finset (Fin n)) (c : Fin n) :
    decrementThirst t S c = if c ∈ S then t c - 1 else t c :=
  rfl

@[simp, grind =]
theorem decrementThirst_apply {n : ℕ} (t : Fin n → ℕ) (S : Finset (Fin n)) (c : Fin n) :
    decrementThirst t S c = if c ∈ S then t c - 1 else t c :=
  rfl

@[simp, grind =]
theorem decrementThirst_empty {n : ℕ} (t : Fin n → ℕ) :
    decrementThirst t (∅ : Finset (Fin n)) = t := by
  ext c
  simp

/-- Thirst vector obtained after sequentially applying `decrementThirst` along move sequence `ms`
starting from `t`. -/
def thirstyAfter {n : ℕ} (t : Fin n → ℕ) (ms : List (Finset (Fin n))) : Fin n → ℕ :=
  ms.foldl decrementThirst t

/-- Definitional unfolding of `thirstyAfter`. -/
theorem thirstyAfter_def {n : ℕ} (t : Fin n → ℕ) (ms : List (Finset (Fin n))) :
    thirstyAfter t ms = ms.foldl decrementThirst t :=
  rfl

@[simp, grind =]
theorem thirstyAfter_nil {n : ℕ} (t : Fin n → ℕ) :
    thirstyAfter t [] = t :=
  rfl

@[simp, grind =]
theorem thirstyAfter_cons {n : ℕ} (t : Fin n → ℕ) (S : Finset (Fin n))
    (ms : List (Finset (Fin n))) :
    thirstyAfter t (S :: ms) = thirstyAfter (decrementThirst t S) ms :=
  rfl

@[simp, grind =]
theorem thirstyAfter_append {n : ℕ} (t : Fin n → ℕ) (ms₁ ms₂ : List (Finset (Fin n))) :
    thirstyAfter t (ms₁ ++ ms₂) = thirstyAfter (thirstyAfter t ms₁) ms₂ :=
  List.foldl_append

@[grind =]
theorem thirstyAfter_singleton {n : ℕ} (t : Fin n → ℕ) (S : Finset (Fin n)) :
    thirstyAfter t [S] = decrementThirst t S :=
  rfl

/-- A move sequence `ms` is a greedy top-`m` thirst sequence from `t` when each move selects a
top-`m` thirstiest subset for the current thirst vector and decrements those hypercups' thirsts. -/
def IsGreedyMoveSeq {n : ℕ} (m : ℕ) (t : Fin n → ℕ) : List (Finset (Fin n)) → Prop
  | [] => True
  | S :: ms => IsTopThirstySet m t S ∧ IsGreedyMoveSeq m (decrementThirst t S) ms

/-- Definitional unfolding of `IsGreedyMoveSeq`. -/
theorem isGreedyMoveSeq_def {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (ms : List (Finset (Fin n))) :
    IsGreedyMoveSeq m t ms ↔
      match ms with
      | [] => True
      | S :: ms' => IsTopThirstySet m t S ∧ IsGreedyMoveSeq m (decrementThirst t S) ms' := by
  cases ms <;> rfl

@[simp]
theorem isGreedyMoveSeq_nil {n : ℕ} (m : ℕ) (t : Fin n → ℕ) :
    IsGreedyMoveSeq m t [] :=
  trivial

@[simp, grind =]
theorem isGreedyMoveSeq_cons {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (S : Finset (Fin n))
    (ms : List (Finset (Fin n))) :
    IsGreedyMoveSeq m t (S :: ms) ↔
      IsTopThirstySet m t S ∧ IsGreedyMoveSeq m (decrementThirst t S) ms :=
  Iff.rfl

@[simp, grind =]
theorem isGreedyMoveSeq_append {n : ℕ} (m : ℕ) (t : Fin n → ℕ)
    (ms₁ ms₂ : List (Finset (Fin n))) :
    IsGreedyMoveSeq m t (ms₁ ++ ms₂) ↔
      IsGreedyMoveSeq m t ms₁ ∧ IsGreedyMoveSeq m (thirstyAfter t ms₁) ms₂ := by
  induction ms₁ generalizing t with
  | nil => simp
  | cons S ms₁ ih =>
    simp only [List.cons_append, isGreedyMoveSeq_cons, thirstyAfter_cons, ih, and_assoc]

/-- Decidability of `IsGreedyMoveSeq m t ms`. -/
instance instDecidableIsGreedyMoveSeq {n : ℕ} (m : ℕ) (t : Fin n → ℕ) :
    (ms : List (Finset (Fin n))) → Decidable (IsGreedyMoveSeq m t ms)
  | [] => isTrue trivial
  | S :: ms =>
    @instDecidableAnd _ _ (instDecidableIsTopThirstySet m t S)
      (instDecidableIsGreedyMoveSeq m (decrementThirst t S) ms)

/-- Every greedy top-`m` thirst sequence is a valid `m`-cup move sequence. -/
theorem IsGreedyMoveSeq.isValidMoveSeq {n m : ℕ} {t : Fin n → ℕ} {ms : List (Finset (Fin n))}
    (hms : IsGreedyMoveSeq m t ms) : IsValidMoveSeq m ms := by
  induction ms generalizing t with
  | nil => simp
  | cons S ms ih =>
    rw [isValidMoveSeq_cons]
    exact ⟨hms.1.1, ih hms.2⟩

/-- A move sequence `ms` is a complete run of The Thirsty Algorithm of step size `m` starting from
thirst vector `t` when each step selects a top-`m` thirstiest subset, decrements the selected
hypercups' thirsts, and terminates at all-zero thirst. -/
def IsThirstyRun {n : ℕ} (m : ℕ) (t : Fin n → ℕ) : List (Finset (Fin n)) → Prop
  | [] => ∀ c : Fin n, t c = 0
  | S :: ms => IsTopThirstySet m t S ∧ IsThirstyRun m (decrementThirst t S) ms

@[simp, grind =]
theorem isThirstyRun_nil {n : ℕ} (m : ℕ) (t : Fin n → ℕ) :
    IsThirstyRun m t [] ↔ ∀ c : Fin n, t c = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isThirstyRun_cons {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (S : Finset (Fin n))
    (ms : List (Finset (Fin n))) :
    IsThirstyRun m t (S :: ms) ↔
      IsTopThirstySet m t S ∧ IsThirstyRun m (decrementThirst t S) ms :=
  Iff.rfl

/-- Characterization of `IsThirstyRun` as a greedy top-`m` thirst sequence whose resulting thirst
vector `thirstyAfter t ms` is identically `0`. -/
theorem isThirstyRun_def {n : ℕ} (m : ℕ) (t : Fin n → ℕ) (ms : List (Finset (Fin n))) :
    IsThirstyRun m t ms ↔
      IsGreedyMoveSeq m t ms ∧ ∀ c : Fin n, thirstyAfter t ms c = 0 := by
  induction ms generalizing t with
  | nil => simp
  | cons S ms ih =>
    simp only [isThirstyRun_cons, isGreedyMoveSeq_cons, thirstyAfter_cons, ih, and_assoc]

/-- Decidability of `IsThirstyRun m t ms`. -/
instance instDecidableIsThirstyRun {n : ℕ} (m : ℕ) (t : Fin n → ℕ) :
    (ms : List (Finset (Fin n))) → Decidable (IsThirstyRun m t ms)
  | [] => inferInstanceAs (Decidable (∀ c : Fin n, t c = 0))
  | S :: ms =>
    @instDecidableAnd _ _ (instDecidableIsTopThirstySet m t S)
      (instDecidableIsThirstyRun m (decrementThirst t S) ms)

/-- Every complete Thirsty Algorithm run is a greedy top-`m` move sequence. -/
theorem IsThirstyRun.isGreedyMoveSeq {n m : ℕ} {t : Fin n → ℕ} {ms : List (Finset (Fin n))}
    (hr : IsThirstyRun m t ms) : IsGreedyMoveSeq m t ms :=
  ((isThirstyRun_def m t ms).mp hr).1

/-- After any complete Thirsty Algorithm run, every hypercup has thirst `0`. -/
theorem IsThirstyRun.thirstyAfter_eq_zero {n m : ℕ} {t : Fin n → ℕ} {ms : List (Finset (Fin n))}
    (hr : IsThirstyRun m t ms) (c : Fin n) : thirstyAfter t ms c = 0 :=
  ((isThirstyRun_def m t ms).mp hr).2 c

/-- Every complete Thirsty Algorithm run is a valid `m`-cup move sequence. -/
theorem IsThirstyRun.isValidMoveSeq {n m : ℕ} {t : Fin n → ℕ} {ms : List (Finset (Fin n))}
    (hr : IsThirstyRun m t ms) : IsValidMoveSeq m ms :=
  hr.isGreedyMoveSeq.isValidMoveSeq

/-- Canonical deterministic top-`m` thirstiest subset of `Fin n` for thirst vector `t`, breaking
ties in favor of smaller hypercup indices. -/
def thirstySet {n : ℕ} (m : ℕ) (t : Fin n → ℕ) : Finset (Fin n) :=
  (((List.finRange n).mergeSort
    (fun a b ↦ decide (t b < t a ∨ (t b = t a ∧ a ≤ b)))).take m).toFinset

/-- Definitional unfolding of `thirstySet`. -/
theorem thirstySet_def {n : ℕ} (m : ℕ) (t : Fin n → ℕ) :
    thirstySet m t =
      (((List.finRange n).mergeSort
        (fun a b ↦ decide (t b < t a ∨ (t b = t a ∧ a ≤ b)))).take m).toFinset :=
  rfl

/-- For `m ≤ n`, `thirstySet m t` has cardinality `m` and precedes every hypercup outside
`thirstySet m t` in the tie-broken thirst order. -/
theorem thirstySet_spec {n m : ℕ} (hmn : m ≤ n) (t : Fin n → ℕ) :
    (thirstySet m t).card = m ∧
      ∀ c ∈ thirstySet m t, ∀ d ∉ thirstySet m t, t d < t c ∨ (t d = t c ∧ c ≤ d) := by
  let le : Fin n → Fin n → Bool := fun a b ↦ decide (t b < t a ∨ (t b = t a ∧ a ≤ b))
  let l : List (Fin n) := (List.finRange n).mergeSort le
  have hperm : l.Perm (List.finRange n) := List.mergeSort_perm (List.finRange n) le
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hlen : l.length = n := by simp [l]
  have hmem : ∀ x : Fin n, x ∈ l := fun x ↦ hperm.mem_iff.mpr (List.mem_finRange x)
  have htrans : ∀ a b c : Fin n, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_trans hab2 hbc2⟩
  have htotal : ∀ a b : Fin n, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (t b) (t a) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total a b).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)
  have hpw : l.Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort htrans htotal (List.finRange n)
  have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
  have hnodup_take : (l.take m).Nodup := (List.nodup_append.mp (hsplit ▸ hnodup)).1
  have hcard : (thirstySet m t).card = m := by
    change (l.take m).toFinset.card = m
    rw [List.toFinset_card_of_nodup hnodup_take, List.length_take, hlen, Nat.min_eq_left hmn]
  refine ⟨hcard, fun c hc d hd ↦ ?_⟩
  have hc_take : c ∈ l.take m := List.mem_toFinset.mp hc
  have hd_not_take : d ∉ l.take m := fun h ↦ hd (List.mem_toFinset.mpr h)
  have hd_drop : d ∈ l.drop m := (List.mem_append.mp (hsplit ▸ hmem d)).resolve_left hd_not_take
  have hcd : le c d = true := (List.pairwise_append.mp (hsplit ▸ hpw)).2.2 c hc_take d hd_drop
  exact of_decide_eq_true hcd

/-- For `m ≤ n`, `thirstySet m t = S` if and only if `S` has cardinality `m` and precedes every
hypercup outside `S` in the tie-broken thirst order. -/
theorem thirstySet_eq_iff {n m : ℕ} (hmn : m ≤ n) (t : Fin n → ℕ) (S : Finset (Fin n)) :
    thirstySet m t = S ↔
      S.card = m ∧ ∀ c ∈ S, ∀ d ∉ S, t d < t c ∨ (t d = t c ∧ c ≤ d) := by
  constructor
  · rintro rfl
    exact thirstySet_spec hmn t
  · rintro ⟨hScard, hSord⟩
    obtain ⟨hAcard, hAord⟩ := thirstySet_spec hmn t
    by_contra hne
    have hnotAS : ¬ thirstySet m t ⊆ S := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hnotSA : ¬ S ⊆ thirstySet m t := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨c, hcA, hcS⟩ := Finset.not_subset.mp hnotAS
    obtain ⟨d, hdS, hdA⟩ := Finset.not_subset.mp hnotSA
    have hcd := hAord c hcA d hdA
    have hdc := hSord d hdS c hcS
    have heq : c = d := by
      rcases hcd with h1 | ⟨h1, h2⟩ <;> rcases hdc with h3 | ⟨h3, h4⟩
      · omega
      · omega
      · omega
      · exact le_antisymm h2 h4
    exact hdA (heq ▸ hcA)

/-- For `m ≤ n`, `thirstySet m t` is a top-`m` thirstiest subset for `t`. -/
theorem isTopThirstySet_thirstySet {n m : ℕ} (hmn : m ≤ n) (t : Fin n → ℕ) :
    IsTopThirstySet m t (thirstySet m t) := by
  obtain ⟨hcard, hord⟩ := thirstySet_spec hmn t
  refine ⟨hcard, fun c hc d hd ↦ ?_⟩
  rcases hord c hc d hd with hlt | ⟨heq, _⟩ <;> omega

/-- For `m ≤ n`, `thirstySet m t` has cardinality `m`. -/
@[simp, grind =]
theorem card_thirstySet {n m : ℕ} (hmn : m ≤ n) (t : Fin n → ℕ) :
    (thirstySet m t).card = m :=
  (isTopThirstySet_thirstySet hmn t).1

/-- Execute `r` deterministic steps of The Thirsty Algorithm of move size `m` starting from thirst
vector `t`. -/
def thirstySteps {n : ℕ} (m : ℕ) : ℕ → (Fin n → ℕ) → List (Finset (Fin n))
  | 0, _ => []
  | r + 1, t =>
    let S := thirstySet m t
    S :: thirstySteps m r (decrementThirst t S)

@[simp, grind =]
theorem thirstySteps_zero {n : ℕ} (m : ℕ) (t : Fin n → ℕ) :
    thirstySteps m 0 t = [] :=
  rfl

@[simp, grind =]
theorem thirstySteps_succ {n : ℕ} (m r : ℕ) (t : Fin n → ℕ) :
    thirstySteps m (r + 1) t =
      thirstySet m t :: thirstySteps m r (decrementThirst t (thirstySet m t)) :=
  rfl

/-- Definitional unfolding of `thirstySteps`. -/
theorem thirstySteps_def {n : ℕ} (m r : ℕ) (t : Fin n → ℕ) :
    thirstySteps m r t =
      match r with
      | 0 => []
      | r' + 1 => thirstySet m t :: thirstySteps m r' (decrementThirst t (thirstySet m t)) := by
  cases r <;> rfl

@[simp, grind =]
theorem length_thirstySteps {n : ℕ} (m r : ℕ) (t : Fin n → ℕ) :
    (thirstySteps m r t).length = r := by
  induction r generalizing t with
  | zero => simp
  | succ r ih => simp [ih]

/-- For `m ≤ n`, `thirstySteps m r t` is a greedy top-`m` thirst sequence from `t`. -/
theorem isGreedyMoveSeq_thirstySteps {n m : ℕ} (hmn : m ≤ n) (r : ℕ) (t : Fin n → ℕ) :
    IsGreedyMoveSeq m t (thirstySteps m r t) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [thirstySteps_succ, isGreedyMoveSeq_cons]
    exact ⟨isTopThirstySet_thirstySet hmn t, ih (decrementThirst t (thirstySet m t))⟩

/-- For `m ≤ n`, `thirstySteps m r t` is a valid `m`-cup move sequence. -/
theorem isValidMoveSeq_thirstySteps {n m : ℕ} (hmn : m ≤ n) (r : ℕ) (t : Fin n → ℕ) :
    IsValidMoveSeq m (thirstySteps m r t) :=
  (isGreedyMoveSeq_thirstySteps hmn r t).isValidMoveSeq

/-- Canonical move sequence produced by The Thirsty Algorithm for the `(n, m, k)` hypercup problem
with `j` total resets, running `(n * (k - 1) + j * k) / m` greedy steps from
`initialThirst n k j`. -/
def thirstyMoves (n m k j : ℕ) : List (Finset (Fin n)) :=
  thirstySteps m ((n * (k - 1) + j * k) / m) (initialThirst n k j)

/-- Definitional unfolding of `thirstyMoves`. -/
theorem thirstyMoves_def (n m k j : ℕ) :
    thirstyMoves n m k j =
      thirstySteps m ((n * (k - 1) + j * k) / m) (initialThirst n k j) :=
  rfl

@[simp, grind =]
theorem length_thirstyMoves (n m k j : ℕ) :
    (thirstyMoves n m k j).length = (n * (k - 1) + j * k) / m :=
  length_thirstySteps m ((n * (k - 1) + j * k) / m) (initialThirst n k j)

/-- For `m ≤ n`, `thirstyMoves n m k j` is a greedy top-`m` thirst sequence from
`initialThirst n k j`. -/
theorem isGreedyMoveSeq_thirstyMoves {n m : ℕ} (hmn : m ≤ n) (k j : ℕ) :
    IsGreedyMoveSeq m (initialThirst n k j) (thirstyMoves n m k j) :=
  isGreedyMoveSeq_thirstySteps hmn _ (initialThirst n k j)

/-- For `m ≤ n`, `thirstyMoves n m k j` is a valid `m`-cup move sequence. -/
theorem isValidMoveSeq_thirstyMoves {n m : ℕ} (hmn : m ≤ n) (k j : ℕ) :
    IsValidMoveSeq m (thirstyMoves n m k j) :=
  isValidMoveSeq_thirstySteps hmn _ (initialThirst n k j)

/-! ### Correctness of The Thirsty Algorithm -/

/-- If the total thirst across `Fin n` equals `m * R` with `1 ≤ m`, `0 < R`, and every hypercup has
thirst at most `R`, then at least `m` hypercups have strictly positive thirst. -/
theorem card_pos_thirst_ge_of_sum_eq {n m R : ℕ} {t : Fin n → ℕ} (hm : 1 ≤ m) (hR : 0 < R)
    (hsum : ∑ c : Fin n, t c = m * R) (hmax : ∀ c : Fin n, t c ≤ R) :
    m ≤ (Finset.univ.filter (fun c : Fin n ↦ 0 < t c)).card := by
  let P : Finset (Fin n) := Finset.univ.filter (fun c : Fin n ↦ 0 < t c)
  have hsumP : ∑ c ∈ P, t c = m * R := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ P)
    intro c _ hc
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
    exact hc
  have hleP : ∑ c ∈ P, t c ≤ P.card * R := by
    calc
      ∑ c ∈ P, t c ≤ ∑ _c ∈ P, R := Finset.sum_le_sum fun c _ ↦ hmax c
      _ = P.card * R := by simp
  change m ≤ P.card
  by_contra hlt
  have hcard : P.card ≤ m - 1 := by omega
  have hmul_le : P.card * R ≤ (m - 1) * R := Nat.mul_le_mul_right R hcard
  have hmul_eq : (m - 1) * R + R = m * R := by
    have h1 : m - 1 + 1 = m := by omega
    calc
      (m - 1) * R + R = (m - 1 + 1) * R := (Nat.succ_mul (m - 1) R).symm
      _ = m * R := by rw [h1]
  omega

/-- Under the Thirsty Algorithm step invariant (`∑ c, t c = m * R`, `∀ c, t c ≤ R`, `1 ≤ m`,
`0 < R`), every hypercup selected in a top-`m` thirstiest move `S` has strictly positive thirst. -/
theorem IsTopThirstySet.pos_of_mem {n m R : ℕ} {t : Fin n → ℕ} {S : Finset (Fin n)}
    (hS : IsTopThirstySet m t S) (hm : 1 ≤ m) (hR : 0 < R)
    (hsum : ∑ c : Fin n, t c = m * R) (hmax : ∀ c : Fin n, t c ≤ R)
    {c : Fin n} (hc : c ∈ S) : 0 < t c := by
  by_contra hle
  have hc0 : t c = 0 := by omega
  let P : Finset (Fin n) := Finset.univ.filter (fun d : Fin n ↦ 0 < t d)
  have hsub : P ⊆ S.erase c := by
    intro d hd
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [Finset.mem_erase]
    refine ⟨by intro hdc; subst hdc; omega, ?_⟩
    by_contra hdS
    have htd : t d ≤ t c := hS.2 c hc d hdS
    omega
  have hPge : m ≤ P.card := card_pos_thirst_ge_of_sum_eq hm hR hsum hmax
  have hPle : P.card ≤ (S.erase c).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hc, hS.1] at hPle
  omega

/-- Under the step invariant, `decrementThirst t S` subtracts `1` without natural-number underflow
on every hypercup in `S`. -/
theorem IsTopThirstySet.eq_decrementThirst_add_ite {n m R : ℕ} {t : Fin n → ℕ}
    {S : Finset (Fin n)} (hS : IsTopThirstySet m t S) (hm : 1 ≤ m) (hR : 0 < R)
    (hsum : ∑ c : Fin n, t c = m * R) (hmax : ∀ c : Fin n, t c ≤ R) (c : Fin n) :
    t c = decrementThirst t S c + if c ∈ S then 1 else 0 := by
  by_cases hc : c ∈ S
  · have hpos : 0 < t c := hS.pos_of_mem hm hR hsum hmax hc
    simp only [decrementThirst_apply, hc, ↓reduceIte]
    omega
  · simp [hc]

/-- Under the step invariant, a top-`m` thirstiest move reduces the total thirst from `m * R` to
`m * (R - 1)`. -/
theorem IsTopThirstySet.sum_decrementThirst {n m R : ℕ} {t : Fin n → ℕ} {S : Finset (Fin n)}
    (hS : IsTopThirstySet m t S) (hm : 1 ≤ m) (hR : 0 < R)
    (hsum : ∑ c : Fin n, t c = m * R) (hmax : ∀ c : Fin n, t c ≤ R) :
    ∑ c : Fin n, decrementThirst t S c = m * (R - 1) := by
  have hpoint : ∑ c : Fin n, t c =
      (∑ c : Fin n, decrementThirst t S c) + ∑ c : Fin n, if c ∈ S then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ hS.eq_decrementThirst_add_ite hm hR hsum hmax c
  have hcard : (∑ c : Fin n, if c ∈ S then 1 else 0) = m := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun c : Fin n ↦ c ∈ S) = S := by
      ext c
      simp
    simp [hfilt, hS.1]
  have hmul : m * (R - 1) + m = m * R := by
    calc
      m * (R - 1) + m = m * (R - 1 + 1) := (Nat.mul_succ m (R - 1)).symm
      _ = m * R := by rw [Nat.sub_add_cancel hR]
  omega

/-- Under the step invariant, after a top-`m` thirstiest move `S`, no hypercup has remaining thirst
exceeding `R - 1`. -/
theorem IsTopThirstySet.decrementThirst_le_sub_one {n m R : ℕ} {t : Fin n → ℕ}
    {S : Finset (Fin n)} (hS : IsTopThirstySet m t S) (hR : 0 < R)
    (hsum : ∑ c : Fin n, t c = m * R) (hmax : ∀ c : Fin n, t c ≤ R) (d : Fin n) :
    decrementThirst t S d ≤ R - 1 := by
  by_cases hd : d ∈ S
  · have hle : t d ≤ R := hmax d
    simp only [decrementThirst_apply, hd, ↓reduceIte]
    omega
  · simp only [decrementThirst_apply, hd, ↓reduceIte]
    by_contra hgt
    have htd : t d = R := by
      have hle := hmax d
      omega
    let T : Finset (Fin n) := insert d S
    have hTcard : T.card = m + 1 := by
      rw [Finset.card_insert_of_notMem hd, hS.1]
    have hTge : ∀ x ∈ T, R ≤ t x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · omega
      · have hdx : t d ≤ t x := hS.2 x hxS d hd
        omega
    have hsumT : (m + 1) * R ≤ ∑ x : Fin n, t x := by
      calc
        (m + 1) * R = ∑ _x ∈ T, R := by simp [hTcard]
        _ ≤ ∑ x ∈ T, t x := Finset.sum_le_sum hTge
        _ ≤ ∑ x : Fin n, t x :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hmul : (m + 1) * R = m * R + R := Nat.succ_mul m R
    omega

/-- Core inductive invariant of The Thirsty Algorithm: if `∑ c, t c = m * R` and `∀ c, t c ≤ R`
with `1 ≤ m`, then any greedy top-`m` move sequence `ms` of length `R` starting from `t` is a
complete terminating run (`IsThirstyRun m t ms`) and rotates each hypercup `c` exactly `t c`
times. -/
theorem IsGreedyMoveSeq.isThirstyRun_and_cupRotations_eq {n m R : ℕ} {t : Fin n → ℕ}
    {ms : List (Finset (Fin n))} (hms : IsGreedyMoveSeq m t ms) (hm : 1 ≤ m)
    (hlen : ms.length = R) (hsum : ∑ c : Fin n, t c = m * R) (hmax : ∀ c : Fin n, t c ≤ R) :
    IsThirstyRun m t ms ∧ ∀ c : Fin n, cupRotations ms c = t c := by
  induction R generalizing t ms with
  | zero =>
    have hnil : ms = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    have hzero : ∀ c : Fin n, t c = 0 := fun c ↦ Nat.eq_zero_of_le_zero (hmax c)
    simp [hzero]
  | succ R ih =>
    cases ms with
    | nil => simp at hlen
    | cons S ms' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hS, hms'⟩ := (isGreedyMoveSeq_cons m t S ms').mp hms
      have hposR : 0 < R + 1 := Nat.succ_pos R
      have hsum' : ∑ c : Fin n, decrementThirst t S c = m * R :=
        hS.sum_decrementThirst hm hposR hsum hmax
      have hmax' : ∀ c : Fin n, decrementThirst t S c ≤ R :=
        hS.decrementThirst_le_sub_one hposR hsum hmax
      obtain ⟨hrun', hrot'⟩ := ih hms' hlen hsum' hmax'
      refine ⟨(isThirstyRun_cons m t S ms').mpr ⟨hS, hrun'⟩, fun c ↦ ?_⟩
      rw [cupRotations_cons, hrot' c,
        ← hS.eq_decrementThirst_add_ite hm hposR hsum hmax c]

private lemma isThirstyRun_and_cupRotations_of_balanced {n m k j : ℕ} {t₀ : Fin n → ℕ}
    {ms : List (Finset (Fin n))} (hms : IsGreedyMoveSeq m t₀ ms) (hm : 1 ≤ m)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j)
    (ht : IsBalancedThirst n k j t₀) (hlen : ms.length = (n * (k - 1) + j * k) / m) :
    IsThirstyRun m t₀ ms ∧ ∀ c : Fin n, cupRotations ms c = t₀ c := by
  have hdvd : m ∣ n * (k - 1) + j * k := (divisibilityCondition_iff n m k j).mp hdiv
  have hres := (resetCondition_iff n m k j).mp hreset
  have hsum : ∑ c : Fin n, t₀ c = m * ((n * (k - 1) + j * k) / m) := by
    rw [ht.1, Nat.mul_div_cancel' hdvd]
  exact hms.isThirstyRun_and_cupRotations_eq hm hlen hsum fun c ↦ le_trans (ht.le_max c) hres

/-- Under `DivisibilityCondition n m k j` and `ResetCondition n m k j` with `1 ≤ m`, any greedy
top-`m` move sequence of length `(n * (k - 1) + j * k) / m` starting from a balanced initial thirst
vector `t₀` is a complete terminating run `IsThirstyRun m t₀ ms`. -/
theorem IsGreedyMoveSeq.isThirstyRun_of_balanced {n m k j : ℕ} {t₀ : Fin n → ℕ}
    {ms : List (Finset (Fin n))} (hms : IsGreedyMoveSeq m t₀ ms) (hm : 1 ≤ m)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j)
    (ht : IsBalancedThirst n k j t₀) (hlen : ms.length = (n * (k - 1) + j * k) / m) :
    IsThirstyRun m t₀ ms :=
  (isThirstyRun_and_cupRotations_of_balanced hms hm hdiv hreset ht hlen).1

/-- Under `DivisibilityCondition n m k j` and `ResetCondition n m k j` with `1 ≤ m`, any greedy
top-`m` move sequence of length `(n * (k - 1) + j * k) / m` starting from a balanced initial thirst
vector `t₀` rotates every hypercup `c` exactly `t₀ c` times. -/
theorem IsGreedyMoveSeq.cupRotations_eq_of_balanced {n m k j : ℕ} {t₀ : Fin n → ℕ}
    {ms : List (Finset (Fin n))} (hms : IsGreedyMoveSeq m t₀ ms) (hm : 1 ≤ m)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j)
    (ht : IsBalancedThirst n k j t₀) (hlen : ms.length = (n * (k - 1) + j * k) / m)
    (c : Fin n) : cupRotations ms c = t₀ c :=
  (isThirstyRun_and_cupRotations_of_balanced hms hm hdiv hreset ht hlen).2 c

/-- General tie-breaking correctness of The Thirsty Algorithm: for `1 ≤ m` and `1 ≤ k`, if `j`
satisfies `DivisibilityCondition n m k j` and `ResetCondition n m k j`, `t₀` satisfies
`IsBalancedThirst n k j t₀`, and `ms` is any greedy top-`m` move sequence from `t₀` of length
`(n * (k - 1) + j * k) / m`, then `ms` solves the `(n, m, k)` hypercup problem. -/
theorem IsGreedyMoveSeq.solves_of_balanced {n m k j : ℕ} {t₀ : Fin n → ℕ}
    {ms : List (Finset (Fin n))} (hms : IsGreedyMoveSeq m t₀ ms) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j)
    (ht : IsBalancedThirst n k j t₀) (hlen : ms.length = (n * (k - 1) + j * k) / m) :
    Solves n m k ms := by
  rw [solves_iff_forall_cupRotations_mod hk]
  refine ⟨hms.isValidMoveSeq, fun c ↦ ?_⟩
  rw [hms.cupRotations_eq_of_balanced hm hdiv hreset ht hlen c]
  exact ht.mod_eq hk c

/-- When `1 ≤ m ≤ n` and `j` satisfies the divisibility and reset conditions, the canonical move
sequence `thirstyMoves n m k j` is a complete terminating run from `initialThirst n k j`. -/
theorem isThirstyRun_thirstyMoves {n m k j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j) :
    IsThirstyRun m (initialThirst n k j) (thirstyMoves n m k j) :=
  (isGreedyMoveSeq_thirstyMoves hmn k j).isThirstyRun_of_balanced hm hdiv hreset
    (isBalancedThirst_initialThirst (by omega) k j) (length_thirstyMoves n m k j)

/-- When `1 ≤ m ≤ n` and `j` satisfies the divisibility and reset conditions, every hypercup has
thirst `0` after `thirstyMoves n m k j`. -/
theorem thirstyAfter_thirstyMoves {n m k j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j) (c : Fin n) :
    thirstyAfter (initialThirst n k j) (thirstyMoves n m k j) c = 0 :=
  (isThirstyRun_thirstyMoves hm hmn hdiv hreset).thirstyAfter_eq_zero c

/-- When `1 ≤ m ≤ n` and `j` satisfies the divisibility and reset conditions, `thirstyMoves n m k j`
rotates each hypercup `c` exactly `initialThirst n k j c` times. -/
theorem cupRotations_thirstyMoves {n m k j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j) (c : Fin n) :
    cupRotations (thirstyMoves n m k j) c = initialThirst n k j c :=
  (isGreedyMoveSeq_thirstyMoves hmn k j).cupRotations_eq_of_balanced hm hdiv hreset
    (isBalancedThirst_initialThirst (by omega) k j) (length_thirstyMoves n m k j) c

/-- When `1 ≤ m ≤ n`, `1 ≤ k`, and `j` satisfies `DivisibilityCondition n m k j` and
`ResetCondition n m k j`, the canonical sequence `thirstyMoves n m k j` solves the `(n, m, k)`
hypercup problem. -/
theorem solves_thirstyMoves {n m k j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j) :
    Solves n m k (thirstyMoves n m k j) :=
  (isGreedyMoveSeq_thirstyMoves hmn k j).solves_of_balanced hm hk hdiv hreset
    (isBalancedThirst_initialThirst (by omega) k j) (length_thirstyMoves n m k j)

/-- When `1 ≤ m ≤ n`, `1 ≤ k`, and `j` satisfies `DivisibilityCondition n m k j` and
`ResetCondition n m k j`, the `(n, m, k)` hypercup problem is solvable in
`(n * (k - 1) + j * k) / m` moves. -/
theorem solvesIn_of_divisibility_and_reset {n m k j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j) :
    SolvesIn n m k ((n * (k - 1) + j * k) / m) :=
  ⟨thirstyMoves n m k j, length_thirstyMoves n m k j,
    solves_thirstyMoves hm hmn hk hdiv hreset⟩

/-- When `1 ≤ m ≤ n`, `1 ≤ k`, and `j` satisfies `DivisibilityCondition n m k j` and
`ResetCondition n m k j`, the `(n, m, k)` hypercup problem is solvable. -/
theorem isSolvable_of_divisibility_and_reset {n m k j : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk : 1 ≤ k) (hdiv : DivisibilityCondition n m k j) (hreset : ResetCondition n m k j) :
    IsSolvable n m k :=
  (solvesIn_of_divisibility_and_reset hm hmn hk hdiv hreset).isSolvable

/-! ### Worked `(5, 3, 2)` execution trace -/

/-- For the `(5, 3, 2)` hypercup problem with `j = 2`, both the divisibility and reset conditions
hold. -/
theorem divisibility_and_reset_5_3_2_2 :
    DivisibilityCondition 5 3 2 2 ∧ ResetCondition 5 3 2 2 := by
  refine ⟨by decide, ?_⟩
  rw [resetCondition_iff, nat_ceil_div_eq 2 (by omega)]

/-- Canonical initial thirst vector `![3, 3, 1, 1, 1]` for the `(5, 3, 2)` hypercup problem with
`j = 2`. -/
theorem initialThirst_5_3_2 :
    initialThirst 5 2 2 = ![3, 3, 1, 1, 1] := by
  ext c
  fin_cases c <;> decide

/-- Canonical greedy move sequence `[{0, 1, 2}, {0, 1, 3}, {0, 1, 4}]` generated by The Thirsty
Algorithm on `(5, 3, 2)` with `j = 2`. -/
theorem thirstyMoves_5_3_2 :
    thirstyMoves 5 3 2 2 = [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}] := by
  let t₀ := initialThirst 5 2 2
  have h1 : thirstySet 3 t₀ = {0, 1, 2} :=
    (thirstySet_eq_iff (by omega) t₀ {0, 1, 2}).mpr (by decide)
  let t₁ := decrementThirst t₀ {0, 1, 2}
  have h2 : thirstySet 3 t₁ = {0, 1, 3} :=
    (thirstySet_eq_iff (by omega) t₁ {0, 1, 3}).mpr (by decide)
  let t₂ := decrementThirst t₁ {0, 1, 3}
  have h3 : thirstySet 3 t₂ = {0, 1, 4} :=
    (thirstySet_eq_iff (by omega) t₂ {0, 1, 4}).mpr (by decide)
  change thirstySteps 3 3 t₀ = [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}]
  rw [thirstySteps_succ, h1, thirstySteps_succ, h2, thirstySteps_succ, h3, thirstySteps_zero]

/-- Thirst vector `![2, 2, 0, 1, 1]` after move `1` of The Thirsty Algorithm on `(5, 3, 2)`. -/
theorem thirstyAfter_5_3_2_step1 :
    thirstyAfter (initialThirst 5 2 2) [{0, 1, 2}] = ![2, 2, 0, 1, 1] := by
  ext c
  fin_cases c <;> decide

/-- Thirst vector `![1, 1, 0, 0, 1]` after move `2` of The Thirsty Algorithm on `(5, 3, 2)`. -/
theorem thirstyAfter_5_3_2_step2 :
    thirstyAfter (initialThirst 5 2 2) [{0, 1, 2}, {0, 1, 3}] = ![1, 1, 0, 0, 1] := by
  ext c
  fin_cases c <;> decide

/-- Thirst vector `![0, 0, 0, 0, 0]` after move `3` of The Thirsty Algorithm on `(5, 3, 2)`. -/
theorem thirstyAfter_5_3_2_step3 :
    thirstyAfter (initialThirst 5 2 2) (thirstyMoves 5 3 2 2) = ![0, 0, 0, 0, 0] := by
  ext c
  rw [thirstyAfter_thirstyMoves (by omega) (by omega)
    divisibility_and_reset_5_3_2_2.1 divisibility_and_reset_5_3_2_2.2 c]
  fin_cases c <;> rfl

/-- Hypercup state vector `![1, 1, 1, 0, 0]` after move `1` on `(5, 3, 2)`. -/
theorem applyMoves_5_3_2_step1 :
    applyMoves (0 : Fin 5 → ZMod 2) [{0, 1, 2}] = ![1, 1, 1, 0, 0] := by
  ext c
  fin_cases c <;> decide

/-- Hypercup state vector `![0, 0, 1, 1, 0]` after move `2` on `(5, 3, 2)`. -/
theorem applyMoves_5_3_2_step2 :
    applyMoves (0 : Fin 5 → ZMod 2) [{0, 1, 2}, {0, 1, 3}] = ![0, 0, 1, 1, 0] := by
  ext c
  fin_cases c <;> decide

/-- Hypercup state vector `![1, 1, 1, 1, 1]` after move `3` (`thirstyMoves 5 3 2 2`) on
`(5, 3, 2)`. -/
theorem applyMoves_5_3_2_step3 :
    applyMoves (0 : Fin 5 → ZMod 2) (thirstyMoves 5 3 2 2) = ![1, 1, 1, 1, 1] := by
  rw [thirstyMoves_5_3_2]
  ext c
  fin_cases c <;> decide

/-- `thirstyMoves 5 3 2 2` solves the `(5, 3, 2)` hypercup problem. -/
theorem solves_thirstyMoves_5_3_2 :
    Solves 5 3 2 (thirstyMoves 5 3 2 2) :=
  solves_thirstyMoves (by omega) (by omega) (by omega)
    divisibility_and_reset_5_3_2_2.1 divisibility_and_reset_5_3_2_2.2

/-! ### Existence of reset counts when $\gcd(m, k) \mid n$ -/

/-- For `1 ≤ m ≤ n` and `2 ≤ k`, if `Nat.gcd m k ∣ n`, then there exists a nonnegative reset count
`j` satisfying both `DivisibilityCondition n m k j` and `ResetCondition n m k j`. -/
theorem exists_divisibility_and_reset_of_gcd_dvd {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk : 2 ≤ k) (hdvd : Nat.gcd m k ∣ n) :
    ∃ j : ℕ, DivisibilityCondition n m k j ∧ ResetCondition n m k j := by
  have hn : 0 < n := by omega
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · refine ⟨0, ?_, ?_⟩
    · rw [divisibilityCondition_iff]
      simp
    · rw [resetCondition_iff]
      simp [Nat.mul_div_right (k - 1) hn]
  · rcases hdvd with ⟨q, hnq⟩
    have hbez : (Nat.gcd m k : ℤ) = (m : ℤ) * Nat.gcdA m k + (k : ℤ) * Nat.gcdB m k :=
      Nat.gcd_eq_gcd_ab m k
    let s : ℤ := (q * (k - 1) : ℕ)
    let x₁ : ℤ := Nat.gcdA m k * s
    let y₁ : ℤ := Nat.gcdB m k * s
    have hlin₁ : (m : ℤ) * x₁ + (k : ℤ) * y₁ = (n * (k - 1) : ℕ) := by
      calc
        (m : ℤ) * x₁ + (k : ℤ) * y₁
          = ((m : ℤ) * Nat.gcdA m k + (k : ℤ) * Nat.gcdB m k) * s := by simp only [x₁, y₁]; ring
        _ = (Nat.gcd m k : ℤ) * s := by rw [← hbez]
        _ = (n * (k - 1) : ℕ) := by simp only [s, hnq]; push_cast; ring
    let B : ℤ := (k * (n - 1) : ℕ)
    let t : ℤ := max y₁ 0 + max (-x₁) 0 + B
    have ht_nonneg : 0 ≤ t := by
      have h1 := le_max_right y₁ 0
      have h2 := le_max_right (-x₁) 0
      have h3 : 0 ≤ B := Nat.cast_nonneg _
      omega
    let x : ℤ := x₁ + (k : ℤ) * t
    let y : ℤ := y₁ - (m : ℤ) * t
    have hlin : (m : ℤ) * x + (k : ℤ) * y = (n * (k - 1) : ℕ) := by
      calc
        (m : ℤ) * x + (k : ℤ) * y = (m : ℤ) * x₁ + (k : ℤ) * y₁ := by simp only [x, y]; ring
        _ = (n * (k - 1) : ℕ) := hlin₁
    have hy_nonpos : y ≤ 0 := by
      have hm_le : t ≤ (m : ℤ) * t := le_mul_of_one_le_left ht_nonneg (by exact_mod_cast hm)
      have h1 := le_max_left y₁ 0
      have h2 := le_max_right (-x₁) 0
      have h3 : 0 ≤ B := Nat.cast_nonneg _
      simp only [y]; omega
    have hx_ge_B : B ≤ x := by
      have hk_le : t ≤ (k : ℤ) * t := le_mul_of_one_le_left ht_nonneg (by omega)
      have h1 := le_max_right y₁ 0
      have h2 := le_max_left (-x₁) 0
      simp only [x]; omega
    have hx_nonneg : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx_ge_B
    let j : ℕ := (-y).toNat
    let r : ℕ := x.toNat
    have hj_cast : (j : ℤ) = -y := Int.toNat_of_nonneg (by omega)
    have hr_cast : (r : ℤ) = x := Int.toNat_of_nonneg hx_nonneg
    have hmr_int : ((m * r : ℕ) : ℤ) = ((n * (k - 1) + j * k : ℕ) : ℤ) := by
      have hlin' : (m : ℤ) * x + (k : ℤ) * y = (n : ℤ) * ((k - 1 : ℕ) : ℤ) := by simpa using hlin
      push_cast; rw [hr_cast, hj_cast]; linarith
    have hmr : m * r = n * (k - 1) + j * k := Int.ofNat.inj hmr_int
    have hB_le_int : ((k * (n - 1) : ℕ) : ℤ) ≤ (((n - m) * r : ℕ) : ℤ) := by
      push_cast; rw [hr_cast]
      exact le_trans hx_ge_B (le_mul_of_one_le_left hx_nonneg (by omega))
    have hB_le : k * (n - 1) ≤ (n - m) * r := Nat.cast_le.mp hB_le_int
    refine ⟨j, (divisibilityCondition_iff n m k j).mpr ⟨r, hmr.symm⟩, ?_⟩
    rw [resetCondition_iff, ← hmr, Nat.mul_div_right r hm]
    let c : ℕ := ⌈(j : ℚ) / (n : ℚ)⌉₊
    have hcn : n * c ≤ j + (n - 1) := by
      have hdiv_le : c * n ≤ j + n - 1 := by
        rw [show c = (j + n - 1) / n from nat_ceil_div_eq j hn]
        exact Nat.div_mul_le_self (j + n - 1) n
      have hcomm : n * c = c * n := Nat.mul_comm n c
      omega
    have hmul_le : n * ((k - 1) + k * c) ≤ n * r := by
      calc
        n * ((k - 1) + k * c) = n * (k - 1) + k * (n * c) := by ring
        _ ≤ n * (k - 1) + k * (j + (n - 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left k hcn) _
        _ = (n * (k - 1) + j * k) + k * (n - 1) := by ring
        _ = m * r + k * (n - 1) := by rw [hmr]
        _ ≤ m * r + (n - m) * r := Nat.add_le_add_left hB_le _
        _ = (m + (n - m)) * r := by ring
        _ = n * r := by rw [Nat.add_sub_of_le hmn]
    exact Nat.le_of_mul_le_mul_left hmul_le hn

end Hypercup

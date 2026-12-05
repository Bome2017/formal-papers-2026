module

public import Papers.arxiv_2608_17606.PrefixParity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Weight of Binary Delannoy--Steinhaus Triangles

Formalizes Section 5 of Hacène Belbachir and Randa Ouchene, *Delannoy--Steinhaus triangles over
$\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced triangles, and extremal values*
(`main.tex`):

1. **Bitwise involution for discordant pairs**: for each fixed pair $0 \le u < v \le n$, toggling
   coordinate $a_u$ induces an involution on $(\mathbb{Z}/2\mathbb{Z})^n$ swapping
   $\{X : P_u = P_v\}$ and $\{X : P_u \ne P_v\}$, proving that exactly $2^{n-1}$ (half of the
   $2^n$) generating sequences make $P_u \ne P_v$.
2. **Exact total and average weight (`two_mul_sum_weight_eq`, `averageWeight_eq`,
   `averageWeight_real_eq`)**: sums over all $\binom{n+1}{2}$ ordered pairs $0 \le u < v \le n$ to
   establish that the average weight over all $2^n$ binary sequences of length $n$ equals
   $\frac{1}{2}\binom{n+1}{2}$.
3. **Half-triangle interpretation (`averageWeight_eq_half_card_triangleIndex`)**: confirms that
   binary Delannoy--Steinhaus triangles are balanced on average, with average weight equal to half
   the number of triangle entries.

## Main declarations

- `Papers.arxiv_2608_17606.two_mul_sum_weight_eq`, `sum_weight_eq`, `averageWeight`,
  `averageWeight_def`, `averageWeight_eq`, `averageWeight_real_eq`,
  `averageWeight_eq_half_card_triangleIndex`.

## Source correspondence

- `main.tex`, Section 5:
  - Theorem 5.1: `two_mul_sum_weight_eq`, `sum_weight_eq`, `averageWeight`,
    `averageWeight_eq`, `averageWeight_real_eq`.
  - Section 5 remark: `averageWeight_eq_half_card_triangleIndex`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17606

private lemma zmod_two_cases_avg (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def orderedPairsFinset (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun uv ↦ uv.1 < uv.2

private lemma card_orderedPairsFinset (n : ℕ) :
    (orderedPairsFinset n).card = (n + 1).choose 2 := by
  rw [orderedPairsFinset, ← Fintype.card_subtype,
    ← Fintype.card_congr (triangleIndexEquivOrderedPairs n), card_triangleIndex_eq_choose]

private def flipAt {n : ℕ} (i : Fin n) (X : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update X i (X i + 1)

private lemma zmod_two_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  rcases zmod_two_cases_avg x with rfl | rfl <;> decide

private lemma flipAt_involutive {n : ℕ} (i : Fin n) (X : Fin n → ZMod 2) :
    flipAt i (flipAt i X) = X := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt, zmod_two_add_one_add_one]
  · simp [flipAt, hj]

private lemma prefixParity_flipAt_add {n : ℕ} (X : Fin n → ZMod 2)
    {u v : Fin (n + 1)} (huv : u < v) :
    let u' : Fin n := ⟨u.1, by have := Fin.lt_def.mp huv; have := v.isLt; omega⟩
    prefixParity (flipAt u' X) u + prefixParity (flipAt u' X) v =
      (prefixParity X u + prefixParity X v) + 1 := by
  intro u'
  have hle : u ≤ v := huv.le
  rw [prefixParity_add_prefixParity_eq_sum (flipAt u' X) hle,
    prefixParity_add_prefixParity_eq_sum X hle]
  have hd : 0 < v.1 - u.1 := by have hlt := Fin.lt_def.mp huv; omega
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le' hd
  have hcast :
      (∑ k : Fin (v.1 - u.1), flipAt u' X ⟨u.1 + k.1, by have hk := k.isLt; omega⟩) =
        ∑ k : Fin (d + 1), flipAt u' X ⟨u.1 + k.1, by have hk := k.isLt; omega⟩ :=
    Fintype.sum_equiv (finCongr hd_eq) _ _ fun _ ↦ rfl
  have hcastX :
      (∑ k : Fin (v.1 - u.1), X ⟨u.1 + k.1, by have hk := k.isLt; omega⟩) =
        ∑ k : Fin (d + 1), X ⟨u.1 + k.1, by have hk := k.isLt; omega⟩ :=
    Fintype.sum_equiv (finCongr hd_eq) _ _ fun _ ↦ rfl
  rw [hcast, hcastX, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0_idx : (⟨u.1 + (0 : Fin (d + 1)).1, by omega⟩ : Fin n) = u' := by
    ext
    simp [u']
  have h0 : flipAt u' X ⟨u.1 + (0 : Fin (d + 1)).1, by omega⟩ =
      X ⟨u.1 + (0 : Fin (d + 1)).1, by omega⟩ + 1 := by
    rw [h0_idx]
    simp [flipAt]
  have htail :
      (∑ k : Fin d, flipAt u' X ⟨u.1 + k.succ.1, by have hk := k.isLt; omega⟩) =
        ∑ k : Fin d, X ⟨u.1 + k.succ.1, by have hk := k.isLt; omega⟩ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (⟨u.1 + k.succ.1, by have hk := k.isLt; omega⟩ : Fin n) ≠ u' := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [u'] at hval
      omega
    rw [flipAt, Function.update_of_ne hne]
  rw [h0, htail]
  ring

private lemma zmod_two_ne_iff_add_eq_one (a b : ZMod 2) : a ≠ b ↔ a + b = 1 := by
  rcases zmod_two_cases_avg a with rfl | rfl <;>
    rcases zmod_two_cases_avg b with rfl | rfl <;> decide

private lemma zmod_two_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases zmod_two_cases_avg a with rfl | rfl <;>
    rcases zmod_two_cases_avg b with rfl | rfl <;> decide

private lemma zmod_two_add_one_eq_one_iff (s : ZMod 2) : s + 1 = 1 ↔ s = 0 := by
  rcases zmod_two_cases_avg s with rfl | rfl <;> decide

private lemma prefixParity_flipAt_ne_iff {n : ℕ} (X : Fin n → ZMod 2)
    {u v : Fin (n + 1)} (huv : u < v) :
    let u' : Fin n := ⟨u.1, by have := Fin.lt_def.mp huv; have := v.isLt; omega⟩
    prefixParity (flipAt u' X) u ≠ prefixParity (flipAt u' X) v ↔
      prefixParity X u = prefixParity X v := by
  intro u'
  have hsum := prefixParity_flipAt_add X huv
  rw [zmod_two_ne_iff_add_eq_one, hsum, zmod_two_add_one_eq_one_iff,
    ← zmod_two_eq_iff_add_eq_zero]

private lemma prefixParity_flipAt_eq_iff {n : ℕ} (X : Fin n → ZMod 2)
    {u v : Fin (n + 1)} (huv : u < v) :
    let u' : Fin n := ⟨u.1, by have := Fin.lt_def.mp huv; have := v.isLt; omega⟩
    prefixParity (flipAt u' X) u = prefixParity (flipAt u' X) v ↔
      prefixParity X u ≠ prefixParity X v :=
  (not_iff_comm.mp (prefixParity_flipAt_ne_iff X huv)).symm

private lemma two_mul_card_discordant_seq {n : ℕ} {u v : Fin (n + 1)} (huv : u < v) :
    2 * (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        prefixParity X u ≠ prefixParity X v).card = 2 ^ n := by
  let u' : Fin n := ⟨u.1, by have hlt := Fin.lt_def.mp huv; have hv := v.isLt; omega⟩
  have heq_cards :
      (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        prefixParity X u ≠ prefixParity X v).card =
      (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        ¬ prefixParity X u ≠ prefixParity X v).card := by
    refine Finset.card_bij (fun X _ ↦ flipAt u' X) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hX ⊢
      exact (prefixParity_flipAt_eq_iff X huv).mpr hX
    · intro X₁ _ X₂ _ h
      have hinv := congrArg (flipAt u') h
      rwa [flipAt_involutive, flipAt_involutive] at hinv
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hY
      refine ⟨flipAt u' Y, ?_, flipAt_involutive u' Y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (prefixParity_flipAt_ne_iff Y huv).mpr hY
  have htotal :
      (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        prefixParity X u ≠ prefixParity X v).card +
      (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        ¬ prefixParity X u ≠ prefixParity X v).card = 2 ^ n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  omega

/-- Twice the total weight over all `2^n` binary sequences of length `n` equals
`2^n * (n + 1).choose 2`. -/
theorem two_mul_sum_weight_eq (n : ℕ) :
    2 * ∑ X : Fin n → ZMod 2, weight X = 2 ^ n * (n + 1).choose 2 := by
  have hrew : ∀ X : Fin n → ZMod 2,
      weight X = ∑ uv ∈ orderedPairsFinset n,
        if prefixParity X uv.1 ≠ prefixParity X uv.2 then (1 : ℕ) else 0 := by
    intro X
    rw [weight_eq_card_discordantPairs, discordantPairs_def, orderedPairsFinset,
      ← Finset.filter_filter, Finset.card_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ uv ∈ orderedPairsFinset n,
      2 * ∑ X : Fin n → ZMod 2,
        (if prefixParity X uv.1 ≠ prefixParity X uv.2 then (1 : ℕ) else 0) = 2 ^ n := by
    intro uv huv
    rw [orderedPairsFinset, Finset.mem_filter] at huv
    rw [← Finset.card_filter]
    exact two_mul_card_discordant_seq huv.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_orderedPairsFinset,
    mul_comm]

/-- For `1 ≤ n`, the sum of triangle weights over all `2^n` binary sequences of length `n`
equals `2 ^ (n - 1) * (n + 1).choose 2`. -/
theorem sum_weight_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ X : Fin n → ZMod 2, weight X = 2 ^ (n - 1) * (n + 1).choose 2 := by
  have h := two_mul_sum_weight_eq n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [pow_succ', mul_assoc] at h
  omega

/-- Average weight of the Delannoy--Steinhaus triangle over all `2^n` binary generating
sequences of length `n`, as a rational number. -/
noncomputable def averageWeight (n : ℕ) : ℚ :=
  (∑ X : Fin n → ZMod 2, (weight X : ℚ)) / (2 ^ n : ℚ)

/-- Definitional unfolding lemma for `averageWeight`. -/
theorem averageWeight_def (n : ℕ) :
    averageWeight n = (∑ X : Fin n → ZMod 2, (weight X : ℚ)) / (2 ^ n : ℚ) :=
  rfl

/-- Average weight theorem (rational form): the average weight over all `2^n` binary sequences
of length `n` is `(1 / 2) * (n + 1).choose 2`. -/
theorem averageWeight_eq (n : ℕ) :
    averageWeight n = (1 / 2 : ℚ) * ((n + 1).choose 2 : ℚ) := by
  rw [averageWeight_def]
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  have hmul : (2 : ℚ) * ∑ X : Fin n → ZMod 2, (weight X : ℚ) =
      (2 : ℚ) ^ n * ((n + 1).choose 2 : ℚ) := by
    exact_mod_cast two_mul_sum_weight_eq n
  rw [div_eq_iff h2]
  linarith

/-- Average weight theorem (real form): the average weight over all `2^n` binary sequences of
length `n` is `(1 / 2) * (n + 1).choose 2`. -/
theorem averageWeight_real_eq (n : ℕ) :
    (∑ X : Fin n → ZMod 2, (weight X : ℝ)) / (2 : ℝ) ^ n =
      (1 / 2 : ℝ) * ((n + 1).choose 2 : ℝ) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (averageWeight_eq n)
  rw [averageWeight_def] at hq
  push_cast at hq
  exact hq

/-- Binary Delannoy--Steinhaus triangles are balanced on average: the average weight equals half
the number of entries in `TriangleIndex n`. -/
theorem averageWeight_eq_half_card_triangleIndex (n : ℕ) :
    averageWeight n = (1 / 2 : ℚ) * (Fintype.card (TriangleIndex n) : ℚ) := by
  rw [averageWeight_eq, card_triangleIndex_eq_choose]

end Papers.arxiv_2608_17606

end

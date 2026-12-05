module

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2601_18173.GridGraph

/-!
# Horizontal Edges in Grid Graphs of 213-Avoiding Permutations

Formalization of Sections 3–4 (Catalan decomposition reference, gluing identity for `H(π)`,
functional equation for `H(x)`, and closed form for `H_n` and `H(x)`) of N. B. Huamaní,
*Vertex degrees in grid graphs associated with 213-avoiding permutations* (`arXiv:2601.18173v1`).

## Main declarations

- `totalHorizEdges`, `totalHorizEdges_def`, `totalHorizEdges_zero`, `totalHorizEdges_one`:
  total number `H_n` of horizontal edges accumulated over `avoidsFinset n PatternPerm.perm213`.
- `horizEdges_splitGlue`, `horizEdges_splitGlueCast`: gluing identity for `horizEdges` under
  the Catalan minimum-entry block decomposition `splitGlue` / `splitGlueCast`.
- `horizSeries`, `horizSeries_def`, `coeff_horizSeries`, `totalHorizEdges_succ`,
  `horizSeries_functional_eq`: Catalan convolution recurrence for `H_{n + 1}` and algebraic
  functional equation for the ordinary generating function `H(x)` over `ℚ`.
- `horizSeries_eq`, `horizSeries_eq_inv`, `totalHorizEdges_eq_rat`, `two_dvd_mul_centralBinom`,
  `totalHorizEdges_eq`, `totalHorizEdges_two`, `totalHorizEdges_three`,
  `sum_avoidsFinset_perm312_horizEdges`: closed-form generating function
  `x (1 - 4x)^{-3/2} - x (1 - 4x)^{-1}`, closed-form formula
  `H_n = n * \binom{2n}{n} / 2 - 4^{n - 1}` for `n ≥ 1`, small-`n` checks, and transfer to
  `avoidsFinset n PatternPerm.perm312`.

## Source correspondence

Sections 3–4 of `sample-dmtcs-episciences.tex`:
- Section 3: uses `lem_decomp213` (recalled in
  `Papers.arxiv_2601_18173.GridGraph`) and `avoids213DecompEquiv`, `splitGlue`, `splitGlueCast`,
  and `sum_avoidsFinset_perm213_succ` from `PaperLib.Combinatorics.PermutationPattern.Catalan`.
- Section 4.1: `totalHorizEdges`, `horizEdges_splitGlue`, `horizEdges_splitGlueCast`,
  `horizSeries`, `totalHorizEdges_succ`, `horizSeries_functional_eq`.
- Section 4.2: `horizSeries_eq`,
  `horizSeries_eq_inv`, `totalHorizEdges_eq_rat`, `two_dvd_mul_centralBinom`,
  `totalHorizEdges_eq`, `totalHorizEdges_two`, `totalHorizEdges_three`,
  `sum_avoidsFinset_perm312_horizEdges`.

## Formalization Notes

None (in `totalHorizEdges_eq`, the natural-number division `n * n.centralBinom / 2` is exact for
all `n ≥ 1` by `two_dvd_mul_centralBinom`, matching `(n / 2) * \binom{2n}{n}`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18173

open Equiv (Perm)
open Equiv.Perm

open scoped PowerSeries
open PowerSeries (X)

section TotalHorizEdges

/-- Total number `H_n` of horizontal edges in grid graphs of `213`-avoiding permutations of
length `n`. -/
def totalHorizEdges (n : ℕ) : ℕ :=
  ∑ π ∈ avoidsFinset n PatternPerm.perm213, horizEdges π

/-- Definitional unfolding of `Papers.arxiv_2601_18173.totalHorizEdges`. -/
theorem totalHorizEdges_def (n : ℕ) :
    totalHorizEdges n = ∑ π ∈ avoidsFinset n PatternPerm.perm213, horizEdges π := rfl

/-- For `n = 0`, the total horizontal edge count `H_0` is `0`. -/
@[simp, grind =] theorem totalHorizEdges_zero : totalHorizEdges 0 = 0 := by
  simp [totalHorizEdges_def]

/-- For `n = 1`, the total horizontal edge count `H_1` is `0`. -/
@[simp, grind =] theorem totalHorizEdges_one : totalHorizEdges 1 = 0 := by
  rw [totalHorizEdges_def]
  exact Finset.sum_eq_zero fun π _ ↦ horizEdges_one π

end TotalHorizEdges

section GluingIdentity

private lemma horizEdges_eq_sum_range {n : ℕ} (π : Perm (Fin n)) :
    horizEdges π =
      ∑ t ∈ Finset.range (n - 1),
        if ht : t + 1 < n then
          min ((π ⟨t, Nat.lt_of_succ_lt ht⟩).val + 1) ((π ⟨t + 1, ht⟩).val + 1)
        else 0 := by
  rw [horizEdges_def]
  have h1 :
      (∑ t : Fin (n - 1),
          min ((π ⟨t.val, by omega⟩).val + 1) ((π ⟨t.val + 1, by omega⟩).val + 1)) =
        ∑ t : Fin (n - 1),
          (if ht : t.val + 1 < n then
            min ((π ⟨t.val, Nat.lt_of_succ_lt ht⟩).val + 1) ((π ⟨t.val + 1, ht⟩).val + 1)
          else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dite_eq_left (show t.val + 1 < n by have := t.isLt; omega)]
  rw [h1]
  exact Fin.sum_univ_eq_sum_range (fun t ↦
    if ht : t + 1 < n then
      min ((π ⟨t, Nat.lt_of_succ_lt ht⟩).val + 1) ((π ⟨t + 1, ht⟩).val + 1)
    else 0) (n - 1)

private lemma horizEdges_splitGlue_left {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (∑ t ∈ Finset.range i,
        if ht : t + 1 < i + 1 + j then
          min ((splitGlue α β ⟨t, by omega⟩).val + 1)
            ((splitGlue α β ⟨t + 1, ht⟩).val + 1)
        else 0) =
      horizEdges α + (if 2 ≤ i then (i - 1) * (j + 1) else 0) + (if 1 ≤ i then 1 else 0) := by
  cases i with
  | zero => simp
  | succ i' =>
    rw [Finset.sum_range_succ]
    have hlast :
        (if ht : i' + 1 < i' + 1 + 1 + j then
            min ((splitGlue α β ⟨i', by omega⟩).val + 1)
              ((splitGlue α β ⟨i' + 1, ht⟩).val + 1)
          else 0) = 1 := by
      have ht : i' + 1 < i' + 1 + 1 + j := by omega
      have hx1 : (⟨i', by omega⟩ : Fin (i' + 1 + 1 + j)).val < i' + 1 := by dsimp; omega
      rw [dite_eq_left ht, val_splitGlue_lt α β hx1, val_splitGlue_eq α β rfl]
      exact min_eq_right (by omega)
    have hleft :
        (∑ t ∈ Finset.range i',
            if ht : t + 1 < i' + 1 + 1 + j then
              min ((splitGlue α β ⟨t, by omega⟩).val + 1)
                ((splitGlue α β ⟨t + 1, ht⟩).val + 1)
            else 0) = horizEdges α + i' * (j + 1) := by
      calc
        (∑ t ∈ Finset.range i',
            if ht : t + 1 < i' + 1 + 1 + j then
              min ((splitGlue α β ⟨t, by omega⟩).val + 1)
                ((splitGlue α β ⟨t + 1, ht⟩).val + 1)
            else 0)
            = ∑ t ∈ Finset.range i',
                ((if ht : t + 1 < i' + 1 then
                    min ((α ⟨t, by omega⟩).val + 1) ((α ⟨t + 1, ht⟩).val + 1)
                  else 0) + (j + 1)) := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht' : t < i' := Finset.mem_range.mp ht
              have hlt1 : t + 1 < i' + 1 + 1 + j := by omega
              have hlt2 : t + 1 < i' + 1 := by omega
              have hx1 : (⟨t, by omega⟩ : Fin (i' + 1 + 1 + j)).val < i' + 1 := by dsimp; omega
              have hx2 : (⟨t + 1, hlt1⟩ : Fin (i' + 1 + 1 + j)).val < i' + 1 := by dsimp; omega
              rw [dite_eq_left hlt1, dite_eq_left hlt2, val_splitGlue_lt α β hx1,
                val_splitGlue_lt α β hx2]
              dsimp only
              omega
        _ = (∑ t ∈ Finset.range i',
              if ht : t + 1 < i' + 1 then
                min ((α ⟨t, by omega⟩).val + 1) ((α ⟨t + 1, ht⟩).val + 1)
              else 0) + ∑ _ ∈ Finset.range i', (j + 1) := Finset.sum_add_distrib
        _ = horizEdges α + i' * (j + 1) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul, horizEdges_eq_sum_range α,
                show i' + 1 - 1 = i' by omega]
    rw [hlast, hleft]
    by_cases hi' : 1 ≤ i'
    · have h2 : 2 ≤ i' + 1 := by omega
      simp only [h2, ↓reduceIte, show 1 ≤ i' + 1 by omega]
      rw [show i' + 1 - 1 = i' by omega]
    · have hi0 : i' = 0 := by omega
      subst hi0
      simp

private lemma horizEdges_splitGlue_right {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (∑ t ∈ Finset.range j,
        if ht : i + t + 1 < i + 1 + j then
          min ((splitGlue α β ⟨i + t, by omega⟩).val + 1)
            ((splitGlue α β ⟨i + t + 1, ht⟩).val + 1)
        else 0) =
      horizEdges β + (if 2 ≤ j then j - 1 else 0) + (if 1 ≤ j then 1 else 0) := by
  cases j with
  | zero => simp
  | succ j' =>
    rw [Finset.sum_range_succ']
    have hfirst :
        (if ht : i + 0 + 1 < i + 1 + (j' + 1) then
            min ((splitGlue α β ⟨i + 0, by omega⟩).val + 1)
              ((splitGlue α β ⟨i + 0 + 1, ht⟩).val + 1)
          else 0) = 1 := by
      have ht : i + 0 + 1 < i + 1 + (j' + 1) := by omega
      have hx1 : (⟨i + 0, by omega⟩ : Fin (i + 1 + (j' + 1))).val = i := by simp
      have hx2 : i < (⟨i + 0 + 1, ht⟩ : Fin (i + 1 + (j' + 1))).val := by simp
      rw [dite_eq_left ht, val_splitGlue_eq α β hx1, val_splitGlue_gt α β hx2]
      exact min_eq_left (by omega)
    have hright :
        (∑ t ∈ Finset.range j',
            if ht : i + (t + 1) + 1 < i + 1 + (j' + 1) then
              min ((splitGlue α β ⟨i + (t + 1), by omega⟩).val + 1)
                ((splitGlue α β ⟨i + (t + 1) + 1, ht⟩).val + 1)
            else 0) = horizEdges β + j' := by
      calc
        (∑ t ∈ Finset.range j',
            if ht : i + (t + 1) + 1 < i + 1 + (j' + 1) then
              min ((splitGlue α β ⟨i + (t + 1), by omega⟩).val + 1)
                ((splitGlue α β ⟨i + (t + 1) + 1, ht⟩).val + 1)
            else 0)
            = ∑ t ∈ Finset.range j',
                ((if ht : t + 1 < j' + 1 then
                    min ((β ⟨t, by omega⟩).val + 1) ((β ⟨t + 1, ht⟩).val + 1)
                  else 0) + 1) := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht' : t < j' := Finset.mem_range.mp ht
              have hlt1 : i + (t + 1) + 1 < i + 1 + (j' + 1) := by omega
              have hlt2 : t + 1 < j' + 1 := by omega
              have hx1 : i < (⟨i + (t + 1), by omega⟩ : Fin (i + 1 + (j' + 1))).val := by
                dsimp; omega
              have hx2 : i < (⟨i + (t + 1) + 1, hlt1⟩ : Fin (i + 1 + (j' + 1))).val := by
                dsimp; omega
              rw [dite_eq_left hlt1, dite_eq_left hlt2, val_splitGlue_gt α β hx1,
                val_splitGlue_gt α β hx2]
              have h1 : (⟨(⟨i + (t + 1), by omega⟩ : Fin (i + 1 + (j' + 1))).val - (i + 1),
                  by dsimp; omega⟩ : Fin (j' + 1)) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
              have h2 : (⟨(⟨i + (t + 1) + 1, hlt1⟩ : Fin (i + 1 + (j' + 1))).val - (i + 1),
                  by dsimp; omega⟩ : Fin (j' + 1)) = ⟨t + 1, hlt2⟩ := Fin.ext (by dsimp; omega)
              rw [h1, h2]
              omega
        _ = (∑ t ∈ Finset.range j',
              if ht : t + 1 < j' + 1 then
                min ((β ⟨t, by omega⟩).val + 1) ((β ⟨t + 1, ht⟩).val + 1)
              else 0) + ∑ _ ∈ Finset.range j', 1 := Finset.sum_add_distrib
        _ = horizEdges β + j' := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
                horizEdges_eq_sum_range β, show j' + 1 - 1 = j' by omega]
    rw [hfirst, hright]
    by_cases hj' : 1 ≤ j'
    · have h2 : 2 ≤ j' + 1 := by omega
      simp only [h2, ↓reduceIte, show 1 ≤ j' + 1 by omega]
      omega
    · have hj0 : j' = 0 := by omega
      subst hj0
      simp

/-- Gluing identity for `horizEdges` under `splitGlue α β`. -/
theorem horizEdges_splitGlue {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    horizEdges (splitGlue α β) =
      horizEdges α + horizEdges β + (if 2 ≤ i then (i - 1) * (j + 1) else 0) +
        (if 2 ≤ j then j - 1 else 0) + (if 1 ≤ i then 1 else 0) + (if 1 ≤ j then 1 else 0) := by
  rw [horizEdges_eq_sum_range (splitGlue α β), show i + 1 + j - 1 = i + j by omega,
    Finset.sum_range_add]
  rw [horizEdges_splitGlue_left α β, horizEdges_splitGlue_right α β]
  omega

private lemma horizEdges_permCongr_finCongr {m n : ℕ} (h : m = n) (π : Perm (Fin m)) :
    horizEdges (Equiv.permCongr (finCongr h) π) = horizEdges π := by
  subst h
  have heq : Equiv.permCongr (finCongr rfl) π = π := by ext x; rfl
  rw [heq]

/-- Gluing identity for `horizEdges` under `splitGlueCast hij α β`. -/
theorem horizEdges_splitGlueCast {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) :
    horizEdges (splitGlueCast hij α β) =
      horizEdges α + horizEdges β + (if 2 ≤ i then (i - 1) * (j + 1) else 0) +
        (if 2 ≤ j then j - 1 else 0) + (if 1 ≤ i then 1 else 0) + (if 1 ≤ j then 1 else 0) := by
  rw [splitGlueCast_def, horizEdges_permCongr_finCongr (by omega), horizEdges_splitGlue]

end GluingIdentity

section FunctionalEquation

/-- Ordinary generating function `H(x) = ∑_{n ≥ 0} H_n x^n` over `ℚ` of total horizontal edges in
grid graphs of `213`-avoiding permutations. -/
noncomputable def horizSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (totalHorizEdges n : ℚ)

/-- Definitional expansion of `Papers.arxiv_2601_18173.horizSeries`. -/
theorem horizSeries_def : horizSeries = PowerSeries.mk fun n ↦ (totalHorizEdges n : ℚ) := rfl

/-- Coefficient extraction for `Papers.arxiv_2601_18173.horizSeries`. -/
@[simp, grind =] theorem coeff_horizSeries (n : ℕ) :
    PowerSeries.coeff n horizSeries = (totalHorizEdges n : ℚ) :=
  PowerSeries.coeff_mk n _

/-- Catalan convolution recurrence for `totalHorizEdges (n + 1)`. -/
theorem totalHorizEdges_succ (n : ℕ) :
    totalHorizEdges (n + 1) =
      ∑ k : Fin (n + 1),
        (totalHorizEdges k.val * catalan (n - k.val) +
          catalan k.val * totalHorizEdges (n - k.val) +
          ((if 2 ≤ k.val then (k.val - 1) * (n - k.val + 1) else 0) +
            (if 2 ≤ n - k.val then n - k.val - 1 else 0) +
            (if 1 ≤ k.val then 1 else 0) +
            (if 1 ≤ n - k.val then 1 else 0)) * (catalan k.val * catalan (n - k.val))) := by
  rw [totalHorizEdges_def, sum_avoidsFinset_perm213_succ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let i := k.val
  let j := n - k.val
  let hij : i + j = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  let c := (if 2 ≤ i then (i - 1) * (j + 1) else 0) + (if 2 ≤ j then j - 1 else 0) +
    (if 1 ≤ i then 1 else 0) + (if 1 ≤ j then 1 else 0)
  have hterm : ∀ α : Perm (Fin i), ∀ β : Perm (Fin j),
      horizEdges (splitGlueCast hij α β) = horizEdges α + horizEdges β + c :=
    fun α β ↦ by rw [horizEdges_splitGlueCast]; omega
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ α ∈ avoidsFinset i PatternPerm.perm213,
      ∑ _ ∈ avoidsFinset j PatternPerm.perm213, horizEdges α) =
      totalHorizEdges i * catalan j := by
    simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, card_avoidsFinset_perm213,
      ← totalHorizEdges_def, mul_comm]
  have h2 : (∑ _ ∈ avoidsFinset i PatternPerm.perm213,
      ∑ β ∈ avoidsFinset j PatternPerm.perm213, horizEdges β) =
      catalan i * totalHorizEdges j := by
    simp_rw [Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213, ← totalHorizEdges_def]
  have h3 : (∑ _ ∈ avoidsFinset i PatternPerm.perm213,
      ∑ _ ∈ avoidsFinset j PatternPerm.perm213, c) = c * (catalan i * catalan j) := by
    simp only [Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213]
    ring
  rw [h1, h2, h3]

private noncomputable def catalanSeriesQ : ℚ⟦X⟧ :=
  PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)

private lemma catalanSeriesQ_def :
    catalanSeriesQ = PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) := rfl

@[simp] private lemma coeff_catalanSeriesQ (n : ℕ) :
    PowerSeries.coeff n catalanSeriesQ = (catalan n : ℚ) := by
  simp [catalanSeriesQ_def, PowerSeries.catalanSeries_coeff]

@[simp] private lemma constantCoeff_catalanSeriesQ :
    PowerSeries.constantCoeff catalanSeriesQ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_catalanSeriesQ, catalan_zero, Nat.cast_one]

@[simp] private lemma constantCoeff_horizSeries :
    PowerSeries.constantCoeff horizSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_horizSeries, totalHorizEdges_zero,
    Nat.cast_zero]

private lemma catalanSeriesQ_sq_mul_X : X * catalanSeriesQ ^ 2 = catalanSeriesQ - 1 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  change catalanSeriesQ ^ 2 * X + 1 = catalanSeriesQ at h
  linear_combination h

private lemma coeff_X_mul_deriv_sub_add_one (i : ℕ) :
    PowerSeries.coeff i (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) =
      if 2 ≤ i then ((i - 1 : ℕ) : ℚ) * (catalan i : ℚ) else 0 := by
  rcases i with _ | _ | k
  · simp
  · simp [PowerSeries.coeff_derivative]
  · simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coeff_catalanSeriesQ]
    rw [ite_eq_left (by omega), show k + 2 - 1 = k + 1 by omega]
    have h1 : PowerSeries.coeff (k + 2) (1 : ℚ⟦X⟧) = 0 := by simp
    rw [h1, add_zero]
    push_cast
    ring

private lemma coeff_X_mul_deriv_add_self (j : ℕ) :
    PowerSeries.coeff j (X * PowerSeries.derivative catalanSeriesQ + catalanSeriesQ) =
      ((j + 1 : ℕ) : ℚ) * (catalan j : ℚ) := by
  cases j with
  | zero => simp
  | succ k =>
    simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coeff_catalanSeriesQ]
    push_cast
    ring

/-- Algebraic functional equation for the horizontal-edge generating function `H(x)` in `ℚ⟦X⟧`. -/
theorem horizSeries_functional_eq :
    (1 - 2 * X * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) * horizSeries =
      X * (X * PowerSeries.derivative (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) -
          PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) + 1) *
        (X * PowerSeries.derivative (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) +
          2 * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) +
        2 * (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) - 1 -
          X * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) := by
  change (1 - 2 * X * catalanSeriesQ) * horizSeries =
    X * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
        (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ) +
      2 * (catalanSeriesQ - 1 - X * catalanSeriesQ)
  ext m
  cases m with
  | zero => simp
  | succ n =>
    have hL :
        PowerSeries.coeff (n + 1) ((1 - 2 * X * catalanSeriesQ) * horizSeries) =
          (totalHorizEdges (n + 1) : ℚ) -
            (∑ p ∈ Finset.antidiagonal n,
              ((totalHorizEdges p.1 : ℚ) * (catalan p.2 : ℚ) +
                (catalan p.1 : ℚ) * (totalHorizEdges p.2 : ℚ))) := by
      have hsub : (1 - 2 * X * catalanSeriesQ) * horizSeries =
          horizSeries - 2 * (X * (catalanSeriesQ * horizSeries)) := by ring
      rw [hsub, map_sub, coeff_horizSeries,
        show (2 : ℚ⟦X⟧) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
      have hswap :
          ∑ p ∈ Finset.antidiagonal n, (catalan p.1 : ℚ) * (totalHorizEdges p.2 : ℚ) =
            ∑ p ∈ Finset.antidiagonal n, (totalHorizEdges p.1 : ℚ) * (catalan p.2 : ℚ) := by
        rw [← Finset.Nat.sum_antidiagonal_swap
          (f := fun p : ℕ × ℕ ↦ (catalan p.1 : ℚ) * (totalHorizEdges p.2 : ℚ))]
        refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      simp only [coeff_catalanSeriesQ, coeff_horizSeries, Finset.sum_add_distrib]
      rw [hswap]
      ring
    have hR1 :
        PowerSeries.coeff (n + 1)
            (X * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
              (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ)) =
          ∑ p ∈ Finset.antidiagonal n,
            ((if 2 ≤ p.1 then ((p.1 - 1 : ℕ) : ℚ) * ((p.2 + 1 : ℕ) : ℚ) else 0) +
              (if 2 ≤ p.2 then ((p.2 - 1 : ℕ) : ℚ) else 0)) *
              ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) := by
      have hsplit :
          X * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
              (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ) =
            X * ((X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
                (X * PowerSeries.derivative catalanSeriesQ + catalanSeriesQ) +
              (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
                catalanSeriesQ) := by ring
      rw [hsplit, PowerSeries.coeff_succ_X_mul, map_add,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      simp_rw [coeff_X_mul_deriv_sub_add_one, coeff_X_mul_deriv_add_self, coeff_catalanSeriesQ]
      have hswap :
          (∑ p ∈ Finset.antidiagonal n,
              (if 2 ≤ p.1 then ((p.1 - 1 : ℕ) : ℚ) * (catalan p.1 : ℚ) else 0) *
                (catalan p.2 : ℚ)) =
            ∑ p ∈ Finset.antidiagonal n,
              (if 2 ≤ p.2 then ((p.2 - 1 : ℕ) : ℚ) else 0) *
                ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) := by
        rw [← Finset.Nat.sum_antidiagonal_swap
          (f := fun p : ℕ × ℕ ↦
            (if 2 ≤ p.1 then ((p.1 - 1 : ℕ) : ℚ) * (catalan p.1 : ℚ) else 0) *
              (catalan p.2 : ℚ))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Prod.fst_swap, Prod.snd_swap]
        split_ifs <;> ring
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    have hR2 :
        PowerSeries.coeff (n + 1) (2 * (catalanSeriesQ - 1 - X * catalanSeriesQ)) =
          ∑ p ∈ Finset.antidiagonal n,
            ((if 1 ≤ p.1 then (1 : ℚ) else 0) + (if 1 ≤ p.2 then (1 : ℚ) else 0)) *
              ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) := by
      rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul, map_sub, map_sub,
        coeff_catalanSeriesQ, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero,
        PowerSeries.coeff_succ_X_mul, coeff_catalanSeriesQ]
      have hcat : (catalan (n + 1) : ℚ) =
          ∑ p ∈ Finset.antidiagonal n, (catalan p.1 : ℚ) * (catalan p.2 : ℚ) := by
        rw [catalan_succ', Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by push_cast; rfl
      have hc0 : (catalan n : ℚ) =
          ∑ p ∈ Finset.antidiagonal n,
            (if p.1 = 0 then (1 : ℚ) else 0) * ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ (if i = 0 then (1 : ℚ) else 0) * ((catalan i : ℚ) * (catalan j : ℚ))),
          Finset.sum_range_succ']
        have hzero : ∑ k ∈ Finset.range n,
            (if k + 1 = 0 then (1 : ℚ) else 0) *
              ((catalan (k + 1) : ℚ) * (catalan (n - (k + 1)) : ℚ)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp
        rw [hzero, zero_add]
        simp
      have hside : (catalan (n + 1) : ℚ) - (catalan n : ℚ) =
          ∑ p ∈ Finset.antidiagonal n,
            (if 1 ≤ p.1 then (1 : ℚ) else 0) * ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) := by
        rw [hcat, hc0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.1 = 0
        · simp [hp]
        · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp
          simp [hp, hp1]
      have hside2 : (catalan (n + 1) : ℚ) - (catalan n : ℚ) =
          ∑ p ∈ Finset.antidiagonal n,
            (if 1 ≤ p.2 then (1 : ℚ) else 0) * ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) := by
        rw [hside, ← Finset.Nat.sum_antidiagonal_swap
          (f := fun p : ℕ × ℕ ↦
            (if 1 ≤ p.1 then (1 : ℚ) else 0) * ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)))]
        refine Finset.sum_congr rfl fun p _ ↦ by
          simp only [Prod.fst_swap, Prod.snd_swap]
          ring
      rw [two_mul]
      nth_rw 1 [hside]
      rw [hside2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hL, map_add, hR1, hR2]
    have hrec : (totalHorizEdges (n + 1) : ℚ) =
        ∑ p ∈ Finset.antidiagonal n,
          ((totalHorizEdges p.1 : ℚ) * (catalan p.2 : ℚ) +
            (catalan p.1 : ℚ) * (totalHorizEdges p.2 : ℚ) +
            ((if 2 ≤ p.1 then ((p.1 - 1 : ℕ) : ℚ) * ((p.2 + 1 : ℕ) : ℚ) else 0) +
              (if 2 ≤ p.2 then ((p.2 - 1 : ℕ) : ℚ) else 0) +
              (if 1 ≤ p.1 then (1 : ℚ) else 0) + (if 1 ≤ p.2 then (1 : ℚ) else 0)) *
              ((catalan p.1 : ℚ) * (catalan p.2 : ℚ))) := by
      have ht := congrArg (Nat.cast (R := ℚ)) (totalHorizEdges_succ n)
      rw [Fin.sum_univ_eq_sum_range (fun i ↦
        totalHorizEdges i * catalan (n - i) + catalan i * totalHorizEdges (n - i) +
          ((if 2 ≤ i then (i - 1) * (n - i + 1) else 0) + (if 2 ≤ n - i then n - i - 1 else 0) +
            (if 1 ≤ i then 1 else 0) + (if 1 ≤ n - i then 1 else 0)) *
            (catalan i * catalan (n - i))) (n + 1)] at ht
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ totalHorizEdges i * catalan j + catalan i * totalHorizEdges j +
          ((if 2 ≤ i then (i - 1) * (j + 1) else 0) + (if 2 ≤ j then j - 1 else 0) +
            (if 1 ≤ i then 1 else 0) + (if 1 ≤ j then 1 else 0)) * (catalan i * catalan j))] at ht
      rw [ht]
      push_cast
      rfl
    rw [hrec, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring

end FunctionalEquation

section ClosedForm

private noncomputable def sqrtOneSubFourX : ℚ⟦X⟧ :=
  PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧)

private lemma sqrtOneSubFourX_def :
    sqrtOneSubFourX = PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧) := rfl

private lemma sqrtOneSubFourX_eq : sqrtOneSubFourX = 1 - 2 * X * catalanSeriesQ := by
  rw [sqrtOneSubFourX_def, catalanSeriesQ_def]
  exact PowerSeries.posSqrt_one_sub_four_mul_X

private lemma sqrtOneSubFourX_sq : sqrtOneSubFourX ^ 2 = 1 - 4 * X :=
  PowerSeries.posSqrt_sq (by simp)

private lemma constantCoeff_sqrtOneSubFourX :
    PowerSeries.constantCoeff sqrtOneSubFourX = 1 :=
  PowerSeries.constantCoeff_posSqrt _

private lemma sqrtOneSubFourX_mul_inv : sqrtOneSubFourX * sqrtOneSubFourX⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel sqrtOneSubFourX (by rw [constantCoeff_sqrtOneSubFourX]; norm_num)

private lemma inv_mul_sqrtOneSubFourX : sqrtOneSubFourX⁻¹ * sqrtOneSubFourX = 1 :=
  PowerSeries.inv_mul_cancel sqrtOneSubFourX (by rw [constantCoeff_sqrtOneSubFourX]; norm_num)

private lemma half_mul_two_series : PowerSeries.C (2⁻¹ : ℚ) * (2 : ℚ⟦X⟧) = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_mul]
  norm_num

private lemma sqrtOneSubFourX_mul_derivative :
    sqrtOneSubFourX * PowerSeries.derivative sqrtOneSubFourX = -2 := by
  have hd := PowerSeries.derivative_posSqrt (f := (1 - 4 * X : ℚ⟦X⟧)) (by simp)
  have hder : PowerSeries.derivative (1 - 4 * X : ℚ⟦X⟧) = -4 := by
    rw [show (4 : ℚ⟦X⟧) = PowerSeries.C 4 by rfl, map_sub, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, PowerSeries.derivative_one, PowerSeries.derivative_C, PowerSeries.derivative_X]
    ring
  rw [hder] at hd
  change 2 * sqrtOneSubFourX * PowerSeries.derivative sqrtOneSubFourX = -4 at hd
  have hc := congrArg (PowerSeries.C (2⁻¹ : ℚ) * ·) hd
  have h4 : PowerSeries.C (2⁻¹ : ℚ) * (-4 : ℚ⟦X⟧) = -2 := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ)) 4, ← map_neg, ← map_mul,
      ← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_neg]
    norm_num
  rw [← mul_assoc, ← mul_assoc, half_mul_two_series, one_mul, h4] at hc
  exact hc

private lemma derivative_X_mul_catalanSeriesQ :
    PowerSeries.derivative (X * catalanSeriesQ) = sqrtOneSubFourX⁻¹ := by
  have hS := sqrtOneSubFourX_mul_derivative
  have hXC : 2 * PowerSeries.derivative (X * catalanSeriesQ) =
      -PowerSeries.derivative sqrtOneSubFourX := by
    have h1 : 2 * (X * catalanSeriesQ) = 1 - sqrtOneSubFourX := by
      linear_combination sqrtOneSubFourX_eq
    have h2 := congrArg PowerSeries.derivative h1
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 by rfl, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_C, mul_zero, add_zero, map_sub, PowerSeries.derivative_one,
      zero_sub] at h2
    exact h2
  have h2mul : 2 * (sqrtOneSubFourX * PowerSeries.derivative (X * catalanSeriesQ)) = 2 := by
    linear_combination sqrtOneSubFourX * hXC - hS
  have hmul : sqrtOneSubFourX * PowerSeries.derivative (X * catalanSeriesQ) = 1 := by
    have hc := congrArg (PowerSeries.C (2⁻¹ : ℚ) * ·) h2mul
    rw [← mul_assoc, half_mul_two_series, one_mul] at hc
    exact hc
  calc
    PowerSeries.derivative (X * catalanSeriesQ)
        = sqrtOneSubFourX⁻¹ * (sqrtOneSubFourX * PowerSeries.derivative (X * catalanSeriesQ)) := by
          rw [← mul_assoc, inv_mul_sqrtOneSubFourX, one_mul]
    _ = sqrtOneSubFourX⁻¹ := by rw [hmul, mul_one]

private lemma coeff_invSqrtOneSubFourX (m : ℕ) :
    PowerSeries.coeff m (sqrtOneSubFourX⁻¹) = (m.centralBinom : ℚ) := by
  rw [← derivative_X_mul_catalanSeriesQ, PowerSeries.coeff_derivative,
    PowerSeries.coeff_succ_X_mul, coeff_catalanSeriesQ]
  have hcb := congrArg (Nat.cast (R := ℚ)) (succ_mul_catalan_eq_centralBinom m)
  push_cast at hcb
  linear_combination hcb

private lemma inv_sq_sqrtOneSubFourX :
    sqrtOneSubFourX⁻¹ ^ 2 = (1 - 4 * X : ℚ⟦X⟧)⁻¹ := by
  have h1 : (1 - 4 * X : ℚ⟦X⟧) * sqrtOneSubFourX⁻¹ ^ 2 = 1 := by
    rw [← sqrtOneSubFourX_sq, ← mul_pow, sqrtOneSubFourX_mul_inv, one_pow]
  have hinv : (1 - 4 * X : ℚ⟦X⟧)⁻¹ * (1 - 4 * X : ℚ⟦X⟧) = 1 :=
    PowerSeries.inv_mul_cancel (1 - 4 * X : ℚ⟦X⟧) (by simp)
  calc
    sqrtOneSubFourX⁻¹ ^ 2
        = ((1 - 4 * X : ℚ⟦X⟧)⁻¹ * (1 - 4 * X : ℚ⟦X⟧)) * sqrtOneSubFourX⁻¹ ^ 2 := by
          rw [hinv, one_mul]
    _ = (1 - 4 * X : ℚ⟦X⟧)⁻¹ := by rw [mul_assoc, h1, mul_one]

private lemma inv_one_sub_four_X_eq :
    (1 - 4 * X : ℚ⟦X⟧)⁻¹ = PowerSeries.mk fun m ↦ (4 : ℚ) ^ m := by
  have hmul : (1 - 4 * X : ℚ⟦X⟧) * PowerSeries.mk (fun m ↦ (4 : ℚ) ^ m) = 1 := by
    ext m
    cases m with
    | zero => simp
    | succ k =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
        mul_assoc, show (4 : ℚ⟦X⟧) = PowerSeries.C 4 by rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k)]
      ring
  have hinv : (1 - 4 * X : ℚ⟦X⟧)⁻¹ * (1 - 4 * X : ℚ⟦X⟧) = 1 :=
    PowerSeries.inv_mul_cancel (1 - 4 * X : ℚ⟦X⟧) (by simp)
  calc
    (1 - 4 * X : ℚ⟦X⟧)⁻¹
        = ((1 - 4 * X : ℚ⟦X⟧)⁻¹ * (1 - 4 * X : ℚ⟦X⟧)) *
            PowerSeries.mk (fun m ↦ (4 : ℚ) ^ m) := by
          rw [mul_assoc, hmul, mul_one]
    _ = PowerSeries.mk fun m ↦ (4 : ℚ) ^ m := by rw [hinv, one_mul]

private lemma coeff_invSqrtOneSubFourX_sq (m : ℕ) :
    PowerSeries.coeff m (sqrtOneSubFourX⁻¹ ^ 2) = (4 : ℚ) ^ m := by
  rw [inv_sq_sqrtOneSubFourX, inv_one_sub_four_X_eq, PowerSeries.coeff_mk]

private lemma derivative_invSqrtOneSubFourX :
    PowerSeries.derivative (sqrtOneSubFourX⁻¹) = 2 * sqrtOneSubFourX⁻¹ ^ 3 := by
  have hd : sqrtOneSubFourX * PowerSeries.derivative (sqrtOneSubFourX⁻¹) +
      sqrtOneSubFourX⁻¹ * PowerSeries.derivative sqrtOneSubFourX = 0 := by
    have h0 := congrArg PowerSeries.derivative sqrtOneSubFourX_mul_inv
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_one] at h0
    linear_combination h0
  have hS := sqrtOneSubFourX_mul_derivative
  have h2 : sqrtOneSubFourX ^ 2 * PowerSeries.derivative (sqrtOneSubFourX⁻¹) =
      2 * sqrtOneSubFourX⁻¹ := by
    linear_combination sqrtOneSubFourX * hd - sqrtOneSubFourX⁻¹ * hS
  calc
    PowerSeries.derivative (sqrtOneSubFourX⁻¹)
        = sqrtOneSubFourX⁻¹ ^ 2 *
            (sqrtOneSubFourX ^ 2 * PowerSeries.derivative (sqrtOneSubFourX⁻¹)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_sqrtOneSubFourX, one_pow, one_mul]
    _ = sqrtOneSubFourX⁻¹ ^ 2 * (2 * sqrtOneSubFourX⁻¹) := by rw [h2]
    _ = 2 * sqrtOneSubFourX⁻¹ ^ 3 := by ring

private lemma coeff_invSqrtOneSubFourX_cube (m : ℕ) :
    PowerSeries.coeff m (sqrtOneSubFourX⁻¹ ^ 3) = (((2 * m + 1) * m.centralBinom : ℕ) : ℚ) := by
  have hd := congrArg (PowerSeries.coeff m) derivative_invSqrtOneSubFourX
  rw [PowerSeries.coeff_derivative, coeff_invSqrtOneSubFourX,
    show (2 : ℚ⟦X⟧) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul] at hd
  have hcb := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ m)
  push_cast at hcb hd ⊢
  linear_combination (hcb - hd) / 2

/-- Closed-form ordinary generating function for total horizontal edges in terms of
`(1 - 4x)^{-1/2}`: `H(x) = x (1 - 4x)^{-3/2} - x (1 - 4x)^{-1}`. -/
theorem horizSeries_eq :
    horizSeries =
      X * (PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧))⁻¹ ^ 3 -
        X * (PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧))⁻¹ ^ 2 := by
  change horizSeries = X * sqrtOneSubFourX⁻¹ ^ 3 - X * sqrtOneSubFourX⁻¹ ^ 2
  have hfe := horizSeries_functional_eq
  change (1 - 2 * X * catalanSeriesQ) * horizSeries =
      X * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
          (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ) +
        2 * (catalanSeriesQ - 1 - X * catalanSeriesQ) at hfe
  rw [← sqrtOneSubFourX_eq] at hfe
  have hder :
      sqrtOneSubFourX * (X * PowerSeries.derivative catalanSeriesQ + catalanSeriesQ) = 1 := by
    have h := congrArg (sqrtOneSubFourX * ·) derivative_X_mul_catalanSeriesQ
    rw [sqrtOneSubFourX_mul_inv, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_X, mul_one] at h
    linear_combination h
  have hS_sq : sqrtOneSubFourX ^ 2 = 1 - 4 * X := sqrtOneSubFourX_sq
  have hS_def : sqrtOneSubFourX = 1 - 2 * X * catalanSeriesQ := sqrtOneSubFourX_eq
  have hcat : X * catalanSeriesQ ^ 2 = catalanSeriesQ - 1 := catalanSeriesQ_sq_mul_X
  have hcube : sqrtOneSubFourX ^ 3 * horizSeries = X - X * sqrtOneSubFourX := by
    have hRHS :
        sqrtOneSubFourX ^ 2 *
            (X * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
                (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ) +
              2 * (catalanSeriesQ - 1 - X * catalanSeriesQ)) =
          X - X * sqrtOneSubFourX := by
      have hfac1 :
          sqrtOneSubFourX * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) =
            2 * X * catalanSeriesQ * (catalanSeriesQ - 1) := by
        linear_combination hder + (1 - 2 * catalanSeriesQ) * hS_def + 2 * hcat
      have hfac2 :
          sqrtOneSubFourX * (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ) =
            3 - catalanSeriesQ := by
        linear_combination hder + catalanSeriesQ * hS_def - 2 * hcat
      have hmid :
          sqrtOneSubFourX ^ 2 *
              (X * (X * PowerSeries.derivative catalanSeriesQ - catalanSeriesQ + 1) *
                  (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ) +
                2 * (catalanSeriesQ - 1 - X * catalanSeriesQ)) =
            2 * X * catalanSeriesQ * (catalanSeriesQ - 1) * (1 - X - X * catalanSeriesQ) := by
        linear_combination
          X * (sqrtOneSubFourX *
              (X * PowerSeries.derivative catalanSeriesQ + 2 * catalanSeriesQ)) * hfac1 +
            X * (2 * X * catalanSeriesQ * (catalanSeriesQ - 1)) * hfac2 +
            2 * (catalanSeriesQ - 1 - X * catalanSeriesQ) * hS_sq -
            2 * (1 - 4 * X) * hcat
      rw [hmid]
      linear_combination -2 * X * catalanSeriesQ * hcat + X * hS_def
    calc
      sqrtOneSubFourX ^ 3 * horizSeries
          = sqrtOneSubFourX ^ 2 * (sqrtOneSubFourX * horizSeries) := by ring
      _ = X - X * sqrtOneSubFourX := by rw [hfe, hRHS]
  calc
    horizSeries
        = sqrtOneSubFourX⁻¹ ^ 3 * (sqrtOneSubFourX ^ 3 * horizSeries) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_sqrtOneSubFourX, one_pow, one_mul]
    _ = sqrtOneSubFourX⁻¹ ^ 3 * (X - X * sqrtOneSubFourX) := by rw [hcube]
    _ = X * sqrtOneSubFourX⁻¹ ^ 3 -
          X * sqrtOneSubFourX⁻¹ ^ 2 * (sqrtOneSubFourX⁻¹ * sqrtOneSubFourX) := by ring
    _ = X * sqrtOneSubFourX⁻¹ ^ 3 - X * sqrtOneSubFourX⁻¹ ^ 2 := by
          rw [inv_mul_sqrtOneSubFourX, mul_one]

/-- Closed-form ordinary generating function for total horizontal edges:
`H(x) = x (1 - 4x)^{-3/2} - x (1 - 4x)^{-1}`. -/
theorem horizSeries_eq_inv :
    horizSeries =
      X * (PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧))⁻¹ ^ 3 - X * (1 - 4 * X : ℚ⟦X⟧)⁻¹ := by
  rw [horizSeries_eq]
  change X * sqrtOneSubFourX⁻¹ ^ 3 - X * sqrtOneSubFourX⁻¹ ^ 2 = _
  rw [inv_sq_sqrtOneSubFourX]
  rfl

/-- Closed-form rational formula `H_n = (n / 2) * \binom{2n}{n} - 4^{n - 1}` for `n ≥ 1`. -/
theorem totalHorizEdges_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (totalHorizEdges n : ℚ) = (n : ℚ) / 2 * n.centralBinom - 4 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have hcoeff := congrArg (PowerSeries.coeff (m + 1)) horizSeries_eq
    rw [coeff_horizSeries, map_sub] at hcoeff
    change _ = PowerSeries.coeff (m + 1) (X * sqrtOneSubFourX⁻¹ ^ 3) -
        PowerSeries.coeff (m + 1) (X * sqrtOneSubFourX⁻¹ ^ 2) at hcoeff
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_invSqrtOneSubFourX_cube, coeff_invSqrtOneSubFourX_sq] at hcoeff
    have hcb := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ m)
    push_cast at hcb hcoeff ⊢
    linear_combination hcoeff - hcb / 2

/-- For every `n ≥ 1`, `2` divides `n * \binom{2n}{n}`. -/
theorem two_dvd_mul_centralBinom {n : ℕ} (hn : 1 ≤ n) : 2 ∣ n * n.centralBinom := by
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨(2 * m + 1) * m.centralBinom, ?_⟩
    rw [Nat.succ_mul_centralBinom_succ, mul_assoc]

/-- Closed-form natural-number formula `H_n = n * \binom{2n}{n} / 2 - 4^{n - 1}` for `n ≥ 1`. -/
theorem totalHorizEdges_eq {n : ℕ} (hn : 1 ≤ n) :
    totalHorizEdges n = n * n.centralBinom / 2 - 4 ^ (n - 1) := by
  obtain ⟨k, hk⟩ := two_dvd_mul_centralBinom hn
  have hdiv : n * n.centralBinom / 2 = k := by
    rw [hk, Nat.mul_div_right _ Nat.zero_lt_two]
  have hrat := totalHorizEdges_eq_rat hn
  have hk_rat : (n : ℚ) / 2 * (n.centralBinom : ℚ) = (k : ℚ) := by
    have hk' : (n : ℚ) * (n.centralBinom : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
    linear_combination hk' / 2
  rw [hk_rat] at hrat
  have heq_rat : ((totalHorizEdges n + 4 ^ (n - 1) : ℕ) : ℚ) = (k : ℚ) := by
    push_cast
    linear_combination hrat
  have heq : totalHorizEdges n + 4 ^ (n - 1) = k := Nat.cast_injective heq_rat
  rw [hdiv]
  omega

/-- Concrete horizontal-edge total for `n = 2`: `H_2 = 2`. -/
theorem totalHorizEdges_two : totalHorizEdges 2 = 2 := by
  rw [totalHorizEdges_succ 1, Fin.sum_univ_two]
  simp

/-- Concrete horizontal-edge total for `n = 3`: `H_3 = 14`. -/
theorem totalHorizEdges_three : totalHorizEdges 3 = 14 := by
  rw [totalHorizEdges_succ 2, Fin.sum_univ_three]
  simp [totalHorizEdges_two, catalan_two]

/-- Reversal symmetry transfers `totalHorizEdges n` identically to
`avoidsFinset n PatternPerm.perm312`. -/
theorem sum_avoidsFinset_perm312_horizEdges (n : ℕ) :
    ∑ π ∈ avoidsFinset n PatternPerm.perm312, horizEdges π = totalHorizEdges n := by
  rw [totalHorizEdges_def, avoidsFinset_def, avoidsFinset_def]
  exact sum_avoidsPattern_perm312_horizEdges n

end ClosedForm

end Papers.arxiv_2601_18173

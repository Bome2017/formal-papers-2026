module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_28808.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Directed Cyclic Differences and Difference Inventories

Successive directed cyclic differences $\delta_j = [\pi_{j+1} - \pi_j]_n$, directed cyclic
difference profiles $M_\pi$, the cyclic ascent transition and inventory identities, the directed
cyclic difference inventory $D_n(\mathbf{m})$, support size $R_n$, and the multivariate inventory
polynomial $\Gamma_n$.

## Main declarations

- `Papers.arxiv_2609_28808.cyclicDiff`, `Papers.arxiv_2609_28808.cyclicDiff_eq_ite`,
  `Papers.arxiv_2609_28808.one_le_cyclicDiff`, `Papers.arxiv_2609_28808.cyclicDiff_le_pred`,
  `Papers.arxiv_2609_28808.cast_cyclicDiff_zmod`,
  `Papers.arxiv_2609_28808.injOn_col_ascent_cyclicLatinSquare`,
  `Papers.arxiv_2609_28808.filter_col_ascent_cyclicLatinSquare`,
  `Papers.arxiv_2609_28808.card_filter_col_ascent_cyclicLatinSquare`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_add_sum_cyclicDiff`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_eq_sub_sum_cyclicDiff`.
- `Papers.arxiv_2609_28808.cyclicDiffProfile`,
  `Papers.arxiv_2609_28808.cyclicDiffProfile_lt`,
  `Papers.arxiv_2609_28808.sum_cyclicDiffProfile`,
  `Papers.arxiv_2609_28808.sum_mul_cyclicDiffProfile`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_add_inventory`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_eq_inventory`.
- `Papers.arxiv_2609_28808.directedInventory`,
  `Papers.arxiv_2609_28808.directedInventory_eq_zero_of_sum_ne`,
  `Papers.arxiv_2609_28808.directedInventorySupport`,
  `Papers.arxiv_2609_28808.directedInventorySupportSize`,
  `Papers.arxiv_2609_28808.mem_directedInventorySupport_iff`,
  `Papers.arxiv_2609_28808.sum_directedInventory_support`,
  `Papers.arxiv_2609_28808.directedInventoryPoly`,
  `Papers.arxiv_2609_28808.coeff_directedInventoryPoly`,
  `Papers.arxiv_2609_28808.directedInventoryPoly_eq_sum_support`,
  `Papers.arxiv_2609_28808.directedInventoryPoly_eq_sum_monomial`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_sum_directedInventory`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_natCast_eq_sum_directedInventory`.

## Source correspondence

`CLEN.tex`, Section 2 (lines 138–171, working on `0`-indexed
`Fin n` and `Fin (n - 1)` for `1`-indexed $\{1, \dots, n\}$ and $\{1, \dots, n - 1\}$ in the
paper) and Section 4 (`R_n`, line 398):
- `[LEN, Prop. 4.5]`, and
  `\label{eq:cyclic-ascent-inventory}` (lines 138–153): `cyclicDiff`, `one_le_cyclicDiff`,
  `cyclicDiff_le_pred`, `cast_cyclicDiff_zmod`, `filter_col_ascent_cyclicLatinSquare`,
  `card_filter_col_ascent_cyclicLatinSquare`,
  `totalAscent_cyclicLatinSquare_add_sum_cyclicDiff`,
  `totalAscent_cyclicLatinSquare_eq_sub_sum_cyclicDiff`, `cyclicDiffProfile`,
  `sum_cyclicDiffProfile`, `sum_mul_cyclicDiffProfile`,
  `totalAscent_cyclicLatinSquare_eq_inventory`.
- Definition 2.2 and Eq. `(4)` (lines 155–171; support size $R_n$ at line 398):
  `directedInventory`, `directedInventory_eq_zero_of_sum_ne`, `directedInventorySupport`,
  `directedInventorySupportSize`, `mem_directedInventorySupport_iff`, `directedInventoryPoly`,
  `coeff_directedInventoryPoly`, `directedInventoryPoly_eq_sum_support`,
  `directedInventoryPoly_eq_sum_monomial`, `cyclicTotalAscentCount_eq_sum_directedInventory`,
  `cyclicTotalAscentCount_natCast_eq_sum_directedInventory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare

/-! ### Successive directed cyclic differences and transition identity -/

section CyclicDifferences

private lemma add_mod_eq_ite {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The `j`-th successive directed cyclic difference $\delta_j = [\pi_{j+1} - \pi_j]_n$ of a
permutation `π : Equiv.Perm (Fin n)`, taking values in `{1, ..., n - 1}`. -/
@[expose] def cyclicDiff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) : ℕ :=
  ((π ⟨j.val + 1, by omega⟩).val + n - (π ⟨j.val, by omega⟩).val) % n

/-- Definitional unfolding of `cyclicDiff`. -/
lemma cyclicDiff_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    cyclicDiff π j = ((π ⟨j.val + 1, by omega⟩).val + n - (π ⟨j.val, by omega⟩).val) % n := rfl

/-- Explicit piecewise formula for `cyclicDiff π j` according to whether `j` is an ordinary ascent
or descent of `π`. -/
theorem cyclicDiff_eq_ite {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    cyclicDiff π j =
      if π ⟨j.val, by omega⟩ < π ⟨j.val + 1, by omega⟩ then
        (π ⟨j.val + 1, by omega⟩).val - (π ⟨j.val, by omega⟩).val
      else
        (π ⟨j.val + 1, by omega⟩).val + n - (π ⟨j.val, by omega⟩).val := by
  rw [cyclicDiff_def]
  let i₀ : Fin n := ⟨j.val, by omega⟩
  let i₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hi₀ : (π i₀).val < n := (π i₀).isLt
  have hi₁ : (π i₁).val < n := (π i₁).isLt
  have hne : (π i₀).val ≠ (π i₁).val := fun heq ↦ by
    have hval := congrArg Fin.val (π.injective (Fin.ext heq)); dsimp [i₀, i₁] at hval; omega
  change ((π i₁).val + n - (π i₀).val) % n =
    if π i₀ < π i₁ then (π i₁).val - (π i₀).val else (π i₁).val + n - (π i₀).val
  split_ifs with hlt
  · have hlt' : (π i₀).val < (π i₁).val := Fin.lt_def.mp hlt
    rw [show (π i₁).val + n - (π i₀).val = ((π i₁).val - (π i₀).val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Fin.lt_def] at hlt
    exact Nat.mod_eq_of_lt (by omega)

/-- Every successive directed cyclic difference of a permutation is at least `1`. -/
theorem one_le_cyclicDiff {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    1 ≤ cyclicDiff π j := by
  rw [cyclicDiff_eq_ite]
  have hi₀ : (π ⟨j.val, by omega⟩).val < n := (π ⟨j.val, by omega⟩).isLt
  split_ifs with hlt
  · have hlt' := Fin.lt_def.mp hlt; omega
  · omega

/-- Every successive directed cyclic difference of a permutation on `Fin n` is at most `n - 1`. -/
theorem cyclicDiff_le_pred {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    cyclicDiff π j ≤ n - 1 := by
  rw [cyclicDiff_eq_ite]
  have hi₁ : (π ⟨j.val + 1, by omega⟩).val < n := (π ⟨j.val + 1, by omega⟩).isLt
  split_ifs with hlt
  · omega
  · have hne : (π ⟨j.val, by omega⟩).val ≠ (π ⟨j.val + 1, by omega⟩).val := fun heq ↦ by
      have hval := congrArg Fin.val (π.injective (Fin.ext heq)); dsimp at hval; omega
    rw [Fin.lt_def] at hlt; omega

/-- In `ZMod n`, `cyclicDiff π j` represents the modular difference `π(j + 1) - π(j)`. -/
theorem cast_cyclicDiff_zmod {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    ((cyclicDiff π j : ℕ) : ZMod n) =
      ((π ⟨j.val + 1, by omega⟩).val : ZMod n) - ((π ⟨j.val, by omega⟩).val : ZMod n) := by
  rw [cyclicDiff_eq_ite]
  have hi₀ : (π ⟨j.val, by omega⟩).val < n := (π ⟨j.val, by omega⟩).isLt
  split_ifs with hlt
  · have hle : (π ⟨j.val, by omega⟩).val ≤ (π ⟨j.val + 1, by omega⟩).val :=
      le_of_lt (Fin.lt_def.mp hlt)
    rw [Nat.cast_sub hle]
  · have hle : (π ⟨j.val, by omega⟩).val ≤ (π ⟨j.val + 1, by omega⟩).val + n := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, CharP.cast_eq_zero (ZMod n) n, add_zero]

/-- Injectivity of the modular column parameterization `r ↦ (n - π(j) + r) mod n` on
`Finset.range (n - cyclicDiff π j)`. -/
theorem injOn_col_ascent_cyclicLatinSquare {n : ℕ} (π : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    Set.InjOn
      (fun r : ℕ ↦
        (⟨(n - (π ⟨j.val, by omega⟩).val + r) % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt (π ⟨j.val, by omega⟩).isLt)⟩ : Fin n))
      (Finset.range (n - cyclicDiff π j)) := by
  intro r₁ hr₁ r₂ hr₂ hEq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have ha : (π ⟨j.val, by omega⟩).val < n := (π ⟨j.val, by omega⟩).isLt
  have hr₁' : r₁ < n := by omega
  have hr₂' : r₂ < n := by omega
  have hval : (n - (π ⟨j.val, by omega⟩).val + r₁) % n =
      (n - (π ⟨j.val, by omega⟩).val + r₂) % n := congrArg Fin.val hEq
  have hinv : ∀ r < n,
      ((π ⟨j.val, by omega⟩).val + ((n - (π ⟨j.val, by omega⟩).val + r) % n)) % n = r :=
    fun r hr ↦ by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show (π ⟨j.val, by omega⟩).val + (n - (π ⟨j.val, by omega⟩).val + r) = r + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [← hinv r₁ hr₁', hval, hinv r₂ hr₂']

/-- Exact set of columns exhibiting an ascent between rows `j` and `j + 1` of `cyclicLatinSquare π`:
those of the form `(n - π(j) + r) mod n` for `0 ≤ r < n - cyclicDiff π j`. -/
theorem filter_col_ascent_cyclicLatinSquare {n : ℕ} (π : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    (Finset.univ.filter fun c : Fin n ↦
        cyclicLatinSquare π ⟨j.val, by omega⟩ c <
          cyclicLatinSquare π ⟨j.val + 1, by omega⟩ c) =
      (Finset.range (n - cyclicDiff π j)).image fun r ↦
        ⟨(n - (π ⟨j.val, by omega⟩).val + r) % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt (π ⟨j.val, by omega⟩).isLt)⟩ := by
  let a := (π ⟨j.val, by omega⟩).val
  let b := (π ⟨j.val + 1, by omega⟩).val
  let δ := cyclicDiff π j
  have ha : a < n := (π ⟨j.val, by omega⟩).isLt
  have hb : b < n := (π ⟨j.val + 1, by omega⟩).isLt
  have hδ₁ : 1 ≤ δ := one_le_cyclicDiff π j
  have hδ₂ : δ ≤ n - 1 := cyclicDiff_le_pred π j
  have hstep : ∀ c : Fin n, (b + c.val) % n = (((a + c.val) % n) + δ) % n := fun c ↦ by
    rw [Nat.mod_add_mod]
    have hδeq := cyclicDiff_eq_ite π j
    change δ = if π ⟨j.val, by omega⟩ < π ⟨j.val + 1, by omega⟩ then b - a else b + n - a at hδeq
    split_ifs at hδeq with hlt
    · have hlt' : a < b := Fin.lt_def.mp hlt
      rw [show a + c.val + δ = b + c.val by omega]
    · rw [show a + c.val + δ = (b + c.val) + n by omega, Nat.add_mod_right]
  ext c
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ c), Fin.lt_def,
    cyclicLatinSquare_apply_val, cyclicLatinSquare_apply_val, Finset.mem_image]
  change (a + c.val) % n < (b + c.val) % n ↔
    ∃ r ∈ Finset.range (n - δ),
      (⟨(n - a + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩ : Fin n) = c
  rw [hstep c]
  set r₀ := (a + c.val) % n
  have hr₀ : r₀ < n := Nat.mod_lt _ (Nat.zero_lt_of_lt ha)
  rw [add_mod_eq_ite hr₀ (by omega : δ < n)]
  constructor
  · intro hlt
    refine ⟨r₀, Finset.mem_range.mpr (by split_ifs at hlt <;> omega), Fin.ext ?_⟩
    dsimp [r₀]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show n - a + (a + c.val) = c.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    have hr₀eq : r₀ = r := by
      dsimp [r₀]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + (n - a + r) = r + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r < n)]
    rw [hr₀eq]; split_ifs <;> omega

/-- Between rows `j` and `j + 1` of `cyclicLatinSquare π`, exactly `n - cyclicDiff π j` columns
exhibit an ascent. -/
theorem card_filter_col_ascent_cyclicLatinSquare {n : ℕ} (π : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    (Finset.univ.filter fun c : Fin n ↦
        cyclicLatinSquare π ⟨j.val, by omega⟩ c <
          cyclicLatinSquare π ⟨j.val + 1, by omega⟩ c).card =
      n - cyclicDiff π j := by
  rw [filter_col_ascent_cyclicLatinSquare,
    Finset.card_image_of_injOn (injOn_col_ascent_cyclicLatinSquare π j), Finset.card_range]

/-- Additive cyclic transition identity
$\Sigma(L_\pi) + \sum_{j=1}^{n-1} \delta_j = n(n - 1)$. -/
theorem totalAscent_cyclicLatinSquare_add_sum_cyclicDiff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare π) + ∑ j : Fin (n - 1), cyclicDiff π j = n * (n - 1) := by
  rw [totalAscent_eq_sum_row_pairs]
  simp_rw [card_filter_col_ascent_cyclicLatinSquare]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin (n - 1), n - cyclicDiff π j + cyclicDiff π j = n := fun j ↦ by
    have hle := cyclicDiff_le_pred π j; omega
  simp_rw [hterm]
  simp [mul_comm]

/-- Subtractive cyclic transition identity
$\Sigma(L_\pi) = n(n - 1) - \sum_{j=1}^{n-1} \delta_j$. -/
theorem totalAscent_cyclicLatinSquare_eq_sub_sum_cyclicDiff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare π) = n * (n - 1) - ∑ j : Fin (n - 1), cyclicDiff π j := by
  have h := totalAscent_cyclicLatinSquare_add_sum_cyclicDiff π
  omega

end CyclicDifferences

/-! ### Difference profiles and directed cyclic difference inventories -/

section DirectedInventory

/-- The directed cyclic difference profile $M_\pi(d + 1)$ of `π : Equiv.Perm (Fin n)`, counting
transitions `j : Fin (n - 1)` with `cyclicDiff π j = d.val + 1`. -/
@[expose] def cyclicDiffProfile {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin (n - 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = d.val + 1).card

/-- Definitional unfolding of `cyclicDiffProfile`. -/
lemma cyclicDiffProfile_def {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin (n - 1)) :
    cyclicDiffProfile π d =
      (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = d.val + 1).card := by rfl

/-- Each entry of `cyclicDiffProfile π` is strictly less than `n` (`≤ n - 1`). -/
theorem cyclicDiffProfile_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin (n - 1)) :
    cyclicDiffProfile π d < n := by
  have hd : d.val < n - 1 := d.isLt
  have hle : cyclicDiffProfile π d ≤ n - 1 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n - 1))
  omega

/-- The directed cyclic difference profile of any permutation `π : Equiv.Perm (Fin n)` sums to
`n - 1`. -/
theorem sum_cyclicDiffProfile {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ d : Fin (n - 1), cyclicDiffProfile π d = n - 1 := by
  simp_rw [cyclicDiffProfile_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (n - 1),
      (∑ d : Fin (n - 1), if cyclicDiff π j = d.val + 1 then 1 else 0) = 1 := fun j ↦ by
    have h1 := one_le_cyclicDiff π j
    have h2 := cyclicDiff_le_pred π j
    let d₀ : Fin (n - 1) := ⟨cyclicDiff π j - 1, by omega⟩
    have hiff : ∀ d : Fin (n - 1), cyclicDiff π j = d.val + 1 ↔ d = d₀ := fun d ↦ by
      rw [Fin.ext_iff]; dsimp [d₀]; omega
    simp_rw [hiff]
    simp
  simp [hinner]

/-- Weighted sum identity $\sum_{\delta=1}^{n-1} \delta M_\pi(\delta) = \sum_{j=1}^{n-1} \delta_j$
relating the difference profile to the sum of successive cyclic differences. -/
theorem sum_mul_cyclicDiffProfile {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ d : Fin (n - 1), (d.val + 1) * cyclicDiffProfile π d =
      ∑ j : Fin (n - 1), cyclicDiff π j := by
  simp_rw [cyclicDiffProfile_def, Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := one_le_cyclicDiff π j
  have h2 := cyclicDiff_le_pred π j
  let d₀ : Fin (n - 1) := ⟨cyclicDiff π j - 1, by omega⟩
  have hterm : ∀ d : Fin (n - 1),
      (d.val + 1) * (if cyclicDiff π j = d.val + 1 then 1 else 0) =
        if d = d₀ then cyclicDiff π j else 0 := fun d ↦ by
    by_cases hd : d = d₀
    · rw [hd, ite_eq_left rfl, ite_eq_left (by dsimp [d₀]; omega), mul_one]
      dsimp [d₀]; omega
    · have hne : cyclicDiff π j ≠ d.val + 1 := fun heq ↦ hd (by ext; dsimp [d₀]; omega)
      rw [ite_eq_right hne, ite_eq_right hd, mul_zero]
  simp_rw [hterm]
  simp

/-- Additive inventory formula
$\Sigma(L_\pi) + \sum_{\delta=1}^{n-1} \delta M_\pi(\delta) = n(n - 1)$. -/
theorem totalAscent_cyclicLatinSquare_add_inventory {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare π) +
      ∑ d : Fin (n - 1), (d.val + 1) * cyclicDiffProfile π d = n * (n - 1) := by
  rw [sum_mul_cyclicDiffProfile, totalAscent_cyclicLatinSquare_add_sum_cyclicDiff]

/-- Inventory form of the cyclic total-ascent identity:
$\Sigma(L_\pi) = n(n - 1) - \sum_{\delta=1}^{n-1} \delta M_\pi(\delta)$. -/
theorem totalAscent_cyclicLatinSquare_eq_inventory {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare π) =
      n * (n - 1) - ∑ d : Fin (n - 1), (d.val + 1) * cyclicDiffProfile π d := by
  rw [totalAscent_cyclicLatinSquare_eq_sub_sum_cyclicDiff, sum_mul_cyclicDiffProfile]

/-- The directed cyclic difference inventory $D_n(\mathbf{m})$ counting permutations
`π : Equiv.Perm (Fin n)` with `cyclicDiffProfile π = m`. -/
@[expose] def directedInventory (n : ℕ) (m : Fin (n - 1) → ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ cyclicDiffProfile π = m).card

/-- Definitional unfolding of `directedInventory`. -/
lemma directedInventory_def (n : ℕ) (m : Fin (n - 1) → ℕ) :
    directedInventory n m =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ cyclicDiffProfile π = m).card := by rfl

/-- Any multiplicity vector `m : Fin (n - 1) → ℕ` whose entries do not sum to `n - 1` has empty
inventory fiber (`directedInventory n m = 0`). -/
theorem directedInventory_eq_zero_of_sum_ne {n : ℕ} {m : Fin (n - 1) → ℕ}
    (h : ∑ d, m d ≠ n - 1) : directedInventory n m = 0 := by
  rw [directedInventory_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hprof
  exact h (hprof ▸ sum_cyclicDiffProfile π)

/-- Support finset $\mathrm{supp}(D_n)$ of realizable directed cyclic difference profiles of order
`n`. -/
@[expose] def directedInventorySupport (n : ℕ) : Finset (Fin (n - 1) → ℕ) :=
  Finset.univ.image (cyclicDiffProfile (n := n))

/-- Definitional unfolding of `directedInventorySupport`. -/
lemma directedInventorySupport_def (n : ℕ) :
    directedInventorySupport n = Finset.univ.image (cyclicDiffProfile (n := n)) := by rfl

/-- Directed inventory support size $R_n = |\mathrm{supp}(D_n)|$. -/
@[expose] def directedInventorySupportSize (n : ℕ) : ℕ :=
  (directedInventorySupport n).card

/-- Definitional unfolding of `directedInventorySupportSize`. -/
lemma directedInventorySupportSize_def (n : ℕ) :
    directedInventorySupportSize n = (directedInventorySupport n).card := by rfl

/-- A profile `m` belongs to `directedInventorySupport n` if and only if
`0 < directedInventory n m`. -/
@[simp, grind =]
theorem mem_directedInventorySupport_iff {n : ℕ} {m : Fin (n - 1) → ℕ} :
    m ∈ directedInventorySupport n ↔ 0 < directedInventory n m := by
  rw [directedInventorySupport_def, directedInventory_def, Finset.card_pos, Finset.Nonempty]
  simp

/-- Summing `directedInventory n m` over `m ∈ directedInventorySupport n` recovers `n!`. -/
theorem sum_directedInventory_support (n : ℕ) :
    ∑ m ∈ directedInventorySupport n, directedInventory n m = n.factorial := by
  rw [directedInventorySupport_def]
  simp_rw [directedInventory_def]
  rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun π h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
  have hunion :
      (Finset.univ.image (cyclicDiffProfile (n := n))).biUnion
        (fun m ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ cyclicDiffProfile π = m) =
      Finset.univ := by
    ext π
    simp
  rw [hunion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Multivariate directed inventory generating polynomial
$\Gamma_n(y_1, \dots, y_{n-1}) =
  \sum_{\pi \in S_n} \prod_{\delta=1}^{n-1} y_\delta^{M_\pi(\delta)}$. -/
noncomputable def directedInventoryPoly (n : ℕ) : MvPolynomial (Fin (n - 1)) ℤ :=
  ∑ π : Equiv.Perm (Fin n), ∏ d : Fin (n - 1), MvPolynomial.X d ^ cyclicDiffProfile π d

/-- Definitional unfolding of `directedInventoryPoly`. -/
lemma directedInventoryPoly_def (n : ℕ) :
    directedInventoryPoly n =
      ∑ π : Equiv.Perm (Fin n),
        ∏ d : Fin (n - 1), MvPolynomial.X d ^ cyclicDiffProfile π d := by
  rfl

/-- Coefficient of `y^m` in `directedInventoryPoly n` equals `directedInventory n m`. -/
@[simp]
theorem coeff_directedInventoryPoly (n : ℕ) (m : Fin (n - 1) →₀ ℕ) :
    (directedInventoryPoly n).coeff m = (directedInventory n m : ℤ) := by
  rw [directedInventoryPoly_def, directedInventory_def, MvPolynomial.coeff_sum]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (∏ d : Fin (n - 1),
          (MvPolynomial.X d : MvPolynomial (Fin (n - 1)) ℤ) ^
            cyclicDiffProfile π d).coeff m =
        if cyclicDiffProfile π = (m : Fin (n - 1) → ℕ) then 1 else 0 := by
    intro π
    rw [MvPolynomial.coeff_prod_X_pow]
    congr 1
    simp [Finsupp.ext_iff, funext_iff, eq_comm]
  simp_rw [hterm]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> rfl

/-- Expansion of `directedInventoryPoly n` over its support `directedInventorySupport n` weighted
by `directedInventory n m`. -/
theorem directedInventoryPoly_eq_sum_support (n : ℕ) :
    directedInventoryPoly n =
      ∑ m ∈ directedInventorySupport n,
        (directedInventory n m : MvPolynomial (Fin (n - 1)) ℤ) *
          ∏ d : Fin (n - 1), MvPolynomial.X d ^ m d := by
  ext k
  rw [coeff_directedInventoryPoly, MvPolynomial.coeff_sum]
  have hterm : ∀ m : Fin (n - 1) → ℕ,
      (((directedInventory n m : MvPolynomial (Fin (n - 1)) ℤ) *
          ∏ d : Fin (n - 1), MvPolynomial.X d ^ m d).coeff k) =
        if m = (k : Fin (n - 1) → ℕ) then (directedInventory n m : ℤ) else 0 := by
    intro m
    change (MvPolynomial.C (directedInventory n m : ℤ) *
        ∏ d : Fin (n - 1), MvPolynomial.X d ^ m d).coeff k = _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
    have heq : (k = Finsupp.indicator Finset.univ (fun d _ ↦ m d)) ↔
        (m = (k : Fin (n - 1) → ℕ)) := by
      simp [Finsupp.ext_iff, funext_iff, eq_comm]
    rw [if_congr heq rfl rfl, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [mem_directedInventorySupport_iff, not_lt, Nat.le_zero] at hk
    simp [hk]

/-- Monomial expansion of `directedInventoryPoly n` over all weak compositions of `n - 1` into
`n - 1` nonnegative parts. -/
theorem directedInventoryPoly_eq_sum_monomial (n : ℕ) :
    directedInventoryPoly n =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range n).filter
          (fun m ↦ ∑ d, m d = n - 1),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (directedInventory n m : ℤ) := by
  ext k
  rw [coeff_directedInventoryPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  let S := (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range n).filter
    (fun m ↦ ∑ d, m d = n - 1)
  have hrew :
      (∑ x ∈ S, if Finsupp.equivFunOnFinite.symm x = k then (directedInventory n x : ℤ) else 0) =
        ∑ x ∈ S, if x = (k : Fin (n - 1) → ℕ) then (directedInventory n x : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (Finsupp.equivFunOnFinite.symm x = k) ↔ (x = (k : Fin (n - 1) → ℕ)) :=
      ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by ext d; exact congrFun h d⟩
    simp [heq]
  rw [hrew, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hzero : directedInventory n k = 0 := by
      rw [directedInventory_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _ hπ
      apply hk
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun d ↦ ?_, ?_⟩
      · rw [← hπ, Finset.mem_range]
        exact cyclicDiffProfile_lt π d
      · rw [← hπ]
        exact sum_cyclicDiffProfile π
    simp [hzero]

private lemma mul_cast_pred_eq (n : ℕ) :
    (n : ℤ) * ↑(n - 1) = (n : ℤ) * ((n : ℤ) - 1) := by
  rcases n with _ | k <;> simp

private lemma cast_totalAscent_cyclicLatinSquare_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (totalAscent (cyclicLatinSquare π) : ℤ) =
      (n * (n - 1) : ℤ) -
        ∑ d : Fin (n - 1), ((d.val + 1) * cyclicDiffProfile π d : ℤ) := by
  have hadd := congrArg (Nat.cast (R := ℤ)) (totalAscent_cyclicLatinSquare_add_inventory π)
  push_cast at hadd
  have hmul := mul_cast_pred_eq n
  linarith

/-- Decomposition of the cyclic total-ascent count `cyclicTotalAscentCount n m` (`m : ℤ`) as the
sum of `directedInventory n μ` over weak compositions `μ` of `n - 1` with weighted sum
`n(n - 1) - m`. -/
theorem cyclicTotalAscentCount_eq_sum_directedInventory (n : ℕ) (m : ℤ) :
    cyclicTotalAscentCount n m =
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range n).filter
          (fun μ ↦ ∑ d, μ d = n - 1 ∧
            (n * (n - 1) : ℤ) - ∑ d : Fin (n - 1), ((d.val + 1) * μ d : ℤ) = m),
        directedInventory n μ := by
  rw [cyclicTotalAscentCount_def]
  simp_rw [directedInventory_def]
  rw [← Finset.card_biUnion (fun μ₁ _ μ₂ _ hne ↦ Finset.disjoint_left.mpr fun π h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hm
    exact ⟨cyclicDiffProfile π, ⟨Fintype.mem_piFinset.mpr fun d ↦
      Finset.mem_range.mpr (cyclicDiffProfile_lt π d), sum_cyclicDiffProfile π, by
      rw [← cast_totalAscent_cyclicLatinSquare_eq π, hm]⟩, rfl⟩
  · rintro ⟨μ, ⟨_, _, hμ⟩, rfl⟩
    rw [cast_totalAscent_cyclicLatinSquare_eq π, hμ]

/-- Natural-number specialization of `cyclicTotalAscentCount_eq_sum_directedInventory` expressing
`cyclicTotalAscentCount n m` (`m : ℕ`) over weak compositions `μ` of `n - 1` satisfying
`∑ d, (d + 1) * μ d + m = n * (n - 1)`. -/
theorem cyclicTotalAscentCount_natCast_eq_sum_directedInventory (n m : ℕ) :
    cyclicTotalAscentCount n m =
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.range n).filter
          (fun μ ↦ ∑ d, μ d = n - 1 ∧
            ∑ d : Fin (n - 1), (d.val + 1) * μ d + m = n * (n - 1)),
        directedInventory n μ := by
  rw [cyclicTotalAscentCount_eq_sum_directedInventory]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext μ
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right' (and_congr_right' ?_)
  have hmul := mul_cast_pred_eq n
  constructor
  · intro h
    have h' : ((∑ d : Fin (n - 1), (d.val + 1) * μ d + m : ℕ) : ℤ) =
        ((n * (n - 1) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_inj.mp h'
  · intro h
    have h' := congrArg (Nat.cast (R := ℤ)) h
    push_cast at h'
    linarith

end DirectedInventory

end Papers.arxiv_2609_28808

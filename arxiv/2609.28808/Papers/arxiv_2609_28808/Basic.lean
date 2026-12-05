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

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.Perm

/-!
# Cyclic Latin-Eulerian Family and Column-Ascent Polynomials

Foundational definitions, finite enumeration instances, general Latin-square total-ascent bounds,
and generating polynomials for row-reordered cyclic Latin squares on `Fin n`.

## Main declarations

- **Finite enumeration and general Latin-square ascent statistics**:
  `Papers.arxiv_2609_28808.instDecidableEqLatinSquare`,
  `Papers.arxiv_2609_28808.instFintypeLatinSquare`,
  `Papers.arxiv_2609_28808.colAscentCount`,
  `Papers.arxiv_2609_28808.colAscentCount_eq_card_filter`,
  `Papers.arxiv_2609_28808.colAscentCount_le_pred`,
  `Papers.arxiv_2609_28808.totalAscent`,
  `Papers.arxiv_2609_28808.totalAscent_eq_sum_row_pairs`,
  `Papers.arxiv_2609_28808.latinEulerian`,
  `Papers.arxiv_2609_28808.latinTotalAscentCount`,
  `Papers.arxiv_2609_28808.sum_latinTotalAscentCount`,
  `Papers.arxiv_2609_28808.pred_le_totalAscent`,
  `Papers.arxiv_2609_28808.totalAscent_le_sq_pred`.
- **Row-reordered cyclic Latin squares and cyclic Latin-Eulerian statistics**:
  `Papers.arxiv_2609_28808.cyclicLatinSquare`,
  `Papers.arxiv_2609_28808.cyclicLatinSquare_apply`,
  `Papers.arxiv_2609_28808.cyclicLatinSquare_apply_val`,
  `Papers.arxiv_2609_28808.cyclicLatinSquare_one`,
  `Papers.arxiv_2609_28808.cyclicLatinSquare_injective`,
  `Papers.arxiv_2609_28808.cyclicLatinFamily`,
  `Papers.arxiv_2609_28808.mem_cyclicLatinFamily_iff`,
  `Papers.arxiv_2609_28808.card_cyclicLatinFamily`,
  `Papers.arxiv_2609_28808.cyclicLatinEulerian`,
  `Papers.arxiv_2609_28808.cyclicLatinEulerian_le_latinEulerian`,
  `Papers.arxiv_2609_28808.cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.coeff_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.cyclicColAscentPoly_eq_sum_monomial`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentPoly`,
  `Papers.arxiv_2609_28808.aeval_X_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount`,
  `Papers.arxiv_2609_28808.coeff_cyclicTotalAscentPoly`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_zero_of_neg`,
  `Papers.arxiv_2609_28808.sum_cyclicTotalAscentCount`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_le_latinTotalAscentCount`.

## Source correspondence

`CLEN.tex`, Section 1 (Eq. `(1)`) and Section 2 (lines 117–137,
working on `0`-indexed `Fin n` for `1`-indexed $\{1, \dots, n\}$ in the paper):
- Eq. `(1)` and general Latin-square total-ascent bounds (`[LEN, Thm. 4.4]`):
  `instDecidableEqLatinSquare`, `instFintypeLatinSquare`, `colAscentCount`, `totalAscent`,
  `latinEulerian`, `latinTotalAscentCount`, `sum_latinTotalAscentCount`, `pred_le_totalAscent`,
  `totalAscent_le_sq_pred`.
- Section 2, Definition 2.1 and cyclic generating polynomials (lines 118–137):
  `cyclicLatinSquare`, `cyclicLatinSquare_injective`, `cyclicLatinFamily`,
  `card_cyclicLatinFamily`, `cyclicLatinEulerian`, `cyclicLatinEulerian_le_latinEulerian`,
  `cyclicColAscentPoly`, `cyclicColAscentPoly_eq_sum_monomial`, `cyclicTotalAscentPoly`,
  `aeval_X_cyclicColAscentPoly`, `cyclicTotalAscentCount`, `coeff_cyclicTotalAscentPoly`,
  `sum_cyclicTotalAscentCount`, `cyclicTotalAscentCount_le_latinTotalAscentCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare

/-! ### Finite enumeration and general Latin-square column ascents -/

section FiniteInstances

/-- Scoped decidable equality on bundled Latin squares over a finite carrier with decidable
equality. -/
scoped instance instDecidableEqLatinSquare {α : Type*} [Fintype α] [DecidableEq α] :
    DecidableEq (LatinSquare α) :=
  fun L₁ L₂ ↦ decidable_of_iff (∀ i j : α, L₁ i j = L₂ i j) LatinSquare.ext_iff.symm

/-- Scoped finite enumeration of bundled Latin squares on a finite carrier `α`, obtained from the
equivalence with square Latin rectangles `{f : α → α → α // IsLatinRectangle f}`. -/
scoped instance instFintypeLatinSquare {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype (LatinSquare α) :=
  let _ : DecidablePred (IsLatinRectangle (ι := α) (α := α) (β := α)) := fun f ↦
    decidable_of_iff
      ((∀ i, Function.Injective (f i)) ∧ ∀ a, Function.Injective (fun i ↦ f i a))
      isLatinRectangle_iff.symm
  Fintype.ofEquiv {f : α → α → α // IsLatinRectangle f}
    { toFun := fun ⟨_, hf⟩ ↦ LatinSquare.ofIsLatinRectangle hf
      invFun := fun L ↦ ⟨L.toFun, L.isLatinRectangle⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

end FiniteInstances

section GeneralAscents

/-- The number of ascents $k_c(L)$ in column `c` of a Latin square `L` on `Fin n`, defined as the
ascent count of the column permutation `L.colEquiv c`. -/
noncomputable def colAscentCount {n : ℕ} (L : LatinSquare (Fin n)) (c : Fin n) : ℕ :=
  (L.colEquiv c).ascentCount

/-- Definitional unfolding of `colAscentCount`. -/
lemma colAscentCount_def {n : ℕ} (L : LatinSquare (Fin n)) (c : Fin n) :
    colAscentCount L c = (L.colEquiv c).ascentCount := by rfl

/-- Filter characterization of `colAscentCount L c` over adjacent row indices `j : Fin (n - 1)`. -/
theorem colAscentCount_eq_card_filter {n : ℕ} (L : LatinSquare (Fin n)) (c : Fin n) :
    colAscentCount L c =
      (Finset.univ.filter fun j : Fin (n - 1) ↦
        L ⟨j.val, by omega⟩ c < L ⟨j.val + 1, by omega⟩ c).card := by
  rcases n with _ | m
  · exact Fin.elim0 c
  · rw [colAscentCount_def, Equiv.Perm.ascentCount_succ_eq_card_filter]
    simp only [colEquiv_apply]
    rfl

/-- Every column of a Latin square on `Fin n` has at most `n - 1` ascents. -/
theorem colAscentCount_le_pred {n : ℕ} (L : LatinSquare (Fin n)) (c : Fin n) :
    colAscentCount L c ≤ n - 1 := by
  rw [colAscentCount_def]
  exact Equiv.Perm.ascentCount_le_pred (L.colEquiv c)

/-- The total-ascent statistic $\Sigma(L) = \sum_{c} k_c(L)$ of a Latin square `L` on `Fin n`,
summing the column ascent counts across all columns. -/
noncomputable def totalAscent {n : ℕ} (L : LatinSquare (Fin n)) : ℕ :=
  ∑ c : Fin n, colAscentCount L c

/-- Definitional unfolding of `totalAscent`. -/
lemma totalAscent_def {n : ℕ} (L : LatinSquare (Fin n)) :
    totalAscent L = ∑ c : Fin n, colAscentCount L c := by rfl

/-- Row-pair interchange for `totalAscent L`: summing column ascents across columns equals summing,
over adjacent row pairs `(j, j + 1)`, the number of columns exhibiting an ascent between those two
rows. -/
theorem totalAscent_eq_sum_row_pairs {n : ℕ} (L : LatinSquare (Fin n)) :
    totalAscent L =
      ∑ j : Fin (n - 1),
        (Finset.univ.filter fun c : Fin n ↦
          L ⟨j.val, by omega⟩ c < L ⟨j.val + 1, by omega⟩ c).card := by
  simp_rw [totalAscent_def, colAscentCount_eq_card_filter, Finset.card_filter]
  exact Finset.sum_comm

/-- The multivariate Latin-Eulerian number counting Latin squares `L` on `Fin n` whose column
ascent counts match a prescribed tuple `k : Fin n → ℕ`. -/
noncomputable def latinEulerian (n : ℕ) (k : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun L : LatinSquare (Fin n) ↦ ∀ c, colAscentCount L c = k c).card

/-- Definitional unfolding of `latinEulerian`. -/
lemma latinEulerian_def (n : ℕ) (k : Fin n → ℕ) :
    latinEulerian n k =
      (Finset.univ.filter fun L : LatinSquare (Fin n) ↦ ∀ c, colAscentCount L c = k c).card := by
  rfl

/-- The univariate Latin total-ascent count $T_n(m)$ counting Latin squares `L` on `Fin n` with
`totalAscent L = m`. -/
noncomputable def latinTotalAscentCount (n : ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun L : LatinSquare (Fin n) ↦ totalAscent L = m).card

/-- Definitional unfolding of `latinTotalAscentCount`. -/
lemma latinTotalAscentCount_def (n : ℕ) (m : ℕ) :
    latinTotalAscentCount n m =
      (Finset.univ.filter fun L : LatinSquare (Fin n) ↦ totalAscent L = m).card := by rfl

private theorem totalAscent_lt_sq_succ {n : ℕ} (L : LatinSquare (Fin n)) :
    totalAscent L < n * n + 1 := by
  have hle : totalAscent L ≤ ∑ _c : Fin n, (n - 1) := by
    rw [totalAscent_def]
    exact Finset.sum_le_sum fun c _ ↦ colAscentCount_le_pred L c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

/-- Summing the total-ascent distribution $T_n(m)$ over `0 ≤ m ≤ n^2` recovers the total number of
Latin squares on `Fin n`. -/
theorem sum_latinTotalAscentCount (n : ℕ) :
    ∑ m ∈ Finset.range (n * n + 1), latinTotalAscentCount n m =
      Fintype.card (LatinSquare (Fin n)) := by
  simp_rw [latinTotalAscentCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ L : LatinSquare (Fin n),
      (∑ m ∈ Finset.range (n * n + 1), if totalAscent L = m then 1 else 0) = 1 := fun L ↦ by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (totalAscent_lt_sq_succ L))]
  simp [hinner]

/-- Sharp general lower bound on the total ascent of any Latin square on `Fin n` (`1 ≤ n`): every
adjacent pair of rows contains at least one column ascent (at the unique column holding `0` in the
upper row), yielding `n - 1 ≤ totalAscent L`. -/
theorem pred_le_totalAscent {n : ℕ} (L : LatinSquare (Fin n)) (hn : 1 ≤ n) :
    n - 1 ≤ totalAscent L := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · exact Nat.zero_le _
  · rw [totalAscent_eq_sum_row_pairs]
    have hrow : ∀ j : Fin (n - 1),
        1 ≤ (Finset.univ.filter fun c : Fin n ↦
          L ⟨j.val, by omega⟩ c < L ⟨j.val + 1, by omega⟩ c).card := fun j ↦ by
      let r₀ : Fin n := ⟨j.val, by omega⟩
      let r₁ : Fin n := ⟨j.val + 1, by omega⟩
      let z₀ : Fin n := ⟨0, by omega⟩
      let c : Fin n := L.ldiv r₀ z₀
      refine Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩⟩
      have hc₀ : L r₀ c = z₀ := L.apply_ldiv r₀ z₀
      have hr : r₀ ≠ r₁ := fun hEq ↦ by
        have hval := congrArg Fin.val hEq; dsimp [r₀, r₁] at hval; omega
      have hne : L r₀ c ≠ L r₁ c := fun hEq ↦ hr (L.col_injective c hEq)
      rw [hc₀] at hne ⊢
      exact Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv.symm))
    exact (by simp : n - 1 ≤ ∑ _j : Fin (n - 1), 1).trans (Finset.sum_le_sum fun j _ ↦ hrow j)

/-- Sharp general upper bound on the total ascent of any Latin square on `Fin n` (`1 ≤ n`): in
every adjacent pair of rows, the unique column holding `n - 1` in the upper row cannot ascend,
leaving at most `n - 1` ascending columns per row transition and `totalAscent L ≤ (n - 1) ^ 2`. -/
theorem totalAscent_le_sq_pred {n : ℕ} (L : LatinSquare (Fin n)) (hn : 1 ≤ n) :
    totalAscent L ≤ (n - 1) ^ 2 := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · simp [totalAscent_eq_sum_row_pairs]
  · rw [totalAscent_eq_sum_row_pairs]
    have hrow : ∀ j : Fin (n - 1),
        (Finset.univ.filter fun c : Fin n ↦
          L ⟨j.val, by omega⟩ c < L ⟨j.val + 1, by omega⟩ c).card ≤ n - 1 := fun j ↦ by
      let r₀ : Fin n := ⟨j.val, by omega⟩
      let r₁ : Fin n := ⟨j.val + 1, by omega⟩
      let zMax : Fin n := ⟨n - 1, by omega⟩
      let d : Fin n := L.ldiv r₀ zMax
      have hsub :
          (Finset.univ.filter fun c : Fin n ↦ L r₀ c < L r₁ c) ⊆ Finset.univ.erase d := by
        intro c hc
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c⟩
        rintro rfl
        have hlt : (zMax : ℕ) < (L r₁ d).val :=
          L.apply_ldiv r₀ zMax ▸ Fin.lt_def.mp (Finset.mem_filter.mp hc).2
        have hbd : (L r₁ d).val < n := (L r₁ d).isLt
        dsimp [zMax] at hlt; omega
      exact (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_erase_of_mem])
    exact (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq (by simp [sq])

end GeneralAscents

/-! ### Row-reordered cyclic Latin squares and cyclic Latin-Eulerian polynomials -/

section CyclicFamily

private lemma add_mod_eq_ite {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The row-reordered cyclic Latin square $L_\pi$ associated to a permutation
`π : Equiv.Perm (Fin n)`, with `(i, c)`-entry `(π(i) + c) mod n`. -/
def cyclicLatinSquare {n : ℕ} (π : Equiv.Perm (Fin n)) : LatinSquare (Fin n) :=
  LatinSquare.ofIsLatinRectangle
    (L := fun i c : Fin n ↦
      ⟨((π i).val + c.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (isLatinRectangle_iff.mpr
      ⟨fun i c₁ c₂ h ↦ by
        have hv : ((π i).val + c₁.val) % n = ((π i).val + c₂.val) % n := congrArg Fin.val h
        rw [add_mod_eq_ite (π i).isLt c₁.isLt, add_mod_eq_ite (π i).isLt c₂.isLt] at hv
        apply Fin.ext
        split_ifs at hv <;> omega,
       fun c i₁ i₂ h ↦ by
        have hv : ((π i₁).val + c.val) % n = ((π i₂).val + c.val) % n := congrArg Fin.val h
        rw [add_mod_eq_ite (π i₁).isLt c.isLt, add_mod_eq_ite (π i₂).isLt c.isLt] at hv
        apply π.injective
        apply Fin.ext
        split_ifs at hv <;> omega⟩)

/-- Entrywise definitional formula for `cyclicLatinSquare`. -/
lemma cyclicLatinSquare_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i c : Fin n) :
    cyclicLatinSquare π i c =
      ⟨((π i).val + c.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

/-- Underlying natural-number value of the `(i, c)`-entry of `cyclicLatinSquare π`. -/
@[simp, grind =]
lemma cyclicLatinSquare_apply_val {n : ℕ} (π : Equiv.Perm (Fin n)) (i c : Fin n) :
    (cyclicLatinSquare π i c).val = ((π i).val + c.val) % n := by rfl

/-- Evaluating `cyclicLatinSquare π` at `(i, c)` yields modular addition `π i + c` in `Fin n`. -/
lemma cyclicLatinSquare_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i c : Fin n) :
    cyclicLatinSquare π i c = π i + c :=
  Fin.ext (Fin.val_add (π i) c).symm

/-- For the identity permutation `1`, `cyclicLatinSquare 1` is the standard cyclic addition table
`LatinSquare.add (Fin n)`. -/
theorem cyclicLatinSquare_one {n : ℕ} [NeZero n] :
    cyclicLatinSquare (1 : Equiv.Perm (Fin n)) = LatinSquare.add (Fin n) := by
  ext i c
  simp [cyclicLatinSquare_apply]

/-- For `1 ≤ n`, the assignment `π ↦ cyclicLatinSquare π` is injective (recovered from column `0`).
-/
theorem cyclicLatinSquare_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (cyclicLatinSquare (n := n)) := by
  intro π₁ π₂ h
  ext i
  have hi := congrArg Fin.val (LatinSquare.ext_iff.mp h i ⟨0, hn⟩)
  simpa [cyclicLatinSquare_apply_val, Nat.mod_eq_of_lt (π₁ i).isLt,
    Nat.mod_eq_of_lt (π₂ i).isLt] using hi

/-- The finite family $\mathcal{C}_n = \{L_\pi : \pi \in S_n\}$ of row-reordered cyclic Latin
squares of order `n`. -/
def cyclicLatinFamily (n : ℕ) : Finset (LatinSquare (Fin n)) :=
  Finset.univ.image cyclicLatinSquare

/-- Definitional unfolding of `cyclicLatinFamily`. -/
lemma cyclicLatinFamily_def (n : ℕ) :
    cyclicLatinFamily n = Finset.univ.image cyclicLatinSquare := by rfl

/-- A Latin square belongs to `cyclicLatinFamily n` if and only if it is `cyclicLatinSquare π` for
some permutation `π : Equiv.Perm (Fin n)`. -/
@[simp, grind =]
lemma mem_cyclicLatinFamily_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    L ∈ cyclicLatinFamily n ↔ ∃ π : Equiv.Perm (Fin n), cyclicLatinSquare π = L := by
  simp [cyclicLatinFamily_def]

/-- For `1 ≤ n`, the cyclic Latin family $\mathcal{C}_n$ has cardinality `n!`. -/
theorem card_cyclicLatinFamily {n : ℕ} (hn : 1 ≤ n) :
    (cyclicLatinFamily n).card = n.factorial := by
  rw [cyclicLatinFamily_def, Finset.card_image_of_injective _ (cyclicLatinSquare_injective hn),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The cyclic Latin-Eulerian number counting permutations `π : Equiv.Perm (Fin n)` whose
associated cyclic Latin square `cyclicLatinSquare π` has column ascent vector `k`. -/
noncomputable def cyclicLatinEulerian (n : ℕ) (k : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
    ∀ c, colAscentCount (cyclicLatinSquare π) c = k c).card

/-- Definitional unfolding of `cyclicLatinEulerian`. -/
lemma cyclicLatinEulerian_def (n : ℕ) (k : Fin n → ℕ) :
    cyclicLatinEulerian n k =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ c, colAscentCount (cyclicLatinSquare π) c = k c).card := by rfl

/-- For `1 ≤ n` and every column-ascent tuple `k`, the cyclic Latin-Eulerian count is bounded above
by the full Latin-Eulerian count on `LatinSquare (Fin n)`. -/
theorem cyclicLatinEulerian_le_latinEulerian {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℕ) :
    cyclicLatinEulerian n k ≤ latinEulerian n k := by
  rw [cyclicLatinEulerian_def, latinEulerian_def,
    ← Finset.card_image_of_injective _ (cyclicLatinSquare_injective hn)]
  refine Finset.card_le_card ?_
  intro L hL
  rcases Finset.mem_image.mp hL with ⟨π, hπ, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩

/-- Multivariate generating polynomial
$F_n^c(x_0, \dots, x_{n-1}) = \sum_{\pi \in S_n} \prod_{c} x_c^{k_c(L_\pi)}$ encoding the joint
column-ascent distribution over `Equiv.Perm (Fin n)`. -/
noncomputable def cyclicColAscentPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ π : Equiv.Perm (Fin n),
    ∏ c : Fin n, MvPolynomial.X c ^ colAscentCount (cyclicLatinSquare π) c

/-- Definitional unfolding of `cyclicColAscentPoly`. -/
lemma cyclicColAscentPoly_def (n : ℕ) :
    cyclicColAscentPoly n =
      ∑ π : Equiv.Perm (Fin n),
        ∏ c : Fin n, MvPolynomial.X c ^ colAscentCount (cyclicLatinSquare π) c := by rfl

/-- Coefficient of the monomial `x^k` in `cyclicColAscentPoly n` equals `cyclicLatinEulerian n k`.
-/
@[simp]
theorem coeff_cyclicColAscentPoly (n : ℕ) (k : Fin n →₀ ℕ) :
    (cyclicColAscentPoly n).coeff k = (cyclicLatinEulerian n k : ℤ) := by
  rw [cyclicColAscentPoly_def, cyclicLatinEulerian_def, MvPolynomial.coeff_sum]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (∏ c : Fin n,
          (MvPolynomial.X c : MvPolynomial (Fin n) ℤ) ^
            colAscentCount (cyclicLatinSquare π) c).coeff k =
        if ∀ c : Fin n, colAscentCount (cyclicLatinSquare π) c = k c then 1 else 0 := by
    intro π
    rw [MvPolynomial.coeff_prod_X_pow]
    congr 1
    simp [Finsupp.ext_iff, eq_comm]
  simp_rw [hterm]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> rfl

/-- Monomial expansion of `cyclicColAscentPoly n` over all tuples `k : Fin n → ℕ` in
`{0, ..., n - 1}^n` weighted by `cyclicLatinEulerian n k`. -/
theorem cyclicColAscentPoly_eq_sum_monomial (n : ℕ) :
    cyclicColAscentPoly n =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range n),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
          (cyclicLatinEulerian n k : ℤ) := by
  ext d
  rw [coeff_cyclicColAscentPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : (d : Fin n → ℕ) ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range n)
  · have hrew :
        (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range n),
            if Finsupp.equivFunOnFinite.symm x = d then (cyclicLatinEulerian n x : ℤ) else 0) =
          ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range n),
            if x = (d : Fin n → ℕ) then (cyclicLatinEulerian n x : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have heq : (Finsupp.equivFunOnFinite.symm x = d) ↔ (x = (d : Fin n → ℕ)) :=
        ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by ext c; exact congrFun h c⟩
      simp [heq]
    rw [hrew, Finset.sum_ite_eq', ite_eq_left hd]
  · rw [Fintype.mem_piFinset] at hd
    push Not at hd
    rcases hd with ⟨c, hc⟩
    rw [Finset.mem_range, not_lt] at hc
    have hzero : cyclicLatinEulerian n d = 0 := by
      rw [cyclicLatinEulerian_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _ hπ
      have hle := colAscentCount_le_pred (cyclicLatinSquare π) c
      have hpos : 0 < n := Nat.zero_lt_of_lt c.isLt
      have hval := hπ c
      omega
    rw [hzero, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h ↦ ?_
    subst h
    exact not_lt.mpr hc (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk c))

/-- Univariate cyclic total-ascent generating polynomial
$\mathcal{T}_n^c(x) = \sum_{\pi \in S_n} x^{\Sigma(L_\pi)}$. -/
noncomputable def cyclicTotalAscentPoly (n : ℕ) : Polynomial ℤ :=
  ∑ π : Equiv.Perm (Fin n), Polynomial.X ^ totalAscent (cyclicLatinSquare π)

/-- Definitional unfolding of `cyclicTotalAscentPoly`. -/
lemma cyclicTotalAscentPoly_def (n : ℕ) :
    cyclicTotalAscentPoly n =
      ∑ π : Equiv.Perm (Fin n), Polynomial.X ^ totalAscent (cyclicLatinSquare π) := by rfl

/-- Principal specialization $F_n^c(X, \dots, X) = \mathcal{T}_n^c(X)$ sending every column
indeterminate to `Polynomial.X`. -/
theorem aeval_X_cyclicColAscentPoly (n : ℕ) :
    MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℤ)) (cyclicColAscentPoly n) =
      cyclicTotalAscentPoly n := by
  rw [cyclicColAscentPoly_def, cyclicTotalAscentPoly_def, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [map_prod]
  simp_rw [map_pow, MvPolynomial.aeval_X]
  rw [Finset.prod_pow_eq_pow_sum, totalAscent_def]

/-- Cyclic total-ascent count $T_n^c(m)$ counting permutations `π : Equiv.Perm (Fin n)` with
`(totalAscent (cyclicLatinSquare π) : ℤ) = m`, parameterized by `m : ℤ` so reflection formulas
`n * (n - 1) - m` and negative arguments require no natural-number truncation guards. -/
noncomputable def cyclicTotalAscentCount (n : ℕ) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
    (totalAscent (cyclicLatinSquare π) : ℤ) = m).card

/-- Definitional unfolding of `cyclicTotalAscentCount`. -/
lemma cyclicTotalAscentCount_def (n : ℕ) (m : ℤ) :
    cyclicTotalAscentCount n m =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (totalAscent (cyclicLatinSquare π) : ℤ) = m).card := by rfl

/-- Degree-`m` coefficient of `cyclicTotalAscentPoly n` equals `cyclicTotalAscentCount n m`. -/
@[simp]
theorem coeff_cyclicTotalAscentPoly (n m : ℕ) :
    (cyclicTotalAscentPoly n).coeff m = (cyclicTotalAscentCount n m : ℤ) := by
  rw [cyclicTotalAscentPoly_def, cyclicTotalAscentCount_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp [eq_comm]

/-- For every negative integer `m < 0`, `cyclicTotalAscentCount n m = 0`. -/
theorem cyclicTotalAscentCount_eq_zero_of_neg {n : ℕ} {m : ℤ} (hm : m < 0) :
    cyclicTotalAscentCount n m = 0 := by
  rw [cyclicTotalAscentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _
  have hnn : (0 : ℤ) ≤ (totalAscent (cyclicLatinSquare π) : ℤ) := Nat.cast_nonneg _
  omega

/-- Summing `cyclicTotalAscentCount n m` over `0 ≤ m ≤ n^2` yields `n!`. -/
theorem sum_cyclicTotalAscentCount (n : ℕ) :
    ∑ m ∈ Finset.range (n * n + 1), cyclicTotalAscentCount n m = n.factorial := by
  simp_rw [cyclicTotalAscentCount_def, Nat.cast_inj, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ π : Equiv.Perm (Fin n),
      (∑ m ∈ Finset.range (n * n + 1),
          if totalAscent (cyclicLatinSquare π) = m then 1 else 0) = 1 := fun π ↦ by
    rw [Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.mpr (totalAscent_lt_sq_succ (cyclicLatinSquare π)))]
  simp [hinner, Fintype.card_perm]

/-- Pointwise bound $T_n^c(m) \le T_n(m)$ comparing cyclic total-ascent counts against full
Latin-square total-ascent counts for `1 ≤ n`. -/
theorem cyclicTotalAscentCount_le_latinTotalAscentCount {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    cyclicTotalAscentCount n m ≤ latinTotalAscentCount n m := by
  rw [cyclicTotalAscentCount_def, latinTotalAscentCount_def,
    ← Finset.card_image_of_injective _ (cyclicLatinSquare_injective hn)]
  refine Finset.card_le_card ?_
  intro L hL
  rcases Finset.mem_image.mp hL with ⟨π, hπ, rfl⟩
  have hm : (totalAscent (cyclicLatinSquare π) : ℤ) = (m : ℤ) := (Finset.mem_filter.mp hπ).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.cast_inj.mp hm⟩

end CyclicFamily

end Papers.arxiv_2609_28808

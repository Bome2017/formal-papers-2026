module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import Papers.arxiv_2606_22636.JohnsonHarmonics
public import Papers.arxiv_2606_22636.CountSector
public import Papers.arxiv_2606_22636.ThreeRowModel
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.GibbsAveraging

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Row Harmonic Sectors, Projection Formula, and Sector Decomposition

Formalization of Section 5.3.2 of Weibo Fu, Qian Qin, and Guanyang Wang, *Spectral Gap for the
Binary Fixed-Margin Swap Chain*, `arXiv:2606.22636`:

- Active indices `IsFeasibleCount`, `IsActiveIndex`, `ActiveIndex`, generator functions
  `sectorGen`, row-measurable subspaces `rowMeasurableSubspace`, total row subspace
  `totalRowSubspace`, and harmonic sectors `harmonicSector`.
- Row-completion counts `rowCompletionCount`, conditional count probabilities `condCountProb`,
  sector coefficient matrices `sectorCoeffMatrix` (Equation `eq:C-entry`), the conditional
  expectation projection formula `threeRowProj_sectorGen` (Equation `eq:projection-formula`),
  and sum-operator intertwining `threeRowSumOp_sectorGen`.
- Lemma 5.7 (`lem:sector-decomp`): `totalRowSubspace_eq_iSup_harmonicSector`,
  `harmonicSector_orthogonal`, `harmonicSector_invariant`, and
  `harmonicSector_zero_zero_le_countDependent`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

private def thirdFin3 (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

private lemma thirdFin3_ne_left {i j : Fin 3} (hij : i ≠ j) : thirdFin3 i j ≠ i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma thirdFin3_ne_right {i j : Fin 3} (hij : i ≠ j) : thirdFin3 i j ≠ j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma fin3_cases_of_ne {i j : Fin 3} (hij : i ≠ j) (m : Fin 3) :
    m = i ∨ m = j ∨ m = thirdFin3 i j := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> first | exact absurd rfl hij | decide

private lemma fin3_sum_of_ne {i j : Fin 3} (hij : i ≠ j) (f : Fin 3 → ℤ) :
    f i + f j + f (thirdFin3 i j) = ∑ m : Fin 3, f m := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp [thirdFin3] <;> ring

/-! ## Part 1: Active Indices, Generators, and Harmonic Sectors -/

/-- The `P`-count `a_i(s) = s + d_i` associated with `|B_i| = s` on row `i`. -/
def rowACount (d : Fin 3 → ℤ) (i : Fin 3) (s : ℕ) : ℕ := ((s : ℤ) + d i).toNat

/-- Definitional equation for `rowACount`. -/
theorem rowACount_def (d : Fin 3 → ℤ) (i : Fin 3) :
    rowACount d i = fun s : ℕ ↦ ((s : ℤ) + d i).toNat := by rfl

/-- Evaluation of `rowACount`. -/
@[simp] theorem rowACount_apply (d : Fin 3 → ℤ) (i : Fin 3) (s : ℕ) :
    rowACount d i s = ((s : ℤ) + d i).toNat := by rfl

/-- A count `s` is feasible on row `i` if some state `ω : ThreeRowState P Q d` has `|B_i| = s`. -/
def IsFeasibleCount (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) (i : Fin 3) (s : ℕ) : Prop :=
  ∃ ω : ThreeRowState P Q d, countB ω i = s

/-- Definitional characterization of `IsFeasibleCount`. -/
@[simp] theorem isFeasibleCount_iff (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (i : Fin 3) (s : ℕ) :
    IsFeasibleCount P Q d i s ↔ ∃ ω : ThreeRowState P Q d, countB ω i = s := by rfl

instance instDecidableIsFeasibleCount (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) (i : Fin 3) (s : ℕ) :
    Decidable (IsFeasibleCount P Q d i s) :=
  decidable_of_iff (∃ ω : ThreeRowState P Q d, countB ω i = s)
    (isFeasibleCount_iff P Q d i s).symm

/-- An index `(i, s)` is active for degree `(ℓ, m)` if `s` is feasible on row `i` with
`ℓ ≤ min(a_i(s), |P| - a_i(s))` and `m ≤ min(s, |Q| - s)`. -/
def IsActiveIndex (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ) : Prop :=
  IsFeasibleCount P Q d i s ∧
    ℓ ≤ min (rowACount d i s) (Fintype.card P - rowACount d i s) ∧
    m ≤ min s (Fintype.card Q - s)

/-- Definitional characterization of `IsActiveIndex`. -/
@[simp] theorem isActiveIndex_iff (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ) :
    IsActiveIndex P Q d ℓ m i s ↔
      IsFeasibleCount P Q d i s ∧
        ℓ ≤ min (rowACount d i s) (Fintype.card P - rowACount d i s) ∧
        m ≤ min s (Fintype.card Q - s) := by rfl

instance instDecidableIsActiveIndex (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ) :
    Decidable (IsActiveIndex P Q d ℓ m i s) :=
  decidable_of_iff
    (IsFeasibleCount P Q d i s ∧
      ℓ ≤ min (rowACount d i s) (Fintype.card P - rowACount d i s) ∧
      m ≤ min s (Fintype.card Q - s))
    (isActiveIndex_iff P Q d ℓ m i s).symm

/-- The finite index set `I_{ℓ, m}` of active row-count pairs `(i, s)` for degree `(ℓ, m)`. -/
abbrev ActiveIndex (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) (ℓ m : ℕ) : Type _ :=
  {p : Fin 3 × Fin (Fintype.card Q + 1) // IsActiveIndex P Q d ℓ m p.1 p.2.1}

section BasicCounts

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- Cardinality of `partA ω i` equals `countA ω i`. -/
theorem card_partA {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    (partA ω i).card = countA ω i := (congrFun (countA_def ω) i).symm

/-- Cardinality of `partB ω i` equals `countB ω i`. -/
theorem card_partB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    (partB ω i).card = countB ω i := (congrFun (countB_def ω) i).symm

/-- Bound `countB ω i ≤ |Q|`. -/
theorem countB_le_card {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    countB ω i ≤ Fintype.card Q := by rw [← card_partB ω i]; exact (partB ω i).card_le_univ

/-- On any state with `countB ω i = s`, the `P`-count `countA ω i` equals `rowACount d i s`. -/
theorem rowACount_eq_countA {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (ω : ThreeRowState P Q d) (h : countB ω i = s) :
    countA ω i = rowACount d i s := by
  have hsub := countA_sub_countB ω i; rw [h] at hsub; rw [rowACount_apply]; omega

/-- Every state realizes a feasible count on each row. -/
theorem isFeasibleCount_countB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    IsFeasibleCount P Q d i (countB ω i) := ⟨ω, rfl⟩

/-- For any feasible count `s` on row `i`, `a_i(s) - s = d_i`. -/
theorem rowACount_sub_eq {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (h : IsFeasibleCount P Q d i s) : (rowACount d i s : ℤ) - (s : ℤ) = d i := by
  obtain ⟨ω, hω⟩ := h; rw [← rowACount_eq_countA ω hω, ← hω]; exact countA_sub_countB ω i

/-- For any feasible count `s` on row `i`, `a_i(s) ≤ |P|`. -/
theorem rowACount_le_card {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (h : IsFeasibleCount P Q d i s) : rowACount d i s ≤ Fintype.card P := by
  obtain ⟨ω, hω⟩ := h; rw [← rowACount_eq_countA ω hω, ← card_partA ω i]
  exact (partA ω i).card_le_univ

/-- For any feasible count `s` on row `i`, `s ≤ |Q|`. -/
theorem le_card_of_isFeasibleCount {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (h : IsFeasibleCount P Q d i s) : s ≤ Fintype.card Q := by
  obtain ⟨ω, hω⟩ := h; rw [← hω]; exact countB_le_card ω i

end BasicCounts

/-- The harmonic sector generator
`F_{i, s}^{h, g}(A, B) = 1_{|B_i| = s} h^{(a_i(s))}(A_i) g^{(s)}(B_i)`. -/
def sectorGen {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) (ω : ThreeRowState P Q d) : ℝ :=
  if hb : countB ω i = s then
    if ha : countA ω i = rowACount d i s then
      harmonicLift P ℓ (rowACount d i s) h ⟨partA ω i, (card_partA ω i).trans ha⟩ *
        harmonicLift Q m s g ⟨partB ω i, (card_partB ω i).trans hb⟩
    else 0
  else 0

section SectorGenAPI

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Definitional equation for `sectorGen`. -/
theorem sectorGen_def (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    sectorGen d ℓ m i s h g = fun ω ↦
      if hb : countB ω i = s then
        if ha : countA ω i = rowACount d i s then
          harmonicLift P ℓ (rowACount d i s) h ⟨partA ω i, (card_partA ω i).trans ha⟩ *
            harmonicLift Q m s g ⟨partB ω i, (card_partB ω i).trans hb⟩
        else 0
      else 0 := by rfl

/-- Evaluation of `sectorGen` at a state `ω`. -/
theorem sectorGen_apply (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) (ω : ThreeRowState P Q d) :
    sectorGen d ℓ m i s h g ω =
      if hb : countB ω i = s then
        harmonicLift P ℓ (rowACount d i s) h
            ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hb)⟩ *
          harmonicLift Q m s g ⟨partB ω i, (card_partB ω i).trans hb⟩
      else 0 := by
  rw [sectorGen_def]; dsimp only
  split_ifs with hb ha
  · rfl
  · exact absurd (rowACount_eq_countA ω hb) ha
  · rfl

/-- Evaluation of `sectorGen` when `countB ω i = s`. -/
theorem sectorGen_apply_of_eq {d : Fin 3 → ℤ} {ℓ m : ℕ} {i : Fin 3} {s : ℕ}
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) {ω : ThreeRowState P Q d} (hb : countB ω i = s) :
    sectorGen d ℓ m i s h g ω =
      harmonicLift P ℓ (rowACount d i s) h
          ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hb)⟩ *
        harmonicLift Q m s g ⟨partB ω i, (card_partB ω i).trans hb⟩ := by
  simp only [sectorGen_apply, hb, ↓reduceDIte]

/-- Evaluation of `sectorGen` when `countB ω i ≠ s`. -/
theorem sectorGen_apply_of_ne {d : Fin 3 → ℤ} {ℓ m : ℕ} {i : Fin 3} {s : ℕ}
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) {ω : ThreeRowState P Q d} (hb : countB ω i ≠ s) :
    sectorGen d ℓ m i s h g ω = 0 := by
  simp only [sectorGen_apply, hb, ↓reduceDIte]

/-- Left additivity of `sectorGen` in `h`. -/
theorem sectorGen_add_left (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h₁ h₂ : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    sectorGen d ℓ m i s (h₁ + h₂) g = sectorGen d ℓ m i s h₁ g + sectorGen d ℓ m i s h₂ g := by
  funext ω; simp only [Pi.add_apply, sectorGen_apply]
  split_ifs
  · simp only [map_add, Pi.add_apply, add_mul]
  · simp

/-- Left scalar linearity of `sectorGen` in `h`. -/
theorem sectorGen_smul_left (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (c : ℝ) (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    sectorGen d ℓ m i s (c • h) g = c • sectorGen d ℓ m i s h g := by
  funext ω; simp only [Pi.smul_apply, smul_eq_mul, sectorGen_apply]
  split_ifs
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · simp

/-- Right additivity of `sectorGen` in `g`. -/
theorem sectorGen_add_right (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h : Slice P ℓ → ℝ) (g₁ g₂ : Slice Q m → ℝ) :
    sectorGen d ℓ m i s h (g₁ + g₂) = sectorGen d ℓ m i s h g₁ + sectorGen d ℓ m i s h g₂ := by
  funext ω; simp only [Pi.add_apply, sectorGen_apply]
  split_ifs
  · simp only [map_add, Pi.add_apply, mul_add]
  · simp

/-- Right scalar linearity of `sectorGen` in `g`. -/
theorem sectorGen_smul_right (d : Fin 3 → ℤ) (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (c : ℝ) (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    sectorGen d ℓ m i s h (c • g) = c • sectorGen d ℓ m i s h g := by
  funext ω; simp only [Pi.smul_apply, smul_eq_mul, sectorGen_apply]
  split_ifs
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
  · simp

end SectorGenAPI

/-- The row-`i` measurable subspace `L^2(ℱ_i)` of functions depending only on `(A_i, B_i)`. -/
def rowMeasurableSubspace (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) (i : Fin 3) : Submodule ℝ (ThreeRowState P Q d → ℝ) where
  carrier := {f | ∀ ω₁ ω₂ : ThreeRowState P Q d,
    partA ω₁ i = partA ω₂ i → partB ω₁ i = partB ω₂ i → f ω₁ = f ω₂}
  add_mem' hf hg ω₁ ω₂ hA hB := by simp only [Pi.add_apply, hf ω₁ ω₂ hA hB, hg ω₁ ω₂ hA hB]
  zero_mem' _ _ _ _ := rfl
  smul_mem' _ _ hf ω₁ ω₂ hA hB := by simp only [Pi.smul_apply, smul_eq_mul, hf ω₁ ω₂ hA hB]

/-- Membership characterization for `rowMeasurableSubspace`. -/
@[simp] theorem mem_rowMeasurableSubspace_iff {P Q : Type*} [Fintype P]
    [Fintype Q] {d : Fin 3 → ℤ} {i : Fin 3} {f : ThreeRowState P Q d → ℝ} :
    f ∈ rowMeasurableSubspace P Q d i ↔
      ∀ ω₁ ω₂ : ThreeRowState P Q d,
        partA ω₁ i = partA ω₂ i → partB ω₁ i = partB ω₂ i → f ω₁ = f ω₂ := by rfl

/-- The row-`i` count-measurable subspace `L^2(|B_i|)` of functions depending only on
`countB ω i`. -/
def rowCountSubspace (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) (i : Fin 3) : Submodule ℝ (ThreeRowState P Q d → ℝ) where
  carrier := {f | ∀ ω₁ ω₂ : ThreeRowState P Q d, countB ω₁ i = countB ω₂ i → f ω₁ = f ω₂}
  add_mem' hf hg ω₁ ω₂ hB := by simp only [Pi.add_apply, hf ω₁ ω₂ hB, hg ω₁ ω₂ hB]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hf ω₁ ω₂ hB := by simp only [Pi.smul_apply, smul_eq_mul, hf ω₁ ω₂ hB]

/-- Membership characterization for `rowCountSubspace`. -/
@[simp] theorem mem_rowCountSubspace_iff {P Q : Type*} [Fintype P]
    [Fintype Q] {d : Fin 3 → ℤ} {i : Fin 3} {f : ThreeRowState P Q d → ℝ} :
    f ∈ rowCountSubspace P Q d i ↔
      ∀ ω₁ ω₂ : ThreeRowState P Q d, countB ω₁ i = countB ω₂ i → f ω₁ = f ω₂ := by rfl

/-- Every row-`i` count-measurable function is row-`i` measurable: `L^2(|B_i|) ≤ L^2(ℱ_i)`. -/
theorem rowCountSubspace_le_rowMeasurableSubspace (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) (i : Fin 3) :
    rowCountSubspace P Q d i ≤ rowMeasurableSubspace P Q d i := by
  intro f hf ω₁ ω₂ _ hB
  exact mem_rowCountSubspace_iff.mp hf ω₁ ω₂ (by rw [← card_partB ω₁ i, hB, card_partB ω₂ i])

/-- The total row-measurable subspace `R = L^2(ℱ_0) + L^2(ℱ_1) + L^2(ℱ_2)`. -/
def totalRowSubspace (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) : Submodule ℝ (ThreeRowState P Q d → ℝ) :=
  ⨆ i : Fin 3, rowMeasurableSubspace P Q d i

/-- Definitional equation for `totalRowSubspace`. -/
theorem totalRowSubspace_def (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) :
    totalRowSubspace P Q d = ⨆ i : Fin 3, rowMeasurableSubspace P Q d i := by rfl

/-- The `(ℓ, m)` harmonic sector `R_{ℓ, m}` spanned by active generators `F_{i, s}^{h, g}`. -/
def harmonicSector (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → ℤ) (ℓ m : ℕ) : Submodule ℝ (ThreeRowState P Q d → ℝ) :=
  Submodule.span ℝ
    {f | ∃ idx : ActiveIndex P Q d ℓ m, ∃ h ∈ johnsonHarmonic P ℓ, ∃ g ∈ johnsonHarmonic Q m,
      f = sectorGen d ℓ m idx.1.1 idx.1.2.1 h g}

/-- Definitional equation for `harmonicSector`. -/
theorem harmonicSector_def (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    harmonicSector P Q d ℓ m = Submodule.span ℝ
      {f | ∃ idx : ActiveIndex P Q d ℓ m, ∃ h ∈ johnsonHarmonic P ℓ, ∃ g ∈ johnsonHarmonic Q m,
        f = sectorGen d ℓ m idx.1.1 idx.1.2.1 h g} := by rfl

section SubspaceAPI

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Every projection `P_i f` lies in `rowMeasurableSubspace P Q d i`. -/
theorem threeRowProj_mulVec_mem_rowMeasurableSubspace {d : Fin 3 → ℤ} (i : Fin 3)
    (f : ThreeRowState P Q d → ℝ) :
    threeRowProj P Q d i *ᵥ f ∈ rowMeasurableSubspace P Q d i := fun _ _ hA hB ↦ by
  rw [threeRowProj_def]
  exact ProbabilityTheory.gibbsKernel_mulVec_eq_of_eq _ _ f (Prod.ext hA hB)

/-- A function lies in `rowMeasurableSubspace P Q d i` iff it is fixed by `threeRowProj P Q d i`. -/
theorem mem_rowMeasurableSubspace_iff_threeRowProj_mulVec_eq {d : Fin 3 → ℤ} (i : Fin 3)
    (f : ThreeRowState P Q d → ℝ) :
    f ∈ rowMeasurableSubspace P Q d i ↔ threeRowProj P Q d i *ᵥ f = f := by
  refine ⟨fun hf ↦ funext fun ω ↦ ?_,
    fun hfix ↦ hfix ▸ threeRowProj_mulVec_mem_rowMeasurableSubspace i f⟩
  have : Nonempty (ThreeRowState P Q d) := ⟨ω⟩
  have hfix : threeRowProj P Q d i *ᵥ f = f := by
    rw [threeRowProj_def]
    exact ProbabilityTheory.gibbsKernel_mulVec_of_block_const
      (uniformDist_pos (ThreeRowState P Q d)) _ fun ω₁ ω₂ h ↦
        mem_rowMeasurableSubspace_iff.mp hf ω₁ ω₂ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact congrFun hfix ω

/-- Every sector generator `F_{i, s}^{h, g}` is row-`i` measurable. -/
theorem sectorGen_mem_rowMeasurableSubspace {d : Fin 3 → ℤ} (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    sectorGen d ℓ m i s h g ∈ rowMeasurableSubspace P Q d i := by
  rw [mem_rowMeasurableSubspace_iff]
  intro ω₁ ω₂ hA hB
  have hcB : countB ω₁ i = countB ω₂ i := by rw [← card_partB ω₁ i, hB, card_partB ω₂ i]
  rw [sectorGen_apply, sectorGen_apply]
  by_cases hb : countB ω₁ i = s
  · have hb₂ : countB ω₂ i = s := hcB.symm.trans hb
    simp only [hb, hb₂, ↓reduceDIte]
    have hSA : (⟨partA ω₁ i, (card_partA ω₁ i).trans (rowACount_eq_countA ω₁ hb)⟩ :
        Slice P (rowACount d i s)) =
        ⟨partA ω₂ i, (card_partA ω₂ i).trans (rowACount_eq_countA ω₂ hb₂)⟩ := Subtype.ext hA
    have hSB : (⟨partB ω₁ i, (card_partB ω₁ i).trans hb⟩ : Slice Q s) =
        ⟨partB ω₂ i, (card_partB ω₂ i).trans hb₂⟩ := Subtype.ext hB
    rw [hSA, hSB]
  · have hb₂ : countB ω₂ i ≠ s := fun h' ↦ hb (hcB.trans h')
    simp only [hb, hb₂, ↓reduceDIte]

/-- Active harmonic generators lie in `harmonicSector P Q d ℓ m`. -/
theorem sectorGen_mem_harmonicSector {d : Fin 3 → ℤ} {ℓ m : ℕ}
    (idx : ActiveIndex P Q d ℓ m) {h : Slice P ℓ → ℝ} (hh : h ∈ johnsonHarmonic P ℓ)
    {g : Slice Q m → ℝ} (hg : g ∈ johnsonHarmonic Q m) :
    sectorGen d ℓ m idx.1.1 idx.1.2.1 h g ∈ harmonicSector P Q d ℓ m :=
  Submodule.subset_span ⟨idx, h, hh, g, hg, rfl⟩

/-- Every harmonic sector `R_{ℓ, m}` is contained in `totalRowSubspace P Q d`. -/
theorem harmonicSector_le_totalRowSubspace (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    harmonicSector P Q d ℓ m ≤ totalRowSubspace P Q d := by
  rw [harmonicSector_def, Submodule.span_le]
  rintro f ⟨idx, h, _, g, _, rfl⟩
  rw [totalRowSubspace_def]
  exact Submodule.mem_iSup_of_mem idx.1.1 (sectorGen_mem_rowMeasurableSubspace ℓ m _ _ h g)

/-- If `f` is orthogonal to `totalRowSubspace P Q d`, then `P_i f = 0` for every row `i`. -/
theorem threeRowProj_mulVec_eq_zero_of_orth_totalRowSubspace {d : Fin 3 → ℤ}
    {f : ThreeRowState P Q d → ℝ}
    (horth : ∀ g ∈ totalRowSubspace P Q d,
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f g = 0)
    (i : Fin 3) : threeRowProj P Q d i *ᵥ f = 0 := by
  funext ω
  have : Nonempty (ThreeRowState P Q d) := ⟨ω⟩
  have hmem : threeRowProj P Q d i *ᵥ f ∈ totalRowSubspace P Q d := by
    rw [totalRowSubspace_def]
    exact Submodule.mem_iSup_of_mem i (threeRowProj_mulVec_mem_rowMeasurableSubspace i f)
  have h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
      (threeRowProj P Q d i *ᵥ f) (threeRowProj P Q d i *ᵥ f) = 0 := by
    rw [← l2Inner_self_threeRowProj_eq d i f]; exact horth _ hmem
  rw [ProbabilityTheory.l2Inner_def,
    Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦
      mul_nonneg (uniformDist_pos (ThreeRowState P Q d) ω').le (mul_self_nonneg _)] at h0
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp (h0 ω (Finset.mem_univ ω))).resolve_left
    (uniformDist_pos (ThreeRowState P Q d) ω).ne')

/-- If `f` is orthogonal to `totalRowSubspace P Q d`, then `K_3 f = 0`. -/
theorem threeRowKernel_mulVec_eq_zero_of_orth_totalRowSubspace {d : Fin 3 → ℤ}
    {f : ThreeRowState P Q d → ℝ}
    (horth : ∀ g ∈ totalRowSubspace P Q d,
      ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f g = 0) :
    threeRowKernel P Q d *ᵥ f = 0 := by
  rw [threeRowKernel_def, threeRowSumOp_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp [threeRowProj_mulVec_eq_zero_of_orth_totalRowSubspace horth]

end SubspaceAPI

/-! ## Part 2: Conditional Count Probabilities, Coefficient Matrix `C`, and Projection Formula -/

/-- The number `N_i(s)` of completions of rows other than `i` after freezing a feasible `(A_i, B_i)`
with `|B_i| = s` and `|A_i| = a_i(s)`. -/
def rowCompletionCount (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ)
    (i : Fin 3) (s : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (Fintype.card Q + 1),
    if 0 ≤ (t : ℤ) + d (i + 1) then
      (Fintype.card P - rowACount d i s).choose (rowACount d (i + 1) t) *
        (Fintype.card Q - s).choose t
    else 0

/-- Definitional equation for `rowCompletionCount`. -/
theorem rowCompletionCount_def (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ)
    (i : Fin 3) (s : ℕ) :
    rowCompletionCount P Q d i s =
      ∑ t ∈ Finset.range (Fintype.card Q + 1),
        if 0 ≤ (t : ℤ) + d (i + 1) then
          (Fintype.card P - rowACount d i s).choose (rowACount d (i + 1) t) *
            (Fintype.card Q - s).choose t
        else 0 := by rfl

/-- The conditional count transition probability `q_{i, s}^{j, t} = P(|B_j| = t | |B_i| = s)`. -/
noncomputable def condCountProb (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ)
    (i : Fin 3) (s : ℕ) (j : Fin 3) (t : ℕ) : ℝ :=
  if i = j then if s = t then 1 else 0
  else if 0 ≤ (t : ℤ) + d j then
    (((Fintype.card P - rowACount d i s).choose (rowACount d j t) *
        (Fintype.card Q - s).choose t : ℕ) : ℝ) /
      (rowCompletionCount P Q d i s : ℝ)
  else 0

/-- Definitional equation for `condCountProb`. -/
theorem condCountProb_def (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ)
    (i : Fin 3) (s : ℕ) (j : Fin 3) (t : ℕ) :
    condCountProb P Q d i s j t =
      if i = j then if s = t then 1 else 0
      else if 0 ≤ (t : ℤ) + d j then
        (((Fintype.card P - rowACount d i s).choose (rowACount d j t) *
            (Fintype.card Q - s).choose t : ℕ) : ℝ) /
          (rowCompletionCount P Q d i s : ℝ)
      else 0 := by rfl

/-- Nonnegativity of `condCountProb`. -/
theorem condCountProb_nonneg (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ)
    (i : Fin 3) (s : ℕ) (j : Fin 3) (t : ℕ) : 0 ≤ condCountProb P Q d i s j t := by
  rw [condCountProb_def]; split_ifs <;> positivity

/-- The sector coefficient matrix `C` on active indices `I_{ℓ, m}` (Equation `eq:C-entry`). -/
noncomputable def sectorCoeffMatrix (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    Matrix (ActiveIndex P Q d ℓ m) (ActiveIndex P Q d ℓ m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    if idx₁.1.1 = idx₂.1.1 then 0
    else
      condCountProb P Q d idx₁.1.1 idx₁.1.2.1 idx₂.1.1 idx₂.1.2.1 *
        (((rowACount d idx₂.1.1 idx₂.1.2.1).descFactorial ℓ : ℝ) /
          ((Fintype.card P - rowACount d idx₁.1.1 idx₁.1.2.1).descFactorial ℓ : ℝ)) *
        ((idx₂.1.2.1.descFactorial m : ℝ) /
          ((Fintype.card Q - idx₁.1.2.1).descFactorial m : ℝ))

/-- Definitional equation for `sectorCoeffMatrix`. -/
theorem sectorCoeffMatrix_def (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ) :
    sectorCoeffMatrix P Q d ℓ m = Matrix.of fun idx₁ idx₂ ↦
      if idx₁.1.1 = idx₂.1.1 then 0
      else
        condCountProb P Q d idx₁.1.1 idx₁.1.2.1 idx₂.1.1 idx₂.1.2.1 *
          (((rowACount d idx₂.1.1 idx₂.1.2.1).descFactorial ℓ : ℝ) /
            ((Fintype.card P - rowACount d idx₁.1.1 idx₁.1.2.1).descFactorial ℓ : ℝ)) *
          ((idx₂.1.2.1.descFactorial m : ℝ) /
            ((Fintype.card Q - idx₁.1.2.1).descFactorial m : ℝ)) := by rfl

/-- Entrywise evaluation of `sectorCoeffMatrix`. -/
@[simp] theorem sectorCoeffMatrix_apply (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ)
    (idx₁ idx₂ : ActiveIndex P Q d ℓ m) :
    sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ =
      if idx₁.1.1 = idx₂.1.1 then 0
      else
        condCountProb P Q d idx₁.1.1 idx₁.1.2.1 idx₂.1.1 idx₂.1.2.1 *
          (((rowACount d idx₂.1.1 idx₂.1.2.1).descFactorial ℓ : ℝ) /
            ((Fintype.card P - rowACount d idx₁.1.1 idx₁.1.2.1).descFactorial ℓ : ℝ)) *
          ((idx₂.1.2.1.descFactorial m : ℝ) /
            ((Fintype.card Q - idx₁.1.2.1).descFactorial m : ℝ)) := by
  simp [sectorCoeffMatrix_def]

/-- Every entry of `sectorCoeffMatrix` is nonnegative. -/
theorem sectorCoeffMatrix_nonneg (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ)
    (idx₁ idx₂ : ActiveIndex P Q d ℓ m) : 0 ≤ sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ := by
  rw [sectorCoeffMatrix_apply]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (condCountProb_nonneg P Q d _ _ _ _) (by positivity))
      (by positivity)

/-- `sectorCoeffMatrix` vanishes whenever the two indices lie in the same row. -/
theorem sectorCoeffMatrix_eq_zero_of_row_eq (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ)
    {idx₁ idx₂ : ActiveIndex P Q d ℓ m} (h : idx₁.1.1 = idx₂.1.1) :
    sectorCoeffMatrix P Q d ℓ m idx₁ idx₂ = 0 := by simp [sectorCoeffMatrix_apply, h]

/-- `sectorCoeffMatrix` has zero diagonal. -/
theorem sectorCoeffMatrix_diag (P Q : Type*) [Fintype P]
    [Fintype Q] (d : Fin 3 → ℤ) (ℓ m : ℕ)
    (idx : ActiveIndex P Q d ℓ m) : sectorCoeffMatrix P Q d ℓ m idx idx = 0 :=
  sectorCoeffMatrix_eq_zero_of_row_eq P Q d ℓ m rfl

section FiberCombinatorics

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

private lemma card_disjoint_slice {E : Type*} [Fintype E] [DecidableEq E]
    {a b : ℕ} (A₀ : Slice E a) :
    Fintype.card {B : Slice E b // Disjoint A₀.1 B.1} = (Fintype.card E - a).choose b := by
  let e : {B : Slice E b // Disjoint A₀.1 B.1} ≃
      ((Finset.univ : Finset E) \ A₀.1).powersetCard b :=
    { toFun := fun B ↦ ⟨B.1.1, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
            fun hxA ↦ Finset.disjoint_left.mp B.2 hxA hx⟩, B.1.2⟩⟩
      invFun := fun S ↦ ⟨⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
        Finset.disjoint_left.mpr fun x hxA hxS ↦
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp S.2).1 hxS)).2 hxA⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, A₀.2]

private lemma filter_mk3_eq {E : Type*} [Fintype E] [DecidableEq E]
    {i j : Fin 3} (hij : i ≠ j) {A₀ A : Finset E} (hdisj : Disjoint A₀ A) :
    let f : E → Fin 3 := fun x ↦ if x ∈ A₀ then i else if x ∈ A then j else thirdFin3 i j
    Finset.univ.filter (fun x ↦ f x = i) = A₀ ∧
      Finset.univ.filter (fun x ↦ f x = j) = A ∧
      Finset.univ.filter (fun x ↦ f x = thirdFin3 i j) = (Finset.univ \ A₀) \ A := by
  have hki := thirdFin3_ne_left hij; have hkj := thirdFin3_ne_right hij; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    by_cases hx₀ : x ∈ A₀ <;> by_cases hx : x ∈ A <;>
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, hx₀, hx, ↓reduceIte,
      hij, hij.symm, hki, hki.symm, hkj, hkj.symm, not_true_eq_false, not_false_eq_true,
      and_true, and_false, iff_self, iff_true]
  exact absurd hx (Finset.disjoint_left.mp hdisj hx₀)

private lemma fiber_eq_biUnion_countB {d : Fin 3 → ℤ} (i j : Fin 3)
    (A₀ : Finset P) (B₀ : Finset Q) :
    (Finset.univ.filter (fun ω : ThreeRowState P Q d ↦ partA ω i = A₀ ∧ partB ω i = B₀)) =
      (Finset.range (Fintype.card Q + 1)).biUnion (fun t ↦
        Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
          partA ω i = A₀ ∧ partB ω i = B₀ ∧ countB ω j = t)) := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨fun h ↦ ⟨countB ω j, Nat.lt_succ_of_le (countB_le_card ω j), h.1, h.2, rfl⟩,
    fun ⟨_, _, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩

private lemma pairwiseDisjoint_fiberAt {d : Fin 3 → ℤ} (i j : Fin 3)
    (A₀ : Finset P) (B₀ : Finset Q) :
    ∀ t₁ ∈ Finset.range (Fintype.card Q + 1), ∀ t₂ ∈ Finset.range (Fintype.card Q + 1),
      t₁ ≠ t₂ → Disjoint
        (Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
          partA ω i = A₀ ∧ partB ω i = B₀ ∧ countB ω j = t₁))
        (Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
          partA ω i = A₀ ∧ partB ω i = B₀ ∧ countB ω j = t₂)) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.2.2.symm.trans (Finset.mem_filter.mp h₂).2.2.2)

private def fiberAtEquiv {d : Fin 3 → ℤ} {i j : Fin 3} (hij : i ≠ j) {s t : ℕ}
    (hfeas : IsFeasibleCount P Q d i s) (ht : 0 ≤ (t : ℤ) + d j)
    (A₀ : Slice P (rowACount d i s)) (B₀ : Slice Q s) :
    {ω : ThreeRowState P Q d // partA ω i = A₀.1 ∧ partB ω i = B₀.1 ∧ countB ω j = t} ≃
      {A : Slice P (rowACount d j t) // Disjoint A₀.1 A.1} ×
        {B : Slice Q t // Disjoint B₀.1 B.1} where
  toFun ω :=
    (⟨⟨partA ω.1 j, (card_partA ω.1 j).trans (rowACount_eq_countA ω.1 ω.2.2.2)⟩,
        by simpa [ω.2.1] using disjoint_partA ω.1 hij⟩,
     ⟨⟨partB ω.1 j, (card_partB ω.1 j).trans ω.2.2.2⟩,
        by simpa [ω.2.2.1] using disjoint_partB ω.1 hij⟩)
  invFun AB :=
    let A := AB.1.1; let hA := AB.1.2; let B := AB.2.1; let hB := AB.2.2
    let fP : P → Fin 3 := fun u ↦ if u ∈ A₀.1 then i else if u ∈ A.1 then j else thirdFin3 i j
    let fQ : Q → Fin 3 := fun v ↦ if v ∈ B₀.1 then i else if v ∈ B.1 then j else thirdFin3 i j
    have hP := filter_mk3_eq hij hA; have hQ := filter_mk3_eq hij hB
    have hsubA : A.1 ⊆ Finset.univ \ A₀.1 := fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu₀ ↦ Finset.disjoint_left.mp hA hu₀ hu⟩
    have hsubB : B.1 ⊆ Finset.univ \ B₀.1 := fun v hv ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv₀ ↦ Finset.disjoint_left.mp hB hv₀ hv⟩
    have hleA : rowACount d i s + rowACount d j t ≤ Fintype.card P := by
      rw [← A₀.2, ← A.2, ← Finset.card_union_of_disjoint hA]; exact (A₀.1 ∪ A.1).card_le_univ
    have hleB : s + t ≤ Fintype.card Q := by
      rw [← B₀.2, ← B.2, ← Finset.card_union_of_disjoint hB]; exact (B₀.1 ∪ B.1).card_le_univ
    have hsumd : ∑ m : Fin 3, d m = (Fintype.card P : ℤ) - (Fintype.card Q : ℤ) := by
      obtain ⟨ω₀, _⟩ := (isFeasibleCount_iff P Q d i s).mp hfeas
      have : Nonempty (ThreeRowState P Q d) := ⟨ω₀⟩
      exact sum_d_eq_of_nonempty
    have hdi : (rowACount d i s : ℤ) - (s : ℤ) = d i := rowACount_sub_eq hfeas
    have hdj : (rowACount d j t : ℤ) - (t : ℤ) = d j := by rw [rowACount_apply]; omega
    ⟨⟨(fP, fQ), fun m ↦ by
      rcases fin3_cases_of_ne hij m with rfl | rfl | rfl
      · rw [hP.1, hQ.1, A₀.2, B₀.2]; exact hdi
      · rw [hP.2.1, hQ.2.1, A.2, B.2]; exact hdj
      · rw [hP.2.2, hQ.2.2, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubA, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, A₀.2, A.2,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, B₀.2, B.2]
        have := fin3_sum_of_ne hij d; omega⟩,
      ⟨by rw [partA_def]; exact hP.1, by rw [partB_def]; exact hQ.1,
        by rw [← card_partB, partB_def]; dsimp only; rw [hQ.2.1, B.2]⟩⟩
  left_inv ω := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> funext x <;> dsimp only
    · rcases fin3_cases_of_ne hij (ω.1.1.1 x) with hx | hx | hx
      · simp [ω.2.1 ▸ (mem_partA_iff ω.1 i x).mpr hx, hx]
      · have hx₀ : x ∉ A₀.1 := fun h ↦
          hij (((mem_partA_iff ω.1 i x).mp (ω.2.1.symm ▸ h)).symm.trans hx)
        simp [hx₀, (mem_partA_iff ω.1 j x).mpr hx, hx]
      · have hx₀ : x ∉ A₀.1 := fun h ↦
          thirdFin3_ne_left hij (hx.symm.trans ((mem_partA_iff ω.1 i x).mp (ω.2.1.symm ▸ h)))
        have hx₁ : x ∉ partA ω.1 j := fun h ↦
          thirdFin3_ne_right hij (hx.symm.trans ((mem_partA_iff ω.1 j x).mp h))
        simp [hx₀, hx₁, hx]
    · rcases fin3_cases_of_ne hij (ω.1.1.2 x) with hx | hx | hx
      · simp [ω.2.2.1 ▸ (mem_partB_iff ω.1 i x).mpr hx, hx]
      · have hx₀ : x ∉ B₀.1 := fun h ↦
          hij (((mem_partB_iff ω.1 i x).mp (ω.2.2.1.symm ▸ h)).symm.trans hx)
        simp [hx₀, (mem_partB_iff ω.1 j x).mpr hx, hx]
      · have hx₀ : x ∉ B₀.1 := fun h ↦
          thirdFin3_ne_left hij (hx.symm.trans ((mem_partB_iff ω.1 i x).mp (ω.2.2.1.symm ▸ h)))
        have hx₁ : x ∉ partB ω.1 j := fun h ↦
          thirdFin3_ne_right hij (hx.symm.trans ((mem_partB_iff ω.1 j x).mp h))
        simp [hx₀, hx₁, hx]
  right_inv AB := by
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext <;> dsimp only
    · rw [partA_def]; exact (filter_mk3_eq hij AB.1.2).2.1
    · rw [partB_def]; exact (filter_mk3_eq hij AB.2.2).2.1

private lemma card_fiberAt_eq {d : Fin 3 → ℤ} {i j : Fin 3} (hij : i ≠ j) {s t : ℕ}
    (hfeas : IsFeasibleCount P Q d i s) (A₀ : Slice P (rowACount d i s)) (B₀ : Slice Q s) :
    (Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
        partA ω i = A₀.1 ∧ partB ω i = B₀.1 ∧ countB ω j = t)).card =
      if 0 ≤ (t : ℤ) + d j then
        (Fintype.card P - rowACount d i s).choose (rowACount d j t) *
          (Fintype.card Q - s).choose t
      else 0 := by
  by_cases ht : 0 ≤ (t : ℤ) + d j
  · simp only [ht, ↓reduceIte]
    rw [← Fintype.card_subtype, Fintype.card_congr (fiberAtEquiv hij hfeas ht A₀ B₀),
      Fintype.card_prod, card_disjoint_slice A₀, card_disjoint_slice B₀]
  · simp only [ht, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _ hω; have hsub := countA_sub_countB ω j; rw [hω.2.2] at hsub; omega

/-- The number of states agreeing with a fixed `(A_0, B_0)` on row `i` equals
`rowCompletionCount P Q d i s`. -/
theorem card_fiber_eq_rowCompletionCount {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (hfeas : IsFeasibleCount P Q d i s) (A₀ : Slice P (rowACount d i s)) (B₀ : Slice Q s) :
    (Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
        partA ω i = A₀.1 ∧ partB ω i = B₀.1)).card = rowCompletionCount P Q d i s := by
  have hi1 : i ≠ i + 1 := by fin_cases i <;> decide
  rw [fiber_eq_biUnion_countB i (i + 1) A₀.1 B₀.1,
    Finset.card_biUnion (pairwiseDisjoint_fiberAt i (i + 1) A₀.1 B₀.1), rowCompletionCount_def]
  exact Finset.sum_congr rfl fun t _ ↦ card_fiberAt_eq hi1 hfeas A₀ B₀

omit [DecidableEq P] [DecidableEq Q] in
/-- For any feasible `(i, s)`, `rowCompletionCount P Q d i s` is strictly positive. -/
theorem rowCompletionCount_pos {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (hfeas : IsFeasibleCount P Q d i s) : 0 < rowCompletionCount P Q d i s := by
  classical
  obtain ⟨ω, hω⟩ := hfeas
  rw [← card_fiber_eq_rowCompletionCount ⟨ω, hω⟩
    ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hω)⟩
    ⟨partB ω i, (card_partB ω i).trans hω⟩]
  exact Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl, rfl⟩⟩

/-- Fiber-count characterization of `condCountProb`: for any state `ω` with `countB ω i = s`,
`q_{i, s}^{j, t}` equals the conditional frequency of `countB ω' j = t` in the row-`i` fiber. -/
theorem condCountProb_eq_card_div {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (ω : ThreeRowState P Q d) (hω : countB ω i = s) (j : Fin 3) (t : ℕ) :
    condCountProb P Q d i s j t =
      ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i ∧ countB ω' j = t)).card : ℝ) /
        ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card : ℝ) := by
  have hfeas : IsFeasibleCount P Q d i s := ⟨ω, hω⟩
  let A₀ : Slice P (rowACount d i s) :=
    ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hω)⟩
  let B₀ : Slice Q s := ⟨partB ω i, (card_partB ω i).trans hω⟩
  have hden : (Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
      partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card = rowCompletionCount P Q d i s :=
    card_fiber_eq_rowCompletionCount hfeas A₀ B₀
  have hden_pos : (0 : ℝ) < (rowCompletionCount P Q d i s : ℝ) :=
    Nat.cast_pos.mpr (rowCompletionCount_pos hfeas)
  rw [condCountProb_def, hden]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hst : s = t
    · subst hst
      have hfil : (Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
            partA ω' i = partA ω i ∧ partB ω' i = partB ω i ∧ countB ω' i = s)) =
          Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
            partA ω' i = partA ω i ∧ partB ω' i = partB ω i) := by
        ext ω'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
          fun h ↦ ⟨h.1, h.2, by rw [← card_partB ω' i, h.2, card_partB ω i, hω]⟩⟩
      rw [hfil, hden, div_self hden_pos.ne']; simp
    · have hfil : (Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
            partA ω' i = partA ω i ∧ partB ω' i = partB ω i ∧ countB ω' i = t)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω' _ h
        exact hst (by rw [← hω, ← card_partB ω i, ← h.2.1, card_partB ω' i, h.2.2])
      simp [hst, hfil]
  · simp only [hij, ↓reduceIte]
    have hnum := card_fiberAt_eq hij hfeas A₀ B₀ (t := t)
    dsimp only [A₀, B₀] at hnum; rw [hnum]; split_ifs <;> simp

omit [DecidableEq P] [DecidableEq Q] in
/-- For any feasible `(i, s)` and any row `j`, the conditional count probabilities sum to `1`. -/
theorem sum_condCountProb_eq_one {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (hfeas : IsFeasibleCount P Q d i s) (j : Fin 3) :
    ∑ t ∈ Finset.range (Fintype.card Q + 1), condCountProb P Q d i s j t = 1 := by
  classical
  obtain ⟨ω, hω⟩ := hfeas
  simp_rw [condCountProb_eq_card_div ω hω j]
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_biUnion (pairwiseDisjoint_fiberAt i j (partA ω i) (partB ω i)),
    ← fiber_eq_biUnion_countB i j (partA ω i) (partB ω i), div_self]
  exact (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl, rfl⟩⟩)).ne'

/-- Expectation identity for `condCountProb` on the row-`i` fiber of any `ω` with
`countB ω i = s`. -/
theorem sum_condCountProb_mul {d : Fin 3 → ℤ} {i : Fin 3} {s : ℕ}
    (ω : ThreeRowState P Q d) (hω : countB ω i = s) (j : Fin 3) (φ : ℕ → ℝ) :
    ∑ t ∈ Finset.range (Fintype.card Q + 1), condCountProb P Q d i s j t * φ t =
      ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card : ℝ)⁻¹ *
        ∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i), φ (countB ω' j) := by
  simp_rw [condCountProb_eq_card_div ω hω j, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [fiber_eq_biUnion_countB i j (partA ω i) (partB ω i),
    Finset.sum_biUnion (pairwiseDisjoint_fiberAt i j (partA ω i) (partB ω i))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_congr rfl fun ω' hω' ↦ by rw [(Finset.mem_filter.mp hω').2.2.2],
    Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq P] [DecidableEq Q] in
/-- If `IsFeasibleCount P Q d i s` and `condCountProb P Q d i s j t ≠ 0` with `i ≠ j`, then
`(j, t)` is feasible and the counts on rows `i` and `j` fit disjointly inside `P` and `Q`. -/
theorem jointly_feasible_of_condCountProb_ne_zero {d : Fin 3 → ℤ} {i j : Fin 3} (hij : i ≠ j)
    {s t : ℕ} (hfeas : IsFeasibleCount P Q d i s) (hne : condCountProb P Q d i s j t ≠ 0) :
    IsFeasibleCount P Q d j t ∧
      rowACount d i s + rowACount d j t ≤ Fintype.card P ∧
      s + t ≤ Fintype.card Q := by
  classical
  obtain ⟨ω, hω⟩ := hfeas
  rw [condCountProb_eq_card_div ω hω j t] at hne
  have hcard_ne : (Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
      partA ω' i = partA ω i ∧ partB ω' i = partB ω i ∧ countB ω' j = t)).card ≠ 0 :=
    fun h0 ↦ hne (by simp [h0])
  obtain ⟨ω', hω'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
  obtain ⟨_, hA, hB, hjt⟩ := Finset.mem_filter.mp hω'
  have his : countB ω' i = s := by rw [← card_partB ω' i, hB, card_partB ω i, hω]
  refine ⟨⟨ω', hjt⟩, ?_, ?_⟩
  · rw [← rowACount_eq_countA ω' his, ← rowACount_eq_countA ω' hjt, ← card_partA ω' i,
      ← card_partA ω' j, ← Finset.card_union_of_disjoint (disjoint_partA ω' hij)]
    exact (partA ω' i ∪ partA ω' j).card_le_univ
  · rw [← his, ← hjt, ← card_partB ω' i, ← card_partB ω' j,
      ← Finset.card_union_of_disjoint (disjoint_partB ω' hij)]
    exact (partB ω' i ∪ partB ω' j).card_le_univ

/-- Explicit uniform fiber-average formula for `threeRowProj P Q d i *ᵥ f`. -/
theorem threeRowProj_mulVec_eq_avg {d : Fin 3 → ℤ} (i : Fin 3)
    (f : ThreeRowState P Q d → ℝ) (ω : ThreeRowState P Q d) :
    (threeRowProj P Q d i *ᵥ f) ω =
      ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card : ℝ)⁻¹ *
        ∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i), f ω' := by
  have : Nonempty (ThreeRowState P Q d) := ⟨ω⟩
  rw [threeRowProj_def, ProbabilityTheory.gibbsKernel_mulVec, ProbabilityTheory.blockMass_def]
  have hfil : ∀ g : ThreeRowState P Q d → ℝ,
      (∑ ω' : ThreeRowState P Q d,
        if (partA ω' i, partB ω' i) = (partA ω i, partB ω i) then
          uniformDist (ThreeRowState P Q d) ω' * g ω'
        else 0) =
      (Fintype.card (ThreeRowState P Q d) : ℝ)⁻¹ *
        ∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i), g ω' := fun g ↦ by
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω' _ ↦ by
      simp only [Prod.mk.injEq]; split_ifs <;> simp [uniformDist_apply]
  have hden := hfil (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hden
  rw [hden, hfil f]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ThreeRowState P Q d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hfib_pos : (0 : ℝ) < ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
      partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl, rfl⟩⟩)
  field_simp [hcard_pos.ne', hfib_pos.ne']

/-- Self-projection of a sector generator: `P_i F_{i, s}^{h, g} = F_{i, s}^{h, g}`. -/
theorem threeRowProj_sectorGen_self {d : Fin 3 → ℤ} (ℓ m : ℕ) (i : Fin 3) (s : ℕ)
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    threeRowProj P Q d i *ᵥ sectorGen d ℓ m i s h g = sectorGen d ℓ m i s h g :=
  (mem_rowMeasurableSubspace_iff_threeRowProj_mulVec_eq i _).mp
    (sectorGen_mem_rowMeasurableSubspace ℓ m i s h g)

private lemma sum_fiberAt_sectorGen {d : Fin 3 → ℤ} {ℓ m : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {s t : ℕ} (hfeas : IsFeasibleCount P Q d i s) (ht : 0 ≤ (t : ℤ) + d j)
    (A₀ : Slice P (rowACount d i s)) (B₀ : Slice Q s)
    (h : Slice P ℓ → ℝ) (g : Slice Q m → ℝ) :
    (∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
        partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t),
      sectorGen d ℓ m j t h g ω') =
      (∑ A : Slice P (rowACount d j t),
        if Disjoint A₀.1 A.1 then harmonicLift P ℓ (rowACount d j t) h A else 0) *
      (∑ B : Slice Q t,
        if Disjoint B₀.1 B.1 then harmonicLift Q m t g B else 0) := by
  have h1 : (∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
        partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t),
      sectorGen d ℓ m j t h g ω') =
      ∑ ω' : {ω' : ThreeRowState P Q d //
        partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t},
      harmonicLift P ℓ (rowACount d j t) h
          ⟨partA ω'.1 j, (card_partA ω'.1 j).trans (rowACount_eq_countA ω'.1 ω'.2.2.2)⟩ *
        harmonicLift Q m t g ⟨partB ω'.1 j, (card_partB ω'.1 j).trans ω'.2.2.2⟩ := by
    refine (Finset.sum_bij (fun ω' hω' ↦
        (⟨ω', (Finset.mem_filter.mp hω').2⟩ :
          {ω' : ThreeRowState P Q d //
            partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
      (fun ω' hω' ↦ sectorGen_apply_of_eq h g (Finset.mem_filter.mp hω').2.2.2))
  rw [h1]
  have h2 : (∑ ω' : {ω' : ThreeRowState P Q d //
        partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t},
      harmonicLift P ℓ (rowACount d j t) h
          ⟨partA ω'.1 j, (card_partA ω'.1 j).trans (rowACount_eq_countA ω'.1 ω'.2.2.2)⟩ *
        harmonicLift Q m t g ⟨partB ω'.1 j, (card_partB ω'.1 j).trans ω'.2.2.2⟩) =
      ∑ AB : {A : Slice P (rowACount d j t) // Disjoint A₀.1 A.1} ×
          {B : Slice Q t // Disjoint B₀.1 B.1},
        harmonicLift P ℓ (rowACount d j t) h AB.1.1 * harmonicLift Q m t g AB.2.1 :=
    Fintype.sum_equiv (fiberAtEquiv hij hfeas ht A₀ B₀) _ _ fun _ ↦ rfl
  rw [h2, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  congr 1
  · rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun a _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun a _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- **Equation (`eq:projection-formula`)**: action of `P_i` (`i ≠ j`) on a generator
`F_{j, t}^{h, g}` for an active index `(j, t) ∈ I_{ℓ, m}` and Johnson harmonic `h ∈ H_P^ℓ`,
`g ∈ H_Q^m`. -/
theorem threeRowProj_sectorGen {d : Fin 3 → ℤ} {ℓ m : ℕ} {i : Fin 3}
    (idx_j : ActiveIndex P Q d ℓ m) (hij : i ≠ idx_j.1.1)
    {h : Slice P ℓ → ℝ} (hh : h ∈ johnsonHarmonic P ℓ)
    {g : Slice Q m → ℝ} (hg : g ∈ johnsonHarmonic Q m) :
    threeRowProj P Q d i *ᵥ sectorGen d ℓ m idx_j.1.1 idx_j.1.2.1 h g =
      ∑ idx_i ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = i),
        ((-1 : ℝ) ^ (ℓ + m) * sectorCoeffMatrix P Q d ℓ m idx_i idx_j) •
          sectorGen d ℓ m i idx_i.1.2.1 h g := by
  set j := idx_j.1.1 with hj_def
  set t := idx_j.1.2.1 with ht_def
  funext ω; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let s := countB ω i
  have hfeas_i : IsFeasibleCount P Q d i s := ⟨ω, rfl⟩
  let A₀ : Slice P (rowACount d i s) :=
    ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω rfl)⟩
  let B₀ : Slice Q s := ⟨partB ω i, card_partB ω i⟩
  rw [threeRowProj_mulVec_eq_avg i _ ω]
  have hsum_restrict :
      (∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i), sectorGen d ℓ m j t h g ω') =
      ∑ ω' ∈ Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t),
        sectorGen d ℓ m j t h g ω' := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    by_cases hAB : partA ω' i = partA ω i ∧ partB ω' i = partB ω i
    · by_cases hjt : countB ω' j = t
      · simp [A₀, B₀, hAB, hjt]
      · simp [A₀, B₀, hAB, hjt, sectorGen_apply_of_ne h g hjt]
    · simp only [A₀, B₀, hAB, ↓reduceIte]
      split_ifs with h'
      · exact absurd ⟨h'.1, h'.2.1⟩ hAB
      · rfl
  rw [hsum_restrict]
  by_cases hq : condCountProb P Q d i s j t = 0
  · have hfib_eq : (Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
        partA ω' i = A₀.1 ∧ partB ω' i = B₀.1 ∧ countB ω' j = t)) = ∅ := by
      have hdiv := condCountProb_eq_card_div ω (s := s) rfl j t
      rw [hq] at hdiv
      have hden_pos : (0 : ℝ) < ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
          partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl, rfl⟩⟩)
      exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp
        ((div_eq_zero_iff.mp hdiv.symm).resolve_right hden_pos.ne'))
    rw [hfib_eq, Finset.sum_empty, mul_zero]; symm
    refine Finset.sum_eq_zero fun idx_i hidx_i ↦ ?_
    have hi_eq : idx_i.1.1 = i := (Finset.mem_filter.mp hidx_i).2
    by_cases hs : idx_i.1.2.1 = s
    · rw [sectorCoeffMatrix_apply, hi_eq, hs]
      simp only [← hj_def, ← ht_def, hij, ↓reduceIte, hq, zero_mul, mul_zero]
    · rw [sectorGen_apply_of_ne h g (Ne.symm hs), mul_zero]
  · obtain ⟨hfeas_j, hleP, hleQ⟩ := jointly_feasible_of_condCountProb_ne_zero hij hfeas_i hq
    have ht : 0 ≤ (t : ℤ) + d j := by have := rowACount_sub_eq hfeas_j; omega
    have hMP_pos : (0 : ℝ) < (((Fintype.card P - rowACount d i s).choose
        (rowACount d j t) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hMQ_pos : (0 : ℝ) < (((Fintype.card Q - s).choose t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcard_fib : ((Finset.univ.filter (fun ω' : ThreeRowState P Q d ↦
        partA ω' i = partA ω i ∧ partB ω' i = partB ω i)).card : ℝ) =
        (rowCompletionCount P Q d i s : ℝ) := by
      exact_mod_cast card_fiber_eq_rowCompletionCount hfeas_i A₀ B₀
    have hinv_eq : (rowCompletionCount P Q d i s : ℝ)⁻¹ =
        condCountProb P Q d i s j t *
          (((Fintype.card P - rowACount d i s).choose (rowACount d j t) : ℕ) : ℝ)⁻¹ *
          (((Fintype.card Q - s).choose t : ℕ) : ℝ)⁻¹ := by
      rw [condCountProb_def]
      simp only [hij, ht, ↓reduceIte, Nat.cast_mul, div_eq_mul_inv]
      field_simp [hMP_pos.ne', hMQ_pos.ne']
    rw [hcard_fib, hinv_eq, sum_fiberAt_sectorGen hij hfeas_i ht A₀ B₀ h g]
    have havgP := disjoint_average_harmonicLift hh A₀ (b := rowACount d j t) (by omega)
    have havgQ := disjoint_average_harmonicLift hg B₀ (b := t) (by omega)
    have hLHS : condCountProb P Q d i s j t *
          (((Fintype.card P - rowACount d i s).choose (rowACount d j t) : ℕ) : ℝ)⁻¹ *
          (((Fintype.card Q - s).choose t : ℕ) : ℝ)⁻¹ *
          ((∑ A : Slice P (rowACount d j t),
              if Disjoint A₀.1 A.1 then harmonicLift P ℓ (rowACount d j t) h A else 0) *
            (∑ B : Slice Q t,
              if Disjoint B₀.1 B.1 then harmonicLift Q m t g B else 0)) =
        condCountProb P Q d i s j t *
          ((((Fintype.card P - rowACount d i s).choose (rowACount d j t) : ℕ) : ℝ)⁻¹ *
            ∑ A : Slice P (rowACount d j t),
              if Disjoint A₀.1 A.1 then harmonicLift P ℓ (rowACount d j t) h A else 0) *
          ((((Fintype.card Q - s).choose t : ℕ) : ℝ)⁻¹ *
            ∑ B : Slice Q t,
              if Disjoint B₀.1 B.1 then harmonicLift Q m t g B else 0) := by ring
    rw [hLHS, havgP, havgQ]
    by_cases hact : IsActiveIndex P Q d ℓ m i s
    · have hdescP : (Fintype.card P - rowACount d i s).descFactorial ℓ ≠ 0 :=
        (Nat.descFactorial_pos.mpr (le_min_iff.mp hact.2.1).2).ne'
      have hdescQ : (Fintype.card Q - s).descFactorial m ≠ 0 :=
        (Nat.descFactorial_pos.mpr (le_min_iff.mp hact.2.2).2).ne'
      simp only [hdescP, hdescQ, ↓reduceIte]
      let idx₀ : ActiveIndex P Q d ℓ m :=
        ⟨(i, ⟨s, Nat.lt_succ_of_le (le_card_of_isFeasibleCount hfeas_i)⟩), hact⟩
      symm; rw [Finset.sum_eq_single idx₀]
      · rw [sectorCoeffMatrix_apply, sectorGen_apply_of_eq h g (s := s) rfl]
        simp only [idx₀, ← hj_def, ← ht_def, hij, ↓reduceIte, pow_add]; dsimp only [A₀, B₀]; ring
      · intro idx_i hidx_i hne
        have hi_eq : idx_i.1.1 = i := (Finset.mem_filter.mp hidx_i).2
        have hs_ne : idx_i.1.2.1 ≠ s := fun hs' ↦ hne (Subtype.ext (Prod.ext hi_eq (Fin.ext hs')))
        rw [sectorGen_apply_of_ne h g (Ne.symm hs_ne), mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ idx₀, rfl⟩)).elim
    · have hRHS0 :
          (∑ idx_i ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = i),
            ((-1 : ℝ) ^ (ℓ + m) * sectorCoeffMatrix P Q d ℓ m idx_i idx_j) *
              sectorGen d ℓ m i idx_i.1.2.1 h g ω) = 0 :=
        Finset.sum_eq_zero fun idx_i hidx_i ↦ by
          have hs_ne : idx_i.1.2.1 ≠ s := fun hs' ↦ hact (by
            have h2 := idx_i.2; rwa [(Finset.mem_filter.mp hidx_i).2, hs'] at h2)
          rw [sectorGen_apply_of_ne h g (Ne.symm hs_ne), mul_zero]
      rw [hRHS0]; rw [isActiveIndex_iff] at hact
      have hbad : rowACount d i s < ℓ ∨ Fintype.card P - rowACount d i s < ℓ ∨
          s < m ∨ Fintype.card Q - s < m := by
        by_contra hgood; push Not at hgood
        exact hact ⟨hfeas_i, le_min hgood.1 hgood.2.1, le_min hgood.2.2.1 hgood.2.2.2⟩
      rcases hbad with h1 | h2 | h3 | h4
      · rw [harmonicLift_of_lt h1]; split_ifs <;> simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h2]; simp
      · rw [harmonicLift_of_lt h3]; split_ifs <;> simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h4]; simp

/-- Sum-operator intertwining on harmonic sector generators:
`S F_{j, t}^{h, g} = F_{j, t}^{h, g} + ∑_{(i, s)} (-1)^{ℓ + m} C_{i, s; j, t} F_{i, s}^{h, g}`. -/
theorem threeRowSumOp_sectorGen {d : Fin 3 → ℤ} {ℓ m : ℕ} (idx_j : ActiveIndex P Q d ℓ m)
    {h : Slice P ℓ → ℝ} (hh : h ∈ johnsonHarmonic P ℓ)
    {g : Slice Q m → ℝ} (hg : g ∈ johnsonHarmonic Q m) :
    threeRowSumOp P Q d *ᵥ sectorGen d ℓ m idx_j.1.1 idx_j.1.2.1 h g =
      sectorGen d ℓ m idx_j.1.1 idx_j.1.2.1 h g +
        ∑ idx_i : ActiveIndex P Q d ℓ m,
          ((-1 : ℝ) ^ (ℓ + m) * sectorCoeffMatrix P Q d ℓ m idx_i idx_j) •
            sectorGen d ℓ m idx_i.1.1 idx_i.1.2.1 h g := by
  rw [threeRowSumOp_def, Matrix.sum_mulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ idx_j.1.1), threeRowProj_sectorGen_self]
  congr 1
  have hsum_ne :
      (∑ i ∈ Finset.univ.erase idx_j.1.1,
        threeRowProj P Q d i *ᵥ sectorGen d ℓ m idx_j.1.1 idx_j.1.2.1 h g) =
      ∑ i ∈ Finset.univ.erase idx_j.1.1,
        ∑ idx_i ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = i),
          ((-1 : ℝ) ^ (ℓ + m) * sectorCoeffMatrix P Q d ℓ m idx_i idx_j) •
            sectorGen d ℓ m idx_i.1.1 idx_i.1.2.1 h g :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [threeRowProj_sectorGen idx_j (Finset.ne_of_mem_erase hi) hh hg]
      exact Finset.sum_congr rfl fun idx_i hidx_i ↦ by rw [(Finset.mem_filter.mp hidx_i).2]
  have hzero_same :
      (∑ idx_i ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = idx_j.1.1),
        ((-1 : ℝ) ^ (ℓ + m) * sectorCoeffMatrix P Q d ℓ m idx_i idx_j) •
          sectorGen d ℓ m idx_i.1.1 idx_i.1.2.1 h g) = 0 :=
    Finset.sum_eq_zero fun idx_i hidx_i ↦ by
      rw [sectorCoeffMatrix_eq_zero_of_row_eq P Q d ℓ m (Finset.mem_filter.mp hidx_i).2,
        mul_zero, zero_smul]
  rw [hsum_ne, ← zero_add (∑ i ∈ Finset.univ.erase idx_j.1.1, _), ← hzero_same,
    Finset.add_sum_erase (f := fun i ↦
      ∑ idx_i ∈ Finset.univ.filter (fun idx : ActiveIndex P Q d ℓ m ↦ idx.1.1 = i),
        ((-1 : ℝ) ^ (ℓ + m) * sectorCoeffMatrix P Q d ℓ m idx_i idx_j) •
          sectorGen d ℓ m idx_i.1.1 idx_i.1.2.1 h g) _ (Finset.mem_univ idx_j.1.1),
    ← Finset.sum_biUnion]
  · congr 1; ext idx_i; simp
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

end FiberCombinatorics

/-! ## Part 3: Lemma 5.7 (`lem:sector-decomp`) — Orthogonal Sector Decomposition of `R` -/

section SectorDecomposition

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Every row-`i` measurable function lies in the sum of all harmonic sectors `R_{ℓ, m}`. -/
theorem rowMeasurableSubspace_le_iSup_harmonicSector {d : Fin 3 → ℤ} (i : Fin 3) :
    rowMeasurableSubspace P Q d i ≤
      ⨆ p : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1),
        harmonicSector P Q d p.1.1 p.2.1 := by
  classical
  intro f hf
  let W : Submodule ℝ (ThreeRowState P Q d → ℝ) :=
    ⨆ p : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1),
      harmonicSector P Q d p.1.1 p.2.1
  have hdecomp : f = ∑ s : Fin (Fintype.card Q + 1),
      (fun ω : ThreeRowState P Q d ↦ if countB ω i = s.1 then f ω else 0) := by
    funext ω; simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨countB ω i, Nat.lt_succ_of_le (countB_le_card ω i)⟩]
    · simp
    · exact fun s _ hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hs
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  rw [hdecomp]
  refine Submodule.sum_mem W fun s _ ↦ ?_
  by_cases hfeas : IsFeasibleCount P Q d i s.1
  · let a := rowACount d i s.1
    have ha_le : a ≤ Fintype.card P := rowACount_le_card hfeas
    have hs_le : s.1 ≤ Fintype.card Q := le_card_of_isFeasibleCount hfeas
    let φ : Slice P a → Slice Q s.1 → ℝ := fun A B ↦
      if h : ∃ ω : ThreeRowState P Q d, partA ω i = A.1 ∧ partB ω i = B.1 then
        f h.choose else 0
    have hφ_eq : ∀ (ω : ThreeRowState P Q d) (hb : countB ω i = s.1),
        φ ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hb)⟩
          ⟨partB ω i, (card_partB ω i).trans hb⟩ = f ω := fun ω hb ↦ by
      have hex : ∃ ω' : ThreeRowState P Q d, partA ω' i = partA ω i ∧ partB ω' i = partB ω i :=
        ⟨ω, rfl, rfl⟩
      dsimp only [φ]; simp only [hex, ↓reduceDIte]
      exact mem_rowMeasurableSubspace_iff.mp hf hex.choose ω hex.choose_spec.1 hex.choose_spec.2
    choose hB hhB using fun B₀ : Slice Q s.1 ↦ exists_harmonic_decomp ha_le (fun A ↦ φ A B₀)
    choose gB hgB using fun B₀ : Slice Q s.1 ↦
      exists_harmonic_decomp hs_le (fun B ↦ if B = B₀ then (1 : ℝ) else 0)
    have hblock : (fun ω : ThreeRowState P Q d ↦ if countB ω i = s.1 then f ω else 0) =
        ∑ B₀ : Slice Q s.1, ∑ ℓ : Fin (min a (Fintype.card P - a) + 1),
          ∑ m : Fin (min s.1 (Fintype.card Q - s.1) + 1),
            sectorGen d ℓ.1 m.1 i s.1 (hB B₀ ℓ).1 (gB B₀ m).1 := by
      funext ω; simp only [Finset.sum_apply]
      by_cases hb : countB ω i = s.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, ← hφ_eq ω hb]
        let Aω : Slice P a := ⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hb)⟩
        let Bω : Slice Q s.1 := ⟨partB ω i, (card_partB ω i).trans hb⟩
        have hstep1 : φ Aω Bω =
            ∑ B₀ : Slice Q s.1, φ Aω B₀ * (if Bω = B₀ then (1 : ℝ) else 0) := by
          rw [Finset.sum_eq_single Bω]
          · simp
          · intro B₀ _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hstep1]
        refine Finset.sum_congr rfl fun B₀ _ ↦ ?_
        have h1 := congrFun (hhB B₀) Aω; have h2 := congrFun (hgB B₀) Bω
        simp only [Finset.sum_apply] at h1 h2
        rw [h1, h2, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun m _ ↦
          (sectorGen_apply_of_eq _ _ hb).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]; symm
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ sectorGen_apply_of_ne _ _ hb
    rw [hblock]
    refine Submodule.sum_mem W fun B₀ _ ↦ Submodule.sum_mem W fun ℓ _ ↦
      Submodule.sum_mem W fun m _ ↦ ?_
    have hact : IsActiveIndex P Q d ℓ.1 m.1 i s.1 :=
      ⟨hfeas, Nat.le_of_lt_succ ℓ.2, Nat.le_of_lt_succ m.2⟩
    have hℓ_lt : ℓ.1 < Fintype.card P + 1 := by
      have : ℓ.1 ≤ a := (Nat.le_of_lt_succ ℓ.2).trans (min_le_left _ _); omega
    have hm_lt : m.1 < Fintype.card Q + 1 := by
      have : m.1 ≤ s.1 := (Nat.le_of_lt_succ m.2).trans (min_le_left _ _); omega
    exact Submodule.mem_iSup_of_mem (⟨ℓ.1, hℓ_lt⟩, ⟨m.1, hm_lt⟩)
      (sectorGen_mem_harmonicSector ⟨(i, s), hact⟩ (hB B₀ ℓ).2 (gB B₀ m).2)
  · rw [show (fun ω : ThreeRowState P Q d ↦ if countB ω i = s.1 then f ω else 0) = 0 from
      funext fun ω ↦ ite_eq_right_iff.mpr fun hb ↦ absurd ⟨ω, hb⟩ hfeas]
    exact W.zero_mem

/-- **Lemma 5.7 (Spanning part)**: `R = ∑_{ℓ, m} R_{ℓ, m}`. -/
theorem totalRowSubspace_eq_iSup_harmonicSector (d : Fin 3 → ℤ) :
    totalRowSubspace P Q d =
      ⨆ p : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1),
        harmonicSector P Q d p.1.1 p.2.1 :=
  le_antisymm
    (by
      rw [totalRowSubspace_def]
      exact iSup_le fun i ↦ rowMeasurableSubspace_le_iSup_harmonicSector i)
    (iSup_le fun p ↦ harmonicSector_le_totalRowSubspace d p.1.1 p.2.1)

private lemma l2Inner_sectorGen_same_row {d : Fin 3 → ℤ} {ℓ₁ m₁ ℓ₂ m₂ : ℕ}
    {i : Fin 3} {s t : ℕ} (hne : (ℓ₁, m₁) ≠ (ℓ₂, m₂))
    {h₁ : Slice P ℓ₁ → ℝ} (hh₁ : h₁ ∈ johnsonHarmonic P ℓ₁)
    {g₁ : Slice Q m₁ → ℝ} (hg₁ : g₁ ∈ johnsonHarmonic Q m₁)
    {h₂ : Slice P ℓ₂ → ℝ} (hh₂ : h₂ ∈ johnsonHarmonic P ℓ₂)
    {g₂ : Slice Q m₂ → ℝ} (hg₂ : g₂ ∈ johnsonHarmonic Q m₂) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (sectorGen d ℓ₁ m₁ i s h₁ g₁) (sectorGen d ℓ₂ m₂ i t h₂ g₂) = 0 := by
  by_cases hst : s = t
  · subst hst
    by_cases hfeas : IsFeasibleCount P Q d i s
    · rw [ProbabilityTheory.l2Inner_def]
      have hpull :
          (∑ ω : ThreeRowState P Q d, uniformDist (ThreeRowState P Q d) ω *
              (sectorGen d ℓ₁ m₁ i s h₁ g₁ ω * sectorGen d ℓ₂ m₂ i s h₂ g₂ ω)) =
          (Fintype.card (ThreeRowState P Q d) : ℝ)⁻¹ *
            ∑ ω ∈ Finset.univ.filter (fun ω : ThreeRowState P Q d ↦ countB ω i = s),
              sectorGen d ℓ₁ m₁ i s h₁ g₁ ω * sectorGen d ℓ₂ m₂ i s h₂ g₂ ω := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hb : countB ω i = s
        · simp [hb, uniformDist_apply]
        · simp [hb, sectorGen_apply_of_ne _ _ hb]
      rw [hpull]
      let a := rowACount d i s
      have hpart : (Finset.univ.filter (fun ω : ThreeRowState P Q d ↦ countB ω i = s)) =
          (Finset.univ : Finset (Slice P a × Slice Q s)).biUnion (fun AB ↦
            Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
              partA ω i = AB.1.1 ∧ partB ω i = AB.2.1)) := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hb ↦ ⟨(⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hb)⟩,
            ⟨partB ω i, (card_partB ω i).trans hb⟩), rfl, rfl⟩,
          fun ⟨AB, _, hB⟩ ↦ by rw [← card_partB ω i, hB, AB.2.2]⟩
      have hgroup :
          (∑ ω ∈ Finset.univ.filter (fun ω : ThreeRowState P Q d ↦ countB ω i = s),
            sectorGen d ℓ₁ m₁ i s h₁ g₁ ω * sectorGen d ℓ₂ m₂ i s h₂ g₂ ω) =
          (rowCompletionCount P Q d i s : ℝ) *
            (sliceInner (harmonicLift P ℓ₁ a h₁) (harmonicLift P ℓ₂ a h₂) *
              sliceInner (harmonicLift Q m₁ s g₁) (harmonicLift Q m₂ s g₂)) := by
        rw [hpart, Finset.sum_biUnion]
        · trans ∑ AB : Slice P a × Slice Q s,
              ∑ _ω ∈ Finset.univ.filter (fun ω : ThreeRowState P Q d ↦
                  partA ω i = AB.1.1 ∧ partB ω i = AB.2.1),
                (harmonicLift P ℓ₁ a h₁ AB.1 * harmonicLift Q m₁ s g₁ AB.2) *
                  (harmonicLift P ℓ₂ a h₂ AB.1 * harmonicLift Q m₂ s g₂ AB.2)
          · refine Finset.sum_congr rfl fun AB _ ↦ Finset.sum_congr rfl fun ω hω ↦ ?_
            obtain ⟨_, hA, hB⟩ := Finset.mem_filter.mp hω
            have hb : countB ω i = s := by rw [← card_partB ω i, hB, AB.2.2]
            rw [sectorGen_apply_of_eq h₁ g₁ hb, sectorGen_apply_of_eq h₂ g₂ hb]
            have hSA : (⟨partA ω i, (card_partA ω i).trans (rowACount_eq_countA ω hb)⟩ :
                Slice P a) = AB.1 := Subtype.ext hA
            have hSB : (⟨partB ω i, (card_partB ω i).trans hb⟩ : Slice Q s) = AB.2 :=
              Subtype.ext hB
            rw [hSA, hSB]
          · simp_rw [Finset.sum_const, nsmul_eq_mul,
              fun AB : Slice P a × Slice Q s ↦ card_fiber_eq_rowCompletionCount hfeas AB.1 AB.2,
              ← Finset.mul_sum]
            congr 1
            rw [Fintype.sum_prod_type, sliceInner_def, sliceInner_def, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact fun _ _ _ _ hABne ↦ Finset.disjoint_left.mpr fun _ h₁' h₂' ↦
            hABne (Prod.ext (Subtype.ext ((Finset.mem_filter.mp h₁').2.1.symm.trans
              (Finset.mem_filter.mp h₂').2.1))
              (Subtype.ext ((Finset.mem_filter.mp h₁').2.2.symm.trans
                (Finset.mem_filter.mp h₂').2.2)))
      rw [hgroup]
      by_cases hℓ : ℓ₁ = ℓ₂
      · have hm : m₁ ≠ m₂ := fun hm' ↦ hne (Prod.ext hℓ hm')
        rw [sliceInner_harmonicLift_eq_zero_of_ne hm hg₁ hg₂]; simp
      · rw [sliceInner_harmonicLift_eq_zero_of_ne hℓ hh₁ hh₂]; simp
    · rw [ProbabilityTheory.l2Inner_def]
      exact Finset.sum_eq_zero fun ω _ ↦ by
        simp [sectorGen_apply_of_ne _ _ (fun h' ↦ hfeas ⟨ω, h'⟩)]
  · rw [ProbabilityTheory.l2Inner_def]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hb : countB ω i = s
    · simp [sectorGen_apply_of_ne _ _ (fun h' ↦ hst (hb.symm.trans h'))]
    · simp [sectorGen_apply_of_ne _ _ hb]

private lemma l2Inner_sum_right {S ι : Type*} [Fintype S] (π : S → ℝ) (f : S → ℝ)
    (s : Finset ι) (g : ι → S → ℝ) :
    ProbabilityTheory.l2Inner π f (∑ k ∈ s, g k) =
      ∑ k ∈ s, ProbabilityTheory.l2Inner π f (g k) := by
  simp only [ProbabilityTheory.l2Inner_def, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- **Lemma 5.7 (Orthogonality)**: distinct harmonic sectors `R_{ℓ₁, m₁}` and `R_{ℓ₂, m₂}` are
orthogonal in `L^2(π)`. -/
theorem harmonicSector_orthogonal {d : Fin 3 → ℤ} {ℓ₁ m₁ ℓ₂ m₂ : ℕ}
    (hne : (ℓ₁, m₁) ≠ (ℓ₂, m₂)) {f₁ f₂ : ThreeRowState P Q d → ℝ}
    (hf₁ : f₁ ∈ harmonicSector P Q d ℓ₁ m₁) (hf₂ : f₂ ∈ harmonicSector P Q d ℓ₂ m₂) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d)) f₁ f₂ = 0 := by
  rw [harmonicSector_def] at hf₁ hf₂
  induction hf₁ using Submodule.span_induction with
  | zero => simp [ProbabilityTheory.l2Inner_def]
  | add x y _ _ hx hy => rw [ProbabilityTheory.l2Inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [ProbabilityTheory.l2Inner_smul_left, hx, mul_zero]
  | mem x hx =>
    rcases hx with ⟨idx₁, h₁, hh₁, g₁, hg₁, rfl⟩
    induction hf₂ using Submodule.span_induction with
    | zero => simp [ProbabilityTheory.l2Inner_def]
    | add y z _ _ hy hz =>
      rw [ProbabilityTheory.l2Inner_comm, ProbabilityTheory.l2Inner_add_left,
        ProbabilityTheory.l2Inner_comm _ y, ProbabilityTheory.l2Inner_comm _ z, hy, hz, add_zero]
    | smul c y _ hy =>
      rw [ProbabilityTheory.l2Inner_comm, ProbabilityTheory.l2Inner_smul_left,
        ProbabilityTheory.l2Inner_comm, hy, mul_zero]
    | mem y hy =>
      rcases hy with ⟨idx₂, h₂, hh₂, g₂, hg₂, rfl⟩
      by_cases hij : idx₁.1.1 = idx₂.1.1
      · rw [hij]; exact l2Inner_sectorGen_same_row hne hh₁ hg₁ hh₂ hg₂
      · rw [← threeRowProj_sectorGen_self ℓ₁ m₁ idx₁.1.1 idx₁.1.2.1 h₁ g₁,
          l2Inner_threeRowProj_mulVec, threeRowProj_sectorGen idx₂ hij hh₂ hg₂, l2Inner_sum_right]
        exact Finset.sum_eq_zero fun idx_i _ ↦ by
          rw [ProbabilityTheory.l2Inner_comm, ProbabilityTheory.l2Inner_smul_left,
            ProbabilityTheory.l2Inner_comm, l2Inner_sectorGen_same_row hne hh₁ hg₁ hh₂ hg₂,
            mul_zero]

/-- **Lemma 5.7 (Direct-sum independence)**: the harmonic sectors `R_{ℓ, m}` are independent
subspaces (yielding the orthogonal direct sum `R = ⨁_{ℓ, m}^⊥ R_{ℓ, m}`). -/
theorem iSupIndep_harmonicSector (d : Fin 3 → ℤ) :
    iSupIndep (fun p : Fin (Fintype.card P + 1) × Fin (Fintype.card Q + 1) ↦
      harmonicSector P Q d p.1.1 p.2.1) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum p hp
  by_cases hne : Nonempty (ThreeRowState P Q d)
  · have h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (v p) (∑ q ∈ s, v q) = 0 := by
      rw [hsum]; simp [ProbabilityTheory.l2Inner_def]
    rw [l2Inner_sum_right, Finset.sum_eq_single p] at h0
    · funext ω
      have hpos := uniformDist_pos (ThreeRowState P Q d)
      have hnonneg : ∀ x : ThreeRowState P Q d,
          0 ≤ uniformDist (ThreeRowState P Q d) x * (v p x * v p x) :=
        fun x ↦ mul_nonneg (hpos x).le (mul_self_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnonneg x)).mp
        (by simpa [ProbabilityTheory.l2Inner_def] using h0) ω (Finset.mem_univ ω)
      have hsq : v p ω * v p ω = 0 := (mul_eq_zero.mp hterm).resolve_left (hpos ω).ne'
      exact mul_self_eq_zero.mp hsq
    · intro q hq hqp
      have hpair : (p.1.1, p.2.1) ≠ (q.1.1, q.2.1) := fun h ↦ hqp.symm <|
        Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
      exact harmonicSector_orthogonal hpair (hv p hp) (hv q hq)
    · intro hp'; exact (hp' hp).elim
  · funext ω; exact (hne ⟨ω⟩).elim

/-- **Lemma 5.7 (Invariance under `P_i`)**: each harmonic sector `R_{ℓ, m}` is invariant under
every coordinate conditional expectation projection `threeRowProj P Q d i`. -/
theorem harmonicSector_invariant {d : Fin 3 → ℤ} (ℓ m : ℕ) (i : Fin 3)
    {f : ThreeRowState P Q d → ℝ} (hf : f ∈ harmonicSector P Q d ℓ m) :
    threeRowProj P Q d i *ᵥ f ∈ harmonicSector P Q d ℓ m := by
  rw [harmonicSector_def] at hf ⊢
  induction hf using Submodule.span_induction with
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    rcases hx with ⟨idx, h, hh, g, hg, rfl⟩
    by_cases hij : i = idx.1.1
    · rw [hij, threeRowProj_sectorGen_self]; exact Submodule.subset_span ⟨idx, h, hh, g, hg, rfl⟩
    · rw [threeRowProj_sectorGen idx hij hh hg]
      refine Submodule.sum_mem _ fun idx_i hidx_i ↦ Submodule.smul_mem _ _ ?_
      rw [← (Finset.mem_filter.mp hidx_i).2]
      exact Submodule.subset_span ⟨idx_i, h, hh, g, hg, rfl⟩

/-- Each harmonic sector `R_{ℓ, m}` is invariant under `threeRowSumOp P Q d`. -/
theorem threeRowSumOp_mulVec_mem_harmonicSector {d : Fin 3 → ℤ} (ℓ m : ℕ)
    {f : ThreeRowState P Q d → ℝ} (hf : f ∈ harmonicSector P Q d ℓ m) :
    threeRowSumOp P Q d *ᵥ f ∈ harmonicSector P Q d ℓ m := by
  rw [threeRowSumOp_def, Matrix.sum_mulVec]
  exact Submodule.sum_mem _ fun i _ ↦ harmonicSector_invariant ℓ m i hf

/-- Each harmonic sector `R_{ℓ, m}` is invariant under `threeRowKernel P Q d`. -/
theorem threeRowKernel_mulVec_mem_harmonicSector {d : Fin 3 → ℤ} (ℓ m : ℕ)
    {f : ThreeRowState P Q d → ℝ} (hf : f ∈ harmonicSector P Q d ℓ m) :
    threeRowKernel P Q d *ᵥ f ∈ harmonicSector P Q d ℓ m := by
  rw [threeRowKernel_def, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (threeRowSumOp_mulVec_mem_harmonicSector ℓ m hf)

/-- **Lemma 5.7 (Exact characterization of `R_{0, 0}`)**: the `(0, 0)` harmonic sector equals the
additive scalar count sector `R_{0, 0} = ∑_{i=1}^3 L^2(|B_i|)`. -/
theorem harmonicSector_zero_zero_eq (d : Fin 3 → ℤ) :
    harmonicSector P Q d 0 0 = ⨆ i : Fin 3, rowCountSubspace P Q d i := by
  apply le_antisymm
  · rw [harmonicSector_def, Submodule.span_le]
    rintro f ⟨idx, h, _, g, _, rfl⟩
    refine Submodule.mem_iSup_of_mem idx.1.1 ?_
    rw [mem_rowCountSubspace_iff]
    intro ω₁ ω₂ hB
    simp only [sectorGen_apply, hB]
    split_ifs
    · simp only [harmonicLift_zero]
    · rfl
  · refine iSup_le fun i f hf ↦ ?_
    let idxSet : Finset (ActiveIndex P Q d 0 0) :=
      Finset.univ.filter (fun idx : ActiveIndex P Q d 0 0 ↦ idx.1.1 = i)
    let coeff : ActiveIndex P Q d 0 0 → ℝ := fun idx ↦
      f (Classical.choose ((isFeasibleCount_iff P Q d idx.1.1 idx.1.2.1).mp idx.2.1))
    have hfeq : f = ∑ idx ∈ idxSet, coeff idx •
        sectorGen d 0 0 idx.1.1 idx.1.2.1 (fun _ ↦ 1) (fun _ ↦ 1) := by
      funext ω
      have hact : IsActiveIndex P Q d 0 0 i (countB ω i) :=
        ⟨isFeasibleCount_countB ω i, Nat.zero_le _, Nat.zero_le _⟩
      let idx₀ : ActiveIndex P Q d 0 0 :=
        ⟨(i, ⟨countB ω i, Nat.lt_succ_of_le (countB_le_card ω i)⟩), hact⟩
      rw [Finset.sum_apply, Finset.sum_eq_single idx₀]
      · simp only [Pi.smul_apply, smul_eq_mul, sectorGen_apply, idx₀, ↓reduceDIte,
          harmonicLift_zero, mul_one, coeff]
        exact mem_rowCountSubspace_iff.mp hf ω _
          (Classical.choose_spec
            ((isFeasibleCount_iff P Q d i (countB ω i)).mp hact.1)).symm
      · intro idx hidx hne
        have hi : idx.1.1 = i := (Finset.mem_filter.mp hidx).2
        have hs_ne : countB ω idx.1.1 ≠ idx.1.2.1 := by
          intro hs
          apply hne
          apply Subtype.ext
          exact Prod.ext hi (Fin.ext (by rw [← hs, hi]))
        simp only [Pi.smul_apply, smul_eq_mul, sectorGen_apply_of_ne _ _ hs_ne, mul_zero]
      · intro hnot
        simp [idxSet, idx₀] at hnot
    rw [hfeq]
    refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
    exact sectorGen_mem_harmonicSector idx (by simp) (by simp)

/-- **Lemma 5.7 (Scalar count sector)**: every function in `R_{0, 0}` is count-dependent, i.e.,
factors through `countShift : ThreeRowState P Q d → Simplex3 (countShiftTotal P Q d)`. -/
theorem harmonicSector_zero_zero_le_countDependent {d : Fin 3 → ℤ}
    {f : ThreeRowState P Q d → ℝ} (hf : f ∈ harmonicSector P Q d 0 0) :
    ∃ g : Simplex3 (countShiftTotal P Q d) → ℝ, f = g ∘ countShift := by
  rw [harmonicSector_def] at hf
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, rfl⟩
  | add x y _ _ hx hy => rcases hx with ⟨gx, rfl⟩; rcases hy with ⟨gy, rfl⟩; exact ⟨gx + gy, rfl⟩
  | smul c x _ hx => rcases hx with ⟨gx, rfl⟩; exact ⟨c • gx, rfl⟩
  | mem x hx =>
    rcases hx with ⟨idx, h, _, g, _, rfl⟩
    refine ⟨fun y ↦ if y.1 idx.1.1 + (-d idx.1.1).toNat = idx.1.2.1 then
        h ⟨∅, Finset.card_empty⟩ * g ⟨∅, Finset.card_empty⟩ else 0, ?_⟩
    funext ω; simp only [Function.comp_apply, sectorGen_apply]
    have hcnt : (countShift ω).1 idx.1.1 + (-d idx.1.1).toNat = countB ω idx.1.1 := by
      have := countA_sub_countB ω idx.1.1; rw [countShift_apply]; omega
    rw [hcnt]
    by_cases hb : countB ω idx.1.1 = idx.1.2.1
    · simp only [hb, ↓reduceDIte, ↓reduceIte, harmonicLift_zero]
    · simp only [hb, ↓reduceDIte, ↓reduceIte]

end SectorDecomposition

end Papers.arxiv_2606_22636

end

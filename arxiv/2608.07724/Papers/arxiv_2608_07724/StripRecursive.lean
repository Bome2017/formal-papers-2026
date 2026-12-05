module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioanna Evtushevskaya-Konovalova, Alexander
   Tiskin, "Communication-efficient parallel Bruhat decomposition", arXiv:2608.07724,
   https://arxiv.org/abs/2608.07724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2608_07724.Defs
public import Papers.arxiv_2608_07724.BlockRecursive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strip-Recursive Bruhat / $LEU$ Decomposition (Sections 5.2 and 5.3)

This module formalizes Section 5.2 (antidiagonal strips, Lemmas 3 and 4, `main.tex:568-596`) and
Section 5.3 (the strip-recursive reduction scheme, `main.tex:598-608`) of Evtushevskaya-Konovalova
and Tiskin (`arXiv:2608.07724`).

## Main definitions

- `PrefixPivotsCleared`: invariant stating that every pivot row and every pivot column of `A` in
  the prefix $[0, k)$ vanishes throughout the target strip $[k, k + m)$.
- `FixesPrefixPivots`: invariant stating that `L` (resp. `U`) agrees with the identity matrix on
  both the row and column of every prefix pivot row (resp. column) of `A` in $[0, k)$.
- `stripReductionBSPSchedule`: explicit 6-superstep 3-layer staircase BSP schedule realizing
  Lemma 3 in parallel with $W = O(n_0^3)$, $H = O(n_0^2)$, and $S = O(1)$ (`main.tex:573-580`).

## Main results

- `lowerBandTrunc_mul_upperBandTrunc_eq_on_strip`: bandwidth-truncation theorem showing that under
  `FixesPrefixPivots k A L U`, truncating `L` and `U` to bandwidth `m - 1` preserves `L * A * U`
  verbatim on the entire prefix $[0, k + m)$ (`main.tex:574, 601-607`).
- `lemma3_strip_reduction_banded`, `antidiag_three_layer_blocks`,
  `lemma3_strip_reduction_bsp_cost`, `lemma3_strip_reduction_isBigO`: **Lemma 3**
  (`main.tex:573-580`), algebraic banded reduction of a strip of width $n_0$ using bandwidth
  $n_0 - 1 \le n_0$ factors together with its conflict-free 3-layer parallel BSP schedule.
- `lemma4_strip_pivot_elimination_halfOpen`, `lemma4_strip_pivot_elimination`: **Lemma 4**
  (`main.tex:583-596`), unit lower- and upper-banded elimination of bandwidth $\le 2m$ clearing all
  pivot rows and columns of the reduced strip from the next disjoint consecutive strip.
- `stripRecursiveReduce_spec`, `stripRecursive_full_LEU`,
  `stripRecursive_full_bruhat_of_isUnit`: **Section 5.3** (`main.tex:598-608`), correctness of
  strip-recursive reduction on arbitrary strips and full $n \times n$ matrices.
- `counterexample_lemma3_horizontal_block_interference`, `counterexample_lemma4_overlap`,
  `counterexample_lemma4_oneshot_L`: compiling Case-1 counterexamples documenting the proof and
  boundary discrepancies at `main.tex:578, 584, 588`.
-/

public section

namespace Papers.arxiv_2608_07724

open Matrix Finset Asymptotics Filter

/-! ### Private Strip Accessor Helpers -/

private lemma stripHO_mk {n a m : ℕ} {i j : Fin n}
    (h1 : a ≤ i.val + j.val) (h2 : i.val + j.val < a + m) : InStripHalfOpen a m i j :=
  (inStripHalfOpen_iff a m i j).2 ⟨h1, h2⟩

private lemma stripHO_le {n a m : ℕ} {i j : Fin n} (h : InStripHalfOpen a m i j) :
    a ≤ i.val + j.val :=
  ((inStripHalfOpen_iff a m i j).1 h).1

private lemma stripHO_lt {n a m : ℕ} {i j : Fin n} (h : InStripHalfOpen a m i j) :
    i.val + j.val < a + m :=
  ((inStripHalfOpen_iff a m i j).1 h).2

private lemma strip_le {n a b : ℕ} {i j : Fin n} (h : InStrip a b i j) :
    a ≤ i.val + j.val :=
  ((inStrip_iff a b i j).1 h).1

private lemma strip_ub {n a b : ℕ} {i j : Fin n} (h : InStrip a b i j) :
    i.val + j.val ≤ b :=
  ((inStrip_iff a b i j).1 h).2

private lemma redHO_entry {n a m : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStripHalfOpenReduced a m A)
    {i j : Fin n} (hij : InStripHalfOpen a m i j) : A i j = 0 ∨ A i j = 1 :=
  ((isStripHalfOpenReduced_iff a m A).1 h).1 i j hij

private lemma redHO_row {n a m : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStripHalfOpenReduced a m A)
    {i j₁ j₂ : Fin n} (h₁ : InStripHalfOpen a m i j₁) (h₂ : InStripHalfOpen a m i j₂)
    (a₁ : A i j₁ ≠ 0) (a₂ : A i j₂ ≠ 0) : j₁ = j₂ :=
  ((isStripHalfOpenReduced_iff a m A).1 h).2.1 i j₁ j₂ h₁ h₂ a₁ a₂

private lemma redHO_col {n a m : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStripHalfOpenReduced a m A)
    {i₁ i₂ j : Fin n} (h₁ : InStripHalfOpen a m i₁ j) (h₂ : InStripHalfOpen a m i₂ j)
    (a₁ : A i₁ j ≠ 0) (a₂ : A i₂ j ≠ 0) : i₁ = i₂ :=
  ((isStripHalfOpenReduced_iff a m A).1 h).2.2 i₁ i₂ j h₁ h₂ a₁ a₂

/-! ### Prefix-Strip Invariants and Bandwidth Truncation -/

/-- Row `i` contains a nonzero entry of `A` in the prefix $[0, k)$. -/
def HasPrefixRowPivot {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) : Prop :=
  ∃ j : Fin n, i.val + j.val < k ∧ A i j ≠ 0

/-- Column `j` contains a nonzero entry of `A` in the prefix $[0, k)$. -/
def HasPrefixColPivot {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) : Prop :=
  ∃ i : Fin n, i.val + j.val < k ∧ A i j ≠ 0

lemma hasPrefixRowPivot_iff {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    HasPrefixRowPivot k A i ↔ ∃ j : Fin n, i.val + j.val < k ∧ A i j ≠ 0 :=
  Iff.rfl

lemma hasPrefixColPivot_iff {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    HasPrefixColPivot k A j ↔ ∃ i : Fin n, i.val + j.val < k ∧ A i j ≠ 0 :=
  Iff.rfl

/-- Every pivot row and every pivot column of `A` in the prefix $[0, k)$ vanishes throughout the
half-open strip $[k, k + m)$. -/
def PrefixPivotsCleared {n : ℕ} {R : Type*} [Zero R] (k m : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, HasPrefixRowPivot k A i → InStripHalfOpen k m i j → A i j = 0) ∧
  (∀ i j, HasPrefixColPivot k A j → InStripHalfOpen k m i j → A i j = 0)

lemma prefixPivotsCleared_iff {n : ℕ} {R : Type*} [Zero R] (k m : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    PrefixPivotsCleared k m A ↔
      (∀ i j, HasPrefixRowPivot k A i → InStripHalfOpen k m i j → A i j = 0) ∧
      (∀ i j, HasPrefixColPivot k A j → InStripHalfOpen k m i j → A i j = 0) :=
  Iff.rfl

lemma PrefixPivotsCleared.mono_width {n : ℕ} {R : Type*} [Zero R] {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {A : Matrix (Fin n) (Fin n) R} (h : PrefixPivotsCleared k m₂ A) :
    PrefixPivotsCleared k m₁ A :=
  ⟨fun i j hi hij ↦ h.1 i j hi
      (stripHO_mk (stripHO_le hij) (lt_of_lt_of_le (stripHO_lt hij) (Nat.add_le_add_left hm k))),
   fun i j hj hij ↦ h.2 i j hj
      (stripHO_mk (stripHO_le hij) (lt_of_lt_of_le (stripHO_lt hij) (Nat.add_le_add_left hm k)))⟩

lemma prefixPivotsCleared_zero {n : ℕ} {R : Type*} [Zero R] (m : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : PrefixPivotsCleared 0 m A :=
  ⟨fun _ _ ⟨_, h, _⟩ _ ↦ (Nat.not_lt_zero _ h).elim,
   fun _ _ ⟨_, h, _⟩ _ ↦ (Nat.not_lt_zero _ h).elim⟩

/-- `L` and `U` act as the identity on both the row and column of every prefix pivot row (resp.
prefix pivot column) of `A` in $[0, k)$. -/
def FixesPrefixPivots {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ)
    (A L U : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ r, HasPrefixRowPivot k A r → ∀ a, L a r = (1 : Matrix (Fin n) (Fin n) R) a r) ∧
  (∀ r, HasPrefixRowPivot k A r → ∀ c, L r c = (1 : Matrix (Fin n) (Fin n) R) r c) ∧
  (∀ s, HasPrefixColPivot k A s → ∀ b, U s b = (1 : Matrix (Fin n) (Fin n) R) s b) ∧
  (∀ s, HasPrefixColPivot k A s → ∀ a, U a s = (1 : Matrix (Fin n) (Fin n) R) a s)

lemma fixesPrefixPivots_iff {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ)
    (A L U : Matrix (Fin n) (Fin n) R) :
    FixesPrefixPivots k A L U ↔
      (∀ r, HasPrefixRowPivot k A r → ∀ a, L a r = (1 : Matrix (Fin n) (Fin n) R) a r) ∧
      (∀ r, HasPrefixRowPivot k A r → ∀ c, L r c = (1 : Matrix (Fin n) (Fin n) R) r c) ∧
      (∀ s, HasPrefixColPivot k A s → ∀ b, U s b = (1 : Matrix (Fin n) (Fin n) R) s b) ∧
      (∀ s, HasPrefixColPivot k A s → ∀ a, U a s = (1 : Matrix (Fin n) (Fin n) R) a s) :=
  Iff.rfl

lemma fixesPrefixPivots_one {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : FixesPrefixPivots k A 1 1 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

lemma fixesPrefixPivots_of_eq_on_prefix {n : ℕ} {R : Type*} [Zero R] [One R] {k : ℕ}
    {A B L U : Matrix (Fin n) (Fin n) R}
    (heq : ∀ i j, i.val + j.val < k → A i j = B i j)
    (h : FixesPrefixPivots k A L U) : FixesPrefixPivots k B L U := by
  have hrow : ∀ r, HasPrefixRowPivot k B r → HasPrefixRowPivot k A r := fun r ⟨j, hj, hne⟩ ↦
    ⟨j, hj, by rwa [heq r j hj]⟩
  have hcol : ∀ s, HasPrefixColPivot k B s → HasPrefixColPivot k A s := fun s ⟨i, hi, hne⟩ ↦
    ⟨i, hi, by rwa [heq i s hi]⟩
  exact ⟨fun r hr ↦ h.1 r (hrow r hr), fun r hr ↦ h.2.1 r (hrow r hr),
    fun s hs ↦ h.2.2.1 s (hcol s hs), fun s hs ↦ h.2.2.2 s (hcol s hs)⟩

lemma fixesPrefixPivots_mono_prefix {n : ℕ} {R : Type*} [Zero R] [One R] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {A L U : Matrix (Fin n) (Fin n) R} (h : FixesPrefixPivots k₂ A L U) :
    FixesPrefixPivots k₁ A L U :=
  ⟨fun r ⟨j, hj, hne⟩ ↦ h.1 r ⟨j, lt_of_lt_of_le hj hk, hne⟩,
   fun r ⟨j, hj, hne⟩ ↦ h.2.1 r ⟨j, lt_of_lt_of_le hj hk, hne⟩,
   fun s ⟨i, hi, hne⟩ ↦ h.2.2.1 s ⟨i, lt_of_lt_of_le hi hk, hne⟩,
   fun s ⟨i, hi, hne⟩ ↦ h.2.2.2 s ⟨i, lt_of_lt_of_le hi hk, hne⟩⟩

lemma fixesPrefixPivots_mul {n : ℕ} {R : Type*} [Semiring R] {k : ℕ}
    {A L₁ L₂ U₁ U₂ : Matrix (Fin n) (Fin n) R}
    (h1 : FixesPrefixPivots k A L₁ U₁) (h2 : FixesPrefixPivots k A L₂ U₂) :
    FixesPrefixPivots k A (L₂ * L₁) (U₁ * U₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr a
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [h1.1 r hr r, Matrix.one_apply_eq, mul_one, h2.1 r hr a]
    · intro x _ hxr; rw [h1.1 r hr x, Matrix.one_apply_ne hxr, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · intro r hr c
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [h2.2.1 r hr r, Matrix.one_apply_eq, one_mul, h1.2.1 r hr c]
    · intro x _ hxr; rw [h2.2.1 r hr x, Matrix.one_apply_ne hxr.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · intro s hs b
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · rw [h1.2.2.1 s hs s, Matrix.one_apply_eq, one_mul, h2.2.2.1 s hs b]
    · intro x _ hxs; rw [h1.2.2.1 s hs x, Matrix.one_apply_ne hxs.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ s)).elim
  · intro s hs a
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · rw [h2.2.2.2 s hs s, Matrix.one_apply_eq, mul_one, h1.2.2.2 s hs a]
    · intro x _ hxs; rw [h2.2.2.2 s hs x, Matrix.one_apply_ne hxs, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ s)).elim

lemma fixesPrefixPivots_trunc {n : ℕ} {R : Type*} [Zero R] [One R] {k bL bU : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R} (h : FixesPrefixPivots k A L U) :
    FixesPrefixPivots k A (lowerBandTrunc bL L) (upperBandTrunc bU U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr a
    rw [lowerBandTrunc_apply, h.1 r hr a]
    by_cases har : a = r
    · subst har; simp
    · simp [Matrix.one_apply_ne har]
  · intro r hr c
    rw [lowerBandTrunc_apply, h.2.1 r hr c]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.one_apply_ne hrc]
  · intro s hs b
    rw [upperBandTrunc_apply, h.2.2.1 s hs b]
    by_cases hsb : s = b
    · subst hsb; simp
    · simp [Matrix.one_apply_ne hsb]
  · intro s hs a
    rw [upperBandTrunc_apply, h.2.2.2 s hs a]
    by_cases has : a = s
    · subst has; simp
    · simp [Matrix.one_apply_ne has]

private lemma mul_left_right_apply {n : ℕ} {R : Type*} [Semiring R]
    (L A U : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (L * A * U) i j = ∑ r : Fin n, ∑ s : Fin n, L i r * A r s * U s j := by
  rw [Matrix.mul_apply]
  have h1 : ∀ s : Fin n, (L * A) i s * U s j = ∑ r : Fin n, L i r * A r s * U s j := fun s ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]

/-- Any lower-triangular `L` and upper-triangular `U` satisfying `FixesPrefixPivots k A L U`
preserve `A` verbatim on the entire prefix $[0, k)$. -/
theorem mul_eq_on_prefix_of_fixesPrefixPivots {n : ℕ} {R : Type*} [Semiring R] {k : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R}
    (hLt : L.IsLowerTriangular) (hUt : U.IsUpperTriangular)
    (hfix : FixesPrefixPivots k A L U)
    {i j : Fin n} (hij : i.val + j.val < k) :
    (L * A * U) i j = A i j := by
  rw [mul_left_right_apply]
  have hterm : ∀ r s : Fin n, L i r * A r s * U s j =
      if r = i ∧ s = j then A i j else 0 := by
    intro r s
    by_cases hA : A r s = 0
    · split_ifs with hrs
      · rcases hrs with ⟨rfl, rfl⟩; simp [hA]
      · simp [hA]
    · by_cases hri : i < r
      · have hL0 : L i r = 0 := hLt hri
        have hne : ¬ (r = i ∧ s = j) := fun h ↦ (ne_of_gt hri) h.1
        simp [hL0, hne]
      · by_cases hsj : j < s
        · have hU0 : U s j = 0 := hUt hsj
          have hne : ¬ (r = i ∧ s = j) := fun h ↦ (ne_of_gt hsj) h.2
          simp [hU0, hne]
        · have hrs_lt : r.val + s.val < k := by
            have h1 : r.val ≤ i.val := not_lt.1 hri
            have h2 : s.val ≤ j.val := not_lt.1 hsj
            omega
          have hLr : L i r = (1 : Matrix (Fin n) (Fin n) R) i r := hfix.1 r ⟨s, hrs_lt, hA⟩ i
          have hUs : U s j = (1 : Matrix (Fin n) (Fin n) R) s j := hfix.2.2.1 s ⟨r, hrs_lt, hA⟩ j
          rw [hLr, hUs]
          by_cases hreq : r = i
          · subst hreq
            by_cases hseq : s = j
            · subst hseq; simp
            · simp [Matrix.one_apply_ne hseq, hseq]
          · simp [Matrix.one_apply_ne (Ne.symm hreq), hreq]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  · intro r _ hri
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hri]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Under `FixesPrefixPivots k A L U` and `PrefixPivotsCleared k m A`, multiplying by lower-
triangular `L` and upper-triangular `U` preserves `PrefixPivotsCleared k m`. -/
theorem prefixPivotsCleared_mul_of_fixesPrefixPivots {n : ℕ} {R : Type*} [Semiring R] {k m : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R}
    (hLt : L.IsLowerTriangular) (hUt : U.IsUpperTriangular)
    (hfix : FixesPrefixPivots k A L U) (hclr : PrefixPivotsCleared k m A) :
    PrefixPivotsCleared k m (L * A * U) := by
  have hpre : ∀ i j, i.val + j.val < k → (L * A * U) i j = A i j :=
    fun i j hij ↦ mul_eq_on_prefix_of_fixesPrefixPivots hLt hUt hfix hij
  have hrow_eq : ∀ i, HasPrefixRowPivot k (L * A * U) i → HasPrefixRowPivot k A i :=
    fun i ⟨j, hj, hne⟩ ↦ ⟨j, hj, by rwa [← hpre i j hj]⟩
  have hcol_eq : ∀ j, HasPrefixColPivot k (L * A * U) j → HasPrefixColPivot k A j :=
    fun j ⟨i, hi, hne⟩ ↦ ⟨i, hi, by rwa [← hpre i j hi]⟩
  refine ⟨?_, ?_⟩
  · intro i j hi hij
    have hiA := hrow_eq i hi
    have hij1 := stripHO_le hij
    have hij2 := stripHO_lt hij
    rw [mul_left_right_apply]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hri : r = i
    · subst hri
      by_cases hsj : j < s
      · simp [hUt hsj]
      · have hsj' : s.val ≤ j.val := not_lt.1 hsj
        by_cases hlt : r.val + s.val < k
        · by_cases hA : A r s = 0
          · simp [hA]
          · have hUs : U s j = (1 : Matrix (Fin n) (Fin n) R) s j :=
              hfix.2.2.1 s ⟨r, hlt, hA⟩ j
            have hne : s ≠ j := by
              intro h; subst h; exact Nat.not_lt.2 hij1 hlt
            simp [hUs, Matrix.one_apply_ne hne]
        · have hin : InStripHalfOpen k m r s := stripHO_mk (not_lt.1 hlt) (by omega)
          simp [hclr.1 r s hiA hin]
    · rw [hfix.2.1 i hiA r, Matrix.one_apply_ne (Ne.symm hri), zero_mul, zero_mul]
  · intro i j hj hij
    have hjA := hcol_eq j hj
    have hij1 := stripHO_le hij
    have hij2 := stripHO_lt hij
    rw [mul_left_right_apply]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsj : s = j
    · subst hsj
      by_cases hri : i < r
      · simp [hLt hri]
      · have hri' : r.val ≤ i.val := not_lt.1 hri
        by_cases hlt : r.val + s.val < k
        · by_cases hA : A r s = 0
          · simp [hA]
          · have hLr : L i r = (1 : Matrix (Fin n) (Fin n) R) i r :=
              hfix.1 r ⟨s, hlt, hA⟩ i
            have hne : i ≠ r := by
              intro h; subst h; exact Nat.not_lt.2 hij1 hlt
            simp [hLr, Matrix.one_apply_ne hne]
        · have hin : InStripHalfOpen k m r s := stripHO_mk (not_lt.1 hlt) (by omega)
          simp [hclr.2 r s hjA hin]
    · rw [hfix.2.2.2 j hjA s, Matrix.one_apply_ne hsj, mul_zero]

/-- **Bandwidth Truncation Theorem** (`main.tex:574, 601-607`): under `FixesPrefixPivots k A L U`
with `m ≥ 1`, truncating `L` and `U` to bandwidth `m - 1` preserves `L * A * U` verbatim on the
entire prefix $[0, k + m)$. -/
theorem lowerBandTrunc_mul_upperBandTrunc_eq_on_strip {n : ℕ} {R : Type*} [Semiring R] {k m : ℕ}
    {A L U : Matrix (Fin n) (Fin n) R}
    (hLt : L.IsLowerTriangular) (hUt : U.IsUpperTriangular)
    (hfix : FixesPrefixPivots k A L U)
    {i j : Fin n} (hij : i.val + j.val < k + m) :
    (lowerBandTrunc (m - 1) L * A * upperBandTrunc (m - 1) U) i j = (L * A * U) i j := by
  rw [mul_left_right_apply, mul_left_right_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hA : A r s = 0
  · simp [hA]
  · by_cases hri : i < r
    · have hL0 : L i r = 0 := hLt hri
      have hLt0 : lowerBandTrunc (m - 1) L i r = 0 :=
        (isLowerBanded_lowerBandTrunc (m - 1) L).isLowerTriangular hri
      simp [hL0, hLt0]
    · by_cases hsj : j < s
      · have hU0 : U s j = 0 := hUt hsj
        have hUt0 : upperBandTrunc (m - 1) U s j = 0 :=
          (isUpperBanded_upperBandTrunc (m - 1) U).isUpperTriangular hsj
        simp [hU0, hUt0]
      · have hri' : r.val ≤ i.val := not_lt.1 hri
        have hsj' : s.val ≤ j.val := not_lt.1 hsj
        by_cases hpre : r.val + s.val < k
        · have hLr : L i r = (1 : Matrix (Fin n) (Fin n) R) i r := hfix.1 r ⟨s, hpre, hA⟩ i
          have hUs : U s j = (1 : Matrix (Fin n) (Fin n) R) s j := hfix.2.2.1 s ⟨r, hpre, hA⟩ j
          have htr := fixesPrefixPivots_trunc (bL := m - 1) (bU := m - 1) hfix
          have hLtr : lowerBandTrunc (m - 1) L i r = (1 : Matrix (Fin n) (Fin n) R) i r :=
            htr.1 r ⟨s, hpre, hA⟩ i
          have hUtr : upperBandTrunc (m - 1) U s j = (1 : Matrix (Fin n) (Fin n) R) s j :=
            htr.2.2.1 s ⟨r, hpre, hA⟩ j
          rw [hLr, hUs, hLtr, hUtr]
        · have hge : k ≤ r.val + s.val := not_lt.1 hpre
          have hdiffL : i.val - r.val ≤ m - 1 := by omega
          have hdiffU : j.val - s.val ≤ m - 1 := by omega
          rw [lowerBandTrunc_apply, upperBandTrunc_apply]
          simp [hri', hdiffL, hsj', hdiffU]

/-! ### Section 5.2 Lemma 3: Banded Strip Reduction and Parallel BSP (`main.tex:573-580`) -/

/-- Mask `A` to the half-open antidiagonal strip $[k, k + m)$. -/
def stripMask {n : ℕ} {R : Type*} [Zero R] (k m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if k ≤ i.val + j.val ∧ i.val + j.val < k + m then A i j else 0

lemma stripMask_apply {n : ℕ} {R : Type*} [Zero R] (k m : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    stripMask k m A i j = if k ≤ i.val + j.val ∧ i.val + j.val < k + m then A i j else 0 := by
  rfl

/-- **Lemma 3 (Algebraic Banded Strip Reduction)** (`main.tex:573-580`):
if `A` is reduced on $[0, k)$ and all prefix pivot rows/columns of $[0, k)$ vanish on $[k, k + n₀)$,
then there exist nonsingular lower-banded `L` and upper-banded `U` of bandwidth `n₀ - 1 ≤ n₀`
fixing all prefix pivots, preserving $[0, k)$ verbatim, and reducing $[0, k + n₀)$. -/
theorem lemma3_strip_reduction_banded {n k n₀ : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K)
    (hpre : IsStripHalfOpenReduced 0 k A)
    (hclr : PrefixPivotsCleared k n₀ A) :
    ∃ L U : Matrix (Fin n) (Fin n) K,
      IsUnit L ∧ IsLowerBanded (n₀ - 1) L ∧
      IsUnit U ∧ IsUpperBanded (n₀ - 1) U ∧
      FixesPrefixPivots k A L U ∧
      (∀ i j, i.val + j.val < k → (L * A * U) i j = A i j) ∧
      IsStripHalfOpenReduced 0 (k + n₀) (L * A * U) := by
  classical
  cases n₀ with
  | zero =>
    refine ⟨1, 1, isUnit_one, isLowerBanded_one 0, isUnit_one, isUpperBanded_one 0,
      fixesPrefixPivots_one k A, fun i j _ ↦ by simp, by simpa using hpre⟩
  | succ m =>
    let AS := stripMask k (m + 1) A
    obtain ⟨L₀, E₀, U₀, hS⟩ := exists_isStrongLeftRightLEU AS
    rcases (isStrongLeftRightLEU_iff AS L₀ E₀ U₀).1 hS with
      ⟨hLEU, hL₀row, hU₀col⟩
    rcases (isLeftRightLEU_iff AS L₀ E₀ U₀).1 hLEU with
      ⟨hL₀u, hL₀t, hU₀u, hU₀t, hE₀, hEq₀, _, hzr, hzc, hL₀n, hU₀n⟩
    have hAS_zero_row : ∀ r, HasPrefixRowPivot k A r → IsZeroRow AS r := by
      intro r hr
      rw [isZeroRow_iff]
      intro j
      change stripMask k (m + 1) A r j = 0
      rw [stripMask_apply]
      split_ifs with hij
      · exact hclr.1 r j hr (stripHO_mk hij.1 hij.2)
      · rfl
    have hAS_zero_col : ∀ s, HasPrefixColPivot k A s → IsZeroCol AS s := by
      intro s hs
      rw [isZeroCol_iff]
      intro i
      change stripMask k (m + 1) A i s = 0
      rw [stripMask_apply]
      split_ifs with hij
      · exact hclr.2 i s hs (stripHO_mk hij.1 hij.2)
      · rfl
    have hfix₀ : FixesPrefixPivots k A L₀ U₀ :=
      ⟨fun r hr ↦ hL₀n r (hzr r (hAS_zero_row r hr)),
       fun r hr ↦ hL₀row r (hAS_zero_row r hr),
       fun s hs ↦ hU₀n s (hzc s (hAS_zero_col s hs)),
       fun s hs ↦ hU₀col s (hAS_zero_col s hs)⟩
    let L := lowerBandTrunc m L₀
    let U := upperBandTrunc m U₀
    have hLu : IsUnit L := isUnit_lowerBandTrunc m hL₀u hL₀t
    have hLb : IsLowerBanded m L := isLowerBanded_lowerBandTrunc m L₀
    have hUu : IsUnit U := isUnit_upperBandTrunc m hU₀u hU₀t
    have hUb : IsUpperBanded m U := isUpperBanded_upperBandTrunc m U₀
    have hfix : FixesPrefixPivots k A L U := fixesPrefixPivots_trunc hfix₀
    have hEq_pre : ∀ i j, i.val + j.val < k → (L * A * U) i j = A i j :=
      fun i j hij ↦ mul_eq_on_prefix_of_fixesPrefixPivots hLb.isLowerTriangular
        hUb.isUpperTriangular hfix hij
    have hEq_strip : ∀ i j, InStripHalfOpen k (m + 1) i j → (L * A * U) i j = E₀ i j := by
      intro i j hij
      have hij1 := stripHO_le hij
      have hij2 := stripHO_lt hij
      have htr := lowerBandTrunc_mul_upperBandTrunc_eq_on_strip (k := k) (m := m + 1)
        hL₀t hU₀t hfix₀ hij2
      change (L * A * U) i j = (L₀ * A * U₀) i j at htr
      rw [htr, ← hEq₀, mul_left_right_apply, mul_left_right_apply]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hri : i < r
      · simp [hL₀t hri]
      · by_cases hsj : j < s
        · simp [hU₀t hsj]
        · have hri' : r.val ≤ i.val := not_lt.1 hri
          have hsj' : s.val ≤ j.val := not_lt.1 hsj
          by_cases hlt : r.val + s.val < k
          · have hAS0 : AS r s = 0 := by
              change stripMask k (m + 1) A r s = 0
              rw [stripMask_apply]
              exact ite_eq_right fun h ↦ (Nat.not_le.2 hlt h.1).elim
            rw [hAS0, mul_zero, zero_mul]
            by_cases hA : A r s = 0
            · simp [hA]
            · have hLr : L₀ i r = (1 : Matrix (Fin n) (Fin n) K) i r :=
                hfix₀.1 r ⟨s, hlt, hA⟩ i
              have hUs : U₀ s j = (1 : Matrix (Fin n) (Fin n) K) s j :=
                hfix₀.2.2.1 s ⟨r, hlt, hA⟩ j
              have hne : i ≠ r ∨ s ≠ j := by
                by_contra h
                push Not at h
                rcases h with ⟨rfl, rfl⟩
                exact Nat.not_lt.2 hij1 hlt
              rcases hne with hne | hne
              · simp [hLr, Matrix.one_apply_ne hne]
              · simp [hUs, Matrix.one_apply_ne hne]
          · have hge : k ≤ r.val + s.val := not_lt.1 hlt
            have hlt2 : r.val + s.val < k + (m + 1) := by omega
            simp [AS, stripMask_apply, hge, hlt2]
    have hE₀_zero_of_pre_row : ∀ i j, HasPrefixRowPivot k A i → E₀ i j = 0 :=
      fun i j hi ↦ (isZeroRow_iff _ _).1 (hzr i (hAS_zero_row i hi)) j
    have hE₀_zero_of_pre_col : ∀ i j, HasPrefixColPivot k A j → E₀ i j = 0 :=
      fun i j hj ↦ (isZeroCol_iff _ _).1 (hzc j (hAS_zero_col j hj)) i
    have hred : IsStripHalfOpenReduced 0 (k + (m + 1)) (L * A * U) := by
      rw [isStripHalfOpenReduced_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        have hij2 := stripHO_lt hij
        by_cases hlt : i.val + j.val < k
        · rw [hEq_pre i j hlt]
          exact redHO_entry hpre (stripHO_mk (Nat.zero_le _) (by omega))
        · have hin : InStripHalfOpen k (m + 1) i j := stripHO_mk (not_lt.1 hlt) (by omega)
          rw [hEq_strip i j hin]; exact hE₀.entry_eq_zero_or_one i j
      · intro i j₁ j₂ hij₁ hij₂ h₁ h₂
        have hlt1_b := stripHO_lt hij₁
        have hlt2_b := stripHO_lt hij₂
        by_cases hlt₁ : i.val + j₁.val < k <;> by_cases hlt₂ : i.val + j₂.val < k
        · rw [hEq_pre i j₁ hlt₁] at h₁; rw [hEq_pre i j₂ hlt₂] at h₂
          exact redHO_row hpre (stripHO_mk (Nat.zero_le _) (by omega))
            (stripHO_mk (Nat.zero_le _) (by omega)) h₁ h₂
        · rw [hEq_pre i j₁ hlt₁] at h₁
          have hin₂ : InStripHalfOpen k (m + 1) i j₂ := stripHO_mk (not_lt.1 hlt₂) (by omega)
          rw [hEq_strip i j₂ hin₂] at h₂
          exact (h₂ (hE₀_zero_of_pre_row i j₂ ⟨j₁, hlt₁, h₁⟩)).elim
        · rw [hEq_pre i j₂ hlt₂] at h₂
          have hin₁ : InStripHalfOpen k (m + 1) i j₁ := stripHO_mk (not_lt.1 hlt₁) (by omega)
          rw [hEq_strip i j₁ hin₁] at h₁
          exact (h₁ (hE₀_zero_of_pre_row i j₁ ⟨j₂, hlt₂, h₂⟩)).elim
        · have hin₁ : InStripHalfOpen k (m + 1) i j₁ := stripHO_mk (not_lt.1 hlt₁) (by omega)
          have hin₂ : InStripHalfOpen k (m + 1) i j₂ := stripHO_mk (not_lt.1 hlt₂) (by omega)
          rw [hEq_strip i j₁ hin₁] at h₁; rw [hEq_strip i j₂ hin₂] at h₂
          exact hE₀.row_unique h₁ h₂
      · intro i₁ i₂ j hij₁ hij₂ h₁ h₂
        have hlt1_b := stripHO_lt hij₁
        have hlt2_b := stripHO_lt hij₂
        by_cases hlt₁ : i₁.val + j.val < k <;> by_cases hlt₂ : i₂.val + j.val < k
        · rw [hEq_pre i₁ j hlt₁] at h₁; rw [hEq_pre i₂ j hlt₂] at h₂
          exact redHO_col hpre (stripHO_mk (Nat.zero_le _) (by omega))
            (stripHO_mk (Nat.zero_le _) (by omega)) h₁ h₂
        · rw [hEq_pre i₁ j hlt₁] at h₁
          have hin₂ : InStripHalfOpen k (m + 1) i₂ j := stripHO_mk (not_lt.1 hlt₂) (by omega)
          rw [hEq_strip i₂ j hin₂] at h₂
          exact (h₂ (hE₀_zero_of_pre_col i₂ j ⟨i₁, hlt₁, h₁⟩)).elim
        · rw [hEq_pre i₂ j hlt₂] at h₂
          have hin₁ : InStripHalfOpen k (m + 1) i₁ j := stripHO_mk (not_lt.1 hlt₁) (by omega)
          rw [hEq_strip i₁ j hin₁] at h₁
          exact (h₁ (hE₀_zero_of_pre_col i₁ j ⟨i₂, hlt₂, h₂⟩)).elim
        · have hin₁ : InStripHalfOpen k (m + 1) i₁ j := stripHO_mk (not_lt.1 hlt₁) (by omega)
          have hin₂ : InStripHalfOpen k (m + 1) i₂ j := stripHO_mk (not_lt.1 hlt₂) (by omega)
          rw [hEq_strip i₁ j hin₁] at h₁; rw [hEq_strip i₂ j hin₂] at h₂
          exact hE₀.col_unique h₁ h₂
    exact ⟨L, U, hLu, by simpa using hLb, hUu, by simpa using hUb, hfix, hEq_pre, hred⟩

/-- **Three-Layer Staircase Disjointness** (repaired parallel geometry for Lemma 3):
partitioning indices into $n_0$-blocks (`b(i) = i / n₀`, `c(j) = j / n₀`), every entry `(i, j)` in
the antidiagonal strip $[k, k + n_0)$ belongs to one of at most three diagonal block layers
`b(i) + c(j) ∈ {q - 1, q, q + 1}` (where `q = k / n₀`), and distinct blocks within the same layer
are simultaneously row-disjoint and column-disjoint (conflict-free parallel execution on at most
`⌈n / n₀⌉` processors). -/
theorem antidiag_three_layer_blocks {n k n₀ : ℕ} (hn₀ : 0 < n₀) :
    let q := k / n₀
    (∀ i j : Fin n, InStripHalfOpen k n₀ i j →
      i.val / n₀ + j.val / n₀ + 1 = q ∨
      i.val / n₀ + j.val / n₀ = q ∨
      i.val / n₀ + j.val / n₀ = q + 1) ∧
    (∀ s b₁ b₂ c₁ c₂ : ℕ, b₁ + c₁ = s → b₂ + c₂ = s → (b₁ ≠ b₂ ∨ c₁ ≠ c₂) →
      b₁ ≠ b₂ ∧ c₁ ≠ c₂) := by
  intro q
  constructor
  · intro i j hij
    have hi := Nat.div_add_mod i.val n₀
    have hj := Nat.div_add_mod j.val n₀
    have hk := Nat.div_add_mod k n₀
    have him := Nat.mod_lt i.val hn₀
    have hjm := Nat.mod_lt j.val hn₀
    have hkm := Nat.mod_lt k hn₀
    have h1 := stripHO_le hij
    have h2 := stripHO_lt hij
    dsimp only [q]
    have hlo : n₀ * (k / n₀) < n₀ * (i.val / n₀ + j.val / n₀ + 2) := by
      rw [mul_add, mul_add, mul_two]; omega
    have hhi : n₀ * (i.val / n₀ + j.val / n₀) < n₀ * (k / n₀ + 2) := by
      rw [mul_add, mul_add, mul_two]; omega
    have hlo' : k / n₀ < i.val / n₀ + j.val / n₀ + 2 := Nat.lt_of_mul_lt_mul_left hlo
    have hhi' : i.val / n₀ + j.val / n₀ < k / n₀ + 2 := Nat.lt_of_mul_lt_mul_left hhi
    omega
  · intro s b₁ b₂ c₁ c₂ h1 h2 hne
    omega

/-- Explicit 6-superstep 3-layer staircase BSP schedule for Lemma 3 (`main.tex:573-580`):
on $p$ processors with $p \ge \lceil n / n_0 \rceil$ (each processor handles at most one
$n_0 \times n_0$ block per layer), each of the 3 conflict-free diagonal layers performs one
sequential $n_0 \times n_0$ reduction superstep ($2 n_0^3$ work, $n_0^2$ communication) followed by
one neighbor-update superstep ($2 n_0^3$ work, $2 n_0^2$ communication). -/
@[expose] def stripReductionBSPSchedule (n₀ p : ℕ) : BSPSchedule p where
  supersteps := 6
  compCost := fun _ _ ↦ (2 : ℝ) * (n₀ : ℝ) ^ 3
  commCost := fun _ _ ↦ (2 : ℝ) * (n₀ : ℝ) ^ 2
  compCost_nonneg := fun _ _ ↦ by positivity
  commCost_nonneg := fun _ _ ↦ by positivity

/-- **Lemma 3 (BSP Complexity Bounds)** (`main.tex:574`):
`stripReductionBSPSchedule n₀ p` achieves $W \le 12 n_0^3$, $H \le 12 n_0^2$, and $S = 6$. -/
theorem lemma3_strip_reduction_bsp_cost {n₀ p : ℕ} (hp : 0 < p) :
    (stripReductionBSPSchedule n₀ p).totalWork hp ≤ 12 * (n₀ : ℝ) ^ 3 ∧
    (stripReductionBSPSchedule n₀ p).totalComm hp ≤ 12 * (n₀ : ℝ) ^ 2 ∧
    (stripReductionBSPSchedule n₀ p).supersteps = 6 := by
  let s := stripReductionBSPSchedule n₀ p
  refine ⟨?_, ?_, rfl⟩
  · have hsum : s.totalWork hp = ∑ k : Fin 6, s.stepWork hp k :=
      BSPSchedule.totalWork_eq_sum hp s
    rw [show (stripReductionBSPSchedule n₀ p).totalWork hp = ∑ k : Fin 6, s.stepWork hp k from hsum]
    calc (∑ k : Fin 6, s.stepWork hp k)
        ≤ ∑ _ : Fin 6, (2 * (n₀ : ℝ) ^ 3) :=
          Finset.sum_le_sum fun k _ ↦ BSPSchedule.stepWork_le hp s k fun _ ↦ le_rfl
      _ = 12 * (n₀ : ℝ) ^ 3 := by simp; ring
  · have hsum : s.totalComm hp = ∑ k : Fin 6, s.stepComm hp k :=
      BSPSchedule.totalComm_eq_sum hp s
    rw [show (stripReductionBSPSchedule n₀ p).totalComm hp = ∑ k : Fin 6, s.stepComm hp k from hsum]
    calc (∑ k : Fin 6, s.stepComm hp k)
        ≤ ∑ _ : Fin 6, (2 * (n₀ : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ BSPSchedule.stepComm_le hp s k fun _ ↦ le_rfl
      _ = 12 * (n₀ : ℝ) ^ 2 := by simp; ring

/-- Asymptotic `IsBigO` formulation of Lemma 3 (`main.tex:574`):
$W = O(n_0^3)$, $H = O(n_0^2)$, $S = O(1)$ uniformly over all $n_0 \in \mathbb{N}$ and $p \ge 1$. -/
theorem lemma3_strip_reduction_isBigO :
    let D := { x : ℕ × ℕ // 0 < x.2 }
    ((fun x : D ↦ (stripReductionBSPSchedule x.1.1 x.1.2).totalWork x.2) =O[⊤]
      (fun x : D ↦ (x.1.1 : ℝ) ^ 3)) ∧
    ((fun x : D ↦ (stripReductionBSPSchedule x.1.1 x.1.2).totalComm x.2) =O[⊤]
      (fun x : D ↦ (x.1.1 : ℝ) ^ 2)) ∧
    ((fun x : D ↦ ((stripReductionBSPSchedule x.1.1 x.1.2).supersteps : ℝ)) =O[⊤]
      (fun _ : D ↦ (1 : ℝ))) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 12 (Filter.eventually_top.2 fun x ↦ ?_)
    rw [Real.norm_of_nonneg (BSPSchedule.totalWork_nonneg _ _),
      Real.norm_of_nonneg (by positivity)]
    exact (lemma3_strip_reduction_bsp_cost x.2).1
  · refine Asymptotics.IsBigO.of_bound 12 (Filter.eventually_top.2 fun x ↦ ?_)
    rw [Real.norm_of_nonneg (BSPSchedule.totalComm_nonneg _ _),
      Real.norm_of_nonneg (by positivity)]
    exact (lemma3_strip_reduction_bsp_cost x.2).2.1
  · refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_top.2 fun x ↦ ?_)
    simp [(lemma3_strip_reduction_bsp_cost x.2).2.2]

/-! ### Section 5.2 Lemma 4: Banded Pivot Elimination (`main.tex:583-596`) -/

/-- Downward unit-triangular elimination coefficients for row `r` eliminating all pivot columns of
`A` in $S_1 = [k, k + m_1)$ from $S_2 = [k + m_1, k + m_1 + m_2)$. -/
private noncomputable def leftElimRow {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (k m₁ m₂ : ℕ) (A : Matrix (Fin n) (Fin n) K) (r : Fin n) : ℕ → K
  | 0 => 1
  | d + 1 =>
      if hlt : d + 1 ≤ r.val then
        if hpiv : ∃ j : Fin n,
            (k ≤ (r.val - (d + 1)) + j.val ∧ (r.val - (d + 1)) + j.val < k + m₁) ∧
            A ⟨r.val - (d + 1), by have := r.isLt; omega⟩ j ≠ 0 then
          if k + m₁ ≤ r.val + (Classical.choose hpiv).val ∧
             r.val + (Classical.choose hpiv).val < k + m₁ + m₂ then
            -(A r (Classical.choose hpiv) + ∑ t : Fin d,
              leftElimRow k m₁ m₂ A r (t.val + 1) *
                A ⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ (Classical.choose hpiv))
          else 0
        else 0
      else 0
termination_by d => d
decreasing_by
  exact Nat.succ_lt_succ t.isLt

/-- Unit lower-triangular matrix built from `leftElimRow`. -/
private noncomputable def leftElimMatrix {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (k m₁ m₂ : ℕ) (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r i ↦ if i.val ≤ r.val then leftElimRow k m₁ m₂ A r (r.val - i.val) else 0

private lemma leftElimMatrix_diag {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (k m₁ m₂ : ℕ) (A : Matrix (Fin n) (Fin n) K) (r : Fin n) :
    leftElimMatrix k m₁ m₂ A r r = 1 := by
  simp [leftElimMatrix, leftElimRow]

private lemma leftElimRow_eq_zero_of_row_zero_on_S2 {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {k m₁ m₂ : ℕ} {A : Matrix (Fin n) (Fin n) K} {r : Fin n}
    (hr : ∀ j : Fin n, InStripHalfOpen (k + m₁) m₂ r j → A r j = 0)
    (d : ℕ) (hd : 0 < d) :
    leftElimRow k m₁ m₂ A r d = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => exact (Nat.lt_irrefl 0 hd).elim
    | succ d =>
      rw [leftElimRow]
      split_ifs with hlt hpiv hin
      · have hA0 : A r (Classical.choose hpiv) = 0 := hr _ (stripHO_mk hin.1 hin.2)
        have hsum : ∑ t : Fin d,
            leftElimRow k m₁ m₂ A r (t.val + 1) *
              A ⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ (Classical.choose hpiv) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            rw [ih (t.val + 1) (Nat.succ_lt_succ t.isLt) (Nat.succ_pos _), zero_mul]
        rw [hA0, hsum, add_zero, neg_zero]
      · rfl
      · rfl
      · rfl

private lemma leftElimMatrix_isLowerBanded {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (k m₁ m₂ : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    IsLowerBanded (m₁ + m₂ - 1) (leftElimMatrix k m₁ m₂ A) := by
  rw [isLowerBanded_iff]
  intro r i hne
  simp only [leftElimMatrix, Matrix.of_apply] at hne
  by_cases hir : i.val ≤ r.val
  · simp only [hir, ↓reduceIte] at hne
    refine ⟨hir, ?_⟩
    by_cases heq : r.val = i.val
    · omega
    · obtain ⟨d, hd⟩ : ∃ d, r.val - i.val = d + 1 := ⟨r.val - i.val - 1, by omega⟩
      rw [hd, leftElimRow] at hne
      have hlt : d + 1 ≤ r.val := by omega
      simp only [hlt, ↓reduceDIte] at hne
      split_ifs at hne with hpiv hin
      · set j₀ := Classical.choose hpiv
        have hj₀ := (Classical.choose_spec hpiv).1
        have h1 : k ≤ r.val - (d + 1) + j₀.val := hj₀.1
        have h2 : r.val + j₀.val < k + m₁ + m₂ := hin.2
        omega
      · exact (hne rfl).elim
      · exact (hne rfl).elim
  · simp only [hir, ↓reduceIte] at hne; exact (hne rfl).elim

private lemma leftElimMatrix_isUnit {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (k m₁ m₂ : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    IsUnit (leftElimMatrix k m₁ m₂ A) := by
  have htri := (leftElimMatrix_isLowerBanded k m₁ m₂ A).isLowerTriangular
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
  intro i
  rw [Matrix.diag_apply, leftElimMatrix_diag]
  exact one_ne_zero

private lemma leftElimMatrix_col_of_prefixPivot {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {k m₁ m₂ : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hpre : IsStripHalfOpenReduced 0 (k + m₁) A)
    {i : Fin n} (hi : HasPrefixRowPivot k A i) (r : Fin n) :
    leftElimMatrix k m₁ m₂ A r i = (1 : Matrix (Fin n) (Fin n) K) r i := by
  by_cases hri : r = i
  · subst hri; simp [leftElimMatrix_diag]
  · rw [Matrix.one_apply_ne hri]
    simp only [leftElimMatrix, Matrix.of_apply]
    split_ifs with hir
    · obtain ⟨d, hd⟩ : ∃ d, r.val - i.val = d + 1 := ⟨r.val - i.val - 1, by omega⟩
      rw [hd, leftElimRow]
      have hlt : d + 1 ≤ r.val := by omega
      simp only [hlt, ↓reduceDIte]
      have hi_eq : (⟨r.val - (d + 1), by have := r.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      have hnopiv : ¬ ∃ j : Fin n,
          (k ≤ (r.val - (d + 1)) + j.val ∧ (r.val - (d + 1)) + j.val < k + m₁) ∧
          A ⟨r.val - (d + 1), by have := r.isLt; omega⟩ j ≠ 0 := by
        rintro ⟨j, hj, hne⟩
        have hval : r.val - (d + 1) = i.val := by omega
        rw [hi_eq] at hne
        rw [hval] at hj
        rcases hi with ⟨j₁, hj₁, hne₁⟩
        have heq := redHO_row hpre (stripHO_mk (Nat.zero_le _) (by omega))
          (stripHO_mk (Nat.zero_le _) (by omega)) hne₁ hne
        subst heq
        exact Nat.not_lt.2 hj.1 hj₁
      simp [hnopiv]
    · rfl

private lemma leftElimMatrix_row_of_zero_on_S2 {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {k m₁ m₂ : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {r : Fin n} (hr : ∀ j : Fin n, InStripHalfOpen (k + m₁) m₂ r j → A r j = 0) (c : Fin n) :
    leftElimMatrix k m₁ m₂ A r c = (1 : Matrix (Fin n) (Fin n) K) r c := by
  by_cases hrc : r = c
  · subst hrc; simp [leftElimMatrix_diag]
  · rw [Matrix.one_apply_ne hrc]
    simp only [leftElimMatrix, Matrix.of_apply]
    split_ifs with hcr
    · exact leftElimRow_eq_zero_of_row_zero_on_S2 hr (r.val - c.val) (by omega)
    · rfl

private lemma leftElimMatrix_mul_eq_on_prefix {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {k m₁ m₂ : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hpre : IsStripHalfOpenReduced 0 (k + m₁) A)
    {r c : Fin n} (hrc : r.val + c.val < k + m₁) :
    (leftElimMatrix k m₁ m₂ A * A) r c = A r c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [leftElimMatrix_diag, one_mul]
  · intro i _ hir
    by_cases hL : leftElimMatrix k m₁ m₂ A r i = 0
    · simp [hL]
    · have hi_le : i.val ≤ r.val :=
        ((isLowerBanded_iff _ _).1 (leftElimMatrix_isLowerBanded k m₁ m₂ A) r i hL).1
      have hi_lt : i.val < r.val := Nat.lt_of_le_of_ne hi_le (fun h ↦ hir (Fin.ext h))
      obtain ⟨d, hd⟩ : ∃ d, r.val - i.val = d + 1 := ⟨r.val - i.val - 1, by omega⟩
      simp only [leftElimMatrix, Matrix.of_apply, hi_le, ↓reduceIte, hd] at hL
      rw [leftElimRow] at hL
      have hlt : d + 1 ≤ r.val := by omega
      simp only [hlt, ↓reduceDIte] at hL
      split_ifs at hL with hpiv hin
      · let j₀ : Fin n := Classical.choose hpiv
        have hj₀ :
            (k ≤ (r.val - (d + 1)) + j₀.val ∧ (r.val - (d + 1)) + j₀.val < k + m₁) ∧
            A ⟨r.val - (d + 1), by have := r.isLt; omega⟩ j₀ ≠ 0 :=
          Classical.choose_spec hpiv
        have hi_eq : (⟨r.val - (d + 1), by have := r.isLt; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp only; omega)
        have hval : r.val - (d + 1) = i.val := by omega
        rw [hi_eq, hval] at hj₀
        have hA0 : A i c = 0 := by
          by_contra hAc
          have heq := redHO_row hpre
            (stripHO_mk (Nat.zero_le _) (by have := hj₀.1.2; omega))
            (stripHO_mk (Nat.zero_le _) (by omega))
            hj₀.2 hAc
          subst heq
          exact Nat.not_lt.2 hin.1 hrc
        simp [hA0]
      · exact (hL rfl).elim
      · exact (hL rfl).elim
  · intro hm; exact (hm (Finset.mem_univ r)).elim

private lemma leftElimMatrix_mul_zero_on_S1_pivot_col {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {k m₁ m₂ : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hpre : IsStripHalfOpenReduced 0 (k + m₁) A)
    {i₀ j₀ r : Fin n}
    (hpiv₀ : InStripHalfOpen k m₁ i₀ j₀) (hA₀ : A i₀ j₀ ≠ 0)
    (hr : InStripHalfOpen (k + m₁) m₂ r j₀) :
    (leftElimMatrix k m₁ m₂ A * A) r j₀ = 0 := by
  have hpiv1 := stripHO_le hpiv₀
  have hpiv2 := stripHO_lt hpiv₀
  have hr1 := stripHO_le hr
  have hr2 := stripHO_lt hr
  have hi₀_lt_r : i₀.val < r.val := by omega
  obtain ⟨d, hd⟩ : ∃ d, r.val - i₀.val = d + 1 := ⟨r.val - i₀.val - 1, by omega⟩
  have hL_i₀ : leftElimMatrix k m₁ m₂ A r i₀ =
      -(A r j₀ + ∑ t : Fin d,
        leftElimMatrix k m₁ m₂ A r ⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ *
          A ⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ j₀) := by
    have hle : i₀.val ≤ r.val := hi₀_lt_r.le
    simp only [leftElimMatrix, Matrix.of_apply, hle, ↓reduceIte, hd]
    rw [leftElimRow]
    have hlt : d + 1 ≤ r.val := by omega
    simp only [hlt, ↓reduceDIte]
    have hi_eq : (⟨r.val - (d + 1), by have := r.isLt; omega⟩ : Fin n) = i₀ :=
      Fin.ext (by dsimp only; omega)
    split_ifs with hex hin
    · have hch : Classical.choose hex = j₀ := by
        let j₁ : Fin n := Classical.choose hex
        have hspec :
            (k ≤ (r.val - (d + 1)) + j₁.val ∧ (r.val - (d + 1)) + j₁.val < k + m₁) ∧
            A ⟨r.val - (d + 1), by have := r.isLt; omega⟩ j₁ ≠ 0 :=
          Classical.choose_spec hex
        have hval : r.val - (d + 1) = i₀.val := by omega
        rw [hi_eq, hval] at hspec
        exact redHO_row hpre (stripHO_mk (Nat.zero_le _) (by omega))
          (stripHO_mk (Nat.zero_le _) (by omega)) hspec.2 hA₀
      rw [hch]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have htle : r.val - (t.val + 1) ≤ r.val := Nat.sub_le _ _
      have hsub : r.val - (r.val - (t.val + 1)) = t.val + 1 := by omega
      simp [htle, hsub]
    · have hch : Classical.choose hex = j₀ := by
        let j₁ : Fin n := Classical.choose hex
        have hspec :
            (k ≤ (r.val - (d + 1)) + j₁.val ∧ (r.val - (d + 1)) + j₁.val < k + m₁) ∧
            A ⟨r.val - (d + 1), by have := r.isLt; omega⟩ j₁ ≠ 0 :=
          Classical.choose_spec hex
        have hval : r.val - (d + 1) = i₀.val := by omega
        rw [hi_eq, hval] at hspec
        exact redHO_row hpre (stripHO_mk (Nat.zero_le _) (by omega))
          (stripHO_mk (Nat.zero_le _) (by omega)) hspec.2 hA₀
      rw [hch] at hin
      exact (hin ⟨hr1, hr2⟩).elim
    · have hval : r.val - (d + 1) = i₀.val := by omega
      exact (hex ⟨j₀, by rw [hval]; exact ⟨hpiv1, hpiv2⟩, hi_eq.symm ▸ hA₀⟩).elim
  have hAi₀_one : A i₀ j₀ = 1 :=
    (redHO_entry hpre (stripHO_mk (Nat.zero_le _) (by omega))).resolve_left hA₀
  rw [Matrix.mul_apply]
  have hsplit : (∑ s : Fin n, leftElimMatrix k m₁ m₂ A r s * A s j₀) =
      A r j₀ + leftElimMatrix k m₁ m₂ A r i₀ * A i₀ j₀ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ i₀.val < s.val ∧ s.val < r.val),
        leftElimMatrix k m₁ m₂ A r s * A s j₀ := by
    have hfilt : (∑ s : Fin n, leftElimMatrix k m₁ m₂ A r s * A s j₀) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦
          s = r ∨ s = i₀ ∨ (i₀.val < s.val ∧ s.val < r.val)),
          leftElimMatrix k m₁ m₂ A r s * A s j₀ := by
      refine (Finset.sum_filter_of_ne ?_).symm
      intro s _ hne
      by_cases hsr : s = r
      · exact Or.inl hsr
      · by_cases hsi : s = i₀
        · exact Or.inr (Or.inl hsi)
        · have hsle : s.val ≤ r.val :=
            ((isLowerBanded_iff _ _).1 (leftElimMatrix_isLowerBanded k m₁ m₂ A) r s
              (fun h ↦ hne (by simp [h]))).1
          have hslt : s.val < r.val := Nat.lt_of_le_of_ne hsle (fun h ↦ hsr (Fin.ext h))
          have hgt : i₀.val < s.val := by
            by_contra hle
            have hs_lt_i₀ : s.val < i₀.val :=
              Nat.lt_of_le_of_ne (not_lt.1 hle) (fun h ↦ hsi (Fin.ext h))
            have hAs0 : A s j₀ = 0 := by
              by_contra hAs
              exact hsi (redHO_col hpre (stripHO_mk (Nat.zero_le _) (by omega))
                (stripHO_mk (Nat.zero_le _) (by omega)) hAs hA₀)
            exact hne (by simp [hAs0])
          exact Or.inr (Or.inr ⟨hgt, hslt⟩)
    rw [hfilt]
    have hS : Finset.univ.filter (fun s : Fin n ↦
        s = r ∨ s = i₀ ∨ (i₀.val < s.val ∧ s.val < r.val)) =
      insert r (insert i₀ (Finset.univ.filter (fun s : Fin n ↦
        i₀.val < s.val ∧ s.val < r.val))) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [hS, Finset.sum_insert, Finset.sum_insert]
    · rw [leftElimMatrix_diag, one_mul, add_assoc]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      push Not
      exact ⟨Fin.ne_of_gt hi₀_lt_r, fun _ ↦ le_rfl⟩
  have hmid : (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ i₀.val < s.val ∧ s.val < r.val),
        leftElimMatrix k m₁ m₂ A r s * A s j₀) =
      ∑ t : Fin d,
        leftElimMatrix k m₁ m₂ A r ⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ *
          A ⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ j₀ := by
    symm
    refine Finset.sum_nbij
      (fun t : Fin d ↦ (⟨r.val - (t.val + 1), by have := r.isLt; omega⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro t₁ _ t₂ _ heq
      have hv : r.val - (t₁.val + 1) = r.val - (t₂.val + 1) := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨⟨r.val - s.val - 1, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Fin.ext (by dsimp only; omega)⟩
    · intro _ _; rfl
  rw [hsplit, hmid, hL_i₀, hAi₀_one, mul_one]
  ring

private lemma leftElimMatrix_mul_preserves_prefix_col_zero {n : ℕ} {K : Type*} [Field K]
    [DecidableEq K]
    {k m₁ m₂ : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hpre : IsStripHalfOpenReduced 0 (k + m₁) A)
    (hclr : PrefixPivotsCleared k (m₁ + m₂) A)
    {r j : Fin n} (hj : HasPrefixColPivot k A j) (hrj : InStripHalfOpen (k + m₁) m₂ r j) :
    (leftElimMatrix k m₁ m₂ A * A) r j = 0 := by
  have hrj1 := stripHO_le hrj
  have hrj2 := stripHO_lt hrj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hL : leftElimMatrix k m₁ m₂ A r i = 0
  · simp [hL]
  · have hir : i.val ≤ r.val :=
      ((isLowerBanded_iff _ _).1 (leftElimMatrix_isLowerBanded k m₁ m₂ A) r i hL).1
    by_cases hlt : i.val + j.val < k
    · rcases hj with ⟨i₁, hi₁, hne₁⟩
      have hAi0 : A i j = 0 := by
        by_contra hAi
        have heq : i = i₁ :=
          redHO_col hpre (stripHO_mk (Nat.zero_le _) (by omega))
            (stripHO_mk (Nat.zero_le _) (by omega)) hAi hne₁
        subst heq
        have hcol := leftElimMatrix_col_of_prefixPivot (m₁ := m₁) (m₂ := m₂) hpre ⟨j, hi₁, hne₁⟩ r
        have hne : r ≠ i := by intro h; subst h; exact Nat.not_lt.2 hrj1 (by omega)
        rw [Matrix.one_apply_ne hne] at hcol
        exact hL hcol
      simp [hAi0]
    · have hin : InStripHalfOpen k (m₁ + m₂) i j := stripHO_mk (not_lt.1 hlt) (by omega)
      simp [hclr.2 i j hj hin]

/-- **Lemma 4 (Half-Open Disjoint Strip Pivot Elimination)** (`main.tex:583-596`):
given `A` reduced on $[0, k + m_1)$ with `PrefixPivotsCleared k (m₁ + m₂) A`, there exist unit
lower-banded `L` and unit upper-banded `U` of bandwidth `m₁ + m₂ - 1` (hence $\le m_1 + m_2$)
fixing all prefix pivots of $[0, k)$, preserving $[0, k + m_1)$ verbatim, and clearing all pivot
rows and columns of $[0, k + m_1)$ throughout $[k + m_1, k + m_1 + m_2)$. -/
theorem lemma4_strip_pivot_elimination_halfOpen {n k m₁ m₂ : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K)
    (hpre : IsStripHalfOpenReduced 0 (k + m₁) A)
    (hclr : PrefixPivotsCleared k (m₁ + m₂) A) :
    ∃ L U : Matrix (Fin n) (Fin n) K,
      IsUnit L ∧ IsLowerBanded (m₁ + m₂ - 1) L ∧
      IsUnit U ∧ IsUpperBanded (m₁ + m₂ - 1) U ∧
      FixesPrefixPivots k A L U ∧
      (∀ i j, i.val + j.val < k + m₁ → (L * A * U) i j = A i j) ∧
      PrefixPivotsCleared (k + m₁) m₂ (L * A * U) := by
  classical
  let L := leftElimMatrix k m₁ m₂ A
  let B := L * A
  have hLu : IsUnit L := leftElimMatrix_isUnit k m₁ m₂ A
  have hLb : IsLowerBanded (m₁ + m₂ - 1) L := leftElimMatrix_isLowerBanded k m₁ m₂ A
  have hB_pre : ∀ i j, i.val + j.val < k + m₁ → B i j = A i j :=
    fun i j hij ↦ leftElimMatrix_mul_eq_on_prefix hpre hij
  have hB_red : IsStripHalfOpenReduced 0 (k + m₁) B := by
    rw [isStripHalfOpenReduced_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j₁ j₂ hij₁ hij₂ h₁ h₂ ↦ ?_,
      fun i₁ i₂ j hij₁ hij₂ h₁ h₂ ↦ ?_⟩
    · rw [hB_pre i j (by have := stripHO_lt hij; omega)]; exact redHO_entry hpre hij
    · rw [hB_pre i j₁ (by have := stripHO_lt hij₁; omega)] at h₁
      rw [hB_pre i j₂ (by have := stripHO_lt hij₂; omega)] at h₂
      exact redHO_row hpre hij₁ hij₂ h₁ h₂
    · rw [hB_pre i₁ j (by have := stripHO_lt hij₁; omega)] at h₁
      rw [hB_pre i₂ j (by have := stripHO_lt hij₂; omega)] at h₂
      exact redHO_col hpre hij₁ hij₂ h₁ h₂
  have hBT_red : IsStripHalfOpenReduced 0 (k + m₁) Bᵀ := by
    rw [isStripHalfOpenReduced_iff]
    refine ⟨fun i j hij ↦
        redHO_entry hB_red (stripHO_mk (Nat.zero_le _) (by have := stripHO_lt hij; omega)),
      fun i j₁ j₂ hij₁ hij₂ h₁ h₂ ↦
        redHO_col hB_red (stripHO_mk (Nat.zero_le _) (by have := stripHO_lt hij₁; omega))
          (stripHO_mk (Nat.zero_le _) (by have := stripHO_lt hij₂; omega)) h₁ h₂,
      fun i₁ i₂ j hij₁ hij₂ h₁ h₂ ↦
        redHO_row hB_red (stripHO_mk (Nat.zero_le _) (by have := stripHO_lt hij₁; omega))
          (stripHO_mk (Nat.zero_le _) (by have := stripHO_lt hij₂; omega)) h₁ h₂⟩
  have hB_col_zero : ∀ i j, HasPrefixColPivot (k + m₁) B j → InStripHalfOpen (k + m₁) m₂ i j →
      B i j = 0 := by
    intro i j ⟨i₀, hi₀, hne⟩ hij
    rw [hB_pre i₀ j hi₀] at hne
    by_cases hlt : i₀.val + j.val < k
    · exact leftElimMatrix_mul_preserves_prefix_col_zero hpre hclr ⟨i₀, hlt, hne⟩ hij
    · exact leftElimMatrix_mul_zero_on_S1_pivot_col hpre (stripHO_mk (not_lt.1 hlt) hi₀) hne hij
  have hBT_clr : PrefixPivotsCleared k (m₁ + m₂) Bᵀ := by
    refine ⟨?_, ?_⟩
    · intro j i ⟨i₀, hi₀, hne⟩ hji
      have hji1 := stripHO_le hji
      have hji2 := stripHO_lt hji
      change B i j = 0
      rw [Matrix.transpose_apply, hB_pre i₀ j (by omega)] at hne
      by_cases hlt : i.val + j.val < k + m₁
      · rw [hB_pre i j hlt]
        exact hclr.2 i j ⟨i₀, by omega, hne⟩ (stripHO_mk (by omega) (by omega))
      · exact leftElimMatrix_mul_preserves_prefix_col_zero hpre hclr ⟨i₀, by omega, hne⟩
          (stripHO_mk (not_lt.1 hlt) (by omega))
    · intro j i ⟨j₀, hj₀, hne⟩ hji
      have hji1 := stripHO_le hji
      have hji2 := stripHO_lt hji
      change B i j = 0
      rw [Matrix.transpose_apply, hB_pre i j₀ (by omega)] at hne
      have hi_zero_S2 : ∀ c, InStripHalfOpen (k + m₁) m₂ i c → A i c = 0 := fun c hic ↦
        hclr.1 i c ⟨j₀, by omega, hne⟩
          (stripHO_mk (by have := stripHO_le hic; omega) (by have := stripHO_lt hic; omega))
      have hLrow : ∀ c, L i c = (1 : Matrix (Fin n) (Fin n) K) i c :=
        leftElimMatrix_row_of_zero_on_S2 hi_zero_S2
      have hBi : B i j = A i j := by
        simp only [B, Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [hLrow i, Matrix.one_apply_eq, one_mul]
        · intro c _ hci; rw [hLrow c, Matrix.one_apply_ne hci.symm, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      rw [hBi]
      exact hclr.1 i j ⟨j₀, by omega, hne⟩ (stripHO_mk (by omega) (by omega))
  let L' := leftElimMatrix k m₁ m₂ Bᵀ
  let U := L'ᵀ
  have hL'u : IsUnit L' := leftElimMatrix_isUnit k m₁ m₂ Bᵀ
  have hL'b : IsLowerBanded (m₁ + m₂ - 1) L' := leftElimMatrix_isLowerBanded k m₁ m₂ Bᵀ
  have hUu : IsUnit U :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det _).1 hL'u))
  have hUb : IsUpperBanded (m₁ + m₂ - 1) U :=
    (isUpperBanded_iff_transpose_isLowerBanded _ _).2 (by simpa [U] using hL'b)
  have hBU_eq : (L * A * U)ᵀ = L' * Bᵀ := by
    simp [B, U, Matrix.transpose_mul]
  have hpre_eq : ∀ i j, i.val + j.val < k + m₁ → (L * A * U) i j = A i j := by
    intro i j hij
    have h1 : (L * A * U) i j = (L' * Bᵀ) j i := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M j i) hBU_eq
      simpa using this
    rw [h1, leftElimMatrix_mul_eq_on_prefix hBT_red (by omega), Matrix.transpose_apply,
      hB_pre i j hij]
  have hU_col_id : ∀ j, HasPrefixColPivot (k + m₁) B j →
      ∀ a, U a j = (1 : Matrix (Fin n) (Fin n) K) a j := by
    intro j hj a
    have hrow0 : ∀ c, InStripHalfOpen (k + m₁) m₂ j c → Bᵀ j c = 0 := fun c hjc ↦
      hB_col_zero c j hj
        (stripHO_mk (by have := stripHO_le hjc; omega) (by have := stripHO_lt hjc; omega))
    have hL'row := leftElimMatrix_row_of_zero_on_S2 hrow0 a
    simpa [U, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hL'row
  have hfix : FixesPrefixPivots k A L U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr a
      exact leftElimMatrix_col_of_prefixPivot hpre hr a
    · intro r hr c
      exact leftElimMatrix_row_of_zero_on_S2
        (fun j hrj ↦ hclr.1 r j hr
          (stripHO_mk (by have := stripHO_le hrj; omega) (by have := stripHO_lt hrj; omega))) c
    · intro s hs b
      have hsT : HasPrefixRowPivot k Bᵀ s := by
        rcases hs with ⟨i, hi, hne⟩
        exact ⟨i, by omega, by simpa [Matrix.transpose_apply, hB_pre i s (by omega)] using hne⟩
      have hL'col := leftElimMatrix_col_of_prefixPivot (m₂ := m₂) hBT_red hsT b
      simpa [U, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hL'col
    · intro s hs a
      have hsB : HasPrefixColPivot (k + m₁) B s := by
        rcases hs with ⟨i, hi, hne⟩
        exact ⟨i, by omega, by rwa [hB_pre i s (by omega)]⟩
      exact hU_col_id s hsB a
  have hclr_out : PrefixPivotsCleared (k + m₁) m₂ (L * A * U) := by
    refine ⟨?_, ?_⟩
    · intro i j ⟨j₀, hj₀, hne⟩ hij
      have hij1 := stripHO_le hij
      have hij2 := stripHO_lt hij
      rw [hpre_eq i j₀ hj₀] at hne
      have h1 : (L * A * U) i j = (L' * Bᵀ) j i := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M j i) hBU_eq
        simpa using this
      rw [h1]
      by_cases hlt : i.val + j₀.val < k
      · exact leftElimMatrix_mul_preserves_prefix_col_zero hBT_red hBT_clr
          ⟨j₀, by omega, by simpa [Matrix.transpose_apply, hB_pre i j₀ hj₀] using hne⟩
          (stripHO_mk (by omega) (by omega))
      · exact leftElimMatrix_mul_zero_on_S1_pivot_col (i₀ := j₀) (j₀ := i) (r := j) hBT_red
          (stripHO_mk (by omega) (by omega))
          (by simpa [Matrix.transpose_apply, hB_pre i j₀ hj₀] using hne)
          (stripHO_mk (by omega) (by omega))
    · intro i j ⟨i₀, hi₀, hne⟩ hij
      rw [hpre_eq i₀ j hi₀] at hne
      have hjB : HasPrefixColPivot (k + m₁) B j := ⟨i₀, hi₀, by rwa [hB_pre i₀ j hi₀]⟩
      have hBU_j : (L * A * U) i j = B i j := by
        change (B * U) i j = B i j
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hU_col_id j hjB j, Matrix.one_apply_eq, mul_one]
        · intro c _ hcj; rw [hU_col_id j hjB c, Matrix.one_apply_ne hcj, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hBU_j]
      exact hB_col_zero i j hjB hij
  exact ⟨L, U, hLu, hLb, hUu, hUb, hfix, hpre_eq, hclr_out⟩

/-- **Lemma 4 (Closed-Strip Statement)** (`main.tex:583-596`, with the disjoint target strip
$A'\langle k + m + 1, k + 2 m\rangle$ matching Section 5.3 line 602):
given `A` reduced on $[0, k + m]$ (0-indexed) with prefix pivots of $[0, k)$ cleared on
$[k, k + 2 m]$, there exist nonsingular lower-banded `L` and upper-banded `U` of bandwidth `2 * m`
preserving $[0, k + m]$ verbatim and zeroing every pivot row and pivot column of
$A\langle k, k + m\rangle$ throughout $A'\langle k + m + 1, k + 2 m\rangle$. -/
theorem lemma4_strip_pivot_elimination {n k m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K)
    (hpre : IsStripHalfOpenReduced 0 (k + m + 1) A)
    (hclr : PrefixPivotsCleared k (2 * m + 1) A) :
    ∃ L U : Matrix (Fin n) (Fin n) K,
      IsUnit L ∧ IsLowerBanded (2 * m) L ∧
      IsUnit U ∧ IsUpperBanded (2 * m) U ∧
      (∀ i j, i.val + j.val ≤ k + m → (L * A * U) i j = A i j) ∧
      (∀ i j₁ j₂, InStrip k (k + m) i j₁ → A i j₁ ≠ 0 →
        InStrip (k + m + 1) (k + 2 * m) i j₂ → (L * A * U) i j₂ = 0) ∧
      (∀ i₁ i₂ j, InStrip k (k + m) i₁ j → A i₁ j ≠ 0 →
        InStrip (k + m + 1) (k + 2 * m) i₂ j → (L * A * U) i₂ j = 0) := by
  have hclr' : PrefixPivotsCleared k ((m + 1) + m) A := by
    have hm_eq : (m + 1) + m = 2 * m + 1 := by omega
    rwa [hm_eq]
  have hpre' : IsStripHalfOpenReduced 0 (k + (m + 1)) A := by
    have hkm : k + (m + 1) = k + m + 1 := by omega
    rwa [hkm]
  obtain ⟨L, U, hLu, hLb, hUu, hUb, _, hpre_eq, hclr_out⟩ :=
    lemma4_strip_pivot_elimination_halfOpen (m₁ := m + 1) (m₂ := m) A hpre' hclr'
  refine ⟨L, U, hLu, hLb.mono (by omega), hUu, hUb.mono (by omega),
    fun i j hij ↦ hpre_eq i j (by omega), ?_, ?_⟩
  · intro i j₁ j₂ hj₁ hne hj₂
    have h1 := strip_ub hj₁
    have h2a := strip_le hj₂
    have h2b := strip_ub hj₂
    have hi : HasPrefixRowPivot (k + (m + 1)) (L * A * U) i :=
      ⟨j₁, by omega, by rw [hpre_eq i j₁ (by omega)]; exact hne⟩
    exact hclr_out.1 i j₂ hi (stripHO_mk (by omega) (by omega))
  · intro i₁ i₂ j hi₁ hne hi₂
    have h1 := strip_ub hi₁
    have h2a := strip_le hi₂
    have h2b := strip_ub hi₂
    have hj : HasPrefixColPivot (k + (m + 1)) (L * A * U) j :=
      ⟨i₁, by omega, by rw [hpre_eq i₁ j (by omega)]; exact hne⟩
    exact hclr_out.2 i₂ j hj (stripHO_mk (by omega) (by omega))

/-! ### Section 5.3: Strip-Recursive Reduction Scheme (`main.tex:598-608`) -/

/-- **Section 5.3 Strip-Recursive Reduction** (`main.tex:598-608`):
given base strip width `n₀ ≥ 1`, any strip $[k, k + m)$ of a matrix `A` already reduced on $[0, k)$
with `PrefixPivotsCleared k m A` is reduced by the recursive scheme (base $m \le n_0$ via Lemma 3;
recursive step splitting $m = m_1 + m_2$ via Step 1 recursive reduction, Step 2 Lemma 4 update,
Step 3 recursive reduction, and Step 4 product + bandwidth-`(m - 1)` truncation). -/
theorem stripRecursiveReduce_spec {n : ℕ} {K : Type*} [Field K] (n₀ : ℕ) (hn₀ : 0 < n₀) :
    ∀ (m k : ℕ) (A : Matrix (Fin n) (Fin n) K),
      IsStripHalfOpenReduced 0 k A →
      PrefixPivotsCleared k m A →
      ∃ L U : Matrix (Fin n) (Fin n) K,
        IsUnit L ∧ IsLowerBanded (m - 1) L ∧
        IsUnit U ∧ IsUpperBanded (m - 1) U ∧
        FixesPrefixPivots k A L U ∧
        (∀ i j, i.val + j.val < k → (L * A * U) i j = A i j) ∧
        IsStripHalfOpenReduced 0 (k + m) (L * A * U) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k A hpre hclr
    by_cases hbase : m ≤ n₀
    · exact lemma3_strip_reduction_banded A hpre hclr
    · let m₁ := m / 2
      let m₂ := m - m₁
      have hm₁_lt : m₁ < m := Nat.div_lt_self (by omega) (by norm_num)
      have hm₂_lt : m₂ < m := by dsimp only [m₁, m₂]; omega
      have hm_eq : m₁ + m₂ = m := by dsimp only [m₁, m₂]; omega
      -- Step 1: recursively reduce [k, k + m₁)
      obtain ⟨L₁, U₁, hL₁u, hL₁b, hU₁u, hU₁b, hfix₁, hpre₁, hred₁⟩ :=
        ih m₁ hm₁_lt k A hpre (hclr.mono_width (by omega))
      let A₁ := L₁ * A * U₁
      have hclr₁ : PrefixPivotsCleared k (m₁ + m₂) A₁ := by
        rw [hm_eq]
        exact prefixPivotsCleared_mul_of_fixesPrefixPivots
          hL₁b.isLowerTriangular hU₁b.isUpperTriangular hfix₁ hclr
      -- Step 2: update [k + m₁, k + m) via Lemma 4
      obtain ⟨L', U', hL'u, hL'b, hU'u, hU'b, hfix', hpre', hclr₂⟩ :=
        lemma4_strip_pivot_elimination_halfOpen A₁ hred₁ hclr₁
      let A₂ := L' * A₁ * U'
      have hred₂ : IsStripHalfOpenReduced 0 (k + m₁) A₂ := by
        rw [isStripHalfOpenReduced_iff]
        dsimp only [A₂]
        refine ⟨fun i j hij ↦ ?_, fun i j₁ j₂ hij₁ hij₂ h₁ h₂ ↦ ?_,
          fun i₁ i₂ j hij₁ hij₂ h₁ h₂ ↦ ?_⟩
        · rw [hpre' i j (by have := stripHO_lt hij; omega)]; exact redHO_entry hred₁ hij
        · rw [hpre' i j₁ (by have := stripHO_lt hij₁; omega)] at h₁
          rw [hpre' i j₂ (by have := stripHO_lt hij₂; omega)] at h₂
          exact redHO_row hred₁ hij₁ hij₂ h₁ h₂
        · rw [hpre' i₁ j (by have := stripHO_lt hij₁; omega)] at h₁
          rw [hpre' i₂ j (by have := stripHO_lt hij₂; omega)] at h₂
          exact redHO_col hred₁ hij₁ hij₂ h₁ h₂
      -- Step 3: recursively reduce [k + m₁, k + m₁ + m₂)
      obtain ⟨Lt, Ut, hLtu, hLtb, hUtu, hUtb, hfixt, hpret, hredt⟩ :=
        ih m₂ hm₂_lt (k + m₁) A₂ hred₂ hclr₂
      -- Step 4: combine L_raw = Lt * L' * L₁, U_raw = U₁ * U' * Ut and truncate to bandwidth m - 1
      let Lraw := Lt * L' * L₁
      let Uraw := U₁ * U' * Ut
      have hLraw_u : IsUnit Lraw := (hLtu.mul hL'u).mul hL₁u
      have hUraw_u : IsUnit Uraw := (hU₁u.mul hU'u).mul hUtu
      have hLraw_t : Lraw.IsLowerTriangular :=
        (hLtb.isLowerTriangular.mul hL'b.isLowerTriangular).mul hL₁b.isLowerTriangular
      have hUraw_t : Uraw.IsUpperTriangular :=
        (hU₁b.isUpperTriangular.mul hU'b.isUpperTriangular).mul hUtb.isUpperTriangular
      have hfix'_A : FixesPrefixPivots k A L' U' :=
        fixesPrefixPivots_of_eq_on_prefix (fun i j hij ↦ hpre₁ i j hij) hfix'
      have hA₂_eq_A : ∀ i j, i.val + j.val < k → A₂ i j = A i j := fun i j hij ↦ by
        dsimp only [A₂]
        rw [hpre' i j (by omega)]
        exact hpre₁ i j hij
      have hfixt_A : FixesPrefixPivots k A Lt Ut :=
        fixesPrefixPivots_of_eq_on_prefix (fun i j hij ↦ hA₂_eq_A i j hij)
          (fixesPrefixPivots_mono_prefix (Nat.le_add_right k m₁) hfixt)
      have hfix_raw : FixesPrefixPivots k A Lraw Uraw := by
        simpa only [Lraw, Uraw, Matrix.mul_assoc] using
          fixesPrefixPivots_mul hfix₁ (fixesPrefixPivots_mul hfix'_A hfixt_A)
      have hraw_eq : Lraw * A * Uraw = Lt * A₂ * Ut := by
        simp only [Lraw, Uraw, A₂, A₁, Matrix.mul_assoc]
      let L := lowerBandTrunc (m - 1) Lraw
      let U := upperBandTrunc (m - 1) Uraw
      have hLu : IsUnit L := isUnit_lowerBandTrunc (m - 1) hLraw_u hLraw_t
      have hLb : IsLowerBanded (m - 1) L := isLowerBanded_lowerBandTrunc (m - 1) Lraw
      have hUu : IsUnit U := isUnit_upperBandTrunc (m - 1) hUraw_u hUraw_t
      have hUb : IsUpperBanded (m - 1) U := isUpperBanded_upperBandTrunc (m - 1) Uraw
      have hfix : FixesPrefixPivots k A L U := fixesPrefixPivots_trunc hfix_raw
      have htrunc_eq : ∀ i j, i.val + j.val < k + m → (L * A * U) i j = (Lt * A₂ * Ut) i j :=
        fun i j hij ↦ by
          rw [← hraw_eq]
          exact lowerBandTrunc_mul_upperBandTrunc_eq_on_strip hLraw_t hUraw_t hfix_raw hij
      have hpre_out : ∀ i j, i.val + j.val < k → (L * A * U) i j = A i j :=
        fun i j hij ↦ mul_eq_on_prefix_of_fixesPrefixPivots
          hLb.isLowerTriangular hUb.isUpperTriangular hfix hij
      have hred_out : IsStripHalfOpenReduced 0 (k + m) (L * A * U) := by
        have hkm : k + m₁ + m₂ = k + m := by omega
        rw [hkm] at hredt
        rw [isStripHalfOpenReduced_iff]
        refine ⟨fun i j hij ↦ ?_, fun i j₁ j₂ hij₁ hij₂ h₁ h₂ ↦ ?_,
          fun i₁ i₂ j hij₁ hij₂ h₁ h₂ ↦ ?_⟩
        · rw [htrunc_eq i j (by have := stripHO_lt hij; omega)]; exact redHO_entry hredt hij
        · rw [htrunc_eq i j₁ (by have := stripHO_lt hij₁; omega)] at h₁
          rw [htrunc_eq i j₂ (by have := stripHO_lt hij₂; omega)] at h₂
          exact redHO_row hredt hij₁ hij₂ h₁ h₂
        · rw [htrunc_eq i₁ j (by have := stripHO_lt hij₁; omega)] at h₁
          rw [htrunc_eq i₂ j (by have := stripHO_lt hij₂; omega)] at h₂
          exact redHO_col hredt hij₁ hij₂ h₁ h₂
      exact ⟨L, U, hLu, hLb, hUu, hUb, hfix, hpre_out, hred_out⟩

/-- **Full-Matrix Strip-Recursive $LEU$ Reduction** (`main.tex:598-608`):
running `stripRecursiveReduce_spec` on $A\langle 0, 2n - 1\rangle$ produces nonsingular lower-
triangular `L` and upper-triangular `U` such that `L * A * U` is a subpermutation matrix of the
same rank as `A`. -/
theorem stripRecursive_full_LEU {n n₀ : ℕ} {K : Type*} [Field K] (hn₀ : 0 < n₀)
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ L U : Matrix (Fin n) (Fin n) K,
      IsUnit L ∧ L.IsLowerTriangular ∧
      IsUnit U ∧ U.IsUpperTriangular ∧
      IsSubpermutation (L * A * U) ∧
      (L * A * U).rank = A.rank := by
  have hpre0 : IsStripHalfOpenReduced 0 0 A :=
    (isStripHalfOpenReduced_iff 0 0 A).2
      ⟨fun _ _ h ↦ (Nat.not_lt_zero _ (stripHO_lt h)).elim,
       fun _ _ _ h _ _ _ ↦ (Nat.not_lt_zero _ (stripHO_lt h)).elim,
       fun _ _ _ h _ _ _ ↦ (Nat.not_lt_zero _ (stripHO_lt h)).elim⟩
  obtain ⟨L, U, hLu, hLb, hUu, hUb, _, _, hred⟩ :=
    stripRecursiveReduce_spec n₀ hn₀ (2 * n) 0 A hpre0 (prefixPivotsCleared_zero (2 * n) A)
  have hLt := hLb.isLowerTriangular
  have hUt := hUb.isUpperTriangular
  have hE : IsSubpermutation (L * A * U) :=
    isSubpermutation_of_isStripHalfOpenReduced_full (by simpa using hred)
  exact ⟨L, U, hLu, hLt, hUu, hUt, hE, rank_mul_left_right_triangular hLu hLt hUu hUt⟩

/-- **Full-Matrix Strip-Recursive Classical Bruhat Decomposition** (`main.tex:598-608`):
for any nonsingular $n \times n$ matrix `A` over a field `K`, the strip-recursive algorithm
produces a classical Bruhat decomposition $A = U_1 P U_2$ with `P = σ.permMatrix K`. -/
theorem stripRecursive_full_bruhat_of_isUnit {n n₀ : ℕ} {K : Type*} [Field K] (hn₀ : 0 < n₀)
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    ∃ (U₁ U₂ : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)),
      IsClassicalBruhat A U₁ (σ.permMatrix K) U₂ := by
  have hJA : IsUnit (antiDiagMatrix n K * A) := (isUnit_antiDiagMatrix n K).mul hA
  obtain ⟨L, U, hLu, hLt, hUu, hUt, hE, _⟩ :=
    stripRecursive_full_LEU hn₀ (antiDiagMatrix n K * A)
  have hLAU_unit : IsUnit (L * (antiDiagMatrix n K * A) * U) := (hLu.mul hJA).mul hUu
  obtain ⟨τ, hτ⟩ := hE.isUnit_iff_exists_permMatrix.1 hLAU_unit
  exact ⟨_, _, τ * Fin.revPerm, classicalBruhat_of_lau hLu hLt hUu hUt hτ⟩

/-! ### Case 1 Counterexamples for Section 5.2 Proofs and Statement (`main.tex:578, 584, 588`) -/

/-- Counterexample to the naive horizontal-block parallel elimination in the proof of Lemma 3
(`main.tex:578`): on the $6 \times 6$ matrix with $n_0 = 3$ and strip $i + j \in \{3, 4, 5\}$ having
$A_{2, 1} = A_{3, 1} = A_{3, 2} = 1$, applying column transvection `col 2 ← col 2 - col 1` inside
horizontal Block 1 (rows `3..5`) simultaneously corrupts Block 0 (rows `0..2`), creating a second
nonzero entry `-1` in row `2` of Block 0 (`(A * U) 2 2 = -1 ≠ 0`). -/
theorem counterexample_lemma3_horizontal_block_interference :
    let A : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j ↦
        if (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1 else 0
    let U : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i = 1 ∧ j = 2 then -1 else 0
    (∀ i j, A i j ≠ 0 → InStripHalfOpen 3 3 i j) ∧
    (A * U) 3 2 = 0 ∧
    (A * U) 2 1 = 1 ∧
    (A * U) 2 2 = -1 := by
  intro A U
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [inStripHalfOpen_iff]
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  · simp [A, U, Matrix.mul_apply, Fin.sum_univ_six]
  · simp [A, U, Matrix.mul_apply]
  · simp [A, U, Matrix.mul_apply, Fin.sum_univ_six]

/-- Counterexample to the overlapping target strip $A'\langle k + m, k + 2 m\rangle$ printed in
Lemma 4 (`main.tex:584`, whereas Section 5.3 line 602 uses the disjoint strip starting at
$k + m + 1$): on $A = I_2$ ($k = 0, m = 0$), the reduced strip $A\langle 0, 0\rangle$ has pivot
$(0, 0)$ with $A_{0, 0} = 1$; for ANY nonsingular lower-triangular $L$ and upper-triangular $U$,
$(L A U)_{0, 0} = L_{0, 0} U_{0, 0} \neq 0$, so antidiagonal $k + m = 0$ cannot be zeroed. -/
theorem counterexample_lemma4_overlap (K : Type*) [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := 1
    IsStripReduced 0 0 A ∧
    ∀ L U : Matrix (Fin 2) (Fin 2) K,
      IsUnit L → L.IsLowerTriangular → IsUnit U → U.IsUpperTriangular →
      (L * A * U) 0 0 ≠ 0 := by
  intro A
  refine ⟨?_, ?_⟩
  · rw [isStripReduced_iff]
    refine ⟨fun i j _ ↦ ?_, fun i j₁ j₂ h₁ h₂ _ _ ↦ ?_, fun i₁ i₂ j h₁ h₂ _ _ ↦ ?_⟩
    · by_cases h : i = j
      · subst h; right; simp [A]
      · left; simp [A, Matrix.one_apply_ne h]
    · exact Fin.ext (by have := strip_ub h₁; have := strip_ub h₂; omega)
    · exact Fin.ext (by have := strip_ub h₁; have := strip_ub h₂; omega)
  · intro L U hLu hLt hUu hUt
    have hL0 : L 0 0 ≠ 0 :=
      hLt.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hLu).ne_zero 0
    have hU0 : U 0 0 ≠ 0 :=
      hUt.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hUu).ne_zero 0
    have hval : (L * A * U) 0 0 = L 0 0 * U 0 0 := by
      simp only [A, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
      have hL01 : L 0 1 = 0 := hLt (by decide : (0 : Fin 2) < 1)
      simp [hL01]
    rw [hval]
    exact mul_ne_zero hL0 hU0

/-- Counterexample to the literal one-shot elimination formula $L_{r, i} = -A_{r, j}$ in the proof
of Lemma 4 (`main.tex:588`): on the $3 \times 3$ matrix with
$A_{0, 1} = A_{1, 0} = A_{1, 1} = A_{2, 0} = A_{2, 1} = 1$,
strip $S_1 = [0, 2)$ is reduced with pivots $(0, 1)$ and $(1, 0)$, yet the literal formula sets
$L_{2, 0} = -A_{2, 1} = -1$ and $L_{2, 1} = -A_{2, 0} = -1$, producing $(L A)_{2, 1} = -1 \neq 0$
in the next strip $S_2 = [2, 4)$ (whereas the sequential downward elimination sets $L_{2, 1} = -1$
and $L_{2, 0} = 0$, giving $(L_{\mathrm{rep}} A)_{2, 0} = (L_{\mathrm{rep}} A)_{2, 1} = 0$). -/
theorem counterexample_lemma4_oneshot_L :
    let A : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
           (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let LLit : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦
        if i = j then 1 else if (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1 else 0
    let LRep : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i = 2 ∧ j = 1 then -1 else 0
    IsStripHalfOpenReduced 0 2 A ∧
    (LLit * A) 2 1 = -1 ∧
    (LRep * A) 2 0 = 0 ∧ (LRep * A) 2 1 = 0 := by
  intro A LLit LRep
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isStripHalfOpenReduced_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j₁ j₂ h₁ h₂ a₁ a₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ a₁ a₂ ↦ ?_⟩
    · rw [inStripHalfOpen_iff] at hij
      fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
    · rw [inStripHalfOpen_iff] at h₁ h₂
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [A] at h₁ h₂ a₁ a₂ ⊢
    · rw [inStripHalfOpen_iff] at h₁ h₂
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp [A] at h₁ h₂ a₁ a₂ ⊢
  · simp [A, LLit, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [A, LRep, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [A, LRep, Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-degenerate $4 \times 4$ witness verifying `stripRecursive_full_LEU` and
`stripRecursive_full_bruhat_of_isUnit` with base strip width `n₀ = 2`. -/
theorem witness_stripRecursive_nondegenerate :
    let A : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of fun i j ↦ if i.val + j.val = 3 ∨ (i = 0 ∧ j = 0) then 1 else 0
    (∃ L U, IsUnit L ∧ L.IsLowerTriangular ∧ IsUnit U ∧ U.IsUpperTriangular ∧
      IsSubpermutation (L * A * U) ∧ (L * A * U).rank = A.rank) ∧
    (∃ U₁ U₂ : Matrix (Fin 4) (Fin 4) ℚ, ∃ σ : Equiv.Perm (Fin 4),
      IsClassicalBruhat A U₁ (σ.permMatrix ℚ) U₂) := by
  intro A
  let B : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦
      if i = 3 ∧ j = 3 then -1 else if i.val + j.val = 3 then 1 else 0
  have hAB : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hBA : B * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hA_unit : IsUnit A := isUnit_iff_exists.2 ⟨B, hAB, hBA⟩
  exact ⟨stripRecursive_full_LEU (n₀ := 2) (by norm_num) A,
    stripRecursive_full_bruhat_of_isUnit (n₀ := 2) (by norm_num) A hA_unit⟩

end Papers.arxiv_2608_07724

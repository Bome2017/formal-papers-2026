module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "The inversion number of a
   path-reversed tournament: Resolving a conjecture of Belkhechine, Bouaziz, Boudabbous, and
   Pouzet", arXiv:2607.13829, https://arxiv.org/abs/2607.13829. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13829.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Upper Bound on the Inversion Number of Path-Reversed Tournaments

This module establishes the constructive upper bound
$\mathrm{inv}(Q_n) \le \lfloor (n - 1) / 2 \rfloor$ for every $n \ge 1$ on the path-reversed
tournament $Q_n$:

1. **Disjoint matching pairs and decycling family**:
   `matchingInPair` defines the two-vertex inversion subset `{2t + 1, 2t + 2}` in `Fin n` for
   `0 ≤ t < (n - 1) / 2` (corresponding to `{2t + 2, 2t + 3}` in 1-based vertex labels),
   collected into the list `upperBoundInversionList` of length `(n - 1) / 2` and the finite set
   `upperBoundInversionFinset` of cardinality `(n - 1) / 2`.
2. **Target transitive order $\tau$ and verification**:
   `tauPos` and `tauOrder` define the swapped-block linear order
   `(1, 0, 3, 2, ..., 2b - 1, 2b - 2)` (with `2b` appended at the end when `n = 2b + 1`), and
   `invertList_upperBoundInversionList` and `invertFinset_upperBoundInversionFinset` show that
   inverting `upperBoundInversionList n` (equivalently `upperBoundInversionFinset n`) transforms
   `pathReversedTournament n` into `Digraph.ofLinearOrder (tauOrder n)`.
3. **Inversion number upper bounds**:
   `isDecyclingFinset_upperBoundInversionFinset`, `isInvertibleIn_pathReversedTournament_upper`,
   `invNum_pathReversedTournament_le`, `invNum_pathReversedTournament_le_floor`, and
   `invNum_pathReversedTournamentIcc_le` deduce the upper bound on `invNum` for both 0-based and
   1-based representations of $Q_n$.

## Main declarations

- `matchingInPair`, `matchingInPair_def`, `mem_matchingInPair`
- `upperBoundInversionList`, `upperBoundInversionList_def`, `upperBoundInversionList_length`
- `upperBoundInversionFinset`, `upperBoundInversionFinset_def`, `card_upperBoundInversionFinset`
- `tauPos`, `tauPos_def`, `tauPos_injective`, `tauOrder`, `tauOrder_lt_iff`
- `invertList_upperBoundInversionList`, `invertFinset_upperBoundInversionFinset`,
  `isDecyclingFinset_upperBoundInversionFinset`, `isInvertibleIn_pathReversedTournament_upper`
- `invNum_pathReversedTournament_le`, `invNum_pathReversedTournament_le_floor`,
  `invNum_pathReversedTournamentIcc_le`

## Source correspondence

- `qn_inversion_number_v13.tex`:
  - Section 2: constructive matching inversion family `{2t, 2t + 1}` ($1 \le t \le
    \lfloor (n - 1) / 2 \rfloor$), target linear order $\tau$, and upper bound $\mathrm{inv}(Q_n)
    \le \lfloor (n - 1) / 2 \rfloor$ for all $n \ge 1$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13829

/-! ### 1. Matching Inversion Family and Target Linear Order -/

/-- The two-element inversion subset `{2t + 1, 2t + 2}` in `Fin n` (corresponding to
`{2t + 2, 2t + 3}` in 1-based vertex labels for `0 ≤ t < (n - 1) / 2`). -/
def matchingInPair (n t : ℕ) : Set (Fin n) :=
  {i : Fin n | (i : ℕ) = 2 * t + 1 ∨ (i : ℕ) = 2 * t + 2}

/-- Definitional unfolding of `matchingInPair`. -/
lemma matchingInPair_def (n t : ℕ) :
    matchingInPair n t = {i : Fin n | (i : ℕ) = 2 * t + 1 ∨ (i : ℕ) = 2 * t + 2} :=
  rfl

/-- Membership characterization for `matchingInPair n t`. -/
@[simp, grind =] theorem mem_matchingInPair (n t : ℕ) (i : Fin n) :
    i ∈ matchingInPair n t ↔ (i : ℕ) = 2 * t + 1 ∨ (i : ℕ) = 2 * t + 2 :=
  .rfl

/-- The list of `(n - 1) / 2` disjoint matching pairs `matchingInPair n t` for
`0 ≤ t < (n - 1) / 2`. -/
def upperBoundInversionList (n : ℕ) : List (Set (Fin n)) :=
  List.ofFn fun t : Fin ((n - 1) / 2) ↦ matchingInPair n t.1

/-- Definitional unfolding of `upperBoundInversionList`. -/
lemma upperBoundInversionList_def (n : ℕ) :
    upperBoundInversionList n = List.ofFn fun t : Fin ((n - 1) / 2) ↦ matchingInPair n t.1 :=
  rfl

/-- The list `upperBoundInversionList n` has length `(n - 1) / 2`. -/
@[simp] theorem upperBoundInversionList_length (n : ℕ) :
    (upperBoundInversionList n).length = (n - 1) / 2 := by
  rw [upperBoundInversionList_def, List.length_ofFn]

/-- The finite set of `(n - 1) / 2` disjoint matching pairs `matchingInPair n t` for
`0 ≤ t < (n - 1) / 2`. -/
noncomputable def upperBoundInversionFinset (n : ℕ) : Finset (Set (Fin n)) :=
  (Finset.univ : Finset (Fin ((n - 1) / 2))).image fun t ↦ matchingInPair n t.1

/-- Definitional unfolding of `upperBoundInversionFinset`. -/
lemma upperBoundInversionFinset_def (n : ℕ) :
    upperBoundInversionFinset n =
      (Finset.univ : Finset (Fin ((n - 1) / 2))).image fun t ↦ matchingInPair n t.1 :=
  rfl

/-- Distinct indices `t₁, t₂ : Fin ((n - 1) / 2)` yield distinct subsets `matchingInPair n t.1`. -/
private lemma matchingInPair_injective (n : ℕ) :
    Function.Injective (fun t : Fin ((n - 1) / 2) ↦ matchingInPair n t.1) := by
  intro t₁ t₂ ht
  dsimp only at ht
  have ht₁ := t₁.isLt
  have hv₁ : 2 * t₁.1 + 1 < n := by omega
  let v₁ : Fin n := ⟨2 * t₁.1 + 1, hv₁⟩
  have hv₁_eq : (v₁ : ℕ) = 2 * t₁.1 + 1 := rfl
  have hmem₁ : v₁ ∈ matchingInPair n t₁.1 := (mem_matchingInPair n t₁.1 v₁).mpr (.inl hv₁_eq)
  have hmem₂ : v₁ ∈ matchingInPair n t₂.1 := by rw [← ht]; exact hmem₁
  rw [mem_matchingInPair] at hmem₂
  exact Fin.ext (by omega)

/-- The finite set `upperBoundInversionFinset n` has cardinality `(n - 1) / 2`. -/
@[simp] theorem card_upperBoundInversionFinset (n : ℕ) :
    (upperBoundInversionFinset n).card = (n - 1) / 2 := by
  rw [upperBoundInversionFinset_def,
    Finset.card_image_of_injective _ (matchingInPair_injective n), Finset.card_fin]

/-- Position function in `ℕ` for the target transitive linear order `τ` on `Fin n`, swapping each
consecutive block `(2r, 2r + 1)` to `(2r + 1, 2r)` and fixing the final vertex `n - 1` when `n`
is odd. -/
def tauPos (n : ℕ) (i : Fin n) : ℕ :=
  if (i : ℕ) % 2 = 1 then (i : ℕ) - 1
  else if (i : ℕ) + 1 < n then (i : ℕ) + 1
  else (i : ℕ)

/-- Definitional unfolding of `tauPos`. -/
lemma tauPos_def (n : ℕ) (i : Fin n) :
    tauPos n i =
      if (i : ℕ) % 2 = 1 then (i : ℕ) - 1
      else if (i : ℕ) + 1 < n then (i : ℕ) + 1
      else (i : ℕ) :=
  rfl

/-- The position function `tauPos n : Fin n → ℕ` is injective. -/
theorem tauPos_injective (n : ℕ) : Function.Injective (tauPos n) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  rw [tauPos_def, tauPos_def] at hij
  split_ifs at hij <;> exact Fin.ext (by omega)

/-- The target transitive linear order `τ` on `Fin n` induced by `tauPos n`. -/
@[instance_reducible]
def tauOrder (n : ℕ) : LinearOrder (Fin n) :=
  LinearOrder.lift' (tauPos n) (tauPos_injective n)

/-- Strict inequality characterization for `tauOrder n`: `i < j` under `tauOrder n` holds if
and only if `tauPos n i < tauPos n j`. -/
@[simp] theorem tauOrder_lt_iff (n : ℕ) (i j : Fin n) :
    @LT.lt (Fin n) (tauOrder n).toLT i j ↔ tauPos n i < tauPos n j :=
  .rfl

/-! ### 2. Verification of the Matching Inversion Construction -/

/-- Two vertices `i, j : Fin n` have inner product `1` modulo `2` under the indicator vectors of
`matchingInPair n t` if and only if they belong to a common pair `matchingInPair n t.1`. -/
private lemma dotProduct_matchingInPair_eq_one_iff (n : ℕ) (i j : Fin n)
    [∀ t x, Decidable (x ∈ matchingInPair n t)] :
    dotProduct
        (fun t : Fin ((n - 1) / 2) ↦ if i ∈ matchingInPair n t.1 then (1 : ZMod 2) else 0)
        (fun t : Fin ((n - 1) / 2) ↦ if j ∈ matchingInPair n t.1 then (1 : ZMod 2) else 0) = 1 ↔
      ∃ t : Fin ((n - 1) / 2), i ∈ matchingInPair n t.1 ∧ j ∈ matchingInPair n t.1 := by
  let v : Fin n → Fin ((n - 1) / 2) → ZMod 2 :=
    fun x t ↦ if x ∈ matchingInPair n t.1 then 1 else 0
  change dotProduct (v i) (v j) = 1 ↔ _
  constructor
  · intro hdot
    by_contra hnone
    have hzero : dotProduct (v i) (v j) = 0 := by
      rw [dotProduct]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      dsimp only [v]
      split_ifs with hi hj
      · exact (hnone ⟨t, hi, hj⟩).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [hzero] at hdot
    exact absurd hdot (by decide)
  · rintro ⟨t₀, hi₀, hj₀⟩
    rw [dotProduct, Finset.sum_eq_single t₀]
    · dsimp only [v]
      split_ifs
      exact mul_one _
    · intro t _ ht
      have hi : i ∉ matchingInPair n t.1 := by
        intro hi
        rw [mem_matchingInPair] at hi hi₀
        exact ht (Fin.ext (by omega))
      dsimp only [v]
      split_ifs <;> exact zero_mul _
    · intro hmem
      exact (hmem (Finset.mem_univ t₀)).elim

/-- Distinct vertices `i ≠ j` belong to a common pair `matchingInPair n t.1` if and only if they
form an odd-even consecutive pair `(2t + 1, 2t + 2)` in either order. -/
private lemma exists_mem_matchingInPair_iff (n : ℕ) {i j : Fin n} (hne : i ≠ j) :
    (∃ t : Fin ((n - 1) / 2), i ∈ matchingInPair n t.1 ∧ j ∈ matchingInPair n t.1) ↔
      ((i : ℕ) + 1 = (j : ℕ) ∧ (i : ℕ) % 2 = 1) ∨
        ((j : ℕ) + 1 = (i : ℕ) ∧ (j : ℕ) % 2 = 1) := by
  have hi := i.isLt
  have hj := j.isLt
  have hne' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne
  constructor
  · rintro ⟨t, hit, hjt⟩
    rw [mem_matchingInPair] at hit hjt
    omega
  · rintro (⟨hij, hmod⟩ | ⟨hji, hmod⟩)
    · have ht_lt : ((i : ℕ) - 1) / 2 < (n - 1) / 2 := by omega
      let t : Fin ((n - 1) / 2) := ⟨((i : ℕ) - 1) / 2, ht_lt⟩
      have ht_eq : (t : ℕ) = ((i : ℕ) - 1) / 2 := rfl
      refine ⟨t, ?_, ?_⟩
      · rw [mem_matchingInPair, ht_eq]
        exact .inl (by omega)
      · rw [mem_matchingInPair, ht_eq]
        exact .inr (by omega)
    · have ht_lt : ((j : ℕ) - 1) / 2 < (n - 1) / 2 := by omega
      let t : Fin ((n - 1) / 2) := ⟨((j : ℕ) - 1) / 2, ht_lt⟩
      have ht_eq : (t : ℕ) = ((j : ℕ) - 1) / 2 := rfl
      refine ⟨t, ?_, ?_⟩
      · rw [mem_matchingInPair, ht_eq]
        exact .inr (by omega)
      · rw [mem_matchingInPair, ht_eq]
        exact .inl (by omega)

/-- Inverting `upperBoundInversionList n` on `pathReversedTournament n` produces the transitive
tournament `Digraph.ofLinearOrder (tauOrder n)`. -/
theorem invertList_upperBoundInversionList (n : ℕ) :
    (pathReversedTournament n).invertList (upperBoundInversionList n) =
      Digraph.ofLinearOrder (tauOrder n) := by
  classical
  rw [upperBoundInversionList_def, Digraph.invertList_ofFn_eq_invertVec]
  ext i j
  rw [Digraph.invertVec_adj, Digraph.ofLinearOrder_adj, tauOrder_lt_iff]
  by_cases hij : i = j
  · subst j
    rw [pathReversedTournament_adj]
    split_ifs <;> simp
  · simp_rw [dotProduct_matchingInPair_eq_one_iff, exists_mem_matchingInPair_iff n hij]
    rw [pathReversedTournament_adj, pathReversedTournament_adj, tauPos_def, tauPos_def]
    have hi := i.isLt
    have hj := j.isLt
    have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    split_ifs <;> omega

/-- Inverting the finite family `upperBoundInversionFinset n` on `pathReversedTournament n`
produces `Digraph.ofLinearOrder (tauOrder n)`. -/
theorem invertFinset_upperBoundInversionFinset (n : ℕ) :
    invertFinset (pathReversedTournament n) (upperBoundInversionFinset n) =
      Digraph.ofLinearOrder (tauOrder n) := by
  classical
  have hnodup : (upperBoundInversionList n).Nodup := by
    rw [upperBoundInversionList_def, List.nodup_ofFn]
    exact matchingInPair_injective n
  have hto : (upperBoundInversionList n).toFinset = upperBoundInversionFinset n := by
    ext X
    simp [upperBoundInversionList_def, upperBoundInversionFinset_def]
  rw [← hto, ← invertList_eq_invertFinset_of_nodup (pathReversedTournament n) hnodup]
  exact invertList_upperBoundInversionList n

/-- The finite family `upperBoundInversionFinset n` is a decycling family for
`pathReversedTournament n`. -/
theorem isDecyclingFinset_upperBoundInversionFinset (n : ℕ) :
    IsDecyclingFinset (pathReversedTournament n) (upperBoundInversionFinset n) := by
  rw [isDecyclingFinset_def, invertFinset_upperBoundInversionFinset]
  exact Digraph.isTrans_ofLinearOrder (tauOrder n)

/-- For every `n : ℕ`, `pathReversedTournament n` is `((n - 1) / 2)`-invertible. -/
theorem isInvertibleIn_pathReversedTournament_upper (n : ℕ) :
    (pathReversedTournament n).IsInvertibleIn ((n - 1) / 2) := by
  rw [Digraph.isInvertibleIn_def]
  refine ⟨upperBoundInversionList n, (upperBoundInversionList_length n).le, ?_⟩
  rw [invertList_upperBoundInversionList]
  exact Digraph.isTrans_ofLinearOrder (tauOrder n)

/-! ### 3. Inversion Number Upper Bounds for $Q_n$ -/

/-- For every `n ≥ 1`, the inversion number of `pathReversedTournament n` is at most
`(n - 1) / 2`. -/
theorem invNum_pathReversedTournament_le (n : ℕ) (hn : 1 ≤ n) :
    (pathReversedTournament n).invNum ≤ (n - 1) / 2 := by
  cases n with
  | zero => omega
  | succ m =>
    exact (isTournament_pathReversedTournament (m + 1)).invNum_le_iff.mpr
      (isInvertibleIn_pathReversedTournament_upper (m + 1))

/-- For every `n ≥ 1`, the inversion number of `pathReversedTournament n` satisfies
`((pathReversedTournament n).invNum : ℤ) ≤ Int.floor (((n : ℝ) - 1) / 2)`. -/
theorem invNum_pathReversedTournament_le_floor (n : ℕ) (hn : 1 ≤ n) :
    ((pathReversedTournament n).invNum : ℤ) ≤ Int.floor (((n : ℝ) - 1) / 2) := by
  have hle : (pathReversedTournament n).invNum ≤ (n - 1) / 2 :=
    invNum_pathReversedTournament_le n hn
  have hreal : (((n - 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    have hmul : (((n - 1) / 2 : ℕ) : ℝ) * 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n - 1) 2
    rw [Nat.cast_sub hn, Nat.cast_one] at hmul
    linarith
  have hfloor : (((n - 1) / 2 : ℕ) : ℤ) ≤ Int.floor (((n : ℝ) - 1) / 2) := by
    rw [Int.le_floor]
    exact_mod_cast hreal
  exact (Int.ofNat_le.mpr hle).trans hfloor

/-- For every `n ≥ 1`, the inversion number of the 1-based path-reversed tournament
`pathReversedTournamentIcc n` is at most `(n - 1) / 2`. -/
theorem invNum_pathReversedTournamentIcc_le (n : ℕ) (hn : 1 ≤ n) :
    (pathReversedTournamentIcc n).invNum ≤ (n - 1) / 2 := by
  rw [invNum_pathReversedTournamentIcc_eq]
  exact invNum_pathReversedTournament_le n hn

end Papers.arxiv_2607_13829

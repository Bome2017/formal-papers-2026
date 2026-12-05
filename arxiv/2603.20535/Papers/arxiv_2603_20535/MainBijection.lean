module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20535.ArmLegBijection
public import Papers.arxiv_2603_20535.Catalan
public import Papers.arxiv_2603_20535.SetPartitionFiber

/-!
# Main Bijection Between Lehmer Outcomes and Set Partitions

This module unites the arm-leg characterization (`Characterization`), balanced spaced
parenthesizations and `g`-BSP bijection (`ArmLegBijection`), set-partition extrema and stepwise
fiber bijection (`SetPartitionFiber`), and weakly decreasing Catalan outcomes (`Catalan`) of
Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson,
and Molly Oldham, *Lehmer Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`), in zero-indexed coordinates on
`Fin n`. All declarations rely only on standard Lean axioms.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2603_20535`:

- **Set-partition map `Ψ` and open-block depth**:
  `isBalanced_blockMins_blockMaxs`, `setPartitionPsi`, `setPartitionPsi_def`,
  `setPartitionPsi_left`, `setPartitionPsi_right`, `openBlockCount_eq_depth`.
- **Constructive surjectivity of `Ψ`**:
  `card_filter_right_lt_card_filter_left`, `setPartitionOfBSP`, `setPartitionOfBSP_def`,
  `blockMins_setPartitionOfBSP`, `blockMaxs_setPartitionOfBSP`, `setPartitionPsi_setPartitionOfBSP`,
  `setPartitionPsi_surjective`.
- **Fiber cardinality and bijection `Ψ'`**:
  `card_fiber_setPartitionPsi`, `finpartitionEquivGBSP`, `finpartitionEquivGBSP_apply_bsp`,
  `setPartitionPsi_finpartitionEquivGBSP_symm`, `card_gBalancedSpacedParenthesis_eq_bell`.
- **Main bijection and Bell-number corollary**:
  `lehmerOutcomesEquivFinpartition`, `setPartitionPsi_lehmerOutcomesEquivFinpartition`,
  `armLegPhiOfOutcome_lehmerOutcomesEquivFinpartition_symm`, `isLehmerOutcomeEquivFinpartition`,
  `card_lehmerOutcomes_eq_card_finpartition`, `card_lehmerOutcomes`.
- **Small-`n` benchmarks, running witness, and Catalan comparison**:
  `card_lehmerOutcomes_zero`, `card_lehmerOutcomes_one`, `card_lehmerOutcomes_two`,
  `card_lehmerOutcomes_three`, `card_lehmerOutcomes_four`, `bell_four`, `catalan_le_bell`,
  `antitoneLehmerOutcomes_three_eq_lehmerOutcomes_three`, `perm1324Fin4`, `perm1324Fin4_apply`,
  `perm1324Fin4_mem_lehmerOutcomes`, `perm1324Fin4_notMem_antitoneLehmerOutcomes`,
  `antitoneLehmerOutcomes_ssubset_lehmerOutcomes_four`, `mainBijection_running_example_fin6`.

## Source correspondence

Anchored to Section 3 intro and Section 3.2, together with the
Catalan connection in Section 4, of
`Final_Article_August_2025.tex` (`arXiv:2603.20535v1`):

- `\label{lem:set partitions are balanced}`: `isBalanced_blockMins_blockMaxs`.
- `\label{def:Psi}`: `setPartitionPsi`, `setPartitionPsi_left`, `setPartitionPsi_right`.
- `\label{lem:BSP to SP}`: `setPartitionOfBSP`, `setPartitionPsi_setPartitionOfBSP`,
  `setPartitionPsi_surjective`.
- Unlabelled fiber-cardinality Corollary (Section 3.2): `card_fiber_setPartitionPsi`.
- `\label{lem:Pi <-> BSP}`: `finpartitionEquivGBSP`, `finpartitionEquivGBSP_apply_bsp`,
  `setPartitionPsi_finpartitionEquivGBSP_symm`.
- `\label{thm:main bijection}`: `lehmerOutcomesEquivFinpartition`,
  `isLehmerOutcomeEquivFinpartition`, `card_lehmerOutcomes_eq_card_finpartition`.
- Unlabelled Bell-number Corollary (Section 3 intro): `card_lehmerOutcomes`,
  `card_lehmerOutcomes_zero`–`card_lehmerOutcomes_four`.
- Section 4 comparison: `catalan_le_bell`, `antitoneLehmerOutcomes_three_eq_lehmerOutcomes_three`,
  `antitoneLehmerOutcomes_ssubset_lehmerOutcomes_four`.

## Formalization Notes

None for the formalized theorem statements in Section 3 intro and Section 3.2
(`arXiv:2603.20535v1`); see `ArmLegBijection.lean` for the Section 3.1.2 `n - i + 1 ∉ F` index
erratum and `SetPartitionFiber.lean` for the remark following `\label{lem:BSP to SP}`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2603_20535

/-! ### 1. Set partitions and balanced spaced parenthesizations (`Ψ`) -/

section SetPartitionPsi

/-- For every set partition `P` of `Fin n`, `(blockMins P, blockMaxs P)` is a balanced spaced
parenthesization. -/
theorem isBalanced_blockMins_blockMaxs {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsBalancedSpacedParenthesis (blockMins P) (blockMaxs P) := by
  rw [isBalancedSpacedParenthesis_iff]
  refine ⟨blockMins_card_eq_blockMaxs_card P, fun i ↦ ?_⟩
  rw [parenthesisDepth_def]
  have hlt := card_filter_blockMaxs_lt_lt_card_filter_blockMins_le P i
  omega

/-- The map `Ψ : Π_n → BSP_n` taking a set partition `P` of `Fin n` to its balanced spaced
parenthesization `(blockMins P, blockMaxs P)`. -/
def setPartitionPsi {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    BalancedSpacedParenthesis n where
  left := blockMins P
  right := blockMaxs P
  card_eq := (isBalanced_blockMins_blockMaxs P).1
  depth_pos := (isBalanced_blockMins_blockMaxs P).2

/-- Definitional unfolding of `setPartitionPsi`. -/
theorem setPartitionPsi_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    setPartitionPsi P =
      ⟨blockMins P, blockMaxs P, (isBalanced_blockMins_blockMaxs P).1,
        (isBalanced_blockMins_blockMaxs P).2⟩ := by
  rfl

/-- Opening parenthesis positions of `setPartitionPsi P`. -/
@[simp, grind =]
theorem setPartitionPsi_left {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (setPartitionPsi P).left = blockMins P := by
  rfl

/-- Closing parenthesis positions of `setPartitionPsi P`. -/
@[simp, grind =]
theorem setPartitionPsi_right {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (setPartitionPsi P).right = blockMaxs P := by
  rfl

/-- The open-block count `openBlockCount b.left b.right i` coincides with `b.depth i`. -/
theorem openBlockCount_eq_depth {n : ℕ} (b : BalancedSpacedParenthesis n) (i : Fin n) :
    openBlockCount b.left b.right i = b.depth i := by
  rw [openBlockCount_def, BalancedSpacedParenthesis.depth_def]

end SetPartitionPsi

/-! ### 2. Constructive surjectivity of `Ψ` -/

section SetPartitionSurjective

/-- For any balanced spaced parenthesization `b`, fewer closing parentheses appear strictly
before `x` than opening parentheses at or before `x`. -/
theorem card_filter_right_lt_card_filter_left {n : ℕ} (b : BalancedSpacedParenthesis n)
    (x : Fin n) : (b.right.filter (· < x)).card < (b.left.filter (· ≤ x)).card := by
  have hpos : (0 : ℤ) < (b.depth x : ℤ) := Int.natCast_pos.mpr (b.zero_lt_depth x)
  rw [b.coe_depth, parenthesisDepth_def] at hpos
  omega

/-- Constructive realization of a balanced spaced parenthesization `b` as a set partition of
`Fin n` via `matchingPairs b` and `finpartitionOfNestedPairs`. -/
noncomputable def setPartitionOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  let hspec := isMatchingPairs_iff.mp (matchingPairs_spec b)
  finpartitionOfNestedPairs (matchingPairs b) b.left b.right
    hspec.2.2.2.2.1
    (fun _ hp _ hq ↦ matchingPairs_fst_inj b hp hq)
    (fun _ hp _ hq ↦ matchingPairs_snd_inj b hp hq)
    hspec.2.2.2.2.2
    hspec.1
    hspec.2.1
    (card_filter_right_lt_card_filter_left b)

/-- Definitional unfolding of `setPartitionOfBSP`. -/
theorem setPartitionOfBSP_def {n : ℕ} (b : BalancedSpacedParenthesis n) :
    setPartitionOfBSP b =
      finpartitionOfNestedPairs (matchingPairs b) b.left b.right
        (isMatchingPairs_iff.mp (matchingPairs_spec b)).2.2.2.2.1
        (fun _ hp _ hq ↦ matchingPairs_fst_inj b hp hq)
        (fun _ hp _ hq ↦ matchingPairs_snd_inj b hp hq)
        (isMatchingPairs_iff.mp (matchingPairs_spec b)).2.2.2.2.2
        (isMatchingPairs_iff.mp (matchingPairs_spec b)).1
        (isMatchingPairs_iff.mp (matchingPairs_spec b)).2.1
        (card_filter_right_lt_card_filter_left b) := by
  rfl

/-- The block minima of `setPartitionOfBSP b` equal `b.left`. -/
@[simp]
theorem blockMins_setPartitionOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    blockMins (setPartitionOfBSP b) = b.left := by
  rw [setPartitionOfBSP_def]
  exact blockMins_finpartitionOfNestedPairs _ _ _ _ _ _ _ _ _ _

/-- The block maxima of `setPartitionOfBSP b` equal `b.right`. -/
@[simp]
theorem blockMaxs_setPartitionOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    blockMaxs (setPartitionOfBSP b) = b.right := by
  rw [setPartitionOfBSP_def]
  exact blockMaxs_finpartitionOfNestedPairs _ _ _ _ _ _ _ _ _ _

/-- Applying `setPartitionPsi` to `setPartitionOfBSP b` recovers `b`. -/
@[simp]
theorem setPartitionPsi_setPartitionOfBSP {n : ℕ} (b : BalancedSpacedParenthesis n) :
    setPartitionPsi (setPartitionOfBSP b) = b := by
  apply BalancedSpacedParenthesis.ext
  · rw [setPartitionPsi_left, blockMins_setPartitionOfBSP]
  · rw [setPartitionPsi_right, blockMaxs_setPartitionOfBSP]

/-- Surjectivity of `Ψ` (`setPartitionPsi`): every balanced spaced parenthesization `b` is
realized as `setPartitionPsi P` for some set partition `P` of `Fin n`. -/
theorem setPartitionPsi_surjective (n : ℕ) : Function.Surjective (@setPartitionPsi n) :=
  fun b ↦ ⟨setPartitionOfBSP b, setPartitionPsi_setPartitionOfBSP b⟩

end SetPartitionSurjective

/-! ### 3. Fiber cardinality and bijection `Ψ'` -/

section FinpartitionEquivGBSP

/-- Exact fiber cardinality formula for `Ψ` (`setPartitionPsi`): the number of set partitions `P`
of `Fin n` with `setPartitionPsi P = b` equals `∏ i ∉ b.left, b.depth i`. -/
theorem card_fiber_setPartitionPsi (n : ℕ) (b : BalancedSpacedParenthesis n) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        setPartitionPsi P = b).card =
      ∏ i ∈ Finset.univ.filter (· ∉ b.left), b.depth i := by
  have hfilter :
      (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          setPartitionPsi P = b) =
        Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          blockMins P = b.left ∧ blockMaxs P = b.right := by
    ext P
    simp [BalancedSpacedParenthesis.ext_iff]
  rw [hfilter, card_filter_blockMins_blockMaxs_eq b.left b.right b.card_eq]
  exact Finset.prod_congr rfl fun i _ ↦ openBlockCount_eq_depth b i

private noncomputable def finpartitionFiberEquivDepth {n : ℕ}
    (b : BalancedSpacedParenthesis n) :
    {P : Finpartition (Finset.univ : Finset (Fin n)) // setPartitionPsi P = b} ≃
      ((i : {i : Fin n // i ∉ b.left}) → Fin (b.depth i.1)) :=
  let eSub :
      {P : Finpartition (Finset.univ : Finset (Fin n)) // setPartitionPsi P = b} ≃
        {P : Finpartition (Finset.univ : Finset (Fin n)) //
          blockMins P = b.left ∧ blockMaxs P = b.right} :=
    Equiv.subtypeEquivRight fun P ↦ by simp [BalancedSpacedParenthesis.ext_iff]
  let ePi :
      ((i : {i : Fin n // i ∉ b.left}) → Fin (openBlockCount b.left b.right i.1)) ≃
        ((i : {i : Fin n // i ∉ b.left}) → Fin (b.depth i.1)) :=
    Equiv.piCongrRight fun i ↦ finCongr (openBlockCount_eq_depth b i.1)
  eSub.trans ((finpartitionFiberEquiv b.left b.right b.card_eq).trans ePi)

/-- Bijection `Ψ' : Finpartition (Finset.univ : Finset (Fin n)) ≃ GBalancedSpacedParenthesis n`
between set partitions of `Fin n` and `g`-balanced spaced parenthesizations. -/
noncomputable def finpartitionEquivGBSP (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) ≃ GBalancedSpacedParenthesis n :=
  (Equiv.sigmaFiberEquiv (@setPartitionPsi n)).symm.trans
    ((Equiv.sigmaCongrRight finpartitionFiberEquivDepth).trans
      (gBalancedSpacedParenthesisEquivSigma n).symm)

/-- Underlying balanced spaced parenthesization of `finpartitionEquivGBSP n P`. -/
@[simp]
theorem finpartitionEquivGBSP_apply_bsp {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (finpartitionEquivGBSP n P).bsp = setPartitionPsi P := by
  rfl

/-- Image under `setPartitionPsi` of `(finpartitionEquivGBSP n).symm g`. -/
@[simp]
theorem setPartitionPsi_finpartitionEquivGBSP_symm {n : ℕ}
    (g : GBalancedSpacedParenthesis n) :
    setPartitionPsi ((finpartitionEquivGBSP n).symm g) = g.bsp := by
  rw [← finpartitionEquivGBSP_apply_bsp, Equiv.apply_symm_apply]

/-- The total number of `g`-balanced spaced parenthesizations of length `n` equals `n.bell`. -/
theorem card_gBalancedSpacedParenthesis_eq_bell (n : ℕ) :
    Fintype.card (GBalancedSpacedParenthesis n) = n.bell := by
  rw [← Fintype.card_congr (finpartitionEquivGBSP n), card_finpartition_univ]

end FinpartitionEquivGBSP

/-! ### 4. Main bijection and Bell-number enumeration -/

section MainBijection

/-- **Main bijection**: explicit equivalence between outcomes of length-`n` Lehmer parking
functions and set partitions of `Fin n`, formed by composing `Φ'` and `(Ψ')⁻¹`. -/
noncomputable def lehmerOutcomesEquivFinpartition (n : ℕ) :
    {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n} ≃
      Finpartition (Finset.univ : Finset (Fin n)) :=
  (lehmerOutcomesEquivNonIntersectingArmLeg n).trans
    ((nonIntersectingArmLegEquivGBSP n).trans (finpartitionEquivGBSP n).symm)

/-- `lehmerOutcomesEquivFinpartition` intertwines `armLegPhiOfOutcome` with `setPartitionPsi`. -/
@[simp]
theorem setPartitionPsi_lehmerOutcomesEquivFinpartition {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n}) :
    setPartitionPsi (lehmerOutcomesEquivFinpartition n π) = armLegPhiOfOutcome π := by
  simp [lehmerOutcomesEquivFinpartition, armLegPhiOfOutcome_def]

/-- The inverse of `lehmerOutcomesEquivFinpartition` intertwines `setPartitionPsi` with
`armLegPhiOfOutcome`. -/
@[simp]
theorem armLegPhiOfOutcome_lehmerOutcomesEquivFinpartition_symm {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    armLegPhiOfOutcome ((lehmerOutcomesEquivFinpartition n).symm P) = setPartitionPsi P := by
  rw [← setPartitionPsi_lehmerOutcomesEquivFinpartition, Equiv.apply_symm_apply]

/-- Main bijection phrased directly on `{π : Equiv.Perm (Fin n) // IsLehmerOutcome π}`. -/
noncomputable def isLehmerOutcomeEquivFinpartition (n : ℕ) :
    {π : Equiv.Perm (Fin n) // IsLehmerOutcome π} ≃
      Finpartition (Finset.univ : Finset (Fin n)) :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_lehmerOutcomes.symm).trans
    (lehmerOutcomesEquivFinpartition n)

/-- The number of Lehmer parking function outcomes of length `n` equals the number of set
partitions of `Fin n`. -/
theorem card_lehmerOutcomes_eq_card_finpartition (n : ℕ) :
    (lehmerOutcomes n).card = Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (lehmerOutcomesEquivFinpartition n)

/-- **Bell-number enumeration of Lehmer outcomes**: for every `n : ℕ`,
`|(lehmerOutcomes n)| = n.bell`. -/
theorem card_lehmerOutcomes (n : ℕ) : (lehmerOutcomes n).card = n.bell :=
  (card_lehmerOutcomes_eq_card_finpartition n).trans (card_finpartition_univ n)

end MainBijection

/-! ### 5. Small-`n` checks, running witness, and Catalan inclusion -/

section VerificationAndCatalan

/-- At `n = 0`, there is `0.bell = 1` Lehmer parking function outcome. -/
theorem card_lehmerOutcomes_zero : (lehmerOutcomes 0).card = 1 := by
  rw [card_lehmerOutcomes, Nat.bell_zero]

/-- At `n = 1`, there is `1.bell = 1` Lehmer parking function outcome. -/
theorem card_lehmerOutcomes_one : (lehmerOutcomes 1).card = 1 := by
  rw [card_lehmerOutcomes, Nat.bell_one]

/-- At `n = 2`, there are `2.bell = 2` Lehmer parking function outcomes. -/
theorem card_lehmerOutcomes_two : (lehmerOutcomes 2).card = 2 := by
  rw [card_lehmerOutcomes, Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

/-- At `n = 3`, there are `3.bell = 5` Lehmer parking function outcomes. -/
theorem card_lehmerOutcomes_three : (lehmerOutcomes 3).card = 5 := by
  rw [card_lehmerOutcomes_eq_card_finpartition, card_finpartition_univ_three]

/-- At `n = 4`, there are `4.bell = 15` Lehmer parking function outcomes. -/
theorem card_lehmerOutcomes_four : (lehmerOutcomes 4).card = 15 := by
  rw [card_lehmerOutcomes_eq_card_nonIntersectingArmLegPerm, card_nonIntersectingArmLegPerm_fin4]

/-- Verification that the fourth Bell number equals `15`. -/
theorem bell_four : Nat.bell 4 = 15 :=
  (card_lehmerOutcomes 4).symm.trans card_lehmerOutcomes_four

/-- Combinatorial inequality `catalan n ≤ n.bell`, obtained from the inclusion of weakly decreasing
Lehmer parking function outcomes into all Lehmer parking function outcomes. -/
theorem catalan_le_bell (n : ℕ) : catalan n ≤ n.bell := by
  rw [← card_antitoneLehmerOutcomes n, ← card_lehmerOutcomes n]
  exact Finset.card_le_card (antitoneLehmerOutcomes_subset_lehmerOutcomes n)

/-- At `n = 3`, every Lehmer outcome is already realized by a weakly decreasing Lehmer parking
function (`C_3 = 5 = B_3`). -/
theorem antitoneLehmerOutcomes_three_eq_lehmerOutcomes_three :
    antitoneLehmerOutcomes 3 = lehmerOutcomes 3 := by
  refine Finset.eq_of_subset_of_card_le (antitoneLehmerOutcomes_subset_lehmerOutcomes 3) ?_
  rw [card_antitoneLehmerOutcomes, catalan_three, card_lehmerOutcomes_three]

/-- The permutation `1324` on `Fin 4` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
@[expose]
def perm1324Fin4 : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv := by decide
  right_inv := by decide

/-- Pointwise evaluation of `perm1324Fin4`. -/
@[simp, grind =]
theorem perm1324Fin4_apply (i : Fin 4) :
    perm1324Fin4 i = (![0, 2, 1, 3] : Fin 4 → Fin 4) i := by
  rfl

/-- `perm1324Fin4` has a non-intersecting arm-leg diagram and hence is a Lehmer outcome. -/
theorem perm1324Fin4_mem_lehmerOutcomes : perm1324Fin4 ∈ lehmerOutcomes 4 := by
  rw [mem_lehmerOutcomes_iff_hasNonIntersectingArmLeg]
  decide

/-- `perm1324Fin4` contains the pattern `132` and therefore is not the outcome of any weakly
decreasing Lehmer parking function. -/
theorem perm1324Fin4_notMem_antitoneLehmerOutcomes :
    perm1324Fin4 ∉ antitoneLehmerOutcomes 4 := by
  rw [mem_antitoneLehmerOutcomes_iff_avoids132]
  decide

/-- At `n = 4`, weakly decreasing Lehmer outcomes form a strict subset of all Lehmer outcomes
(`C_4 = 14 < 15 = B_4`), separated by `perm1324Fin4`. -/
theorem antitoneLehmerOutcomes_ssubset_lehmerOutcomes_four :
    antitoneLehmerOutcomes 4 ⊂ lehmerOutcomes 4 ∧
      (antitoneLehmerOutcomes 4).card = 14 ∧ (lehmerOutcomes 4).card = 15 := by
  refine ⟨Finset.ssubset_iff_subset_ne.mpr
      ⟨antitoneLehmerOutcomes_subset_lehmerOutcomes 4, fun heq ↦
        perm1324Fin4_notMem_antitoneLehmerOutcomes (heq ▸ perm1324Fin4_mem_lehmerOutcomes)⟩,
    ?_, card_lehmerOutcomes_four⟩
  rw [card_antitoneLehmerOutcomes, catalan_succ, Fin.sum_univ_four]
  simp [catalan_zero, catalan_one, catalan_two, catalan_three]

/-- Running witness on `Fin 6`: the non-intersecting permutation `π = 341526` and the set
partition `P = {{0, 3}, {1, 2, 5}, {4}}` map to the same balanced spaced parenthesization
`({0, 1, 4}, {3, 4, 5})`, and `lehmerOutcomesEquivFinpartition 6` sends `π` to a partition with the
same `(blockMins, blockMaxs)`. -/
theorem mainBijection_running_example_fin6 :
    ∃ (hπ : perm341526Fin6 ∈ lehmerOutcomes 6)
      (P : Finpartition (Finset.univ : Finset (Fin 6))),
      P.parts = ({({0, 3} : Finset (Fin 6)), {1, 2, 5}, {4}} : Finset (Finset (Fin 6))) ∧
        armLegPhiOfOutcome ⟨perm341526Fin6, hπ⟩ = setPartitionPsi P ∧
        setPartitionPsi (lehmerOutcomesEquivFinpartition 6 ⟨perm341526Fin6, hπ⟩) =
          setPartitionPsi P := by
  have hπ : perm341526Fin6 ∈ lehmerOutcomes 6 :=
    mem_lehmerOutcomes.mpr isLehmerOutcome_perm341526Fin6
  let parts6 : Finset (Finset (Fin 6)) := {({0, 3} : Finset (Fin 6)), {1, 2, 5}, {4}}
  let P : Finpartition (Finset.univ : Finset (Fin 6)) :=
    { parts := parts6
      supIndep := Finset.supIndep_iff_disjoint_erase.2 (by decide)
      sup_parts := by decide
      bot_notMem := by decide }
  have hbsp : armLegPhiOfOutcome ⟨perm341526Fin6, hπ⟩ = setPartitionPsi P := by
    apply BalancedSpacedParenthesis.ext
    · rw [armLegPhiOfOutcome_left, setPartitionPsi_left, blockMins_def]
      ext x
      simp only [mem_permArms, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      revert x
      decide
    · rw [armLegPhiOfOutcome_right, setPartitionPsi_right, blockMaxs_def]
      ext x
      simp only [mem_permLegs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      revert x
      decide
  exact ⟨hπ, P, rfl, hbsp,
    (setPartitionPsi_lehmerOutcomesEquivFinpartition ⟨perm341526Fin6, hπ⟩).trans hbsp⟩

end VerificationAndCatalan

end Papers.arxiv_2603_20535

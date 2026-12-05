module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Papers.lipics_icalp_2026_106.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Connection to Matrix Rigidity (Section 4, Theorem 1, Theorem 28, Lemma 29, Corollary 33)

This module formalizes the connection between spiky rank, sparsity, and matrix rigidity from
Section 1.2.1 and Section 4:

- **Definition 27**: Matrix rigidity (`matrixRigidity`), reusing `Matrix.rigidity` from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity` and proving equivalence with the
  sparsity formulation `min { sparsity C | M = A + C, A.rank ≤ r }`.
- **Lemma 29**: Every matrix `M` over an arbitrary field `K` with at most `m` nonzero entries
  satisfies `spikyRank M ≤ 2 * √m` (and `spikyRank M ^ 2 ≤ 4 * sparsity M`).
- **Counterexample witness** for the informal Section 1.2.5.3 remark `spr(M) ≤ √m`: the `2 × 2`
  matrix `![![1, 1], ![1, 0]]` has sparsity `3` and spiky rank `2 > √3`.
- **Theorem 28 and Theorem 1**: For any field `K`, matrix `M`, and `r ≤ spikyRank M`,
  `M.rigidity r ≥ (spikyRank M - r)^2 / 4`.
- **Corollary 33 (quantitative rigidity implication)**: A spiky rank lower bound of
  `N / 2 ^ ((log₂ log₂ N)^c)` yields the Razborov–Wunderlich rigidity lower bound
  `Ω(N^2 / 2 ^ (2 * (log₂ log₂ N)^c))`.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix
open scoped BigOperators Matrix

/-- **Definition 27 (Rigidity)**: Re-export of `Matrix.rigidity` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity`. -/
noncomputable abbrev matrixRigidity {m n K : Type*} [Fintype n] [Field K] [Finite m]
    (M : Matrix m n K) (r : ℕ) : ℕ :=
  Matrix.rigidity M r

/-- Equivalence of `matrixRigidity` with the additive decomposition `M = A + C` formulation of
Definition 27. -/
theorem matrixRigidity_eq_sInf_sparsity {m n K : Type*} [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) (r : ℕ) :
    matrixRigidity M r =
      sInf {s : ℕ | ∃ A C : Matrix m n K, M = A + C ∧ A.rank ≤ r ∧ sparsity C ≤ s} := by
  have hne : {s : ℕ | ∃ A C : Matrix m n K, M = A + C ∧ A.rank ≤ r ∧ sparsity C ≤ s}.Nonempty :=
    ⟨sparsity M, 0, M, by simp, by simp, le_rfl⟩
  apply le_antisymm
  · obtain ⟨A, C, hM, hArk, hC⟩ := Nat.sInf_mem hne
    have hle : M.rigidity r ≤ Matrix.diffCount M A := Matrix.rigidity_le hArk
    rw [diffCount_eq_sparsity_sub] at hle
    have hMA : M - A = C := by rw [hM]; abel
    rw [hMA] at hle
    exact hle.trans hC
  · obtain ⟨A, hArk, hdiff⟩ := Matrix.exists_rigidity_eq M r
    refine Nat.sInf_le ⟨A, M - A, by abel, hArk, ?_⟩
    rw [← diffCount_eq_sparsity_sub, hdiff]

section SparsityBound

variable {m n K : Type*}

/-- Any matrix with at most one nonzero entry in every row is spiky. -/
theorem isSpiky_of_row_card_le_one [Finite n] [Field K] (M : Matrix m n K)
    (hrow : ∀ i : m, ∀ j₁ j₂ : n, M i j₁ ≠ 0 → M i j₂ ≠ 0 → j₁ = j₂) :
    IsSpiky M := by
  classical
  have := Fintype.ofFinite n
  let e := Fintype.equivFin n
  let B : Matrix m n K := Matrix.of fun i j => if M i j ≠ 0 then 1 else 0
  have hB : IsBlocky B := by
    refine ⟨Fintype.card n, fun l => {i | M i (e.symm l) ≠ 0}, fun l => {e.symm l},
      ?_, ?_, fun i j => ?_⟩
    · intro a b hab
      refine Set.disjoint_left.mpr fun i ha hb => hab ?_
      exact e.symm.injective (hrow i _ _ ha hb)
    · intro a b hab
      exact Set.disjoint_singleton.mpr fun h => hab (e.symm.injective h)
    · simp only [B, Matrix.of_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hM : M i j ≠ 0
      · have hex : ∃ l, M i (e.symm l) ≠ 0 ∧ j = e.symm l :=
          ⟨e j, by simpa using hM, (e.symm_apply_apply j).symm⟩
        simp [hM, hex]
      · have hnex : ¬ ∃ l, M i (e.symm l) ≠ 0 ∧ j = e.symm l := by
          rintro ⟨l, hl, rfl⟩; exact hM hl
        simp [hM, hnex]
  refine ⟨B, fun i => ∑ j, M i j, fun _ => 1, hB, ?_⟩
  ext i j
  simp only [Matrix.hadamard_apply, B, Matrix.of_apply, Matrix.vecMulVec_apply, mul_one]
  split_ifs with hM
  · rw [one_mul]
    symm
    refine Finset.sum_eq_single j (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ j) h)
    by_contra hMb
    exact hb (hrow i b j hMb hM)
  · push Not at hM
    simp [hM]

/-- Any matrix with at most `t` nonzero entries in every row has spiky rank at most `t`. -/
theorem spikyRank_le_of_row_card_le [Finite m] [Fintype n] [DecidableEq K] [Field K]
    (t : ℕ) (M : Matrix m n K)
    (hrow : ∀ i : m, (Finset.univ.filter fun j : n => M i j ≠ 0).card ≤ t) :
    spikyRank M ≤ t := by
  induction t generalizing M with
  | zero =>
    have hM0 : M = 0 := by
      ext i j
      have hc := Nat.eq_zero_of_le_zero (hrow i)
      have hemp := Finset.card_eq_zero.mp hc
      by_contra hne
      have hne' : M i j ≠ 0 := by simpa using hne
      have hmem : j ∈ Finset.univ.filter (fun j : n => M i j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty j hmem
    simp [hM0, spikyRank_zero]
  | succ t ih =>
    classical
    -- Pick one nonzero column per nonzero row.
    let pick : m → Option n := fun i =>
      if h : (Finset.univ.filter fun j : n => M i j ≠ 0).Nonempty
      then some h.choose
      else none
    let A : Matrix m n K := Matrix.of fun i j => if pick i = some j then M i j else 0
    have hA : IsSpiky A := by
      refine isSpiky_of_row_card_le_one A fun i j₁ j₂ h₁ h₂ => ?_
      have hp₁ : pick i = some j₁ := by
        by_contra hne; exact h₁ (by simp [A, hne])
      have hp₂ : pick i = some j₂ := by
        by_contra hne; exact h₂ (by simp [A, hne])
      exact Option.some.inj (hp₁.symm.trans hp₂)
    have hrest : ∀ i : m, (Finset.univ.filter fun j : n => (M - A) i j ≠ 0).card ≤ t := by
      intro i
      by_cases hne : (Finset.univ.filter fun j : n => M i j ≠ 0).Nonempty
      · set j₀ := hne.choose with hj₀
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : n => M i j ≠ 0) := hne.choose_spec
        have hpick : pick i = some j₀ := by simp [pick, hne, hj₀]
        have hsub : (Finset.univ.filter fun j : n => (M - A) i j ≠ 0) ⊆
            (Finset.univ.filter fun j : n => M i j ≠ 0).erase j₀ := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply, A,
            Matrix.of_apply, hpick, Option.some.injEq] at hj
          rw [Finset.mem_erase]
          by_cases hjj : j = j₀
          · subst hjj; simp at hj
          · refine ⟨hjj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
            have hne' : j₀ ≠ j := Ne.symm hjj
            simpa [hne'] using hj
        calc (Finset.univ.filter fun j : n => (M - A) i j ≠ 0).card
            ≤ ((Finset.univ.filter fun j : n => M i j ≠ 0).erase j₀).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun j : n => M i j ≠ 0).card - 1 :=
              Finset.card_erase_of_mem hj₀_mem
          _ ≤ t := by have := hrow i; omega
      · have hemp : Finset.univ.filter (fun j : n => M i j ≠ 0) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        have hpick : pick i = none := by simp [pick, hne]
        have h0 : (Finset.univ.filter fun j : n => (M - A) i j ≠ 0) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply, A,
            Matrix.of_apply, hpick, reduceCtorEq, ↓reduceIte, sub_zero, Finset.notMem_empty,
            iff_false, not_not]
          by_contra hMj
          have hmem : j ∈ Finset.univ.filter (fun j : n => M i j ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hMj⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty j hmem
        rw [h0]
        simp
    have hMA : M = A + (M - A) := by abel
    calc spikyRank M
        = spikyRank (A + (M - A)) := by rw [← hMA]
      _ ≤ spikyRank A + spikyRank (M - A) := spikyRank_add_le A (M - A)
      _ ≤ 1 + t := Nat.add_le_add hA.spikyRank_le_one (ih (M - A) hrest)
      _ = t + 1 := Nat.add_comm 1 t

/-- A matrix supported on a single row has spiky rank at most `1`. -/
private theorem isSpiky_single_row [DecidableEq m] [Semiring K] (i₀ : m) (r : n → K) :
    IsSpiky (Matrix.of fun i j => if i = i₀ then r j else 0) := by
  refine isSpiky_vecMulVec (fun i => if i = i₀ then 1 else 0) r |> fun h => ?_
  convert h using 1
  ext i j
  by_cases hi : i = i₀ <;> simp [Matrix.vecMulVec_apply, hi]

/-- **Lemma 29 (integer form)**: Over any field `K`, `spikyRank M ≤ 2 * Nat.sqrt (sparsity M)`. -/
theorem spikyRank_le_two_mul_natSqrt_sparsity [Finite m] [Finite n] [Field K]
    (M : Matrix m n K) :
    spikyRank M ≤ 2 * Nat.sqrt (sparsity M) := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  set s := sparsity M
  set t := Nat.sqrt s
  let heavy : Finset m := Finset.univ.filter fun i =>
    t < (Finset.univ.filter fun j : n => M i j ≠ 0).card
  let M_heavy : Matrix m n K := Matrix.of fun i j => if i ∈ heavy then M i j else 0
  let M_light : Matrix m n K := Matrix.of fun i j => if i ∈ heavy then 0 else M i j
  have hsplit : M = M_heavy + M_light := by
    ext i j
    by_cases hi : i ∈ heavy <;> simp [M_heavy, M_light, hi]
  -- Bound `#heavy ≤ t` by double counting nonzero entries.
  have hheavy_card : heavy.card ≤ t := by
    have hsum : heavy.card * (t + 1) ≤ s := by
      calc heavy.card * (t + 1)
          = ∑ _i ∈ heavy, (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ heavy, (Finset.univ.filter fun j : n => M i j ≠ 0).card := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : m, (Finset.univ.filter fun j : n => M i j ≠ 0).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = s := (sparsity_eq_sum M).symm
    have hlt : s < (t + 1) * (t + 1) := Nat.lt_succ_sqrt s
    have hprod : heavy.card * (t + 1) < (t + 1) * (t + 1) := lt_of_le_of_lt hsum hlt
    have hlt2 : heavy.card < t + 1 := Nat.lt_of_mul_lt_mul_right hprod
    omega
  -- `M_heavy` is the sum of `#heavy` single-row (hence spiky) matrices.
  have hheavy_spr : spikyRank M_heavy ≤ heavy.card := by
    have hsum_eq : M_heavy = ∑ i₀ ∈ heavy, Matrix.of fun i j => if i = i₀ then M i₀ j else 0 := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hi : i ∈ heavy
      · rw [Finset.sum_eq_single i]
        · simp [M_heavy, hi]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hni; exact absurd hi hni
      · simp only [M_heavy, Matrix.of_apply, hi, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : i ≠ b := fun h => hi (h ▸ hb)
        simp [hne]
    rw [hsum_eq]
    calc spikyRank (∑ i₀ ∈ heavy, Matrix.of fun i j => if i = i₀ then M i₀ j else 0)
        ≤ ∑ i₀ ∈ heavy, spikyRank (Matrix.of fun i j => if i = i₀ then M i₀ j else 0) :=
          spikyRank_sum_le heavy _
      _ ≤ ∑ _i₀ ∈ heavy, 1 := Finset.sum_le_sum fun i₀ _ =>
          (isSpiky_single_row i₀ (M i₀)).spikyRank_le_one
      _ = heavy.card := by simp
  -- `M_light` has at most `t` nonzero entries per row.
  have hlight_spr : spikyRank M_light ≤ t := by
    refine spikyRank_le_of_row_card_le t M_light fun i => ?_
    by_cases hi : i ∈ heavy
    · have hemp : Finset.univ.filter (fun j : n => M_light i j ≠ 0) = ∅ := by
        ext j; simp [M_light, hi]
      simp [hemp]
    · have hle : (Finset.univ.filter fun j : n => M i j ≠ 0).card ≤ t := by
        simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact hi
      have heq : (Finset.univ.filter fun j : n => M_light i j ≠ 0) =
          (Finset.univ.filter fun j : n => M i j ≠ 0) := by
        ext j; simp [M_light, hi]
      rw [heq]; exact hle
  calc spikyRank M
      = spikyRank (M_heavy + M_light) := by rw [hsplit]
    _ ≤ spikyRank M_heavy + spikyRank M_light := spikyRank_add_le _ _
    _ ≤ t + t := Nat.add_le_add (hheavy_spr.trans hheavy_card) hlight_spr
    _ = 2 * t := by omega

/-- **Lemma 29 (squared integer form)**: `spikyRank M ^ 2 ≤ 4 * sparsity M`. -/
theorem spikyRank_sq_le_four_mul_sparsity [Finite m] [Finite n] [Field K]
    (M : Matrix m n K) :
    spikyRank M ^ 2 ≤ 4 * sparsity M := by
  have h := spikyRank_le_two_mul_natSqrt_sparsity M
  have hsq : Nat.sqrt (sparsity M) * Nat.sqrt (sparsity M) ≤ sparsity M := Nat.sqrt_le _
  nlinarith

/-- **Lemma 29 (real form)**: For any matrix `M` over a field `K` with at most `k` nonzero entries,
`spr^K(M) ≤ 2 √k`. -/
theorem spikyRank_le_two_mul_sqrt_sparsity [Finite m] [Finite n] [Field K]
    (M : Matrix m n K) {k : ℕ} (hk : sparsity M ≤ k) :
    (spikyRank M : ℝ) ≤ 2 * Real.sqrt k := by
  have hsq : (spikyRank M : ℝ) ^ 2 ≤ (2 * Real.sqrt k) ^ 2 := by
    have h1 : (spikyRank M : ℝ) ^ 2 ≤ 4 * (sparsity M : ℝ) := by
      exact_mod_cast spikyRank_sq_le_four_mul_sparsity M
    have h2 : (sparsity M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h3 : (2 * Real.sqrt k) ^ 2 = 4 * (k : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
    linarith
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

/-- Witness for the informal remark in Section 1.2.5.3 (`spr(M) ≤ √m` without the factor of `2`
from Lemma 29): the `2 × 2` matrix `M = ![![1, 1], ![1, 0]]` has sparsity `3` and spiky rank `2`,
strictly exceeding `√3`. -/
theorem exists_spikyRank_gt_sqrt_sparsity :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      sparsity M = 3 ∧ spikyRank M = 2 ∧ Real.sqrt (sparsity M) < (spikyRank M : ℝ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 0]]
  have hspar : sparsity M = 3 := by
    rw [sparsity_eq_sum, Fin.sum_univ_two]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two, M]
    norm_num
  have hle : spikyRank M ≤ 2 := by
    have h1 := spikyRank_le_rank M
    have h2 : M.rank ≤ 2 := by
      exact (Matrix.rank_le_card_width M).trans (by simp)
    exact h1.trans h2
  have hnot1 : ¬ spikyRank M ≤ 1 := by
    intro h
    rcases spikyRank_le_iff.mp h with ⟨S, hS, hM⟩
    have hS0 : IsSpiky M := by
      rw [hM, Fin.sum_univ_one]
      exact hS 0
    rcases hS0.exists_tight_blocky with ⟨k, R, C, u, v, hR, hC, hu, hv, hMeq⟩
    have h00 : ∃ l, (0 : Fin 2) ∈ R l ∧ (0 : Fin 2) ∈ C l := by
      by_contra hnex
      have := hMeq 0 0
      simp [M, hnex] at this
    have h01 : ∃ l, (0 : Fin 2) ∈ R l ∧ (1 : Fin 2) ∈ C l := by
      by_contra hnex
      have := hMeq 0 1
      simp [M, hnex] at this
    have h10 : ∃ l, (1 : Fin 2) ∈ R l ∧ (0 : Fin 2) ∈ C l := by
      by_contra hnex
      have := hMeq 1 0
      simp [M, hnex] at this
    rcases h00 with ⟨l₀, h0R, h0C⟩
    rcases h01 with ⟨l₁, h0R', h1C⟩
    rcases h10 with ⟨l₂, h1R, h0C'⟩
    have hl₁ : l₀ = l₁ := by
      by_contra hne
      exact Set.disjoint_left.mp (hR hne) h0R h0R'
    have hl₂ : l₀ = l₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hC hne) h0C h0C'
    subst hl₁; subst hl₂
    have h11 : ∃ l, (1 : Fin 2) ∈ R l ∧ (1 : Fin 2) ∈ C l := ⟨l₀, h1R, h1C⟩
    have hM11 := hMeq 1 1
    have hprod_ne : u 1 * v 1 ≠ 0 := mul_ne_zero (hu l₀ 1 h1R) (hv l₀ 1 h1C)
    have hM11_zero : M 1 1 = 0 := by simp [M]
    rw [hM11_zero] at hM11
    simp only [h11, ↓reduceIte] at hM11
    exact hprod_ne hM11.symm
  have hspr : spikyRank M = 2 := by omega
  refine ⟨M, hspar, hspr, ?_⟩
  rw [hspar, hspr]
  push_cast
  have hsq : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

end SparsityBound

section RigidityBounds

variable {m n K : Type*}

/-- **Theorem 28 (integer form)**: Over any field `K`, for any matrix `M` and `r ≤ spr^K(M)`,
`(spr^K(M) - r)^2 ≤ 4 * R_M^K(r)`. -/
theorem spikyRank_sub_sq_le_four_mul_rigidity [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) (r : ℕ) :
    (spikyRank M - r) ^ 2 ≤ 4 * matrixRigidity M r := by
  obtain ⟨A, hArk, hdiff⟩ := Matrix.exists_rigidity_eq M r
  have hM : M = A + (M - A) := by abel
  have hadd : spikyRank M ≤ spikyRank A + spikyRank (M - A) := by
    conv_lhs => rw [hM]
    exact spikyRank_add_le A (M - A)
  have hA : spikyRank A ≤ r := (spikyRank_le_rank A).trans hArk
  have hC : spikyRank (M - A) ^ 2 ≤ 4 * matrixRigidity M r := by
    calc spikyRank (M - A) ^ 2
        ≤ 4 * sparsity (M - A) := spikyRank_sq_le_four_mul_sparsity (M - A)
      _ = 4 * Matrix.diffCount M A := by rw [diffCount_eq_sparsity_sub]
      _ = 4 * matrixRigidity M r := by rw [hdiff]
  have hsub : spikyRank M - r ≤ spikyRank (M - A) := by omega
  exact (Nat.pow_le_pow_left hsub 2).trans hC

/-- **Theorem 28 (real form)**: Let `M` be a matrix over a field `K` and `r ≤ spr^K(M)`. Then
`R_M^K(r) ≥ (spr^K(M) - r)^2 / 4`. -/
theorem rigidity_ge_spikyRank_sub_sq_div_four [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) {r : ℕ} (hr : r ≤ spikyRank M) :
    ((spikyRank M : ℝ) - (r : ℝ)) ^ 2 / 4 ≤ (matrixRigidity M r : ℝ) := by
  have hnat : ((spikyRank M - r : ℕ) : ℝ) ^ 2 ≤ 4 * (matrixRigidity M r : ℝ) := by
    exact_mod_cast spikyRank_sub_sq_le_four_mul_rigidity M r
  rw [Nat.cast_sub hr] at hnat
  linarith

/-- **Theorem 1 (real specialization)**: Let `M` be a real matrix and `r ≤ spr(M)`. Then
`R_M(r) ≥ (spr(M) - r)^2 / 4`. -/
theorem real_rigidity_ge_spikyRank_sub_sq_div_four [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {r : ℕ} (hr : r ≤ spikyRank M) :
    ((spikyRank M : ℝ) - (r : ℝ)) ^ 2 / 4 ≤ (matrixRigidity M r : ℝ) :=
  rigidity_ge_spikyRank_sub_sq_div_four M hr

/-- **Corollary 33 (quantitative rigidity implication)**: If an `N × N` matrix `M` over a field `K`
satisfies `spr^K(M) ≥ N / 2 ^ ((log₂ log₂ N)^c)` and `r ≤ spr^K(M) / 2`, then
`R_M^K(r) ≥ N^2 / (16 * 2 ^ (2 * (log₂ log₂ N)^c))`. Together with Wunderlich [38, Theorem 5.15],
this places any such explicit Boolean matrix family outside `PH^cc`. -/
theorem rigidity_ge_of_spikyRank_ge_div_exp_loglog [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) {N r : ℕ} {c : ℝ}
    (hspr : (N : ℝ) / (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 N) ^ c) ≤ (spikyRank M : ℝ))
    (hr : (r : ℝ) ≤ (spikyRank M : ℝ) / 2) :
    (N : ℝ) ^ 2 / (16 * (2 : ℝ) ^ (2 * Real.logb 2 (Real.logb 2 N) ^ c)) ≤
      (matrixRigidity M r : ℝ) := by
  have hr_le : r ≤ spikyRank M := by
    have : (r : ℝ) ≤ (spikyRank M : ℝ) := by linarith
    exact_mod_cast this
  have hrig := rigidity_ge_spikyRank_sub_sq_div_four M hr_le
  set E : ℝ := (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 N) ^ c)
  have hEpos : 0 < E := Real.rpow_pos_of_pos (by norm_num) _
  have hdiff : (N : ℝ) / (2 * E) ≤ (spikyRank M : ℝ) - (r : ℝ) := by
    have : (N : ℝ) / (2 * E) = ((N : ℝ) / E) / 2 := by ring
    linarith
  have hsq : ((N : ℝ) / (2 * E)) ^ 2 / 4 ≤ ((spikyRank M : ℝ) - (r : ℝ)) ^ 2 / 4 := by
    have hnn : 0 ≤ (N : ℝ) / (2 * E) := by positivity
    nlinarith
  have hEsq : E ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (Real.logb 2 N) ^ c) := by
    dsimp only [E]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hEq : ((N : ℝ) / (2 * E)) ^ 2 / 4 =
      (N : ℝ) ^ 2 / (16 * (2 : ℝ) ^ (2 * Real.logb 2 (Real.logb 2 N) ^ c)) := by
    rw [← hEsq]
    field_simp [hEpos.ne']
    ring
  linarith

end RigidityBounds

end Papers.lipics_icalp_2026_106

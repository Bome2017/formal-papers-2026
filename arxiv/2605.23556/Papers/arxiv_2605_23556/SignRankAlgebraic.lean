module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_23556.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebraic Sign Rank and Vandermonde Margin Bounds for Sparse Matrices

Formalization of `thm:signrankforsparse` and `cor:marginalgebraic` from Bangachev, Bresler,
Kogan, and Polyanskiy ("Is Dimensionality a Barrier for Retrieval Models?", `arXiv:2605.23556v1`),
proved under standard Lean axioms:

1. `IsAntipodallyShattered` and `dualSignRank`: antipodal shattering of column subsets and dual
   sign rank, with `dualSignRank_le_signRank` and `dualSignRank_kSubsetIncidenceMatrix_ge`.
2. `restrictedMargin_two_mul_add_one_ge` (`cor:marginalgebraic`): explicit Vandermonde-polynomial
   margin lower bound `(2 * n) ^ (-2k) * (2 * k) ^ (-1/4) ≤ restrictedMargin (2 * k + 1) A`
   for every nonempty `k`-sparse binary matrix `A` (`1 ≤ k`).
3. `signRank_le_two_mul_add_one`, `two_mul_add_one_le_signRank_kSubset`,
   `dualSignRank_kSubsetIncidenceMatrix_eq`, and `signRank_kSubsetIncidenceMatrix_eq`
   (`thm:signrankforsparse`): exact sign rank `2 * k + 1` for `kSubsetIncidenceMatrix n k` when
   `3 * k + 1 ≤ n`.
-/

public section

namespace Papers.arxiv_2605_23556

open scoped BigOperators InnerProductSpace Matrix

/-! ## 1. Antipodal Shattering and Dual Sign Rank (`thm:signrankforsparse` Lower Bound) -/

section DualSignRank

/-- A column subset `C` of `A` is antipodally shattered if every binary pattern `v : C → Bool`
or its complement `¬ v` appears as the restriction of some row of `A` to `C`. -/
def IsAntipodallyShattered {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Finset (Fin n)) : Prop :=
  ∀ v : C → Bool, ∃ j : Fin N,
    (∀ i : C, A j i.1 = if v i then 1 else 0) ∨
      (∀ i : C, A j i.1 = if v i then 0 else 1)

/-- Definitional unfolding of `IsAntipodallyShattered`. -/
theorem isAntipodallyShattered_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Finset (Fin n)) :
    IsAntipodallyShattered A C ↔
      ∀ v : C → Bool, ∃ j : Fin N,
        (∀ i : C, A j i.1 = if v i then 1 else 0) ∨
          (∀ i : C, A j i.1 = if v i then 0 else 1) :=
  Iff.rfl

/-- Characterization of `IsAntipodallyShattered`. -/
@[simp, grind =] theorem isAntipodallyShattered_iff {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (C : Finset (Fin n)) :
    IsAntipodallyShattered A C ↔
      ∀ v : C → Bool, ∃ j : Fin N,
        (∀ i : C, A j i.1 = if v i then 1 else 0) ∨
          (∀ i : C, A j i.1 = if v i then 0 else 1) :=
  Iff.rfl

/-- Dual sign rank `dsr(A)`: maximum cardinality of an antipodally shattered column subset. -/
noncomputable def dualSignRank {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) : ℕ :=
  sSup {c : ℕ | ∃ C : Finset (Fin n), C.card = c ∧ IsAntipodallyShattered A C}

/-- Definitional unfolding of `dualSignRank`. -/
theorem dualSignRank_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    dualSignRank A =
      sSup {c : ℕ | ∃ C : Finset (Fin n), C.card = c ∧ IsAntipodallyShattered A C} := by
  rfl

private lemma bddAbove_antipodalShattered {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    BddAbove {c : ℕ | ∃ C : Finset (Fin n), C.card = c ∧ IsAntipodallyShattered A C} :=
  ⟨n, fun _ ⟨C, hC, _⟩ ↦ hC ▸ C.card_le_univ.trans_eq (Fintype.card_fin n)⟩

/-- Dual sign rank of an `N × n` matrix is at most `n`. -/
theorem dualSignRank_le_self {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    dualSignRank A ≤ n := by
  rw [dualSignRank_def]
  by_cases hne :
      ({c : ℕ | ∃ C : Finset (Fin n), C.card = c ∧ IsAntipodallyShattered A C}).Nonempty
  · exact csSup_le hne fun _ ⟨C, hC, _⟩ ↦ hC ▸ C.card_le_univ.trans_eq (Fintype.card_fin n)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le n

/-- Every nonempty matrix has an antipodally shattered column subset of size `dualSignRank A`. -/
theorem exists_isAntipodallyShattered_card_eq {N n : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin n) ℝ) :
    ∃ C : Finset (Fin n), C.card = dualSignRank A ∧ IsAntipodallyShattered A C := by
  have hne :
      ({c : ℕ | ∃ C : Finset (Fin n), C.card = c ∧ IsAntipodallyShattered A C}).Nonempty := by
    refine ⟨0, ∅, Finset.card_empty, fun _ ↦ ⟨⟨0, by omega⟩, Or.inl fun i ↦ ?_⟩⟩
    exact absurd i.2 (Finset.notMem_empty _)
  exact Nat.sSup_mem hne (bddAbove_antipodalShattered A)

/-- Dual sign rank never exceeds sign rank for any nonempty binary matrix. -/
theorem dualSignRank_le_signRank {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    dualSignRank A ≤ signRank A := by
  obtain ⟨C, hC_card, hC_shat⟩ := exists_isAntipodallyShattered_card_eq hN A
  rw [← hC_card]
  by_contra hlt
  push Not at hlt
  set d : ℕ := signRank A
  have hd_pos : 0 < restrictedMargin d A := restrictedMargin_signRank_pos hN hn hA
  have hm_ex : ∃ m : ℝ, 0 < m ∧ HasMarginEmbedding d A m 0 := by
    by_contra hnone
    push Not at hnone
    have hle : restrictedMargin d A ≤ 0 :=
      (restrictedMargin_le_iff hN hn hA le_rfl).2 fun m hm ↦ by
        by_contra hm_pos
        push Not at hm_pos
        exact hnone m hm_pos hm
    linarith
  rcases hm_ex with ⟨m, hm_pos, hm_emb⟩
  rw [hasMarginEmbedding_iff] at hm_emb
  rcases hm_emb with ⟨U, V, hUV⟩
  have hUVp := (isMarginEmbedding_iff A m 0 U V).mp hUV
  let L : (C → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun α ↦ ∑ i : C, α i • V i.1
      map_add' := fun α β ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) < Module.finrank ℝ (C → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hlt
  obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hfin : LinearMap.ker L ≠ ⊥)
  have hα_sum : ∑ i : C, α i • V i.1 = 0 := LinearMap.mem_ker.mp hα_ker
  have hα_i0 : ∃ i₀ : C, α i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hα_ne (funext hzero)
  rcases hα_i0 with ⟨i₀, hi₀⟩
  let v : C → Bool := by classical exact fun i ↦ decide (0 < α i)
  obtain ⟨j, hj | hj⟩ := hC_shat v
  · have hsum_pos : 0 < ∑ i : C, |α i| * m :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (abs_nonneg (α i)) hm_pos.le)
        ⟨i₀, Finset.mem_univ i₀, mul_pos (abs_pos.mpr hi₀) hm_pos⟩
    have hsum_le : ∑ i : C, |α i| * m ≤ ∑ i : C, α i * ⟪U j, V i.1⟫_ℝ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 < α i
      · have hvi : v i = true := by simp [v, hi]
        have hA1 : A j i.1 = 1 := by simpa [hvi] using hj i
        have hinn : m ≤ ⟪U j, V i.1⟫_ℝ := by
          simpa using (hUVp.2.2.2 j i.1).1 hA1
        rw [abs_of_pos hi]
        exact mul_le_mul_of_nonneg_left hinn hi.le
      · have hle0 : α i ≤ 0 := not_lt.mp hi
        have hvi : v i = false := by simp [v, hi]
        have hA0 : A j i.1 = 0 := by simpa [hvi] using hj i
        have hinn : ⟪U j, V i.1⟫_ℝ ≤ -m := by
          simpa using (hUVp.2.2.2 j i.1).2 hA0
        rw [abs_of_nonpos hle0]
        nlinarith
    have hsum_zero : ∑ i : C, α i * ⟪U j, V i.1⟫_ℝ = 0 := by
      have h0 : ⟪U j, ∑ i : C, α i • V i.1⟫_ℝ = 0 := by rw [hα_sum, inner_zero_right]
      simpa only [inner_sum, real_inner_smul_right] using h0
    linarith
  · have hsum_pos : 0 < ∑ i : C, |α i| * m :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (abs_nonneg (α i)) hm_pos.le)
        ⟨i₀, Finset.mem_univ i₀, mul_pos (abs_pos.mpr hi₀) hm_pos⟩
    have hsum_le : ∑ i : C, α i * ⟪U j, V i.1⟫_ℝ ≤ - ∑ i : C, |α i| * m := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 < α i
      · have hvi : v i = true := by simp [v, hi]
        have hA0 : A j i.1 = 0 := by simpa [hvi] using hj i
        have hinn : ⟪U j, V i.1⟫_ℝ ≤ -m := by
          simpa using (hUVp.2.2.2 j i.1).2 hA0
        rw [abs_of_pos hi]
        nlinarith
      · have hle0 : α i ≤ 0 := not_lt.mp hi
        have hvi : v i = false := by simp [v, hi]
        have hA1 : A j i.1 = 1 := by simpa [hvi] using hj i
        have hinn : m ≤ ⟪U j, V i.1⟫_ℝ := by
          simpa using (hUVp.2.2.2 j i.1).1 hA1
        rw [abs_of_nonpos hle0]
        nlinarith
    have hsum_zero : ∑ i : C, α i * ⟪U j, V i.1⟫_ℝ = 0 := by
      have h0 : ⟪U j, ∑ i : C, α i • V i.1⟫_ℝ = 0 := by rw [hα_sum, inner_zero_right]
      simpa only [inner_sum, real_inner_smul_right] using h0
    linarith

/-- For `n ≥ 3k + 1`, the first `2k + 1` columns of `S_{n,k}` are antipodally shattered, so
`2 * k + 1 ≤ dualSignRank (kSubsetIncidenceMatrix n k)`. -/
theorem dualSignRank_kSubsetIncidenceMatrix_ge {n k : ℕ} (h : 3 * k + 1 ≤ n) :
    2 * k + 1 ≤ dualSignRank (kSubsetIncidenceMatrix n k) := by
  classical
  let emb : Fin (2 * k + 1) ↪ Fin n :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  let C : Finset (Fin n) := Finset.univ.map emb
  have hC_card : C.card = 2 * k + 1 := by simp [C]
  have hCc_card : Cᶜ.card = n - (2 * k + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hC_card]
  have hbin := (isBinaryMatrix_iff (kSubsetIncidenceMatrix n k)).mp
    (isBinaryMatrix_kSubsetIncidenceMatrix n k)
  have hC_shat : IsAntipodallyShattered (kSubsetIncidenceMatrix n k) C := by
    intro v
    let T1 : Finset (Fin n) := Finset.univ.filter fun i ↦ ∃ hi : i ∈ C, v ⟨i, hi⟩ = true
    let T0 : Finset (Fin n) := Finset.univ.filter fun i ↦ ∃ hi : i ∈ C, v ⟨i, hi⟩ = false
    have hT1_sub : T1 ⊆ C := fun i hi ↦ (Finset.mem_filter.mp hi).2.choose
    have hT0_sub : T0 ⊆ C := fun i hi ↦ (Finset.mem_filter.mp hi).2.choose
    have hT_union : T1 ∪ T0 = C := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T1, T0]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        cases hv : v ⟨i, hi⟩
        · exact Or.inr ⟨hi, hv⟩
        · exact Or.inl ⟨hi, hv⟩
    have hT_disj : Disjoint T1 T0 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi0
      rcases (Finset.mem_filter.mp hi1).2 with ⟨hiC1, hv1⟩
      rcases (Finset.mem_filter.mp hi0).2 with ⟨hiC0, hv0⟩
      rw [hv1] at hv0
      exact Bool.noConfusion hv0
    have hsum_card : T1.card + T0.card = 2 * k + 1 := by
      rw [← Finset.card_union_of_disjoint hT_disj, hT_union, hC_card]
    by_cases h1 : T1.card ≤ k
    · have hk1 : k - T1.card ≤ Cᶜ.card := by omega
      obtain ⟨E, hEC, hE_card⟩ := Finset.exists_subset_card_eq hk1
      have hdisjE : Disjoint T1 E :=
        Finset.disjoint_left.mpr fun i hi1 hiE ↦
          (Finset.mem_compl.mp (hEC hiE)) (hT1_sub hi1)
      let S : Finset (Fin n) := T1 ∪ E
      have hS_card : S.card = k := by
        rw [Finset.card_union_of_disjoint hdisjE, hE_card]; omega
      obtain ⟨j, hj⟩ := exists_row_kSubsetIncidenceMatrix S hS_card
      refine ⟨j, Or.inl fun i ↦ ?_⟩
      cases hvi : v i
      · have hiS : i.1 ∉ S := by
          intro hiS
          rcases Finset.mem_union.mp hiS with hiT1 | hiE
          · rcases (Finset.mem_filter.mp hiT1).2 with ⟨_, ht⟩
            rw [hvi] at ht
            exact Bool.noConfusion ht
          · exact (Finset.mem_compl.mp (hEC hiE)) i.2
        have hi_supp : i.1 ∉ rowSupport (kSubsetIncidenceMatrix n k) j := by
          rwa [hj]
        have hi_ne : kSubsetIncidenceMatrix n k j i.1 ≠ 1 := by
          simpa only [mem_rowSupport_iff] using hi_supp
        rcases hbin j i.1 with h0 | h1'
        · simpa [hvi] using h0
        · exact absurd h1' hi_ne
      · have hiT1 : i.1 ∈ T1 := by
          simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i.2, hvi⟩
        have hi_supp : i.1 ∈ rowSupport (kSubsetIncidenceMatrix n k) j := by
          rw [hj]; exact Finset.mem_union_left E hiT1
        simpa [hvi] using (mem_rowSupport_iff (kSubsetIncidenceMatrix n k) j i.1).mp hi_supp
    · have h0_le : T0.card ≤ k := by omega
      have hk0 : k - T0.card ≤ Cᶜ.card := by omega
      obtain ⟨E, hEC, hE_card⟩ := Finset.exists_subset_card_eq hk0
      have hdisjE : Disjoint T0 E :=
        Finset.disjoint_left.mpr fun i hi0 hiE ↦
          (Finset.mem_compl.mp (hEC hiE)) (hT0_sub hi0)
      let S : Finset (Fin n) := T0 ∪ E
      have hS_card : S.card = k := by
        rw [Finset.card_union_of_disjoint hdisjE, hE_card]; omega
      obtain ⟨j, hj⟩ := exists_row_kSubsetIncidenceMatrix S hS_card
      refine ⟨j, Or.inr fun i ↦ ?_⟩
      cases hvi : v i
      · have hiT0 : i.1 ∈ T0 := by
          simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i.2, hvi⟩
        have hi_supp : i.1 ∈ rowSupport (kSubsetIncidenceMatrix n k) j := by
          rw [hj]; exact Finset.mem_union_left E hiT0
        simpa [hvi] using (mem_rowSupport_iff (kSubsetIncidenceMatrix n k) j i.1).mp hi_supp
      · have hiS : i.1 ∉ S := by
          intro hiS
          rcases Finset.mem_union.mp hiS with hiT0 | hiE
          · rcases (Finset.mem_filter.mp hiT0).2 with ⟨_, hf⟩
            rw [hvi] at hf
            exact Bool.noConfusion hf
          · exact (Finset.mem_compl.mp (hEC hiE)) i.2
        have hi_supp : i.1 ∉ rowSupport (kSubsetIncidenceMatrix n k) j := by
          rwa [hj]
        have hi_ne : kSubsetIncidenceMatrix n k j i.1 ≠ 1 := by
          simpa only [mem_rowSupport_iff] using hi_supp
        rcases hbin j i.1 with h0 | h1'
        · simpa [hvi] using h0
        · exact absurd h1' hi_ne
  rw [dualSignRank_def]
  exact le_csSup (bddAbove_antipodalShattered (kSubsetIncidenceMatrix n k))
    ⟨C, hC_card, hC_shat⟩

/-- For `n ≥ 3k + 1`, `signRank (kSubsetIncidenceMatrix n k) ≥ 2 * k + 1`. -/
theorem two_mul_add_one_le_signRank_kSubset {n k : ℕ} (h : 3 * k + 1 ≤ n) :
    2 * k + 1 ≤ signRank (kSubsetIncidenceMatrix n k) := by
  have hN : 1 ≤ Nat.choose n k := Nat.choose_pos (by omega)
  have hn : 1 ≤ n := by omega
  exact (dualSignRank_kSubsetIncidenceMatrix_ge h).trans
    (dualSignRank_le_signRank hN hn (isBinaryMatrix_kSubsetIncidenceMatrix n k))

end DualSignRank

/-! ## 2. Vandermonde Margin Lower Bound (`cor:marginalgebraic`) & Sign-Rank Upper Bound -/

section AlgebraicMargin

private lemma central_binom_step (k : ℕ) :
    (2 * k + 2) * (2 * k + 1) * (4 * (k + 1)).choose (2 * (k + 1)) =
      4 * (4 * k + 3) * (4 * k + 1) * (4 * k).choose (2 * k) := by
  have hF_pos : 0 < Nat.factorial (2 * k + 2) * Nat.factorial (2 * k + 2) :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hF_pos
  have hLHS :
      (2 * k + 2) * (2 * k + 1) * (4 * (k + 1)).choose (2 * (k + 1)) *
          (Nat.factorial (2 * k + 2) * Nat.factorial (2 * k + 2)) =
        (2 * k + 2) * (2 * k + 1) * Nat.factorial (4 * k + 4) := by
    have hsub : 4 * (k + 1) - 2 * (k + 1) = 2 * k + 2 := by omega
    have hcm := Nat.choose_mul_factorial_mul_factorial (show 2 * (k + 1) ≤ 4 * (k + 1) by omega)
    rw [hsub, show 2 * (k + 1) = 2 * k + 2 by omega] at hcm
    calc (2 * k + 2) * (2 * k + 1) * (4 * (k + 1)).choose (2 * k + 2) *
          (Nat.factorial (2 * k + 2) * Nat.factorial (2 * k + 2))
      _ = (2 * k + 2) * (2 * k + 1) *
            ((4 * (k + 1)).choose (2 * k + 2) * Nat.factorial (2 * k + 2) *
              Nat.factorial (2 * k + 2)) := by ring
      _ = (2 * k + 2) * (2 * k + 1) * Nat.factorial (4 * k + 4) := by
            rw [hcm, show 4 * (k + 1) = 4 * k + 4 by omega]
  have hRHS :
      4 * (4 * k + 3) * (4 * k + 1) * (4 * k).choose (2 * k) *
          (Nat.factorial (2 * k + 2) * Nat.factorial (2 * k + 2)) =
        4 * (4 * k + 3) * (4 * k + 1) * (2 * k + 2) ^ 2 * (2 * k + 1) ^ 2 *
          Nat.factorial (4 * k) := by
    have hsub : 4 * k - 2 * k = 2 * k := by omega
    have hcm := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 4 * k by omega)
    rw [hsub] at hcm
    have hf2 : Nat.factorial (2 * k + 2) =
        (2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    calc 4 * (4 * k + 3) * (4 * k + 1) * (4 * k).choose (2 * k) *
          (Nat.factorial (2 * k + 2) * Nat.factorial (2 * k + 2))
      _ = 4 * (4 * k + 3) * (4 * k + 1) * (2 * k + 2) ^ 2 * (2 * k + 1) ^ 2 *
            ((4 * k).choose (2 * k) * Nat.factorial (2 * k) * Nat.factorial (2 * k)) := by
            rw [hf2]; ring
      _ = 4 * (4 * k + 3) * (4 * k + 1) * (2 * k + 2) ^ 2 * (2 * k + 1) ^ 2 *
            Nat.factorial (4 * k) := by
            rw [hcm]
  have hf4 : Nat.factorial (4 * k + 4) =
      (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.factorial (4 * k) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [hLHS, hRHS, hf4]
  ring

private lemma two_mul_add_one_sq_mul_central_binom_sq_le_nat :
    ∀ k : ℕ, 1 ≤ k →
      (2 * k + 1) ^ 2 * ((4 * k).choose (2 * k)) ^ 2 ≤ 2 * k * 2 ^ (8 * k)
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
      have hk1 : 1 ≤ k + 1 := by omega
      have ih := two_mul_add_one_sq_mul_central_binom_sq_le_nat (k + 1) hk1
      set m : ℕ := k + 1
      have hden_pos : 0 < (2 * m + 2) ^ 2 * (2 * m + 1) ^ 4 := by positivity
      apply Nat.le_of_mul_le_mul_right _ hden_pos
      have hstep := central_binom_step m
      have hLHS_eq :
          (2 * (m + 1) + 1) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1))) ^ 2 *
              ((2 * m + 2) ^ 2 * (2 * m + 1) ^ 4) =
            (2 * m + 3) ^ 2 * 16 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2 *
              ((2 * m + 1) ^ 2 * ((4 * m).choose (2 * m)) ^ 2) := by
        calc (2 * (m + 1) + 1) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1))) ^ 2 *
              ((2 * m + 2) ^ 2 * (2 * m + 1) ^ 4)
          _ = (2 * m + 3) ^ 2 * (2 * m + 1) ^ 2 *
                (((2 * m + 2) * (2 * m + 1) * (4 * (m + 1)).choose (2 * (m + 1))) ^ 2) := by
                ring
          _ = (2 * m + 3) ^ 2 * (2 * m + 1) ^ 2 *
                ((4 * (4 * m + 3) * (4 * m + 1) * (4 * m).choose (2 * m)) ^ 2) := by
                rw [hstep]
          _ = (2 * m + 3) ^ 2 * 16 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2 *
                ((2 * m + 1) ^ 2 * ((4 * m).choose (2 * m)) ^ 2) := by ring
      have hRHS_eq :
          2 * (m + 1) * 2 ^ (8 * (m + 1)) * ((2 * m + 2) ^ 2 * (2 * m + 1) ^ 4) =
            16 * (16 * (2 * m + 2) ^ 3 * (2 * m + 1) ^ 4) * 2 ^ (8 * m) := by
        rw [show 8 * (m + 1) = 8 * m + 8 by omega, pow_add, show 2 ^ 8 = 256 by norm_num]
        ring
      have hpoly :
          2 * m * (2 * m + 3) ^ 2 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2 ≤
            16 * (2 * m + 2) ^ 3 * (2 * m + 1) ^ 4 := by
        have hdiff :
            2 * m * (2 * m + 3) ^ 2 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2 +
              (1792 * m ^ 5 + 6144 * m ^ 4 + 7800 * m ^ 3 + 4584 * m ^ 2 +
                1246 * m + 128) =
              16 * (2 * m + 2) ^ 3 * (2 * m + 1) ^ 4 := by
          ring
        omega
      calc (2 * (m + 1) + 1) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1))) ^ 2 *
            ((2 * m + 2) ^ 2 * (2 * m + 1) ^ 4)
        _ = (2 * m + 3) ^ 2 * 16 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2 *
              ((2 * m + 1) ^ 2 * ((4 * m).choose (2 * m)) ^ 2) := hLHS_eq
        _ ≤ (2 * m + 3) ^ 2 * 16 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2 *
              (2 * m * 2 ^ (8 * m)) :=
            Nat.mul_le_mul_left _ ih
        _ = 16 * (2 * m * (2 * m + 3) ^ 2 * (4 * m + 3) ^ 2 * (4 * m + 1) ^ 2) *
              2 ^ (8 * m) := by ring
        _ ≤ 16 * (16 * (2 * m + 2) ^ 3 * (2 * m + 1) ^ 4) * 2 ^ (8 * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
        _ = 2 * (m + 1) * 2 ^ (8 * (m + 1)) * ((2 * m + 2) ^ 2 * (2 * m + 1) ^ 4) :=
            hRHS_eq.symm

private lemma abs_coeff_prod_C_sub_X_le {α : Type*} (S : Finset α) (s : α → ℝ)
    (hs : ∀ b ∈ S, |s b| ≤ 1) :
    ∀ l : ℕ,
      |(∏ b ∈ S, (Polynomial.C (s b) - Polynomial.X)).coeff l| ≤ (S.card.choose l : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro l
      simp only [Finset.prod_empty, Finset.card_empty]
      rcases eq_or_ne l 0 with rfl | hl0
      · simp
      · simp [Polynomial.coeff_one, hl0]
  | @insert a S' ha ih =>
      intro l
      have hs' : ∀ b ∈ S', |s b| ≤ 1 := fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
      have hsa : |s a| ≤ 1 := hs a (Finset.mem_insert_self a S')
      have ih' := ih hs'
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set q : Polynomial ℝ := ∏ b ∈ S', (Polynomial.C (s b) - Polynomial.X)
      have hmul : (Polynomial.C (s a) - Polynomial.X) * q =
          Polynomial.C (s a) * q - Polynomial.X * q := sub_mul _ _ _
      rw [hmul]
      cases l with
      | zero =>
          simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
            Polynomial.coeff_X_zero, zero_mul, sub_zero, abs_mul, Nat.choose_zero_right,
            Nat.cast_one]
          calc |s a| * |q.coeff 0| ≤ 1 * (S'.card.choose 0 : ℝ) :=
                mul_le_mul hsa (ih' 0) (abs_nonneg _) zero_le_one
            _ = 1 := by simp
      | succ m =>
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          calc |s a * q.coeff (m + 1) - q.coeff m|
            _ ≤ |s a * q.coeff (m + 1)| + |q.coeff m| := abs_sub _ _
            _ = |s a| * |q.coeff (m + 1)| + |q.coeff m| := by rw [abs_mul]
            _ ≤ 1 * (S'.card.choose (m + 1) : ℝ) + (S'.card.choose m : ℝ) :=
                add_le_add (mul_le_mul hsa (ih' (m + 1)) (abs_nonneg _) zero_le_one) (ih' m)
            _ = ((S'.card + 1).choose (m + 1) : ℝ) := by
                rw [one_mul, Nat.choose_succ_succ, add_comm (S'.card.choose m)]; norm_cast

private lemma natDegree_prod_C_sub_X_le {α : Type*} (S : Finset α) (s : α → ℝ) :
    (∏ b ∈ S, (Polynomial.C (s b) - Polynomial.X)).natDegree ≤ S.card := by
  have h1 : ∀ b ∈ S, (Polynomial.C (s b) - Polynomial.X).natDegree ≤ 1 := fun b _ ↦ by
    refine (Polynomial.natDegree_sub_le (Polynomial.C (s b)) Polynomial.X).trans ?_
    simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have h2 : ∑ b ∈ S, (Polynomial.C (s b) - Polynomial.X).natDegree ≤ ∑ _b ∈ S, (1 : ℕ) :=
    Finset.sum_le_sum h1
  exact (Polynomial.natDegree_prod_le S (fun b ↦ Polynomial.C (s b) - Polynomial.X)).trans
    (h2.trans_eq (by simp))

/-- **Corollary `cor:marginalgebraic` (`Introduction.tex`, `MarginAlgebraic.tex`)**:
every nonempty `k`-sparse binary matrix (`1 ≤ k`) satisfies
`(2 * n) ^ (-2k) * (2 * k) ^ (-1/4) ≤ restrictedMargin (2 * k + 1) A`. -/
theorem restrictedMargin_two_mul_add_one_ge {N n k : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hk : 1 ≤ k) {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsKSparseMatrix k A) :
    (2 * (n : ℝ)) ^ (-(2 * k : ℤ)) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ)) ≤
      restrictedMargin (2 * k + 1) A := by
  classical
  have hA_bin : IsBinaryMatrix A := ((isKSparseMatrix_iff k A).mp hA).1
  have hA_supp : ∀ j, (rowSupport A j).card ≤ k := ((isKSparseMatrix_iff k A).mp hA).2
  have hA_entry : ∀ j i, A j i = 0 ∨ A j i = 1 := (isBinaryMatrix_iff A).mp hA_bin
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  by_cases hn1 : n = 1
  · subst hn1
    let U : Fin N → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ entrySign A j 0 • EuclideanSpace.single 0 1
    let V : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    have hUV : HasMarginEmbedding 1 A 1 0 := by
      refine (hasMarginEmbedding_iff 1 A 1 0).mpr
        ⟨U, V, (isMarginEmbedding_zero_iff_entrySign hA_bin U V).2
          ⟨zero_le_one, ?_, ?_, ?_⟩⟩
      · intro j
        rw [norm_smul, EuclideanSpace.orthonormal_single.1 0, Real.norm_eq_abs,
          abs_entrySign, mul_one]
      · exact fun _ ↦ EuclideanSpace.orthonormal_single.1 0
      · intro j i
        fin_cases i
        change 1 ≤ entrySign A j 0 * ⟪U j, V 0⟫_ℝ
        have hinn : ⟪U j, V 0⟫_ℝ = entrySign A j 0 := by
          dsimp only [U, V]
          rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
          simp
        rw [hinn, ← sq, entrySign_sq]
    have h1_le : (1 : ℝ) ≤ restrictedMargin (2 * k + 1) A :=
      (le_restrictedMargin_of_hasMarginEmbedding hN le_rfl hA_bin hUV).trans
        (restrictedMargin_mono_dim (by omega : 1 ≤ 2 * k + 1) hN le_rfl hA_bin)
    have hzpow_le : (2 * ((1 : ℕ) : ℝ)) ^ (-(2 * k : ℤ)) ≤ 1 := by
      rw [Nat.cast_one, mul_one,
        show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hrpow_le : (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
        (by norm_num)
    have hprod_le :
        (2 * ((1 : ℕ) : ℝ)) ^ (-(2 * k : ℤ)) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      calc (2 * ((1 : ℕ) : ℝ)) ^ (-(2 * k : ℤ)) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ))
        _ ≤ 1 * 1 := mul_le_mul hzpow_le hrpow_le (Real.rpow_nonneg h2k_pos.le _) zero_le_one
        _ = 1 := one_mul 1
    exact hprod_le.trans h1_le
  · have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    let idx0 : Fin (n - 1) → Fin n := fun b ↦ ⟨b.1, by omega⟩
    let idx1 : Fin (n - 1) → Fin n := fun b ↦ ⟨b.1 + 1, by omega⟩
    let t : Fin n → ℝ := fun i ↦ -1 + 2 * (i : ℝ) / ((n : ℝ) - 1)
    have ht_abs : ∀ i : Fin n, |t i| ≤ 1 := by
      intro i
      have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by
        have hlt : (i : ℕ) ≤ n - 1 := by omega
        have hcast : ((i : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      have hdiv_nonneg : 0 ≤ 2 * (i : ℝ) / ((n : ℝ) - 1) := by positivity
      have hdiv_le : 2 * (i : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hn1_pos]; linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let sMid : Fin (n - 1) → ℝ := fun b ↦ (t (idx0 b) + t (idx1 b)) / 2
    have hsMid_eq : ∀ b : Fin (n - 1),
        sMid b = -1 + (2 * (b : ℝ) + 1) / ((n : ℝ) - 1) := by
      intro b
      simp only [sMid, t, idx0, idx1, Nat.cast_add, Nat.cast_one]
      field_simp [hn1_pos.ne']
      ring
    have hsMid_abs : ∀ b : Fin (n - 1), |sMid b| ≤ 1 := by
      intro b
      have hb1 := abs_le.mp (ht_abs (idx0 b))
      have hb2 := abs_le.mp (ht_abs (idx1 b))
      dsimp only [sMid]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht_sub_sMid_abs : ∀ (i : Fin n) (b : Fin (n - 1)),
        1 / (n : ℝ) ≤ |t i - sMid b| := by
      intro i b
      have hdiff : t i - sMid b =
          ((2 * (i : ℤ) - (2 * (b : ℤ) + 1) : ℤ) : ℝ) / ((n : ℝ) - 1) := by
        rw [hsMid_eq b]
        simp only [t, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
          Int.cast_natCast]
        field_simp [hn1_pos.ne']
        ring
      have hne0 : (2 * (i : ℤ) - (2 * (b : ℤ) + 1)) ≠ 0 := by omega
      have hone_le_int : (1 : ℤ) ≤ |2 * (i : ℤ) - (2 * (b : ℤ) + 1)| :=
        Int.one_le_abs hne0
      have hone_le_real : (1 : ℝ) ≤ |((2 * (i : ℤ) - (2 * (b : ℤ) + 1) : ℤ) : ℝ)| := by
        exact_mod_cast hone_le_int
      rw [hdiff, abs_div, abs_of_pos hn1_pos]
      calc 1 / (n : ℝ)
        _ ≤ 1 / ((n : ℝ) - 1) :=
            one_div_le_one_div_of_le hn1_pos (by linarith)
        _ ≤ |((2 * (i : ℤ) - (2 * (b : ℤ) + 1) : ℤ) : ℝ)| / ((n : ℝ) - 1) :=
            div_le_div_of_nonneg_right hone_le_real hn1_pos.le
    have ht_lt_sMid : ∀ (i : Fin n) (b : Fin (n - 1)),
        (i : ℕ) ≤ (b : ℕ) → t i < sMid b := by
      intro i b hib
      rw [hsMid_eq b]
      dsimp only [t]
      have hib' : (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast hib
      have hnum : 2 * (i : ℝ) < 2 * (b : ℝ) + 1 := by linarith
      linarith [div_lt_div_of_pos_right hnum hn1_pos]
    have hsMid_lt_t : ∀ (b : Fin (n - 1)) (i : Fin n),
        (b : ℕ) < (i : ℕ) → sMid b < t i := by
      intro b i hbi
      rw [hsMid_eq b]
      dsimp only [t]
      have hbi' : (b : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hbi
      have hnum : 2 * (b : ℝ) + 1 < 2 * (i : ℝ) := by linarith
      linarith [div_lt_div_of_pos_right hnum hn1_pos]
    let d : ℕ := 2 * k + 1
    let Vtilde : Fin n → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ WithLp.toLp 2 (fun l : Fin d ↦ (t i) ^ (l : ℕ))
    have hVtilde_ge1 : ∀ i : Fin n, 1 ≤ ‖Vtilde i‖ := by
      intro i
      have h1 : (1 : ℝ) ≤ ‖Vtilde i‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have h0 := Finset.single_le_sum (f := fun l : Fin d ↦ ((t i) ^ (l : ℕ)) ^ 2)
          (fun l _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin d))
        simpa [Vtilde] using h0
      nlinarith [norm_nonneg (Vtilde i)]
    have hVtilde_le : ∀ i : Fin n, ‖Vtilde i‖ ≤ Real.sqrt (d : ℝ) := by
      intro i
      have hsq : ‖Vtilde i‖ ^ 2 ≤ (d : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ l : Fin d, ((t i) ^ (l : ℕ)) ^ 2
          _ ≤ ∑ _l : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hpow : |(t i) ^ (l : ℕ)| ≤ 1 := by
                rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (ht_abs i)
              rw [← sq_abs ((t i) ^ (l : ℕ))]
              nlinarith [abs_nonneg ((t i) ^ (l : ℕ))]
          _ = (d : ℝ) := by simp
      exact Real.le_sqrt_of_sq_le hsq
    let V : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖Vtilde i‖⁻¹ • Vtilde i
    have hV_norm : ∀ i : Fin n, ‖V i‖ = 1 := by
      intro i
      have hpos : 0 < ‖Vtilde i‖ := lt_of_lt_of_le zero_lt_one (hVtilde_ge1 i)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
    let S : Fin N → Finset (Fin (n - 1)) :=
      fun j ↦ Finset.univ.filter fun b : Fin (n - 1) ↦ A j (idx0 b) ≠ A j (idx1 b)
    have hS_card : ∀ j : Fin N, (S j).card ≤ 2 * k := by
      intro j
      let SL : Finset (Fin (n - 1)) := Finset.univ.filter fun b ↦ A j (idx0 b) = 1
      let SR : Finset (Fin (n - 1)) := Finset.univ.filter fun b ↦ A j (idx1 b) = 1
      have hsub : S j ⊆ SL ∪ SR := by
        intro b hb
        have hne := (Finset.mem_filter.mp hb).2
        rw [Finset.mem_union]
        rcases hA_entry j (idx0 b) with h0 | h1
        · rcases hA_entry j (idx1 b) with h0' | h1'
          · exact absurd (h0.trans h0'.symm) hne
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have hSL_le : SL.card ≤ k := by
        have hinj : Function.Injective (fun b : SL ↦ idx0 b.1) := fun a b hab ↦
          Subtype.ext (Fin.ext (by simpa [idx0] using congrArg Fin.val hab))
        have himg : (Finset.univ.image fun b : SL ↦ idx0 b.1) ⊆ rowSupport A j := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
          exact (mem_rowSupport_iff A j _).2 (Finset.mem_filter.mp b.2).2
        calc SL.card = (Finset.univ : Finset SL).card := (Fintype.card_coe SL).symm
          _ = (Finset.univ.image fun b : SL ↦ idx0 b.1).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (rowSupport A j).card := Finset.card_le_card himg
          _ ≤ k := hA_supp j
      have hSR_le : SR.card ≤ k := by
        have hinj : Function.Injective (fun b : SR ↦ idx1 b.1) := fun a b hab ↦
          Subtype.ext (Fin.ext (by
            have hval := congrArg Fin.val hab
            dsimp only [idx1] at hval
            omega))
        have himg : (Finset.univ.image fun b : SR ↦ idx1 b.1) ⊆ rowSupport A j := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
          exact (mem_rowSupport_iff A j _).2 (Finset.mem_filter.mp b.2).2
        calc SR.card = (Finset.univ : Finset SR).card := (Fintype.card_coe SR).symm
          _ = (Finset.univ.image fun b : SR ↦ idx1 b.1).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (rowSupport A j).card := Finset.card_le_card himg
          _ ≤ k := hA_supp j
      calc (S j).card ≤ (SL ∪ SR).card := Finset.card_le_card hsub
        _ ≤ SL.card + SR.card := Finset.card_union_le _ _
        _ ≤ k + k := add_le_add hSL_le hSR_le
        _ = 2 * k := by omega
    let i0 : Fin n := ⟨0, by omega⟩
    let p : Fin N → Polynomial ℝ := fun j ↦
      entrySign A j i0 • ∏ b ∈ S j, (Polynomial.C (sMid b) - Polynomial.X)
    have hp_eval : ∀ j (x : ℝ),
        (p j).eval x = entrySign A j i0 * ∏ b ∈ S j, (sMid b - x) := by
      intro j x
      simp only [p, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hp_sign : ∀ j : Fin N, ∀ i : Fin n, 0 < entrySign A j i * (p j).eval (t i) := by
      intro j
      have hrec : ∀ m (hm : m < n), 0 < entrySign A j ⟨m, hm⟩ * (p j).eval (t ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero =>
            intro hm
            change 0 < entrySign A j i0 * (p j).eval (t i0)
            rw [hp_eval, ← mul_assoc, ← sq, entrySign_sq, one_mul]
            exact Finset.prod_pos fun b _ ↦ sub_pos.mpr (ht_lt_sMid i0 b (Nat.zero_le _))
        | succ m ihm =>
            intro hm
            have hm' : m < n := by omega
            have hprev := ihm hm'
            let b : Fin (n - 1) := ⟨m, by omega⟩
            have hcast : idx0 b = ⟨m, hm'⟩ := by ext; rfl
            have hsucc : idx1 b = ⟨m + 1, hm⟩ := by ext; rfl
            have hpair_prod :
                (entrySign A j (idx1 b) * (p j).eval (t (idx1 b))) *
                  (entrySign A j (idx0 b) * (p j).eval (t (idx0 b))) > 0 := by
              have hprod_eq :
                  (entrySign A j (idx1 b) * (p j).eval (t (idx1 b))) *
                    (entrySign A j (idx0 b) * (p j).eval (t (idx0 b))) =
                  (entrySign A j (idx1 b) * entrySign A j (idx0 b)) *
                    ∏ c ∈ S j, ((sMid c - t (idx1 b)) * (sMid c - t (idx0 b))) := by
                rw [hp_eval, hp_eval]
                have hi0sq : entrySign A j i0 * entrySign A j i0 = 1 := by
                  rw [← sq, entrySign_sq]
                calc (entrySign A j (idx1 b) * (entrySign A j i0 *
                        ∏ c ∈ S j, (sMid c - t (idx1 b)))) *
                      (entrySign A j (idx0 b) * (entrySign A j i0 *
                        ∏ c ∈ S j, (sMid c - t (idx0 b))))
                  _ = (entrySign A j (idx1 b) * entrySign A j (idx0 b)) *
                        (entrySign A j i0 * entrySign A j i0) *
                        ((∏ c ∈ S j, (sMid c - t (idx1 b))) *
                          (∏ c ∈ S j, (sMid c - t (idx0 b)))) := by ring
                  _ = (entrySign A j (idx1 b) * entrySign A j (idx0 b)) *
                        ∏ c ∈ S j, ((sMid c - t (idx1 b)) * (sMid c - t (idx0 b))) := by
                        rw [hi0sq, mul_one, ← Finset.prod_mul_distrib]
              rw [hprod_eq]
              have hother : ∀ c ∈ S j, c ≠ b →
                  0 < (sMid c - t (idx1 b)) * (sMid c - t (idx0 b)) := by
                intro c _ hcb
                rcases lt_or_gt_of_ne hcb with hlt | hgt
                · have hc1 : (c : ℕ) < (b : ℕ) := hlt
                  have h1 : sMid c < t (idx1 b) := hsMid_lt_t c (idx1 b) (by dsimp [idx1]; omega)
                  have h2 : sMid c < t (idx0 b) := hsMid_lt_t c (idx0 b) (by dsimp [idx0]; omega)
                  exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
                · have hc2 : (b : ℕ) < (c : ℕ) := hgt
                  have h1 : t (idx1 b) < sMid c := ht_lt_sMid (idx1 b) c (by dsimp [idx1]; omega)
                  have h2 : t (idx0 b) < sMid c := ht_lt_sMid (idx0 b) c (by dsimp [idx0]; omega)
                  exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
              by_cases hbS : b ∈ S j
              · have hsign_neg : entrySign A j (idx1 b) * entrySign A j (idx0 b) = -1 := by
                  have hne := (Finset.mem_filter.mp hbS).2
                  rcases hA_entry j (idx0 b) with h0 | h1 <;>
                    rcases hA_entry j (idx1 b) with h0' | h1'
                  · exact absurd (h0.trans h0'.symm) hne
                  · rw [entrySign_of_eq_one h1', entrySign_of_eq_zero h0]; norm_num
                  · rw [entrySign_of_eq_zero h0', entrySign_of_eq_one h1]; norm_num
                  · exact absurd (h1.trans h1'.symm) hne
                have hb_neg : (sMid b - t (idx1 b)) * (sMid b - t (idx0 b)) < 0 :=
                  mul_neg_of_neg_of_pos
                    (sub_neg.mpr (hsMid_lt_t b (idx1 b) (by dsimp [idx1]; omega)))
                    (sub_pos.mpr (ht_lt_sMid (idx0 b) b (by dsimp [idx0]; omega)))
                have hprod_neg :
                    ∏ c ∈ S j, ((sMid c - t (idx1 b)) * (sMid c - t (idx0 b))) < 0 := by
                  rw [← Finset.mul_prod_erase (S j) _ hbS]
                  exact mul_neg_of_neg_of_pos hb_neg
                    (Finset.prod_pos fun c hc ↦
                      hother c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc))
                rw [hsign_neg]
                linarith
              · have hsign_pos : entrySign A j (idx1 b) * entrySign A j (idx0 b) = 1 := by
                  have heq : A j (idx0 b) = A j (idx1 b) := by
                    by_contra hne
                    exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                  rcases hA_entry j (idx0 b) with h0 | h1
                  · have h0' : A j (idx1 b) = 0 := heq.symm.trans h0
                    rw [entrySign_of_eq_zero h0, entrySign_of_eq_zero h0']; norm_num
                  · have h1' : A j (idx1 b) = 1 := heq.symm.trans h1
                    rw [entrySign_of_eq_one h1, entrySign_of_eq_one h1']; norm_num
                have hprod_pos :
                    0 < ∏ c ∈ S j, ((sMid c - t (idx1 b)) * (sMid c - t (idx0 b))) := by
                  refine Finset.prod_pos fun c hc ↦ hother c hc ?_
                  rintro rfl
                  exact hbS hc
                rw [hsign_pos, one_mul]
                exact hprod_pos
            rw [hcast, hsucc] at hpair_prod
            exact pos_of_mul_pos_left hpair_prod hprev.le
      intro i
      exact hrec i.1 i.2
    have hp_abs_ge : ∀ j : Fin N, ∀ i : Fin n,
        (n : ℝ) ^ (-(2 * k : ℤ)) ≤ entrySign A j i * (p j).eval (t i) := by
      intro j i
      have hpos := hp_sign j i
      have heq_abs : entrySign A j i * (p j).eval (t i) = |(p j).eval (t i)| := by
        rw [← abs_of_pos hpos, abs_mul, abs_entrySign, one_mul]
      rw [heq_abs, hp_eval, abs_mul, abs_entrySign, one_mul, Finset.abs_prod]
      have hprod_ge : (1 / (n : ℝ)) ^ (S j).card ≤ ∏ b ∈ S j, |sMid b - t i| := by
        calc (1 / (n : ℝ)) ^ (S j).card
          _ = ∏ _b ∈ S j, (1 / (n : ℝ)) := by simp
          _ ≤ ∏ b ∈ S j, |sMid b - t i| := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦ ?_
              rw [abs_sub_comm]
              exact ht_sub_sMid_abs i b
      have hpow_ge : (n : ℝ) ^ (-(2 * k : ℤ)) ≤ (1 / (n : ℝ)) ^ (S j).card := by
        rw [show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]
        exact pow_le_pow_of_le_one (by positivity)
          (div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le) (hS_card j)
      exact hpow_ge.trans hprod_ge
    let Utilde : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ WithLp.toLp 2 (fun l : Fin d ↦ (p j).coeff (l : ℕ))
    have hUVtilde : ∀ j : Fin N, ∀ i : Fin n, ⟪Utilde j, Vtilde i⟫_ℝ = (p j).eval (t i) := by
      intro j i
      have hdeg : (p j).natDegree < d := by
        have hnat : (p j).natDegree ≤ (S j).card :=
          (Polynomial.natDegree_smul_le _ _).trans (natDegree_prod_C_sub_X_le (S j) sMid)
        have hSk : (S j).card ≤ 2 * k := hS_card j
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg, PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Utilde, Vtilde, RCLike.inner_apply, mul_comm]
    have hUtilde_pos : ∀ j : Fin N, 0 < ‖Utilde j‖ := by
      intro j
      by_contra hle
      push Not at hle
      have h0 : Utilde j = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hev0 : (p j).eval (t i0) = 0 := by
        rw [← hUVtilde j i0, h0, inner_zero_left]
      have hge := hp_abs_ge j i0
      rw [hev0, mul_zero] at hge
      have hnpos : (0 : ℝ) < (n : ℝ) ^ (-(2 * k : ℤ)) := zpow_pos hn_pos _
      linarith
    have hUtilde_norm : ∀ j : Fin N, ‖Utilde j‖ ≤ Real.sqrt ((4 * k).choose (2 * k) : ℝ) := by
      intro j
      apply Real.le_sqrt_of_sq_le
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoeff :
          ∀ l : Fin d, ((p j).coeff (l : ℕ)) ^ 2 ≤ ((2 * k).choose (l : ℕ) : ℝ) ^ 2 := by
        intro l
        have h1 : |(p j).coeff (l : ℕ)| ≤ ((2 * k).choose (l : ℕ) : ℝ) := by
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, abs_mul, abs_entrySign, one_mul]
          exact (abs_coeff_prod_C_sub_X_le (S j) sMid (fun b _ ↦ hsMid_abs b) l).trans
            (by exact_mod_cast Nat.choose_le_choose (l : ℕ) (hS_card j))
        rw [← sq_abs ((p j).coeff (l : ℕ))]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc ∑ l : Fin d, ((p j).coeff (l : ℕ)) ^ 2
        _ ≤ ∑ l : Fin d, ((2 * k).choose (l : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ hcoeff l
        _ = ∑ l ∈ Finset.range (2 * k + 1), (((2 * k).choose l ^ 2 : ℕ) : ℝ) := by
            change ∑ l : Fin (2 * k + 1), ((2 * k).choose (l : ℕ) : ℝ) ^ 2 = _
            rw [Fin.sum_univ_eq_sum_range (fun l ↦ ((2 * k).choose l : ℝ) ^ 2)]
            refine Finset.sum_congr rfl fun l _ ↦ by push_cast; rfl
        _ = ((4 * k).choose (2 * k) : ℝ) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose_sq (2 * k),
              show 2 * (2 * k) = 4 * k by omega]
    let U : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ ‖Utilde j‖⁻¹ • Utilde j
    have hU_norm : ∀ j : Fin N, ‖U j‖ = 1 := by
      intro j
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (hUtilde_pos j).ne']
    have hbinom_sqrt_le :
        Real.sqrt ((4 * k).choose (2 * k) : ℝ) * Real.sqrt (d : ℝ) ≤
          (2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k) := by
      have hLHS_nonneg : 0 ≤ Real.sqrt ((4 * k).choose (2 * k) : ℝ) * Real.sqrt (d : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hRHS_nonneg : 0 ≤ (2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k) :=
        mul_nonneg (Real.rpow_nonneg h2k_pos.le _) (pow_nonneg zero_le_two _)
      refine (pow_le_pow_iff_left₀ hLHS_nonneg hRHS_nonneg (by norm_num : 4 ≠ 0)).mp ?_
      have hLHS4 :
          (Real.sqrt ((4 * k).choose (2 * k) : ℝ) * Real.sqrt (d : ℝ)) ^ 4 =
            ((2 * k + 1 : ℕ) : ℝ) ^ 2 * ((4 * k).choose (2 * k) : ℝ) ^ 2 := by
        have hsq1 : Real.sqrt ((4 * k).choose (2 * k) : ℝ) ^ 2 = ((4 * k).choose (2 * k) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have hsq2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        calc (Real.sqrt ((4 * k).choose (2 * k) : ℝ) * Real.sqrt (d : ℝ)) ^ 4
          _ = (Real.sqrt ((4 * k).choose (2 * k) : ℝ) ^ 2 * Real.sqrt (d : ℝ) ^ 2) ^ 2 := by
              ring
          _ = (((4 * k).choose (2 * k) : ℝ) * (d : ℝ)) ^ 2 := by rw [hsq1, hsq2]
          _ = ((2 * k + 1 : ℕ) : ℝ) ^ 2 * ((4 * k).choose (2 * k) : ℝ) ^ 2 := by
              simp only [d]; ring
      have hRHS4 :
          ((2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k)) ^ 4 =
            (2 * (k : ℝ)) * (2 : ℝ) ^ (8 * k) := by
        have hr4 : ((2 * (k : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 2 * (k : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2k_pos.le]
          norm_num
        calc ((2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k)) ^ 4
          _ = ((2 * (k : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 * ((2 : ℝ) ^ (2 * k)) ^ 4 := by ring
          _ = (2 * (k : ℝ)) * (2 : ℝ) ^ (8 * k) := by
              rw [hr4, ← pow_mul, show 2 * k * 4 = 8 * k by omega]
      rw [hLHS4, hRHS4]
      exact_mod_cast two_mul_add_one_sq_mul_central_binom_sq_le_nat k hk
    let m : ℝ := (2 * (n : ℝ)) ^ (-(2 * k : ℤ)) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ))
    have hm_pos : 0 < m := mul_pos (zpow_pos h2n_pos _) (Real.rpow_pos_of_pos h2k_pos _)
    refine le_restrictedMargin_of_hasMarginEmbedding hN hn hA_bin
      ((hasMarginEmbedding_iff d A m 0).mpr
        ⟨U, V, (isMarginEmbedding_zero_iff_entrySign hA_bin U V).2
          ⟨hm_pos.le, hU_norm, hV_norm, fun j i ↦ ?_⟩⟩)
    have hV_pos : 0 < ‖Vtilde i‖ := lt_of_lt_of_le zero_lt_one (hVtilde_ge1 i)
    have hUV_eq : entrySign A j i * ⟪U j, V i⟫_ℝ =
        (entrySign A j i * (p j).eval (t i)) / (‖Utilde j‖ * ‖Vtilde i‖) := by
      dsimp only [U, V]
      rw [real_inner_smul_left, real_inner_smul_right, hUVtilde j i]
      ring
    have hdenom_pos : 0 < ‖Utilde j‖ * ‖Vtilde i‖ := mul_pos (hUtilde_pos j) hV_pos
    have hdenom_le :
        ‖Utilde j‖ * ‖Vtilde i‖ ≤ (2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k) :=
      (mul_le_mul (hUtilde_norm j) (hVtilde_le i) (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        hbinom_sqrt_le
    have hm_eq :
        m = (n : ℝ) ^ (-(2 * k : ℤ)) / ((2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k)) := by
      dsimp only [m]
      rw [show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl,
        mul_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Real.rpow_neg h2k_pos.le]
      field_simp
    rw [hUV_eq, hm_eq]
    calc (n : ℝ) ^ (-(2 * k : ℤ)) / ((2 * (k : ℝ)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * k))
      _ ≤ (n : ℝ) ^ (-(2 * k : ℤ)) / (‖Utilde j‖ * ‖Vtilde i‖) :=
          div_le_div_of_nonneg_left (zpow_pos hn_pos _).le hdenom_pos hdenom_le
      _ ≤ (entrySign A j i * (p j).eval (t i)) / (‖Utilde j‖ * ‖Vtilde i‖) :=
          div_le_div_of_nonneg_right (hp_abs_ge j i) hdenom_pos.le

/-- **Theorem `thm:signrankforsparse` (Upper bound, `Introduction.tex`, `MarginAlgebraic.tex`)**:
every nonempty `k`-sparse binary matrix has sign rank at most `2 * k + 1`. -/
theorem signRank_le_two_mul_add_one {N n k : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsKSparseMatrix k A) :
    signRank A ≤ 2 * k + 1 := by
  have hA_bin : IsBinaryMatrix A := ((isKSparseMatrix_iff k A).mp hA).1
  have hA_supp : ∀ j, (rowSupport A j).card ≤ k := ((isKSparseMatrix_iff k A).mp hA).2
  rw [signRank_le_iff hN hn hA_bin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mul_zero, zero_add]
    have hA0 : ∀ j i, A j i = 0 := by
      intro j i
      rcases (isBinaryMatrix_iff A).mp hA_bin j i with h0 | h1
      · exact h0
      · have hcard := hA_supp j
        have hi : i ∈ rowSupport A j := (mem_rowSupport_iff A j i).2 h1
        have hpos : 0 < (rowSupport A j).card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
    let U : Fin N → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -EuclideanSpace.single 0 1
    let V : Fin n → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    have hUV : HasMarginEmbedding 1 A 1 0 := by
      refine (hasMarginEmbedding_iff 1 A 1 0).mpr
        ⟨U, V, (isMarginEmbedding_iff A 1 0 U V).mpr ⟨zero_le_one, ?_, ?_, fun j i ↦ ⟨fun h1 ↦ ?_,
          fun _ ↦ ?_⟩⟩⟩
      · intro j; rw [norm_neg]; exact EuclideanSpace.orthonormal_single.1 0
      · intro _; dsimp only [V]; exact EuclideanSpace.orthonormal_single.1 0
      · exact absurd h1 (by rw [hA0 j i]; norm_num)
      · dsimp only [U, V]
        rw [inner_neg_left, EuclideanSpace.inner_single_left]
        norm_num
    exact lt_of_lt_of_le zero_lt_one (le_restrictedMargin_of_hasMarginEmbedding hN hn hA_bin hUV)
  · have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hpos : 0 < (2 * (n : ℝ)) ^ (-(2 * k : ℤ)) * (2 * (k : ℝ)) ^ (-(1 / 4 : ℝ)) :=
      mul_pos (zpow_pos h2n_pos _) (Real.rpow_pos_of_pos h2k_pos _)
    exact lt_of_lt_of_le hpos (restrictedMargin_two_mul_add_one_ge hN hn hk hA)

/-- For `n ≥ 3k + 1`, `dualSignRank (kSubsetIncidenceMatrix n k) = 2 * k + 1`. -/
theorem dualSignRank_kSubsetIncidenceMatrix_eq {n k : ℕ} (h : 3 * k + 1 ≤ n) :
    dualSignRank (kSubsetIncidenceMatrix n k) = 2 * k + 1 := by
  have hN : 1 ≤ Nat.choose n k := Nat.choose_pos (by omega)
  have hn : 1 ≤ n := by omega
  have hge := dualSignRank_kSubsetIncidenceMatrix_ge h
  have hle : dualSignRank (kSubsetIncidenceMatrix n k) ≤ 2 * k + 1 :=
    (dualSignRank_le_signRank hN hn (isBinaryMatrix_kSubsetIncidenceMatrix n k)).trans
      (signRank_le_two_mul_add_one hN hn (isKSparseMatrix_kSubsetIncidenceMatrix n k))
  omega

/-- For `n ≥ 3k + 1`, `signRank (kSubsetIncidenceMatrix n k) = 2 * k + 1`. -/
theorem signRank_kSubsetIncidenceMatrix_eq {n k : ℕ} (h : 3 * k + 1 ≤ n) :
    signRank (kSubsetIncidenceMatrix n k) = 2 * k + 1 := by
  have hN : 1 ≤ Nat.choose n k := Nat.choose_pos (by omega)
  have hn : 1 ≤ n := by omega
  have hge := two_mul_add_one_le_signRank_kSubset h
  have hle := signRank_le_two_mul_add_one hN hn (isKSparseMatrix_kSubsetIncidenceMatrix n k)
  omega

end AlgebraicMargin

end Papers.arxiv_2605_23556

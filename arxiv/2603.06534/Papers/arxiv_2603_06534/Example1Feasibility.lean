module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2603_06534.AsymmetricScheduling
public import Papers.arxiv_2603_06534.DecodabilityModel
public import Papers.arxiv_2603_06534.Examples
public import Papers.arxiv_2603_06534.LinearDecodability
public import Papers.arxiv_2603_06534.SystemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 1 Channel-Feasibility and Rank-9 Interference Analysis (`m = 1, 2`)

This module formalizes the second paragraph of Example 1 from
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`
(lines 55–65, `arXiv:2603.06534v3`), analyzing the boundary transmit-antenna regimes
`L ∈ {8, 9, 10}` with `(Ω, t, G, β) = (5, 1, 3, 2)` fixed:

- For `m = 1` (`DoF_sch = 12`) at `L = 8`, every single-group extension of `exmp1BaseCol 0` from
  `exmp1BaseCol 1` satisfies `CondC2 3` yet violates `CondC1 8` (`exmp1_m1_violates_condC1_L8`),
  while an explicit joint transmit-receive zero-forcing polynomial construction certifies linear
  decodability on a nonempty Zariski-open dense subset of channel matrices for
  `𝒮 = exmp1BaseCol 0 + {{0, 3}}` (`exmp1_m1_L8_linearly_decodable`).
- For `m = 2` (`DoF_sch = 14`) at `L = 9`, rank-9 interference across the three 3-stream users
  complementary to any group containing the unique 2-stream user rules out linear decodability on
  a nonempty Zariski-open dense subset for all `10` retained columns `exmp1RetainedCol i A`
  (`exmp1_m2_L9_rank9_impossible`).
- For `m = 2` (`DoF_sch = 14`) at `L = 10`, Lemma 1 conditions `C₁` and `C₂` certify Zariski-dense
  linear decodability on every retained column (`exmp1_m2_L10_certified`).

## Source correspondence

Corresponds to
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`
(Example 1, lines 55–65, `arXiv:2603.06534v3`), referencing Lemma 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06534

open scoped Matrix

private lemma userStreamCount_finset_val' {K : ℕ} (s : Finset (Finset (Fin K))) (k : Fin K) :
    userStreamCount s.val k = (s.filter fun T ↦ k ∈ T).card := by
  rw [userStreamCount_def, ← Finset.filter_val]
  rfl

private lemma groupMultiplicity_finset_val' {K : ℕ} (s : Finset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    groupMultiplicity s.val T = if T ∈ s then 1 else 0 := by
  rw [groupMultiplicity_def]
  by_cases hT : T ∈ s
  · simp [hT, Multiset.count_eq_one_of_mem s.nodup hT]
  · simp [hT]

private lemma userStreamCount_singleton' {K : ℕ} (T : Finset (Fin K)) (k : Fin K) :
    userStreamCount ({T} : Multiset (Finset (Fin K))) k = if k ∈ T then 1 else 0 := by
  rw [← add_zero ({T} : Multiset (Finset (Fin K))), Multiset.singleton_add,
    userStreamCount_cons, userStreamCount_zero, Nat.zero_add]

private lemma groupMultiplicity_singleton' {K : ℕ} (T₀ T : Finset (Fin K)) :
    groupMultiplicity ({T₀} : Multiset (Finset (Fin K))) T = if T = T₀ then 1 else 0 := by
  rw [← add_zero ({T₀} : Multiset (Finset (Fin K))), Multiset.singleton_add,
    groupMultiplicity_cons, groupMultiplicity_zero, Nat.zero_add]

private lemma zariski_open_dense_ne_zero {σ : Type*} (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
    let U : Set (σ → ℂ) := {h | MvPolynomial.eval h P ≠ 0}
    @IsOpen (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ) U ∧
    @Dense (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ) U ∧
    U.Nonempty := by
  let U : Set (σ → ℂ) := {h | MvPolynomial.eval h P ≠ 0}
  refine ⟨?_, ?_, ?_⟩
  · rw [AlgebraicGeometry.isOpen_affineZariski_iff]
    refine ⟨Ideal.span {P}, ?_⟩
    ext h
    simp only [MvPolynomial.zeroLocus, Ideal.mem_span_singleton, MvPolynomial.aeval_def,
      Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
    exact ⟨fun hdiv ↦ hdiv P dvd_rfl, fun hP0 p ⟨q, hq⟩ ↦ by simp [hq, hP0]⟩
  · refine AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot ?_
    rw [eq_bot_iff]
    intro q hq
    have hvan : ∀ h, MvPolynomial.eval h (q * P) = 0 := by
      intro h
      by_cases hPh : MvPolynomial.eval h P = 0
      · simp [MvPolynomial.eval_mul, hPh]
      · have hq0 : MvPolynomial.eval h q = 0 := by
          simpa [MvPolynomial.vanishingIdeal, MvPolynomial.aeval_def] using hq h hPh
        simp [MvPolynomial.eval_mul, hq0]
    have hmul0 : q * P = 0 := MvPolynomial.funext hvan
    exact (mul_eq_zero.mp hmul0).resolve_right hP
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvan : ∀ h : σ → ℂ, MvPolynomial.eval h P = 0 := by
      intro h
      by_contra hne
      have hm : h ∈ {h | MvPolynomial.eval h P ≠ 0} := hne
      rw [hemp] at hm
      exact hm
    exact hP (MvPolynomial.funext hvan)

/-! ### Part 1: `m = 1, L = 8` (`DoF_sch = 12`) — `C₁` failure yet Zariski-dense feasibility -/

/-- Every single-group extension `𝒮 = exmp1BaseCol 0 + {T}` (`T ∈ exmp1BaseCol 1`, `m = 1`,
`DoF_sch = 12`) in Example 1 (lines 55–60, `arXiv:2603.06534v3`)
is a valid `2`-subset schedule satisfying `CondC2 3` (`β_k ≤ 3`) yet violating `CondC1 8`
(since the unique pair of `2`-stream users leaves complement stream sum `3 + 3 + 2 = 8`, so
`8 + 1 = 9 > 8`). -/
theorem exmp1_m1_violates_condC1_L8 :
    ∀ T ∈ exmp1BaseCol 1,
      let 𝒮 : Multiset (Finset (Fin 5)) :=
        (exmp1BaseCol 0).val + ({T} : Multiset (Finset (Fin 5)))
      ValidGroupSet 1 Finset.univ 𝒮 ∧
        asymDoF Finset.univ 𝒮 = 12 ∧
        CondC2 3 Finset.univ 𝒮 ∧
        ¬ CondC1 8 Finset.univ 𝒮 := by
  intro T hT
  simp only [exmp1BaseCol_one, Finset.mem_insert, Finset.mem_singleton] at hT
  have hval : ValidGroupSet 1 Finset.univ
      ((exmp1BaseCol 0).val + ({T} : Multiset (Finset (Fin 5)))) := by
    rw [validGroupSet_iff]
    intro T' hT'
    rcases hT with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [exmp1BaseCol_zero, Multiset.mem_add, Multiset.mem_singleton, Finset.mem_val,
        Finset.mem_insert, Finset.mem_singleton] at hT'
      rcases hT' with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
  have hdof : asymDoF Finset.univ
      ((exmp1BaseCol 0).val + ({T} : Multiset (Finset (Fin 5)))) = 12 := by
    rw [asymDoF_eq_card_mul Finset.univ hval, Multiset.card_add, Finset.card_val,
      Multiset.card_singleton, exmp1BaseCol_zero]
    decide
  have hC2 : CondC2 3 Finset.univ
      ((exmp1BaseCol 0).val + ({T} : Multiset (Finset (Fin 5)))) := by
    rw [condC2_iff]
    intro k _
    rcases hT with rfl | rfl | rfl | rfl | rfl <;>
    · rw [userStreamCount_add, userStreamCount_finset_val', userStreamCount_singleton',
        exmp1BaseCol_zero]
      fin_cases k <;> decide
  have hnC1 : ¬ CondC1 8 Finset.univ
      ((exmp1BaseCol 0).val + ({T} : Multiset (Finset (Fin 5)))) := by
    rw [condC1_iff]
    push Not
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · refine ⟨{1, 4}, by simp [exmp1BaseCol_zero], ?_⟩
      simp only [userStreamCount_add, userStreamCount_finset_val', userStreamCount_singleton',
        groupMultiplicity_add, groupMultiplicity_finset_val', groupMultiplicity_singleton',
        exmp1BaseCol_zero]
      decide
    · refine ⟨{3, 4}, by simp [exmp1BaseCol_zero], ?_⟩
      simp only [userStreamCount_add, userStreamCount_finset_val', userStreamCount_singleton',
        groupMultiplicity_add, groupMultiplicity_finset_val', groupMultiplicity_singleton',
        exmp1BaseCol_zero]
      decide
    · refine ⟨{2, 3}, by simp [exmp1BaseCol_zero], ?_⟩
      simp only [userStreamCount_add, userStreamCount_finset_val', userStreamCount_singleton',
        groupMultiplicity_add, groupMultiplicity_finset_val', groupMultiplicity_singleton',
        exmp1BaseCol_zero]
      decide
    · refine ⟨{0, 2}, by simp [exmp1BaseCol_zero], ?_⟩
      simp only [userStreamCount_add, userStreamCount_finset_val', userStreamCount_singleton',
        groupMultiplicity_add, groupMultiplicity_finset_val', groupMultiplicity_singleton',
        exmp1BaseCol_zero]
      decide
    · refine ⟨{0, 1}, by simp [exmp1BaseCol_zero], ?_⟩
      simp only [userStreamCount_add, userStreamCount_finset_val', userStreamCount_singleton',
        groupMultiplicity_add, groupMultiplicity_finset_val', groupMultiplicity_singleton',
        exmp1BaseCol_zero]
      decide
  exact ⟨hval, hdof, hC2, hnC1⟩

private noncomputable def nullVec {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin (n + 1)) R) (c : Fin (n + 1)) : R :=
  (-1) ^ (c : ℕ) * (A.submatrix id c.succAbove).det

private lemma nullVec_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin (n + 1)) R) (c : Fin (n + 1)) :
    f (nullVec A c) = nullVec (A.map f) c := by
  rw [nullVec, nullVec, map_mul, map_pow, map_neg, map_one, RingHom.map_det,
    RingHom.mapMatrix_apply]
  rfl

private lemma mulVec_nullVec {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin (n + 1)) R) :
    A.mulVec (nullVec A) = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦ Fin.cases (A r j) (fun k ↦ A k j) i
  have hdet0 : N.det = 0 := by
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm ?_
    ext j
    simp [N]
  have hlap := Matrix.det_succ_row_zero N
  rw [hdet0] at hlap
  have hsum : ∑ j : Fin (n + 1), A r j * nullVec A j =
      ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * N 0 j * (N.submatrix Fin.succ j.succAbove).det := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : N.submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
      ext i k
      simp [N]
    rw [hsub]
    simp only [N, Matrix.of_apply, Fin.cases_zero, nullVec]
    ring
  rw [hsum, ← hlap]

private lemma nullVec_eq_smul_of_leftInv {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℂ) (u : Fin (n + 1) → ℂ) (c₀ : Fin (n + 1))
    (A_inv : Matrix (Fin n) (Fin n) ℂ)
    (hu_mul : A.mulVec u = 0) (hu_c0 : u c₀ = 1)
    (hinv : A_inv * A.submatrix id c₀.succAbove = 1) :
    nullVec A c₀ ≠ 0 ∧ nullVec A = (nullVec A c₀) • u := by
  have hdet_mul : A_inv.det * (A.submatrix id c₀.succAbove).det = 1 := by
    have h := congrArg Matrix.det hinv
    rwa [Matrix.det_mul, Matrix.det_one] at h
  have hdet_ne : (A.submatrix id c₀.succAbove).det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
  have hne : nullVec A c₀ ≠ 0 := by
    rw [nullVec]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet_ne
  refine ⟨hne, ?_⟩
  let z : Fin (n + 1) → ℂ := nullVec A - (nullVec A c₀) • u
  have hz0 : z c₀ = 0 := by simp [z, hu_c0]
  have hz_mul : A.mulVec z = 0 := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_nullVec, hu_mul, smul_zero,
      sub_zero]
  let z' : Fin n → ℂ := fun i ↦ z (c₀.succAbove i)
  have hz'_mul : (A.submatrix id c₀.succAbove).mulVec z' = 0 := by
    ext r
    have hr := congrFun hz_mul r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
    rw [Fin.sum_univ_succAbove (fun c ↦ A r c * z c) c₀, hz0, mul_zero, zero_add] at hr
    exact hr
  have hz'0 : z' = 0 := by
    calc
      z' = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec z' := (Matrix.one_mulVec z').symm
      _ = (A_inv * A.submatrix id c₀.succAbove).mulVec z' := by rw [hinv]
      _ = A_inv.mulVec ((A.submatrix id c₀.succAbove).mulVec z') :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hz'_mul, Matrix.mulVec_zero]
  ext c
  have hzc : ∀ x : Fin (n + 1), z x = 0 := (Fin.forall_iff_succAbove c₀).mpr
    ⟨hz0, fun i ↦ congrFun hz'0 i⟩
  have h := hzc c
  simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h
  exact h

private lemma det_ne_zero_of_submatrix_inv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (B B_inv : Matrix α α ℂ) (hinv : B_inv * B = 1) (e₁ e₂ : β ≃ α) :
    (B.submatrix e₁ e₂).det ≠ 0 := by
  have hprod : (B_inv.submatrix e₂ e₁) * (B.submatrix e₁ e₂) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e₁ (fun a ↦ B_inv (e₂ i) a * B a (e₂ j))]
    change (B_inv * B) (e₂ i) (e₂ j) = _
    rw [hinv, Matrix.one_apply]
    simp [e₂.injective.eq_iff]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

private abbrev Exmp1M1Poly : Type :=
  MvPolynomial (ChannelCoord 8 3 (Finset.univ : Finset (Fin 5))) ℂ

private def exmp1m1Schedule : Multiset (Finset (Fin 5)) :=
  (exmp1BaseCol 0).val + ({ {0, 3} } : Multiset (Finset (Fin 5)))

private abbrev exmp1m1Beta : Fin 5 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 2

private lemma exmp1m1_beta_eq (k : Fin 5) :
    userStreamCount exmp1m1Schedule k = exmp1m1Beta k := by
  rw [exmp1m1Schedule, userStreamCount_add, userStreamCount_finset_val',
    userStreamCount_singleton', exmp1BaseCol_zero]
  fin_cases k <;> decide

private def exmp1m1Group : Fin 6 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {1, 4}
  | 3 => {0, 2}
  | 4 => {3, 4}
  | 5 => {0, 3}

private lemma exmp1m1Group_inj : Function.Injective exmp1m1Group := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | rfl | (dsimp only [exmp1m1Group] at hab; exact absurd hab (by decide))

private lemma exmp1m1Group_mem (g : Fin 6) : exmp1m1Group g ∈ exmp1m1Schedule := by
  fin_cases g <;> simp [exmp1m1Group, exmp1m1Schedule, exmp1BaseCol_zero]

private lemma exmp1m1_count_eq_one {T : Finset (Fin 5)} (hT : T ∈ exmp1m1Schedule) :
    exmp1m1Schedule.count T = 1 := by
  simp only [exmp1m1Schedule, Multiset.mem_add, Finset.mem_val, exmp1BaseCol_zero,
    Finset.mem_insert, Finset.mem_singleton, Multiset.mem_singleton] at hT
  rcases hT with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
  · simp only [exmp1m1Schedule, exmp1BaseCol_zero]
    decide

private def exmp1m1UserGroupIdx : (k : Fin 5) → Fin (exmp1m1Beta k) → Fin 6
  | 0 => fun m ↦ if (m : ℕ) = 0 then 0 else if (m : ℕ) = 1 then 3 else 5
  | 1 => fun m ↦ if (m : ℕ) = 0 then 0 else 2
  | 2 => fun m ↦ if (m : ℕ) = 0 then 1 else 3
  | 3 => fun m ↦ if (m : ℕ) = 0 then 1 else if (m : ℕ) = 1 then 4 else 5
  | 4 => fun m ↦ if (m : ℕ) = 0 then 2 else 4

private lemma exmp1m1UserGroupIdx_mem (k : Fin 5) (m : Fin (exmp1m1Beta k)) :
    k ∈ exmp1m1Group (exmp1m1UserGroupIdx k m) := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    fin_cases m <;> simp [exmp1m1UserGroupIdx, exmp1m1Group]

private lemma mem_exmp1m1_userGroup_iff (k : Fin 5) (T : Finset (Fin 5)) :
    (T ∈ exmp1m1Schedule ∧ k ∈ T) ↔
      ∃ m : Fin (exmp1m1Beta k), exmp1m1Group (exmp1m1UserGroupIdx k m) = T := by
  constructor
  · rintro ⟨hTS, hkT⟩
    simp only [exmp1m1Schedule, Multiset.mem_add, Finset.mem_val, exmp1BaseCol_zero,
      Finset.mem_insert, Finset.mem_singleton, Multiset.mem_singleton] at hTS
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · rcases hTS with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals
        first
        | (exfalso; revert hkT; decide)
        | (refine ⟨0, ?_⟩; decide)
        | (refine ⟨1, ?_⟩; decide)
        | (refine ⟨2, ?_⟩; decide)
    · rcases hTS with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals
        first
        | (exfalso; revert hkT; decide)
        | (refine ⟨0, ?_⟩; decide)
        | (refine ⟨1, ?_⟩; decide)
    · rcases hTS with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals
        first
        | (exfalso; revert hkT; decide)
        | (refine ⟨0, ?_⟩; decide)
        | (refine ⟨1, ?_⟩; decide)
    · rcases hTS with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals
        first
        | (exfalso; revert hkT; decide)
        | (refine ⟨0, ?_⟩; decide)
        | (refine ⟨1, ?_⟩; decide)
        | (refine ⟨2, ?_⟩; decide)
    · rcases hTS with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals
        first
        | (exfalso; revert hkT; decide)
        | (refine ⟨0, ?_⟩; decide)
        | (refine ⟨1, ?_⟩; decide)
  · rintro ⟨m, rfl⟩
    exact ⟨exmp1m1Group_mem _, exmp1m1UserGroupIdx_mem k m⟩

private lemma exmp1m1UserGroupIdx_inj (k : Fin 5) :
    Function.Injective (fun m ↦ exmp1m1Group (exmp1m1UserGroupIdx k m)) := by
  intro m₁ m₂ hm
  have hm' := exmp1m1Group_inj hm
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    fin_cases m₁ <;> fin_cases m₂ <;>
      first | rfl | exact absurd hm' (by decide)

private noncomputable def exmp1m1StreamColEquiv (k : Fin 5) :
    Fin (userStreamCount exmp1m1Schedule k) ≃ Fin (exmp1m1Beta k) := by
  classical
  let e1 : UserStreamIdx exmp1m1Schedule k ≃ Fin (exmp1m1Beta k) :=
    { toFun := fun s ↦ Classical.choose ((mem_exmp1m1_userGroup_iff k s.1.1.1).mp
        ⟨Multiset.mem_toFinset.mp s.1.1.2, s.2⟩)
      invFun := fun m ↦ ⟨⟨⟨exmp1m1Group (exmp1m1UserGroupIdx k m),
        Multiset.mem_toFinset.mpr (exmp1m1Group_mem _)⟩,
        ⟨0, by rw [exmp1m1_count_eq_one (exmp1m1Group_mem _)]; exact Nat.one_pos⟩⟩,
        exmp1m1UserGroupIdx_mem k m⟩
      left_inv := fun s ↦ by
        have hspec : exmp1m1Group (exmp1m1UserGroupIdx k (Classical.choose
            ((mem_exmp1m1_userGroup_iff k s.1.1.1).mp
              ⟨Multiset.mem_toFinset.mp s.1.1.2, s.2⟩))) = s.1.1.1 :=
          Classical.choose_spec ((mem_exmp1m1_userGroup_iff k s.1.1.1).mp
            ⟨Multiset.mem_toFinset.mp s.1.1.2, s.2⟩)
        rcases s with ⟨⟨⟨T, hTm⟩, ⟨q, hq⟩⟩, hkT⟩
        have hcnt : exmp1m1Schedule.count T = 1 :=
          exmp1m1_count_eq_one (Multiset.mem_toFinset.mp hTm)
        have hTeq : exmp1m1Group (exmp1m1UserGroupIdx k _) = T := hspec
        dsimp only at hTeq
        dsimp only at hq
        rw [hcnt] at hq
        have hq0 : q = 0 := by omega
        apply Subtype.ext
        apply Sigma.ext (Subtype.ext hTeq)
        apply (Fin.heq_ext_iff (congrArg exmp1m1Schedule.count hTeq)).mpr
        simp [hq0]
      right_inv := fun m ↦ by
        apply exmp1m1UserGroupIdx_inj k
        exact Classical.choose_spec ((mem_exmp1m1_userGroup_iff k _).mp
          ⟨exmp1m1Group_mem _, exmp1m1UserGroupIdx_mem k m⟩) }
  exact (streamOfUserRow exmp1m1Schedule k).trans e1

private lemma exmp1m1StreamColEquiv_spec (k : Fin 5) (j : Fin (userStreamCount exmp1m1Schedule k)) :
    (streamOfUserRow exmp1m1Schedule k j).1.1.1 =
      exmp1m1Group (exmp1m1UserGroupIdx k (exmp1m1StreamColEquiv k j)) := by
  classical
  dsimp only [exmp1m1StreamColEquiv, Equiv.trans_apply]
  exact (Classical.choose_spec ((mem_exmp1m1_userGroup_iff k
    (streamOfUserRow exmp1m1Schedule k j).1.1.1).mp
    ⟨Multiset.mem_toFinset.mp (streamOfUserRow exmp1m1Schedule k j).1.1.2,
      (streamOfUserRow exmp1m1Schedule k j).2⟩)).symm

private lemma exmp1m1_exists_group (s : StreamIdx exmp1m1Schedule) :
    ∃ g : Fin 6, exmp1m1Group g = s.1.1 := by
  have hs := Multiset.mem_toFinset.mp s.1.2
  simp only [exmp1m1Schedule, Multiset.mem_add, Finset.mem_val, exmp1BaseCol_zero,
    Finset.mem_insert, Finset.mem_singleton, Multiset.mem_singleton] at hs
  rcases hs with (h | h | h | h | h) | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩
  · exact ⟨4, h.symm⟩
  · exact ⟨5, h.symm⟩

private noncomputable def exmp1m1GroupOfStream (s : StreamIdx exmp1m1Schedule) : Fin 6 :=
  Classical.choose (exmp1m1_exists_group s)

private lemma exmp1m1GroupOfStream_spec (s : StreamIdx exmp1m1Schedule) :
    exmp1m1Group (exmp1m1GroupOfStream s) = s.1.1 :=
  Classical.choose_spec (exmp1m1_exists_group s)

private noncomputable def exmp1m1HPoly (k : Fin 5) : Matrix (Fin 3) (Fin 8) Exmp1M1Poly :=
  fun g l ↦ MvPolynomial.X (⟨k, Finset.mem_univ k⟩, g, l)

private noncomputable def exmp1m1MPoly : Matrix (Fin 9) (Fin 8) Exmp1M1Poly :=
  fun r l ↦
    if hr3 : (r : ℕ) < 3 then exmp1m1HPoly 0 ⟨r.1, hr3⟩ l
    else if hr6 : (r : ℕ) < 6 then exmp1m1HPoly 3 ⟨r.1 - 3, by omega⟩ l
    else exmp1m1HPoly 2 ⟨r.1 - 6, by omega⟩ l

private noncomputable def exmp1m1VPoly : Fin 9 → Exmp1M1Poly :=
  nullVec exmp1m1MPolyᵀ

private noncomputable def exmp1m1UHPoly :
    (k : Fin 5) → Matrix (Fin (exmp1m1Beta k)) (Fin 3) Exmp1M1Poly
  | 0 => (1 : Matrix (Fin 3) (Fin 3) Exmp1M1Poly)
  | 1 => fun i g ↦ if (i : ℕ) = (g : ℕ) then 1 else 0
  | 2 => fun i g ↦ if (i : ℕ) = 0 then exmp1m1VPoly ⟨6 + g.1, by omega⟩
      else if g = 1 then 1 else 0
  | 3 => (1 : Matrix (Fin 3) (Fin 3) Exmp1M1Poly)
  | 4 => fun i g ↦ if (i : ℕ) = (g : ℕ) then 1 else 0

private noncomputable def exmp1m1UHHPoly (k : Fin 5) :
    Matrix (Fin (exmp1m1Beta k)) (Fin 8) Exmp1M1Poly :=
  exmp1m1UHPoly k * exmp1m1HPoly k

private noncomputable def exmp1m1BPoly (g : Fin 6) : Matrix (Fin 7) (Fin 8) Exmp1M1Poly :=
  fun r l ↦
    match g with
    | 0 =>
        if hr2 : (r : ℕ) < 2 then exmp1m1UHHPoly 2 ⟨r.1, hr2⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHPoly 3 ⟨r.1 - 2, by change r.1 - 2 < 3; omega⟩ l
        else exmp1m1UHHPoly 4 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 1 =>
        if hr3 : (r : ℕ) < 3 then exmp1m1UHHPoly 0 ⟨r.1, hr3⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHPoly 1 ⟨r.1 - 3, by change r.1 - 3 < 2; omega⟩ l
        else exmp1m1UHHPoly 4 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 2 =>
        if hr3 : (r : ℕ) < 3 then exmp1m1HPoly 0 ⟨r.1, hr3⟩ l
        else if hr6 : (r : ℕ) < 6 then exmp1m1HPoly 3 ⟨r.1 - 3, by omega⟩ l
        else exmp1m1HPoly 2 1 l
    | 3 =>
        if hr2 : (r : ℕ) < 2 then exmp1m1UHHPoly 1 ⟨r.1, hr2⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHPoly 3 ⟨r.1 - 2, by change r.1 - 2 < 3; omega⟩ l
        else exmp1m1UHHPoly 4 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 4 =>
        if hr3 : (r : ℕ) < 3 then exmp1m1UHHPoly 0 ⟨r.1, hr3⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHPoly 1 ⟨r.1 - 3, by change r.1 - 3 < 2; omega⟩ l
        else exmp1m1UHHPoly 2 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 5 =>
        if hr2 : (r : ℕ) < 2 then exmp1m1UHHPoly 1 ⟨r.1, hr2⟩ l
        else if hr4 : (r : ℕ) < 4 then
          exmp1m1UHHPoly 2 ⟨r.1 - 2, by change r.1 - 2 < 2; omega⟩ l
        else if hr6 : (r : ℕ) < 6 then
          exmp1m1UHHPoly 4 ⟨r.1 - 4, by change r.1 - 4 < 2; omega⟩ l
        else if l = 7 then 1 else 0

private noncomputable def exmp1m1WPoly (g : Fin 6) : Fin 8 → Exmp1M1Poly :=
  nullVec (exmp1m1BPoly g)

private noncomputable def exmp1m1EffPoly (k : Fin 5) :
    Matrix (Fin (exmp1m1Beta k)) (Fin (exmp1m1Beta k)) Exmp1M1Poly :=
  fun i j ↦ ∑ l : Fin 8, exmp1m1UHHPoly k i l * exmp1m1WPoly (exmp1m1UserGroupIdx k j) l

private noncomputable def exmp1m1MainPoly : Exmp1M1Poly :=
  ∏ k : Fin 5, (exmp1m1EffPoly k).det

private def exmp1m1H0Int : Fin 5 → Matrix (Fin 3) (Fin 8) ℤ
  | 0 => ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]]
  | 1 => ![![0, 0, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 1, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0]]
  | 2 => ![![0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1]]
  | 3 => ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]]
  | 4 => ![![1, 0, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 0]]

private def exmp1m1M0Int : Matrix (Fin 9) (Fin 8) ℤ :=
  fun r l ↦
    if hr3 : (r : ℕ) < 3 then exmp1m1H0Int 0 ⟨r.1, hr3⟩ l
    else if hr6 : (r : ℕ) < 6 then exmp1m1H0Int 3 ⟨r.1 - 3, by omega⟩ l
    else exmp1m1H0Int 2 ⟨r.1 - 6, by omega⟩ l

private def exmp1m1VUnitInt : Fin 9 → ℤ :=
  ![0, 0, 1, 1, 0, 0, -1, 0, 0]

private def exmp1m1M0InvInt : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]]

private def exmp1m1UHInt : (k : Fin 5) → Matrix (Fin (exmp1m1Beta k)) (Fin 3) ℤ
  | 0 => (1 : Matrix (Fin 3) (Fin 3) ℤ)
  | 1 => fun i g ↦ if (i : ℕ) = (g : ℕ) then 1 else 0
  | 2 => ![![-1, 0, 0], ![0, 1, 0]]
  | 3 => (1 : Matrix (Fin 3) (Fin 3) ℤ)
  | 4 => fun i g ↦ if (i : ℕ) = (g : ℕ) then 1 else 0

private def exmp1m1UHHInt (k : Fin 5) : Matrix (Fin (exmp1m1Beta k)) (Fin 8) ℤ :=
  exmp1m1UHInt k * exmp1m1H0Int k

private def exmp1m1BInt (g : Fin 6) : Matrix (Fin 7) (Fin 8) ℤ :=
  fun r l ↦
    match g with
    | 0 =>
        if hr2 : (r : ℕ) < 2 then exmp1m1UHHInt 2 ⟨r.1, hr2⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHInt 3 ⟨r.1 - 2, by change r.1 - 2 < 3; omega⟩ l
        else exmp1m1UHHInt 4 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 1 =>
        if hr3 : (r : ℕ) < 3 then exmp1m1UHHInt 0 ⟨r.1, hr3⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHInt 1 ⟨r.1 - 3, by change r.1 - 3 < 2; omega⟩ l
        else exmp1m1UHHInt 4 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 2 =>
        if hr3 : (r : ℕ) < 3 then exmp1m1H0Int 0 ⟨r.1, hr3⟩ l
        else if hr6 : (r : ℕ) < 6 then exmp1m1H0Int 3 ⟨r.1 - 3, by omega⟩ l
        else exmp1m1H0Int 2 1 l
    | 3 =>
        if hr2 : (r : ℕ) < 2 then exmp1m1UHHInt 1 ⟨r.1, hr2⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHInt 3 ⟨r.1 - 2, by change r.1 - 2 < 3; omega⟩ l
        else exmp1m1UHHInt 4 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 4 =>
        if hr3 : (r : ℕ) < 3 then exmp1m1UHHInt 0 ⟨r.1, hr3⟩ l
        else if hr5 : (r : ℕ) < 5 then
          exmp1m1UHHInt 1 ⟨r.1 - 3, by change r.1 - 3 < 2; omega⟩ l
        else exmp1m1UHHInt 2 ⟨r.1 - 5, by change r.1 - 5 < 2; omega⟩ l
    | 5 =>
        if hr2 : (r : ℕ) < 2 then exmp1m1UHHInt 1 ⟨r.1, hr2⟩ l
        else if hr4 : (r : ℕ) < 4 then
          exmp1m1UHHInt 2 ⟨r.1 - 2, by change r.1 - 2 < 2; omega⟩ l
        else if hr6 : (r : ℕ) < 6 then
          exmp1m1UHHInt 4 ⟨r.1 - 4, by change r.1 - 4 < 2; omega⟩ l
        else if l = 7 then 1 else 0

private def exmp1m1C0 : Fin 6 → Fin 8
  | 0 => 0
  | 1 => 4
  | 2 => 7
  | 3 => 0
  | 4 => 4
  | 5 => 0

private def exmp1m1UInt : Fin 6 → Fin 8 → ℤ
  | 0 => ![1, 1, 0, 0, 0, 0, 0, -1]
  | 1 => ![0, 0, 0, 0, 1, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 3 => ![1, 0, -1, 0, 0, 0, -1, 0]
  | 4 => ![0, 0, 0, 0, 1, 1, -1, -1]
  | 5 => ![1, 1, -1, 1, -1, -1, 0, 0]

private def exmp1m1BInvInt : Fin 6 → Matrix (Fin 7) (Fin 7) ℤ
  | 0 =>
    ![![-1, 0, -1, 0, -1, -1, 1], ![-1, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 1, -1, -1, 0, 0, 0],
      ![1, 0, 1, 0, 0, 1, 0]]
  | 1 =>
    ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, -1], ![1, -1, 1, 0, 0, -1, 1], ![-2, 1, -1, 0, 1, 1, -1],
      ![-1, 0, -1, 0, 0, 1, 0]]
  | 2 =>
    ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, -1, -1, 0, 1]]
  | 3 =>
    ![![-1, 0, 1, 0, 0, 0, 1], ![-1, 0, 1, 0, 1, 1, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, -1, 0, 0],
      ![1, 0, -1, 0, -1, 0, 0]]
  | 4 =>
    ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, -1, 0], ![-1, 0, -1, 0, 1, -1, -1], ![0, 0, 1, 0, 0, 1, 1],
      ![1, 0, 2, 1, -1, 2, 1]]
  | 5 =>
    ![![-1, 0, -1, 0, -1, 1, 1], ![0, 0, 0, 0, 1, 0, -1], ![0, 0, -1, 0, -1, 0, 1],
      ![1, -1, 2, 1, 2, 0, -3], ![1, 0, 1, 0, 1, 0, -2], ![-1, 1, -1, 0, -1, 0, 2],
      ![0, 0, 0, 0, 0, 0, 1]]

private def exmp1m1EffInvInt (k : Fin 5) :
    Matrix (Fin (exmp1m1Beta k)) (Fin (exmp1m1Beta k)) ℤ :=
  match k with
  | 0 => ![![1, 0, 1], ![1, -1, 0], ![-1, 1, -1]]
  | 1 => ![![0, 1], ![1, 1]]
  | 2 => ![![1, 1], ![1, 0]]
  | 3 => ![![0, 1, -1], ![1, 0, 1], ![1, 0, 0]]
  | 4 => ![![0, 1], ![-1, 1]]

private lemma exmp1m1M0_ok :
    exmp1m1M0Intᵀ.mulVec exmp1m1VUnitInt = 0 ∧
      exmp1m1VUnitInt 2 = 1 ∧
      exmp1m1M0InvInt * exmp1m1M0Intᵀ.submatrix id (2 : Fin 9).succAbove = 1 := by
  refine ⟨?_, by decide, ?_⟩
  · ext c; fin_cases c <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma exmp1m1BInt_ok (g : Fin 6) :
    (exmp1m1BInt g).mulVec (exmp1m1UInt g) = 0 ∧
      exmp1m1UInt g (exmp1m1C0 g) = 1 ∧
      exmp1m1BInvInt g * (exmp1m1BInt g).submatrix id (exmp1m1C0 g).succAbove = 1 := by
  fin_cases g
  all_goals
    refine ⟨?_, by decide, ?_⟩
    · ext r; fin_cases r <;> decide
    · ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma exmp1m1EffInt_ok (k : Fin 5) :
    exmp1m1EffInvInt k *
      (exmp1m1UHHInt k * Matrix.of fun l m ↦ exmp1m1UInt (exmp1m1UserGroupIdx k m) l) = 1 := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;> decide

private def exmp1m1BScaleVec (α : ℂ) (g : Fin 6) : Fin 7 → ℂ :=
  match g with
  | 0 => fun r ↦ if r = 0 then α else 1
  | 1 => fun _ ↦ 1
  | 2 => fun _ ↦ 1
  | 3 => fun _ ↦ 1
  | 4 => fun r ↦ if r = 5 then α else 1
  | 5 => fun r ↦ if r = 2 then α else 1

private noncomputable def exmp1m1BInvScaleVec (α : ℂ) (g : Fin 6) : Fin 7 → ℂ :=
  match g with
  | 0 => fun r ↦ if r = 0 then α⁻¹ else 1
  | 1 => fun _ ↦ 1
  | 2 => fun _ ↦ 1
  | 3 => fun _ ↦ 1
  | 4 => fun r ↦ if r = 5 then α⁻¹ else 1
  | 5 => fun r ↦ if r = 2 then α⁻¹ else 1

private lemma exmp1m1_invScale_mul_scale {α : ℂ} (hα : α ≠ 0) (g : Fin 6) :
    Matrix.diagonal (exmp1m1BInvScaleVec α g) * Matrix.diagonal (exmp1m1BScaleVec α g) = 1 := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases g <;> fin_cases i <;> simp [exmp1m1BInvScaleVec, exmp1m1BScaleVec, inv_mul_cancel₀ hα]
  · simp [hij]

private def exmp1m1RowScaleDiag (α : ℂ) :
    (k : Fin 5) → Matrix (Fin (exmp1m1Beta k)) (Fin (exmp1m1Beta k)) ℂ
  | 0 => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  | 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 2 => Matrix.diagonal ![α, (1 : ℂ)]
  | 3 => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  | 4 => (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma exmp1m1MainPoly_ne_zero : exmp1m1MainPoly ≠ 0 := by
  intro hP0
  let H₀ : Fin 5 → Matrix (Fin 3) (Fin 8) ℂ := fun k ↦ (exmp1m1H0Int k).map Int.cast
  let ev : Exmp1M1Poly →+* ℂ := MvPolynomial.eval (channelCoords Finset.univ H₀)
  have hev : ev exmp1m1MainPoly = 0 := by
    change MvPolynomial.eval (channelCoords Finset.univ H₀) exmp1m1MainPoly = 0
    rw [hP0, map_zero]
  have hM0_eval : exmp1m1MPoly.map ev = exmp1m1M0Int.map Int.cast := by
    ext r l
    rw [Matrix.map_apply, Matrix.map_apply]
    fin_cases r <;> simp [exmp1m1MPoly, exmp1m1M0Int, exmp1m1HPoly, H₀, ev]
  have hv_eval : (fun r ↦ ev (exmp1m1VPoly r)) = nullVec ((exmp1m1M0Int.map Int.cast)ᵀ) := by
    ext r
    change ev (nullVec exmp1m1MPolyᵀ r) = _
    rw [nullVec_map, Matrix.transpose_map, hM0_eval]
  obtain ⟨hM0_mul, hM0_r0, hM0_inv⟩ := exmp1m1M0_ok
  have hM0_mul_C : (exmp1m1M0Int.map Int.cast)ᵀ.mulVec (fun r ↦ (exmp1m1VUnitInt r : ℂ)) = 0 := by
    have h := congrArg (fun v : Fin 8 → ℤ ↦ fun c ↦ (v c : ℂ)) hM0_mul
    ext c
    have hc := congrFun h c
    simpa [Matrix.mulVec, dotProduct] using hc
  have hM0_inv_C : (exmp1m1M0InvInt.map (Int.cast : ℤ → ℂ)) *
      ((exmp1m1M0Int.map Int.cast)ᵀ).submatrix id (2 : Fin 9).succAbove = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ (M i j : ℂ)) hM0_inv
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  obtain ⟨hαv_ne, hv_smul⟩ := nullVec_eq_smul_of_leftInv ((exmp1m1M0Int.map Int.cast)ᵀ)
    (fun r ↦ (exmp1m1VUnitInt r : ℂ)) 2 (exmp1m1M0InvInt.map Int.cast) hM0_mul_C
    (by norm_num [hM0_r0]) hM0_inv_C
  set αv : ℂ := nullVec ((exmp1m1M0Int.map Int.cast)ᵀ) 2
  have hUHH_eval : ∀ k : Fin 5,
      (exmp1m1UHHPoly k).map ev =
        exmp1m1RowScaleDiag αv k * ((exmp1m1UHHInt k).map (Int.cast : ℤ → ℂ)) := by
    intro k
    have hUH_eq : (exmp1m1UHPoly k).map ev =
        exmp1m1RowScaleDiag αv k * ((exmp1m1UHInt k).map (Int.cast : ℤ → ℂ)) := by
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · ext i j; simp [exmp1m1UHPoly, exmp1m1UHInt, exmp1m1RowScaleDiag, Matrix.one_apply]
      · ext i j; simp [Matrix.map, exmp1m1UHPoly, exmp1m1UHInt, exmp1m1RowScaleDiag]
      · ext i j
        fin_cases i
        · have hv_g : ∀ c : Fin 3, ev (exmp1m1VPoly ⟨6 + c.1, by omega⟩) =
              αv * (exmp1m1VUnitInt ⟨6 + c.1, by omega⟩ : ℂ) := fun c ↦ by
            have h := congrFun hv_eval ⟨6 + c.1, by omega⟩
            rw [h, hv_smul]
            rfl
          rw [Matrix.map_apply]
          simp only [exmp1m1UHPoly, ↓reduceIte]
          rw [hv_g j]
          fin_cases j <;> simp [Matrix.map, exmp1m1RowScaleDiag, exmp1m1UHInt, exmp1m1VUnitInt]
        · fin_cases j <;>
            simp [Matrix.map, exmp1m1UHPoly, exmp1m1UHInt, exmp1m1RowScaleDiag]
      · ext i j; simp [exmp1m1UHPoly, exmp1m1UHInt, exmp1m1RowScaleDiag, Matrix.one_apply]
      · ext i j; simp [Matrix.map, exmp1m1UHPoly, exmp1m1UHInt, exmp1m1RowScaleDiag]
    have hH_eq : (exmp1m1HPoly k).map ev = (exmp1m1H0Int k).map Int.cast := by
      ext g l
      simp [exmp1m1HPoly, H₀, ev]
    have hmul : (exmp1m1UHHPoly k).map ev =
        (exmp1m1UHPoly k).map ev * (exmp1m1HPoly k).map ev := by
      ext i l
      simp [exmp1m1UHHPoly, Matrix.mul_apply, map_sum, map_mul]
    have hint : (exmp1m1UHHInt k).map (Int.cast : ℤ → ℂ) =
        (exmp1m1UHInt k).map Int.cast * (exmp1m1H0Int k).map Int.cast := by
      ext i l
      simp [exmp1m1UHHInt, Matrix.mul_apply]
    rw [hmul, hUH_eq, hH_eq, hint, Matrix.mul_assoc]
  have hUHH0 : ∀ i l, ev (exmp1m1UHHPoly 0 i l) = (exmp1m1UHHInt 0 i l : ℂ) := fun i l ↦ by
    simpa [exmp1m1RowScaleDiag] using congrFun (congrFun (hUHH_eval 0) i) l
  have hUHH1 : ∀ i l, ev (exmp1m1UHHPoly 1 i l) = (exmp1m1UHHInt 1 i l : ℂ) := fun i l ↦ by
    simpa [exmp1m1RowScaleDiag] using congrFun (congrFun (hUHH_eval 1) i) l
  have hUHH2 : ∀ i l, ev (exmp1m1UHHPoly 2 i l) =
      (if (i : ℕ) = 0 then αv else 1) * (exmp1m1UHHInt 2 i l : ℂ) := fun i l ↦ by
    have h := congrFun (congrFun (hUHH_eval 2) i) l
    fin_cases i <;> simpa [exmp1m1RowScaleDiag, Matrix.diagonal_mul] using h
  have hUHH3 : ∀ i l, ev (exmp1m1UHHPoly 3 i l) = (exmp1m1UHHInt 3 i l : ℂ) := fun i l ↦ by
    simpa [exmp1m1RowScaleDiag] using congrFun (congrFun (hUHH_eval 3) i) l
  have hUHH4 : ∀ i l, ev (exmp1m1UHHPoly 4 i l) = (exmp1m1UHHInt 4 i l : ℂ) := fun i l ↦ by
    simpa [exmp1m1RowScaleDiag] using congrFun (congrFun (hUHH_eval 4) i) l
  have hB_eval : ∀ g : Fin 6,
      (exmp1m1BPoly g).map ev =
        Matrix.diagonal (exmp1m1BScaleVec αv g) * ((exmp1m1BInt g).map (Int.cast : ℤ → ℂ)) := by
    intro g
    fin_cases g
    · ext r l
      fin_cases r <;>
        simp [exmp1m1BPoly, exmp1m1BInt, exmp1m1BScaleVec, hUHH2, hUHH3, hUHH4]
    · ext r l
      fin_cases r <;>
        simp [exmp1m1BPoly, exmp1m1BInt, exmp1m1BScaleVec, hUHH0, hUHH1, hUHH4]
    · ext r l
      fin_cases r <;>
        simp [exmp1m1BPoly, exmp1m1BInt, exmp1m1BScaleVec, exmp1m1HPoly, H₀, ev]
    · ext r l
      fin_cases r <;>
        simp [exmp1m1BPoly, exmp1m1BInt, exmp1m1BScaleVec, hUHH1, hUHH3, hUHH4]
    · ext r l
      fin_cases r <;>
        simp [exmp1m1BPoly, exmp1m1BInt, exmp1m1BScaleVec, hUHH0, hUHH1, hUHH2]
    · ext r l
      fin_cases r <;>
        simp [exmp1m1BPoly, exmp1m1BInt, exmp1m1BScaleVec, hUHH1, hUHH2, hUHH4]
  have hw_eval : ∀ g : Fin 6, ∃ αg : ℂ, αg ≠ 0 ∧
      (fun l ↦ ev (exmp1m1WPoly g l)) = αg • (fun l ↦ (exmp1m1UInt g l : ℂ)) := by
    intro g
    obtain ⟨hu_mul, hu_c0, hB_inv⟩ := exmp1m1BInt_ok g
    let B0 := (exmp1m1BPoly g).map ev
    have hw_eq : (fun l ↦ ev (exmp1m1WPoly g l)) = nullVec B0 := by
      ext l
      exact nullVec_map ev (exmp1m1BPoly g) l
    have hu_mul_C : B0.mulVec (fun l ↦ (exmp1m1UInt g l : ℂ)) = 0 := by
      have hu_int_C : ((exmp1m1BInt g).map (Int.cast : ℤ → ℂ)).mulVec
          (fun l ↦ (exmp1m1UInt g l : ℂ)) = 0 := by
        have h := congrArg (fun v : Fin 7 → ℤ ↦ fun r ↦ (v r : ℂ)) hu_mul
        ext r
        have hr := congrFun h r
        simpa [Matrix.mulVec, dotProduct] using hr
      rw [show B0 = (exmp1m1BPoly g).map ev from rfl, hB_eval g, ← Matrix.mulVec_mulVec,
        hu_int_C, Matrix.mulVec_zero]
    have hB_inv_C : ((exmp1m1BInvInt g).map (Int.cast : ℤ → ℂ) *
        Matrix.diagonal (exmp1m1BInvScaleVec αv g)) *
        B0.submatrix id (exmp1m1C0 g).succAbove = 1 := by
      have hB_sub : B0.submatrix id (exmp1m1C0 g).succAbove =
          Matrix.diagonal (exmp1m1BScaleVec αv g) *
            (((exmp1m1BInt g).map (Int.cast : ℤ → ℂ)).submatrix id (exmp1m1C0 g).succAbove) := by
        ext r i
        simp [B0, hB_eval g, Matrix.diagonal_mul]
      have hB_inv_C0 : (exmp1m1BInvInt g).map (Int.cast : ℤ → ℂ) *
          (((exmp1m1BInt g).map (Int.cast : ℤ → ℂ)).submatrix id (exmp1m1C0 g).succAbove) = 1 := by
        ext i j
        have h := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ ↦ (M i j : ℂ)) hB_inv
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      rw [hB_sub, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (exmp1m1BInvScaleVec αv g)),
        exmp1m1_invScale_mul_scale hαv_ne g, Matrix.one_mul, hB_inv_C0]
    obtain ⟨hαg_ne, hsmul⟩ := nullVec_eq_smul_of_leftInv B0 (fun l ↦ (exmp1m1UInt g l : ℂ))
      (exmp1m1C0 g) _ hu_mul_C (by norm_num [hu_c0]) hB_inv_C
    exact ⟨nullVec B0 (exmp1m1C0 g), hαg_ne, hw_eq.trans hsmul⟩
  choose αg hαg_ne hwg using hw_eval
  have heff_det : ∀ k : Fin 5, ev ((exmp1m1EffPoly k).det) ≠ 0 := by
    intro k
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    let dRow : Fin (exmp1m1Beta k) → ℂ :=
      fun i ↦ if k = 2 then if (i : ℕ) = 0 then αv else 1 else 1
    let dCol : Fin (exmp1m1Beta k) → ℂ :=
      fun j ↦ αg (exmp1m1UserGroupIdx k j)
    let M_unit : Matrix (Fin (exmp1m1Beta k)) (Fin (exmp1m1Beta k)) ℂ :=
      ((exmp1m1UHHInt k).map (Int.cast : ℤ → ℂ)) *
        (Matrix.of fun l m ↦ (exmp1m1UInt (exmp1m1UserGroupIdx k m) l : ℂ))
    have hM_eq : (exmp1m1EffPoly k).map ev =
        Matrix.diagonal dRow * M_unit * Matrix.diagonal dCol := by
      ext i j
      rw [Matrix.map_apply, exmp1m1EffPoly, map_sum]
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hsum : ∑ l : Fin 8,
        ev (exmp1m1UHHPoly k i l * exmp1m1WPoly (exmp1m1UserGroupIdx k j) l) =
          ∑ l : Fin 8, (dRow i * ((exmp1m1UHHInt k).map (Int.cast : ℤ → ℂ) i l)) *
            (dCol j * (exmp1m1UInt (exmp1m1UserGroupIdx k j) l : ℂ)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul]
        have h1 : ev (exmp1m1UHHPoly k i l) =
            dRow i * ((exmp1m1UHHInt k).map (Int.cast : ℤ → ℂ) i l) := by
          have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl
          · simp [dRow, hUHH0]
          · simp [dRow, hUHH1]
          · simp [dRow, hUHH2]
          · simp [dRow, hUHH3]
          · simp [dRow, hUHH4]
        have h2 : ev (exmp1m1WPoly (exmp1m1UserGroupIdx k j) l) =
            dCol j * (exmp1m1UInt (exmp1m1UserGroupIdx k j) l : ℂ) := by
          exact congrFun (hwg (exmp1m1UserGroupIdx k j)) l
        rw [h1, h2]
      rw [hsum]
      simp only [M_unit, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hM_unit_inv : ((exmp1m1EffInvInt k).map (Int.cast : ℤ → ℂ)) * M_unit = 1 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin (exmp1m1Beta k)) (Fin (exmp1m1Beta k)) ℤ ↦
        (M i j : ℂ)) (exmp1m1EffInt_ok k)
      simpa [Matrix.mul_apply, Matrix.one_apply, M_unit] using h
    have hM_unit_det : M_unit.det ≠ 0 := by
      have h := congrArg Matrix.det hM_unit_inv
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact right_ne_zero_of_mul_eq_one h
    have hdRow_det : (Matrix.diagonal dRow).det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro i _
      by_cases hk2 : k = 2
      · subst hk2
        fin_cases i <;> simp [dRow, hαv_ne]
      · simp [dRow, hk2]
    have hdCol_det : (Matrix.diagonal dCol).det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro j _
      exact hαg_ne _
    rw [hM_eq, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hdRow_det hM_unit_det) hdCol_det
  have hprod : ev exmp1m1MainPoly ≠ 0 := by
    rw [exmp1m1MainPoly, map_prod, Finset.prod_ne_zero_iff]
    intro k _
    exact heff_det k
  exact hprod hev

/-- Witness of Example 1 (lines 55–60, `arXiv:2603.06534v3`) at
`m = 1`, `L = 8`, `G = 3` (`DoF_sch = 12`): although `CondC1 8` fails for
`𝒮 = exmp1BaseCol 0 + {{0, 3}}`, a joint Tx/Rx zero-forcing solution exists and yields
`IsLinearlyDecodable 8 3 Finset.univ 𝒮` on a nonempty Zariski-open dense subset of channel
realizations. -/
theorem exmp1_m1_L8_linearly_decodable :
    let 𝒦 : Finset (Fin 5) := Finset.univ
    let 𝒮 : Multiset (Finset (Fin 5)) :=
      (exmp1BaseCol 0).val + ({ {0, 3} } : Multiset (Finset (Fin 5)))
    ValidGroupSet 1 𝒦 𝒮 ∧
      asymDoF 𝒦 𝒮 = 12 ∧
      CondC2 3 𝒦 𝒮 ∧
      ¬ CondC1 8 𝒦 𝒮 ∧
      (∃ U : Set (ChannelCoord 8 3 𝒦 → ℂ),
        @IsOpen (ChannelCoord 8 3 𝒦 → ℂ)
          (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 8 3 𝒦)) U ∧
        @Dense (ChannelCoord 8 3 𝒦 → ℂ)
          (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 8 3 𝒦)) U ∧
        U.Nonempty ∧
        ∀ h ∈ U, IsLinearlyDecodable 8 3 𝒦 𝒮 (channelOfCoords 𝒦 h)) ∧
      (∃ H : Fin 5 → Matrix (Fin 3) (Fin 8) ℂ,
        IsLinearlyDecodable 8 3 𝒦 𝒮 H) := by
  have hmem : ({0, 3} : Finset (Fin 5)) ∈ exmp1BaseCol 1 := by
    rw [exmp1BaseCol_one]
    decide
  obtain ⟨hval, hdof, hC2, hnC1⟩ := exmp1_m1_violates_condC1_L8 {0, 3} hmem
  obtain ⟨hOpen, hDense, hNe⟩ := zariski_open_dense_ne_zero exmp1m1MainPoly exmp1m1MainPoly_ne_zero
  have hdec : ∀ h : ChannelCoord 8 3 Finset.univ → ℂ,
      MvPolynomial.eval h exmp1m1MainPoly ≠ 0 →
      IsLinearlyDecodable 8 3 Finset.univ exmp1m1Schedule (channelOfCoords Finset.univ h) := by
    intro h hhP
    let H := channelOfCoords Finset.univ h
    let ev : Exmp1M1Poly →+* ℂ := MvPolynomial.eval (channelCoords Finset.univ H)
    have hev_h : channelCoords Finset.univ H = h := channelCoords_channelOfCoords Finset.univ h
    have hhPH : ev exmp1m1MainPoly ≠ 0 := by simpa [ev, hev_h] using hhP
    let U : ∀ k : ↥(Finset.univ : Finset (Fin 5)),
        Matrix (Fin 3) (Fin (userStreamCount exmp1m1Schedule k.1)) ℂ :=
      fun k r j ↦ star (ev (exmp1m1UHPoly k.1 (exmp1m1StreamColEquiv k.1 j) r))
    let w : StreamIdx exmp1m1Schedule → Fin 8 → ℂ :=
      fun s l ↦ ev (exmp1m1WPoly (exmp1m1GroupOfStream s) l)
    have hUH_mul_H : ∀ k : Fin 5, ∀ j : Fin (userStreamCount exmp1m1Schedule k), ∀ l : Fin 8,
        ((U ⟨k, Finset.mem_univ k⟩)ᴴ * H k) j l =
          ev (exmp1m1UHHPoly k (exmp1m1StreamColEquiv k j) l) := by
      intro k j l
      simp only [Matrix.mul_apply, exmp1m1UHHPoly, map_sum, map_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : (U ⟨k, Finset.mem_univ k⟩)ᴴ j r =
          ev (exmp1m1UHPoly k (exmp1m1StreamColEquiv k j) r) := by
        dsimp only [U, Matrix.conjTranspose_apply]
        exact star_star _
      have h2 : H k r l = ev (exmp1m1HPoly k r l) := by
        simp [exmp1m1HPoly, ev, H]
      rw [h1, h2]
    have hB_mulVec_w : ∀ g : Fin 6,
        ((exmp1m1BPoly g).map ev).mulVec (fun l ↦ ev (exmp1m1WPoly g l)) = 0 := by
      intro g
      have hw_map : (fun l ↦ ev (exmp1m1WPoly g l)) = nullVec ((exmp1m1BPoly g).map ev) := by
        ext l
        exact nullVec_map ev (exmp1m1BPoly g) l
      rw [hw_map, mulVec_nullVec]
    have hM_left : ∀ c : Fin 8,
        ∑ r : Fin 9, ev (exmp1m1VPoly r) * (exmp1m1MPoly.map ev) r c = 0 := by
      intro c
      have hv_map : ∀ r, ev (exmp1m1VPoly r) = nullVec ((exmp1m1MPoly.map ev)ᵀ) r := by
        intro r
        change ev (nullVec exmp1m1MPolyᵀ r) = _
        rw [nullVec_map, Matrix.transpose_map]
      simp_rw [hv_map]
      have hm := congrFun (mulVec_nullVec ((exmp1m1MPoly.map ev)ᵀ)) c
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hm
    rw [isLinearlyDecodable_iff]
    refine ⟨U, w, ?_, ?_⟩
    · intro s
      rw [mem_ker_equivIntfChan_iff]
      intro k'
      have hk_ne : k'.1 ∉ exmp1m1Group (exmp1m1GroupOfStream s) := by
        rw [exmp1m1GroupOfStream_spec s]
        exact (Finset.mem_sdiff.mp k'.2).2
      ext j
      rw [Matrix.mulVec_mulVec]
      change (((U ⟨k'.1, Finset.mem_univ k'.1⟩)ᴴ * H k'.1).mulVec (w s)) j = 0
      simp only [Matrix.mulVec, dotProduct, hUH_mul_H]
      have hrow_zero : ∀ {g : Fin 6} {r : Fin 7}, exmp1m1GroupOfStream s = g →
          ((exmp1m1BPoly g).map ev).mulVec (fun l ↦ ev (exmp1m1WPoly g l)) r =
            ∑ l : Fin 8, ((exmp1m1BPoly g).map ev) r l *
              ev (exmp1m1WPoly (exmp1m1GroupOfStream s) l) := by
        intro g r hg
        subst hg
        rfl
      have hB0 : ∀ g : Fin 6, ∀ r : Fin 7, exmp1m1GroupOfStream s = g →
          ∑ l : Fin 8, ((exmp1m1BPoly g).map ev) r l *
            ev (exmp1m1WPoly (exmp1m1GroupOfStream s) l) = 0 := by
        intro g r hg
        rw [← hrow_zero hg, hB_mulVec_w g, Pi.zero_apply]
      have hfin6 : ∀ g : Fin 6, g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := fun g ↦ by
        fin_cases g <;> simp
      have hm2 : ∀ m : Fin 2, m = 0 ∨ m = 1 := fun m ↦ by fin_cases m <;> simp
      have hm3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := fun m ↦ by fin_cases m <;> simp
      have hmk2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
      have hg_cases := hfin6 (exmp1m1GroupOfStream s)
      have hB0_match : ∀ (g : Fin 6) (r : Fin 7) (k' : Fin 5) (m' : Fin (exmp1m1Beta k')),
          exmp1m1GroupOfStream s = g →
          (∀ l : Fin 8, exmp1m1BPoly g r l = exmp1m1UHHPoly k' m' l) →
          ∑ l : Fin 8, ev (exmp1m1UHHPoly k' m' l) * w s l = 0 := by
        intro g r k' m' hg hrow
        have h := hB0 g r hg
        simp only [Matrix.map_apply, hrow] at h
        exact h
      revert j
      generalize k'.1 = kval at hk_ne ⊢
      have hk_cases : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4 := by
        fin_cases kval <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      all_goals
        intro j
        generalize exmp1m1StreamColEquiv _ j = m
        rcases hg_cases with hg | hg | hg | hg | hg | hg
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm3 m with rfl | rfl | rfl
        · exact hB0_match 1 0 0 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 1 1 0 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 1 2 0 2 hg (fun _ ↦ by simp [exmp1m1BPoly, hmk2])
      · have h0 : ∀ g0 : Fin 3, ∑ l : Fin 8, ev (exmp1m1HPoly 0 g0 l) * w s l = 0 := fun g0 ↦ by
          have hb := hB0 2 ⟨g0.1, by omega⟩ hg
          simpa [Matrix.map_apply, exmp1m1BPoly, g0.isLt, w] using hb
        have hU0 : ∀ g0 : Fin 3, exmp1m1UHHPoly 0 g0 = exmp1m1HPoly 0 g0 := fun g0 ↦ by
          ext l
          simp [exmp1m1UHHPoly, exmp1m1UHPoly]
        rcases hm3 m with rfl | rfl | rfl
        · simpa [hU0 0] using h0 0
        · simpa [hU0 1] using h0 1
        · simpa [hU0 2] using h0 2
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm3 m with rfl | rfl | rfl
        · exact hB0_match 4 0 0 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 4 1 0 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 4 2 0 2 hg (fun _ ↦ by simp [exmp1m1BPoly, hmk2])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 1 3 1 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 1 4 1 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 3 0 1 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 3 1 1 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 4 3 1 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 4 4 1 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 5 0 1 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 5 1 1 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 0 0 2 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 0 1 2 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · have hH0 : ∀ r : Fin 3,
            ∑ l : Fin 8, (exmp1m1MPoly.map ev) ⟨r.1, by omega⟩ l * w s l = 0 := fun r ↦ by
          have hb := hB0 2 ⟨r.1, by omega⟩ hg
          simpa [Matrix.map_apply, exmp1m1BPoly, r.isLt, exmp1m1MPoly, w] using hb
        have hH3 : ∀ r : Fin 3,
            ∑ l : Fin 8, (exmp1m1MPoly.map ev) ⟨3 + r.1, by omega⟩ l * w s l = 0 := fun r ↦ by
          have hb := hB0 2 ⟨3 + r.1, by omega⟩ hg
          have hnot3 : ¬ 3 + r.1 < 3 := by omega
          have hlt6 : 3 + r.1 < 6 := by omega
          simpa [Matrix.map_apply, exmp1m1BPoly, hnot3, hlt6, exmp1m1MPoly, w] using hb
        have hH2_1 : ∑ l : Fin 8, ev (exmp1m1HPoly 2 1 l) * w s l = 0 := by
          have hb := hB0 2 6 hg
          simpa [Matrix.map_apply, exmp1m1BPoly, w] using hb
        rcases hm2 m with rfl | rfl
        · have htot : ∑ r : Fin 9, ev (exmp1m1VPoly r) *
              (∑ l : Fin 8, (exmp1m1MPoly.map ev) r l * w s l) = 0 := by
            calc
              ∑ r : Fin 9, ev (exmp1m1VPoly r) *
                  (∑ l : Fin 8, (exmp1m1MPoly.map ev) r l * w s l)
                  = ∑ l : Fin 8, (∑ r : Fin 9, ev (exmp1m1VPoly r) *
                      (exmp1m1MPoly.map ev) r l) * w s l := by
                    simp_rw [Finset.mul_sum, Finset.sum_mul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
                    ring
              _ = 0 := Finset.sum_eq_zero fun l _ ↦ by rw [hM_left l, zero_mul]
          have hsplit : ∑ r : Fin 9, ev (exmp1m1VPoly r) *
              (∑ l : Fin 8, (exmp1m1MPoly.map ev) r l * w s l) =
              ∑ g2 : Fin 3, ev (exmp1m1VPoly ⟨6 + g2.1, by omega⟩) *
                (∑ l : Fin 8, ev (exmp1m1HPoly 2 g2 l) * w s l) := by
            have hrow_zero : ∀ r : Fin 9, (r : ℕ) < 6 →
                ∑ l : Fin 8, (exmp1m1MPoly.map ev) r l * w s l = 0 := by
              intro r hr
              fin_cases r
              · exact hH0 0
              · exact hH0 1
              · exact hH0 2
              · exact hH3 0
              · exact hH3 1
              · exact hH3 2
              all_goals exact absurd hr (by decide)
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin 9 ↦ (r : ℕ) < 6)]
            have hfirst : ∑ r ∈ Finset.univ.filter (fun r : Fin 9 ↦ (r : ℕ) < 6),
                ev (exmp1m1VPoly r) *
                  (∑ l : Fin 8, (exmp1m1MPoly.map ev) r l * w s l) = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              rw [hrow_zero r (Finset.mem_filter.mp hr).2, mul_zero]
            have hfilt : Finset.univ.filter (fun r : Fin 9 ↦ ¬ (r : ℕ) < 6) =
                Finset.univ.image (fun g2 : Fin 3 ↦ (⟨6 + g2.1, by omega⟩ : Fin 9)) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hr
                refine ⟨⟨r.1 - 6, by omega⟩, Fin.ext (by dsimp; omega)⟩
              · rintro ⟨g2, rfl⟩
                dsimp
                omega
            have hinj : Function.Injective (fun g2 : Fin 3 ↦ (⟨6 + g2.1, by omega⟩ : Fin 9)) :=
              fun a b hab ↦ Fin.ext (by have h := congrArg Fin.val hab; dsimp at h; omega)
            rw [hfirst, zero_add, hfilt, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
            refine Finset.sum_congr rfl fun g2 _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hnot3 : ¬ 6 + g2.1 < 3 := by omega
            have hnot6 : ¬ 6 + g2.1 < 6 := by omega
            simp [Matrix.map_apply, exmp1m1MPoly, hnot3, hnot6]
          have hgoal : ∑ l : Fin 8, ev (exmp1m1UHHPoly 2 0 l) * w s l =
              ∑ g2 : Fin 3, ev (exmp1m1VPoly ⟨6 + g2.1, by omega⟩) *
                (∑ l : Fin 8, ev (exmp1m1HPoly 2 g2 l) * w s l) := by
            have hrow0 : ∀ l : Fin 8, exmp1m1UHHPoly 2 0 l =
                ∑ g2 : Fin 3, exmp1m1VPoly ⟨6 + g2.1, by omega⟩ * exmp1m1HPoly 2 g2 l := by
              intro l
              change (exmp1m1UHPoly 2 * exmp1m1HPoly 2) 0 l = _
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun g2 _ ↦ ?_
              simp [exmp1m1UHPoly]
            simp_rw [hrow0, map_sum, map_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g2 _ ↦ ?_
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum]
          rw [hgoal, ← hsplit, htot]
        · have hrow1 : ∀ l : Fin 8, exmp1m1UHHPoly 2 1 l = exmp1m1HPoly 2 1 l := fun l ↦ by
            change (exmp1m1UHPoly 2 * exmp1m1HPoly 2) 1 l = _
            rw [Matrix.mul_apply, Fin.sum_univ_three]
            simp [exmp1m1UHPoly]
          simpa [hrow1, w] using hH2_1
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 4 5 2 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 4 6 2 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 5 2 2 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 5 3 2 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · rcases hm3 m with rfl | rfl | rfl
        · exact hB0_match 0 2 3 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 0 3 3 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 0 4 3 2 hg (fun _ ↦ by simp [exmp1m1BPoly, hmk2])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · have h3 : ∀ g3 : Fin 3, ∑ l : Fin 8, ev (exmp1m1HPoly 3 g3 l) * w s l = 0 := fun g3 ↦ by
          have hb := hB0 2 ⟨3 + g3.1, by omega⟩ hg
          have hnot3 : ¬ 3 + g3.1 < 3 := by omega
          have hlt6 : 3 + g3.1 < 6 := by omega
          simpa [Matrix.map_apply, exmp1m1BPoly, hnot3, hlt6, w] using hb
        have hU3 : ∀ g3 : Fin 3, exmp1m1UHHPoly 3 g3 = exmp1m1HPoly 3 g3 := fun g3 ↦ by
          ext l
          simp [exmp1m1UHHPoly, exmp1m1UHPoly]
        rcases hm3 m with rfl | rfl | rfl
        · simpa [hU3 0] using h3 0
        · simpa [hU3 1] using h3 1
        · simpa [hU3 2] using h3 2
      · rcases hm3 m with rfl | rfl | rfl
        · exact hB0_match 3 2 3 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 3 3 3 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 3 4 3 2 hg (fun _ ↦ by simp [exmp1m1BPoly, hmk2])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 0 5 4 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 0 6 4 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 1 5 4 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 1 6 4 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 3 5 4 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 3 6 4 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
      · exact absurd (hg ▸ hk_ne) (by simp [exmp1m1Group])
      · rcases hm2 m with rfl | rfl
        · exact hB0_match 5 4 4 0 hg (fun _ ↦ by simp [exmp1m1BPoly])
        · exact hB0_match 5 5 4 1 hg (fun _ ↦ by simp [exmp1m1BPoly])
    · intro k
      rw [Matrix.isUnit_iff_isUnit_det]
      have heff_k_det : ev (exmp1m1EffPoly k.1).det ≠ 0 := by
        rw [exmp1m1MainPoly, map_prod, Finset.prod_ne_zero_iff] at hhPH
        exact hhPH k.1 (Finset.mem_univ k.1)
      have hmat_eq : (U k)ᴴ * H k.1 * userPrecoderMat exmp1m1Schedule w k.1 =
          Matrix.reindex (exmp1m1StreamColEquiv k.1).symm (exmp1m1StreamColEquiv k.1).symm
            ((exmp1m1EffPoly k.1).map ev) := by
        ext i j
        rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.map_apply, exmp1m1EffPoly, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hspec := exmp1m1StreamColEquiv_spec k.1 j
        have hgs : exmp1m1Group (exmp1m1GroupOfStream (streamOfUserRow exmp1m1Schedule k.1 j).1) =
            exmp1m1Group (exmp1m1UserGroupIdx k.1 (exmp1m1StreamColEquiv k.1 j)) :=
          (exmp1m1GroupOfStream_spec _).trans hspec
        have hgi := exmp1m1Group_inj hgs
        have hUeq : U k = U ⟨k.1, Finset.mem_univ k.1⟩ := rfl
        rw [hUeq, map_mul, hUH_mul_H k.1 i l, userPrecoderMat_apply]
        dsimp only [w]
        rw [hgi]
      rw [hmat_eq, Matrix.det_reindex_self]
      rw [RingHom.map_det, RingHom.mapMatrix_apply] at heff_k_det
      exact isUnit_iff_ne_zero.mpr heff_k_det
  have ⟨h0, hh0⟩ := hNe
  have hsched : (exmp1BaseCol 0).val + ({ {0, 3} } : Multiset (Finset (Fin 5))) =
      exmp1m1Schedule := rfl
  rw [hsched]
  exact ⟨hval, hdof, hC2, hnC1,
    ⟨_, hOpen, hDense, hNe, fun h hh ↦ hdec h hh⟩,
    ⟨channelOfCoords Finset.univ h0, hdec h0 hh0⟩⟩

/-! ### Part 2: `m = 2, L = 9, 10` (`DoF_sch = 14`) — Rank-9 impossibility and `L =
  10` certification -/

private lemma isUnit_left_of_mul_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = Fintype.card m)
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) (h : IsUnit (A * B)) :
    ∀ v : m → ℂ, A.mulVec v = 0 → v = 0 := by
  classical
  let e : m ≃ n := Fintype.equivOfCardEq hcard.symm
  let A' : Matrix m m ℂ := A.submatrix e id
  let B' : Matrix m m ℂ := B.submatrix id e
  have hmul : A' * B' = Matrix.reindex e.symm e.symm (A * B) := by
    ext i j
    simp [A', B', Matrix.mul_apply]
  have hdet_prod : A'.det * B'.det ≠ 0 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_reindex_self]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  have hdetA' : A'.det ≠ 0 := left_ne_zero_of_mul hdet_prod
  intro v hv
  have hv' : A'.mulVec v = 0 := by
    ext i
    simpa [A', Matrix.mulVec, dotProduct] using congrFun hv (e i)
  exact Matrix.eq_zero_of_mulVec_eq_zero hdetA' hv'

/-- Rank-9 interference impossibility (Example 1, lines 60–64,
`arXiv:2603.06534v3`): for all `10` retained columns `exmp1RetainedCol i A` of Example 1 (`m = 2`,
`DoF_sch = 14`), at `L = 9, G = 3`, there exists a nonempty Zariski-open dense subset of channel
realizations on which `IsLinearlyDecodable 9 3 Finset.univ (exmp1RetainedCol i A)` fails. -/
theorem exmp1_m2_L9_rank9_impossible :
    let 𝒦 : Finset (Fin 5) := Finset.univ
    ∀ i : Fin 2, ∀ A ∈ exmp1Cand i,
      ∃ U : Set (ChannelCoord 9 3 𝒦 → ℂ),
        @IsOpen (ChannelCoord 9 3 𝒦 → ℂ)
          (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 9 3 𝒦)) U ∧
        @Dense (ChannelCoord 9 3 𝒦 → ℂ)
          (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 9 3 𝒦)) U ∧
        U.Nonempty ∧
        ∀ h ∈ U, ¬ IsLinearlyDecodable 9 3 𝒦 (exmp1RetainedCol i A) (channelOfCoords 𝒦 h) := by
  intro 𝒦 i A hA
  have hex := exmp1_properties
  dsimp only at hex
  obtain ⟨_, hval, _, _, _, hc3, hc2, _⟩ := hex.2.2.2.2.2.2.2.2.2.2 i A hA
  let 𝒮 := exmp1RetainedCol i A
  have hK5 : 𝒦.card = 5 := by decide
  have hc2_pos : (𝒦.filter fun k ↦ userStreamCount 𝒮 k = 2).Nonempty :=
    Finset.card_pos.mp (by rw [hc2]; exact Nat.zero_lt_one)
  obtain ⟨k₂, hk₂_f⟩ := hc2_pos
  have hk₂_cnt : userStreamCount 𝒮 k₂ = 2 := (Finset.mem_filter.mp hk₂_f).2
  have hfilt_pos : 0 < (𝒮.filter fun T ↦ k₂ ∈ T).card := by
    rw [← userStreamCount_def, hk₂_cnt]
    exact Nat.zero_lt_two
  obtain ⟨T, hTf⟩ := Multiset.card_pos_iff_exists_mem.mp hfilt_pos
  obtain ⟨hTS, hk₂T⟩ := Multiset.mem_filter.mp hTf
  have hT_info := (validGroupSet_iff 1 𝒦 𝒮).mp hval T hTS
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hT_info.2]; omega)
  obtain ⟨k₀, hk₀T⟩ := hT_ne
  have hcomp_card : (𝒦 \ T).card = 3 := by
    rw [Finset.card_sdiff_of_subset hT_info.1, hK5, hT_info.2]
  have h_other_eq3 : ∀ k' ∈ 𝒦 \ T, userStreamCount 𝒮 k' = 3 := by
    intro k' hk'
    have hkne : k' ≠ k₂ := fun heq ↦ (Finset.mem_sdiff.mp hk').2 (heq ▸ hk₂T)
    let S3 := 𝒦.filter fun k ↦ userStreamCount 𝒮 k = 3
    let S2 := 𝒦.filter fun k ↦ userStreamCount 𝒮 k = 2
    have hdisj : Disjoint S3 S2 := by
      rw [Finset.disjoint_left]
      intro x hx3 hx2
      have h3 := (Finset.mem_filter.mp hx3).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : S3 ∪ S2 = 𝒦 := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · rw [Finset.card_union_of_disjoint hdisj, hc3, hc2, hK5]
    have hmem_u : k' ∈ S3 ∪ S2 := hunion ▸ (Finset.mem_sdiff.mp hk').1
    rcases Finset.mem_union.mp hmem_u with h3 | h2
    · exact (Finset.mem_filter.mp h3).2
    · have hc2' : S2 = {k₂} := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_singleton, hc2])
        intro x hx
        rw [Finset.mem_singleton]
        by_contra hne
        have hsub : ({k₂, x} : Finset (Fin 5)) ⊆ S2 := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> [exact hk₂_f; exact hx]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne), hc2] at hle
        exact absurd hle (by decide)
      rw [hc2', Finset.mem_singleton] at h2
      exact absurd h2 hkne
  have hcard9 : Fintype.card (↥(𝒦 \ T) × Fin 3) = Fintype.card (Fin 9) := by
    rw [Fintype.card_prod, Fintype.card_coe, hcomp_card, Fintype.card_fin, Fintype.card_fin]
  let rowEquiv : Fin 9 ≃ ↥(𝒦 \ T) × Fin 3 := (Fintype.equivFinOfCardEq hcard9).symm
  let stackPoly : Matrix (Fin 9) (Fin 9) (MvPolynomial (ChannelCoord 9 3 𝒦) ℂ) :=
    Matrix.of fun r c ↦
      MvPolynomial.X (⟨(rowEquiv r).1.1, (Finset.mem_sdiff.mp (rowEquiv r).1.2).1⟩,
        (rowEquiv r).2, c)
  let P : MvPolynomial (ChannelCoord 9 3 𝒦) ℂ := stackPoly.det
  have hP_ne : P ≠ 0 := by
    intro hP0
    let h₀ : ChannelCoord 9 3 𝒦 → ℂ := fun p ↦
      if hk : p.1.1 ∈ 𝒦 \ T then
        if p.2.2 = rowEquiv.symm (⟨p.1.1, hk⟩, p.2.1) then 1 else 0
      else 0
    have hev : MvPolynomial.eval h₀ P = 0 := by rw [hP0, map_zero]
    have hmat1 : stackPoly.map (MvPolynomial.eval h₀) = 1 := by
      ext r c
      rw [Matrix.map_apply, Matrix.one_apply]
      dsimp only [stackPoly]
      rw [Matrix.of_apply, MvPolynomial.eval_X]
      have hr : (rowEquiv r).1.1 ∈ 𝒦 \ T := (rowEquiv r).1.2
      simp only [h₀, hr, ↓reduceDIte]
      by_cases hcr : c = r
      · subst hcr; simp
      · simp [hcr, Ne.symm hcr]
    have hdet1 : MvPolynomial.eval h₀ P = 1 := by
      change (MvPolynomial.eval h₀ : MvPolynomial (ChannelCoord 9 3 𝒦) ℂ →+* ℂ) stackPoly.det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmat1, Matrix.det_one]
    exact one_ne_zero (hdet1.symm.trans hev)
  obtain ⟨hOpen, hDense, hNe⟩ := zariski_open_dense_ne_zero P hP_ne
  refine ⟨_, hOpen, hDense, hNe, fun h hhP hdec ↦ ?_⟩
  let H := channelOfCoords 𝒦 h
  let stackedH : Matrix (Fin 9) (Fin 9) ℂ :=
    fun r c ↦ H (rowEquiv r).1.1 (rowEquiv r).2 c
  have hdet_ne : stackedH.det ≠ 0 := by
    have hev : MvPolynomial.eval h P ≠ 0 := hhP
    have hmap : stackPoly.map (MvPolynomial.eval h) = stackedH := by
      ext r c
      simp only [Matrix.map_apply, stackPoly, Matrix.of_apply, MvPolynomial.eval_X, stackedH, H]
      rw [channelOfCoords_apply_of_mem 𝒦 h (Finset.mem_sdiff.mp (rowEquiv r).1.2).1]
    change (MvPolynomial.eval h : MvPolynomial (ChannelCoord 9 3 𝒦) ℂ →+* ℂ)
      stackPoly.det ≠ 0 at hev
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, hmap] at hev
  obtain ⟨U, w, hnull, hunit⟩ := (isLinearlyDecodable_iff 𝒦 𝒮 H).mp hdec
  let s : StreamIdx 𝒮 :=
    ⟨⟨T, Multiset.mem_toFinset.mpr hTS⟩, ⟨0, Multiset.count_pos.mpr hTS⟩⟩
  have hker := (mem_ker_equivIntfChan_iff 𝒦 𝒮 H U T (w s)).mp (hnull s)
  have hHw0 : ∀ k' : ↥(𝒦 \ T), (H k'.1).mulVec (w s) = 0 := by
    intro k'
    have hk'_mem : k'.1 ∈ 𝒦 := (Finset.mem_sdiff.mp k'.2).1
    have hcard_k' : Fintype.card (Fin (userStreamCount 𝒮 k'.1)) = Fintype.card (Fin 3) := by
      rw [Fintype.card_fin, Fintype.card_fin, h_other_eq3 k'.1 k'.2]
    have hprod_unit : IsUnit ((U ⟨k'.1, hk'_mem⟩)ᴴ *
        (H k'.1 * userPrecoderMat 𝒮 w k'.1)) := by
      rw [← Matrix.mul_assoc]
      exact hunit ⟨k'.1, hk'_mem⟩
    exact isUnit_left_of_mul_isUnit hcard_k' (U ⟨k'.1, hk'_mem⟩)ᴴ
      (H k'.1 * userPrecoderMat 𝒮 w k'.1) hprod_unit ((H k'.1).mulVec (w s)) (hker k')
  have hstack_mul : stackedH.mulVec (w s) = 0 := by
    ext r
    have h0 := congrFun (hHw0 (rowEquiv r).1) (rowEquiv r).2
    simpa [stackedH, Matrix.mulVec, dotProduct] using h0
  have hws0 : w s = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hstack_mul
  let j₀ : Fin (userStreamCount 𝒮 k₀) := (streamOfUserRow 𝒮 k₀).symm ⟨s, hk₀T⟩
  have hcol_zero : ∀ r : Fin (userStreamCount 𝒮 k₀),
      ((U ⟨k₀, hT_info.1 hk₀T⟩)ᴴ * H k₀ * userPrecoderMat 𝒮 w k₀) r j₀ = 0 := by
    intro r
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hj0 : userPrecoderMat 𝒮 w k₀ l j₀ = 0 := by
      rw [userPrecoderMat_apply]
      have hs_eq : (streamOfUserRow 𝒮 k₀ j₀).1 = s := by
        have h := (streamOfUserRow 𝒮 k₀).apply_symm_apply ⟨s, hk₀T⟩
        exact congrArg Subtype.val h
      rw [hs_eq, hws0]
      rfl
    rw [hj0, mul_zero]
  have hdet0 : ((U ⟨k₀, hT_info.1 hk₀T⟩)ᴴ * H k₀ * userPrecoderMat 𝒮 w k₀).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero j₀ hcol_zero
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (hunit ⟨k₀, hT_info.1 hk₀T⟩)).ne_zero hdet0

/-- Certification of Example 1 at `m = 2, L = 10, G = 3` (`DoF_sch = 14`, lines 64–65,
`arXiv:2603.06534v3`): every retained column `exmp1RetainedCol i A` satisfies `CondC1 10` and
`CondC2 3`, and Lemma 1 guarantees `IsLinearlyDecodable 10 3` on a nonempty Zariski-open dense
subset of channel matrices. -/
theorem exmp1_m2_L10_certified :
    let 𝒦 : Finset (Fin 5) := Finset.univ
    ∀ i : Fin 2, ∀ A ∈ exmp1Cand i,
      ValidGroupSet 1 𝒦 (exmp1RetainedCol i A) ∧
        asymDoF 𝒦 (exmp1RetainedCol i A) = 14 ∧
        CondC1 10 𝒦 (exmp1RetainedCol i A) ∧
        CondC2 3 𝒦 (exmp1RetainedCol i A) ∧
        (∃ U : Set (ChannelCoord 10 3 𝒦 → ℂ),
          @IsOpen (ChannelCoord 10 3 𝒦 → ℂ)
            (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 10 3 𝒦)) U ∧
          @Dense (ChannelCoord 10 3 𝒦 → ℂ)
            (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 10 3 𝒦)) U ∧
          U.Nonempty ∧
          ∀ h ∈ U, IsLinearlyDecodable 10 3 𝒦 (exmp1RetainedCol i A)
            (channelOfCoords 𝒦 h)) ∧
        (∃ H : Fin 5 → Matrix (Fin 3) (Fin 10) ℂ,
          IsLinearlyDecodable 10 3 𝒦 (exmp1RetainedCol i A) H) := by
  intro 𝒦 i A hA
  have hex := exmp1_properties
  dsimp only at hex
  obtain ⟨_, hval, hC1, hC2, hdof, _, _, ⟨U, hOpen, hDense, hDec⟩, hEx⟩ :=
    hex.2.2.2.2.2.2.2.2.2.2 i A hA
  exact ⟨hval, hdof, hC1, hC2, ⟨U, hOpen, hDense,
    @Dense.nonempty _ (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 10 3 𝒦))
      U ⟨0⟩ hDense,
    hDec⟩, hEx⟩

end Papers.arxiv_2603_06534

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import Papers.arxiv_2607_04850.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic
import Papers.arxiv_2607_04850.DualAndSpectral
import Papers.arxiv_2607_04850.RandomAndCodes

/-!
# Binary Linear Codes: Subcube Stifling, Approximate Degree, and Spectral Sensitivity

This module formalizes Sections 5.1 and 5.2 of Arjan Cornelissen, Nikhil S. Mande, and Nithish
Raja, *Subcube Stifling* (`arXiv:2607.04850`).

## Main definitions

* `Papers.arxiv_2607_04850.codeProj`: coordinate projection `π_T : S → (T → ZMod 2)` of a binary
  linear code.

## Main results

* `Papers.arxiv_2607_04850.codeProj_compl_injective_iff`,
  `Papers.arxiv_2607_04850.codeProj_surjective_iff`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_codeIndicator_add_one`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_codeIndicator`,
  `Papers.arxiv_2607_04850.exists_linear_subcubeStiflingNumber`: Lemmas 5.1, 5.3, Corollaries
  5.2, 5.4, 5.6, and Theorem 5.5 (`thm:subcube-stifling_upper_bound_for_codes`).
* `Papers.arxiv_2607_04850.codeDist_dual_le_approxDegree_codeIndicator`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_le_approxDegree_affineCodeIndicator`,
  `Papers.arxiv_2607_04850.spectralSensitivity_codeIndicator_of_three_le_codeDist`,
  `Papers.arxiv_2607_04850.exists_linearCode_tight_measures`: Lemma 5.7, Corollary 5.8, Claim
  5.9, and Corollary 5.10.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Matrix

/-! ### Section 5.1: Subcube stifling number and distance of binary linear codes -/

/-- Coordinate projection `π_T : S → (T → ZMod 2)` of a binary linear code `S`. -/
def codeProj {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n)) (T : Finset (Fin n)) :
    S →ₗ[ZMod 2] (T → ZMod 2) where
  toFun x i := x.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem codeProj_apply {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n)) (T : Finset (Fin n))
    (x : S) (i : T) : codeProj S T x i = x.1 i.1 := by
  rfl

/-- **Lemma 5.1 (`lem:inj`)**: `π_{Tᶜ}` is injective iff no nonzero codeword of `S` is supported
inside `T`. -/
theorem codeProj_compl_injective_iff {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n))
    (T : Finset (Fin n)) :
    Function.Injective (codeProj S Tᶜ) ↔
      ∀ w ∈ S, (∀ i, i ∉ T → w i = 0) → w = 0 := by
  constructor
  · intro hinj w hw hsupp
    have h0 : codeProj S Tᶜ ⟨w, hw⟩ = codeProj S Tᶜ 0 := by
      funext j
      exact hsupp j.1 (mem_compl.mp j.2)
    exact congrArg Subtype.val (hinj h0)
  · intro hno u v huv
    apply Subtype.ext
    have hdiff : u.1 - v.1 ∈ S := S.sub_mem u.2 v.2
    have hsupp : ∀ i, i ∉ T → (u.1 - v.1) i = 0 := by
      intro i hi
      have hEq := congrFun huv ⟨i, mem_compl.mpr hi⟩
      simp only [codeProj_apply] at hEq
      simp [hEq]
    exact sub_eq_zero.mp (hno (u.1 - v.1) hdiff hsupp)

/-- **Corollary 5.2 (`cor:inj`, part 1)**: if `|T| < d(S)`, then `π_{Tᶜ}` is injective. -/
theorem codeProj_compl_injective_of_card_lt_codeDist {n : ℕ}
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) (T : Finset (Fin n))
    (hT : (#T : ℕ∞) < codeDist S) :
    Function.Injective (codeProj S Tᶜ) := by
  rw [codeProj_compl_injective_iff]
  intro w hw hsupp
  by_contra hw0
  have hSne : S ≠ ⊥ := fun h => hw0 (by simpa [h] using hw)
  have hwt_le : hammingNorm w ≤ #T := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hiT
    exact hi (hsupp i hiT)
  have hdist_le : (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℕ∞) ≤ (hammingNorm w : ℕ∞) :=
    Nat.cast_le.mpr (Set.hammingMinDist_le_hammingNorm S.zero_mem hw hw0)
  rw [codeDist_of_ne_bot hSne] at hT
  have h1 : (#T : ℕ∞) < (hammingNorm w : ℕ∞) := lt_of_lt_of_le hT hdist_le
  have h2 : #T < hammingNorm w := Nat.cast_lt.mp h1
  omega

/-- **Corollary 5.2 (`cor:inj`, part 2)**: if `S ≠ ⊥`, there exists `T` with `|T| = d(S)` such
that `π_{Tᶜ}` is not injective. -/
theorem exists_not_codeProj_compl_injective_of_ne_bot {n : ℕ}
    {S : TauCeti.LinearCode (ZMod 2) (Fin n)} (hS : S ≠ ⊥) :
    ∃ T : Finset (Fin n), (#T : ℕ∞) = codeDist S ∧ ¬ Function.Injective (codeProj S Tᶜ) := by
  obtain ⟨x, hxS, hx0, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := S.toAddSubgroup) (by
      intro h0; apply hS; ext v; simpa using congrArg (v ∈ ·) h0)
  let T : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0
  refine ⟨T, ?_, ?_⟩
  · rw [codeDist_of_ne_bot hS]
    exact congrArg (Nat.cast : ℕ → ℕ∞) hwt
  · rw [codeProj_compl_injective_iff]
    push Not
    exact ⟨x, hxS, fun i hi => by
      by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hne⟩), hx0⟩

/-- **Lemma 5.3 (`lem:surj`)**: `π_T` is surjective iff no nonzero codeword of `S^⊥` is supported
inside `T`. -/
theorem codeProj_surjective_iff {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n))
    (T : Finset (Fin n)) :
    Function.Surjective (codeProj S T) ↔
      ∀ y ∈ S.euclideanDual, (∀ i, i ∉ T → y i = 0) → y = 0 := by
  constructor
  · intro hsurj y hy hsupp
    funext i
    by_cases hi : i ∈ T
    · let e : T → ZMod 2 := fun j => if j.1 = i then 1 else 0
      obtain ⟨⟨x, hxS⟩, hxe⟩ := hsurj e
      have hdot := Submodule.mem_euclideanDual.mp hy x hxS
      have hdot_eq : x ⬝ᵥ y = y i := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single i]
        · have hxi : x i = 1 := by
            have := congrFun hxe ⟨i, hi⟩
            simpa [codeProj_apply, e] using this
          rw [hxi, one_mul]
        · intro j _ hji
          by_cases hj : j ∈ T
          · have hxj : x j = 0 := by
              have := congrFun hxe ⟨j, hj⟩
              simpa [codeProj_apply, e, hji] using this
            rw [hxj, zero_mul]
          · rw [hsupp j hj, mul_zero]
        · intro h; exact (h (mem_univ i)).elim
      rw [← hdot_eq, hdot]; rfl
    · exact hsupp i hi
  · intro hno
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hdual_ne : (LinearMap.range (codeProj S T)).euclideanDual ≠ ⊥ := by
      intro hbot
      have := congrArg Submodule.euclideanDual hbot
      rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] at this
      exact hne this
    obtain ⟨z, hzD, hz0⟩ := (Submodule.ne_bot_iff _).mp hdual_ne
    let y : Fin n → ZMod 2 := fun i => if hi : i ∈ T then z ⟨i, hi⟩ else 0
    have hyD : y ∈ S.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro x hxS
      have h1 := Submodule.mem_euclideanDual.mp hzD (codeProj S T ⟨x, hxS⟩) ⟨⟨x, hxS⟩, rfl⟩
      have hsum : x ⬝ᵥ y = codeProj S T ⟨x, hxS⟩ ⬝ᵥ z := by
        simp only [dotProduct, y]
        rw [← Finset.sum_subset (subset_univ T)]
        · rw [← Finset.sum_coe_sort T]
          refine sum_congr rfl fun i _ => by simp [codeProj_apply, i.2]
        · intro i _ hiT; simp [hiT]
      rw [hsum, h1]
    have hysupp : ∀ i, i ∉ T → y i = 0 := fun i hi => by simp [y, hi]
    have hy0 : y = 0 := hno y hyD hysupp
    apply hz0
    funext i
    have := congrFun hy0 i.1
    simpa [y, i.2] using this

/-- **Corollary 5.4 (`cor:surj`, part 1)**: if `|T| < d(S^⊥)`, then `π_T` is surjective. -/
theorem codeProj_surjective_of_card_lt_dualDist {n : ℕ}
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) (T : Finset (Fin n))
    (hT : (#T : ℕ∞) < codeDist S.euclideanDual) :
    Function.Surjective (codeProj S T) := by
  rw [codeProj_surjective_iff]
  intro y hy hsupp
  by_contra hy0
  have hDne : S.euclideanDual ≠ ⊥ := fun h => hy0 (by simpa [h] using hy)
  have hwt_le : hammingNorm y ≤ #T := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hiT
    exact hi (hsupp i hiT)
  have hdist_le : (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) : ℕ∞) ≤
      (hammingNorm y : ℕ∞) :=
    Nat.cast_le.mpr (Set.hammingMinDist_le_hammingNorm S.euclideanDual.zero_mem hy hy0)
  rw [codeDist_of_ne_bot hDne] at hT
  have h1 : (#T : ℕ∞) < (hammingNorm y : ℕ∞) := lt_of_lt_of_le hT hdist_le
  have h2 : #T < hammingNorm y := Nat.cast_lt.mp h1
  omega

/-- **Corollary 5.4 (`cor:surj`, part 2)**: if `S ≠ ⊤`, there exists `T` with `|T| = d(S^⊥)` such
that `π_T` is not surjective. -/
theorem exists_not_codeProj_surjective_of_ne_top {n : ℕ}
    {S : TauCeti.LinearCode (ZMod 2) (Fin n)} (hS : S ≠ ⊤) :
    ∃ T : Finset (Fin n), (#T : ℕ∞) = codeDist S.euclideanDual ∧
      ¬ Function.Surjective (codeProj S T) := by
  have hDne : S.euclideanDual ≠ ⊥ := by
    intro h0
    have := congrArg Submodule.euclideanDual h0
    rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] at this
    exact hS this
  obtain ⟨y, hyD, hy0, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := S.euclideanDual.toAddSubgroup) (by
      intro h0; apply hDne; ext v; simpa using congrArg (v ∈ ·) h0)
  let T : Finset (Fin n) := Finset.univ.filter fun i => y i ≠ 0
  refine ⟨T, ?_, ?_⟩
  · rw [codeDist_of_ne_bot hDne]
    exact congrArg (Nat.cast : ℕ → ℕ∞) hwt
  · rw [codeProj_surjective_iff]
    push Not
    exact ⟨y, hyD, fun i hi => by
      by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hne⟩), hy0⟩

/-- **Theorem 5.5 (`thm:subcube-stifling_upper_bound_for_codes`, `ℕ∞` form)**:
for every `n ≥ 1` and every binary linear code `S ≤ (Fin n → ZMod 2)`,
`μ(I_S) + 1 = min(d(S), d(S^⊥))`. -/
theorem subcubeStiflingNumber_codeIndicator_add_one {n : ℕ} (hn : 1 ≤ n)
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    (subcubeStiflingNumber (codeIndicator S) : ℕ∞) + 1 =
      min (codeDist S) (codeDist S.euclideanDual) := by
  have hmin_lt_top : min (codeDist S) (codeDist S.euclideanDual) ≠ ⊤ := by
    by_cases hbot : S = ⊥
    · subst hbot
      have htop : (⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)) ≠ ⊥ := by
        intro h0
        let v : Fin n → ZMod 2 := fun _ => 1
        have hv : v ∈ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)) := trivial
        rw [h0] at hv
        have := congrFun hv ⟨0, hn⟩
        simp [v] at this
      rw [Submodule.euclideanDual_bot_eq_top, codeDist_bot, codeDist_of_ne_bot htop, min_top_left]
      exact ENat.natCast_ne_top _
    · rw [codeDist_of_ne_bot hbot]
      intro h
      have := min_le_left (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℕ∞)
        (codeDist S.euclideanDual)
      rw [h] at this
      exact ENat.natCast_ne_top _ (top_unique this)
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, min (codeDist S) (codeDist S.euclideanDual) = m :=
    ⟨(min (codeDist S) (codeDist S.euclideanDual)).toNat, (ENat.natCast_toNat hmin_lt_top).symm⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    rw [hmz, Nat.cast_zero] at hm_eq
    rcases min_cases (codeDist S) (codeDist S.euclideanDual) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq] at hm_eq
      by_cases hbot : S = ⊥
      · rw [hbot, codeDist_bot] at hm_eq; exact ENat.top_ne_zero hm_eq
      · rw [codeDist_of_ne_bot hbot] at hm_eq
        have h0 : Set.hammingMinDist (S : Set (Fin n → ZMod 2)) = 0 := by exact_mod_cast hm_eq
        rw [Set.hammingMinDist_eq_zero_iff] at h0
        obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S).mp hbot
        exact hx0 (h0 hxS S.zero_mem)
    · rw [heq] at hm_eq
      by_cases hbot : S.euclideanDual = ⊥
      · rw [hbot, codeDist_bot] at hm_eq; exact ENat.top_ne_zero hm_eq
      · rw [codeDist_of_ne_bot hbot] at hm_eq
        have h0 : Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) = 0 := by
          exact_mod_cast hm_eq
        rw [Set.hammingMinDist_eq_zero_iff] at h0
        obtain ⟨x, hxD, hx0⟩ := (Submodule.ne_bot_iff S.euclideanDual).mp hbot
        exact hx0 (h0 hxD S.euclideanDual.zero_mem)
  rw [hm_eq]
  suffices hEq : subcubeStiflingNumber (codeIndicator S) = m - 1 by
    rw [hEq, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← Nat.cast_add, Nat.sub_add_cancel hm_pos]
  apply le_antisymm
  · -- Upper bound: `¬ IsSubcubeStifled (codeIndicator S) m`
    have hnot : ¬ IsSubcubeStifled (codeIndicator S) m := by
      intro hstif
      rcases min_cases (codeDist S) (codeDist S.euclideanDual) with ⟨heq, _⟩ | ⟨heq, _⟩
      · have hdS : codeDist S = m := heq.symm.trans hm_eq
        have hSne : S ≠ ⊥ := by
          intro h; rw [h, codeDist_bot] at hdS; exact ENat.top_ne_natCast m hdS
        obtain ⟨x, hxS, hx0, hwt⟩ :=
          Set.exists_hammingNorm_eq_hammingMinDist (E := S.toAddSubgroup) (by
            intro h0; apply hSne; ext v; simpa using congrArg (v ∈ ·) h0)
        have hm_wt : hammingNorm x = m := by
          rw [codeDist_of_ne_bot hSne] at hdS
          have h1 : Set.hammingMinDist (S : Set (Fin n → ZMod 2)) = m := by exact_mod_cast hdS
          change hammingNorm x = Set.hammingMinDist (S : Set (Fin n → ZMod 2)) at hwt
          omega
        let T : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0
        have hTcard : #T = m := hm_wt
        let bx : BitString n := (bitStringEquivZMod2 n).symm x
        let b : T → Bool := fun i => bx i.1
        obtain ⟨c, hc⟩ := hstif T hTcard.le b
        have hb_one : restrictOutside (codeIndicator S) T c b = true := by
          rw [hc, pointIndicator_self]
        have hbc_mem : bitStringEquivZMod2 n (patchString T b c) ∈ S := by
          rwa [restrictOutside_apply, codeIndicator_eq_true_iff] at hb_one
        let b0 : T → Bool := fun _ => false
        have hb0_ne : b0 ≠ b := by
          intro hEq
          apply hx0
          funext i
          by_cases hi : i ∈ T
          · have h1 := congrFun hEq ⟨i, hi⟩
            simp only [b0, b, bx, bitStringEquivZMod2_symm_apply] at h1
            have : x i = 0 := by simpa using h1.symm
            exact this
          · by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hne⟩)
        have hbc0_eq : bitStringEquivZMod2 n (patchString T b0 c) =
            bitStringEquivZMod2 n (patchString T b c) + x := by
          funext i
          by_cases hi : i ∈ T
          · rw [Pi.add_apply, bitStringEquivZMod2_apply, bitStringEquivZMod2_apply,
              patchString_of_mem hi, patchString_of_mem hi]
            simp only [b0, b, bx, bitStringEquivZMod2_symm_apply, Bool.false_eq_true, ↓reduceIte]
            have hne : x i ≠ 0 := (mem_filter.mp hi).2
            have hz : ∀ a : ZMod 2,
                a ≠ 0 → (0 : ZMod 2) = (if decide (a ≠ 0) then 1 else 0) + a := by
              decide
            exact hz (x i) hne
          · have hx0i : x i = 0 := by
              by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hne⟩)
            rw [Pi.add_apply, bitStringEquivZMod2_apply, bitStringEquivZMod2_apply,
              patchString_of_notMem hi, patchString_of_notMem hi, hx0i, add_zero]
        have hbc0_mem : bitStringEquivZMod2 n (patchString T b0 c) ∈ S := by
          rw [hbc0_eq]; exact S.add_mem hbc_mem hxS
        have hb0_one : restrictOutside (codeIndicator S) T c b0 = true := by
          rw [restrictOutside_apply, codeIndicator_eq_true_iff]; exact hbc0_mem
        have hb0_zero : restrictOutside (codeIndicator S) T c b0 = false := by
          rw [hc, pointIndicator_apply]; simp [hb0_ne]
        exact Bool.false_ne_true (hb0_zero.symm.trans hb0_one)
      · have hdD : codeDist S.euclideanDual = m := heq.symm.trans hm_eq
        have hSne : S ≠ ⊤ := by
          intro h; rw [h, Submodule.euclideanDual_top_eq_bot, codeDist_bot] at hdD
          exact ENat.top_ne_natCast m hdD
        obtain ⟨T, hTm, hnotSurj⟩ := exists_not_codeProj_surjective_of_ne_top hSne
        rw [hdD] at hTm
        have hTcard : #T = m := by exact_mod_cast hTm
        simp only [Function.Surjective, not_forall, not_exists] at hnotSurj
        obtain ⟨z, hz⟩ := hnotSurj
        let b : T → Bool := fun i => decide (z i ≠ 0)
        obtain ⟨c, hc⟩ := hstif T hTcard.le b
        have hb_one : restrictOutside (codeIndicator S) T c b = true := by
          rw [hc, pointIndicator_self]
        have hbc_mem : bitStringEquivZMod2 n (patchString T b c) ∈ S := by
          rwa [restrictOutside_apply, codeIndicator_eq_true_iff] at hb_one
        apply hz ⟨bitStringEquivZMod2 n (patchString T b c), hbc_mem⟩
        funext i
        rw [codeProj_apply]
        dsimp only
        rw [bitStringEquivZMod2_apply, patchString_of_mem i.2]
        dsimp [b]
        have hz2 : ∀ a : ZMod 2, (if decide (a ≠ 0) then (1 : ZMod 2) else 0) = a := by decide
        exact hz2 (z i)
    by_contra hgt
    have hm_le : m ≤ subcubeStiflingNumber (codeIndicator S) := by omega
    exact hnot (isSubcubeStifled_of_pos_le_subcubeStiflingNumber hm_pos hm_le)
  · -- Lower bound: `m - 1 ≤ μ(codeIndicator S)`
    by_cases hm1 : m = 1
    · rw [hm1]; simp
    have hmlt_n : m - 1 ≤ n := by
      rcases min_cases (codeDist S) (codeDist S.euclideanDual) with ⟨heq, _⟩ | ⟨heq, _⟩
      · have hdS : codeDist S = m := heq.symm.trans hm_eq
        have hSne : S ≠ ⊥ := by
          intro h; rw [h, codeDist_bot] at hdS; exact ENat.top_ne_natCast m hdS
        rw [codeDist_of_ne_bot hSne] at hdS
        have hmn : m ≤ n := by
          have : Set.hammingMinDist (S : Set (Fin n → ZMod 2)) = m := by exact_mod_cast hdS
          simpa [this] using Set.hammingMinDist_le_card (C := (S : Set (Fin n → ZMod 2)))
        omega
      · have hdD : codeDist S.euclideanDual = m := heq.symm.trans hm_eq
        have hDne : S.euclideanDual ≠ ⊥ := by
          intro h; rw [h, codeDist_bot] at hdD; exact ENat.top_ne_natCast m hdD
        rw [codeDist_of_ne_bot hDne] at hdD
        have hmn : m ≤ n := by
          have : Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) = m := by
            exact_mod_cast hdD
          simpa [this] using
            Set.hammingMinDist_le_card (C := (S.euclideanDual : Set (Fin n → ZMod 2)))
        omega
    refine le_subcubeStiflingNumber_of_isSubcubeStifled hmlt_n ?_
    intro T hTm b
    have hTlt : (#T : ℕ∞) < min (codeDist S) (codeDist S.euclideanDual) := by
      rw [hm_eq]; exact Nat.cast_lt.mpr (by omega)
    have hinj := codeProj_compl_injective_of_card_lt_codeDist S T
      (lt_of_lt_of_le hTlt (min_le_left _ _))
    have hsurj := codeProj_surjective_of_card_lt_dualDist S T
      (lt_of_lt_of_le hTlt (min_le_right _ _))
    let bZ : T → ZMod 2 := fun i => if b i then 1 else 0
    obtain ⟨⟨s, hsS⟩, hsb⟩ := hsurj bZ
    let c : (Tᶜ : Finset (Fin n)) → Bool := fun j => decide (s j.1 ≠ 0)
    refine ⟨c, ?_⟩
    funext y
    rw [restrictOutside_apply, pointIndicator_apply, Bool.eq_iff_iff, codeIndicator_eq_true_iff,
      decide_eq_true_iff]
    have hsc_eq : bitStringEquivZMod2 n (patchString T b c) = s := by
      funext i
      by_cases hi : i ∈ T
      · rw [bitStringEquivZMod2_apply, patchString_of_mem hi]
        have := congrFun hsb ⟨i, hi⟩
        simpa [codeProj_apply, bZ] using this.symm
      · rw [bitStringEquivZMod2_apply, patchString_of_notMem hi]
        dsimp [c]
        have hz2 : ∀ a : ZMod 2, (if decide (a ≠ 0) then (1 : ZMod 2) else 0) = a := by decide
        exact hz2 (s i)
    constructor
    · intro hyS
      have hproj_eq : codeProj S Tᶜ ⟨bitStringEquivZMod2 n (patchString T y c), hyS⟩ =
          codeProj S Tᶜ ⟨s, hsS⟩ := by
        funext j
        have hj : j.1 ∉ T := mem_compl.mp j.2
        rw [codeProj_apply, codeProj_apply]
        dsimp only
        rw [bitStringEquivZMod2_apply, patchString_of_notMem hj]
        dsimp [c]
        have hz2 : ∀ a : ZMod 2, (if decide (a ≠ 0) then (1 : ZMod 2) else 0) = a := by decide
        exact hz2 (s j.1)
      have hvec := congrArg Subtype.val (hinj hproj_eq)
      dsimp only at hvec
      rw [← hsc_eq] at hvec
      have hpatch := (bitStringEquivZMod2 n).injective hvec
      funext i
      have := congrFun hpatch i.1
      simpa [patchString_of_mem i.2] using this
    · rintro rfl
      rw [hsc_eq]; exact hsS

/-- **Theorem 5.5 (`thm:subcube-stifling_upper_bound_for_codes`, `ℕ` form)**:
`μ(I_S) = min(d(S), d(S^⊥)).toNat - 1` for every `n ≥ 1`. -/
theorem subcubeStiflingNumber_codeIndicator {n : ℕ} (hn : 1 ≤ n)
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    subcubeStiflingNumber (codeIndicator S) =
      (min (codeDist S) (codeDist S.euclideanDual)).toNat - 1 := by
  have h := subcubeStiflingNumber_codeIndicator_add_one hn S
  have h1 : (subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) =
      (min (codeDist S) (codeDist S.euclideanDual)).toNat := by
    have h' : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℕ∞) =
        min (codeDist S) (codeDist S.euclideanDual) := by
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have := congrArg ENat.toNat h'
    rwa [ENat.toNat_natCast] at this
  omega

/-- **Corollary 5.6 (`cor:mulinearlb`)**: for every `0 < δ < 0.11`, for all sufficiently large `n`,
there exists a Boolean function `f = I_S : {0,1}^n → {0,1}` with `μ(f) ≥ δ n - 1`. -/
theorem exists_linear_subcubeStiflingNumber {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 11 / 100) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ S : TauCeti.LinearCode (ZMod 2) (Fin n),
        δ * (n : ℝ) - 1 ≤ (subcubeStiflingNumber (codeIndicator S) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_linearCode_linear_dist_and_dualDist hδ0 hδ1
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  obtain ⟨S, _, hSne, hDne, h1, h2⟩ := hN₀ n ((le_max_left _ _).trans hn)
  refine ⟨S, ?_⟩
  have hmu := subcubeStiflingNumber_codeIndicator_add_one ((le_max_right _ _).trans hn) S
  rw [codeDist_of_ne_bot hSne] at hmu h1
  rw [codeDist_of_ne_bot hDne] at hmu h2
  have hnat : subcubeStiflingNumber (codeIndicator S) + 1 =
      min (Set.hammingMinDist (S : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2))) := by
    rcases le_total (Set.hammingMinDist (S : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2))) with hle | hle
    · rw [min_eq_left hle]
      rw [min_eq_left (Nat.cast_le.mpr hle)] at hmu
      have h' : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℕ∞) =
          ((Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hmu
      exact_mod_cast h'
    · rw [min_eq_right hle]
      rw [min_eq_right (Nat.cast_le.mpr hle)] at hmu
      have h' : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℕ∞) =
          ((Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hmu
      exact_mod_cast h'
  simp only [ENat.toNat_natCast] at h1 h2
  have hminR : δ * (n : ℝ) ≤ (subcubeStiflingNumber (codeIndicator S) : ℝ) + 1 := by
    have : (subcubeStiflingNumber (codeIndicator S) : ℝ) + 1 =
        min (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℝ)
          (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) : ℝ) := by
      have : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℝ) =
          ((min (Set.hammingMinDist (S : Set (Fin n → ZMod 2)))
            (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2))) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_min] using this
    rw [this]; exact le_min h1 h2
  linarith

/-! ### Section 5.2: Approximate degree and spectral sensitivity of linear codes -/

private theorem chi_eq_neg_one_dotProduct {n : ℕ} (T : Finset (Fin n)) (x : BitString n) :
    chi ℝ T x = if bitStringEquivZMod2 n x ⬝ᵥ (fun i => if i ∈ T then 1 else 0) = 0
      then 1 else -1 := by
  have hsum : (∑ i ∈ T, if x i then (1 : ZMod 2) else 0) =
      bitStringEquivZMod2 n x ⬝ᵥ (fun i => if i ∈ T then 1 else 0) := by
    simp only [dotProduct, bitStringEquivZMod2_apply, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter]
  rw [← hsum, chi_eq_prod_signVal]
  clear hsum
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    cases x a
    · simp only [signVal, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
    · simp only [signVal, ↓reduceIte, neg_one_mul]
      set v : ZMod 2 := ∑ i ∈ s, if x i then (1 : ZMod 2) else 0
      have hz : ∀ u : ZMod 2,
          -(if u = 0 then (1 : ℝ) else -1) = if 1 + u = 0 then 1 else -1 := by
        intro u
        have hu : u = 0 ∨ u = 1 := by
          have h : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
          exact h u
        rcases hu with rfl | rfl
        · simp
        · have heq : (1 : ZMod 2) + 1 = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [heq, h10]
      exact hz v

/-- **Lemma 5.7 (`lemma:approx_deg_of_linear_codes`)**:
for every proper binary linear code `S < (Fin n → ZMod 2)` and every `ε < 1 / 2`,
`d(S^⊥) ≤ adeg_ε(I_S)`. -/
theorem codeDist_dual_le_approxDegree_codeIndicator {n : ℕ}
    {S : TauCeti.LinearCode (ZMod 2) (Fin n)} (hS : S ≠ ⊤)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (codeDist S.euclideanDual).toNat ≤ approxDegree ε (codeIndicator S) := by
  classical
  have hDne : S.euclideanDual ≠ ⊥ := by
    intro h0
    have := congrArg Submodule.euclideanDual h0
    rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] at this
    exact hS this
  let dD := (codeDist S.euclideanDual).toNat
  rcases Nat.eq_zero_or_pos dD with hd0 | hd_pos
  · change dD ≤ _; rw [hd0]; exact Nat.zero_le _
  let R : Finset (BitString n) := Finset.univ.filter fun x => bitStringEquivZMod2 n x ∈ S
  have hR_pos : 0 < #R := by
    refine card_pos.mpr ⟨fun _ => false, ?_⟩
    simp only [R, mem_filter, mem_univ, true_and]
    have : bitStringEquivZMod2 n (fun _ => false) = 0 := by
      funext i; simp [bitStringEquivZMod2_apply]
    rw [this]; exact S.zero_mem
  have hR_lt : #R < 2 ^ n := by
    have hlt : #R < Fintype.card (BitString n) := by
      refine Finset.card_lt_card ⟨subset_univ R, ?_⟩
      intro hsub
      apply hS
      rw [eq_top_iff]
      intro v _
      have hv := hsub (mem_univ ((bitStringEquivZMod2 n).symm v))
      simp only [R, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hv
      exact hv
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hlt
  have hsub_ne : (2 : ℝ) ^ n - (#R : ℝ) ≠ 0 := by
    have : (#R : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hR_lt
    linarith
  let ρ : ℝ := (#R : ℝ) / (2 : ℝ) ^ n
  have hρ_lt : ρ < 1 := by
    dsimp [ρ]; rw [div_lt_one (by positivity)]; exact_mod_cast hR_lt
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  let ψ : BitString n → ℝ := fun x =>
    (1 / (2 * (1 - ρ))) * ((bitVal ℝ (codeIndicator S x)) / (#R : ℝ) - 1 / (2 : ℝ) ^ n)
  have hR_ind : ∀ x : BitString n, codeIndicator S x = true ↔ x ∈ R := fun x => by
    simp [R, codeIndicator_eq_true_iff]
  have hL1 : ∑ x : BitString n, |ψ x| = 1 := by
    rw [← sum_add_sum_compl R]
    have h1 : ∑ x ∈ R, |ψ x| = 1 / 2 := by
      have hterm : ∀ x ∈ R, |ψ x| = (1 / (2 * (1 - ρ))) * (1 / (#R : ℝ) - 1 / (2 : ℝ) ^ n) := by
        intro x hx
        have hfx : codeIndicator S x = true := (hR_ind x).mpr hx
        simp only [ψ, hfx, bitVal_true]
        rw [abs_of_nonneg]
        refine mul_nonneg (by positivity) ?_
        have hle : (#R : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hR_lt.le
        have : 1 / (2 : ℝ) ^ n ≤ 1 / (#R : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr hR_pos) hle
        linarith
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [ρ] at h1ρ_pos ⊢
      field_simp [h1ρ_pos.ne', hR0, h20, hsub_ne]
    have h2 : ∑ x ∈ Rᶜ, |ψ x| = 1 / 2 := by
      have hterm : ∀ x ∈ Rᶜ, |ψ x| = (1 / (2 * (1 - ρ))) * (1 / (2 : ℝ) ^ n) := by
        intro x hx
        have hfx : codeIndicator S x = false := by
          by_contra h
          have : codeIndicator S x = true := by cases h' : codeIndicator S x <;> simp_all
          exact (mem_compl.mp hx) ((hR_ind x).mp this)
        simp only [ψ, hfx, bitVal_false, zero_div, zero_sub, mul_neg, abs_neg]
        rw [abs_of_nonneg (by positivity)]
      rw [sum_congr rfl hterm, sum_const, card_compl, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hR_lt.le]
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [ρ] at h1ρ_pos ⊢
      push_cast
      field_simp [h1ρ_pos.ne', h20, hsub_ne]
    linarith
  have hcorr : (ε : ℝ) < ∑ x : BitString n, ψ x * bitVal ℝ (codeIndicator S x) := by
    have heq : ∑ x : BitString n, ψ x * bitVal ℝ (codeIndicator S x) = 1 / 2 := by
      rw [← sum_add_sum_compl R]
      have h0 : ∑ x ∈ Rᶜ, ψ x * bitVal ℝ (codeIndicator S x) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hfx : codeIndicator S x = false := by
          by_contra h
          have : codeIndicator S x = true := by cases h' : codeIndicator S x <;> simp_all
          exact (mem_compl.mp hx) ((hR_ind x).mp this)
        simp [hfx]
      rw [h0, add_zero]
      have hterm : ∀ x ∈ R, ψ x * bitVal ℝ (codeIndicator S x) =
          (1 / (2 * (1 - ρ))) * (1 / (#R : ℝ) - 1 / (2 : ℝ) ^ n) := by
        intro x hx
        have hfx : codeIndicator S x = true := (hR_ind x).mpr hx
        simp [ψ, hfx]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [ρ] at h1ρ_pos ⊢
      field_simp [h1ρ_pos.ne', hR0, h20, hsub_ne]
    linarith
  have hphd : ∀ T : Finset (Fin n), #T ≤ dD - 1 → ∑ x : BitString n, ψ x * chi ℝ T x = 0 := by
    intro T hT
    have hsum_split : ∑ x : BitString n, ψ x * chi ℝ T x =
        (1 / (2 * (1 - ρ))) *
          ((1 / (#R : ℝ)) * ∑ x ∈ R, chi ℝ T x -
            (1 / (2 : ℝ) ^ n) * ∑ x : BitString n, chi ℝ T x) := by
      have hRsum : ∑ x : BitString n, bitVal ℝ (codeIndicator S x) * chi ℝ T x =
          ∑ x ∈ R, chi ℝ T x := by
        rw [← sum_add_sum_compl R]
        have h0 : ∑ x ∈ Rᶜ, bitVal ℝ (codeIndicator S x) * chi ℝ T x = 0 := by
          refine sum_eq_zero fun x hx => ?_
          have hfx : codeIndicator S x = false := by
            by_contra h
            have : codeIndicator S x = true := by cases h' : codeIndicator S x <;> simp_all
            exact (mem_compl.mp hx) ((hR_ind x).mp this)
          simp [hfx]
        rw [h0, add_zero]
        refine sum_congr rfl fun x hx => by simp [(hR_ind x).mpr hx]
      calc ∑ x : BitString n, ψ x * chi ℝ T x
          = (1 / (2 * (1 - ρ))) *
              ((1 / (#R : ℝ)) * ∑ x, bitVal ℝ (codeIndicator S x) * chi ℝ T x -
                (1 / (2 : ℝ) ^ n) * ∑ x, chi ℝ T x) := by
            simp_rw [mul_sub, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun x _ => by dsimp [ψ]; ring
        _ = _ := by rw [hRsum]
    rw [hsum_split]
    rcases Finset.eq_empty_or_nonempty T with rfl | hTne
    · simp only [chi_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hR0, h20]; ring
    · have hchi_all : ∑ x : BitString n, chi ℝ T x = 0 := by
        have h := expect_chi_mul_chi (∅ : Finset (Fin n)) T
        simp only [chi_empty, one_mul, Finset.expect_eq_sum_div_card] at h
        have hne : (∅ : Finset (Fin n)) ≠ T := hTne.ne_empty.symm
        simp only [hne, ↓reduceIte] at h
        have hc : (Fintype.card (BitString n) : ℝ) ≠ 0 := by simp
        exact (div_eq_zero_iff.mp h).resolve_right hc
      have hchi_R : ∑ x ∈ R, chi ℝ T x = 0 := by
        let α : Fin n → ZMod 2 := fun i => if i ∈ T then 1 else 0
        have hα0 : α ≠ 0 := by
          obtain ⟨i, hi⟩ := hTne
          intro h0
          have := congrFun h0 i
          simp [α, hi] at this
        have hα_wt : hammingNorm α = #T := by
          simp only [hammingNorm, α]
          congr 1; ext i; simp
        have hα_notD : α ∉ S.euclideanDual := by
          intro hmem
          have hle := Set.hammingMinDist_le_hammingNorm S.euclideanDual.zero_mem hmem hα0
          have hdD_eq : dD = Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) := by
            dsimp [dD]; rw [codeDist_of_ne_bot hDne, ENat.toNat_natCast]
          omega
        rw [Submodule.mem_euclideanDual] at hα_notD
        push Not at hα_notD
        obtain ⟨y, hyS, hdot_ne⟩ := hα_notD
        let yb : BitString n := (bitStringEquivZMod2 n).symm y
        have hdot_y : bitStringEquivZMod2 n yb ⬝ᵥ α = 1 := by
          have hy1 : y ⬝ᵥ α = 1 := by
            have hz : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
            exact hz (y ⬝ᵥ α) hdot_ne
          simpa [yb] using hy1
        have hshift : ∑ x ∈ R, chi ℝ T x = - ∑ x ∈ R, chi ℝ T x := by
          have hbij : ∑ x ∈ R, chi ℝ T x = ∑ x ∈ R, chi ℝ T (fun i => x i ^^ yb i) := by
            refine Finset.sum_bij (fun x _ => fun i => x i ^^ yb i) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [R, mem_filter, mem_univ, true_and] at hx ⊢
              rw [bitStringEquivZMod2_add]
              exact S.add_mem hx (by simpa [yb] using hyS)
            · intro x₁ _ x₂ _ h
              funext i
              have := congrFun h i
              cases h1 : x₁ i <;> cases h2 : x₂ i <;> cases hyb : yb i <;> simp_all
            · intro x hx
              refine ⟨fun i => x i ^^ yb i, ?_, funext fun i => by
                dsimp only; cases x i <;> cases yb i <;> rfl⟩
              simp only [R, mem_filter, mem_univ, true_and] at hx ⊢
              rw [bitStringEquivZMod2_add]
              exact S.add_mem hx (by simpa [yb] using hyS)
            · intro x _
              have hinv : (fun i => (x i ^^ yb i) ^^ yb i) = x :=
                funext fun i => by cases x i <;> cases yb i <;> rfl
              congr 1
              exact hinv.symm
          conv_lhs => rw [hbij]
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [chi_eq_neg_one_dotProduct, chi_eq_neg_one_dotProduct,
            bitStringEquivZMod2_add, add_dotProduct]
          change (if bitStringEquivZMod2 n x ⬝ᵥ α + bitStringEquivZMod2 n yb ⬝ᵥ α = 0
              then (1 : ℝ) else -1) =
            -(if bitStringEquivZMod2 n x ⬝ᵥ α = 0 then (1 : ℝ) else -1)
          rw [hdot_y]
          have hz : ∀ u : ZMod 2,
              (if u + 1 = 0 then (1 : ℝ) else -1) = -(if u = 0 then (1 : ℝ) else -1) := by
            intro u
            have hu : u = 0 ∨ u = 1 := by
              have h : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
              exact h u
            rcases hu with rfl | rfl
            · simp
            · have heq : (1 : ZMod 2) + 1 = 0 := by decide
              have h10 : (1 : ZMod 2) ≠ 0 := by decide
              simp [heq, h10]
          exact hz (bitStringEquivZMod2 n x ⬝ᵥ α)
        linarith
      rw [hchi_R, hchi_all]; ring
  have hgt := dual_witness_lower_bound (d := dD - 1) hL1 hcorr hphd
  omega

/-- Affine shift invariance of `subcubeStiflingNumber` (`arxiv-v1.tex:702–710`). -/
theorem subcubeStiflingNumber_xorShift {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    subcubeStiflingNumber (fun x => f fun i => x i ^^ a i) = subcubeStiflingNumber f := by
  have hle : ∀ g : BooleanFunction n, ∀ b : BitString n,
      subcubeStiflingNumber g ≤ subcubeStiflingNumber (fun x => g fun i => x i ^^ b i) := by
    intro g b
    rcases Nat.eq_zero_or_pos (subcubeStiflingNumber g) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    refine le_subcubeStiflingNumber_of_isSubcubeStifled (subcubeStiflingNumber_le_card g) ?_
    intro S hS y₀
    have hg := isSubcubeStifled_of_pos_le_subcubeStiflingNumber hpos le_rfl
    obtain ⟨c, hc⟩ := hg S hS (fun i => y₀ i ^^ b i.1)
    refine ⟨fun j => c j ^^ b j.1, ?_⟩
    funext y
    rw [restrictOutside_apply]
    have hpatch : (fun i => patchString S y (fun j => c j ^^ b j.1) i ^^ b i) =
        patchString S (fun i => y i ^^ b i.1) c := by
      funext i
      by_cases hi : i ∈ S
      · simp [patchString_of_mem hi]
      · rw [patchString_of_notMem hi, patchString_of_notMem hi]
        cases c ⟨i, mem_compl.mpr hi⟩ <;> cases b i <;> decide
    have h1 := congrFun hc (fun i => y i ^^ b i.1)
    rw [restrictOutside_apply] at h1
    rw [hpatch, h1, pointIndicator_apply, pointIndicator_apply, decide_eq_decide]
    constructor
    · intro hEq; funext i
      have := congrFun hEq i
      cases h1 : y i <;> cases h2 : y₀ i <;> cases hb : b i.1 <;> simp_all
    · rintro rfl; rfl
  refine le_antisymm ?_ (hle f a)
  have hback : (fun x : BitString n => (fun z => f fun i => z i ^^ a i) fun i => x i ^^ a i) =
      f := by
    funext x; dsimp only; congr 1; funext i; cases x i <;> cases a i <;> rfl
  simpa [hback] using hle (fun x => f fun i => x i ^^ a i) a

/-- Affine shift invariance of `approxDegree` (`arxiv-v1.tex:712–718`). -/
theorem approxDegree_xorShift {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) (a : BitString n) :
    approxDegree ε (fun x => f fun i => x i ^^ a i) = approxDegree ε f := by
  have hle : ∀ g : BooleanFunction n, ∀ b : BitString n,
      approxDegree ε (fun x => g fun i => x i ^^ b i) ≤ approxDegree ε g := by
    intro g b
    obtain ⟨p, hp_low, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    let φ : BitString n → BitString n := fun x i => x i ^^ b i
    have hφ_low : ∀ i : Fin n,
        (fun x : BitString n => bitVal ℝ (φ x i)) ∈ lowDegree ℝ (Fin n) 1 := by
      intro i
      cases hbi : b i
      · have : (fun x : BitString n => bitVal ℝ (φ x i)) = fun x => bitVal ℝ (x i) := by
          funext x; simp [φ, hbi]
        rw [this]; exact bitVal_mem_lowDegree i
      · have : (fun x : BitString n => bitVal ℝ (φ x i)) = fun x => 1 - bitVal ℝ (x i) := by
          funext x; simp only [φ, hbi, Bool.xor_true]
          cases x i <;> simp [bitVal]
        rw [this]
        exact Submodule.sub_mem _ (one_mem_lowDegree 1) (bitVal_mem_lowDegree i)
    have hcomp_low :
        (fun x : BitString n => p (φ x)) ∈ lowDegree ℝ (Fin n) (approxDegree ε g) := by
      refine Submodule.span_induction
        (p := fun q _ => (fun x : BitString n => q (φ x)) ∈
          lowDegree ℝ (Fin n) (approxDegree ε g)) ?_ ?_ ?_ ?_ hp_low
      · rintro _ ⟨S, hS, rfl⟩
        have hmon : (fun x : BitString n => monomial ℝ S (φ x)) =
            ∏ i ∈ S, fun x : BitString n => bitVal ℝ (φ x i) := by
          funext x; simp [monomial, Finset.prod_apply]
        rw [hmon]
        exact lowDegree_mono (by simpa using hS) (prod_mem_lowDegree S fun i _ => hφ_low i)
      · exact Submodule.zero_mem _
      · intro _ _ _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c _ _ ha; exact Submodule.smul_mem _ c ha
    exact approxDegree_le_of_mem_lowDegree hcomp_low fun x => hp_approx (φ x)
  refine le_antisymm (hle f a) ?_
  have hback : (fun x : BitString n => (fun z => f fun i => z i ^^ a i) fun i => x i ^^ a i) =
      f := by
    funext x; dsimp only; congr 1; funext i; cases x i <;> cases a i <;> rfl
  simpa [hback] using hle (fun x => f fun i => x i ^^ a i) a

/-- **Corollary 5.8 (`cor:mu_lower_bounds_approx_deg`)**:
for every affine binary linear subspace `a + S` of `(Fin n → ZMod 2)`,
`μ(I_{a + S}) ≤ adeg_{1/3}(I_{a + S})`. -/
theorem subcubeStiflingNumber_le_approxDegree_affineCodeIndicator {n : ℕ}
    (a : Fin n → ZMod 2) (S : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    subcubeStiflingNumber (affineCodeIndicator a S) ≤
      approxDegree (1 / 3) (affineCodeIndicator a S) := by
  let ab : BitString n := (bitStringEquivZMod2 n).symm a
  have hshift : affineCodeIndicator a S = fun x => codeIndicator S (fun i => x i ^^ ab i) := by
    funext x
    rw [Bool.eq_iff_iff, affineCodeIndicator_eq_true_iff, codeIndicator_eq_true_iff]
    rw [bitStringEquivZMod2_add]
    have hab : bitStringEquivZMod2 n ab = a := (bitStringEquivZMod2 n).apply_symm_apply a
    have hneg : bitStringEquivZMod2 n x + a = bitStringEquivZMod2 n x - a := by
      funext i
      have hz : ∀ u v : ZMod 2, u + v = u - v := by decide
      exact hz _ _
    rw [hab, hneg]
  rw [hshift, subcubeStiflingNumber_xorShift, approxDegree_xorShift]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (subcubeStiflingNumber_le_card _).trans (Nat.zero_le _)
  by_cases htop : S = ⊤
  · subst htop
    have hmu := subcubeStiflingNumber_codeIndicator hn (⊤ : TauCeti.LinearCode (ZMod 2) (Fin n))
    have htop_ne : (⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)) ≠ ⊥ := by
      intro h0
      let v : Fin n → ZMod 2 := fun _ => 1
      have hv : v ∈ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)) := trivial
      rw [h0] at hv
      have := congrFun hv ⟨0, hn⟩; simp [v] at this
    have hd1 : Set.hammingMinDist ((⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
        Set (Fin n → ZMod 2)) = 1 := by
      apply le_antisymm
      · let e : Fin n → ZMod 2 := fun i => if i = ⟨0, hn⟩ then 1 else 0
        have he0 : e ≠ 0 := by
          intro h0; have := congrFun h0 ⟨0, hn⟩; simp [e] at this
        have hwt : hammingNorm e = 1 := by
          simp only [hammingNorm, e]
          have : (Finset.univ.filter fun i : Fin n =>
              (if i = ⟨0, hn⟩ then (1 : ZMod 2) else 0) ≠ 0) =
              {⟨0, hn⟩} := by ext i; simp
          rw [this, card_singleton]
        simpa [hwt] using Set.hammingMinDist_le_hammingNorm
          (⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)).zero_mem trivial he0
      · have hnt : ((⊤ : TauCeti.LinearCode (ZMod 2) (Fin n)) : Set (Fin n → ZMod 2)).Nontrivial :=
          by rw [← Set.hammingMinDist_pos_iff]; by_contra h0
             have hsub := Set.hammingMinDist_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
             obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp htop_ne
             exact hx0 (hsub hx (Submodule.zero_mem _))
        exact Set.hammingMinDist_pos_iff.mpr hnt
    rw [Submodule.euclideanDual_top_eq_bot, codeDist_bot, min_top_right,
      codeDist_of_ne_bot htop_ne, ENat.toNat_natCast, hd1] at hmu
    simp [hmu]
  · have hmu := subcubeStiflingNumber_codeIndicator hn S
    have hDne : S.euclideanDual ≠ ⊥ := by
      intro h0
      have := congrArg Submodule.euclideanDual h0
      rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] at this
      exact htop this
    have hle_min : (min (codeDist S) (codeDist S.euclideanDual)).toNat ≤
        (codeDist S.euclideanDual).toNat := by
      have h1 := min_le_right (codeDist S) (codeDist S.euclideanDual)
      rw [codeDist_of_ne_bot hDne] at h1 ⊢
      have := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
      simpa using this
    have hadeg := codeDist_dual_le_approxDegree_codeIndicator htop (ε := 1 / 3) (by norm_num)
    omega

/-- **Claim 5.9 (`claim:spectral_sensitivity_of_linear_code`)**:
if `S ≤ (Fin n → ZMod 2)` is a binary linear code with distance `d(S) ≥ 3`, then the spectral
sensitivity of its indicator function `f = I_S` equals `√n`. -/
theorem spectralSensitivity_codeIndicator_of_three_le_codeDist {n : ℕ}
    {S : TauCeti.LinearCode (ZMod 2) (Fin n)} (hdist : (3 : ℕ∞) ≤ codeDist S) :
    spectralSensitivity (codeIndicator S) = √(n : ℝ) := by
  let f := codeIndicator S
  have hdist_xy : ∀ x y : BitString n, f x = true → f y = true → x ≠ y →
      3 ≤ hammingDist x y := by
    intro x y hx hy hxy
    have hxS : bitStringEquivZMod2 n x ∈ S := codeIndicator_eq_true_iff.mp hx
    have hyS : bitStringEquivZMod2 n y ∈ S := codeIndicator_eq_true_iff.mp hy
    have hne : bitStringEquivZMod2 n x ≠ bitStringEquivZMod2 n y :=
      fun h => hxy ((bitStringEquivZMod2 n).injective h)
    have hSne : S ≠ ⊥ := fun h => hne (by
      have h1 : bitStringEquivZMod2 n x = 0 := by simpa [h] using hxS
      have h2 : bitStringEquivZMod2 n y = 0 := by simpa [h] using hyS
      rw [h1, h2])
    rw [codeDist_of_ne_bot hSne] at hdist
    have h3 : 3 ≤ Set.hammingMinDist (S : Set (Fin n → ZMod 2)) := Nat.cast_le.mp hdist
    rw [← hammingDist_bitStringEquivZMod2]
    exact h3.trans (Set.hammingMinDist_le hxS hyS hne)
  have hall_sens_true : ∀ x : BitString n, f x = true → ∀ i : Fin n,
      IsSensitiveCoord f x i := by
    intro x hx i heq
    have hy : f (Function.update x i (!x i)) = true := heq.trans hx
    have hne : x ≠ Function.update x i (!x i) := by
      intro h; have := congrFun h i; simp at this
    have h3 := hdist_xy x (Function.update x i (!x i)) hx hy hne
    have h1 : hammingDist x (Function.update x i (!x i)) = 1 := by
      simp only [hammingDist]
      have : (Finset.univ.filter fun j : Fin n => x j ≠ Function.update x i (!x i) j) = {i} := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [this, card_singleton]
    omega
  have hatmost_one_sens_false : ∀ x : BitString n, f x = false →
      #(sensitiveCoords f x) ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    have hiS : f (Function.update x i (!x i)) = true := by
      have hne : f (Function.update x i (!x i)) ≠ f x := (mem_filter.mp hi).2
      rw [hx] at hne; cases h : f (Function.update x i (!x i)) <;> simp_all
    have hjS : f (Function.update x j (!x j)) = true := by
      have hne : f (Function.update x j (!x j)) ≠ f x := (mem_filter.mp hj).2
      rw [hx] at hne; cases h : f (Function.update x j (!x j)) <;> simp_all
    have hne : Function.update x i (!x i) ≠ Function.update x j (!x j) := by
      intro hEq
      have := congrFun hEq i
      simp [hij] at this
    have h3 := hdist_xy _ _ hiS hjS hne
    have h2 : hammingDist (Function.update x i (!x i)) (Function.update x j (!x j)) ≤ 2 := by
      have hsub : (Finset.univ.filter fun k : Fin n =>
          Function.update x i (!x i) k ≠ Function.update x j (!x j) k) ⊆ {i, j} := by
        intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        simp only [mem_insert, mem_singleton]
        by_contra hnot
        push Not at hnot
        exact hk (by simp [hnot.1, hnot.2])
      exact (Finset.card_le_card hsub).trans (card_le_two)
    omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero]
    refine le_antisymm ?_ (spectralSensitivity_nonneg f)
    refine spectralSensitivity_le_of_forall_sum_le le_rfl fun u w _ _ _ _ => ?_
    simp [Finset.eq_empty_of_isEmpty]
  apply le_antisymm
  · -- Upper bound `λ(f) ≤ √n`
    refine spectralSensitivity_le_of_forall_sum_le (Real.sqrt_nonneg _) fun u w hu hw hu1 hw1 => ?_
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsplit : ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) =
        (∑ x ∈ Finset.univ.filter (fun x => f x = true),
          ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i))) +
        (∑ x ∈ Finset.univ.filter (fun x => f x = false),
          ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i))) := by
      have := sum_filter_add_sum_filter_not Finset.univ (fun x => f x = true)
        (fun x => ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)))
      rw [← this]
      congr 1
    rw [hsplit]
    -- Bound part 1 (`f x = true`, so neighbor `y` has `f y = false`)
    have hpart1 : ∑ x ∈ Finset.univ.filter (fun x => f x = true),
        ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) ≤
        (1 / 2) * √(n : ℝ) *
          ((∑ x ∈ Finset.univ.filter (fun x => f x = true), u x ^ 2) +
           (∑ y ∈ Finset.univ.filter (fun y => f y = false), w y ^ 2)) := by
      have hterm : ∀ x ∈ Finset.univ.filter (fun x => f x = true),
          ∀ i ∈ sensitiveCoords f x,
            u x * w (Function.update x i (!x i)) ≤
            (1 / (2 * √(n : ℝ))) * u x ^ 2 +
              (√(n : ℝ) / 2) * w (Function.update x i (!x i)) ^ 2 := by
        intro x _ i _
        have hsq : 0 ≤ (u x / √(n : ℝ) ^ (1 / 2 : ℝ) -
            √(n : ℝ) ^ (1 / 2 : ℝ) * w (Function.update x i (!x i))) ^ 2 := sq_nonneg _
        have hr_pos : 0 < √(n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hsn_pos _
        have hr_sq : (√(n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = √(n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hsn_pos.le]; norm_num
        have hexp : (u x / √(n : ℝ) ^ (1 / 2 : ℝ) -
              √(n : ℝ) ^ (1 / 2 : ℝ) * w (Function.update x i (!x i))) ^ 2 =
            u x ^ 2 / √(n : ℝ) + √(n : ℝ) * w (Function.update x i (!x i)) ^ 2 -
              2 * (u x * w (Function.update x i (!x i))) := by
          rw [sub_sq, div_pow, mul_pow, hr_sq]
          field_simp [hr_pos.ne']
          ring
        have hrew1 : (1 / (2 * √(n : ℝ))) * u x ^ 2 = (u x ^ 2 / √(n : ℝ)) / 2 := by ring
        linarith
      have hsum1 : ∑ x ∈ Finset.univ.filter (fun x => f x = true),
          ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) ≤
          (1 / (2 * √(n : ℝ))) *
            (∑ x ∈ Finset.univ.filter (fun x => f x = true), ∑ _i ∈ sensitiveCoords f x, u x ^ 2) +
          (√(n : ℝ) / 2) *
            (∑ x ∈ Finset.univ.filter (fun x => f x = true),
              ∑ i ∈ sensitiveCoords f x, w (Function.update x i (!x i)) ^ 2) := by
        calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = true),
                ∑ i ∈ sensitiveCoords f x,
                  ((1 / (2 * √(n : ℝ))) * u x ^ 2 +
                    (√(n : ℝ) / 2) * w (Function.update x i (!x i)) ^ 2) :=
              sum_le_sum fun x hx => sum_le_sum fun i hi => hterm x hx i hi
          _ = _ := by
              simp_rw [sum_add_distrib, ← mul_sum]
      have hA : ∑ x ∈ Finset.univ.filter (fun x => f x = true),
          ∑ _i ∈ sensitiveCoords f x, u x ^ 2 =
          (n : ℝ) * ∑ x ∈ Finset.univ.filter (fun x => f x = true), u x ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have hs : sensitiveCoords f x = Finset.univ := by
          ext i; simp [mem_sensitiveCoords, hall_sens_true x (mem_filter.mp hx).2 i]
        rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hB : ∑ x ∈ Finset.univ.filter (fun x => f x = true),
          ∑ i ∈ sensitiveCoords f x, w (Function.update x i (!x i)) ^ 2 ≤
          ∑ y ∈ Finset.univ.filter (fun y => f y = false), w y ^ 2 := by
        have hrew : ∑ x ∈ Finset.univ.filter (fun x => f x = true),
            ∑ i ∈ sensitiveCoords f x, w (Function.update x i (!x i)) ^ 2 =
            ∑ y, ∑ i ∈ sensitiveCoords f y,
              if f (Function.update y i (!y i)) = true then w y ^ 2 else 0 := by
          have h1 := sum_sum_sensitiveCoords_update f
            (fun i x => if f x = true then w (Function.update x i (!x i)) ^ 2 else 0)
          have hleft : ∑ x ∈ Finset.univ.filter (fun x => f x = true),
              ∑ i ∈ sensitiveCoords f x, w (Function.update x i (!x i)) ^ 2 =
              ∑ x, ∑ i ∈ sensitiveCoords f x,
                if f x = true then w (Function.update x i (!x i)) ^ 2 else 0 := by
            rw [sum_filter]
            refine sum_congr rfl fun x _ => by split_ifs <;> simp
          rw [hleft, ← h1]
          refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => by
            simp only [Function.update_self, Bool.not_not, Function.update_idem,
              Function.update_eq_self]
        rw [hrew, sum_filter]
        refine sum_le_sum fun y _ => ?_
        by_cases hy : f y = false
        · simp only [hy, ↓reduceIte]
          calc ∑ i ∈ sensitiveCoords f y,
                (if f (Function.update y i (!y i)) = true then w y ^ 2 else 0)
              ≤ ∑ _i ∈ sensitiveCoords f y, w y ^ 2 :=
                sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, sq_nonneg _]
            _ = (#(sensitiveCoords f y) : ℝ) * w y ^ 2 := by rw [sum_const, nsmul_eq_mul]
            _ ≤ 1 * w y ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hatmost_one_sens_false y hy)
                  (sq_nonneg _)
            _ = w y ^ 2 := one_mul _
        · have hy1 : f y = true := by cases h : f y <;> simp_all
          simp only [hy]
          have h0 : ∑ i ∈ sensitiveCoords f y,
              (if f (Function.update y i (!y i)) = true then w y ^ 2 else 0) = 0 := by
            refine sum_eq_zero fun i hi => ?_
            have hne : f (Function.update y i (!y i)) ≠ f y := (mem_filter.mp hi).2
            rw [hy1] at hne
            simp [hne]
          rw [h0]; simp
      rw [hA] at hsum1
      have hdiv : (1 / (2 * √(n : ℝ))) * (n : ℝ) = (1 / 2) * √(n : ℝ) := by
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        field_simp [hsn_pos.ne']
        linarith
      rw [← mul_assoc, hdiv] at hsum1
      nlinarith [hsum1, hB, hsn_pos]
    -- Bound part 2 (`f x = false`) symmetrically via `sum_sum_sensitiveCoords_update`
    have hpart2 : ∑ x ∈ Finset.univ.filter (fun x => f x = false),
        ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) ≤
        (1 / 2) * √(n : ℝ) *
          ((∑ x ∈ Finset.univ.filter (fun x => f x = false), u x ^ 2) +
           (∑ y ∈ Finset.univ.filter (fun y => f y = true), w y ^ 2)) := by
      have hswap : ∑ x ∈ Finset.univ.filter (fun x => f x = false),
          ∑ i ∈ sensitiveCoords f x, u x * w (Function.update x i (!x i)) =
          ∑ y ∈ Finset.univ.filter (fun y => f y = true),
            ∑ i ∈ sensitiveCoords f y, w y * u (Function.update y i (!y i)) := by
        have h1 := sum_sum_sensitiveCoords_update f
          (fun i y => if f y = true then w y * u (Function.update y i (!y i)) else 0)
        have hleft : ∑ y ∈ Finset.univ.filter (fun y => f y = true),
            ∑ i ∈ sensitiveCoords f y, w y * u (Function.update y i (!y i)) =
            ∑ y, ∑ i ∈ sensitiveCoords f y,
              if f y = true then w y * u (Function.update y i (!y i)) else 0 := by
          rw [sum_filter]; refine sum_congr rfl fun y _ => by split_ifs <;> simp
        rw [hleft, ← h1, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : f x = false
        · simp only [hx, ↓reduceIte]
          refine sum_congr rfl fun i hi => ?_
          have hne : f (Function.update x i (!x i)) ≠ f x := (mem_filter.mp hi).2
          have htrue : f (Function.update x i (!x i)) = true := by
            rw [hx] at hne; cases h : f (Function.update x i (!x i)) <;> simp_all
          simp only [htrue, ↓reduceIte, Function.update_self, Bool.not_not, Function.update_idem,
            Function.update_eq_self, mul_comm]
        · have hx1 : f x = true := by cases h : f x <;> simp_all
          simp only [hx]
          symm
          refine sum_eq_zero fun i hi => ?_
          have hne : f (Function.update x i (!x i)) ≠ f x := (mem_filter.mp hi).2
          rw [hx1] at hne
          simp [hne]
      rw [hswap]
      have hterm : ∀ y ∈ Finset.univ.filter (fun y => f y = true),
          ∀ i ∈ sensitiveCoords f y,
            w y * u (Function.update y i (!y i)) ≤
            (1 / (2 * √(n : ℝ))) * w y ^ 2 +
              (√(n : ℝ) / 2) * u (Function.update y i (!y i)) ^ 2 := by
        intro y _ i _
        have hsq : 0 ≤ (w y / √(n : ℝ) ^ (1 / 2 : ℝ) -
            √(n : ℝ) ^ (1 / 2 : ℝ) * u (Function.update y i (!y i))) ^ 2 := sq_nonneg _
        have hr_pos : 0 < √(n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hsn_pos _
        have hr_sq : (√(n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = √(n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hsn_pos.le]; norm_num
        have hexp : (w y / √(n : ℝ) ^ (1 / 2 : ℝ) -
              √(n : ℝ) ^ (1 / 2 : ℝ) * u (Function.update y i (!y i))) ^ 2 =
            w y ^ 2 / √(n : ℝ) + √(n : ℝ) * u (Function.update y i (!y i)) ^ 2 -
              2 * (w y * u (Function.update y i (!y i))) := by
          rw [sub_sq, div_pow, mul_pow, hr_sq]
          field_simp [hr_pos.ne']
          ring
        have hrew1 : (1 / (2 * √(n : ℝ))) * w y ^ 2 = (w y ^ 2 / √(n : ℝ)) / 2 := by ring
        linarith
      have hsum1 : ∑ y ∈ Finset.univ.filter (fun y => f y = true),
          ∑ i ∈ sensitiveCoords f y, w y * u (Function.update y i (!y i)) ≤
          (1 / (2 * √(n : ℝ))) *
            (∑ y ∈ Finset.univ.filter (fun y => f y = true), ∑ _i ∈ sensitiveCoords f y, w y ^ 2) +
          (√(n : ℝ) / 2) *
            (∑ y ∈ Finset.univ.filter (fun y => f y = true),
              ∑ i ∈ sensitiveCoords f y, u (Function.update y i (!y i)) ^ 2) := by
        calc _ ≤ ∑ y ∈ Finset.univ.filter (fun y => f y = true),
                ∑ i ∈ sensitiveCoords f y,
                  ((1 / (2 * √(n : ℝ))) * w y ^ 2 +
                    (√(n : ℝ) / 2) * u (Function.update y i (!y i)) ^ 2) :=
              sum_le_sum fun y hy => sum_le_sum fun i hi => hterm y hy i hi
          _ = _ := by simp_rw [sum_add_distrib, ← mul_sum]
      have hA : ∑ y ∈ Finset.univ.filter (fun y => f y = true),
          ∑ _i ∈ sensitiveCoords f y, w y ^ 2 =
          (n : ℝ) * ∑ y ∈ Finset.univ.filter (fun y => f y = true), w y ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun y hy => ?_
        have hs : sensitiveCoords f y = Finset.univ := by
          ext i; simp [mem_sensitiveCoords, hall_sens_true y (mem_filter.mp hy).2 i]
        rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hB : ∑ y ∈ Finset.univ.filter (fun y => f y = true),
          ∑ i ∈ sensitiveCoords f y, u (Function.update y i (!y i)) ^ 2 ≤
          ∑ x ∈ Finset.univ.filter (fun x => f x = false), u x ^ 2 := by
        have hrew : ∑ y ∈ Finset.univ.filter (fun y => f y = true),
            ∑ i ∈ sensitiveCoords f y, u (Function.update y i (!y i)) ^ 2 =
            ∑ x, ∑ i ∈ sensitiveCoords f x,
              if f (Function.update x i (!x i)) = true then u x ^ 2 else 0 := by
          have h1 := sum_sum_sensitiveCoords_update f
            (fun i y => if f y = true then u (Function.update y i (!y i)) ^ 2 else 0)
          have hleft : ∑ y ∈ Finset.univ.filter (fun y => f y = true),
              ∑ i ∈ sensitiveCoords f y, u (Function.update y i (!y i)) ^ 2 =
              ∑ y, ∑ i ∈ sensitiveCoords f y,
                if f y = true then u (Function.update y i (!y i)) ^ 2 else 0 := by
            rw [sum_filter]; refine sum_congr rfl fun y _ => by split_ifs <;> simp
          rw [hleft, ← h1]
          refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => by
            simp only [Function.update_self, Bool.not_not, Function.update_idem,
              Function.update_eq_self]
        rw [hrew, sum_filter]
        refine sum_le_sum fun x _ => ?_
        by_cases hx : f x = false
        · simp only [hx, ↓reduceIte]
          calc ∑ i ∈ sensitiveCoords f x,
                (if f (Function.update x i (!x i)) = true then u x ^ 2 else 0)
              ≤ ∑ _i ∈ sensitiveCoords f x, u x ^ 2 :=
                sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, sq_nonneg _]
            _ = (#(sensitiveCoords f x) : ℝ) * u x ^ 2 := by rw [sum_const, nsmul_eq_mul]
            _ ≤ 1 * u x ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hatmost_one_sens_false x hx)
                  (sq_nonneg _)
            _ = u x ^ 2 := one_mul _
        · have hx1 : f x = true := by cases h : f x <;> simp_all
          simp only [hx]
          have h0 : ∑ i ∈ sensitiveCoords f x,
              (if f (Function.update x i (!x i)) = true then u x ^ 2 else 0) = 0 := by
            refine sum_eq_zero fun i hi => ?_
            have hne : f (Function.update x i (!x i)) ≠ f x := (mem_filter.mp hi).2
            rw [hx1] at hne; simp [hne]
          rw [h0]; simp
      rw [hA] at hsum1
      have hdiv : (1 / (2 * √(n : ℝ))) * (n : ℝ) = (1 / 2) * √(n : ℝ) := by
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        field_simp [hsn_pos.ne']
        linarith
      rw [← mul_assoc, hdiv] at hsum1
      nlinarith [hsum1, hB, hsn_pos]
    have hu_split : (∑ x ∈ Finset.univ.filter (fun x => f x = true), u x ^ 2) +
        (∑ x ∈ Finset.univ.filter (fun x => f x = false), u x ^ 2) = 1 := by
      have := sum_filter_add_sum_filter_not Finset.univ (fun x => f x = true) (fun x => u x ^ 2)
      rw [hu1] at this
      rw [← this]; congr 1
    have hw_split : (∑ y ∈ Finset.univ.filter (fun y => f y = true), w y ^ 2) +
        (∑ y ∈ Finset.univ.filter (fun y => f y = false), w y ^ 2) = 1 := by
      have := sum_filter_add_sum_filter_not Finset.univ (fun y => f y = true) (fun y => w y ^ 2)
      rw [hw1] at this
      rw [← this]; congr 1
    nlinarith [hpart1, hpart2, hu_split, hw_split, hsn_pos]
  · -- Lower bound `√n ≤ λ(f)` via star eigenvector `v = e_{0^n} + ∑_j e_{e_j} / √n`
    let z0 : BitString n := fun _ => false
    let v : BitString n → ℝ := fun x =>
      if x = z0 then 1 else if weight x = 1 then 1 / √(n : ℝ) else 0
    have hv_nn : 0 ≤ v := fun x => by dsimp [v]; split_ifs <;> positivity
    have hv_ne : v ≠ 0 := by
      intro h0; have := congrFun h0 z0; simp [v] at this
    have hz0_true : f z0 = true := by
      have : bitStringEquivZMod2 n z0 = 0 := funext fun i => by simp [z0, bitStringEquivZMod2_apply]
      rw [show f z0 = codeIndicator S z0 from rfl, codeIndicator_eq_true_iff, this]
      exact S.zero_mem
    refine le_spectralSensitivity_of_le_sum hv_nn hv_ne fun x => ?_
    by_cases hx0 : x = z0
    · subst hx0
      simp only [v, ↓reduceIte, mul_one]
      have hsens : sensitiveCoords f z0 = Finset.univ := by
        ext i; simp [mem_sensitiveCoords, hall_sens_true z0 hz0_true i]
      rw [hsens]
      have hterm : ∀ i : Fin n, v (Function.update z0 i (!z0 i)) = 1 / √(n : ℝ) := by
        intro i
        have hne : Function.update z0 i (!z0 i) ≠ z0 := by
          intro h; have := congrFun h i; simp [z0] at this
        have hwt : weight (Function.update z0 i (!z0 i)) = 1 := by
          simp only [weight]
          have : (Finset.univ.filter fun j : Fin n => Function.update z0 i (!z0 i) j = true) =
              {i} := by
            ext j; by_cases hji : j = i <;> simp [hji, z0]
          rw [this, card_singleton]
        simp [v, hne, hwt]
      rw [sum_congr rfl fun i _ => hterm i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      field_simp [hpos.ne']
      linarith
    · by_cases hwt1 : weight x = 1
      · simp only [v, hx0, hwt1, ↓reduceIte]
        have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        rw [mul_one_div_cancel hpos.ne']
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hwt1
        have hxi : x i = true := by
          have : i ∈ Finset.univ.filter fun j : Fin n => x j = true := by rw [hi]; simp
          exact (mem_filter.mp this).2
        have hup : Function.update x i (!x i) = z0 := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi, z0]
          · simp only [Function.update_of_ne hji, z0]
            by_contra htrue
            have hxj : x j = true := by cases h : x j <;> simp_all
            have : j ∈ Finset.univ.filter fun k : Fin n => x k = true :=
              mem_filter.mpr ⟨mem_univ j, hxj⟩
            rw [hi, mem_singleton] at this
            exact hji this
        have hi_sens : i ∈ sensitiveCoords f x := by
          have hup' : Function.update z0 i (!z0 i) = x := by
            rw [← hup, Function.update_self, Bool.not_not, Function.update_idem,
              Function.update_eq_self]
          refine mem_filter.mpr ⟨mem_univ i, ?_⟩
          rw [← hup']
          exact isSensitiveCoord_update_not_iff.mpr (hall_sens_true z0 hz0_true i)
        calc (1 : ℝ) = v (Function.update x i (!x i)) := by rw [hup]; simp [v]
          _ ≤ ∑ j ∈ sensitiveCoords f x, v (Function.update x j (!x j)) :=
              single_le_sum (f := fun j => v (Function.update x j (!x j)))
                (fun j _ => hv_nn _) hi_sens
      · simp only [v, hx0, hwt1, ↓reduceIte, mul_zero]
        exact sum_nonneg fun j _ => hv_nn _

/-- **Corollary 5.10 (`cor:mutightness`)**:
there exist linear-code indicator functions `f = I_S : {0,1}^n → {0,1}` with `μ(f) = Ω(n)` while
`s(f) = O(μ(f))`, `deg(f) = O(μ(f))`, and `λ(f) = O(√(μ(f)))`. -/
theorem exists_linearCode_tight_measures :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ S : TauCeti.LinearCode (ZMod 2) (Fin n),
        let f := codeIndicator S
        (n : ℝ) / 11 ≤ (subcubeStiflingNumber f : ℝ) ∧
        sensitivity f ≤ 11 * subcubeStiflingNumber f ∧
        degree f ≤ 11 * subcubeStiflingNumber f ∧
        spectralSensitivity f ≤ √(11 * (subcubeStiflingNumber f : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := exists_linearCode_linear_dist_and_dualDist (δ := 1 / 10)
    (by norm_num) (by norm_num)
  refine ⟨max N₀ 200, fun n hn => ?_⟩
  have hn200 : 200 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨S, _, hSne, hDne, h1, h2⟩ := hN₀ n ((le_max_left _ _).trans hn)
  refine ⟨S, ?_⟩
  dsimp only
  have hmu := subcubeStiflingNumber_codeIndicator_add_one (by omega : 1 ≤ n) S
  rw [codeDist_of_ne_bot hSne] at hmu h1
  rw [codeDist_of_ne_bot hDne] at hmu h2
  simp only [ENat.toNat_natCast] at h1 h2
  have hnat : subcubeStiflingNumber (codeIndicator S) + 1 =
      min (Set.hammingMinDist (S : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2))) := by
    rcases le_total (Set.hammingMinDist (S : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2))) with hle | hle
    · rw [min_eq_left hle]
      rw [min_eq_left (Nat.cast_le.mpr hle)] at hmu
      have h' : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℕ∞) =
          ((Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hmu
      exact_mod_cast h'
    · rw [min_eq_right hle]
      rw [min_eq_right (Nat.cast_le.mpr hle)] at hmu
      have h' : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℕ∞) =
          ((Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hmu
      exact_mod_cast h'
  have hmu_lb : (n : ℝ) / 11 ≤ (subcubeStiflingNumber (codeIndicator S) : ℝ) := by
    have hminR : (1 / 10 : ℝ) * (n : ℝ) ≤ (subcubeStiflingNumber (codeIndicator S) : ℝ) + 1 := by
      have : (subcubeStiflingNumber (codeIndicator S) : ℝ) + 1 =
          min (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℝ)
            (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2)) : ℝ) := by
        have : ((subcubeStiflingNumber (codeIndicator S) + 1 : ℕ) : ℝ) =
            ((min (Set.hammingMinDist (S : Set (Fin n → ZMod 2)))
              (Set.hammingMinDist (S.euclideanDual : Set (Fin n → ZMod 2))) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_min] using this
      rw [this]; exact le_min h1 h2
    have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
    linarith
  have hn_le : n ≤ 11 * subcubeStiflingNumber (codeIndicator S) := by
    have : (n : ℝ) ≤ 11 * (subcubeStiflingNumber (codeIndicator S) : ℝ) := by linarith
    exact_mod_cast this
  have hdist3 : (3 : ℕ∞) ≤ codeDist S := by
    rw [codeDist_of_ne_bot hSne]
    have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
    have h3 : (3 : ℝ) ≤ (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℝ) := by linarith
    exact Nat.cast_le.mpr (by exact_mod_cast h3)
  refine ⟨hmu_lb, ?_, ?_, ?_⟩
  · exact (sensitivity_le_card (codeIndicator S)).trans (by simpa using hn_le)
  · exact (degree_le_card (codeIndicator S)).trans (by simpa using hn_le)
  · rw [spectralSensitivity_codeIndicator_of_three_le_codeDist hdist3]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn_le)

end Papers.arxiv_2607_04850

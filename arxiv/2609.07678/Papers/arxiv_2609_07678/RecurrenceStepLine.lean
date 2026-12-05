module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.MixedOrthogonality
public import Papers.arxiv_2609_07678.BidiagonalFactorization

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Multi-Index Chains and General Mixed Multiple Orthogonality Recurrences

Formalization under standard Lean axioms of Section 2 (lines 411–707) of Branquinho, Díaz,
Foulquié-Moreno, and Mañas, *"Piñeiro mixed orthogonal polynomials and bidiagonal
factorization"* (`arXiv:2609.07678`). The step-line specialization, banded recurrence operator, and
Gauss–Borel bridge (Section 3 opening and rank-one AT bridge to Subsections 3.1–3.4) live in
`Papers.arxiv-2609.07678.StepLineOperator`.

## Main declarations

* `chainStepVec`, `multiIndexModulus_chainStepVec`, `chainStepVec_succ`, `chainStepVec_mono`,
  `sub_chainStepVec_eq_add_stdMultiIndex`: permutation-guided multi-index chains and modulus/shift
  identities.
* `existsUnique_typeIIRecurrence`, `typeIIRecurrence_coeff_formulas`,
  `existsUnique_typeIRecurrence`, `typeIRecurrence_coeff_formulas`, `typeIRecurrence_coeff_duality`:
  existence, uniqueness, explicit biorthogonal integral-quotient formulas, and Type-I/Type-II
  coefficient duality for the general `(p + q + 1)`-term mixed recurrence relations.
* `polyCoeffInt`, `recurrence_forward_eq_sum_moments`, `recurrence_diag_eq_sum_moments_typeII`,
  `recurrence_diag_eq_sum_moments_typeI`, `recurrence_backward_eq_sum_moments`: integer-indexed
  boundary coefficient guard and polynomial-coefficient / moment-sum rewrites.

## Source correspondence

* Section 2 (lines 411–707, Proposition 2.1, `\label{MixedRII}`, `\label{MixedRI}`,
  `\label{eq:anversusbn}`, `\label{MixedRecurrence}`, `\label{ReMixedRecurrencej}`,
  `\label{ReMixedRecurrence0}`, `\label{ReMixedRecurrencei}`): all declarations in this module.

-/

@[expose] public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Matrix

/-! ### 1. Multi-Index Chains and Shifted Multi-Indices -/

section MultiIndexChains

/-- Permutation-guided multi-index chain `chainStepVec π k : Fin d → ℕ`, equal for `0 < d` and
`k = r * d + i` (`i < d`) to `r • 1 + ∑_{l < i} e_{π(l)}`. -/
def chainStepVec {d : ℕ} (π : Equiv.Perm (Fin d)) (k : ℕ) : Fin d → ℕ :=
  fun a ↦ if d = 0 then 0 else k / d + if (π.symm a).1 < k % d then 1 else 0

theorem chainStepVec_def {d : ℕ} (π : Equiv.Perm (Fin d)) (k : ℕ) :
    chainStepVec π k =
      fun a ↦ if d = 0 then 0 else k / d + if (π.symm a).1 < k % d then 1 else 0 := rfl

@[simp, grind =] theorem chainStepVec_zero {d : ℕ} (π : Equiv.Perm (Fin d)) :
    chainStepVec π 0 = 0 := by ext a; simp [chainStepVec]

theorem chainStepVec_apply_of_pos {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) (k : ℕ)
    (a : Fin d) :
    chainStepVec π k a = k / d + if (π.symm a).1 < k % d then 1 else 0 := by
  simp [chainStepVec, hd.ne']

/-- Decomposition `chainStepVec π (r * d + i) = (fun _ ↦ r) + ∑ l : Fin i, e_{π(l)}` for `0 < d`
and `i < d`. -/
theorem chainStepVec_mul_add {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) (r : ℕ) {i : ℕ}
    (hi : i < d) :
    chainStepVec π (r * d + i) =
      (fun _ : Fin d ↦ r) + ∑ l : Fin i, stdMultiIndex d (π ⟨l.1, lt_trans l.2 hi⟩) := by
  ext a
  have hdiv : (r * d + i) / d = r := by
    rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hi, add_zero]
  have hmod : (r * d + i) % d = i := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  rw [chainStepVec_apply_of_pos hd, hdiv, hmod, Pi.add_apply, Finset.sum_apply]; congr 1
  by_cases hlt : (π.symm a).1 < i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.sum_eq_single ⟨(π.symm a).1, hlt⟩]
    · have hπ : π ⟨(π.symm a).1, lt_trans hlt hi⟩ = a := by simp
      simp [hπ]
    · intro l _ hl; refine stdMultiIndex_apply_of_ne fun heq ↦ hl (Fin.ext ?_)
      have hsym := congrArg (fun x : Fin d ↦ x.1) (congrArg π.symm heq)
      rw [π.symm_apply_apply] at hsym; exact hsym.symm
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, eq_comm]
    refine Finset.sum_eq_zero fun l _ ↦ stdMultiIndex_apply_of_ne fun heq ↦ hlt ?_
    have hsym := congrArg (fun x : Fin d ↦ x.1) (congrArg π.symm heq)
    rw [hsym, π.symm_apply_apply]; exact l.2

/-- Full-period evaluation `chainStepVec π (r * d) = fun _ ↦ r` for `0 < d`. -/
theorem chainStepVec_mul_self {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) (r : ℕ) :
    chainStepVec π (r * d) = fun _ : Fin d ↦ r := by simpa using chainStepVec_mul_add hd π r hd

/-- Single-period evaluation `chainStepVec π d = fun _ ↦ 1` for `0 < d`. -/
theorem chainStepVec_self {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) :
    chainStepVec π d = fun _ : Fin d ↦ 1 := by simpa using chainStepVec_mul_self hd π 1

/-- Single-step recurrence `chainStepVec π (k + 1) = chainStepVec π k + e_{π(k mod d)}`
(`0 < d`). -/
theorem chainStepVec_succ {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) (k : ℕ) :
    chainStepVec π (k + 1) =
      chainStepVec π k + stdMultiIndex d (π ⟨k % d, Nat.mod_lt k hd⟩) := by
  ext a
  rw [Pi.add_apply, chainStepVec_apply_of_pos hd, chainStepVec_apply_of_pos hd]
  let idx : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
  have hidx : π ⟨k % d, Nat.mod_lt k hd⟩ = π idx := rfl
  rw [hidx]
  have ha_iff : a = π idx ↔ (π.symm a).1 = k % d :=
    ⟨fun ha ↦ by rw [ha, π.symm_apply_apply],
     fun hval ↦ by have hf : π.symm a = idx := Fin.ext hval; rw [← hf, π.apply_symm_apply]⟩
  by_cases hwrap : k % d + 1 = d
  · have hk_eq : k = (k / d) * d + k % d := by rw [mul_comm]; exact (Nat.div_add_mod k d).symm
    have hk1 : k + 1 = (k / d + 1) * d := by
      calc k + 1 = (k / d) * d + (k % d + 1) := by omega
        _ = (k / d) * d + d := by rw [hwrap]
        _ = (k / d + 1) * d := by ring
    rw [show (k + 1) / d = k / d + 1 by rw [hk1, Nat.mul_div_left _ hd],
        show (k + 1) % d = 0 by rw [hk1, Nat.mul_mod_left]]
    by_cases ha : a = π idx
    · rw [ha_iff.mp ha]; subst ha; simp
    · have hlt : (π.symm a).1 < k % d := by
        have := (π.symm a).2; have := mt ha_iff.mpr ha; omega
      rw [stdMultiIndex_apply_of_ne ha]; simp [hlt]
  · have hnowrap : k % d + 1 < d := by have := Nat.mod_lt k hd; omega
    have hk_eq : k = (k / d) * d + k % d := by rw [mul_comm]; exact (Nat.div_add_mod k d).symm
    have hk1 : k + 1 = (k / d) * d + (k % d + 1) := by omega
    rw [show (k + 1) / d = k / d by
          rw [hk1, mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hnowrap, add_zero],
        show (k + 1) % d = k % d + 1 by
          rw [hk1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt hnowrap]]
    by_cases ha : a = π idx
    · rw [ha_iff.mp ha]; subst ha; simp
    · have hiff : (π.symm a).1 < k % d + 1 ↔ (π.symm a).1 < k % d := by
        have := mt ha_iff.mpr ha; omega
      rw [stdMultiIndex_apply_of_ne ha]; simp [hiff]

/-- First-step evaluation `chainStepVec π 1 = stdMultiIndex d (π ⟨0, hd⟩)` for `0 < d`. -/
theorem chainStepVec_one {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) :
    chainStepVec π 1 = stdMultiIndex d (π ⟨0, hd⟩) := by simpa using chainStepVec_succ hd π 0

/-- Modulus identity `|chainStepVec π k| = k` for `0 < d`. -/
theorem multiIndexModulus_chainStepVec {d : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin d)) (k : ℕ) :
    multiIndexModulus (chainStepVec π k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [chainStepVec_succ hd, multiIndexModulus_add, ih, multiIndexModulus_stdMultiIndex]

/-- Componentwise monotonicity of `chainStepVec π k` in `k`. -/
theorem chainStepVec_mono {d : ℕ} (π : Equiv.Perm (Fin d)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    chainStepVec π k₁ ≤ chainStepVec π k₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro a; exact Fin.elim0 a
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction c with
    | zero => exact le_rfl
    | succ c ih =>
      intro a; rw [Nat.add_succ, congrFun (chainStepVec_succ hd π (k₁ + c)) a]
      exact (ih a).trans (Nat.le_add_right _ _)

/-- For `k ≤ d`, every entry of `chainStepVec π k` is at most `1`. -/
theorem chainStepVec_le_one_of_le {d : ℕ} (π : Equiv.Perm (Fin d)) {k : ℕ} (hk : k ≤ d)
    (a : Fin d) : chainStepVec π k a ≤ 1 :=
  (chainStepVec_mono π hk a).trans (by rw [chainStepVec_self a.pos])

theorem multiIndexModulus_add_chainStepVec {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (k : ℕ) :
    multiIndexModulus (n + chainStepVec π k) = multiIndexModulus n + k := by
  rw [multiIndexModulus_add, multiIndexModulus_chainStepVec hd]

theorem sub_chainStepVec_add_cancel {d : ℕ} {n : Fin d → ℕ} {π : Equiv.Perm (Fin d)} {k : ℕ}
    (hle : chainStepVec π k ≤ n) : n - chainStepVec π k + chainStepVec π k = n :=
  funext fun a ↦ Nat.sub_add_cancel (hle a)

theorem multiIndexModulus_sub_chainStepVec {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    {π : Equiv.Perm (Fin d)} {k : ℕ} (hle : chainStepVec π k ≤ n) :
    multiIndexModulus (n - chainStepVec π k) = multiIndexModulus n - k ∧
      k ≤ multiIndexModulus n := by
  have hadd := congrArg multiIndexModulus (sub_chainStepVec_add_cancel hle)
  rw [multiIndexModulus_add, multiIndexModulus_chainStepVec hd] at hadd; exact ⟨by omega, by omega⟩

theorem sub_chainStepVec_anti {d : ℕ} (n : Fin d → ℕ) (π : Equiv.Perm (Fin d)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : n - chainStepVec π k₂ ≤ n - chainStepVec π k₁ := fun a ↦
  Nat.sub_le_sub_left (chainStepVec_mono π hk a) (n a)

theorem sub_chainStepVec_eq_add_stdMultiIndex {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    {π : Equiv.Perm (Fin d)} {k : ℕ} (hle : chainStepVec π (k + 1) ≤ n) :
    n - chainStepVec π k =
      (n - chainStepVec π (k + 1)) + stdMultiIndex d (π ⟨k % d, Nat.mod_lt k hd⟩) := by
  ext a; have hsucc := congrFun (chainStepVec_succ hd π k) a; have ha := hle a
  simp only [Pi.sub_apply, Pi.add_apply] at hsucc ha ⊢; omega

end MultiIndexChains

/-! ### 2. General `(p + q + 1)`-Term Mixed Recurrences and Moment-Sum Rewrites -/

section GeneralMixedRecurrences

private theorem typeILinearForm_X_mul {p : ℕ} (u : Fin p → ℝ → ℝ) (A : Fin p → ℝ[X]) (x : ℝ) :
    typeILinearForm u (fun i ↦ Polynomial.X * A i) x = x * typeILinearForm u A x := by
  simp only [typeILinearForm_def, Polynomial.eval_mul, Polynomial.eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem typeIILinearForm_sum {q : ℕ} {ι : Type*} (v : Fin q → ℝ → ℝ) (s : Finset ι)
    (c : ι → ℝ) (B : ι → Fin q → ℝ[X]) (x : ℝ) :
    typeIILinearForm v (∑ a ∈ s, c a • B a) x = ∑ a ∈ s, c a * typeIILinearForm v (B a) x := by
  simp only [typeIILinearForm_def, Finset.sum_apply, Pi.smul_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem typeIILinearForm_X_mul {q : ℕ} (v : Fin q → ℝ → ℝ) (B : Fin q → ℝ[X]) (x : ℝ) :
    typeIILinearForm v (fun r ↦ Polynomial.X * B r) x = x * typeIILinearForm v B x := by
  simp only [typeIILinearForm_def, Polynomial.eval_mul, Polynomial.eval_X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem finrank_rankOneTypeIISubmodule_of_le {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    {n' : Fin p → ℕ} {m' : Fin q → ℕ} (hle : multiIndexModulus n' ≤ multiIndexModulus m') :
    Module.finrank ℝ (rankOneTypeIISubmodule W n' m') =
      multiIndexModulus m' - multiIndexModulus n' := by
  let M := mixedMomentMatrix W n' m'
  let f : (Fin (multiIndexModulus m') → ℝ) →ₗ[ℝ] (Fin (multiIndexModulus n') → ℝ) :=
    Matrix.mulVecLin Mᵀ
  have hf_surj : Function.Surjective f := by
    let g : (Fin (multiIndexModulus n') → ℝ) →ₗ[ℝ] (Fin (multiIndexModulus n') → ℝ) :=
      f.comp (Matrix.mulVecLin M)
    have hg_inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro d hd; rw [LinearMap.mem_ker] at hd; change Mᵀ *ᵥ (M *ᵥ d) = 0 at hd
      have hdot : dotProduct (M *ᵥ d) (M *ᵥ d) = 0 := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hd,
          dotProduct_zero]
      have hMd : M *ᵥ d = 0 := by
        ext a; have hall := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg _).mp hdot
        exact mul_self_eq_zero.mp (hall a (Finset.mem_univ a))
      exact mixedMomentMatrix_eq_zero_of_mulVec_eq_zero hAT hle hMd
    intro y; obtain ⟨d, hd⟩ := LinearMap.surjective_of_injective hg_inj y; exact ⟨M *ᵥ d, hd⟩
  let L : mixedDegreeSubmodule ℝ m' →ₗ[ℝ] (Fin (multiIndexModulus n') → ℝ) :=
    f.comp (mixedDegreeEquiv ℝ m').toLinearMap
  have hL_surj : Function.Surjective L := hf_surj.comp (mixedDegreeEquiv ℝ m').surjective
  have hrange : Module.finrank ℝ (LinearMap.range L) = multiIndexModulus n' := by
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fin_fun]
  have hnull := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_mixedDegreeSubmodule] at hnull
  have hiso : Nonempty (rankOneTypeIISubmodule W n' m' ≃ₗ[ℝ] LinearMap.ker L) := by
    refine ⟨{ toFun := fun B ↦ ⟨⟨B.1, mem_mixedDegreeSubmodule.mpr B.2.1⟩, ?_⟩
              invFun := fun B ↦ ⟨B.1.1, ?_⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }⟩
    · rw [LinearMap.mem_ker]; change Mᵀ *ᵥ mixedDegreeEquiv ℝ m' ⟨B.1, _⟩ = 0
      rw [Matrix.mulVec_transpose]
      exact (isRankOneTypeII_iff_vecMul_eq_zero W n' m' ⟨B.1, _⟩).mp B.2
    · have hker : Mᵀ *ᵥ mixedDegreeEquiv ℝ m' B.1 = 0 := LinearMap.mem_ker.mp B.2
      rw [Matrix.mulVec_transpose] at hker
      exact (isRankOneTypeII_iff_vecMul_eq_zero W n' m' B.1).mpr hker
  rw [(Classical.choice hiso).finrank_eq]; omega

private theorem x_mul_mem_rankOneTypeIISubmodule {p q : ℕ} (W : RankOneWeightSystem p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} {B : Fin q → ℝ[X]} (hB : IsRankOneTypeII W n m B) :
    (fun j : Fin q ↦ Polynomial.X * B j) ∈
      rankOneTypeIISubmodule W (fun i ↦ n i - 1) (fun j ↦ m j + 1) := by
  refine ⟨fun j ↦ ?_, fun i k hk ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]; dsimp only
    by_cases hBj : B j = 0
    · simp [hBj]
    · have hlt : (B j).degree < (m j : WithBot ℕ) := Polynomial.mem_degreeLT.mp (hB.1 j)
      rw [mul_comm, Polynomial.degree_mul_X, Nat.cast_add, Nat.cast_one]
      exact WithBot.add_lt_add_right (by simp) hlt
  · dsimp only at hk
    have heq : (fun x : ℝ ↦ x ^ k * typeIILinearForm W.v (fun j ↦ Polynomial.X * B j) x * W.u i x) =
        fun x : ℝ ↦ x ^ (k + 1) * typeIILinearForm W.v B x * W.u i x := by
      ext x; rw [typeIILinearForm_X_mul, pow_succ]; ring
    rw [heq]; exact hB.2 i (k + 1) (by omega)

private theorem eq_zero_of_typeIILinearForm_eq_zero {p q : ℕ}
    {W : RankOneWeightSystem p q} {S : Set ℝ} (hAT : AdmissibleATMeasure W S)
    {m' : Fin q → ℕ} {D : Fin q → ℝ[X]} (hdeg : HasMixedDegreeBound m' D)
    (hform : ∀ x : ℝ, typeIILinearForm W.v D x = 0) : D = 0 := by
  by_contra hne
  obtain ⟨x, _, hx⟩ := exists_typeILinearForm_ne_zero_on hAT.at_v hAT.infinite_S hdeg hne
  exact hx (hform x)

private theorem typeIIRecurrence_core {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hn_pos : ∀ i : Fin p, 0 < n i) (hm_bwd : chainStepVec π_ft (p + 1) ≤ m)
    {B_fwd : Fin q → Fin q → ℝ[X]} {B_cur : Fin q → ℝ[X]} {B_bwd : Fin p → Fin q → ℝ[X]}
    (hB_fwd : ∀ j : Fin q, IsRankOneTypeII W (n + chainStepVec π_fs (j.1 + 1))
      (m + chainStepVec π_t (j.1 + 1)) (B_fwd j)) (hB_fwd_ne : ∀ j, B_fwd j ≠ 0)
    (hB_cur : IsRankOneTypeII W n m B_cur) (hB_cur_ne : B_cur ≠ 0)
    (hB_bwd : ∀ i : Fin p, IsRankOneTypeII W (n - chainStepVec π_s (i.1 + 1))
      (m - chainStepVec π_ft (i.1 + 1)) (B_bwd i)) (hB_bwd_ne : ∀ i, B_bwd i ≠ 0)
    {A_fwd : Fin q → Fin p → ℝ[X]} {A_diag : Fin p → ℝ[X]} {A_bwd : Fin p → Fin p → ℝ[X]}
    (hA_fwd : ∀ j : Fin q, IsRankOneTypeI W (n + chainStepVec π_fs (j.1 + 2))
      (m + chainStepVec π_t j.1) (A_fwd j)) (hA_fwd_ne : ∀ j, A_fwd j ≠ 0)
    (hA_diag : IsRankOneTypeI W (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1) A_diag)
    (hA_diag_ne : A_diag ≠ 0)
    (hA_bwd : ∀ i : Fin p, IsRankOneTypeI W (n - chainStepVec π_s i.1)
      (m - chainStepVec π_ft (i.1 + 2)) (A_bwd i)) (hA_bwd_ne : ∀ i, A_bwd i ≠ 0) :
    let b_pos : Fin q → ℝ := fun j ↦
      (∫ x in W.Δ, x * typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v (B_fwd j) x ∂W.w)
    let b_zero : ℝ :=
      (∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w)
    let b_neg : Fin p → ℝ := fun i ↦
      (∫ x in W.Δ, x * typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v (B_bwd i) x ∂W.w)
    (∀ j, ∫ x in W.Δ, typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v (B_fwd j) x ∂W.w ≠ 0) ∧
    (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w ≠ 0) ∧
    (∀ i, ∫ x in W.Δ, typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v (B_bwd i) x ∂W.w ≠ 0) ∧
    ((fun r : Fin q ↦ Polynomial.X * B_cur r) =
      ∑ j : Fin q, b_pos j • B_fwd j + b_zero • B_cur + ∑ i : Fin p, b_neg i • B_bwd i) ∧
    (∀ c : (Fin q → ℝ) × ℝ × (Fin p → ℝ),
      (∀ x : ℝ, x * typeIILinearForm W.v B_cur x =
        ∑ j : Fin q, c.1 j * typeIILinearForm W.v (B_fwd j) x +
          c.2.1 * typeIILinearForm W.v B_cur x +
          ∑ i : Fin p, c.2.2 i * typeIILinearForm W.v (B_bwd i) x) →
      c = (b_pos, b_zero, b_neg)) := by
  classical
  have hn_bwd : chainStepVec π_s p ≤ n := by rw [chainStepVec_self hp]; exact hn_pos
  let n_pred : Fin p → ℕ := fun i ↦ n i - 1
  let m_succ : Fin q → ℕ := fun j ↦ m j + 1
  let V := rankOneTypeIISubmodule W n_pred m_succ
  have hn_pred_mod : multiIndexModulus n_pred + p = multiIndexModulus n := by
    have hsum : ∑ i : Fin p, (n i - 1 + 1) = ∑ i : Fin p, n i :=
      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hn_pos i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum; exact hsum
  have hm_succ_mod : multiIndexModulus m_succ = multiIndexModulus m + q := by
    simp [m_succ, multiIndexModulus_def, Finset.sum_add_distrib]
  have hdimV : Module.finrank ℝ V = q + 1 + p := by
    rw [finrank_rankOneTypeIISubmodule_of_le hAT (by omega)]; omega
  have hmem_fwd : ∀ j : Fin q, B_fwd j ∈ V := fun j ↦
    ⟨(hB_fwd j).1.mono fun r ↦ by
      have h1 := chainStepVec_le_one_of_le π_t (by omega : j.1 + 1 ≤ q) r
      simp only [Pi.add_apply, m_succ] at h1 ⊢; omega,
     fun i k hk ↦ (hB_fwd j).2 i k (by simp only [Pi.add_apply, n_pred] at hk ⊢; omega)⟩
  have hmem_cur : B_cur ∈ V :=
    ⟨hB_cur.1.mono fun _ ↦ Nat.le_succ _,
     fun i k hk ↦ hB_cur.2 i k (by dsimp [n_pred] at hk; omega)⟩
  have hmem_bwd : ∀ i : Fin p, B_bwd i ∈ V := fun i ↦
    ⟨(hB_bwd i).1.mono fun _ ↦ (Nat.sub_le _ _).trans (Nat.le_succ _),
     fun r k hk ↦ (hB_bwd i).2 r k (by
      have h1 := chainStepVec_le_one_of_le π_s (by omega : i.1 + 1 ≤ p) r
      simp only [Pi.sub_apply, n_pred] at h1 hk ⊢; omega)⟩
  let B_fam : (Fin q ⊕ Unit ⊕ Fin p) → V := fun
    | Sum.inl j => ⟨B_fwd j, hmem_fwd j⟩
    | Sum.inr (Sum.inl ()) => ⟨B_cur, hmem_cur⟩
    | Sum.inr (Sum.inr i) => ⟨B_bwd i, hmem_bwd i⟩
  let A_fam : (Fin q ⊕ Unit ⊕ Fin p) → (Fin p → ℝ[X]) := fun
    | Sum.inl j => A_fwd j
    | Sum.inr (Sum.inl ()) => A_diag
    | Sum.inr (Sum.inr i) => A_bwd i
  have hpivot_fwd : ∀ j,
      ∫ x in W.Δ, typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v (B_fwd j) x ∂W.w ≠ 0 := by
    intro j
    refine mixed_biorthogonality_adjacent_ne_zero hAT ?_ ?_ (hA_fwd j) (hA_fwd_ne j)
      (hB_fwd j) (hB_fwd_ne j) ?_
    · rw [multiIndexModulus_add_chainStepVec hp, multiIndexModulus_add_chainStepVec hq]; omega
    · rw [multiIndexModulus_add_chainStepVec hp, multiIndexModulus_add_chainStepVec hq]; omega
    · exact Or.inl ⟨π_t ⟨j.1 % q, Nat.mod_lt j.1 hq⟩,
        by rw [chainStepVec_succ hq π_t j.1, add_assoc]⟩
  have hpivot_diag :
      ∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w ≠ 0 := by
    have hm1_le : chainStepVec π_ft 1 ≤ m := (chainStepVec_mono π_ft (by omega)).trans hm_bwd
    obtain ⟨hm_sub1, hm_sub2⟩ := multiIndexModulus_sub_chainStepVec hq hm1_le
    refine mixed_biorthogonality_adjacent_ne_zero hAT ?_ hnm hA_diag hA_diag_ne hB_cur hB_cur_ne ?_
    · rw [multiIndexModulus_add_chainStepVec hp, hm_sub1]; omega
    · refine Or.inl ⟨π_ft ⟨0, hq⟩, ?_⟩
      ext r; have h1 := congrFun (chainStepVec_one hq π_ft) r; have hr := hm1_le r
      simp only [Pi.sub_apply, Pi.add_apply, h1] at hr ⊢; omega
  have hpivot_bwd : ∀ i,
      ∫ x in W.Δ, typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v (B_bwd i) x ∂W.w ≠ 0 := by
    intro i
    have hs1 : chainStepVec π_s (i.1 + 1) ≤ n :=
      (chainStepVec_mono π_s (Nat.succ_le_of_lt i.2)).trans hn_bwd
    have hs0 : chainStepVec π_s i.1 ≤ n := (chainStepVec_mono π_s (Nat.le_succ _)).trans hs1
    have hft2 : chainStepVec π_ft (i.1 + 2) ≤ m :=
      (chainStepVec_mono π_ft (by omega)).trans hm_bwd
    have hft1 : chainStepVec π_ft (i.1 + 1) ≤ m :=
      (chainStepVec_mono π_ft (Nat.le_succ _)).trans hft2
    obtain ⟨hns0_eq, hns0_le⟩ := multiIndexModulus_sub_chainStepVec hp hs0
    obtain ⟨hns1_eq, hns1_le⟩ := multiIndexModulus_sub_chainStepVec hp hs1
    obtain ⟨hmft2_eq, hmft2_le⟩ := multiIndexModulus_sub_chainStepVec hq hft2
    obtain ⟨hmft1_eq, hmft1_le⟩ := multiIndexModulus_sub_chainStepVec hq hft1
    refine mixed_biorthogonality_adjacent_ne_zero hAT ?_ ?_ (hA_bwd i) (hA_bwd_ne i)
      (hB_bwd i) (hB_bwd_ne i) ?_
    · rw [hns0_eq, hmft2_eq]; omega
    · rw [hns1_eq, hmft1_eq]; omega
    · exact Or.inr ⟨π_s ⟨i.1 % p, Nat.mod_lt i.1 hp⟩, sub_chainStepVec_eq_add_stdMultiIndex hp hs1⟩
  have horth : ∀ idx₁ idx₂ : Fin q ⊕ Unit ⊕ Fin p, idx₁ ≠ idx₂ →
      ∫ x in W.Δ,
        typeILinearForm W.u (A_fam idx₁) x * typeIILinearForm W.v (B_fam idx₂).1 x ∂W.w = 0 := by
    intro idx₁ idx₂ hne
    rcases idx₁ with j₀ | ⟨⟨⟩⟩ | i₀ <;> rcases idx₂ with j | ⟨⟨⟩⟩ | i
    · rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Sum.inl h)) with hlt | hgt
      · exact mixed_biorthogonality_eq_zero W (hA_fwd j₀) (hB_fwd j)
          (Or.inl fun r ↦ Nat.add_le_add_left (chainStepVec_mono π_fs (by omega) r) _)
      · exact mixed_biorthogonality_eq_zero W (hA_fwd j₀) (hB_fwd j)
          (Or.inr fun r ↦ Nat.add_le_add_left (chainStepVec_mono π_t (by omega) r) _)
    · exact mixed_biorthogonality_eq_zero W (hA_fwd j₀) hB_cur (Or.inr fun _ ↦ Nat.le_add_right _ _)
    · exact mixed_biorthogonality_eq_zero W (hA_fwd j₀) (hB_bwd i)
        (Or.inr fun _ ↦ (Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    · exact mixed_biorthogonality_eq_zero W hA_diag (hB_fwd j)
        (Or.inl fun r ↦ Nat.add_le_add_left (chainStepVec_mono π_fs (by omega) r) _)
    · exact absurd rfl hne
    · exact mixed_biorthogonality_eq_zero W hA_diag (hB_bwd i)
        (Or.inr (sub_chainStepVec_anti m π_ft (by omega)))
    · exact mixed_biorthogonality_eq_zero W (hA_bwd i₀) (hB_fwd j)
        (Or.inl fun _ ↦ (Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    · exact mixed_biorthogonality_eq_zero W (hA_bwd i₀) hB_cur (Or.inl fun _ ↦ Nat.sub_le _ _)
    · rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h)) with hlt | hgt
      · exact mixed_biorthogonality_eq_zero W (hA_bwd i₀) (hB_bwd i)
          (Or.inr (sub_chainStepVec_anti m π_ft (by omega)))
      · exact mixed_biorthogonality_eq_zero W (hA_bwd i₀) (hB_bwd i)
          (Or.inl (sub_chainStepVec_anti n π_s (by omega)))
  have hdiag_ne : ∀ idx : Fin q ⊕ Unit ⊕ Fin p,
      ∫ x in W.Δ,
        typeILinearForm W.u (A_fam idx) x * typeIILinearForm W.v (B_fam idx).1 x ∂W.w ≠ 0 := by
    rintro (j | ⟨⟨⟩⟩ | i); exacts [hpivot_fwd j, hpivot_diag, hpivot_bwd i]
  have hpair_sum : ∀ (c : (Fin q ⊕ Unit ⊕ Fin p) → ℝ) (idx₀ : Fin q ⊕ Unit ⊕ Fin p),
      ∫ x in W.Δ,
        typeILinearForm W.u (A_fam idx₀) x *
          typeIILinearForm W.v (∑ idx, c idx • (B_fam idx).1) x ∂W.w =
        c idx₀ * ∫ x in W.Δ,
          typeILinearForm W.u (A_fam idx₀) x * typeIILinearForm W.v (B_fam idx₀).1 x ∂W.w := by
    intro c idx₀
    have hfun : (fun x : ℝ ↦
          typeILinearForm W.u (A_fam idx₀) x *
            typeIILinearForm W.v (∑ idx, c idx • (B_fam idx).1) x) =
        fun x : ℝ ↦ ∑ idx,
          c idx * (typeILinearForm W.u (A_fam idx₀) x * typeIILinearForm W.v (B_fam idx).1 x) := by
      ext x; rw [typeIILinearForm_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun idx _ ↦
      (W.integrableOn_typeILinearForm_mul_typeIILinearForm _ _).const_mul _,
      Finset.sum_eq_single idx₀]
    · exact integral_const_mul _ _
    · intro idx _ hne; rw [integral_const_mul, horth idx₀ idx hne.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
  have hlin : LinearIndependent ℝ B_fam := by
    rw [Fintype.linearIndependent_iff]; intro c hc idx₀
    have hp0 := hpair_sum c idx₀
    rw [show ∑ idx, c idx • (B_fam idx).1 = 0 by simpa using congrArg Subtype.val hc] at hp0
    simp only [typeIILinearForm_zero, mul_zero, integral_zero] at hp0
    exact (mul_eq_zero.mp hp0.symm).resolve_right (hdiag_ne idx₀)
  have hcard : Fintype.card (Fin q ⊕ Unit ⊕ Fin p) = Module.finrank ℝ V := by
    rw [hdimV]; simp [Fintype.card_sum]; omega
  let bas : Module.Basis (Fin q ⊕ Unit ⊕ Fin p) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hlin hcard
  let Xcur : V := ⟨fun r ↦ Polynomial.X * B_cur r, x_mul_mem_rankOneTypeIISubmodule W hB_cur⟩
  let c : (Fin q ⊕ Unit ⊕ Fin p) → ℝ := fun idx ↦ bas.repr Xcur idx
  have hexp_V : ∑ idx, c idx • B_fam idx = Xcur := by
    have hsum := bas.sum_repr Xcur
    have hcoe : (bas : (Fin q ⊕ Unit ⊕ Fin p) → V) = B_fam :=
      coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard
    simpa only [hcoe] using hsum
  have hexp : ∑ idx, c idx • (B_fam idx).1 = fun r ↦ Polynomial.X * B_cur r := by
    simpa [Xcur] using congrArg Subtype.val hexp_V
  have hc_eq : ∀ idx₀, c idx₀ =
      (∫ x in W.Δ, x * typeILinearForm W.u (A_fam idx₀) x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ,
          typeILinearForm W.u (A_fam idx₀) x * typeIILinearForm W.v (B_fam idx₀).1 x ∂W.w) := by
    intro idx₀; have hp := hpair_sum c idx₀; rw [hexp] at hp
    have hlhs : ∫ x in W.Δ,
          typeILinearForm W.u (A_fam idx₀) x *
            typeIILinearForm W.v (fun r ↦ Polynomial.X * B_cur r) x ∂W.w =
        ∫ x in W.Δ, x * typeILinearForm W.u (A_fam idx₀) x * typeIILinearForm W.v B_cur x ∂W.w :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [typeIILinearForm_X_mul]; ring)
    rw [hlhs] at hp; exact eq_div_of_mul_eq (hdiag_ne idx₀) hp.symm
  have hpoly_out : (fun r : Fin q ↦ Polynomial.X * B_cur r) =
      ∑ j : Fin q,
        ((∫ x in W.Δ, x * typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v B_cur x ∂W.w) /
          (∫ x in W.Δ,
            typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v (B_fwd j) x ∂W.w)) • B_fwd j +
      ((∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w)) • B_cur +
      ∑ i : Fin p,
        ((∫ x in W.Δ, x * typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v B_cur x ∂W.w) /
          (∫ x in W.Δ, typeILinearForm W.u (A_bwd i) x *
            typeIILinearForm W.v (B_bwd i) x ∂W.w)) • B_bwd i := by
    rw [← hexp]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, B_fam]
    have h1 : (∑ j : Fin q, c (Sum.inl j) • B_fwd j) = _ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq (Sum.inl j)]
    have h2 : c (Sum.inr (Sum.inl ())) = _ := hc_eq (Sum.inr (Sum.inl ()))
    have h3 : (∑ i : Fin p, c (Sum.inr (Sum.inr i)) • B_bwd i) = _ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq (Sum.inr (Sum.inr i))]
    rw [h1, h2, h3, add_assoc]
  refine ⟨hpivot_fwd, hpivot_diag, hpivot_bwd, hpoly_out, fun c' hc' ↦ ?_⟩
  let d : (Fin q ⊕ Unit ⊕ Fin p) → ℝ := fun
    | Sum.inl j => c'.1 j - c (Sum.inl j)
    | Sum.inr (Sum.inl ()) => c'.2.1 - c (Sum.inr (Sum.inl ()))
    | Sum.inr (Sum.inr i) => c'.2.2 i - c (Sum.inr (Sum.inr i))
  have hdV : ∑ idx, d idx • B_fam idx = 0 := by
    apply Subtype.ext
    apply eq_zero_of_typeIILinearForm_eq_zero hAT (∑ idx, d idx • B_fam idx).2.1; intro x
    rw [Submodule.coe_sum]; simp only [SetLike.val_smul]; rw [typeIILinearForm_sum]
    have hx0 : x * typeIILinearForm W.v B_cur x =
        ∑ idx, c idx * typeIILinearForm W.v (B_fam idx).1 x := by
      rw [← typeIILinearForm_X_mul, ← hexp, typeIILinearForm_sum]
    have hx1 := hc' x
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, B_fam, d, sub_mul, Finset.sum_sub_distrib] at hx0 ⊢
    linarith
  have hd0 := Fintype.linearIndependent_iff.mp hlin d hdV
  refine Prod.ext (funext fun j ↦ ?_) (Prod.ext ?_ (funext fun i ↦ ?_))
  · have := sub_eq_zero.mp (hd0 (Sum.inl j)); rw [this, hc_eq (Sum.inl j)]
  · have := sub_eq_zero.mp (hd0 (Sum.inr (Sum.inl ()))); rw [this, hc_eq (Sum.inr (Sum.inl ()))]
  · have := sub_eq_zero.mp (hd0 (Sum.inr (Sum.inr i))); rw [this, hc_eq (Sum.inr (Sum.inr i))]

/-- Existence and uniqueness of the general `(p + q + 1)`-term Type-II mixed recurrence relation
for arbitrary nonzero normalizations along the four permutation chains. -/
theorem existsUnique_typeIIRecurrence {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hn_pos : ∀ i : Fin p, 0 < n i) (hm_bwd : chainStepVec π_ft (p + 1) ≤ m)
    {B_fwd : Fin q → Fin q → ℝ[X]} {B_cur : Fin q → ℝ[X]} {B_bwd : Fin p → Fin q → ℝ[X]}
    (hB_fwd : ∀ j : Fin q, IsRankOneTypeII W (n + chainStepVec π_fs (j.1 + 1))
      (m + chainStepVec π_t (j.1 + 1)) (B_fwd j)) (hB_fwd_ne : ∀ j, B_fwd j ≠ 0)
    (hB_cur : IsRankOneTypeII W n m B_cur) (hB_cur_ne : B_cur ≠ 0)
    (hB_bwd : ∀ i : Fin p, IsRankOneTypeII W (n - chainStepVec π_s (i.1 + 1))
      (m - chainStepVec π_ft (i.1 + 1)) (B_bwd i)) (hB_bwd_ne : ∀ i, B_bwd i ≠ 0) :
    ∃! coeffs : (Fin q → ℝ) × ℝ × (Fin p → ℝ), ∀ x : ℝ,
      x * typeIILinearForm W.v B_cur x =
        ∑ j : Fin q, coeffs.1 j * typeIILinearForm W.v (B_fwd j) x +
          coeffs.2.1 * typeIILinearForm W.v B_cur x +
          ∑ i : Fin p, coeffs.2.2 i * typeIILinearForm W.v (B_bwd i) x := by
  have hn_bwd : chainStepVec π_s p ≤ n := by rw [chainStepVec_self hp]; exact hn_pos
  have hex_fwd : ∀ j : Fin q, ∃ A, A ≠ 0 ∧
      IsRankOneTypeI W (n + chainStepVec π_fs (j.1 + 2)) (m + chainStepVec π_t j.1) A := fun j ↦
    exists_nontrivial_isRankOneTypeI W _ _ (by
      rw [multiIndexModulus_add_chainStepVec hp, multiIndexModulus_add_chainStepVec hq]; omega)
  have hm1_le : chainStepVec π_ft 1 ≤ m := (chainStepVec_mono π_ft (by omega)).trans hm_bwd
  have hex_diag : ∃ A, A ≠ 0 ∧
      IsRankOneTypeI W (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1) A :=
    exists_nontrivial_isRankOneTypeI W _ _ (by
      have hm_sub := multiIndexModulus_sub_chainStepVec hq hm1_le
      rw [multiIndexModulus_add_chainStepVec hp, hm_sub.1]; omega)
  have hex_bwd : ∀ i : Fin p, ∃ A, A ≠ 0 ∧
      IsRankOneTypeI W (n - chainStepVec π_s i.1) (m - chainStepVec π_ft (i.1 + 2)) A := fun i ↦ by
    have hs0 : chainStepVec π_s i.1 ≤ n := (chainStepVec_mono π_s (le_of_lt i.2)).trans hn_bwd
    have hft2 : chainStepVec π_ft (i.1 + 2) ≤ m := (chainStepVec_mono π_ft (by omega)).trans hm_bwd
    have hns0 := multiIndexModulus_sub_chainStepVec hp hs0
    have hmft2 := multiIndexModulus_sub_chainStepVec hq hft2
    exact exists_nontrivial_isRankOneTypeI W _ _ (by rw [hns0.1, hmft2.1]; omega)
  let A_fwd := fun j ↦ Classical.choose (hex_fwd j)
  have hA_fwd := fun j ↦ Classical.choose_spec (hex_fwd j)
  let A_diag := Classical.choose hex_diag
  have hA_diag := Classical.choose_spec hex_diag
  let A_bwd := fun i ↦ Classical.choose (hex_bwd i)
  have hA_bwd := fun i ↦ Classical.choose_spec (hex_bwd i)
  obtain ⟨_, _, _, hpoly, huniq⟩ :=
    typeIIRecurrence_core hAT hp hq π_s π_fs π_t π_ft hnm hn_pos hm_bwd
      hB_fwd hB_fwd_ne hB_cur hB_cur_ne hB_bwd hB_bwd_ne
      (fun j ↦ (hA_fwd j).2) (fun j ↦ (hA_fwd j).1) hA_diag.2 hA_diag.1
      (fun i ↦ (hA_bwd i).2) (fun i ↦ (hA_bwd i).1)
  refine ⟨_, fun x ↦ ?_, huniq⟩
  have heval := congrArg (fun P : Fin q → ℝ[X] ↦ typeIILinearForm W.v P x) hpoly
  rwa [typeIILinearForm_X_mul, typeIILinearForm_add, typeIILinearForm_add, typeIILinearForm_smul,
    typeIILinearForm_sum, typeIILinearForm_sum] at heval

/-- Explicit biorthogonal integral-quotient formulas (and nonvanishing denominators) for any
Type-II `(p + q + 1)`-term mixed recurrence coefficients. -/
theorem typeIIRecurrence_coeff_formulas {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hn_pos : ∀ i : Fin p, 0 < n i) (hm_bwd : chainStepVec π_ft (p + 1) ≤ m)
    {B_fwd : Fin q → Fin q → ℝ[X]} {B_cur : Fin q → ℝ[X]} {B_bwd : Fin p → Fin q → ℝ[X]}
    (hB_fwd : ∀ j : Fin q, IsRankOneTypeII W (n + chainStepVec π_fs (j.1 + 1))
      (m + chainStepVec π_t (j.1 + 1)) (B_fwd j)) (hB_fwd_ne : ∀ j, B_fwd j ≠ 0)
    (hB_cur : IsRankOneTypeII W n m B_cur) (hB_cur_ne : B_cur ≠ 0)
    (hB_bwd : ∀ i : Fin p, IsRankOneTypeII W (n - chainStepVec π_s (i.1 + 1))
      (m - chainStepVec π_ft (i.1 + 1)) (B_bwd i)) (hB_bwd_ne : ∀ i, B_bwd i ≠ 0)
    {A_fwd : Fin q → Fin p → ℝ[X]} {A_diag : Fin p → ℝ[X]} {A_bwd : Fin p → Fin p → ℝ[X]}
    (hA_fwd : ∀ j : Fin q, IsRankOneTypeI W (n + chainStepVec π_fs (j.1 + 2))
      (m + chainStepVec π_t j.1) (A_fwd j)) (hA_fwd_ne : ∀ j, A_fwd j ≠ 0)
    (hA_diag : IsRankOneTypeI W (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1) A_diag)
    (hA_diag_ne : A_diag ≠ 0)
    (hA_bwd : ∀ i : Fin p, IsRankOneTypeI W (n - chainStepVec π_s i.1)
      (m - chainStepVec π_ft (i.1 + 2)) (A_bwd i)) (hA_bwd_ne : ∀ i, A_bwd i ≠ 0)
    {b_pos : Fin q → ℝ} {b_zero : ℝ} {b_neg : Fin p → ℝ}
    (hrec : ∀ x : ℝ, x * typeIILinearForm W.v B_cur x =
      ∑ j : Fin q, b_pos j * typeIILinearForm W.v (B_fwd j) x +
        b_zero * typeIILinearForm W.v B_cur x +
        ∑ i : Fin p, b_neg i * typeIILinearForm W.v (B_bwd i) x) :
    (∀ j, ∫ x in W.Δ, typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v (B_fwd j) x ∂W.w ≠ 0) ∧
    (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w ≠ 0) ∧
    (∀ i, ∫ x in W.Δ, typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v (B_bwd i) x ∂W.w ≠ 0) ∧
    (∀ j, b_pos j =
      (∫ x in W.Δ, x * typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u (A_fwd j) x * typeIILinearForm W.v (B_fwd j) x ∂W.w)) ∧
    (b_zero =
      (∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B_cur x ∂W.w)) ∧
    (∀ i, b_neg i =
      (∫ x in W.Δ, x * typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v B_cur x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u (A_bwd i) x * typeIILinearForm W.v (B_bwd i) x ∂W.w)) ∧
    ((fun r : Fin q ↦ Polynomial.X * B_cur r) =
      ∑ j : Fin q, b_pos j • B_fwd j + b_zero • B_cur + ∑ i : Fin p, b_neg i • B_bwd i) := by
  obtain ⟨hpiv_fwd, hpiv_diag, hpiv_bwd, hpoly, huniq⟩ :=
    typeIIRecurrence_core hAT hp hq π_s π_fs π_t π_ft hnm hn_pos hm_bwd
      hB_fwd hB_fwd_ne hB_cur hB_cur_ne hB_bwd hB_bwd_ne
      hA_fwd hA_fwd_ne hA_diag hA_diag_ne hA_bwd hA_bwd_ne
  rcases Prod.mk.inj (huniq (b_pos, b_zero, b_neg) hrec) with ⟨rfl, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
  exact ⟨hpiv_fwd, hpiv_diag, hpiv_bwd, fun _ ↦ rfl, rfl, fun _ ↦ rfl, hpoly⟩

/-- Existence and uniqueness of the dual `(p + q + 1)`-term Type-I mixed recurrence relation. -/
theorem existsUnique_typeIRecurrence {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (hm_pos : ∀ j : Fin q, 0 < m j) (hn_bwd : chainStepVec π_fs (q + 1) ≤ n)
    {A_bwd : Fin q → Fin p → ℝ[X]} {A_cur : Fin p → ℝ[X]} {A_fwd : Fin p → Fin p → ℝ[X]}
    (hA_bwd : ∀ j : Fin q, IsRankOneTypeI W (n - chainStepVec π_fs (j.1 + 1))
      (m - chainStepVec π_t (j.1 + 1)) (A_bwd j)) (hA_bwd_ne : ∀ j, A_bwd j ≠ 0)
    (hA_cur : IsRankOneTypeI W n m A_cur) (hA_cur_ne : A_cur ≠ 0)
    (hA_fwd : ∀ i : Fin p, IsRankOneTypeI W (n + chainStepVec π_s (i.1 + 1))
      (m + chainStepVec π_ft (i.1 + 1)) (A_fwd i)) (hA_fwd_ne : ∀ i, A_fwd i ≠ 0) :
    ∃! coeffs : (Fin q → ℝ) × ℝ × (Fin p → ℝ), ∀ x : ℝ,
      x * typeILinearForm W.u A_cur x =
        ∑ j : Fin q, coeffs.1 j * typeILinearForm W.u (A_bwd j) x +
          coeffs.2.1 * typeILinearForm W.u A_cur x +
          ∑ i : Fin p, coeffs.2.2 i * typeILinearForm W.u (A_fwd i) x := by
  obtain ⟨⟨c_pos, c_zero, c_neg⟩, hc_spec, hc_uniq⟩ :=
    existsUnique_typeIIRecurrence hAT.swap hq hp π_t π_ft π_s π_fs hmn hm_pos hn_bwd
      hA_fwd hA_fwd_ne hA_cur hA_cur_ne hA_bwd hA_bwd_ne
  refine ⟨(c_neg, c_zero, c_pos), fun x ↦ ?_, fun ⟨a_neg, a_zero, a_pos⟩ ha ↦ ?_⟩
  · have hx := hc_spec x
    change x * typeILinearForm W.u A_cur x =
      ∑ i : Fin p, c_pos i * typeILinearForm W.u (A_fwd i) x +
        c_zero * typeILinearForm W.u A_cur x +
        ∑ j : Fin q, c_neg j * typeILinearForm W.u (A_bwd j) x at hx; linarith
  · have hswap : (a_pos, a_zero, a_neg) = (c_pos, c_zero, c_neg) := hc_uniq _ fun x ↦ by
      have hx := ha x
      change x * typeILinearForm W.u A_cur x =
        ∑ i : Fin p, a_pos i * typeILinearForm W.u (A_fwd i) x +
          a_zero * typeILinearForm W.u A_cur x +
          ∑ j : Fin q, a_neg j * typeILinearForm W.u (A_bwd j) x; linarith
    rcases Prod.mk.inj hswap with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩; rfl

/-- Explicit biorthogonal integral-quotient formulas for the Type-I `(p + q + 1)`-term mixed
recurrence coefficients. -/
theorem typeIRecurrence_coeff_formulas {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (hm_pos : ∀ j : Fin q, 0 < m j) (hn_bwd : chainStepVec π_fs (q + 1) ≤ n)
    {A_bwd : Fin q → Fin p → ℝ[X]} {A_cur : Fin p → ℝ[X]} {A_fwd : Fin p → Fin p → ℝ[X]}
    (hA_bwd : ∀ j : Fin q, IsRankOneTypeI W (n - chainStepVec π_fs (j.1 + 1))
      (m - chainStepVec π_t (j.1 + 1)) (A_bwd j)) (hA_bwd_ne : ∀ j, A_bwd j ≠ 0)
    (hA_cur : IsRankOneTypeI W n m A_cur) (hA_cur_ne : A_cur ≠ 0)
    (hA_fwd : ∀ i : Fin p, IsRankOneTypeI W (n + chainStepVec π_s (i.1 + 1))
      (m + chainStepVec π_ft (i.1 + 1)) (A_fwd i)) (hA_fwd_ne : ∀ i, A_fwd i ≠ 0)
    {B_bwd : Fin q → Fin q → ℝ[X]} {B_diag : Fin q → ℝ[X]} {B_fwd : Fin p → Fin q → ℝ[X]}
    (hB_bwd : ∀ j : Fin q, IsRankOneTypeII W (n - chainStepVec π_fs (j.1 + 2))
      (m - chainStepVec π_t j.1) (B_bwd j)) (hB_bwd_ne : ∀ j, B_bwd j ≠ 0)
    (hB_diag : IsRankOneTypeII W (n - chainStepVec π_fs 1) (m + chainStepVec π_ft 1) B_diag)
    (hB_diag_ne : B_diag ≠ 0)
    (hB_fwd : ∀ i : Fin p, IsRankOneTypeII W (n + chainStepVec π_s i.1)
      (m + chainStepVec π_ft (i.1 + 2)) (B_fwd i)) (hB_fwd_ne : ∀ i, B_fwd i ≠ 0)
    {a_neg : Fin q → ℝ} {a_zero : ℝ} {a_pos : Fin p → ℝ}
    (hrec : ∀ x : ℝ, x * typeILinearForm W.u A_cur x =
      ∑ j : Fin q, a_neg j * typeILinearForm W.u (A_bwd j) x +
        a_zero * typeILinearForm W.u A_cur x +
        ∑ i : Fin p, a_pos i * typeILinearForm W.u (A_fwd i) x) :
    (∀ j, ∫ x in W.Δ,
      typeIILinearForm W.v (B_bwd j) x * typeILinearForm W.u (A_bwd j) x ∂W.w ≠ 0) ∧
    (∫ x in W.Δ, typeIILinearForm W.v B_diag x * typeILinearForm W.u A_cur x ∂W.w ≠ 0) ∧
    (∀ i, ∫ x in W.Δ,
      typeIILinearForm W.v (B_fwd i) x * typeILinearForm W.u (A_fwd i) x ∂W.w ≠ 0) ∧
    (∀ j, a_neg j =
      (∫ x in W.Δ, x * typeIILinearForm W.v (B_bwd j) x * typeILinearForm W.u A_cur x ∂W.w) /
        (∫ x in W.Δ, typeIILinearForm W.v (B_bwd j) x * typeILinearForm W.u (A_bwd j) x ∂W.w)) ∧
    (a_zero =
      (∫ x in W.Δ, x * typeIILinearForm W.v B_diag x * typeILinearForm W.u A_cur x ∂W.w) /
        (∫ x in W.Δ, typeIILinearForm W.v B_diag x * typeILinearForm W.u A_cur x ∂W.w)) ∧
    (∀ i, a_pos i =
      (∫ x in W.Δ, x * typeIILinearForm W.v (B_fwd i) x * typeILinearForm W.u A_cur x ∂W.w) /
        (∫ x in W.Δ, typeIILinearForm W.v (B_fwd i) x * typeILinearForm W.u (A_fwd i) x ∂W.w)) ∧
    ((fun r : Fin p ↦ Polynomial.X * A_cur r) =
      ∑ j : Fin q, a_neg j • A_bwd j + a_zero • A_cur + ∑ i : Fin p, a_pos i • A_fwd i) := by
  have hrec_swap : ∀ x : ℝ, x * typeIILinearForm W.swap.v A_cur x =
      ∑ i : Fin p, a_pos i * typeIILinearForm W.swap.v (A_fwd i) x +
        a_zero * typeIILinearForm W.swap.v A_cur x +
        ∑ j : Fin q, a_neg j * typeIILinearForm W.swap.v (A_bwd j) x := fun x ↦ by
    have hx := hrec x
    change x * typeILinearForm W.u A_cur x =
      ∑ i : Fin p, a_pos i * typeILinearForm W.u (A_fwd i) x +
        a_zero * typeILinearForm W.u A_cur x +
        ∑ j : Fin q, a_neg j * typeILinearForm W.u (A_bwd j) x; linarith
  obtain ⟨hpiv_pos, hpiv_diag, hpiv_neg, hf_pos, hf_zero, hf_neg, hpoly⟩ :=
    typeIIRecurrence_coeff_formulas hAT.swap hq hp π_t π_ft π_s π_fs hmn hm_pos hn_bwd
      hA_fwd hA_fwd_ne hA_cur hA_cur_ne hA_bwd hA_bwd_ne
      hB_fwd hB_fwd_ne hB_diag hB_diag_ne hB_bwd hB_bwd_ne hrec_swap
  exact ⟨hpiv_neg, hpiv_diag, hpiv_pos, hf_neg, hf_zero, hf_pos, by rw [hpoly]; abel⟩

/-- Duality formulas expressing the Type-I recurrence coefficients `(a_neg, a_zero, a_pos)` at
`(n, m)` (`|n| = |m| + 1`) in terms of the shifted Type-II integral-quotient coefficients. -/
theorem typeIRecurrence_coeff_duality {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (hn_pos : ∀ i : Fin p, 0 < n i) (hm_pos : ∀ j : Fin q, 0 < m j)
    (hn_bwd : chainStepVec π_fs (q + 1) ≤ n)
    {A_bwd : Fin q → Fin p → ℝ[X]} {A_cur : Fin p → ℝ[X]} {A_fwd : Fin p → Fin p → ℝ[X]}
    (hA_bwd : ∀ j : Fin q, IsRankOneTypeI W (n - chainStepVec π_fs (j.1 + 1))
      (m - chainStepVec π_t (j.1 + 1)) (A_bwd j)) (hA_bwd_ne : ∀ j, A_bwd j ≠ 0)
    (hA_cur : IsRankOneTypeI W n m A_cur) (hA_cur_ne : A_cur ≠ 0)
    (hA_fwd : ∀ i : Fin p, IsRankOneTypeI W (n + chainStepVec π_s (i.1 + 1))
      (m + chainStepVec π_ft (i.1 + 1)) (A_fwd i)) (hA_fwd_ne : ∀ i, A_fwd i ≠ 0)
    {B_bwd B_bwd_step : Fin q → Fin q → ℝ[X]} {B_diag : Fin q → ℝ[X]}
    {B_fwd B_fwd_step : Fin p → Fin q → ℝ[X]}
    (hB_bwd : ∀ j : Fin q, IsRankOneTypeII W (n - chainStepVec π_fs (j.1 + 2))
      (m - chainStepVec π_t j.1) (B_bwd j)) (hB_bwd_ne : ∀ j, B_bwd j ≠ 0)
    (hB_bwd_step : ∀ j : Fin q, IsRankOneTypeII W
      ((n - chainStepVec π_fs (j.1 + 2)) + chainStepVec π_fs (j.1 + 1))
      ((m - chainStepVec π_t j.1) + chainStepVec π_t (j.1 + 1)) (B_bwd_step j))
    (hB_bwd_step_ne : ∀ j, B_bwd_step j ≠ 0)
    (hB_diag : IsRankOneTypeII W (n - chainStepVec π_fs 1) (m + chainStepVec π_ft 1) B_diag)
    (hB_diag_ne : B_diag ≠ 0)
    (hB_fwd : ∀ i : Fin p, IsRankOneTypeII W (n + chainStepVec π_s i.1)
      (m + chainStepVec π_ft (i.1 + 2)) (B_fwd i)) (hB_fwd_ne : ∀ i, B_fwd i ≠ 0)
    (hB_fwd_step : ∀ i : Fin p, IsRankOneTypeII W
      ((n + chainStepVec π_s i.1) - chainStepVec π_s (i.1 + 1))
      ((m + chainStepVec π_ft (i.1 + 2)) - chainStepVec π_ft (i.1 + 1)) (B_fwd_step i))
    (hB_fwd_step_ne : ∀ i, B_fwd_step i ≠ 0)
    {a_neg : Fin q → ℝ} {a_zero : ℝ} {a_pos : Fin p → ℝ}
    (hrec : ∀ x : ℝ, x * typeILinearForm W.u A_cur x =
      ∑ j : Fin q, a_neg j * typeILinearForm W.u (A_bwd j) x +
        a_zero * typeILinearForm W.u A_cur x +
        ∑ i : Fin p, a_pos i * typeILinearForm W.u (A_fwd i) x) :
    (∀ j, a_neg j =
      ((∫ x in W.Δ, x * typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_bwd j) x ∂W.w) /
        (∫ x in W.Δ,
          typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_bwd_step j) x ∂W.w)) *
      ((∫ x in W.Δ, typeIILinearForm W.v (B_bwd_step j) x * typeILinearForm W.u A_cur x ∂W.w) /
        (∫ x in W.Δ, typeIILinearForm W.v (B_bwd j) x * typeILinearForm W.u (A_bwd j) x ∂W.w))) ∧
    (a_zero =
      (∫ x in W.Δ, x * typeILinearForm W.u A_cur x * typeIILinearForm W.v B_diag x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_cur x * typeILinearForm W.v B_diag x ∂W.w)) ∧
    (∀ i, a_pos i =
      ((∫ x in W.Δ, x * typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_fwd i) x ∂W.w) /
        (∫ x in W.Δ,
          typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_fwd_step i) x ∂W.w)) *
      ((∫ x in W.Δ, typeIILinearForm W.v (B_fwd_step i) x * typeILinearForm W.u A_cur x ∂W.w) /
        (∫ x in W.Δ,
          typeIILinearForm W.v (B_fwd i) x * typeILinearForm W.u (A_fwd i) x ∂W.w))) := by
  obtain ⟨_, _, _, hf_neg, hf_zero, hf_pos, _⟩ :=
    typeIRecurrence_coeff_formulas hAT hp hq π_s π_fs π_t π_ft hmn hm_pos hn_bwd
      hA_bwd hA_bwd_ne hA_cur hA_cur_ne hA_fwd hA_fwd_ne
      hB_bwd hB_bwd_ne hB_diag hB_diag_ne hB_fwd hB_fwd_ne hrec
  refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hfs_le : chainStepVec π_fs (j.1 + 2) ≤ n :=
      (chainStepVec_mono π_fs (by omega)).trans hn_bwd
    have ht_le : chainStepVec π_t j.1 ≤ m :=
      (chainStepVec_mono π_t (le_of_lt j.2)).trans (by rw [chainStepVec_self hq]; exact hm_pos)
    have hm_adj : (m - chainStepVec π_t j.1) + chainStepVec π_t (j.1 + 1) =
        m + stdMultiIndex q (π_t ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) := by
      rw [chainStepVec_succ hq π_t j.1, ← add_assoc, sub_chainStepVec_add_cancel ht_le]
    have hmod_step : multiIndexModulus ((m - chainStepVec π_t j.1) + chainStepVec π_t (j.1 + 1)) =
        multiIndexModulus ((n - chainStepVec π_fs (j.1 + 2)) + chainStepVec π_fs (j.1 + 1)) +
          1 := by
      have h1 := multiIndexModulus_sub_chainStepVec hp hfs_le
      have h2 := multiIndexModulus_sub_chainStepVec hq ht_le
      rw [multiIndexModulus_add_chainStepVec hp, multiIndexModulus_add_chainStepVec hq, h1.1, h2.1]
      omega
    have hpiv_ne := mixed_biorthogonality_adjacent_ne_zero hAT hmn hmod_step hA_cur hA_cur_ne
      (hB_bwd_step j) (hB_bwd_step_ne j) (Or.inl ⟨_, hm_adj⟩)
    rw [hf_neg j,
        show ∫ x in W.Δ, x * typeIILinearForm W.v (B_bwd j) x * typeILinearForm W.u A_cur x ∂W.w =
          ∫ x in W.Δ, x * typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_bwd j) x ∂W.w from
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
        show ∫ x in W.Δ, typeIILinearForm W.v (B_bwd_step j) x * typeILinearForm W.u A_cur x ∂W.w =
          ∫ x in W.Δ, typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_bwd_step j) x ∂W.w from
          integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
        div_mul_div_cancel₀ hpiv_ne]
  · rw [hf_zero]
    exact congrArg₂ (· / ·) (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
      (integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))
  · have hs_le : chainStepVec π_s (i.1 + 1) ≤ n + chainStepVec π_s i.1 := by
      rw [chainStepVec_succ hp π_s i.1]; intro r; have hr := hn_pos r
      by_cases h : r = π_s ⟨i.1 % p, Nat.mod_lt i.1 hp⟩
      · subst h; simp only [Pi.add_apply, stdMultiIndex_apply_self]; omega
      · simp only [Pi.add_apply, stdMultiIndex_apply_of_ne h]; omega
    have hft_le : chainStepVec π_ft (i.1 + 1) ≤ m + chainStepVec π_ft (i.1 + 2) :=
      fun r ↦ (chainStepVec_mono π_ft (Nat.le_succ _) r).trans (Nat.le_add_left _ _)
    have hn_adj : n = ((n + chainStepVec π_s i.1) - chainStepVec π_s (i.1 + 1)) +
        stdMultiIndex p (π_s ⟨i.1 % p, Nat.mod_lt i.1 hp⟩) := by
      ext r; have hsucc := congrFun (chainStepVec_succ hp π_s i.1) r; have hr := hs_le r
      simp only [Pi.add_apply, Pi.sub_apply] at hsucc hr ⊢; omega
    have hmod_step :
        multiIndexModulus ((m + chainStepVec π_ft (i.1 + 2)) - chainStepVec π_ft (i.1 + 1)) =
          multiIndexModulus ((n + chainStepVec π_s i.1) - chainStepVec π_s (i.1 + 1)) + 1 := by
      have h1 := multiIndexModulus_sub_chainStepVec hp hs_le
      have h2 := multiIndexModulus_sub_chainStepVec hq hft_le
      rw [h1.1, h2.1, multiIndexModulus_add_chainStepVec hp,
        multiIndexModulus_add_chainStepVec hq] at *; omega
    have hpiv_ne := mixed_biorthogonality_adjacent_ne_zero hAT hmn hmod_step hA_cur hA_cur_ne
      (hB_fwd_step i) (hB_fwd_step_ne i) (Or.inr ⟨_, hn_adj⟩)
    rw [hf_pos i,
        show ∫ x in W.Δ, x * typeIILinearForm W.v (B_fwd i) x * typeILinearForm W.u A_cur x ∂W.w =
          ∫ x in W.Δ, x * typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_fwd i) x ∂W.w from
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
        show ∫ x in W.Δ, typeIILinearForm W.v (B_fwd_step i) x * typeILinearForm W.u A_cur x ∂W.w =
          ∫ x in W.Δ, typeILinearForm W.u A_cur x * typeIILinearForm W.v (B_fwd_step i) x ∂W.w from
          integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
        div_mul_div_cancel₀ hpiv_ne]

/-- Integer-indexed polynomial coefficient `polyCoeffInt P l`, equal to `P.coeff l.toNat` for
`0 ≤ l` and `0` for `l < 0`. -/
def polyCoeffInt {R : Type*} [Semiring R] (P : R[X]) (l : ℤ) : R :=
  if l < 0 then 0 else P.coeff l.toNat

theorem polyCoeffInt_def {R : Type*} [Semiring R] (P : R[X]) (l : ℤ) :
    polyCoeffInt P l = if l < 0 then 0 else P.coeff l.toNat := rfl

@[simp, grind =] theorem polyCoeffInt_natCast {R : Type*} [Semiring R] (P : R[X]) (l : ℕ) :
    polyCoeffInt P (l : ℤ) = P.coeff l := by simp [polyCoeffInt]

theorem polyCoeffInt_of_lt_zero {R : Type*} [Semiring R] (P : R[X]) {l : ℤ} (hl : l < 0) :
    polyCoeffInt P l = 0 := by simp [polyCoeffInt, hl]

theorem polyCoeffInt_natCast_sub_one {R : Type*} [Semiring R] (P : R[X]) {k : ℕ} (hk : 0 < k) :
    polyCoeffInt P ((k : ℤ) - 1) = P.coeff (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by push_cast; ring
  rw [h, polyCoeffInt_natCast]; rfl

theorem polyCoeffInt_natCast_sub_two {R : Type*} [Semiring R] (P : R[X]) {k : ℕ} (hk : 2 ≤ k) :
    polyCoeffInt P ((k : ℤ) - 2) = P.coeff (k - 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : ((2 + d : ℕ) : ℤ) - 2 = (d : ℤ) := by push_cast; ring
  rw [h, polyCoeffInt_natCast]; simp

/-- Outside the degree range `0 ≤ l < n i`, `polyCoeffInt (P i) l = 0`. -/
theorem polyCoeffInt_eq_zero_of_hasMixedDegreeBound {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin d → ℕ} {P : Fin d → R[X]} (hP : HasMixedDegreeBound n P) (i : Fin d) {l : ℤ}
    (hout : l < 0 ∨ (n i : ℤ) ≤ l) : polyCoeffInt (P i) l = 0 := by
  rcases hout with hneg | hge
  · exact polyCoeffInt_of_lt_zero (P i) hneg
  · by_cases hlt : l < 0
    · exact polyCoeffInt_of_lt_zero (P i) hlt
    · simp only [polyCoeffInt, hlt, ↓reduceIte]; exact hP.coeff_eq_zero (i := i) (by omega)

private theorem integral_x_mul_eq_sum_typeI_moments {p q : ℕ} (W : RankOneWeightSystem p q)
    (A : Fin p → ℝ[X]) {m' : Fin q → ℕ} {B : Fin q → ℝ[X]} (hB : HasMixedDegreeBound m' B) :
    ∫ x in W.Δ, x * typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      ∑ j : Fin q, ∑ l ∈ range (m' j),
        (B j).coeff l * ∫ x in W.Δ, x ^ (l + 1) * typeILinearForm W.u A x * W.v j x ∂W.w := by
  have hxA := typeILinearForm_X_mul W.u A
  have hlhs : ∫ x in W.Δ, x * typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      ∫ x in W.Δ, typeILinearForm W.u (fun i ↦ Polynomial.X * A i) x *
        typeIILinearForm W.v B x ∂W.w :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hxA])
  rw [hlhs, integral_linearForms_eq_sum_typeI_moments W _ hB]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hxA, pow_succ]; ring))

private theorem integral_x_mul_eq_sum_typeII_moments {p q : ℕ} (W : RankOneWeightSystem p q)
    {n' : Fin p → ℕ} {A : Fin p → ℝ[X]} (hA : HasMixedDegreeBound n' A) (B : Fin q → ℝ[X]) :
    ∫ x in W.Δ, x * typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      ∑ i : Fin p, ∑ l ∈ range (n' i),
        (A i).coeff l * ∫ x in W.Δ, x ^ (l + 1) * typeIILinearForm W.v B x * W.u i x ∂W.w := by
  have hcomm : ∫ x in W.Δ, x * typeILinearForm W.u A x * typeIILinearForm W.v B x ∂W.w =
      ∫ x in W.Δ, x * typeILinearForm W.swap.u B x * typeIILinearForm W.swap.v A x ∂W.w :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      have hu : typeILinearForm W.swap.u B x = typeIILinearForm W.v B x := rfl
      have hv : typeIILinearForm W.swap.v A x = typeILinearForm W.u A x := rfl
      rw [hu, hv]; ring)
  rw [hcomm]
  exact integral_x_mul_eq_sum_typeI_moments W.swap B hA

private theorem sum_range_top_of_vanish_below (P : ℝ[X]) (f : ℕ → ℝ) (d : ℕ)
    (hvan : ∀ l : ℕ, l + 1 < d → f (l + 1) = 0) :
    (∑ l ∈ range d, P.coeff l * f (l + 1)) = polyCoeffInt P ((d : ℤ) - 1) * f d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [polyCoeffInt]
  · rw [polyCoeffInt_natCast_sub_one P hd]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl ↦ by
      rw [hvan l (by simp at hl; omega), mul_zero]), zero_add]; rfl

/-- Polynomial-coefficient and moment-sum rewrite of the forward Type-II recurrence integral
quotient. -/
theorem recurrence_forward_eq_sum_moments {p q : ℕ} (W : RankOneWeightSystem p q) (hq : 0 < q)
    (π_t : Equiv.Perm (Fin q)) {n_adj : Fin p → ℕ} {m : Fin q → ℕ} (j : Fin q)
    {B B_fwd : Fin q → ℝ[X]} {A_adj : Fin p → ℝ[X]}
    (hB : HasMixedDegreeBound m B)
    (hB_fwd : HasMixedDegreeBound (m + chainStepVec π_t (j.1 + 1)) B_fwd)
    (hA_adj : IsRankOneTypeI W n_adj (m + chainStepVec π_t j.1) A_adj) :
    (∫ x in W.Δ, x * typeILinearForm W.u A_adj x * typeIILinearForm W.v B x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_adj x * typeIILinearForm W.v B_fwd x ∂W.w) =
      ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (polyCoeffInt (B (π_t k)) ((m (π_t k) : ℤ) - 1) *
          ∫ x in W.Δ, x ^ (m (π_t k)) * typeILinearForm W.u A_adj x * W.v (π_t k) x ∂W.w) /
        (polyCoeffInt (B_fwd (π_t j)) (m (π_t j) : ℤ) *
          ∫ x in W.Δ, x ^ (m (π_t j)) * typeILinearForm W.u A_adj x * W.v (π_t j) x ∂W.w) := by
  have hj_mod : ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  have hm_adj : m + chainStepVec π_t (j.1 + 1) =
      (m + chainStepVec π_t j.1) + stdMultiIndex q (π_t j) := by
    rw [chainStepVec_succ hq π_t j.1, hj_mod, add_assoc]
  have hmj_eq : (m + chainStepVec π_t j.1) (π_t j) = m (π_t j) := by
    simp [chainStepVec_apply_of_pos hq, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2]
  have hden_eq : ∫ x in W.Δ, typeILinearForm W.u A_adj x * typeIILinearForm W.v B_fwd x ∂W.w =
      polyCoeffInt (B_fwd (π_t j)) (m (π_t j) : ℤ) *
        ∫ x in W.Δ, x ^ (m (π_t j)) * typeILinearForm W.u A_adj x * W.v (π_t j) x ∂W.w := by
    rw [mixed_biorthogonality_pivot_right W hA_adj hB_fwd (π_t j) hm_adj, hmj_eq,
      polyCoeffInt_natCast]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hnum_eq : ∫ x in W.Δ, x * typeILinearForm W.u A_adj x * typeIILinearForm W.v B x ∂W.w =
      ∑ k ∈ Finset.univ.filter (j ≤ ·),
        polyCoeffInt (B (π_t k)) ((m (π_t k) : ℤ) - 1) *
          ∫ x in W.Δ, x ^ (m (π_t k)) * typeILinearForm W.u A_adj x * W.v (π_t k) x ∂W.w := by
    rw [integral_x_mul_eq_sum_typeI_moments W A_adj hB, ← Equiv.sum_comp π_t]
    have hterm : ∀ k : Fin q,
        (∑ l ∈ range (m (π_t k)), (B (π_t k)).coeff l *
            ∫ x in W.Δ, x ^ (l + 1) * typeILinearForm W.u A_adj x * W.v (π_t k) x ∂W.w) =
          if j ≤ k then polyCoeffInt (B (π_t k)) ((m (π_t k) : ℤ) - 1) *
            ∫ x in W.Δ, x ^ (m (π_t k)) * typeILinearForm W.u A_adj x * W.v (π_t k) x ∂W.w
          else 0 := fun k ↦ by
      by_cases hjk : j ≤ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
        have hmk : (m + chainStepVec π_t j.1) (π_t k) = m (π_t k) := by
          simp [chainStepVec_apply_of_pos hq, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2,
            not_lt.mpr hjk]
        exact sum_range_top_of_vanish_below (B (π_t k))
          (fun d ↦ ∫ x in W.Δ, x ^ d * typeILinearForm W.u A_adj x * W.v (π_t k) x ∂W.w)
          (m (π_t k)) fun l hl ↦ hA_adj.2 (π_t k) (l + 1) (by omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
        have hmk : (m + chainStepVec π_t j.1) (π_t k) = m (π_t k) + 1 := by
          simp [chainStepVec_apply_of_pos hq, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2,
            lt_of_not_ge hjk]
        exact Finset.sum_eq_zero fun l hl ↦ by
          rw [hA_adj.2 (π_t k) (l + 1) (by rw [hmk]; simp at hl; omega), mul_zero]
    simp_rw [hterm]; rw [Finset.sum_ite]; simp
  rw [hnum_eq, hden_eq, Finset.sum_div]

/-- Type-II coefficient and Type-I moment expansion of the diagonal recurrence integral quotient. -/
theorem recurrence_diag_eq_sum_moments_typeII {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_fs : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hm1 : chainStepVec π_ft 1 ≤ m) {B : Fin q → ℝ[X]} {A_diag : Fin p → ℝ[X]}
    (hB : HasMixedDegreeBound m B)
    (hA_diag : IsRankOneTypeI W (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1) A_diag)
    (hA_diag_ne : A_diag ≠ 0) :
    let h₀ : Fin q := π_ft ⟨0, hq⟩
    (∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w) =
      (∑ k : Fin q,
        (polyCoeffInt (B k) ((m k : ℤ) - 1) / polyCoeffInt (B h₀) ((m h₀ : ℤ) - 1)) *
          ((∫ x in W.Δ, x ^ (m k) * typeILinearForm W.u A_diag x * W.v k x ∂W.w) /
            (∫ x in W.Δ, x ^ (m h₀ - 1) * typeILinearForm W.u A_diag x * W.v h₀ x ∂W.w))) +
      polyCoeffInt (B h₀) ((m h₀ : ℤ) - 2) / polyCoeffInt (B h₀) ((m h₀ : ℤ) - 1) := by
  intro h₀
  have hm_adj : m = (m - chainStepVec π_ft 1) + stdMultiIndex q h₀ := by
    ext r; have h1 := congrFun (chainStepVec_one hq π_ft) r; have hr := hm1 r
    simp only [Pi.sub_apply, Pi.add_apply, h1, h₀] at hr ⊢; omega
  have hmh₀_pos : 0 < m h₀ := by
    have hr := hm1 h₀; rwa [chainStepVec_one hq π_ft, stdMultiIndex_apply_self] at hr
  have hm0_h₀ : (m - chainStepVec π_ft 1) h₀ = m h₀ - 1 := by simp [chainStepVec_one hq π_ft, h₀]
  have hmod_A : multiIndexModulus (n + chainStepVec π_fs 1) =
      multiIndexModulus (m - chainStepVec π_ft 1) + 1 := by
    obtain ⟨hsub1, hsub2⟩ := multiIndexModulus_sub_chainStepVec hq hm1
    rw [multiIndexModulus_add_chainStepVec hp, hsub1]; omega
  have hmom_ne : ∫ x in W.Δ, x ^ (m h₀ - 1) * typeILinearForm W.u A_diag x * W.v h₀ x ∂W.w ≠ 0 := by
    have hne := isRankOneTypeI_next_moment_ne_zero hAT hmod_A hA_diag hA_diag_ne h₀
    rw [hm0_h₀] at hne
    exact fun h0 ↦ hne ((integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).trans h0)
  have hden_eq : ∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w =
      polyCoeffInt (B h₀) ((m h₀ : ℤ) - 1) *
        ∫ x in W.Δ, x ^ (m h₀ - 1) * typeILinearForm W.u A_diag x * W.v h₀ x ∂W.w := by
    rw [mixed_biorthogonality_pivot_right W hA_diag hB h₀ hm_adj, hm0_h₀,
      polyCoeffInt_natCast_sub_one _ hmh₀_pos]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hnum_eq : ∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w =
      (∑ k : Fin q, polyCoeffInt (B k) ((m k : ℤ) - 1) *
        ∫ x in W.Δ, x ^ (m k) * typeILinearForm W.u A_diag x * W.v k x ∂W.w) +
      polyCoeffInt (B h₀) ((m h₀ : ℤ) - 2) *
        ∫ x in W.Δ, x ^ (m h₀ - 1) * typeILinearForm W.u A_diag x * W.v h₀ x ∂W.w := by
    rw [integral_x_mul_eq_sum_typeI_moments W A_diag hB]
    have hterm : ∀ k : Fin q,
        (∑ l ∈ range (m k), (B k).coeff l *
            ∫ x in W.Δ, x ^ (l + 1) * typeILinearForm W.u A_diag x * W.v k x ∂W.w) =
          polyCoeffInt (B k) ((m k : ℤ) - 1) *
            (∫ x in W.Δ, x ^ (m k) * typeILinearForm W.u A_diag x * W.v k x ∂W.w) +
          if k = h₀ then polyCoeffInt (B h₀) ((m h₀ : ℤ) - 2) *
            ∫ x in W.Δ, x ^ (m h₀ - 1) * typeILinearForm W.u A_diag x * W.v h₀ x ∂W.w
          else 0 := fun k ↦ by
      by_cases hk : k = h₀
      · rw [hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmh₀_pos) with hm1_eq | hm2_le
        · rw [← hm1_eq]; simp [polyCoeffInt]
        · have hc1 := polyCoeffInt_natCast_sub_one (B h₀) hmh₀_pos
          have hc2 := polyCoeffInt_natCast_sub_two (B h₀) hm2_le
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2_le
          have hd' : m h₀ = d + 2 := by omega
          rw [hd', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl ↦ by
            rw [hA_diag.2 h₀ (l + 1) (by rw [hm0_h₀, hd']; simp at hl; omega), mul_zero]), zero_add]
          rw [hd'] at hc1 hc2
          have hsub1 : d + 2 - 1 = d + 1 := rfl
          have hsub2 : d + 2 - 2 = d := rfl
          rw [hsub1] at hc1 ⊢; rw [hsub2] at hc2; rw [hc1, hc2]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, add_zero]
        have hmk : (m - chainStepVec π_ft 1) k = m k := by
          rw [Pi.sub_apply, chainStepVec_one hq π_ft, stdMultiIndex_apply_of_ne hk, Nat.sub_zero]
        exact sum_range_top_of_vanish_below (B k)
          (fun d ↦ ∫ x in W.Δ, x ^ d * typeILinearForm W.u A_diag x * W.v k x ∂W.w)
          (m k) fun l hl ↦ hA_diag.2 k (l + 1) (by omega)
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  rw [hnum_eq, hden_eq, add_div, Finset.sum_div]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_div_mul_comm])
    (mul_div_mul_right _ _ hmom_ne)

/-- Type-I coefficient and Type-II moment expansion of the diagonal recurrence integral quotient. -/
theorem recurrence_diag_eq_sum_moments_typeI {p q : ℕ} {W : RankOneWeightSystem p q} {S : Set ℝ}
    (hAT : AdmissibleATMeasure W S) (hp : 0 < p) (hq : 0 < q)
    (π_fs : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hm1 : chainStepVec π_ft 1 ≤ m) {B : Fin q → ℝ[X]} {A_diag : Fin p → ℝ[X]}
    (hB : IsRankOneTypeII W n m B)
    (hA_diag : IsRankOneTypeI W (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1) A_diag)
    (hA_diag_ne : A_diag ≠ 0) :
    let g₀ : Fin p := π_fs ⟨0, hp⟩
    (∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w) =
      (∑ k : Fin p,
        (polyCoeffInt (A_diag k) ((n k : ℤ) - 1) / polyCoeffInt (A_diag g₀) (n g₀ : ℤ)) *
          ((∫ x in W.Δ, x ^ (n k) * typeIILinearForm W.v B x * W.u k x ∂W.w) /
            (∫ x in W.Δ, x ^ (n g₀) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w))) +
      (∫ x in W.Δ, x ^ (n g₀ + 1) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w) /
        (∫ x in W.Δ, x ^ (n g₀) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w) := by
  intro g₀
  have hn_adj : n + chainStepVec π_fs 1 = n + stdMultiIndex p g₀ := by rw [chainStepVec_one hp π_fs]
  have hmod_A : multiIndexModulus (n + chainStepVec π_fs 1) =
      multiIndexModulus (m - chainStepVec π_ft 1) + 1 := by
    obtain ⟨hsub1, hsub2⟩ := multiIndexModulus_sub_chainStepVec hq hm1
    rw [multiIndexModulus_add_chainStepVec hp, hsub1]; omega
  have hcoeff_ne : polyCoeffInt (A_diag g₀) (n g₀ : ℤ) ≠ 0 := by
    rw [polyCoeffInt_natCast]
    have hpos : 0 < (n + chainStepVec π_fs 1) g₀ := by
      rw [hn_adj, Pi.add_apply, stdMultiIndex_apply_self]; omega
    have hpred : (n + chainStepVec π_fs 1) g₀ - 1 = n g₀ := by
      rw [hn_adj, Pi.add_apply, stdMultiIndex_apply_self]; omega
    rw [← hpred]; exact isRankOneTypeI_coeff_pred_ne_zero hAT hmod_A hA_diag hA_diag_ne hpos
  have hden_eq : ∫ x in W.Δ, typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w =
      polyCoeffInt (A_diag g₀) (n g₀ : ℤ) *
        ∫ x in W.Δ, x ^ (n g₀) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w := by
    rw [mixed_biorthogonality_pivot_left W hA_diag.1 hB g₀ hn_adj, polyCoeffInt_natCast]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hnum_eq : ∫ x in W.Δ, x * typeILinearForm W.u A_diag x * typeIILinearForm W.v B x ∂W.w =
      (∑ k : Fin p, polyCoeffInt (A_diag k) ((n k : ℤ) - 1) *
        ∫ x in W.Δ, x ^ (n k) * typeIILinearForm W.v B x * W.u k x ∂W.w) +
      polyCoeffInt (A_diag g₀) (n g₀ : ℤ) *
        ∫ x in W.Δ, x ^ (n g₀ + 1) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w := by
    rw [integral_x_mul_eq_sum_typeII_moments W hA_diag.1 B]
    have hterm : ∀ k : Fin p,
        (∑ l ∈ range ((n + chainStepVec π_fs 1) k), (A_diag k).coeff l *
            ∫ x in W.Δ, x ^ (l + 1) * typeIILinearForm W.v B x * W.u k x ∂W.w) =
          polyCoeffInt (A_diag k) ((n k : ℤ) - 1) *
            (∫ x in W.Δ, x ^ (n k) * typeIILinearForm W.v B x * W.u k x ∂W.w) +
          if k = g₀ then polyCoeffInt (A_diag g₀) (n g₀ : ℤ) *
            ∫ x in W.Δ, x ^ (n g₀ + 1) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w
          else 0 := fun k ↦ by
      by_cases hk : k = g₀
      · rw [hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [show (n + chainStepVec π_fs 1) g₀ = n g₀ + 1 by
          rw [hn_adj, Pi.add_apply, stdMultiIndex_apply_self],
          Finset.sum_range_succ, polyCoeffInt_natCast]
        have hsum := sum_range_top_of_vanish_below (A_diag g₀)
          (fun d ↦ ∫ x in W.Δ, x ^ d * typeIILinearForm W.v B x * W.u g₀ x ∂W.w)
          (n g₀) fun l hl ↦ hB.2 g₀ (l + 1) hl
        exact congrArg (· + (A_diag g₀).coeff (n g₀) *
          ∫ x in W.Δ, x ^ (n g₀ + 1) * typeIILinearForm W.v B x * W.u g₀ x ∂W.w) hsum
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, add_zero,
            show (n + chainStepVec π_fs 1) k = n k by
              rw [hn_adj, Pi.add_apply, stdMultiIndex_apply_of_ne hk, add_zero]]
        exact sum_range_top_of_vanish_below (A_diag k)
          (fun d ↦ ∫ x in W.Δ, x ^ d * typeIILinearForm W.v B x * W.u k x ∂W.w)
          (n k) fun l hl ↦ hB.2 k (l + 1) hl
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  rw [hnum_eq, hden_eq, add_div, Finset.sum_div]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_div_mul_comm])
    (mul_div_mul_left _ _ hcoeff_ne)

/-- Polynomial-coefficient and moment-sum rewrite of the backward Type-II recurrence integral
quotient. -/
theorem recurrence_backward_eq_sum_moments {p q : ℕ} (W : RankOneWeightSystem p q) (hp : 0 < p)
    (π_s : Equiv.Perm (Fin p)) {n : Fin p → ℕ} {m m_bwd : Fin q → ℕ} (i : Fin p)
    (hs_le : chainStepVec π_s (i.1 + 1) ≤ n)
    {B B_bwd : Fin q → ℝ[X]} {A_adj : Fin p → ℝ[X]}
    (hB : IsRankOneTypeII W n m B)
    (hB_bwd : IsRankOneTypeII W (n - chainStepVec π_s (i.1 + 1)) m_bwd B_bwd)
    (hA_adj : HasMixedDegreeBound (n - chainStepVec π_s i.1) A_adj) :
    (∫ x in W.Δ, x * typeILinearForm W.u A_adj x * typeIILinearForm W.v B x ∂W.w) /
        (∫ x in W.Δ, typeILinearForm W.u A_adj x * typeIILinearForm W.v B_bwd x ∂W.w) =
      ∑ k ∈ Finset.univ.filter (i ≤ ·),
        (polyCoeffInt (A_adj (π_s k)) ((n (π_s k) : ℤ) - 1) *
          ∫ x in W.Δ, x ^ (n (π_s k)) * typeIILinearForm W.v B x * W.u (π_s k) x ∂W.w) /
        (polyCoeffInt (A_adj (π_s i)) ((n (π_s i) : ℤ) - 1) *
          ∫ x in W.Δ, x ^ (n (π_s i) - 1) * typeIILinearForm W.v B_bwd x * W.u (π_s i) x ∂W.w) := by
  have hi_mod : ⟨i.1 % p, Nat.mod_lt i.1 hp⟩ = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  have hn_adj : n - chainStepVec π_s i.1 =
      (n - chainStepVec π_s (i.1 + 1)) + stdMultiIndex p (π_s i) := by
    simpa [hi_mod] using sub_chainStepVec_eq_add_stdMultiIndex hp hs_le
  have hni_pos : 0 < n (π_s i) := by
    have hstep := congrFun (chainStepVec_succ hp π_s i.1) (π_s i); rw [hi_mod] at hstep
    have hle := hs_le (π_s i); simp only [hstep, Pi.add_apply, stdMultiIndex_apply_self] at hle
    omega
  have hnB_i : (n - chainStepVec π_s (i.1 + 1)) (π_s i) = n (π_s i) - 1 := by
    have hstep := congrFun (chainStepVec_succ hp π_s i.1) (π_s i); rw [hi_mod] at hstep
    have h0 : chainStepVec π_s i.1 (π_s i) = 0 := by
      simp [chainStepVec_apply_of_pos hp, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
    simp [hstep, h0]
  have hden_eq : ∫ x in W.Δ, typeILinearForm W.u A_adj x * typeIILinearForm W.v B_bwd x ∂W.w =
      polyCoeffInt (A_adj (π_s i)) ((n (π_s i) : ℤ) - 1) *
        ∫ x in W.Δ, x ^ (n (π_s i) - 1) * typeIILinearForm W.v B_bwd x * W.u (π_s i) x ∂W.w := by
    rw [mixed_biorthogonality_pivot_left W hA_adj hB_bwd (π_s i) hn_adj, hnB_i,
      polyCoeffInt_natCast_sub_one _ hni_pos]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hnum_eq : ∫ x in W.Δ, x * typeILinearForm W.u A_adj x * typeIILinearForm W.v B x ∂W.w =
      ∑ k ∈ Finset.univ.filter (i ≤ ·),
        polyCoeffInt (A_adj (π_s k)) ((n (π_s k) : ℤ) - 1) *
          ∫ x in W.Δ, x ^ (n (π_s k)) * typeIILinearForm W.v B x * W.u (π_s k) x ∂W.w := by
    rw [integral_x_mul_eq_sum_typeII_moments W hA_adj B, ← Equiv.sum_comp π_s]
    have hterm : ∀ k : Fin p,
        (∑ l ∈ range ((n - chainStepVec π_s i.1) (π_s k)), (A_adj (π_s k)).coeff l *
            ∫ x in W.Δ, x ^ (l + 1) * typeIILinearForm W.v B x * W.u (π_s k) x ∂W.w) =
          if i ≤ k then polyCoeffInt (A_adj (π_s k)) ((n (π_s k) : ℤ) - 1) *
            ∫ x in W.Δ, x ^ (n (π_s k)) * typeIILinearForm W.v B x * W.u (π_s k) x ∂W.w
          else 0 := fun k ↦ by
      by_cases hik : i ≤ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h]
        have hnk : (n - chainStepVec π_s i.1) (π_s k) = n (π_s k) := by
          simp [chainStepVec_apply_of_pos hp, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2,
            not_lt.mpr hik]
        rw [hnk]
        exact sum_range_top_of_vanish_below (A_adj (π_s k))
          (fun d ↦ ∫ x in W.Δ, x ^ d * typeIILinearForm W.v B x * W.u (π_s k) x ∂W.w)
          (n (π_s k)) fun l hl ↦ hB.2 (π_s k) (l + 1) hl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]
        have hlt : k.1 < i.1 := lt_of_not_ge hik
        have hnk : (n - chainStepVec π_s i.1) (π_s k) = n (π_s k) - 1 := by
          simp [chainStepVec_apply_of_pos hp, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, hlt]
        have hnk_pos : 1 ≤ n (π_s k) := by
          have h1 : chainStepVec π_s i.1 (π_s k) = 1 := by
            simp [chainStepVec_apply_of_pos hp, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, hlt]
          exact h1 ▸ (chainStepVec_mono π_s (Nat.le_succ _) (π_s k)).trans (hs_le (π_s k))
        rw [hnk]; exact Finset.sum_eq_zero fun l hl ↦ by
          rw [hB.2 (π_s k) (l + 1) (by simp at hl; omega), mul_zero]
    simp_rw [hterm]; rw [Finset.sum_ite]; simp
  rw [hnum_eq, hden_eq, Finset.sum_div]

end GeneralMixedRecurrences

end Papers.arxiv_2609_07678

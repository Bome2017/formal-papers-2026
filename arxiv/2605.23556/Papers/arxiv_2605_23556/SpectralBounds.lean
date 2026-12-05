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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2605_23556.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Spectral Bound on Margin Complexity and Applications to `S_{n,k}` and `I_n`

Formalization of `thm:spectralboundonmargincomplexity`, `cor:sqrtkmargin`, and the identity
matrix corollary from Bangachev, Bresler, Kogan, and Polyanskiy ("Is Dimensionality a Barrier for
Retrieval Models?", `arXiv:2605.23556v1`), proved under standard Lean axioms:

1. `IsSignCompatibleNormalized`: sign-compatible `ℓ₁`-normalized dual matrix predicate.
2. `unrestrictedMargin_le_l2OpNorm_mul_sqrt` and `unrestrictedMargin_le_spectral_inf`: spectral
   upper bound `m^{rd}(+∞, A) ≤ inf ‖J‖_op * √(N * n)`.
3. `unrestrictedMargin_kSubset_upper`, `unrestrictedMargin_kSubset_upper_half`,
   `unrestrictedMargin_kSubset_lower`, and `tendsto_two_mul_sqrt_mul_unrestrictedMargin_kSubset`:
   sharp upper and lower bounds and `1 / (2 * √k)` asymptotics for `kSubsetIncidenceMatrix n k`.
4. `unrestrictedMargin_one_le` (`2 ≤ n`) and `unrestrictedMargin_one_fin1_counterexample` (`n = 1`
   counterexample showing `n ≥ 2` is necessary for the `n / (3n - 4)` bound).
-/

public section

namespace Papers.arxiv_2605_23556

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ## 1. Spectral Bound on Margin Complexity (`thm:spectralboundonmargincomplexity`) -/

section SpectralBound

/-- A matrix `J` is sign-compatible with `A` and `ℓ₁`-normalized if `J j i ≥ 0` when
`A j i = 1`, `J j i ≤ 0` when `A j i = 0`, and `∑ j, ∑ i, |J j i| = 1`. -/
def IsSignCompatibleNormalized {N n : ℕ} (A J : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  (∀ j i, A j i = 1 → 0 ≤ J j i) ∧ (∀ j i, A j i = 0 → J j i ≤ 0) ∧
    ∑ j : Fin N, ∑ i : Fin n, |J j i| = 1

/-- Definitional unfolding of `IsSignCompatibleNormalized`. -/
theorem isSignCompatibleNormalized_def {N n : ℕ} (A J : Matrix (Fin N) (Fin n) ℝ) :
    IsSignCompatibleNormalized A J ↔
      (∀ j i, A j i = 1 → 0 ≤ J j i) ∧ (∀ j i, A j i = 0 → J j i ≤ 0) ∧
        ∑ j : Fin N, ∑ i : Fin n, |J j i| = 1 := Iff.rfl

/-- Characterization of `IsSignCompatibleNormalized`. -/
@[simp, grind =] theorem isSignCompatibleNormalized_iff {N n : ℕ}
    (A J : Matrix (Fin N) (Fin n) ℝ) :
    IsSignCompatibleNormalized A J ↔
      (∀ j i, A j i = 1 → 0 ≤ J j i) ∧ (∀ j i, A j i = 0 → J j i ≤ 0) ∧
        ∑ j : Fin N, ∑ i : Fin n, |J j i| = 1 := Iff.rfl

private lemma l2_opNorm_pos_of_isSignCompatibleNormalized {N n : ℕ}
    {A J : Matrix (Fin N) (Fin n) ℝ} (hJ : IsSignCompatibleNormalized A J) :
    0 < ‖J‖ := by
  by_contra hle
  push Not at hle
  have h0 : ‖J‖ = 0 := le_antisymm hle (norm_nonneg J)
  have hJ0 : J = 0 := norm_eq_zero.mp h0
  have hsum := hJ.2.2
  rw [hJ0] at hsum
  simp at hsum

/-- **Spectral bound (pointwise form, `thm:spectralboundonmargincomplexity`)**: for every nonempty
binary matrix `A` and sign-compatible `ℓ₁`-normalized matrix `J`,
`unrestrictedMargin A ≤ ‖J‖ * √(N * n)`. -/
theorem unrestrictedMargin_le_l2OpNorm_mul_sqrt {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A)
    {J : Matrix (Fin N) (Fin n) ℝ} (hJ : IsSignCompatibleNormalized A J) :
    unrestrictedMargin A ≤ ‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ)) := by
  have hUV_ex := exists_isMarginEmbedding_unrestrictedMargin hN hn hA
  rw [hasMarginEmbedding_iff] at hUV_ex
  rcases hUV_ex with ⟨U, V, hUV⟩
  set m : ℝ := unrestrictedMargin A
  have hUV_props := (isMarginEmbedding_iff A m 0 U V).mp hUV
  have hA_props := (isBinaryMatrix_iff A).mp hA
  let w : Fin N → EuclideanSpace ℝ (Fin n) := fun j ↦ ∑ i : Fin n, J j i • V i
  have hm_inner : m ≤ ∑ j : Fin N, ⟪U j, w j⟫_ℝ := by
    have hterm : ∀ j : Fin N, ∀ i : Fin n, m * |J j i| ≤ J j i * ⟪U j, V i⟫_ℝ := by
      intro j i
      rcases hA_props j i with h0 | h1
      · have hJ0 : J j i ≤ 0 := hJ.2.1 j i h0
        have hinn : ⟪U j, V i⟫_ℝ ≤ -m := by simpa using (hUV_props.2.2.2 j i).2 h0
        rw [abs_of_nonpos hJ0]
        nlinarith
      · have hJ1 : 0 ≤ J j i := hJ.1 j i h1
        have hinn : m ≤ ⟪U j, V i⟫_ℝ := by simpa using (hUV_props.2.2.2 j i).1 h1
        rw [abs_of_nonneg hJ1]
        nlinarith
    have hsum : ∑ j : Fin N, ∑ i : Fin n, m * |J j i| ≤
        ∑ j : Fin N, ∑ i : Fin n, J j i * ⟪U j, V i⟫_ℝ :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm j i
    have hlhs : ∑ j : Fin N, ∑ i : Fin n, m * |J j i| = m := by
      simp_rw [← Finset.mul_sum, hJ.2.2, mul_one]
    have hrhs : ∑ j : Fin N, ∑ i : Fin n, J j i * ⟪U j, V i⟫_ℝ =
        ∑ j : Fin N, ⟪U j, w j⟫_ℝ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right]
    linarith
  have hw_norm_sq : ∑ j : Fin N, ‖w j‖ ^ 2 ≤ ‖J‖ ^ 2 * (n : ℝ) := by
    have hcoord : ∀ j : Fin N, ‖w j‖ ^ 2 = ∑ l : Fin n, ((w j).ofLp l) ^ 2 :=
      fun j ↦ EuclideanSpace.real_norm_sq_eq (w j)
    have hlhs : ∑ j : Fin N, ‖w j‖ ^ 2 = ∑ l : Fin n, ∑ j : Fin N, ((w j).ofLp l) ^ 2 := by
      simp_rw [hcoord]
      exact Finset.sum_comm
    have hl_le : ∀ l : Fin n,
        ∑ j : Fin N, ((w j).ofLp l) ^ 2 ≤ ‖J‖ ^ 2 * ∑ i : Fin n, ((V i).ofLp l) ^ 2 := by
      intro l
      let v_l : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (V i).ofLp l
      have hmul : ∀ j : Fin N, (w j).ofLp l = (J *ᵥ v_l.ofLp) j := by
        intro j
        dsimp only [w, v_l]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have hsq_eq : ∑ j : Fin N, ((w j).ofLp l) ^ 2 =
          ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (J *ᵥ v_l)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hmul j]
        rfl
      have hop := Matrix.l2_opNorm_mulVec J v_l
      have hop_sq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (J *ᵥ v_l)‖ ^ 2 ≤
          ‖J‖ ^ 2 * ‖v_l‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hop 2
        simpa [mul_pow] using this
      have hvl_sq : ‖v_l‖ ^ 2 = ∑ i : Fin n, ((V i).ofLp l) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin N, ((w j).ofLp l) ^ 2
          = ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (J *ᵥ v_l)‖ ^ 2 := hsq_eq
        _ ≤ ‖J‖ ^ 2 * ‖v_l‖ ^ 2 := hop_sq
        _ = ‖J‖ ^ 2 * ∑ i : Fin n, ((V i).ofLp l) ^ 2 := by rw [hvl_sq]
    have hrhs : ∑ l : Fin n, ‖J‖ ^ 2 * ∑ i : Fin n, ((V i).ofLp l) ^ 2 = ‖J‖ ^ 2 * (n : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hV_sum : ∑ i : Fin n, ∑ l : Fin n, ((V i).ofLp l) ^ 2 = (n : ℝ) := by
        have hVi : ∀ i : Fin n, ∑ l : Fin n, ((V i).ofLp l) ^ 2 = 1 := fun i ↦ by
          rw [← EuclideanSpace.real_norm_sq_eq (V i), hUV_props.2.2.1 i, one_pow]
        simp [hVi]
      rw [hV_sum]
    rw [hlhs]
    exact (Finset.sum_le_sum fun l _ ↦ hl_le l).trans_eq hrhs
  have hJ_pos : 0 < ‖J‖ := l2_opNorm_pos_of_isSignCompatibleNormalized hJ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let α : ℝ := Real.sqrt ((N : ℝ) / ((n : ℝ) * ‖J‖ ^ 2))
  have hα_pos : 0 < α :=
    Real.sqrt_pos.mpr (div_pos hN_pos (mul_pos hn_pos (sq_pos_of_pos hJ_pos)))
  have hα_sq : α ^ 2 * (‖J‖ ^ 2 * (n : ℝ)) = (N : ℝ) := by
    dsimp [α]
    rw [Real.sq_sqrt (div_nonneg hN_pos.le (by positivity))]
    field_simp [hn_pos.ne', hJ_pos.ne']
  have hexpand : 0 ≤ ∑ j : Fin N, ‖U j - α • w j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hquad : ∑ j : Fin N, ‖U j - α • w j‖ ^ 2 =
      (N : ℝ) - 2 * α * ∑ j : Fin N, ⟪U j, w j⟫_ℝ + α ^ 2 * ∑ j : Fin N, ‖w j‖ ^ 2 := by
    have hterm : ∀ j : Fin N, ‖U j - α • w j‖ ^ 2 =
        1 - 2 * α * ⟪U j, w j⟫_ℝ + α ^ 2 * ‖w j‖ ^ 2 := fun j ↦ by
      rw [norm_sub_sq_real, hUV_props.2.1 j, one_pow, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hα_pos.le, mul_pow]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have h2αm : 2 * α * m ≤ 2 * (N : ℝ) := by
    have h1 : 2 * α * m ≤ 2 * α * ∑ j : Fin N, ⟪U j, w j⟫_ℝ :=
      mul_le_mul_of_nonneg_left hm_inner (by positivity)
    have h2 : α ^ 2 * ∑ j : Fin N, ‖w j‖ ^ 2 ≤ α ^ 2 * (‖J‖ ^ 2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hw_norm_sq (sq_nonneg α)
    linarith
  have hm_le_div : m ≤ (N : ℝ) / α := (le_div_iff₀ hα_pos).mpr (by linarith)
  have hdiv_eq : (N : ℝ) / α = ‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ)) := by
    rw [div_eq_iff hα_pos.ne']
    symm
    dsimp [α]
    calc ‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ)) * Real.sqrt ((N : ℝ) / ((n : ℝ) * ‖J‖ ^ 2))
        = ‖J‖ * Real.sqrt (((N : ℝ) * (n : ℝ)) * ((N : ℝ) / ((n : ℝ) * ‖J‖ ^ 2))) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      _ = ‖J‖ * Real.sqrt (((N : ℝ) / ‖J‖) ^ 2) := by
          congr 2
          field_simp [hn_pos.ne', hJ_pos.ne']
      _ = ‖J‖ * ((N : ℝ) / ‖J‖) := by rw [Real.sqrt_sq (div_nonneg hN_pos.le hJ_pos.le)]
      _ = (N : ℝ) := mul_div_cancel₀ _ hJ_pos.ne'
  linarith

/-- Nonemptiness of the feasible spectral bound set for nonempty matrices. -/
theorem spectralMarginSet_nonempty {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (A : Matrix (Fin N) (Fin n) ℝ) :
    ({r : ℝ | ∃ J : Matrix (Fin N) (Fin n) ℝ,
      IsSignCompatibleNormalized A J ∧ r = ‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ))}).Nonempty := by
  let j0 : Fin N := ⟨0, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let s0 : ℝ := entrySign A j0 i0
  let J : Matrix (Fin N) (Fin n) ℝ := fun j i ↦ if j = j0 ∧ i = i0 then s0 else 0
  refine ⟨‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ)), J, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro j i h1
    by_cases hij : j = j0 ∧ i = i0
    · rcases hij with ⟨rfl, rfl⟩
      simp [J, s0, entrySign_of_eq_one h1]
    · simp [J, hij]
  · intro j i h0
    by_cases hij : j = j0 ∧ i = i0
    · rcases hij with ⟨rfl, rfl⟩
      simp [J, s0, entrySign_of_eq_zero h0]
    · simp [J, hij]
  · have hinner : ∀ j : Fin N, ∑ i : Fin n, |J j i| = if j = j0 then 1 else 0 := by
      intro j
      by_cases hj : j = j0
      · rw [hj]
        have hsum : ∑ i : Fin n, |J j0 i| = |s0| := by
          calc ∑ i : Fin n, |J j0 i| = ∑ i : Fin n, if i = i0 then |s0| else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = i0 <;> simp [J, hi]
            _ = |s0| := by simp
        simp [hsum, s0]
      · simp [J, hj]
    simp_rw [hinner]
    simp

/-- The feasible spectral bound set is bounded below by `0`. -/
theorem spectralMarginSet_bddBelow {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    BddBelow {r : ℝ | ∃ J : Matrix (Fin N) (Fin n) ℝ,
      IsSignCompatibleNormalized A J ∧ r = ‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ))} :=
  ⟨0, by rintro r ⟨J, _, rfl⟩; positivity⟩

/-- **Spectral bound on margin complexity (`thm:spectralboundonmargincomplexity`)**:
for any nonempty binary matrix `A`, `unrestrictedMargin A ≤ sInf {‖J‖ * √(N * n) | ...}`. -/
theorem unrestrictedMargin_le_spectral_inf {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A) :
    unrestrictedMargin A ≤
      sInf {r : ℝ | ∃ J : Matrix (Fin N) (Fin n) ℝ,
        IsSignCompatibleNormalized A J ∧ r = ‖J‖ * Real.sqrt ((N : ℝ) * (n : ℝ))} := by
  refine le_csInf (spectralMarginSet_nonempty hN hn A) ?_
  rintro r ⟨J, hJ, rfl⟩
  exact unrestrictedMargin_le_l2OpNorm_mul_sqrt hN hn hA hJ

end SpectralBound

/-! ## 2. Margin Complexity of `kSubsetIncidenceMatrix` (`cor:sqrtkmargin`) -/

section KSubsetMargin

private lemma card_filter_mem_kSubsetEquiv (n k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    (Finset.univ.filter fun j : Fin (Nat.choose n k) ↦
      i ∈ (kSubsetEquiv n k j).1).card = (n - 1).choose (k - 1) := by
  let S_lhs := Finset.univ.filter fun j : Fin (Nat.choose n k) ↦ i ∈ (kSubsetEquiv n k j).1
  let S_rhs := (Finset.univ.erase i).powersetCard (k - 1)
  have hbij : S_lhs.card = S_rhs.card := by
    refine Finset.card_bij (fun j _ ↦ (kSubsetEquiv n k j).1.erase i) ?_ ?_ ?_
    · intro j hj
      simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S_rhs, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      refine ⟨fun x hx ↦ hx.1, ?_⟩
      rw [Finset.card_erase_of_mem hj, (kSubsetEquiv n k j).2]
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      apply (kSubsetEquiv n k).injective
      apply Subtype.ext
      rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
    · intro T hT
      simp only [S_rhs, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase,
        Finset.mem_univ, and_true] at hT
      have hi_not : i ∉ T := fun hi ↦ hT.1 hi rfl
      have hcard : (insert i T).card = k := by
        rw [Finset.card_insert_of_notMem hi_not, hT.2]
        omega
      refine ⟨(kSubsetEquiv n k).symm ⟨insert i T, hcard⟩, ?_, ?_⟩
      · simp [S_lhs]
      · simp [Finset.erase_insert hi_not]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

private lemma card_filter_mem_mem_kSubsetEquiv (n k : ℕ) (hk : 1 ≤ k) {i i' : Fin n}
    (hii' : i ≠ i') :
    (Finset.univ.filter fun j : Fin (Nat.choose n k) ↦
      i ∈ (kSubsetEquiv n k j).1 ∧ i' ∈ (kSubsetEquiv n k j).1).card =
      if k = 1 then 0 else (n - 2).choose (k - 2) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hi, hi'⟩
    have hsub : ({i, i'} : Finset (Fin n)) ⊆ (kSubsetEquiv n 1 j).1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : ({i, i'} : Finset (Fin n)).card ≤ (kSubsetEquiv n 1 j).1.card :=
      Finset.card_le_card hsub
    rw [Finset.card_pair hii', (kSubsetEquiv n 1 j).2] at hle
    omega
  · have hk2 : 2 ≤ k := by omega
    simp only [hk1, ↓reduceIte]
    let S_lhs := Finset.univ.filter fun j : Fin (Nat.choose n k) ↦
      i ∈ (kSubsetEquiv n k j).1 ∧ i' ∈ (kSubsetEquiv n k j).1
    let S_rhs := ((Finset.univ.erase i).erase i').powersetCard (k - 2)
    have hbij : S_lhs.card = S_rhs.card := by
      refine Finset.card_bij (fun j _ ↦ ((kSubsetEquiv n k j).1.erase i).erase i') ?_ ?_ ?_
      · intro j hj
        simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [S_rhs, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase,
          Finset.mem_univ, and_true]
        have hi'_mem : i' ∈ (kSubsetEquiv n k j).1.erase i :=
          Finset.mem_erase.mpr ⟨hii'.symm, hj.2⟩
        refine ⟨fun x hx ↦ ⟨hx.1, hx.2.1⟩, ?_⟩
        rw [Finset.card_erase_of_mem hi'_mem, Finset.card_erase_of_mem hj.1,
          (kSubsetEquiv n k j).2]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hi'₁ : i' ∈ (kSubsetEquiv n k j₁).1.erase i :=
          Finset.mem_erase.mpr ⟨hii'.symm, hj₁.2⟩
        have hi'₂ : i' ∈ (kSubsetEquiv n k j₂).1.erase i :=
          Finset.mem_erase.mpr ⟨hii'.symm, hj₂.2⟩
        apply (kSubsetEquiv n k).injective
        apply Subtype.ext
        rw [← Finset.insert_erase hj₁.1, ← Finset.insert_erase hj₂.1,
          ← Finset.insert_erase hi'₁, ← Finset.insert_erase hi'₂, heq]
      · intro T hT
        simp only [S_rhs, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase,
          Finset.mem_univ, and_true] at hT
        have hi'_not : i' ∉ T := fun h ↦ (hT.1 h).1 rfl
        have hi_not' : i ∉ insert i' T := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hii', fun h ↦ (hT.1 h).2 rfl⟩
        have hcard : (insert i (insert i' T)).card = k := by
          rw [Finset.card_insert_of_notMem hi_not', Finset.card_insert_of_notMem hi'_not, hT.2]
          omega
        refine ⟨(kSubsetEquiv n k).symm ⟨insert i (insert i' T), hcard⟩, ?_, ?_⟩
        · simp [S_lhs]
        · simp [Finset.erase_insert hi_not', Finset.erase_insert hi'_not]
    have hi'_mem_erase : i' ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi'_mem_erase,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      show n - 1 - 1 = n - 2 by omega]

private noncomputable def kSubsetSignMatrix (n k : ℕ) (y : ℝ) :
    Matrix (Fin (Nat.choose n k)) (Fin n) ℝ :=
  fun j i ↦
    if i ∈ (kSubsetEquiv n k j).1 then y / ((Nat.choose n k : ℝ) * (k : ℝ))
    else -(1 - y) / ((Nat.choose n k : ℝ) * ((n : ℝ) - (k : ℝ)))

private lemma isSignCompatibleNormalized_kSubsetSignMatrix {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    IsSignCompatibleNormalized (kSubsetIncidenceMatrix n k) (kSubsetSignMatrix n k y) := by
  have hN_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  refine ⟨fun j i h1 ↦ ?_, fun j i h0 ↦ ?_, ?_⟩
  · rw [kSubsetIncidenceMatrix_eq_one_iff] at h1
    dsimp [kSubsetSignMatrix]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    positivity
  · rw [kSubsetIncidenceMatrix_eq_zero_iff] at h0
    dsimp [kSubsetSignMatrix]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, neg_div, neg_nonpos]
    exact div_nonneg (sub_nonneg.mpr hy1) (by positivity)
  · have hrow : ∀ j : Fin (Nat.choose n k),
        ∑ i : Fin n, |kSubsetSignMatrix n k y j i| = (Nat.choose n k : ℝ)⁻¹ := by
      intro j
      let S := (kSubsetEquiv n k j).1
      have hS_card : S.card = k := (kSubsetEquiv n k j).2
      have hSc_card : (Finset.univ \ S).card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hS_card]
      have hsum_in : ∑ i ∈ S, |kSubsetSignMatrix n k y j i| = y / (Nat.choose n k : ℝ) := by
        have hconst : ∀ i ∈ S,
            |kSubsetSignMatrix n k y j i| = y / ((Nat.choose n k : ℝ) * (k : ℝ)) := by
          intro i hi
          dsimp [kSubsetSignMatrix]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, abs_of_nonneg (by positivity)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS_card, nsmul_eq_mul]
        field_simp [hN_pos.ne', hk_pos.ne']
      have hsum_out :
          ∑ i ∈ Finset.univ \ S, |kSubsetSignMatrix n k y j i| =
            (1 - y) / (Nat.choose n k : ℝ) := by
        have hconst : ∀ i ∈ Finset.univ \ S,
            |kSubsetSignMatrix n k y j i| =
              (1 - y) / ((Nat.choose n k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
          intro i hi
          have hi_not : i ∉ S := (Finset.mem_sdiff.mp hi).2
          dsimp [kSubsetSignMatrix]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_not, neg_div, abs_neg,
            abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSc_card, nsmul_eq_mul,
          Nat.cast_sub hkn.le]
        have hnk_ne : ((n : ℝ) - (k : ℝ)) ≠ 0 := hnk_pos.ne'
        set dnk : ℝ := (n : ℝ) - (k : ℝ)
        field_simp [hN_pos.ne', hnk_ne]
      calc ∑ i : Fin n, |kSubsetSignMatrix n k y j i|
          = ∑ i ∈ Finset.univ \ S, |kSubsetSignMatrix n k y j i| +
              ∑ i ∈ S, |kSubsetSignMatrix n k y j i| := by
            rw [← Finset.sum_sdiff (Finset.subset_univ S)]
        _ = (1 - y) / (Nat.choose n k : ℝ) + y / (Nat.choose n k : ℝ) := by
            rw [hsum_out, hsum_in]
        _ = (Nat.choose n k : ℝ)⁻¹ := by ring
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hN_pos.ne']

private lemma transpose_mul_kSubsetSignMatrix_apply {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (y : ℝ) (i i' : Fin n) :
    ((kSubsetSignMatrix n k y)ᵀ * kSubsetSignMatrix n k y) i i' =
      if i = i' then
        (y ^ 2 / (k : ℝ) + (1 - y) ^ 2 / ((n : ℝ) - (k : ℝ))) /
          ((Nat.choose n k : ℝ) * (n : ℝ))
      else
        ((2 * y - 1) ^ 2 - y ^ 2 / (k : ℝ) - (1 - y) ^ 2 / ((n : ℝ) - (k : ℝ))) /
          ((Nat.choose n k : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
  have hN_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set dnk : ℝ := (n : ℝ) - (k : ℝ)
  set dnm1 : ℝ := (n : ℝ) - 1
  have hnm1_pos : 0 < dnm1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    dsimp [dnm1]
    linarith
  have hnk_pos : 0 < dnk := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    dsimp [dnk]
    linarith
  let a : ℝ := y / ((Nat.choose n k : ℝ) * (k : ℝ))
  let b : ℝ := (1 - y) / ((Nat.choose n k : ℝ) * dnk)
  let A_fn : Fin (Nat.choose n k) → Fin n → ℝ :=
    fun j t ↦ if t ∈ (kSubsetEquiv n k j).1 then 1 else 0
  have hJ_eq : ∀ j t, kSubsetSignMatrix n k y j t = -b + (a + b) * A_fn j t := fun j t ↦ by
    dsimp [kSubsetSignMatrix, A_fn, a, b, dnk]
    by_cases ht : t ∈ (kSubsetEquiv n k j).1 <;> simp [ht]; ring
  have hsum_eq :
      ((kSubsetSignMatrix n k y)ᵀ * kSubsetSignMatrix n k y) i i' =
        (Nat.choose n k : ℝ) * b ^ 2 - b * (a + b) * (∑ j : Fin (Nat.choose n k), A_fn j i) -
          b * (a + b) * (∑ j : Fin (Nat.choose n k), A_fn j i') +
          (a + b) ^ 2 * (∑ j : Fin (Nat.choose n k), A_fn j i * A_fn j i') := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hJ_eq]
    have hterm : ∀ j : Fin (Nat.choose n k),
        (-b + (a + b) * A_fn j i) * (-b + (a + b) * A_fn j i') =
          b ^ 2 - b * (a + b) * A_fn j i - b * (a + b) * A_fn j i' +
            (a + b) ^ 2 * (A_fn j i * A_fn j i') := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_single : ∀ t : Fin n,
      ∑ j : Fin (Nat.choose n k), A_fn j t = ((n - 1).choose (k - 1) : ℝ) := by
    intro t
    have h := card_filter_mem_kSubsetEquiv n k hk t
    have hsum : ∑ j : Fin (Nat.choose n k), A_fn j t =
        ((Finset.univ.filter fun j : Fin (Nat.choose n k) ↦
          t ∈ (kSubsetEquiv n k j).1).card : ℝ) := by
      simp [A_fn]
    rw [hsum]
    exact_mod_cast h
  have hc1_eq :
      ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) / (n : ℝ) := by
    have hnat : (n - 1 + 1) * (n - 1).choose (k - 1) =
        (n - 1 + 1).choose (k - 1 + 1) * (k - 1 + 1) :=
      Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn_sub : n - 1 + 1 = n := by omega
    have hk_sub : k - 1 + 1 = k := by omega
    rw [hn_sub, hk_sub] at hnat
    have hreal : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (Nat.choose n k : ℝ) * (k : ℝ) := by
      exact_mod_cast hnat
    rw [eq_div_iff hn_pos.ne']
    linarith
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte]
    have hsum_sq :
        ∑ j : Fin (Nat.choose n k), A_fn j i * A_fn j i = ((n - 1).choose (k - 1) : ℝ) := by
      have hsq : ∀ j : Fin (Nat.choose n k), A_fn j i * A_fn j i = A_fn j i := fun j ↦ by
        dsimp [A_fn]; split_ifs <;> norm_num
      simp_rw [hsq, hsum_single]
    rw [hsum_eq, hsum_single, hsum_sq, hc1_eq]
    dsimp [a, b]
    change _ = (y ^ 2 / (k : ℝ) + (1 - y) ^ 2 / dnk) / ((Nat.choose n k : ℝ) * (n : ℝ))
    field_simp [hN_pos.ne', hk_pos.ne', hn_pos.ne', hnk_pos.ne']
    dsimp [dnk]
    ring
  · simp only [hii', ↓reduceIte]
    let c₂ : ℕ := if k = 1 then 0 else (n - 2).choose (k - 2)
    have hsum_pair : ∑ j : Fin (Nat.choose n k), A_fn j i * A_fn j i' = (c₂ : ℝ) := by
      have h := card_filter_mem_mem_kSubsetEquiv n k hk hii'
      have hmul : ∀ j : Fin (Nat.choose n k), A_fn j i * A_fn j i' =
          if i ∈ (kSubsetEquiv n k j).1 ∧ i' ∈ (kSubsetEquiv n k j).1 then 1 else 0 := fun j ↦ by
        dsimp [A_fn]
        by_cases h1 : i ∈ (kSubsetEquiv n k j).1 <;>
          by_cases h2 : i' ∈ (kSubsetEquiv n k j).1 <;> simp [h1, h2]
      simp only [hmul, Finset.sum_boole]
      exact_mod_cast h
    have hc2_eq :
        (c₂ : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ) / ((n : ℝ) * dnm1) := by
      by_cases hk1 : k = 1
      · subst hk1
        simp [c₂]
      · have hk2 : 2 ≤ k := by omega
        have hnat1 : (n - 1 + 1) * (n - 1).choose (k - 1) =
            (n - 1 + 1).choose (k - 1 + 1) * (k - 1 + 1) :=
          Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have hnat2 : (n - 2 + 1) * (n - 2).choose (k - 2) =
            (n - 2 + 1).choose (k - 2 + 1) * (k - 2 + 1) :=
          Nat.add_one_mul_choose_eq (n - 2) (k - 2)
        have hn1 : n - 1 + 1 = n := by omega
        have hk1' : k - 1 + 1 = k := by omega
        have hn2 : n - 2 + 1 = n - 1 := by omega
        have hk2' : k - 2 + 1 = k - 1 := by omega
        rw [hn1, hk1'] at hnat1
        rw [hn2, hk2'] at hnat2
        have hr1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (Nat.choose n k : ℝ) * (k : ℝ) := by
          exact_mod_cast hnat1
        have hr2 : dnm1 * ((n - 2).choose (k - 2) : ℝ) =
            ((n - 1).choose (k - 1) : ℝ) * ((k : ℝ) - 1) := by
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hcastk : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_one]
          have hr2' : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) =
              ((n - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat2
          rwa [hcast, hcastk] at hr2'
        dsimp [c₂]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
          eq_div_iff (mul_ne_zero hn_pos.ne' hnm1_pos.ne')]
        calc ((n - 2).choose (k - 2) : ℝ) * ((n : ℝ) * dnm1)
            = (n : ℝ) * (dnm1 * ((n - 2).choose (k - 2) : ℝ)) := by ring
          _ = (n : ℝ) * (((n - 1).choose (k - 1) : ℝ) * ((k : ℝ) - 1)) := by rw [hr2]
          _ = ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) * ((k : ℝ) - 1) := by ring
          _ = ((Nat.choose n k : ℝ) * (k : ℝ)) * ((k : ℝ) - 1) := by rw [hr1]
          _ = (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ) := by ring
    rw [hsum_eq, hsum_single, hsum_single, hsum_pair, hc1_eq, hc2_eq]
    dsimp [a, b]
    change _ =
      ((2 * y - 1) ^ 2 - y ^ 2 / (k : ℝ) - (1 - y) ^ 2 / dnk) /
        ((Nat.choose n k : ℝ) * (n : ℝ) * dnm1)
    field_simp [hN_pos.ne', hk_pos.ne', hn_pos.ne', hnm1_pos.ne', hnk_pos.ne']
    dsimp [dnk, dnm1]
    ring

/-- **Exact spectral upper bound on `kSubsetIncidenceMatrix` (`cor:sqrtkmargin`)**:
for `1 ≤ k < n`,
`unrestrictedMargin (kSubsetIncidenceMatrix n k) ≤`
`n / (n - 2 * k + 2 * √((n - 1) * k * (n - k)))`. -/
theorem unrestrictedMargin_kSubset_upper {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    unrestrictedMargin (kSubsetIncidenceMatrix n k) ≤
      (n : ℝ) / ((n : ℝ) - 2 * (k : ℝ) +
        2 * Real.sqrt (((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
  have hN1 : 1 ≤ Nat.choose n k := Nat.choose_pos hkn.le
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : 2 ≤ n := by omega
  have hN_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast hN1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  let D : ℝ := Real.sqrt (((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))
  have hD_sq : D ^ 2 = ((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hk_le_nm1 : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have : k ≤ n - 1 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast this
  have hk_le_D_sq : (k : ℝ) ^ 2 ≤ D ^ 2 := by
    rw [hD_sq]
    have h1 : 1 ≤ (n : ℝ) - (k : ℝ) := by
      have : 1 ≤ n - k := by omega
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
      rw [← hcast]
      exact_mod_cast this
    calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) * 1 := by ring
      _ ≤ ((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by gcongr
  have hk_le_D : (k : ℝ) ≤ D := by
    have h := Real.sqrt_le_sqrt hk_le_D_sq
    rwa [Real.sqrt_sq hk_pos.le, Real.sqrt_sq hD_pos.le] at h
  have hdenom_ge : (n : ℝ) ≤ (n : ℝ) - 2 * (k : ℝ) + 2 * D := by linarith
  have hdenom_pos : 0 < (n : ℝ) - 2 * (k : ℝ) + 2 * D := by linarith
  let t : ℝ := (n : ℝ) / ((n : ℝ) - 2 * (k : ℝ) + 2 * D)
  have ht_pos : 0 < t := div_pos hn_pos hdenom_pos
  have ht_le1 : t ≤ 1 := (div_le_one hdenom_pos).mpr hdenom_ge
  let y : ℝ := (1 - t) / 2
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  let J := kSubsetSignMatrix n k y
  have hJ_compat := isSignCompatibleNormalized_kSubsetSignMatrix hk hkn hy0 hy1
  set dnk : ℝ := (n : ℝ) - (k : ℝ)
  set dnm1 : ℝ := (n : ℝ) - 1
  have hJTJ :
      Jᵀ * J = (t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i i'
    rw [transpose_mul_kSubsetSignMatrix_apply hk hkn y i i']
    have h2y1 : 2 * y - 1 = -t := by dsimp [y]; ring
    have hy_sq : y = (1 - t) / 2 := rfl
    have h1my : 1 - y = (1 + t) / 2 := by dsimp [y]; ring
    have hdisc :
        (4 * (k : ℝ) * dnk - (n : ℝ)) * t ^ 2 = (n : ℝ) - 2 * ((n : ℝ) - 2 * (k : ℝ)) * t := by
      have hquad : 4 * D ^ 2 - ((n : ℝ) - 2 * (k : ℝ)) ^ 2 =
          (n : ℝ) * (4 * (k : ℝ) * dnk - (n : ℝ)) := by
        rw [hD_sq]; dsimp [dnk]; ring
      have ht_mul : t * ((n : ℝ) - 2 * (k : ℝ) + 2 * D) = (n : ℝ) :=
        div_mul_cancel₀ _ hdenom_pos.ne'
      have ht_2D : 2 * D * t = (n : ℝ) - ((n : ℝ) - 2 * (k : ℝ)) * t := by linarith
      have hsq_eq : 4 * D ^ 2 * t ^ 2 = ((n : ℝ) - ((n : ℝ) - 2 * (k : ℝ)) * t) ^ 2 := by
        calc 4 * D ^ 2 * t ^ 2 = (2 * D * t) ^ 2 := by ring
          _ = ((n : ℝ) - ((n : ℝ) - 2 * (k : ℝ)) * t) ^ 2 := by rw [ht_2D]
      have hquad_t := congrArg (· * t ^ 2) hquad
      have hmul_eq : (n : ℝ) * ((4 * (k : ℝ) * dnk - (n : ℝ)) * t ^ 2) =
          (n : ℝ) * ((n : ℝ) - 2 * ((n : ℝ) - 2 * (k : ℝ)) * t) := by
        linarith
      exact mul_left_cancel₀ hn_pos.ne' hmul_eq
    have hdiag_eq :
        (y ^ 2 / (k : ℝ) + (1 - y) ^ 2 / dnk) / ((Nat.choose n k : ℝ) * (n : ℝ)) =
          t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ)) := by
      rw [hy_sq, h1my]
      field_simp [hN_pos.ne', hn_pos.ne', hk_pos.ne', hnk_pos.ne']
      linarith
    have hoff_eq :
        ((2 * y - 1) ^ 2 - y ^ 2 / (k : ℝ) - (1 - y) ^ 2 / dnk) /
          ((Nat.choose n k : ℝ) * (n : ℝ) * dnm1) = 0 := by
      rw [h2y1, hy_sq, h1my]
      field_simp [hN_pos.ne', hn_pos.ne', hnm1_pos.ne', hk_pos.ne', hnk_pos.ne']
      linarith
    by_cases hii' : i = i'
    · subst hii'
      simpa [dnk] using hdiag_eq
    · simpa [hii', dnk, dnm1] using hoff_eq
  have hnorm_sq : ‖J‖ * ‖J‖ = t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ)) := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self J]
    change ‖Jᵀ * J‖ = t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ))
    rw [hJTJ, show (t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ))) •
        (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun _ : Fin n ↦ t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ))) by
      ext i j; by_cases h : i = j <;> simp [h]]
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
    · have h0 := norm_le_pi_norm (fun _ : Fin n ↦ t ^ 2 / ((Nat.choose n k : ℝ) * (n : ℝ)))
        ⟨0, hn1⟩
      rwa [Real.norm_of_nonneg (by positivity)] at h0
  have hnorm_eq : ‖J‖ = t / Real.sqrt ((Nat.choose n k : ℝ) * (n : ℝ)) := by
    have hsq : ‖J‖ ^ 2 = (t / Real.sqrt ((Nat.choose n k : ℝ) * (n : ℝ))) ^ 2 := by
      rw [sq, hnorm_sq]
      rw [div_pow t, Real.sq_sqrt (by positivity)]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg J), Real.sqrt_sq (by positivity)] at h
  have hbd := unrestrictedMargin_le_l2OpNorm_mul_sqrt hN1 hn1
    (isBinaryMatrix_kSubsetIncidenceMatrix n k) hJ_compat
  rw [hnorm_eq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hN_pos hn_pos)).ne'] at hbd
  exact hbd

/-- **Simplified `y = 1/2` spectral upper bound on `kSubsetIncidenceMatrix`**: for `1 ≤ k < n`,
`unrestrictedMargin (kSubsetIncidenceMatrix n k) ≤ n / (2 * √((n - 1) * k * (n - k)))`. -/
theorem unrestrictedMargin_kSubset_upper_half {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    unrestrictedMargin (kSubsetIncidenceMatrix n k) ≤
      (n : ℝ) / (2 * Real.sqrt (((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
  have hN1 : 1 ≤ Nat.choose n k := Nat.choose_pos hkn.le
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : 2 ≤ n := by omega
  have hN_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast hN1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  let J := kSubsetSignMatrix n k (1 / 2)
  have hJ_compat :=
    isSignCompatibleNormalized_kSubsetSignMatrix hk hkn (y := 1 / 2) (by norm_num) (by norm_num)
  let lam : ℝ :=
    (n : ℝ) / (4 * (Nat.choose n k : ℝ) * ((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  set dnk : ℝ := (n : ℝ) - (k : ℝ)
  set dnm1 : ℝ := (n : ℝ) - 1
  have hJTJ : ∀ i i' : Fin n,
      (Jᵀ * J) i i' = (if i = i' then lam else 0) - lam / (n : ℝ) := by
    intro i i'
    rw [transpose_mul_kSubsetSignMatrix_apply hk hkn (1 / 2) i i']
    by_cases hii' : i = i'
    · subst hii'
      simp only [↓reduceIte]
      dsimp [lam]
      change ((1 / 2 : ℝ) ^ 2 / (k : ℝ) + (1 - 1 / 2) ^ 2 / dnk) /
          ((Nat.choose n k : ℝ) * (n : ℝ)) =
        (n : ℝ) / (4 * (Nat.choose n k : ℝ) * dnm1 * (k : ℝ) * dnk) -
          (n : ℝ) / (4 * (Nat.choose n k : ℝ) * dnm1 * (k : ℝ) * dnk) / (n : ℝ)
      field_simp [hN_pos.ne', hn_pos.ne', hnm1_pos.ne', hk_pos.ne', hnk_pos.ne']
      dsimp [dnk, dnm1]
      ring
    · simp only [hii', ↓reduceIte]
      dsimp [lam]
      change ((2 * (1 / 2 : ℝ) - 1) ^ 2 - (1 / 2 : ℝ) ^ 2 / (k : ℝ) -
          (1 - 1 / 2) ^ 2 / dnk) / ((Nat.choose n k : ℝ) * (n : ℝ) * dnm1) =
        0 - (n : ℝ) / (4 * (Nat.choose n k : ℝ) * dnm1 * (k : ℝ) * dnk) / (n : ℝ)
      field_simp [hN_pos.ne', hn_pos.ne', hnm1_pos.ne', hk_pos.ne', hnk_pos.ne']
      dsimp [dnk, dnm1]
      ring
  have hnorm_le : ‖J‖ ≤ Real.sqrt lam := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg lam) fun x ↦ ?_
    have hsq_eq :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (Nat.choose n k)) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap J) x‖ ^ 2 =
        x.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ x.ofLp) := by
      have hvec : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (Nat.choose n k)) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap J) x = WithLp.toLp 2 (J *ᵥ x.ofLp) := rfl
      rw [hvec, EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, Matrix.mulVec]
      calc ∑ j : Fin (Nat.choose n k), (∑ i : Fin n, J j i * x.ofLp i) ^ 2
          = ∑ j : Fin (Nat.choose n k), ∑ i : Fin n, ∑ i' : Fin n,
              x.ofLp i * (J j i * J j i' * x.ofLp i') := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            ring
        _ = ∑ i : Fin n, x.ofLp i * ∑ i' : Fin n,
              (∑ j : Fin (Nat.choose n k), J j i * J j i') * x.ofLp i' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = x.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ x.ofLp) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    have hquad_le : x.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ x.ofLp) ≤ lam * ‖x‖ ^ 2 := by
      have hexpand : x.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ x.ofLp) =
          lam * ‖x‖ ^ 2 - (lam / (n : ℝ)) * (∑ i : Fin n, x.ofLp i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, hJTJ]
        have h1 : ∀ i : Fin n, ∑ i' : Fin n, ((if i = i' then lam else 0) - lam / (n : ℝ)) *
            x.ofLp i' = lam * x.ofLp i - (lam / (n : ℝ)) * ∑ i' : Fin n, x.ofLp i' := by
          intro i
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, ← Finset.mul_sum]
        simp_rw [h1, mul_sub, Finset.sum_sub_distrib, EuclideanSpace.real_norm_sq_eq]
        have hlhs : ∑ i : Fin n, x.ofLp i * (lam * x.ofLp i) =
            lam * ∑ i : Fin n, (x.ofLp i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hrhs : ∑ i : Fin n, x.ofLp i * ((lam / (n : ℝ)) * ∑ i' : Fin n, x.ofLp i') =
            (lam / (n : ℝ)) * (∑ i : Fin n, x.ofLp i) ^ 2 := by
          rw [← Finset.sum_mul, sq]
          ring
        rw [hlhs, hrhs]
      rw [hexpand]
      have hsq_nonneg : 0 ≤ (lam / (n : ℝ)) * (∑ i : Fin n, x.ofLp i) ^ 2 :=
        mul_nonneg (div_nonneg hlam_pos.le hn_pos.le) (sq_nonneg _)
      linarith
    have hsq_le :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (Nat.choose n k)) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap J) x‖ ^ 2 ≤ (Real.sqrt lam * ‖x‖) ^ 2 := by
      rw [hsq_eq, mul_pow, Real.sq_sqrt hlam_pos.le]
      exact hquad_le
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg x))] at hsqrt
  have hbd := unrestrictedMargin_le_l2OpNorm_mul_sqrt hN1 hn1
    (isBinaryMatrix_kSubsetIncidenceMatrix n k) hJ_compat
  have hcalc : Real.sqrt lam * Real.sqrt ((Nat.choose n k : ℝ) * (n : ℝ)) =
      (n : ℝ) / (2 * Real.sqrt (((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
    rw [← Real.sqrt_mul hlam_pos.le]
    dsimp [lam]
    have heq :
        ((n : ℝ) / (4 * (Nat.choose n k : ℝ) * ((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
          ((Nat.choose n k : ℝ) * (n : ℝ)) =
          (n : ℝ) ^ 2 / (2 ^ 2 * (((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
      field_simp [hN_pos.ne']
      ring
    rw [heq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc unrestrictedMargin (kSubsetIncidenceMatrix n k)
      ≤ ‖J‖ * Real.sqrt ((Nat.choose n k : ℝ) * (n : ℝ)) := hbd
    _ ≤ Real.sqrt lam * Real.sqrt ((Nat.choose n k : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.sqrt_nonneg _)
    _ = (n : ℝ) / (2 * Real.sqrt (((n : ℝ) - 1) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) := hcalc

private noncomputable def appendCoordSpec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp t)

private lemma inner_appendCoordSpec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ⟪appendCoordSpec u s, appendCoordSpec v t⟫_ℝ = ⟪u, v⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc (n := d)]
  simp only [appendCoordSpec, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm t s]

private lemma norm_sq_appendCoordSpec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖appendCoordSpec u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_appendCoordSpec, real_inner_self_eq_norm_sq]
  ring

/-- **Lower bound on `kSubsetIncidenceMatrix` (`SpectralAndSnk.tex:53-55`)**: for `1 ≤ k ≤ n`,
`(1 - 1 / √k) / (2 * √k) ≤ unrestrictedMargin (kSubsetIncidenceMatrix n k)`. -/
theorem unrestrictedMargin_kSubset_lower {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (1 - 1 / Real.sqrt (k : ℝ)) / (2 * Real.sqrt (k : ℝ)) ≤
      unrestrictedMargin (kSubsetIncidenceMatrix n k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrt_k_ge1 : 1 ≤ Real.sqrt (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simpa using Real.sqrt_le_sqrt h1
  let s : ℝ := 1 / (2 * Real.sqrt (k : ℝ))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le_half : s ≤ 1 / 2 := by
    dsimp [s]
    have h2 : 2 ≤ 2 * Real.sqrt (k : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h2
  let a : ℝ := Real.sqrt (1 - s)
  let b : ℝ := Real.sqrt s
  have ha_sq : a ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = s := Real.sq_sqrt hs_pos.le
  let m : ℝ := (1 - 1 / Real.sqrt (k : ℝ)) / (2 * Real.sqrt (k : ℝ))
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]
    have hinv : 1 / Real.sqrt (k : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt_k_ge1 hsqrt_k_pos.le
    exact div_nonneg (sub_nonneg.mpr hinv) (by positivity)
  let V : Fin n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ appendCoordSpec (a • EuclideanSpace.single i 1) b
  let U : Fin (Nat.choose n k) → EuclideanSpace ℝ (Fin (n + 1)) := fun j ↦
    appendCoordSpec
      ((a / Real.sqrt (k : ℝ)) •
        ∑ i ∈ (kSubsetEquiv n k j).1, EuclideanSpace.single i (1 : ℝ))
      (-b)
  have hV_norm : ∀ i : Fin n, ‖V i‖ = 1 := fun i ↦ by
    have hsq : ‖V i‖ ^ 2 = 1 := by
      rw [norm_sq_appendCoordSpec, norm_smul, EuclideanSpace.orthonormal_single.1 i, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ha_sq, hb_sq]
      ring
    nlinarith [norm_nonneg (V i)]
  have hU_norm : ∀ j : Fin (Nat.choose n k), ‖U j‖ = 1 := fun j ↦ by
    let S := (kSubsetEquiv n k j).1
    have hS_sum_sq : ‖∑ i ∈ S, EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = (k : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ i ∈ S,
          ⟪EuclideanSpace.single i (1 : ℝ),
            ∑ i' ∈ S, EuclideanSpace.single i' (1 : ℝ)⟫_ℝ = 1 := by
        intro i hi
        rw [inner_sum]
        have hsing : ∀ i' ∈ S,
            ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i' (1 : ℝ)⟫_ℝ =
              if i' = i then 1 else 0 := fun i' _ ↦ by
          rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
          by_cases h : i = i'
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl hsing]
        simp [hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, (kSubsetEquiv n k j).2, nsmul_eq_mul,
        mul_one]
    have hsq : ‖U j‖ ^ 2 = 1 := by
      rw [norm_sq_appendCoordSpec, norm_smul, mul_pow, hS_sum_sq,
        Real.norm_of_nonneg (by positivity), div_pow, ha_sq, Real.sq_sqrt hk_pos.le,
        neg_sq, hb_sq]
      field_simp [hk_pos.ne']
      ring
    nlinarith [norm_nonneg (U j)]
  have hinner : ∀ j i,
      (kSubsetIncidenceMatrix n k j i = 1 → m ≤ ⟪U j, V i⟫_ℝ) ∧
        (kSubsetIncidenceMatrix n k j i = 0 → ⟪U j, V i⟫_ℝ ≤ -m) := by
    intro j i
    have hsum_inner :
        ⟪∑ i' ∈ (kSubsetEquiv n k j).1, EuclideanSpace.single i' (1 : ℝ),
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          if i ∈ (kSubsetEquiv n k j).1 then 1 else 0 := by
      rw [sum_inner]
      have hsing : ∀ i' ∈ (kSubsetEquiv n k j).1,
          ⟪EuclideanSpace.single i' (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            if i' = i then 1 else 0 := fun i' _ ↦ by
        rw [EuclideanSpace.inner_single_right, one_mul]
        by_cases h : i' = i
        · subst h; simp
        · simp [h]
      rw [Finset.sum_congr rfl hsing]
      simp
    have hinn_eq : ⟪U j, V i⟫_ℝ =
        (a ^ 2 / Real.sqrt (k : ℝ)) * (if i ∈ (kSubsetEquiv n k j).1 then 1 else 0) - b ^ 2 := by
      dsimp only [U, V]
      rw [inner_appendCoordSpec, real_inner_smul_left, real_inner_smul_right, hsum_inner]
      ring
    have hsqrt_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [kSubsetIncidenceMatrix_eq_one_iff] at h1
      rw [hinn_eq, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, mul_one, ha_sq, hb_sq]
      have hid : (1 - s) / Real.sqrt (k : ℝ) - s = m := by
        dsimp [s, m]
        field_simp [hsqrt_k_pos.ne']
        ring
      exact hid.ge
    · rw [kSubsetIncidenceMatrix_eq_zero_iff] at h0
      rw [hinn_eq, ite_eq_right_iff.mpr fun h ↦ absurd h h0, mul_zero, zero_sub, hb_sq]
      dsimp [s, m]
      have hid : -((1 - 1 / Real.sqrt (k : ℝ)) / (2 * Real.sqrt (k : ℝ))) =
          -(1 / (2 * Real.sqrt (k : ℝ))) + 1 / (2 * (k : ℝ)) := by
        calc -((1 - 1 / Real.sqrt (k : ℝ)) / (2 * Real.sqrt (k : ℝ)))
            = -(1 / (2 * Real.sqrt (k : ℝ))) + 1 / (2 * Real.sqrt (k : ℝ) ^ 2) := by
              field_simp [hsqrt_k_pos.ne']
              ring
          _ = -(1 / (2 * Real.sqrt (k : ℝ))) + 1 / (2 * (k : ℝ)) := by rw [hsqrt_sq]
      have hnonneg : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
      linarith
  have hhas : HasMarginEmbedding (n + 1) (kSubsetIncidenceMatrix n k) m 0 := by
    rw [hasMarginEmbedding_iff]
    refine ⟨U, V, ?_⟩
    rw [isMarginEmbedding_iff]
    exact ⟨hm_nonneg, hU_norm, hV_norm, fun j i ↦ by
      simpa only [zero_add, zero_sub] using hinner j i⟩
  have hN1 : 1 ≤ Nat.choose n k := Nat.choose_pos hkn
  have hn1 : 1 ≤ n := by omega
  have hm_le_r : m ≤ restrictedMargin (n + 1) (kSubsetIncidenceMatrix n k) :=
    le_restrictedMargin_of_hasMarginEmbedding hN1 hn1
      (isBinaryMatrix_kSubsetIncidenceMatrix n k) hhas
  have hr_le_u : restrictedMargin (n + 1) (kSubsetIncidenceMatrix n k) ≤
      unrestrictedMargin (kSubsetIncidenceMatrix n k) := by
    rw [unrestrictedMargin_eq_restrictedMargin hN1 hn1
      (isBinaryMatrix_kSubsetIncidenceMatrix n k)]
    exact restrictedMargin_le_self_cols hN1 hn1
      (isBinaryMatrix_kSubsetIncidenceMatrix n k) (n + 1)
  exact hm_le_r.trans hr_le_u

/-- **Asymptotic margin complexity of `kSubsetIncidenceMatrix` (`cor:sqrtkmargin`)**:
if `k m → ∞`, `1 ≤ k m < n m`, and `k m / n m → 0`, then
`2 * √(k m) * unrestrictedMargin (kSubsetIncidenceMatrix (n m) (k m)) → 1`. -/
theorem tendsto_two_mul_sqrt_mul_unrestrictedMargin_kSubset {k n : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hkn : ∀ m, 1 ≤ k m ∧ k m < n m)
    (hratio : Filter.Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m ↦ 2 * Real.sqrt (k m : ℝ) * unrestrictedMargin (kSubsetIncidenceMatrix (n m) (k m)))
      Filter.atTop (nhds 1) := by
  have hk_real : Filter.Tendsto (fun m ↦ (k m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hn_atTop : Filter.Tendsto n Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ (hkn m).2.le) hk
  have hn_real : Filter.Tendsto (fun m ↦ (n m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn_atTop
  have hsqrt_k : Filter.Tendsto (fun m ↦ Real.sqrt (k m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hk_real
  have hinv_sqrt_k : Filter.Tendsto (fun m ↦ (Real.sqrt (k m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_k
  have hinv_n : Filter.Tendsto (fun m ↦ (n m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn_real
  have hlo_tendsto :
      Filter.Tendsto (fun m ↦ 1 - (Real.sqrt (k m : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv_sqrt_k
  have hrad_tendsto :
      Filter.Tendsto (fun m ↦ Real.sqrt ((1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ))))
        Filter.atTop (nhds 1) := by
    have hinner :
        Filter.Tendsto (fun m ↦ (1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ)))
          Filter.atTop (nhds ((1 - 0) * (1 - 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_n).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio)
    rw [sub_zero, mul_one] at hinner
    simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hinner
  have hhi_tendsto :
      Filter.Tendsto (fun m ↦ (Real.sqrt ((1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ))))⁻¹)
        Filter.atTop (nhds 1) := by
    simpa using hrad_tendsto.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto hhi_tendsto ?_ ?_
  · intro m
    have hkm := (hkn m).1
    have hknm := (hkn m).2
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hkm
    have hsqrt_pos : 0 < Real.sqrt (k m : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hlow := unrestrictedMargin_kSubset_lower hkm hknm.le
    calc 1 - (Real.sqrt (k m : ℝ))⁻¹
        = 2 * Real.sqrt (k m : ℝ) *
            ((1 - 1 / Real.sqrt (k m : ℝ)) / (2 * Real.sqrt (k m : ℝ))) := by
          field_simp [hsqrt_pos.ne']
      _ ≤ 2 * Real.sqrt (k m : ℝ) * unrestrictedMargin (kSubsetIncidenceMatrix (n m) (k m)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · intro m
    have hkm := (hkn m).1
    have hknm := (hkn m).2
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hkm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (by omega : 0 < n m)
    have hnm1_pos : (0 : ℝ) < (n m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast (by omega : 2 ≤ n m)
      linarith
    have hnk_pos : (0 : ℝ) < (n m : ℝ) - (k m : ℝ) := by
      have : (k m : ℝ) < (n m : ℝ) := by exact_mod_cast hknm
      linarith
    have hrad_pos : 0 < (1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ)) := by
      have h1 : 0 < 1 - (n m : ℝ)⁻¹ := by
        rw [sub_pos, inv_lt_one_iff₀]
        right
        exact_mod_cast (by omega : 1 < n m)
      have h2 : 0 < 1 - (k m : ℝ) / (n m : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]
        exact_mod_cast hknm
      exact mul_pos h1 h2
    have hup := unrestrictedMargin_kSubset_upper_half hkm hknm
    have heq :
        2 * Real.sqrt (k m : ℝ) *
          ((n m : ℝ) / (2 * Real.sqrt (((n m : ℝ) - 1) * (k m : ℝ) * ((n m : ℝ) - (k m : ℝ))))) =
          (Real.sqrt ((1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ))))⁻¹ := by
      have hsqrt_id :
          Real.sqrt (((n m : ℝ) - 1) * (k m : ℝ) * ((n m : ℝ) - (k m : ℝ))) =
            (n m : ℝ) * Real.sqrt (k m : ℝ) *
              Real.sqrt ((1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ))) := by
        have hsq_eq : ((n m : ℝ) - 1) * (k m : ℝ) * ((n m : ℝ) - (k m : ℝ)) =
            (n m : ℝ) ^ 2 *
              ((k m : ℝ) * ((1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ)))) := by
          field_simp [hn_pos.ne']
        rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
          Real.sqrt_mul hk_pos.le, mul_assoc]
      rw [hsqrt_id]
      have hsqrt_k_pos := Real.sqrt_pos.mpr hk_pos
      have hsqrt_rad_pos := Real.sqrt_pos.mpr hrad_pos
      field_simp [hn_pos.ne', hsqrt_k_pos.ne', hsqrt_rad_pos.ne']
    calc 2 * Real.sqrt (k m : ℝ) * unrestrictedMargin (kSubsetIncidenceMatrix (n m) (k m))
        ≤ 2 * Real.sqrt (k m : ℝ) *
            ((n m : ℝ) /
              (2 * Real.sqrt (((n m : ℝ) - 1) * (k m : ℝ) * ((n m : ℝ) - (k m : ℝ))))) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = (Real.sqrt ((1 - (n m : ℝ)⁻¹) * (1 - (k m : ℝ) / (n m : ℝ))))⁻¹ := heq

end KSubsetMargin

/-! ## 3. Identity Matrix Corollary (`SpectralAndSnk.tex:59-63`) & `n = 1` Counterexample -/

section IdentityMatrix

/-- **Identity matrix corollary (`SpectralAndSnk.tex:59-63`)**: for `n ≥ 2`,
`unrestrictedMargin (1 : Matrix (Fin n) (Fin n) ℝ) ≤ n / (3 * n - 4)`. -/
theorem unrestrictedMargin_one_le {n : ℕ} (hn : 2 ≤ n) :
    unrestrictedMargin (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (n : ℝ) / (3 * (n : ℝ) - 4) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set d_3n4 : ℝ := 3 * (n : ℝ) - 4
  have h3n4_pos : 0 < d_3n4 := by dsimp [d_3n4]; linarith
  let c : ℝ := 1 / d_3n4
  let P : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
  let J : Matrix (Fin n) (Fin n) ℝ := c • ((1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • P)
  have hJ_compat : IsSignCompatibleNormalized (1 : Matrix (Fin n) (Fin n) ℝ) J := by
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hdiag : ∀ i : Fin n, J i i = ((n : ℝ) - 2) / ((n : ℝ) * d_3n4) := by
      intro i
      dsimp [J, P, c]
      simp only [Matrix.one_apply_eq]
      field_simp [hn_pos.ne', h3n4_pos.ne']
    have hoff : ∀ j i : Fin n, j ≠ i → J j i = -2 / ((n : ℝ) * d_3n4) := by
      intro j i hji
      dsimp [J, P, c]
      simp only [Matrix.one_apply_ne hji]
      field_simp [hn_pos.ne', h3n4_pos.ne']
      ring
    refine ⟨fun j i h1 ↦ ?_, fun j i h0 ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        rw [hdiag j]
        exact div_nonneg (by linarith) (by positivity)
      · rw [Matrix.one_apply_ne hji] at h1
        norm_num at h1
    · by_cases hji : j = i
      · subst hji
        rw [Matrix.one_apply_eq j] at h0
        norm_num at h0
      · rw [hoff j i hji, neg_div, neg_nonpos]
        positivity
    · have hrow : ∀ j : Fin n, ∑ i : Fin n, |J j i| = 1 / (n : ℝ) := by
        intro j
        have hsplit : ∑ i : Fin n, |J j i| =
            |J j j| + ∑ i ∈ Finset.univ.erase j, |J j i| :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ |J j i|) (Finset.mem_univ j)).symm
        have hdiag_abs : |J j j| = ((n : ℝ) - 2) / ((n : ℝ) * d_3n4) := by
          rw [hdiag j, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
        have hoff_abs : ∀ i ∈ Finset.univ.erase j,
            |J j i| = 2 / ((n : ℝ) * d_3n4) := by
          intro i hi
          have hji : j ≠ i := (Finset.mem_erase.mp hi).1.symm
          rw [hoff j i hji, neg_div, abs_neg, abs_of_nonneg (by positivity)]
        have hsum_off : ∑ i ∈ Finset.univ.erase j, |J j i| =
            ((n : ℝ) - 1) * (2 / ((n : ℝ) * d_3n4)) := by
          rw [Finset.sum_congr rfl hoff_abs, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
            nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
        rw [hsplit, hdiag_abs, hsum_off]
        field_simp [hn_pos.ne', h3n4_pos.ne']
        dsimp [d_3n4]
        ring
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn_pos.ne']
  have hJTJ : Jᵀ * J = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hPP : P * P = P := by
      ext i j
      rw [Matrix.mul_apply]
      dsimp [P]
      simp only [mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hJT : Jᵀ = J := by
      ext i j
      simp only [Matrix.transpose_apply, J, P, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.of_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
    have h12P :
        (1 - (2 : ℝ) • P) * (1 - (2 : ℝ) • P) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      have h1 : ((2 : ℝ) • P) * ((2 : ℝ) • P) = (4 : ℝ) • P := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul]
        norm_num
      have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) * ((2 : ℝ) • P) = (2 : ℝ) • P :=
        Matrix.one_mul _
      rw [h1, h2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hJT]
    dsimp [J]
    rw [Matrix.smul_mul, Matrix.mul_smul, h12P, smul_smul, ← sq]
  have hnorm_sq : ‖J‖ * ‖J‖ = c ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self J]
    change ‖Jᵀ * J‖ = c ^ 2
    rw [hJTJ, show c ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun _ : Fin n ↦ c ^ 2) by
      ext i j; by_cases h : i = j <;> simp [h]]
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (sq_nonneg c)).mpr fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg c)]
    · have h0 := norm_le_pi_norm (fun _ : Fin n ↦ c ^ 2) ⟨0, hn1⟩
      rwa [Real.norm_of_nonneg (sq_nonneg c)] at h0
  have hnorm_eq : ‖J‖ = c := by
    have h := congrArg Real.sqrt hnorm_sq
    rw [← sq, Real.sqrt_sq (norm_nonneg J), Real.sqrt_sq (by dsimp [c]; positivity)] at h
    exact h
  have hbd := unrestrictedMargin_le_l2OpNorm_mul_sqrt hn1 hn1 (isBinaryMatrix_one n) hJ_compat
  rw [hnorm_eq, Real.sqrt_mul_self hn_pos.le] at hbd
  simpa [c, d_3n4, div_eq_mul_inv, mul_comm] using hbd

/-- **Errata counterexample for `n = 1` (`SpectralAndSnk.tex:60`)**: for `n = 1`,
`unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1`, whereas `1 / (3 * 1 - 4) = -1 < 1`. -/
theorem unrestrictedMargin_one_fin1_counterexample :
    unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      ¬ (unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (1 : ℝ) / (3 * (1 : ℝ) - 4)) := by
  have hle : unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 :=
    unrestrictedMargin_le_one le_rfl le_rfl (isBinaryMatrix_one 1)
  have hge : 1 ≤ unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [unrestrictedMargin_eq_restrictedMargin le_rfl le_rfl (isBinaryMatrix_one 1)]
    simpa using
      inv_sqrt_le_restrictedMargin (N := 1) (n := 1) le_rfl le_rfl (isBinaryMatrix_one 1)
  have heq : unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

end IdentityMatrix

end Papers.arxiv_2605_23556

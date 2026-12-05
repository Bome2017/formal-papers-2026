module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spectral Relaxation and Ky Fan Lower Bounds

Continuation of Section 2.4 (`\label{subsec:spectralrelax}`) of `arXiv:2608.21466v1`:

1. **Rank-one spectral trace expansions**: decomposition of `centeredGibbs π O` into a sum of
   orthonormal rank-one projections `rankOneOp`, orthonormal-basis trace formula
   `trace_centeredGibbs_mul_eq_sum_orthonormalBasis`, and eigenbasis projection-mass expansion
   `trace_centeredGibbs_mul_eq_sum_eigenbasis` with total mass `sum_l2Inner_centeredGibbs_eq`.
2. **Ky Fan variational principle (`\label{eq:Ky-Fan}`)**: `sumBottomEigVals`, lower bound
   `kyFan_le_sum_l2Inner_mulVec`, subspace-infimum characterizations
   `sumBottomEigVals_eq_sInf_frame` and `sumBottomEigVals_eq_sInf`, and `relaxedLowerBound`
   ($L_{k-1} = \sum_{j=1}^{k-1} \eta_j$).
3. **Spectral relaxation lower bound (`\label{eq:relaxation-lower-bound}`)**:
   `relaxedLowerBound_le_frobeniusObj` and `relaxedLowerBound_le_sInf_frobeniusObj`, plus
   eigenbasis extension `exists_isEigenbasisFor_cons_first` fixing a bottom eigenfunction.

## Source correspondence (`arXiv:2608.21466v1`)

* `\label{subsec:spectralrelax}`, `\label{eq:Ky-Fan}`: `centeredGibbs_eq_sum_rankOneOp`,
  `trace_centeredGibbs_mul_eq_sum_eigenbasis`, `relaxedLowerBound`, `relaxedLowerBound_eq_sInf`.
* `\label{eq:relaxation-lower-bound}`: `relaxedLowerBound_le_frobeniusObj`,
  `relaxedLowerBound_le_sInf_frobeniusObj`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_21466

section SpectralRelaxation

variable {X : Type*} [Fintype X]

section WithDecidableEq

variable [DecidableEq X]

lemma centeredGibbs_eq_sum_rankOneOp {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π)
    (b : OrthonormalBasis (Fin (O.parts.card - 1)) ℝ (centeredBlockEuclidSubspace π O)) :
    centeredGibbs π O =
      ∑ i : Fin (O.parts.card - 1),
        rankOneOp π (sqrtDiv π (b i : EuclideanSpace ℝ X))
          (sqrtDiv π (b i : EuclideanSpace ℝ X)) := by
  let u : Fin (O.parts.card - 1) → X → ℝ :=
    fun i ↦ sqrtDiv π (b i : EuclideanSpace ℝ X)
  let Q : Matrix X X ℝ := ∑ i, rankOneOp π (u i) (u i)
  have hQ_lin : (symmetrizedMarkov Q π).toEuclideanLin =
      (centeredBlockEuclidSubspace π O).starProjection.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    have hv_proj : (centeredBlockEuclidSubspace π O).starProjection v =
        ∑ i, ⟪(b i : EuclideanSpace ℝ X), v⟫ • (b i : EuclideanSpace ℝ X) := by
      let pv := (centeredBlockEuclidSubspace π O).orthogonalProjectionOnto v
      have hrepr := b.sum_repr' pv
      have h1 := congrArg (fun w : centeredBlockEuclidSubspace π O ↦ (w : EuclideanSpace ℝ X)) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      have hcoe : (pv : EuclideanSpace ℝ X) =
          (centeredBlockEuclidSubspace π O).starProjection v := rfl
      rw [hcoe] at h1
      rw [← h1]
      refine sum_congr rfl fun i _ ↦ ?_
      have hi : ⟪b i, pv⟫ = ⟪(b i : EuclideanSpace ℝ X), v⟫ := by
        change ⟪(b i : EuclideanSpace ℝ X), (pv : EuclideanSpace ℝ X)⟫ = _
        rw [hcoe, ← Submodule.inner_starProjection_left_eq_right]
        congr 1
        exact Submodule.starProjection_eq_self_iff.mpr (b i).2
      rw [hi]
    rw [show (centeredBlockEuclidSubspace π O).starProjection.toLinearMap v =
      (centeredBlockEuclidSubspace π O).starProjection v from rfl, hv_proj]
    have hmul : (symmetrizedMarkov Q π).toEuclideanLin v =
        sqrtMul π (Q *ᵥ sqrtDiv π v) := by
      conv_lhs => rw [← sqrtMul_sqrtDiv hπ_pos v, ← sqrtMul_mulVec hπ_pos]
    rw [hmul, show Q *ᵥ sqrtDiv π v = ∑ i, l2Inner π (u i) (sqrtDiv π v) • u i from by
      simp only [Q, Matrix.sum_mulVec, rankOneOp_mulVec]]
    calc sqrtMul π (∑ i, l2Inner π (u i) (sqrtDiv π v) • u i)
        = sqrtMulLin π (∑ i, l2Inner π (u i) (sqrtDiv π v) • u i) :=
          (sqrtMulLin_apply _ _).symm
      _ = ∑ i, l2Inner π (u i) (sqrtDiv π v) • sqrtMul π (u i) := by
          simp only [map_sum, map_smul, sqrtMulLin_apply]
      _ = ∑ i, ⟪(b i : EuclideanSpace ℝ X), v⟫ • (b i : EuclideanSpace ℝ X) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [show u i = sqrtDiv π (b i : EuclideanSpace ℝ X) from rfl,
            inner_sqrtDiv_eq_l2Inner hπ_pos, sqrtMul_sqrtDiv hπ_pos]
  have heq_lin : (symmetrizedMarkov (centeredGibbs π O) π).toEuclideanLin =
      (symmetrizedMarkov Q π).toEuclideanLin := by
    rw [toEuclideanLin_symmetrizedMarkov_centeredGibbs hπ_pos O hπ, hQ_lin]
  ext x y
  have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos x)).ne'
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos y)).ne'
  have hent := congrArg (fun L : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X ↦
    L (WithLp.toLp 2 (Pi.single y (1 : ℝ))) x) heq_lin
  simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, symmetrizedMarkov_apply] at hent
  have h1 : √(π x) * centeredGibbs π O x y / √(π y) = √(π x) * Q x y / √(π y) := hent
  have h2 := congrArg (fun t ↦ t * √(π y) / √(π x)) h1
  simpa only [div_mul_cancel₀ _ hsy, mul_div_cancel_left₀ _ hsx] using h2

lemma trace_centeredGibbs_mul_eq_sum_orthonormalBasis {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π)
    (B : Matrix X X ℝ)
    (b : OrthonormalBasis (Fin (O.parts.card - 1)) ℝ (centeredBlockEuclidSubspace π O)) :
    (centeredGibbs π O * B).trace =
      ∑ i : Fin (O.parts.card - 1),
        l2Inner π (sqrtDiv π (b i : EuclideanSpace ℝ X))
          (B *ᵥ sqrtDiv π (b i : EuclideanSpace ℝ X)) := by
  conv_lhs => rw [centeredGibbs_eq_sum_rankOneOp hπ_pos O hπ b, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [trace_rankOneOp_mul]

lemma trace_centeredGibbs_mul_eq_sum_eigenbasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) (O : Finpartition (Finset.univ : Finset X)) :
    (centeredGibbs π O * B).trace =
      ∑ j : Fin (Fintype.card X - 1),
        μ j * l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j) := by
  have hdim : Module.finrank ℝ (centeredBlockEuclidSubspace π O) = O.parts.card - 1 :=
    finrank_centeredBlockEuclidSubspace hπ_pos O hπ
  let b := (stdOrthonormalBasis ℝ (centeredBlockEuclidSubspace π O)).reindex
    (finCongr hdim)
  rw [trace_centeredGibbs_mul_eq_sum_orthonormalBasis hπ_pos O hπ B b]
  let w : Fin (O.parts.card - 1) → X → ℝ := fun i ↦ sqrtDiv π (b i : EuclideanSpace ℝ X)
  have hw_cent (i : Fin (O.parts.card - 1)) : w i ∈ centeredSubspace π :=
    ((mem_centeredBlockSubspace_iff π O _).mp
      ((mem_centeredBlockEuclidSubspace_iff hπ_pos O hπ _).mp (b i).2)).1
  have hQ_eq (j : Fin (Fintype.card X - 1)) :
      l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j) =
        ∑ i : Fin (O.parts.card - 1), (l2Inner π (w i) (u j)) ^ 2 := by
    have hQu : centeredGibbs π O *ᵥ u j = ∑ i, l2Inner π (w i) (u j) • w i := by
      have hsum := congrArg (fun M ↦ M *ᵥ u j) (centeredGibbs_eq_sum_rankOneOp hπ_pos O hπ b)
      simpa only [Matrix.sum_mulVec, rankOneOp_mulVec] using hsum
    have hQu' : l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j) =
        l2Inner π (u j) (centeredGibbs π O *ᵥ u j) := by
      rw [← l2Inner_mulVec_eq (isReversibleMeasure_centeredGibbs π O), Matrix.mulVec_mulVec,
        centeredGibbs_mul_self hπ_pos O hπ, l2Inner_comm]
    rw [hQu', hQu, l2Inner_sum_smul_right]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [l2Inner_comm π (u j) (w i), sq]
  calc ∑ i, l2Inner π (w i) (B *ᵥ w i)
      = ∑ i, ∑ j, μ j * (l2Inner π (w i) (u j)) ^ 2 :=
        sum_congr rfl fun i _ ↦ l2Inner_self_mulVec_eq_sum_eigenbasis hπ hπ_pos hu (hw_cent i)
    _ = ∑ j, μ j * ∑ i, (l2Inner π (w i) (u j)) ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
    _ = ∑ j, μ j * l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j) :=
        sum_congr rfl fun j _ ↦ by rw [hQ_eq j]

lemma l2Inner_centeredGibbs_nonneg {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (f : X → ℝ) :
    0 ≤ l2Inner π (centeredGibbs π O *ᵥ f) (centeredGibbs π O *ᵥ f) :=
  l2Inner_self_nonneg (fun x ↦ (hπ_pos x).le) _

lemma l2Inner_centeredGibbs_le_self {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) (f : X → ℝ) :
    l2Inner π (centeredGibbs π O *ᵥ f) (centeredGibbs π O *ᵥ f) ≤ l2Inner π f f := by
  have hdiff : l2Inner π (f - centeredGibbs π O *ᵥ f) (f - centeredGibbs π O *ᵥ f) =
      l2Inner π f f - l2Inner π (centeredGibbs π O *ᵥ f) (centeredGibbs π O *ᵥ f) := by
    have hqq : l2Inner π (centeredGibbs π O *ᵥ f) (centeredGibbs π O *ᵥ f) =
        l2Inner π f (centeredGibbs π O *ᵥ f) := by
      rw [← l2Inner_mulVec_eq (isReversibleMeasure_centeredGibbs π O), Matrix.mulVec_mulVec,
        centeredGibbs_mul_self hπ_pos O hπ, l2Inner_comm]
    simp only [l2Inner_def, Pi.sub_apply] at hqq ⊢
    have heq : ∑ x : X, π x * ((f x - (centeredGibbs π O *ᵥ f) x) *
          (f x - (centeredGibbs π O *ᵥ f) x)) =
        ∑ x : X, π x * (f x * f x) -
          2 * ∑ x : X, π x * (f x * (centeredGibbs π O *ᵥ f) x) +
          ∑ x : X, π x * ((centeredGibbs π O *ᵥ f) x * (centeredGibbs π O *ᵥ f) x) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ by ring
    rw [heq, ← hqq]
    ring
  have hnn : 0 ≤ l2Inner π (f - centeredGibbs π O *ᵥ f) (f - centeredGibbs π O *ᵥ f) :=
    l2Inner_self_nonneg (fun x ↦ (hπ_pos x).le) _
  linarith

lemma sum_l2Inner_centeredGibbs_eq {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {B : Matrix X X ℝ} {μ : Fin (Fintype.card X - 1) → ℝ}
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    (O : Finpartition (Finset.univ : Finset X)) :
    ∑ j : Fin (Fintype.card X - 1),
        l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j) =
      (O.parts.card : ℝ) - 1 := by
  have hu1 : IsEigenbasisFor (1 : Matrix X X ℝ) π (fun _ ↦ 1) u := by
    rw [isEigenbasisFor_def]
    have h := (isEigenbasisFor_def B π μ u).mp hu
    exact ⟨h.1, h.2.1, fun j ↦ by simp⟩
  have htr := trace_centeredGibbs_mul_eq_sum_eigenbasis hπ hπ_pos hu1 O
  rw [Matrix.mul_one, trace_centeredGibbs hπ_pos O hπ] at htr
  simpa using htr.symm

end WithDecidableEq

/-- Sum of the first `m` entries of `μ : Fin (Fintype.card X - 1) → ℝ`. -/
def sumBottomEigVals (μ : Fin (Fintype.card X - 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin (Fintype.card X - 1), if j.1 < m then μ j else 0

lemma sumBottomEigVals_def (μ : Fin (Fintype.card X - 1) → ℝ) (m : ℕ) :
    sumBottomEigVals μ m = ∑ j : Fin (Fintype.card X - 1), if j.1 < m then μ j else 0 := by rfl

lemma sumBottomEigVals_eq_sum_fin {μ : Fin (Fintype.card X - 1) → ℝ} {m : ℕ}
    (hm : m ≤ Fintype.card X - 1) :
    sumBottomEigVals μ m = ∑ j : Fin m, μ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
  rw [sumBottomEigVals_def, ← sum_filter]
  refine Finset.sum_bij (fun (j : Fin (Fintype.card X - 1)) hj ↦
      ⟨j.1, by simp only [mem_filter, mem_univ, true_and] at hj; exact hj⟩)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
    (fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, by simp, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

lemma kyFan_le_sum_l2Inner_mulVec {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    {m : ℕ} (hm : m ≤ Fintype.card X - 1) {v : Fin m → X → ℝ}
    (hv_cent : ∀ i, v i ∈ centeredSubspace π)
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0) :
    sumBottomEigVals μ m ≤ ∑ i : Fin m, l2Inner π (v i) (B *ᵥ v i) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0; simp [sumBottomEigVals_def]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let c : Fin (Fintype.card X - 1) → ℝ := fun j ↦ ∑ i : Fin m, (l2Inner π (v i) (u j)) ^ 2
  have hc_nonneg (j : Fin (Fintype.card X - 1)) : 0 ≤ c j :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_le_one (j : Fin (Fintype.card X - 1)) : c j ≤ 1 := by
    let proj : X → ℝ := ∑ i : Fin m, l2Inner π (u j) (v i) • v i
    let err : X → ℝ := u j - proj
    have herr_nn : 0 ≤ l2Inner π err err := l2Inner_self_nonneg (fun x ↦ (hπ_pos x).le) err
    have hnorm_u : l2Inner π (u j) (u j) = 1 := by
      simpa using ((isEigenbasisFor_def B π μ u).mp hu).2.1 j j
    have hexp : l2Inner π err err = 1 - c j := by
      have h1 : ∀ a b : X → ℝ, l2Inner π (a - b) (a - b) =
          l2Inner π a a - 2 * l2Inner π a b + l2Inner π b b := by
        intro a b; simp only [l2Inner_def, Pi.sub_apply, mul_sum, ← sum_add_distrib,
          ← sum_sub_distrib]
        refine sum_congr rfl fun x _ ↦ by ring
      have h2 : l2Inner π (u j) proj = c j := by
        dsimp only [proj, c]
        rw [l2Inner_sum_smul_right]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [l2Inner_comm π (u j) (v i), sq]
      have h3 : l2Inner π proj proj = c j := by
        dsimp only [proj, c]
        rw [l2Inner_sum_smul_left]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [l2Inner_sum_smul_right]
        have hsum_orth : (∑ x : Fin m, l2Inner π (u j) (v x) * l2Inner π (v i) (v x)) =
            l2Inner π (u j) (v i) := by
          trans ∑ x : Fin m, if i = x then l2Inner π (u j) (v x) else 0
          · refine sum_congr rfl fun x _ ↦ ?_
            rw [hv_orth i x]
            split_ifs <;> ring
          · rw [Finset.sum_ite_eq]
            simp
        rw [hsum_orth, l2Inner_comm π (u j) (v i), sq]
      rw [h1, hnorm_u, h2, h3]
      ring
    linarith
  have hc_sum : ∑ j : Fin (Fintype.card X - 1), c j = m := by
    trans ∑ i : Fin m, ∑ j : Fin (Fintype.card X - 1), (l2Inner π (v i) (u j)) ^ 2
    · exact sum_comm
    · trans ∑ i : Fin m, l2Inner π (v i) (v i)
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [l2Inner_eq_sum_eigenbasis hπ hπ_pos hu (hv_cent i) (hv_cent i)]
        exact sum_congr rfl fun j _ ↦ by rw [sq]
      · simp [hv_orth]
  have hquad : ∑ i : Fin m, l2Inner π (v i) (B *ᵥ v i) =
      ∑ j : Fin (Fintype.card X - 1), μ j * c j := by
    trans ∑ i : Fin m, ∑ j : Fin (Fintype.card X - 1), μ j * (l2Inner π (v i) (u j)) ^ 2
    · exact sum_congr rfl fun i _ ↦ l2Inner_self_mulVec_eq_sum_eigenbasis hπ hπ_pos hu (hv_cent i)
    · rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ by rw [← mul_sum]
  let tau : ℝ := μ ⟨m - 1, by omega⟩
  have hdiff : ∑ j : Fin (Fintype.card X - 1), μ j * c j - sumBottomEigVals μ m =
      ∑ j : Fin (Fintype.card X - 1),
        (if j.1 < m then (tau - μ j) * (1 - c j) else (μ j - tau) * c j) := by
    rw [sumBottomEigVals_def]
    have hsum1 : ∑ j : Fin (Fintype.card X - 1), (if j.1 < m then (1 : ℝ) else 0) = m := by
      rw [← sum_filter]
      have hcard : (univ.filter fun j : Fin (Fintype.card X - 1) ↦ j.1 < m).card = m := by
        trans (Finset.range m).card
        · refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ by
            simp only [mem_filter, mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj)
            (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ⟨⟨r, Nat.lt_of_lt_of_le
              (Finset.mem_range.mp hr) hm⟩, by simp [Finset.mem_range.mp hr], rfl⟩)
        · simp
      simp [hcard]
    have hbal : tau * ∑ j : Fin (Fintype.card X - 1),
        (c j - if j.1 < m then (1 : ℝ) else 0) = 0 := by
      rw [sum_sub_distrib, hc_sum, hsum1, sub_self, mul_zero]
    have hsplit : ∑ j : Fin (Fintype.card X - 1),
          (if j.1 < m then (tau - μ j) * (1 - c j) else (μ j - tau) * c j) =
        ∑ j : Fin (Fintype.card X - 1),
          ((μ j * c j - (if j.1 < m then μ j else 0)) -
            tau * (c j - if j.1 < m then (1 : ℝ) else 0)) :=
      sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, sum_sub_distrib, sum_sub_distrib, ← mul_sum, hbal, sub_zero]
  have hnn : 0 ≤ ∑ j : Fin (Fintype.card X - 1),
      (if j.1 < m then (tau - μ j) * (1 - c j) else (μ j - tau) * c j) := by
    refine sum_nonneg fun j _ ↦ ?_
    split_ifs with hlt
    · exact mul_nonneg (sub_nonneg.mpr (hmono (show j ≤ ⟨m - 1, by omega⟩ by
        change j.1 ≤ m - 1; omega))) (sub_nonneg.mpr (hc_le_one j))
    · exact mul_nonneg (sub_nonneg.mpr (hmono (show ⟨m - 1, by omega⟩ ≤ j by
        change m - 1 ≤ j.1; omega))) (hc_nonneg j)
  linarith [hquad, hdiff, hnn]

lemma sumBottomEigVals_le_trace_centeredGibbs_mul [DecidableEq X] {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    (O : Finpartition (Finset.univ : Finset X)) :
    sumBottomEigVals μ (O.parts.card - 1) ≤ (centeredGibbs π O * B).trace := by
  have hdim : Module.finrank ℝ (centeredBlockEuclidSubspace π O) = O.parts.card - 1 :=
    finrank_centeredBlockEuclidSubspace hπ_pos O hπ
  have hm_le : O.parts.card - 1 ≤ Fintype.card X - 1 := by
    have hle :=
      Submodule.finrank_mono (centeredBlockEuclidSubspace_le_meanZeroSubmodule hπ_pos O hπ)
    have hmz := finrank_meanZeroSubmodule hπ
    omega
  let b := (stdOrthonormalBasis ℝ (centeredBlockEuclidSubspace π O)).reindex (finCongr hdim)
  let v : Fin (O.parts.card - 1) → X → ℝ := fun i ↦ sqrtDiv π (b i : EuclideanSpace ℝ X)
  have hv_cent (i : Fin (O.parts.card - 1)) : v i ∈ centeredSubspace π :=
    ((mem_centeredBlockSubspace_iff π O _).mp
      ((mem_centeredBlockEuclidSubspace_iff hπ_pos O hπ _).mp (b i).2)).1
  have hv_orth (i j : Fin (O.parts.card - 1)) :
      l2Inner π (v i) (v j) = if i = j then 1 else 0 := by
    rw [show v i = sqrtDiv π (b i : EuclideanSpace ℝ X) from rfl,
      show v j = sqrtDiv π (b j : EuclideanSpace ℝ X) from rfl,
      inner_sqrtDiv_eq_l2Inner hπ_pos]
    simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
  rw [trace_centeredGibbs_mul_eq_sum_orthonormalBasis hπ_pos O hπ B b]
  exact kyFan_le_sum_l2Inner_mulVec hπ hπ_pos hmono hu hm_le hv_cent hv_orth

/-- Frame characterization of the sum of the bottom `m` eigenvalues of a reversible matrix `B`
on $\ell^2_0(\pi)$. -/
theorem sumBottomEigVals_eq_sInf_frame {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    {m : ℕ} (hm : m ≤ Fintype.card X - 1) :
    sumBottomEigVals μ m = sInf {s : ℝ | ∃ v : Fin m → X → ℝ,
      (∀ i, v i ∈ centeredSubspace π) ∧
      (∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0) ∧
      s = ∑ i : Fin m, l2Inner π (v i) (B *ᵥ v i)} := by
  let S : Set ℝ := {s : ℝ | ∃ v : Fin m → X → ℝ,
    (∀ i, v i ∈ centeredSubspace π) ∧
    (∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0) ∧
    s = ∑ i : Fin m, l2Inner π (v i) (B *ᵥ v i)}
  have hmem : sumBottomEigVals μ m ∈ S := by
    let v : Fin m → X → ℝ := fun i ↦ u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
    have hprop := (isEigenbasisFor_def B π μ u).mp hu
    refine ⟨v, fun i ↦ hprop.1 _, fun i j ↦ ?_, ?_⟩
    · have h := hprop.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
      simpa [Fin.ext_iff] using h
    · rw [sumBottomEigVals_eq_sum_fin hm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show v i = u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ from rfl, hprop.2.2,
        l2Inner_comm, l2Inner_smul_left]
      have h1 : l2Inner π (u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)
          (u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) = 1 := by
        simpa using hprop.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
      rw [h1, mul_one]
  refine le_antisymm ?_ (csInf_le ⟨sumBottomEigVals μ m, fun s hs ↦ by
    obtain ⟨v, hvc, hvo, rfl⟩ := hs
    exact kyFan_le_sum_l2Inner_mulVec hπ hπ_pos hmono hu hm hvc hvo⟩ hmem)
  exact le_csInf ⟨sumBottomEigVals μ m, hmem⟩ fun s hs ↦ by
    obtain ⟨v, hvc, hvo, rfl⟩ := hs
    exact kyFan_le_sum_l2Inner_mulVec hπ hπ_pos hmono hu hm hvc hvo

/-- Ky Fan subspace variational characterization of the sum of the bottom `m` eigenvalues of `B`
on $\ell^2_0(\pi)$. -/
theorem sumBottomEigVals_eq_sInf {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    {m : ℕ} (hm : m ≤ Fintype.card X - 1) :
    sumBottomEigVals μ m = sInf {s : ℝ | ∃ (U : Submodule ℝ (EuclideanSpace ℝ X))
      (b : OrthonormalBasis (Fin m) ℝ U), U ≤ meanZeroSubmodule π ∧
      s = ∑ i : Fin m, l2Inner π (sqrtDiv π (b i : EuclideanSpace ℝ X))
        (B *ᵥ sqrtDiv π (b i : EuclideanSpace ℝ X))} := by
  let S : Set ℝ := {s : ℝ | ∃ (U : Submodule ℝ (EuclideanSpace ℝ X))
    (b : OrthonormalBasis (Fin m) ℝ U), U ≤ meanZeroSubmodule π ∧
    s = ∑ i : Fin m, l2Inner π (sqrtDiv π (b i : EuclideanSpace ℝ X))
      (B *ᵥ sqrtDiv π (b i : EuclideanSpace ℝ X))}
  have hmem : sumBottomEigVals μ m ∈ S := by
    let b0 := eigenOrthonormalBasis hπ hπ_pos hu
    let b0_vec : Fin m → EuclideanSpace ℝ X := fun i ↦
      (b0 ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : EuclideanSpace ℝ X)
    let U : Submodule ℝ (EuclideanSpace ℝ X) := Submodule.span ℝ (Set.range b0_vec)
    have hU_sub : U ≤ meanZeroSubmodule π := Submodule.span_le.mpr fun _ hx ↦ by
      obtain ⟨i, rfl⟩ := hx; exact (b0 _).2
    have horth_amb : Orthonormal ℝ b0_vec := by
      rw [orthonormal_iff_ite]
      intro i j
      simpa [b0_vec, Submodule.coe_inner, Fin.ext_iff] using
        orthonormal_iff_ite.mp b0.orthonormal
          ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
    have horth : Orthonormal ℝ (fun i : Fin m ↦
        (⟨b0_vec i, Submodule.subset_span ⟨i, rfl⟩⟩ : U)) := by
      rw [orthonormal_iff_ite]
      intro i j
      exact orthonormal_iff_ite.mp horth_amb i j
    have hfin : Module.finrank ℝ U = Fintype.card (Fin m) :=
      finrank_span_eq_card horth_amb.linearIndependent
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin m ↦
        (⟨b0_vec i, Submodule.subset_span ⟨i, rfl⟩⟩ : U)) := by
      refine (Submodule.eq_top_of_finrank_eq ?_).ge
      rw [finrank_span_eq_card horth.linearIndependent, hfin]
    let b : OrthonormalBasis (Fin m) ℝ U := OrthonormalBasis.mk horth hsp
    refine ⟨U, b, hU_sub, ?_⟩
    rw [sumBottomEigVals_eq_sum_fin hm]
    refine sum_congr rfl fun i _ ↦ ?_
    have hbi : (b i : EuclideanSpace ℝ X) = sqrtMul π (u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) := by
      have hcoe := congrFun (OrthonormalBasis.coe_mk horth hsp) i
      exact (congrArg (fun w : U ↦ (w : EuclideanSpace ℝ X)) hcoe).trans
        (eigenOrthonormalBasis_apply hπ hπ_pos hu _)
    rw [hbi, sqrtDiv_sqrtMul hπ_pos]
    have hprop := (isEigenbasisFor_def B π μ u).mp hu
    rw [hprop.2.2, l2Inner_comm, l2Inner_smul_left]
    have h1 : l2Inner π (u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)
        (u ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) = 1 := by
      simpa using hprop.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
    rw [h1, mul_one]
  have hlb : ∀ s ∈ S, sumBottomEigVals μ m ≤ s := by
    rintro s ⟨U, b, hU_sub, rfl⟩
    refine kyFan_le_sum_l2Inner_mulVec hπ hπ_pos hmono hu hm
      (fun i ↦ (sqrtDiv_mem_centeredSubspace_iff hπ_pos _).mpr (hU_sub (b i).2))
      (fun i j ↦ ?_)
    rw [inner_sqrtDiv_eq_l2Inner hπ_pos]
    simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
  exact le_antisymm (le_csInf ⟨sumBottomEigVals μ m, hmem⟩ hlb)
    (csInf_le ⟨sumBottomEigVals μ m, hlb⟩ hmem)

section WithDecidableEqBounds

variable [DecidableEq X]

/-- Spectral relaxation lower bound (`eq:Ky-Fan`):
$L_{k-1} = \sum_{j=1}^{k-1} \eta_j$. -/
noncomputable def relaxedLowerBound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) : ℝ :=
  sumBottomEigVals (sqEigVal hP hrev hπ hπ_pos) (k - 1)

lemma relaxedLowerBound_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) :
    relaxedLowerBound hP hrev hπ hπ_pos k =
      sumBottomEigVals (sqEigVal hP hrev hπ hπ_pos) (k - 1) := by rfl

lemma relaxedLowerBound_eq_sum_fin {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {k : ℕ} (hk : k ≤ Fintype.card X) :
    relaxedLowerBound hP hrev hπ hπ_pos k =
      ∑ j : Fin (k - 1), sqEigVal hP hrev hπ hπ_pos ⟨j.1, by omega⟩ :=
  sumBottomEigVals_eq_sum_fin (by omega)

/-- Ky Fan variational characterization (`eq:Ky-Fan`):
$L_{k-1} = \min_{\dim U = k-1,\; U \subset \ell^2_0(\pi)} \sum_{j=1}^{k-1}
\langle u_j, P^2 u_j \rangle_\pi$. -/
theorem relaxedLowerBound_eq_sInf {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {k : ℕ} (hk : k ≤ Fintype.card X) :
    relaxedLowerBound hP hrev hπ hπ_pos k =
      sInf {s : ℝ | ∃ (U : Submodule ℝ (EuclideanSpace ℝ X))
        (b : OrthonormalBasis (Fin (k - 1)) ℝ U), U ≤ meanZeroSubmodule π ∧
        s = ∑ i : Fin (k - 1), l2Inner π (sqrtDiv π (b i : EuclideanSpace ℝ X))
          ((P ^ 2) *ᵥ sqrtDiv π (b i : EuclideanSpace ℝ X))} :=
  sumBottomEigVals_eq_sInf hπ hπ_pos (monotone_sqEigVal hP hrev hπ hπ_pos)
    (isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos) (by omega)

/-- Spectral relaxation lower bound for a single partition (`eq:relaxation-lower-bound`):
$L_{k-1} \le F(\mathcal O)$ for every $k$-block partition $\mathcal O$. -/
theorem relaxedLowerBound_le_frobeniusObj {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    relaxedLowerBound hP hrev hπ hπ_pos O.parts.card ≤ frobeniusObj P π O := by
  rw [frobeniusObj_eq_trace hP hrev hπ hπ_pos O, relaxedLowerBound_def]
  exact sumBottomEigVals_le_trace_centeredGibbs_mul hπ hπ_pos
    (monotone_sqEigVal hP hrev hπ hπ_pos) (isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos) O

/-- Spectral relaxation lower bound (`eq:relaxation-lower-bound`):
$L_{k-1} \le \inf_{|\mathcal O| = k} F(\mathcal O)$. -/
theorem relaxedLowerBound_le_sInf_frobeniusObj {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {k : ℕ}
    (hne : ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k) :
    relaxedLowerBound hP hrev hπ hπ_pos k ≤
      sInf {r : ℝ | ∃ O : Finpartition (Finset.univ : Finset X),
        O.parts.card = k ∧ r = frobeniusObj P π O} := by
  obtain ⟨O₀, hO₀⟩ := hne
  refine le_csInf ⟨frobeniusObj P π O₀, O₀, hO₀, rfl⟩ ?_
  rintro r ⟨O, rfl, rfl⟩
  exact relaxedLowerBound_le_frobeniusObj hP hrev hπ hπ_pos O

end WithDecidableEqBounds

/-- Any normalized eigenvector of a reversible operator `B` on $\ell^2_0(\pi)$ with eigenvalue
`μ 0` extends to a full $\pi$-orthonormal eigenbasis of `B` with the same eigenvalue list `μ`
and first vector equal to `w`. -/
lemma exists_isEigenbasisFor_cons_first [Nontrivial X] {B : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure B π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {w : X → ℝ}
    (hw_cent : w ∈ centeredSubspace π) (hw_norm : l2Inner π w w = 1)
    (hw_eig : B *ᵥ w = μ ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩ • w) :
    ∃ u' : Fin (Fintype.card X - 1) → X → ℝ,
      IsEigenbasisFor B π μ u' ∧
        u' ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩ = w := by
  classical
  have hcard : 0 < Fintype.card X - 1 := by
    have := Fintype.one_lt_card (α := X); omega
  let j0 : Fin (Fintype.card X - 1) := ⟨0, hcard⟩
  let S0 : Type _ := {j : Fin (Fintype.card X - 1) // μ j = μ j0}
  let s0j0 : S0 := ⟨j0, rfl⟩
  let b := eigenOrthonormalBasis hπ hπ_pos hu
  let W0 : Submodule ℝ (meanZeroSubmodule π) :=
    Submodule.span ℝ (Set.range fun j : S0 ↦ b j.1)
  have hW0_eig : ∀ v ∈ W0,
      B *ᵥ sqrtDiv π (v : EuclideanSpace ℝ X) = μ j0 • sqrtDiv π (v : EuclideanSpace ℝ X) := by
    intro v hv
    refine Submodule.span_induction (p := fun (v : meanZeroSubmodule π) _ ↦
      B *ᵥ sqrtDiv π (v : EuclideanSpace ℝ X) = μ j0 • sqrtDiv π (v : EuclideanSpace ℝ X))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      rw [show ((b j.1 : meanZeroSubmodule π) : EuclideanSpace ℝ X) = sqrtMul π (u j.1) from
        eigenOrthonormalBasis_apply hπ hπ_pos hu j.1, sqrtDiv_sqrtMul hπ_pos,
        ((isEigenbasisFor_def B π μ u).mp hu).2.2 j.1, j.2]
    · simp only [ZeroMemClass.coe_zero, PiLp.zero_apply, sqrtDiv_def, zero_div]
      change B *ᵥ (0 : X → ℝ) = μ j0 • (0 : X → ℝ)
      simp
    · intro x y _ _ hx hy
      have hx' : B *ᵥ (sqrtDiv π (x : EuclideanSpace ℝ X) +
          sqrtDiv π (y : EuclideanSpace ℝ X)) =
          B *ᵥ sqrtDiv π (x : EuclideanSpace ℝ X) +
          B *ᵥ sqrtDiv π (y : EuclideanSpace ℝ X) := Matrix.mulVec_add _ _ _
      have hadd : sqrtDiv π ((x + y : meanZeroSubmodule π) : EuclideanSpace ℝ X) =
          sqrtDiv π (x : EuclideanSpace ℝ X) + sqrtDiv π (y : EuclideanSpace ℝ X) := by
        ext z; simp [sqrtDiv_apply, add_div]
      rw [hadd, hx', hx, hy, ← smul_add]
    · intro c x _ hx
      have hsmul : sqrtDiv π ((c • x : meanZeroSubmodule π) : EuclideanSpace ℝ X) =
          c • sqrtDiv π (x : EuclideanSpace ℝ X) := by
        ext z; simp [sqrtDiv_apply, mul_div_assoc]
      rw [hsmul, Matrix.mulVec_smul, hx, smul_comm]
  let vw : meanZeroSubmodule π :=
    ⟨sqrtMul π w, (sqrtMul_mem_meanZeroSubmodule_iff (fun x ↦ (hπ_pos x).le) w).mpr hw_cent⟩
  have hvw_orth (j : Fin (Fintype.card X - 1)) (hj : μ j ≠ μ j0) : ⟪vw, b j⟫ = 0 := by
    have heq : μ j0 * l2Inner π w (u j) = μ j * l2Inner π w (u j) := by
      calc μ j0 * l2Inner π w (u j) = l2Inner π (μ j0 • w) (u j) := by
            rw [l2Inner_smul_left]
        _ = l2Inner π (B *ᵥ w) (u j) := by rw [hw_eig]
        _ = l2Inner π w (B *ᵥ u j) := l2Inner_mulVec_eq hrev w (u j)
        _ = l2Inner π w (μ j • u j) := by
            rw [((isEigenbasisFor_def B π μ u).mp hu).2.2 j]
        _ = μ j * l2Inner π w (u j) := by
            rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]
    have hzero : l2Inner π w (u j) = 0 := by
      by_contra hnz
      exact hj (mul_right_cancel₀ hnz heq).symm
    change ⟪sqrtMul π w, (b j : EuclideanSpace ℝ X)⟫ = 0
    rw [eigenOrthonormalBasis_apply hπ hπ_pos hu j,
      inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le), hzero]
  have hvw_mem : vw ∈ W0 := by
    have hrepr := b.sum_repr' vw
    have hsplit : vw = ∑ j : S0, ⟪b j.1, vw⟫ • b j.1 := by
      conv_lhs => rw [← hrepr]
      rw [← Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ μ j = μ j0)]
      have hother : ∑ j : {j : Fin (Fintype.card X - 1) // ¬ μ j = μ j0},
          ⟪b j.1, vw⟫ • b j.1 = 0 := by
        refine sum_eq_zero fun j _ ↦ ?_
        rw [real_inner_comm, hvw_orth j.1 j.2, zero_smul]
      rw [hother, add_zero]
    rw [hsplit]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let vw0 : W0 := ⟨vw, hvw_mem⟩
  have horth_bS0 : Orthonormal ℝ (fun j : S0 ↦ b j.1) :=
    b.orthonormal.comp _ Subtype.coe_injective
  have hfinW0 : Module.finrank ℝ W0 = Fintype.card S0 :=
    finrank_span_eq_card horth_bS0.linearIndependent
  have hvw0_norm : ‖vw0‖ = 1 := by
    have hsq : ‖vw0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪sqrtMul π w, sqrtMul π w⟫ = 1
      rw [inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le), hw_norm]
    nlinarith [norm_nonneg vw0]
  let vmap : S0 → W0 := fun _ ↦ vw0
  have hv_single : Orthonormal ℝ (({s0j0} : Set S0).domRestrict vmap) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [Set.mem_singleton_iff] at ha hc
    have hac : (⟨a, ha⟩ : {x : S0 // x ∈ ({s0j0} : Set S0)}) = ⟨c, hc⟩ :=
      Subtype.ext (ha.trans hc.symm)
    simp only [hac, ↓reduceIte, Set.domRestrict_apply, vmap, real_inner_self_eq_norm_sq,
      hvw0_norm, one_pow]
  obtain ⟨e0, he0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hfinW0 hv_single
  let u' : Fin (Fintype.card X - 1) → X → ℝ := fun j ↦
    if hj : μ j = μ j0 then sqrtDiv π ((e0 ⟨j, hj⟩ : W0) : EuclideanSpace ℝ X) else u j
  refine ⟨u', ?_, ?_⟩
  · rw [isEigenbasisFor_def]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      dsimp only [u']
      split_ifs with hj
      · rw [sqrtDiv_mem_centeredSubspace_iff hπ_pos]
        exact ((e0 ⟨j, hj⟩ : W0) : meanZeroSubmodule π).2
      · exact ((isEigenbasisFor_def B π μ u).mp hu).1 j
    · intro i j
      dsimp only [u']
      by_cases hi : μ i = μ j0 <;> by_cases hj : μ j = μ j0 <;> simp only [hi, hj, ↓reduceDIte]
      · rw [inner_sqrtDiv_eq_l2Inner hπ_pos]
        have h := orthonormal_iff_ite.mp e0.orthonormal ⟨i, hi⟩ ⟨j, hj⟩
        have heq : (⟨i, hi⟩ : S0) = ⟨j, hj⟩ ↔ i = j := by simp [Subtype.ext_iff]
        simpa [Submodule.coe_inner, heq] using h
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp only [hij, ↓reduceIte]
        have hmem : ((e0 ⟨i, hi⟩ : W0) : meanZeroSubmodule π) ∈ W0 := (e0 ⟨i, hi⟩).2
        have hb_orth : ∀ y ∈ W0, ⟪(y : meanZeroSubmodule π), b j⟫ = 0 := fun y hy ↦ by
          refine Submodule.span_induction (p := fun y _ ↦ ⟪y, b j⟫ = 0) ?_ (by simp)
            (fun x z _ _ hx hz ↦ by rw [inner_add_left, hx, hz, add_zero])
            (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero])
            (show y ∈ Submodule.span ℝ (Set.range fun j : S0 ↦ b j.1) from hy)
          rintro _ ⟨l, rfl⟩
          have hne : l.1 ≠ j := fun h ↦ hj (h ▸ l.2)
          exact b.orthonormal.2 hne
        rw [← inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le), sqrtMul_sqrtDiv hπ_pos]
        have hb0 := hb_orth _ hmem
        change ⟪(((e0 ⟨i, hi⟩ : W0) : meanZeroSubmodule π) : EuclideanSpace ℝ X),
          (b j : EuclideanSpace ℝ X)⟫ = 0 at hb0
        rwa [eigenOrthonormalBasis_apply hπ hπ_pos hu j] at hb0
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp only [hij, ↓reduceIte]
        have hmem : ((e0 ⟨j, hj⟩ : W0) : meanZeroSubmodule π) ∈ W0 := (e0 ⟨j, hj⟩).2
        have hb_orth : ∀ y ∈ W0, ⟪(y : meanZeroSubmodule π), b i⟫ = 0 := fun y hy ↦ by
          refine Submodule.span_induction (p := fun y _ ↦ ⟪y, b i⟫ = 0) ?_ (by simp)
            (fun x z _ _ hx hz ↦ by rw [inner_add_left, hx, hz, add_zero])
            (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero])
            (show y ∈ Submodule.span ℝ (Set.range fun j : S0 ↦ b j.1) from hy)
          rintro _ ⟨l, rfl⟩
          have hne : l.1 ≠ i := fun h ↦ hi (h ▸ l.2)
          exact b.orthonormal.2 hne
        rw [← inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le), sqrtMul_sqrtDiv hπ_pos,
          real_inner_comm]
        have hb0 := hb_orth _ hmem
        change ⟪(((e0 ⟨j, hj⟩ : W0) : meanZeroSubmodule π) : EuclideanSpace ℝ X),
          (b i : EuclideanSpace ℝ X)⟫ = 0 at hb0
        rwa [eigenOrthonormalBasis_apply hπ hπ_pos hu i] at hb0
      · exact ((isEigenbasisFor_def B π μ u).mp hu).2.1 i j
    · intro j
      dsimp only [u']
      split_ifs with hj
      · rw [hW0_eig _ (e0 ⟨j, hj⟩).2, hj]
      · exact ((isEigenbasisFor_def B π μ u).mp hu).2.2 j
  · dsimp only [u']
    split_ifs with hj0
    · rw [he0 s0j0 (Set.mem_singleton s0j0)]
      change sqrtDiv π (sqrtMul π w) = w
      exact sqrtDiv_sqrtMul hπ_pos w
    · exact absurd rfl hj0

end SpectralRelaxation

end Papers.arxiv_2608_21466

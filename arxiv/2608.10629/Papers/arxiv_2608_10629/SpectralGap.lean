module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Kamal Lochan Patra, "Spectral
   gap of the normalized distance Laplacian", arXiv:2608.10629,
   https://arxiv.org/abs/2608.10629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10629.QuadraticForm
public import Mathlib.Topology.Defs.Filter
import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Spectral Gap of the Normalized Distance Laplacian

This module establishes the sharp lower bound on the spectral gap of the normalized distance
Laplacian of a finite connected graph of order at least two in terms of the maximum transmission,
computes the transmissions and distance spectrum of balanced complete bipartite graphs `K_{m,m}`,
characterizes equality as isomorphism to `K_{m,m}`, and deduces the strict `2 / 3` lower bound,
the earlier Byrne–Johnston–Schildkraut–Tait bound, and asymptotic tightness as `m → ∞`, all under
standard Lean axioms.

## Main declarations

- **Courant–Fischer lower bound**: `dotProduct_transmissionMatrix_le_maxTransmission_mul`,
  `claim_inequality_proof`.
- **Balanced complete bipartite graphs**: `bipartiteSign` (with `_def`, `_inl`, `_inr` API),
  `connected_completeBipartiteGraph_same`, `dist_completeBipartiteGraph_same`,
  `transmission_completeBipartiteGraph_same`, `maxTransmission_completeBipartiteGraph_same`,
  `normDistLapMatrix_completeBipartiteGraph_same`,
  `distanceMatrix_mulVec_one_completeBipartiteGraph_same`,
  `distanceMatrix_mulVec_bipartiteSign_completeBipartiteGraph_same`,
  `distanceMatrix_mulVec_zeroSideSum_completeBipartiteGraph_same`,
  `normDistLapEigenvalue_one_completeBipartiteGraph_same`.
- **Equality characterization**: `claim_equality_analysis`.
- **Main theorem and corollaries**: `spectral_gap_main`, `spectral_gap_gt_two_thirds`,
  `conjecture_spectral_gap`, `spectral_gap_ge_byrne_johnston_schildkraut_tait`,
  `tendsto_spectral_gap_completeBipartiteGraph_same`.
-/

public section

namespace Papers.arxiv_2608_10629

open SimpleGraph Matrix

/-! ### 1. Transmission Quadratic Bound and Courant–Fischer Lower Bound -/

section InequalityProof

variable {V : Type*} [Fintype V]

/-- The transmission quadratic form is bounded above by the maximum transmission times the squared
Euclidean norm. -/
theorem dotProduct_transmissionMatrix_le_maxTransmission_mul [DecidableEq V]
    (G : SimpleGraph V) (y : V → ℝ) :
    dotProduct y (G.transmissionMatrix ℝ *ᵥ y) ≤ (G.maxTransmission : ℝ) * dotProduct y y := by
  simp only [dotProduct, Matrix.mulVec, G.transmissionMatrix_def, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hle : (G.transmission u : ℝ) ≤ (G.maxTransmission : ℝ) :=
    Nat.cast_le.mpr (G.transmission_le_maxTransmission u)
  have hmul : (G.transmission u : ℝ) * (y u * y u) ≤ (G.maxTransmission : ℝ) * (y u * y u) :=
    mul_le_mul_of_nonneg_right hle (mul_self_nonneg (y u))
  linarith

private def sumLinearMap : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ u : V, LinearMap.proj u

private lemma sumLinearMap_apply (y : V → ℝ) : (sumLinearMap (V := V)) y = ∑ u : V, y u := by
  simp [sumLinearMap, LinearMap.sum_apply]

private lemma finrank_ker_sumLinearMap [Nonempty V] :
    Module.finrank ℝ (LinearMap.ker (sumLinearMap (V := V))) = Fintype.card V - 1 := by
  classical
  have hsurj : Function.Surjective (sumLinearMap (V := V)) := by
    intro c
    let v₀ : V := Classical.arbitrary V
    refine ⟨Pi.single v₀ c, ?_⟩
    rw [sumLinearMap_apply, Finset.sum_eq_single v₀]
    · simp
    · intro u _ huv
      simp [Pi.single_eq_of_ne huv]
    · intro h
      exact (h (Finset.mem_univ v₀)).elim
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumLinearMap (V := V))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi] at hrk
  omega

private lemma mulVecLin_sqrtTransmission_injective [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    Function.Injective (Matrix.mulVecLin G.sqrtTransmissionMatrix) := by
  intro y₁ y₂ h
  funext u
  have hu := congrFun h u
  simp only [Matrix.mulVecLin_apply, G.sqrtTransmissionMatrix_mulVec_apply] at hu
  have hpos : 0 < Real.sqrt (G.transmission u) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos u))
  exact mul_left_cancel₀ hpos.ne' hu

private lemma dotProduct_sqrtTransmission_self [DecidableEq V] (G : SimpleGraph V) (y : V → ℝ) :
    dotProduct (G.sqrtTransmissionMatrix *ᵥ y) (G.sqrtTransmissionMatrix *ᵥ y) =
      dotProduct y (G.transmissionMatrix ℝ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, G.sqrtTransmissionMatrix_def, G.transmissionMatrix_def,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsq : Real.sqrt (G.transmission u) * Real.sqrt (G.transmission u) =
      (G.transmission u : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  linear_combination (y u * y u) * hsq

private lemma dotProduct_distLapMatrix_eq_sub [DecidableEq V] (G : SimpleGraph V) (y : V → ℝ) :
    dotProduct y (G.distLapMatrix ℝ *ᵥ y) =
      dotProduct y (G.transmissionMatrix ℝ *ᵥ y) - dotProduct y (G.distanceMatrix ℝ *ᵥ y) := by
  rw [G.distLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub]

private noncomputable def sqrtTransZeroSumSubspace [DecidableEq V] (G : SimpleGraph V) :
    Submodule ℝ (V → ℝ) :=
  (LinearMap.ker (sumLinearMap (V := V))).map (Matrix.mulVecLin G.sqrtTransmissionMatrix)

private lemma finrank_sqrtTransZeroSumSubspace [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (sqrtTransZeroSumSubspace G) = Fintype.card V - 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hlin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (Matrix.mulVecLin G.sqrtTransmissionMatrix)
      (mulVecLin_sqrtTransmission_injective hG) (LinearMap.ker (sumLinearMap (V := V))))
  exact hlin.symm.trans finrank_ker_sumLinearMap

private lemma lower_bound_le_rayleighQuotient_sqrtTrans [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {y : V → ℝ} (hy0 : y ≠ 0)
    (hy : ∑ u : V, y u = 0) :
    2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ≤
      Matrix.rayleighQuotient G.normDistLapMatrix (G.sqrtTransmissionMatrix *ᵥ y) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hx0 : G.sqrtTransmissionMatrix *ᵥ y ≠ 0 := fun h ↦
    hy0 (mulVecLin_sqrtTransmission_injective hG (by simpa using h))
  rw [Matrix.le_rayleighQuotient_iff hx0, G.dotProduct_normDistLapMatrix_mulVec_sqrtTransmission,
    dotProduct_sqrtTransmission_self, dotProduct_distLapMatrix_eq_sub]
  have ht_pos : 0 < (G.maxTransmission : ℝ) := Nat.cast_pos.mpr hG.maxTransmission_pos
  have hT_le := dotProduct_transmissionMatrix_le_maxTransmission_mul G y
  have hTD := claim_T_D_inequality hG hy0 hy
  have hdiv : 4 / (G.maxTransmission : ℝ) * dotProduct y (G.transmissionMatrix ℝ *ᵥ y) ≤
      4 * dotProduct y y := by
    have hmul :=
      mul_le_mul_of_nonneg_left hT_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht_pos.le)
    have hsimp : 4 / (G.maxTransmission : ℝ) * ((G.maxTransmission : ℝ) * dotProduct y y) =
        4 * dotProduct y y := by
      field_simp [ht_pos.ne']
    linarith
  have h3 : (2 / 3 + 4 / (3 * (G.maxTransmission : ℝ))) *
      dotProduct y (G.transmissionMatrix ℝ *ᵥ y) =
      (2 * dotProduct y (G.transmissionMatrix ℝ *ᵥ y) +
        4 / (G.maxTransmission : ℝ) * dotProduct y (G.transmissionMatrix ℝ *ᵥ y)) / 3 := by
    field_simp [ht_pos.ne']
  linarith

private lemma subspaceInfNonZero_sqrtTrans_le_eigenvalue_one [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Matrix.subspaceInfNonZero (Matrix.rayleighQuotient G.normDistLapMatrix)
        (sqrtTransZeroSumSubspace G) ≤
      G.normDistLapEigenvalue ⟨1, hn⟩ := by
  rw [G.normDistLapEigenvalue_def,
    G.isHermitian_normDistLapMatrix.eigenvaluesInc_eq_maxMinFunctional ⟨1, hn⟩,
    Matrix.maxMinFunctional_def]
  have hbdd : BddAbove {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = Fintype.card V - 1 ∧
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient G.normDistLapMatrix) F = r} := by
    refine ⟨2, ?_⟩
    rintro r ⟨F, hF, rfl⟩
    have hFne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF; omega
    obtain ⟨x, hxF, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
    rw [Matrix.subspaceInfNonZero_def]
    refine le_trans (csInf_le (G.isHermitian_normDistLapMatrix.bddBelow_rayleighQuotient F)
      ⟨x, hxF, hx0, rfl⟩) ?_
    rw [Matrix.rayleighQuotient_le_iff hx0]
    exact G.dotProduct_normDistLapMatrix_mulVec_le_two_mul x
  exact le_csSup hbdd ⟨sqrtTransZeroSumSubspace G, finrank_sqrtTransZeroSumSubspace hG hn, rfl⟩

/-- For any finite connected graph of order at least two, the spectral gap of its normalized
distance Laplacian is at least `2 / 3 + 4 / (3 * t_max)`. -/
theorem claim_inequality_proof {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ≤ G.normDistLapEigenvalue ⟨1, hn⟩ := by
  classical
  refine le_trans ?_ (subspaceInfNonZero_sqrtTrans_le_eigenvalue_one hG hn)
  rw [Matrix.subspaceInfNonZero_def]
  have hne : {r : ℝ | ∃ x ∈ sqrtTransZeroSumSubspace G, x ≠ 0 ∧
      Matrix.rayleighQuotient G.normDistLapMatrix x = r}.Nonempty := by
    have hdim := finrank_sqrtTransZeroSumSubspace hG hn
    have hU : sqrtTransZeroSumSubspace G ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact ⟨Matrix.rayleighQuotient G.normDistLapMatrix x, x, hxU, hx0, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨x, hxU, hx0, rfl⟩
  obtain ⟨y, hy_ker, rfl⟩ := hxU
  have hy_sum : ∑ u : V, y u = 0 := by rw [← sumLinearMap_apply]; exact hy_ker
  have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
  exact lower_bound_le_rayleighQuotient_sqrtTrans hG hn hy0 hy_sum

end InequalityProof

/-! ### 2. Spectrum and Transmissions of Balanced Complete Bipartite Graphs -/

section CompleteBipartite

/-- Balanced sign vector taking value `1` on the left part and `-1` on the right part of
`Fin m ⊕ Fin m`. -/
def bipartiteSign (m : ℕ) : Fin m ⊕ Fin m → ℝ :=
  fun u ↦ match u with
    | Sum.inl _ => 1
    | Sum.inr _ => -1

/-- Unapplied defining equation for `bipartiteSign`. -/
theorem bipartiteSign_def (m : ℕ) :
    bipartiteSign m = fun u ↦ match u with | Sum.inl _ => 1 | Sum.inr _ => -1 := by rfl

/-- Evaluation of `bipartiteSign` on a left-part vertex. -/
@[simp] theorem bipartiteSign_inl (m : ℕ) (i : Fin m) :
    bipartiteSign m (Sum.inl i) = 1 := by rfl

/-- Evaluation of `bipartiteSign` on a right-part vertex. -/
@[simp] theorem bipartiteSign_inr (m : ℕ) (j : Fin m) :
    bipartiteSign m (Sum.inr j) = -1 := by rfl

/-- The balanced complete bipartite graph `K_{m,m}` is connected for `m ≥ 1`. -/
theorem connected_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).Connected := by
  let z : Fin m := ⟨0, hm⟩
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl z⟩
  refine ⟨fun u v ↦ ?_⟩
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inl i) (Sum.inr z) := by simp
      have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inr z) (Sum.inl j) := by simp
      exact h1.reachable.trans h2.reachable
    | inr j => exact SimpleGraph.Adj.reachable (by simp)
  | inr i =>
    cases v with
    | inl j => exact SimpleGraph.Adj.reachable (by simp)
    | inr j =>
      have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inr i) (Sum.inl z) := by simp
      have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inl z) (Sum.inr j) := by simp
      exact h1.reachable.trans h2.reachable

/-- Exact distance formula in the balanced complete bipartite graph `K_{m,m}` for `m ≥ 1`:
`0` on the diagonal, `1` across parts, and `2` between distinct vertices in the same part. -/
theorem dist_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) (u v : Fin m ⊕ Fin m) :
    (completeBipartiteGraph (Fin m) (Fin m)).dist u v =
      if u = v then 0 else if u.isLeft ≠ v.isLeft then 1 else 2 := by
  have hK := connected_completeBipartiteGraph_same hm
  split_ifs with huv hside
  · subst huv
    exact SimpleGraph.dist_self
  · rw [(completeBipartiteGraph (Fin m) (Fin m)).dist_eq_one_iff_adj]
    cases u <;> cases v <;> simp at hside ⊢
  · have hsame : u.isLeft = v.isLeft := not_ne_iff.mp hside
    have hnotadj : ¬ (completeBipartiteGraph (Fin m) (Fin m)).Adj u v := by
      cases u <;> cases v <;> simp at hsame ⊢
    have hne0 : (completeBipartiteGraph (Fin m) (Fin m)).dist u v ≠ 0 :=
      (hK.pos_dist_of_ne huv).ne'
    have hne1 : (completeBipartiteGraph (Fin m) (Fin m)).dist u v ≠ 1 :=
      fun h1 ↦ hnotadj ((completeBipartiteGraph (Fin m) (Fin m)).dist_eq_one_iff_adj.mp h1)
    have hle2 : (completeBipartiteGraph (Fin m) (Fin m)).dist u v ≤ 2 := by
      let z : Fin m := ⟨0, hm⟩
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inl i) (Sum.inr z) := by
            simp
          have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inr z) (Sum.inl j) := by
            simp
          exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
        | inr j => simp at hsame
      | inr i =>
        cases v with
        | inl j => simp at hsame
        | inr j =>
          have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inr i) (Sum.inl z) := by
            simp
          have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (Sum.inl z) (Sum.inr j) := by
            simp
          exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    omega

/-- Every vertex in `K_{m,m}` has transmission `3 * m - 2` for `m ≥ 1`. -/
theorem transmission_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) (u : Fin m ⊕ Fin m) :
    (completeBipartiteGraph (Fin m) (Fin m)).transmission u = 3 * m - 2 := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hsame : ∀ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℕ) else 2) = 2 * (m - 1) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have hconst : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℕ) else 2) = 2 := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  cases u with
  | inl i =>
    have h1 : ∑ j : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (Sum.inl i) (Sum.inl j) =
        2 * (m - 1) := by
      simpa only [dist_completeBipartiteGraph_same hm, Sum.inl.injEq, Sum.isLeft_inl, ne_eq,
        not_true_eq_false, ↓reduceIte] using hsame i
    have h2 : ∑ j : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (Sum.inl i) (Sum.inr j) =
        m := by
      simp [dist_completeBipartiteGraph_same hm]
    rw [h1, h2]
    omega
  | inr i =>
    have h1 : ∑ j : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (Sum.inr i) (Sum.inl j) =
        m := by
      simp [dist_completeBipartiteGraph_same hm]
    have h2 : ∑ j : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (Sum.inr i) (Sum.inr j) =
        2 * (m - 1) := by
      simpa only [dist_completeBipartiteGraph_same hm, Sum.inr.injEq, Sum.isLeft_inr, ne_eq,
        not_true_eq_false, ↓reduceIte] using hsame i
    rw [h1, h2]
    omega

/-- The maximum transmission of `K_{m,m}` is `3 * m - 2` for `m ≥ 1`. -/
theorem maxTransmission_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).maxTransmission = 3 * m - 2 := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm⟩⟩
  obtain ⟨u, hu⟩ :=
    (completeBipartiteGraph (Fin m) (Fin m)).exists_transmission_eq_maxTransmission
  rw [← hu, transmission_completeBipartiteGraph_same hm]

/-- The normalized distance Laplacian of `K_{m,m}` equals `I - (3m - 2)⁻¹ D(K_{m,m})` for
`m ≥ 1`. -/
theorem normDistLapMatrix_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).normDistLapMatrix =
      1 - ((3 * (m : ℝ) - 2)⁻¹) • (completeBipartiteGraph (Fin m) (Fin m)).distanceMatrix ℝ := by
  have hcast : ((3 * m - 2 : ℕ) : ℝ) = 3 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ht_pos : 0 < 3 * m - 2 := by omega
  have ht_real_nonneg : (0 : ℝ) ≤ 3 * (m : ℝ) - 2 := by
    rw [← hcast]
    exact Nat.cast_nonneg _
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [(completeBipartiteGraph (Fin m) (Fin m)).normDistLapMatrix_apply_self_of_transmission_pos
      (by rw [transmission_completeBipartiteGraph_same hm]; exact ht_pos)]
    simp
  · rw [(completeBipartiteGraph (Fin m) (Fin m)).normDistLapMatrix_apply_of_ne huv,
      transmission_completeBipartiteGraph_same hm, transmission_completeBipartiteGraph_same hm,
      hcast, Real.sqrt_mul_self ht_real_nonneg]
    simp only [Matrix.sub_apply, Matrix.one_apply_ne huv, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.distanceMatrix_apply, zero_sub]
    rw [neg_div, div_eq_inv_mul]

/-- The all-ones vector is an eigenvector of the distance matrix of `K_{m,m}` with eigenvalue
`3 * m - 2`. -/
theorem distanceMatrix_mulVec_one_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).distanceMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) =
      (3 * (m : ℝ) - 2) • (fun _ ↦ (1 : ℝ)) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, mul_one, Pi.smul_apply,
    smul_eq_mul]
  have hsum : (∑ v : Fin m ⊕ Fin m,
      ((completeBipartiteGraph (Fin m) (Fin m)).dist u v : ℝ)) =
      ((completeBipartiteGraph (Fin m) (Fin m)).transmission u : ℝ) := by
    rw [SimpleGraph.transmission_def, Nat.cast_sum]
  rw [hsum, transmission_completeBipartiteGraph_same hm, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The balanced sign vector `bipartiteSign m` is an eigenvector of the distance matrix of
`K_{m,m}` with eigenvalue `m - 2`. -/
theorem distanceMatrix_mulVec_bipartiteSign_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).distanceMatrix ℝ *ᵥ bipartiteSign m =
      ((m : ℝ) - 2) • bipartiteSign m := by
  have hsame : ∀ i : Fin m,
      ∑ j : Fin m, (if i = j then (0 : ℝ) else 2) = 2 * ((m : ℝ) - 1) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have hconst : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else 2) = 2 := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    ring
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Fintype.sum_sum_type,
    Pi.smul_apply, smul_eq_mul]
  cases u with
  | inl i =>
    have h1 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inl i) (Sum.inl j) : ℝ) * bipartiteSign m (Sum.inl j) = 2 * ((m : ℝ) - 1) := by
      simp only [bipartiteSign_inl, mul_one, dist_completeBipartiteGraph_same hm, Sum.inl.injEq,
        Sum.isLeft_inl, ne_eq, not_true_eq_false, ↓reduceIte]
      simpa only [apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero, Nat.cast_ofNat] using hsame i
    have h2 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inl i) (Sum.inr j) : ℝ) * bipartiteSign m (Sum.inr j) = -(m : ℝ) := by
      simp [dist_completeBipartiteGraph_same hm]
    rw [h1, h2, bipartiteSign_inl]
    ring
  | inr i =>
    have h1 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inr i) (Sum.inl j) : ℝ) * bipartiteSign m (Sum.inl j) = (m : ℝ) := by
      simp [dist_completeBipartiteGraph_same hm]
    have h2 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inr i) (Sum.inr j) : ℝ) * bipartiteSign m (Sum.inr j) = -(2 * ((m : ℝ) - 1)) := by
      simp only [bipartiteSign_inr, mul_neg_one, Finset.sum_neg_distrib,
        dist_completeBipartiteGraph_same hm, Sum.inr.injEq, Sum.isLeft_inr, ne_eq,
        not_true_eq_false, ↓reduceIte]
      have h := congrArg Neg.neg (hsame i)
      simpa only [apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero, Nat.cast_ofNat] using h
    rw [h1, h2, bipartiteSign_inr]
    ring

/-- Every vector whose entries sum to zero on each part of `K_{m,m}` is an eigenvector of the
distance matrix of `K_{m,m}` with eigenvalue `-2`. -/
theorem distanceMatrix_mulVec_zeroSideSum_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m)
    {z : Fin m ⊕ Fin m → ℝ}
    (hl : ∑ i : Fin m, z (Sum.inl i) = 0) (hr : ∑ j : Fin m, z (Sum.inr j) = 0) :
    (completeBipartiteGraph (Fin m) (Fin m)).distanceMatrix ℝ *ᵥ z = (-2 : ℝ) • z := by
  have hsum_same : ∀ (f : Fin m → ℝ) (i : Fin m), ∑ j : Fin m, f j = 0 →
      ∑ j : Fin m, (if i = j then (0 : ℝ) else 2) * f j = -2 * f i := by
    intro f i hf
    have hrewrite : ∀ j : Fin m,
        (if i = j then (0 : ℝ) else 2) * f j = 2 * f j - (if i = j then 2 * f j else 0) := by
      intro j
      split_ifs <;> ring
    simp only [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, mul_zero, zero_sub,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply, Fintype.sum_sum_type,
    Pi.smul_apply, smul_eq_mul]
  cases u with
  | inl i =>
    have h1 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inl i) (Sum.inl j) : ℝ) * z (Sum.inl j) = -2 * z (Sum.inl i) := by
      simp only [dist_completeBipartiteGraph_same hm, Sum.inl.injEq, Sum.isLeft_inl, ne_eq,
        not_true_eq_false, ↓reduceIte, apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero,
        Nat.cast_ofNat]
      exact hsum_same (fun j ↦ z (Sum.inl j)) i hl
    have h2 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inl i) (Sum.inr j) : ℝ) * z (Sum.inr j) = 0 := by
      simpa [dist_completeBipartiteGraph_same hm] using hr
    rw [h1, h2, add_zero]
  | inr i =>
    have h1 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inr i) (Sum.inl j) : ℝ) * z (Sum.inl j) = 0 := by
      simpa [dist_completeBipartiteGraph_same hm] using hl
    have h2 : ∑ j : Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist
        (Sum.inr i) (Sum.inr j) : ℝ) * z (Sum.inr j) = -2 * z (Sum.inr i) := by
      simp only [dist_completeBipartiteGraph_same hm, Sum.inr.injEq, Sum.isLeft_inr, ne_eq,
        not_true_eq_false, ↓reduceIte, apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero,
        Nat.cast_ofNat]
      exact hsum_same (fun j ↦ z (Sum.inr j)) i hr
    rw [h1, h2, zero_add]

/-- The spectral gap of the normalized distance Laplacian of `K_{m,m}` equals
`2 / 3 + 4 / (3 * (3 * m - 2))` for `m ≥ 1`. -/
theorem normDistLapEigenvalue_one_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).normDistLapEigenvalue ⟨1, by simp; omega⟩ =
      2 / 3 + 4 / (3 * (3 * (m : ℝ) - 2)) := by
  have hK := connected_completeBipartiteGraph_same hm
  have hn : 2 ≤ Fintype.card (Fin m ⊕ Fin m) := by simp; omega
  have : Nontrivial (Fin m ⊕ Fin m) := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hcast : ((3 * m - 2 : ℕ) : ℝ) = 3 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hdenom : (3 * (m : ℝ) - 2) ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle : 2 / 3 + 4 / (3 * (3 * (m : ℝ) - 2)) ≤
      (completeBipartiteGraph (Fin m) (Fin m)).normDistLapEigenvalue ⟨1, hn⟩ := by
    have h := claim_inequality_proof hK hn
    rwa [maxTransmission_completeBipartiteGraph_same hm, hcast] at h
  refine le_antisymm ?_ hle
  have hne : bipartiteSign m ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 (Sum.inl ⟨0, hm⟩)
    simp at h
  have hsum_tr : ∑ v : Fin m ⊕ Fin m,
      bipartiteSign m v * ((completeBipartiteGraph (Fin m) (Fin m)).transmission v : ℝ) = 0 := by
    simp only [transmission_completeBipartiteGraph_same hm, Fintype.sum_sum_type,
      bipartiteSign_inl, bipartiteSign_inr, one_mul, neg_one_mul, Finset.sum_neg_distrib,
      add_neg_cancel]
  have heig : (completeBipartiteGraph (Fin m) (Fin m)).normDistLapMatrix *ᵥ bipartiteSign m =
      (2 / 3 + 4 / (3 * (3 * (m : ℝ) - 2))) • bipartiteSign m := by
    rw [normDistLapMatrix_completeBipartiteGraph_same hm, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, distanceMatrix_mulVec_bipartiteSign_completeBipartiteGraph_same hm,
      smul_smul]
    nth_rw 1 [← one_smul ℝ (bipartiteSign m)]
    rw [← sub_smul]
    congr 1
    field_simp [hdenom]
    ring
  have hsqrt_vec :
      (completeBipartiteGraph (Fin m) (Fin m)).sqrtTransmissionMatrix *ᵥ bipartiteSign m =
        Real.sqrt (3 * (m : ℝ) - 2) • bipartiteSign m := by
    ext u
    rw [SimpleGraph.sqrtTransmissionMatrix_mulVec_apply,
      transmission_completeBipartiteGraph_same hm, hcast, Pi.smul_apply, smul_eq_mul]
  have hsqrt_ne : Real.sqrt (3 * (m : ℝ) - 2) ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdot_pos : dotProduct (bipartiteSign m) (bipartiteSign m) ≠ 0 := by
    intro h0
    let z : Fin m := ⟨0, hm⟩
    have hge : (1 : ℝ) ≤ dotProduct (bipartiteSign m) (bipartiteSign m) := by
      have hterm : bipartiteSign m (Sum.inl z) * bipartiteSign m (Sum.inl z) = 1 := by simp
      rw [← hterm]
      exact Finset.single_le_sum (f := fun u ↦ bipartiteSign m u * bipartiteSign m u)
        (fun u _ ↦ mul_self_nonneg _) (Finset.mem_univ (Sum.inl z))
    linarith
  have hray : (completeBipartiteGraph (Fin m) (Fin m)).normDistLapRayleigh (bipartiteSign m) =
      2 / 3 + 4 / (3 * (3 * (m : ℝ) - 2)) := by
    rw [SimpleGraph.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission, hsqrt_vec,
      Matrix.rayleighQuotient_smul _ hsqrt_ne, Matrix.rayleighQuotient_def, heig,
      dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hdot_pos]
  have hupper := hK.normDistLapEigenvalue_one_le_of_sum_mul_transmission_eq_zero hne hsum_tr
  rwa [hray] at hupper

end CompleteBipartite

/-! ### 3. Equality Characterization -/

section EqualityAnalysis

variable {V : Type*} [Fintype V]

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dotProduct_self_pos_of_ne_zero {x : V → ℝ} (hx0 : x ≠ 0) :
    0 < dotProduct x x := by
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx0
  exact lt_of_lt_of_le (mul_self_pos.mpr hu₀) <|
    Finset.single_le_sum (f := fun u ↦ x u * x u)
      (fun u _ ↦ mul_self_nonneg _) (Finset.mem_univ u₀)

private lemma dotProduct_unit_smul {x : V → ℝ} (hx0 : x ≠ 0) :
    dotProduct ((Real.sqrt (dotProduct x x))⁻¹ • x) ((Real.sqrt (dotProduct x x))⁻¹ • x) = 1 := by
  have hpos := dotProduct_self_pos_of_ne_zero hx0
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Equality in the spectral gap lower bound holds for a finite connected graph of order at least
two if and only if the graph is isomorphic to `K_{m,m}` for some `m ≥ 1`. -/
theorem claim_equality_analysis {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.normDistLapEigenvalue ⟨1, hn⟩ = 2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin m)) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  constructor
  · intro heq
    set U := sqrtTransZeroSumSubspace G
    set S : Set (V → ℝ) := {x | x ∈ U ∧ dotProduct x x = 1}
    have hU_dim : Module.finrank ℝ U = Fintype.card V - 1 :=
      finrank_sqrtTransZeroSumSubspace hG hn
    have hU_ne : U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hU_dim; omega
    have hS_nonempty : S.Nonempty := by
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      exact ⟨(Real.sqrt (dotProduct x x))⁻¹ • x, U.smul_mem _ hxU, dotProduct_unit_smul hx0⟩
    have hU_mem_iff : ∀ x : V → ℝ,
        x ∈ U ↔ ∑ u : V, (Real.sqrt (G.transmission u))⁻¹ * x u = 0 := by
      intro x
      constructor
      · rintro ⟨y, hy_ker, rfl⟩
        have hsum : ∑ u : V, y u = 0 := by rw [← sumLinearMap_apply]; exact hy_ker
        have hterm : ∀ u : V,
            (Real.sqrt (G.transmission u))⁻¹ * (G.sqrtTransmissionMatrix *ᵥ y) u = y u := by
          intro u
          rw [G.sqrtTransmissionMatrix_mulVec_apply]
          have hpos : Real.sqrt (G.transmission u) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos u))).ne'
          field_simp [hpos]
        simpa only [Matrix.mulVecLin_apply, hterm] using hsum
      · intro hsum
        refine ⟨G.invSqrtTransmissionMatrix *ᵥ x, ?_, ?_⟩
        · simp only [SetLike.mem_coe, LinearMap.mem_ker, sumLinearMap_apply]
          simpa only [G.invSqrtTransmissionMatrix_mulVec_apply] using hsum
        · ext u
          simp only [Matrix.mulVecLin_apply, G.sqrtTransmissionMatrix_mulVec_apply,
            G.invSqrtTransmissionMatrix_mulVec_apply]
          have hpos : Real.sqrt (G.transmission u) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos u))).ne'
          field_simp [hpos]
    have hS_closed : IsClosed S := by
      have hU_closed : IsClosed (U : Set (V → ℝ)) := by
        have hset : (U : Set (V → ℝ)) =
            {x : V → ℝ | ∑ u : V, (Real.sqrt (G.transmission u))⁻¹ * x u = 0} :=
          Set.ext hU_mem_iff
        rw [hset]
        exact isClosed_eq
          (continuous_finset_sum_real _ _ fun u _ ↦ continuous_const.mul (continuous_apply u))
          continuous_const
      have hunit_closed : IsClosed {x : V → ℝ | dotProduct x x = 1} :=
        isClosed_eq
          (continuous_finset_sum_real _ _ fun u _ ↦ (continuous_apply u).mul (continuous_apply u))
          continuous_const
      exact hU_closed.inter hunit_closed
    have hS_sub : S ⊆ Metric.closedBall (0 : V → ℝ) 1 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)]
      intro u
      rw [Real.norm_eq_abs]
      have hsq : x u ^ 2 ≤ 1 := by
        calc x u ^ 2 = x u * x u := sq (x u)
          _ ≤ ∑ v : V, x v * x v :=
            Finset.single_le_sum (f := fun v ↦ x v * x v)
              (fun v _ ↦ mul_self_nonneg _) (Finset.mem_univ u)
          _ = 1 := hx.2
      nlinarith [sq_abs (x u), abs_nonneg (x u)]
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : V → ℝ) 1).of_isClosed_subset hS_closed hS_sub
    let f : (V → ℝ) → ℝ := fun x ↦ dotProduct x (G.normDistLapMatrix *ᵥ x)
    have hf_cont : Continuous f :=
      continuous_finset_sum_real _ _ fun u _ ↦
        (continuous_apply u).mul
          (continuous_finset_sum_real _ _ fun v _ ↦ continuous_const.mul (continuous_apply v))
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by have h1 := hx₀S.2; simp [h0] at h1
    have hray_x₀ : Matrix.rayleighQuotient G.normDistLapMatrix x₀ = f x₀ := by
      rw [Matrix.rayleighQuotient_def, hx₀S.2, div_one]
    have hf_le_inf : f x₀ ≤
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient G.normDistLapMatrix) U := by
      rw [Matrix.subspaceInfNonZero_def]
      refine le_csInf ⟨f x₀, x₀, hx₀S.1, hx₀_ne, hray_x₀⟩ ?_
      rintro r ⟨x, hxU, hx0, rfl⟩
      let c : ℝ := (Real.sqrt (dotProduct x x))⁻¹
      have hc_ne : c ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hx0)).ne'
      have hcx_S : c • x ∈ S := ⟨U.smul_mem c hxU, dotProduct_unit_smul hx0⟩
      have hray_cx : Matrix.rayleighQuotient G.normDistLapMatrix (c • x) = f (c • x) := by
        rw [Matrix.rayleighQuotient_def, hcx_S.2, div_one]
      rw [← Matrix.rayleighQuotient_smul _ hc_ne, hray_cx]
      exact hx₀_min hcx_S
    obtain ⟨y, hy_ker, hy_eq⟩ := hx₀S.1
    have hy_sum : ∑ u : V, y u = 0 := by rw [← sumLinearMap_apply]; exact hy_ker
    have hy0 : y ≠ 0 := fun h0 ↦ hx₀_ne (by rw [← hy_eq, h0]; simp)
    have hlow : 2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ≤ f x₀ := by
      rw [← hray_x₀, ← hy_eq]
      exact lower_bound_le_rayleighQuotient_sqrtTrans hG hn hy0 hy_sum
    have hhigh : f x₀ ≤ 2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) :=
      le_trans hf_le_inf (heq ▸ subspaceInfNonZero_sqrtTrans_le_eigenvalue_one hG hn)
    have hfx₀ : f x₀ = 2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) := le_antisymm hhigh hlow
    have hT_one : dotProduct y (G.transmissionMatrix ℝ *ᵥ y) = 1 := by
      rw [← dotProduct_sqrtTransmission_self, ← Matrix.mulVecLin_apply, hy_eq, hx₀S.2]
    have hL_eq : dotProduct y (G.transmissionMatrix ℝ *ᵥ y) -
        dotProduct y (G.distanceMatrix ℝ *ᵥ y) =
        2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) := by
      rw [← dotProduct_distLapMatrix_eq_sub,
        ← G.dotProduct_normDistLapMatrix_mulVec_sqrtTransmission, ← Matrix.mulVecLin_apply, hy_eq]
      exact hfx₀
    have ht_pos : 0 < (G.maxTransmission : ℝ) := Nat.cast_pos.mpr hG.maxTransmission_pos
    have hT_le := dotProduct_transmissionMatrix_le_maxTransmission_mul G y
    have hTD_ge := claim_T_D_inequality hG hy0 hy_sum
    have h4_le : 4 / (G.maxTransmission : ℝ) ≤ 4 * dotProduct y y := by
      have hmul :=
        mul_le_mul_of_nonneg_left hT_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht_pos.le)
      rw [hT_one, mul_one] at hmul
      have hsimp : 4 / (G.maxTransmission : ℝ) * ((G.maxTransmission : ℝ) * dotProduct y y) =
          4 * dotProduct y y := by
        field_simp [ht_pos.ne']
      linarith
    have hTD_eq : dotProduct y (G.transmissionMatrix ℝ *ᵥ y) -
        3 * dotProduct y (G.distanceMatrix ℝ *ᵥ y) = 4 * dotProduct y y := by
      have h3 : dotProduct y (G.transmissionMatrix ℝ *ᵥ y) -
          3 * dotProduct y (G.distanceMatrix ℝ *ᵥ y) = 4 / (G.maxTransmission : ℝ) := by
        have hmul3 : 3 * (2 / 3 + 4 / (3 * (G.maxTransmission : ℝ))) =
            2 + 4 / (G.maxTransmission : ℝ) := by
          field_simp [ht_pos.ne']
        linarith
      linarith
    exact completeBipartite_of_claim_T_D_equality hG hy0 hy_sum hTD_eq
  · rintro ⟨m, hm, ⟨e⟩⟩
    have hm2 : 2 ≤ Fintype.card (Fin m ⊕ Fin m) := by simp; omega
    have hcast : ((3 * m - 2 : ℕ) : ℝ) = 3 * (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have heig := e.normDistLapEigenvalue_eq ⟨1, hm2⟩
    have hidx : Fin.cast (Fintype.card_congr e.toEquiv).symm ⟨1, hm2⟩ = ⟨1, hn⟩ :=
      Fin.ext rfl
    rw [hidx] at heig
    rw [← heig, normDistLapEigenvalue_one_completeBipartiteGraph_same hm, e.maxTransmission_eq,
      maxTransmission_completeBipartiteGraph_same hm, hcast]

end EqualityAnalysis

/-! ### 4. Main Theorem and Corollaries -/

section MainResults

variable {V : Type*} [Fintype V]

/-- Main spectral gap theorem for the normalized distance Laplacian: for every finite connected
graph of order at least two, `∂_2(G) ≥ 2 / 3 + 4 / (3 * t_max(G))`, with equality if and only if
`G` is isomorphic to `K_{m,m}` for some `m ≥ 1`. -/
theorem spectral_gap_main {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ≤ G.normDistLapEigenvalue ⟨1, hn⟩ ∧
      (G.normDistLapEigenvalue ⟨1, hn⟩ = 2 / 3 + 4 / (3 * (G.maxTransmission : ℝ)) ↔
        ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin m))) :=
  ⟨claim_inequality_proof hG hn, claim_equality_analysis hG hn⟩

/-- The spectral gap of the normalized distance Laplacian of any finite connected graph of order
at least two is strictly greater than `2 / 3`. -/
theorem spectral_gap_gt_two_thirds {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    2 / 3 < G.normDistLapEigenvalue ⟨1, hn⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have ht_pos : 0 < (G.maxTransmission : ℝ) := Nat.cast_pos.mpr hG.maxTransmission_pos
  have hpos : 0 < 4 / (3 * (G.maxTransmission : ℝ)) := by positivity
  linarith [claim_inequality_proof hG hn]

/-- Resolution of the Byrne–Johnston–Schildkraut–Tait spectral gap conjecture: every finite
connected graph of order at least two satisfies `∂_2(G) ≥ 2 / 3`. -/
theorem conjecture_spectral_gap {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    2 / 3 ≤ G.normDistLapEigenvalue ⟨1, hn⟩ :=
  (spectral_gap_gt_two_thirds hG hn).le

/-- The Byrne–Johnston–Schildkraut–Tait lower bound `∂_2(G) ≥ (9 - 4√2) / 7` follows from the
sharp bound. -/
theorem spectral_gap_ge_byrne_johnston_schildkraut_tait {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (9 - 4 * Real.sqrt 2) / 7 ≤ G.normDistLapEigenvalue ⟨1, hn⟩ := by
  have hsqrt : (13 : ℝ) / 12 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hle : (9 - 4 * Real.sqrt 2) / 7 ≤ 2 / 3 := by linarith
  exact le_trans hle (conjecture_spectral_gap hG hn)

/-- Asymptotic tightness of `2 / 3`: the spectral gaps of `K_{m+1,m+1}` converge to `2 / 3` as
`m → ∞`. -/
theorem tendsto_spectral_gap_completeBipartiteGraph_same :
    Filter.Tendsto
      (fun m : ℕ ↦
        (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).normDistLapEigenvalue
          ⟨1, by simp; omega⟩)
      Filter.atTop (nhds (2 / 3)) := by
  have heq : (fun m : ℕ ↦
        (completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).normDistLapEigenvalue
          ⟨1, by simp; omega⟩) =
      fun m : ℕ ↦ 2 / 3 + 4 / (3 * (3 * ((m + 1 : ℕ) : ℝ) - 2)) := by
    funext m
    exact normDistLapEigenvalue_one_completeBipartiteGraph_same (Nat.succ_pos m)
  rw [heq]
  have hdenom : Filter.Tendsto (fun m : ℕ ↦ 3 * (3 * ((m + 1 : ℕ) : ℝ) - 2))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun m : ℕ ↦ 3 * ((m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h1
    have h3 : Filter.Tendsto (fun m : ℕ ↦ 3 * ((m + 1 : ℕ) : ℝ) - 2) Filter.atTop Filter.atTop :=
      h2.atTop_add tendsto_const_nhds
    exact Filter.Tendsto.const_mul_atTop (by norm_num) h3
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ 4 / (3 * (3 * ((m + 1 : ℕ) : ℝ) - 2)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hdenom
  simpa only [add_zero] using tendsto_const_nhds.add hdiv

end MainResults

end Papers.arxiv_2608_10629

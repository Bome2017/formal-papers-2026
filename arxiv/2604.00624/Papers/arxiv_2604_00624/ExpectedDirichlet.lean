module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Apollonio, Veronica Tora, Davide
   Vergni, "The Critical Patch Size Problem in Random Graphs", arXiv:2604.00624,
   https://arxiv.org/abs/2604.00624. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import Papers.arxiv_2604_00624.DirichletBounds

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Expected Dirichlet Laplacian Matrix and Jensen Eigenvalue Bound (Remark 3)

This module formalizes Remark 3 of Apollonio, Tora, and Vergni
(`arXiv:2604.00624`):

1. **Exact expected Dirichlet matrix (`expectedDirichletLapMatrix_eq`)**:
   `\mathbb{E}_{G \sim G(n, p)}[L^{(s)}(G)] = n p I_{n-s} - p J_{n-s}`.
2. **Smallest eigenvalue of the expected matrix
   (`eigenvaluesInc_zero_expectedDirichletLapMatrix`)**: for `s < n`,
   `\lambda_{\min}(\mathbb{E}_{G \sim G(n, p)}[L^{(s)}(G)]) = s p`.
3. **Concavity of `\lambda_{\min}` and Jensen upper bound (`eigenvaluesInc_zero_concave`,
   `integral_dirichletEigenvalue_le`)**: the smallest eigenvalue map on real symmetric matrices is
   concave, and `\mathbb{E}_{G \sim G(n, p)}[\xi^{[s]}(G)] ≤ s p`.
-/

namespace Papers.arxiv_2604_00624

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset Matrix ProbabilityTheory Topology

/-- Entrywise expectation `\mathbb{E}_{G \sim G(n, p)}[L^{(s)}(G)]` of the standard Dirichlet
Laplacian matrix. -/
noncomputable def expectedDirichletLapMatrix (n s : ℕ) (p : unitInterval) :
    Matrix (NonSink (Fin n) (standardSinks n s)) (NonSink (Fin n) (standardSinks n s)) ℝ :=
  Matrix.of fun u v ↦
    ∫ G : SimpleGraph (Fin n), dirichletLapMatrix G (standardSinks n s) u v ∂G(Fin n, p)

private lemma integral_finset_sum_of_finite {V ι : Type*} [Finite V] (p : unitInterval)
    (s : Finset ι) (f : ι → SimpleGraph V → ℝ) :
    ∫ G : SimpleGraph V, (∑ i ∈ s, f i G) ∂G(V, p) =
      ∑ i ∈ s, ∫ G : SimpleGraph V, f i G ∂G(V, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_adj_indicator_binomialRandom {n : ℕ} (p : unitInterval)
    {u v : Fin n} (huv : u ≠ v) :
    ∫ G : SimpleGraph (Fin n),
        Set.indicator {G : SimpleGraph (Fin n) | G.Adj u v} 1 G ∂G(Fin n, p) = (p : ℝ) := by
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(u, v)}
  have hHfin : H.edgeSet.Finite := Set.toFinite _
  have hHcard : H.edgeSet.ncard = 1 := by
    have hdisj : Disjoint ({s(u, v)} : Set (Sym2 (Fin n))) Sym2.diagSet := by
      simp [huv]
    rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_singleton]
  have hset : {G : SimpleGraph (Fin n) | G.Adj u v} = {G : SimpleGraph (Fin n) | H ≤ G} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet]
    have hdisj : Disjoint ({s(u, v)} : Set (Sym2 (Fin n))) Sym2.diagSet := by simp [huv]
    have hHedge : H.edgeSet = {s(u, v)} := by
      dsimp [H]; rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    rw [hHedge, Set.singleton_subset_iff, mem_edgeSet]
  rw [hset, integral_indicator_one (Set.toFinite _).measurableSet,
    binomialRandom_real_le p hHfin, hHcard, pow_one]

/-- **Remark 3 (exact expected Dirichlet matrix)**:
`\mathbb{E}_{G \sim G(n, p)}[L^{(s)}(G)] = n p I_{n-s} - p J_{n-s}`. -/
theorem expectedDirichletLapMatrix_eq (n s : ℕ) (p : unitInterval) :
    expectedDirichletLapMatrix n s p =
      ((n : ℝ) * (p : ℝ)) • (1 : Matrix (NonSink (Fin n) (standardSinks n s))
        (NonSink (Fin n) (standardSinks n s)) ℝ) -
        (p : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  classical
  refine Matrix.ext fun u v ↦ ?_
  simp only [expectedDirichletLapMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, dirichletLapMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hdeg_eq : (fun G : SimpleGraph (Fin n) ↦ lapMatrixReal G u.1 u.1) =
        fun G : SimpleGraph (Fin n) ↦
          ∑ w ∈ Finset.univ.erase u.1,
            Set.indicator {H : SimpleGraph (Fin n) | H.Adj u.1 w} 1 G := by
      ext G
      rw [lapMatrixReal_apply_same, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have hnb : ∑ _x ∈ G.neighborFinset u.1, (1 : ℝ) =
          ∑ w ∈ Finset.univ, (if G.Adj u.1 w then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp [SimpleGraph.mem_neighborFinset]
      have hsub : ∑ w ∈ Finset.univ, (if G.Adj u.1 w then (1 : ℝ) else 0) =
          ∑ w ∈ Finset.univ.erase u.1, (if G.Adj u.1 w then (1 : ℝ) else 0) :=
        (Finset.sum_subset (Finset.erase_subset u.1 Finset.univ) fun w _ hw ↦ by
          have hw_eq : w = u.1 := by simpa using hw
          simp [hw_eq]).symm
      rw [hnb, hsub]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hadj : G.Adj u.1 w <;> simp [hadj]
    rw [hdeg_eq, integral_finset_sum_of_finite]
    have hsum : ∑ w ∈ Finset.univ.erase u.1,
        ∫ G : SimpleGraph (Fin n),
          Set.indicator {H : SimpleGraph (Fin n) | H.Adj u.1 w} 1 G ∂G(Fin n, p) =
        ∑ _w ∈ Finset.univ.erase u.1, (p : ℝ) :=
      Finset.sum_congr rfl fun w hw ↦
        integral_adj_indicator_binomialRandom p (Finset.ne_of_mem_erase hw).symm
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u.1),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : 1 ≤ n := Fin.pos u.1
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
    simp; ring
  · have hval : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    have hoff_eq : (fun G : SimpleGraph (Fin n) ↦ lapMatrixReal G u.1 v.1) =
        fun G : SimpleGraph (Fin n) ↦
          -(Set.indicator {H : SimpleGraph (Fin n) | H.Adj u.1 v.1} 1 G) := by
      ext G
      rw [lapMatrixReal_apply_of_ne G hval]
      by_cases hadj : G.Adj u.1 v.1 <;> simp [hadj]
    rw [hoff_eq, integral_neg, integral_adj_indicator_binomialRandom p hval]
    simp [huv]

theorem isHermitian_expectedDirichletLapMatrix (n s : ℕ) (p : unitInterval) :
    (expectedDirichletLapMatrix n s p).IsHermitian := by
  rw [expectedDirichletLapMatrix_eq]
  refine Matrix.IsHermitian.sub ?_ ?_
  · ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  · ext u v
    simp

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ u : ι, x u) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ u : ι, x u ^ 2 := by
  by_cases hempty : IsEmpty ι
  · simp [Fintype.card_eq_zero]
  have hne : Nonempty ι := not_isEmpty_iff.mp hempty
  let k : ℝ := (Fintype.card ι : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let avg : ℝ := (∑ u : ι, x u) / k
  have hnonneg : 0 ≤ ∑ u : ι, (x u - avg) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ u : ι, (x u - avg) ^ 2 = (∑ u : ι, x u ^ 2) - (∑ u : ι, x u) ^ 2 / k := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [avg, k]
    field_simp [hk.ne']
    ring
  rw [hexp, sub_nonneg, div_le_iff₀ hk] at hnonneg
  simpa [k, mul_comm] using hnonneg

/-- **Remark 3 (smallest eigenvalue of expected Dirichlet matrix)**: for `s < n`,
`\lambda_{\min}(\mathbb{E}_{G \sim G(n, p)}[L^{(s)}(G)]) = s p`. -/
theorem eigenvaluesInc_zero_expectedDirichletLapMatrix {n s : ℕ} (hs : s < n) (p : unitInterval) :
    have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
      (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hs.le, Fintype.card_fin]; exact hs)
    (isHermitian_expectedDirichletLapMatrix n s p).eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      (s : ℝ) * (p : ℝ) := by
  classical
  have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hs.le, Fintype.card_fin]; exact hs)
  have hcard_ns : Fintype.card (NonSink (Fin n) (standardSinks n s)) = n - s := by
    rw [card_nonSink, Fintype.card_fin, card_standardSinks hs.le]
  refine le_antisymm ?_ ?_
  · let ones : NonSink (Fin n) (standardSinks n s) → ℝ := fun _ ↦ 1
    have hones_ne : ones ≠ 0 := by
      obtain ⟨u⟩ := ‹Nonempty (NonSink (Fin n) (standardSinks n s))›
      exact fun h ↦ zero_ne_one (congrFun h u).symm
    have hdot : ones ⬝ᵥ ones = ((n - s : ℕ) : ℝ) := by
      simp [ones, dotProduct, hcard_ns]
    have hquad : ones ⬝ᵥ (expectedDirichletLapMatrix n s p *ᵥ ones) =
        ((s : ℝ) * (p : ℝ)) * ((n - s : ℕ) : ℝ) := by
      rw [expectedDirichletLapMatrix_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot]
      have hJ : ones ⬝ᵥ (((p : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ ones) =
          (p : ℝ) * ((n - s : ℕ) : ℝ) ^ 2 := by
        simp [ones, dotProduct, Matrix.mulVec, hcard_ns, sq]; ring
      rw [hJ, Nat.cast_sub hs.le]
      ring
    have hr :=
      (isHermitian_expectedDirichletLapMatrix n s p).eigenvaluesInc_zero_le_rayleighQuotient
        hones_ne
    have hn_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)
    rw [Matrix.rayleighQuotient_def, hquad, hdot, mul_div_cancel_right₀ _ hn_pos.ne'] at hr
    exact hr
  · refine le_eigenvaluesInc_zero_of_forall_le_dotProduct
      (isHermitian_expectedDirichletLapMatrix n s p) fun x ↦ ?_
    rw [expectedDirichletLapMatrix_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h2 : x ⬝ᵥ (((p : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ x) =
        (p : ℝ) * (∑ u : NonSink (Fin n) (standardSinks n s), x u) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    have hcs : (∑ u : NonSink (Fin n) (standardSinks n s), x u) ^ 2 ≤
        ((n : ℝ) - (s : ℝ)) * (x ⬝ᵥ x) := by
      have h0 := sq_sum_le_card_mul_sum_sq x
      rw [hcard_ns, Nat.cast_sub hs.le] at h0
      simpa [dotProduct, sq] using h0
    rw [h2]
    nlinarith [p.2.1]

/-- Concavity of the smallest eigenvalue `A ↦ A.eigenvaluesInc ⟨0, _⟩` on real Hermitian
matrices. -/
theorem eigenvaluesInc_zero_concave {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    have hC : (t • A + (1 - t) • B).IsHermitian := by
      ext i j
      have hAij : A j i = A i j := by simpa using hA.apply i j
      have hBij : B j i = B i j := by simpa using hB.apply i j
      simp [Matrix.conjTranspose_apply, hAij, hBij]
    t * hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ +
        (1 - t) * hB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      hC.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  have hC : (t • A + (1 - t) • B).IsHermitian := by
    ext i j
    have hAij : A j i = A i j := by simpa using hA.apply i j
    have hBij : B j i = B i j := by simpa using hB.apply i j
    simp [Matrix.conjTranspose_apply, hAij, hBij]
  let k : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hk_rev : k.rev = ⟨0, Fintype.card_pos⟩ := by ext; simp [k, Fin.val_rev]; omega
  let e : Fin (Fintype.card m) ≃ m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let v : m → ℝ := ⇑(hC.eigenvectorBasis (e k))
  have horth := hC.eigenvectorBasis.orthonormal
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := horth.1 (e k)
    rw [EuclideanSpace.norm_eq] at h1
    have hpos : 0 ≤ ∑ i : m, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq : ∑ i : m, ‖v i‖ ^ 2 = 1 := by
      have h1' : √(∑ i : m, ‖v i‖ ^ 2) = 1 := by simpa [v] using h1
      calc ∑ i : m, ‖v i‖ ^ 2 = √(∑ i : m, ‖v i‖ ^ 2) ^ 2 := (Real.sq_sqrt hpos).symm
        _ = 1 ^ 2 := by rw [h1']
        _ = 1 := one_pow 2
    simpa [dotProduct, sq] using hsq
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hrA := hA.eigenvaluesInc_zero_le_rayleighQuotient hv_ne
  have hrB := hB.eigenvaluesInc_zero_le_rayleighQuotient hv_ne
  rw [Matrix.rayleighQuotient_def, hv_norm, div_one] at hrA hrB
  have hevC : hC.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = v ⬝ᵥ ((t • A + (1 - t) • B) *ᵥ v) := by
    rw [← hk_rev, hC.eigenvaluesInc_rev_eq_eigenvalues₀, ← hC.eigenvalues_apply_equivOfCardEq k,
      hC.eigenvalues_eq (e k)]
    simp [v]
  calc t * hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ +
          (1 - t) * hB.eigenvaluesInc ⟨0, Fintype.card_pos⟩
      ≤ t * (v ⬝ᵥ (A *ᵥ v)) + (1 - t) * (v ⬝ᵥ (B *ᵥ v)) :=
        add_le_add (mul_le_mul_of_nonneg_left hrA ht0)
          (mul_le_mul_of_nonneg_left hrB (sub_nonneg.mpr ht1))
    _ = v ⬝ᵥ ((t • A + (1 - t) • B) *ᵥ v) := by
        simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    _ = hC.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := hevC.symm

/-- **Remark 3 (Jensen expectation upper bound)**: for `s < n`,
`\mathbb{E}_{G \sim G(n, p)}[\xi^{[s]}(G)] ≤ \lambda_{\min}(\mathbb{E}[L^{(s)}(G)])`,
and hence `\mathbb{E}_{G \sim G(n, p)}[\xi^{[s]}(G)] ≤ s p`. -/
theorem integral_dirichletEigenvalue_le {n s : ℕ} (hs : s < n) (p : unitInterval) :
    have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
      (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hs.le, Fintype.card_fin]; exact hs)
    ∫ G : SimpleGraph (Fin n), dirichletEigenvalue G (standardSinks n s) ∂G(Fin n, p) ≤
      (s : ℝ) * (p : ℝ) := by
  classical
  have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hs.le, Fintype.card_fin]; exact hs)
  let hE := isHermitian_expectedDirichletLapMatrix n s p
  let k : Fin (Fintype.card (NonSink (Fin n) (standardSinks n s))) :=
    ⟨Fintype.card (NonSink (Fin n) (standardSinks n s)) - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hk_rev : k.rev = ⟨0, Fintype.card_pos⟩ := by ext; simp [k, Fin.val_rev]; omega
  let e : Fin (Fintype.card (NonSink (Fin n) (standardSinks n s))) ≃
      NonSink (Fin n) (standardSinks n s) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let v : NonSink (Fin n) (standardSinks n s) → ℝ := ⇑(hE.eigenvectorBasis (e k))
  have horth := hE.eigenvectorBasis.orthonormal
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := horth.1 (e k)
    rw [EuclideanSpace.norm_eq] at h1
    have hpos : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq : ∑ i, ‖v i‖ ^ 2 = 1 := by
      have h1' : √(∑ i, ‖v i‖ ^ 2) = 1 := by simpa [v] using h1
      calc ∑ i, ‖v i‖ ^ 2 = √(∑ i, ‖v i‖ ^ 2) ^ 2 := (Real.sq_sqrt hpos).symm
        _ = 1 ^ 2 := by rw [h1']
        _ = 1 := one_pow 2
    simpa [dotProduct, sq] using hsq
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hevE : hE.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      v ⬝ᵥ (expectedDirichletLapMatrix n s p *ᵥ v) := by
    rw [← hk_rev, hE.eigenvaluesInc_rev_eq_eigenvalues₀, ← hE.eigenvalues_apply_equivOfCardEq k,
      hE.eigenvalues_eq (e k)]
    simp [v]
  calc ∫ G : SimpleGraph (Fin n), dirichletEigenvalue G (standardSinks n s) ∂G(Fin n, p)
      ≤ ∫ G : SimpleGraph (Fin n),
          v ⬝ᵥ (dirichletLapMatrix G (standardSinks n s) *ᵥ v) ∂G(Fin n, p) := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_
        rw [dirichletEigenvalue_def]
        have hr := (isHermitian_dirichletLapMatrix G
          (standardSinks n s)).eigenvaluesInc_zero_le_rayleighQuotient hv_ne
        rw [Matrix.rayleighQuotient_def, hv_norm, div_one] at hr
        convert hr
    _ = v ⬝ᵥ (expectedDirichletLapMatrix n s p *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, expectedDirichletLapMatrix, Matrix.of_apply]
        rw [integral_finset_sum_of_finite]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [integral_const_mul, integral_finset_sum_of_finite]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [integral_mul_const]
    _ = hE.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := hevE.symm
    _ = (s : ℝ) * (p : ℝ) := eigenvaluesInc_zero_expectedDirichletLapMatrix hs p

end

end Papers.arxiv_2604_00624

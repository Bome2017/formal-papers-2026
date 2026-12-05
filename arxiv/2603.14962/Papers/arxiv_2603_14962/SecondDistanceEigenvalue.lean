module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2603_14962.CoronaGeneral

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Quadratic Embedding Constants and the Second Distance Eigenvalue

This module formalizes Section 5 of `arXiv:2603.14962`, characterizing when the quadratic
embedding constant `(G.corona H).qec` of a corona graph with a `κ`-regular second factor `H`
coincides with the second-largest eigenvalue `secondDistEigenvalue (G.corona H)` of its distance
matrix under standard Lean axioms.

## Main declarations

- **Spectrum arising from `A_H` (Claim 1)**:
  `exists_zero_sum_eigenvector_adjEigenvalues_of_isRegularOfDegree`,
  `neg_two_sub_adjEigenvalues_mem_spectrum_corona`,
  `neg_two_sub_minAdjEigenvalue_mem_spectrum_corona`.
- **Spectrum arising from `δ₂(D_G)` (Claim 2)**:
  `root_corona_quad_mem_spectrum_of_exists_qecSphere_eigenvector`,
  `coronaPsiInv_secondDistEigenvalue_mem_spectrum_corona`.
- **Characterization of `QEC(G ⊙ H) = δ₂(D[G ⊙ H])` (Theorem 11)**:
  `qec_corona_eq_secondDistEigenvalue_of_qec_eq`,
  `qec_eq_secondDistEigenvalue_of_qec_corona_eq_of_not_mem_adjSpectrum`,
  `qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree`,
  `counterexample_thm11_mp`.
- **Regular-spectrum corollaries & counterexample (Remark 3)**:
  `qec_corona_eq_secondDistEigenvalue_of_minAdj_eq_neg_two`,
  `qec_corona_eq_secondDistEigenvalue_of_theoIII_sharp`,
  `qec_corona_eq_secondDistEigenvalue_of_qec_eq_zero_repaired`,
  `counterexample_remark3_thm8_case_i`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`, Section 5
(lines 1211--1538):
- Claim 1 (lines 1251--1298):
  `exists_zero_sum_eigenvector_adjEigenvalues_of_isRegularOfDegree`,
  `neg_two_sub_adjEigenvalues_mem_spectrum_corona`,
  `neg_two_sub_minAdjEigenvalue_mem_spectrum_corona`.
- Claim 2 (lines 1300--1356):
  `root_corona_quad_mem_spectrum_of_exists_qecSphere_eigenvector`,
  `coronaPsiInv_secondDistEigenvalue_mem_spectrum_corona`.
- Theorem 11 (lines 1226--1509):
  `qec_corona_eq_secondDistEigenvalue_of_qec_eq`,
  `qec_eq_secondDistEigenvalue_of_qec_corona_eq_of_not_mem_adjSpectrum`,
  `qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree`,
  `counterexample_thm11_mp`.
- Remark 3 (lines 1511--1537, citing Theorem 8 and Theorem 9):
  `qec_corona_eq_secondDistEigenvalue_of_minAdj_eq_neg_two`,
  `qec_corona_eq_secondDistEigenvalue_of_theoIII_sharp`,
  `qec_corona_eq_secondDistEigenvalue_of_qec_eq_zero_repaired`,
  `counterexample_remark3_thm8_case_i`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_14962

/-! ### 1. Distance Eigenvalues Arising from the Adjacency Spectrum of `H` -/

section Claim1

/-- Every non-leading adjacency eigenvalue `H.adjEigenvalues j` (`1 ≤ j.val`) of a `κ`-regular
finite graph `H` on at least two vertices admits a nonzero zero-sum eigenvector. -/
theorem exists_zero_sum_eigenvector_adjEigenvalues_of_isRegularOfDegree
    {V₂ : Type*} [Fintype V₂] [DecidableEq V₂] [Nontrivial V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ)
    {j : Fin (Fintype.card V₂)} (hj : 1 ≤ j.val) :
    ∃ x : V₂ → ℝ, x ≠ 0 ∧ (H.adjMatrix ℝ) *ᵥ x = H.adjEigenvalues j • x ∧ ∑ i, x i = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₂))
  let b : OrthonormalBasis (Fin (Fintype.card V₂)) ℝ (EuclideanSpace ℝ V₂) :=
    H.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  have hmul_b : ∀ k : Fin (Fintype.card V₂),
      (H.adjMatrix ℝ) *ᵥ (b k).ofLp = H.adjEigenvalues k • (b k).ofLp := fun k ↦ by
    have hval : H.isHermitian_adjMatrix_real.eigenvalues (e k) = H.adjEigenvalues k := by
      rw [H.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq,
        SimpleGraph.adjEigenvalues_def]
    simpa [b, OrthonormalBasis.reindex_apply, e, hval] using
      H.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e k)
  have hne_b : ∀ k : Fin (Fintype.card V₂), (b k).ofLp ≠ 0 := fun k ↦
    (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero k)
  let s : Fin (Fintype.card V₂) → ℝ := fun k ↦ ∑ v : V₂, (b k).ofLp v
  by_cases hsj : s j = 0
  · exact ⟨(b j).ofLp, hne_b j, hmul_b j, hsj⟩
  · have hones : (H.adjMatrix ℝ) *ᵥ (1 : V₂ → ℝ) = (κ : ℝ) • (1 : V₂ → ℝ) := by
      ext v
      have hrow : ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (H.degree v : ℝ) * 1 :=
        H.adjMatrix_mulVec_const_apply (v := v) (a := (1 : ℝ))
      change ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (κ : ℝ) * 1
      rw [hrow, hH.degree_eq v]
    have hlam_eq : H.adjEigenvalues j = (κ : ℝ) := by
      have hsym := (H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm (x := 1) (y := (b j).ofLp)
      rw [hones, hmul_b j] at hsym
      have hlhs : (b j).ofLp ⬝ᵥ ((κ : ℝ) • (1 : V₂ → ℝ)) = (κ : ℝ) * s j := by
        simp only [dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, s]
        rw [← Finset.sum_mul, mul_comm]
      have hrhs : (1 : V₂ → ℝ) ⬝ᵥ (H.adjEigenvalues j • (b j).ofLp) =
          H.adjEigenvalues j * s j := by
        simp [dotProduct, s, ← Finset.mul_sum]
      have hsym' : (κ : ℝ) * s j = H.adjEigenvalues j * s j := by
        rw [← hlhs, ← hrhs]
        exact hsym.symm
      have hmul0 : (H.adjEigenvalues j - (κ : ℝ)) * s j = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hsj)
    let i₀ : Fin (Fintype.card V₂) := ⟨0, Fintype.card_pos⟩
    have hi0j_ne : i₀ ≠ j := fun h ↦ by
      have hv : (0 : ℕ) = j.val := congrArg Fin.val h
      omega
    have hlam0_eq : H.adjEigenvalues i₀ = (κ : ℝ) := by
      have hle_ant : H.adjEigenvalues j ≤ H.adjEigenvalues i₀ :=
        H.adjEigenvalues_antitone (Fin.zero_le j)
      have hmem0 : H.adjEigenvalues i₀ ∈ adjSpectrum H := by
        rw [adjSpectrum_eq_range_adjEigenvalues]
        exact ⟨i₀, rfl⟩
      have habs0 : |H.adjEigenvalues i₀| ≤ (κ : ℝ) :=
        abs_le_of_mem_adjSpectrum_of_isRegularOfDegree hH hmem0
      have hle_k : H.adjEigenvalues i₀ ≤ (κ : ℝ) := (abs_le.mp habs0).2
      linarith
    let xE : EuclideanSpace ℝ V₂ := s j • b i₀ - s i₀ • b j
    refine ⟨xE.ofLp, ?_, ?_, ?_⟩
    · intro h0
      have hxE0 : xE = 0 := (WithLp.ofLp_eq_zero 2).mp h0
      have hin : ⟪b i₀, xE⟫ = 0 := by rw [hxE0, inner_zero_right]
      have hcalc : ⟪b i₀, xE⟫ = s j := by
        dsimp [xE]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i₀, b.orthonormal.2 hi0j_ne]
        ring
      exact hsj (hcalc ▸ hin)
    · have hx_of : xE.ofLp = s j • (b i₀).ofLp - s i₀ • (b j).ofLp := rfl
      rw [hx_of, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hmul_b i₀, hmul_b j,
        hlam0_eq, hlam_eq, smul_sub, smul_comm (κ : ℝ) (s j), smul_comm (κ : ℝ) (s i₀)]
    · have hx_of : xE.ofLp = s j • (b i₀).ofLp - s i₀ • (b j).ofLp := rfl
      rw [hx_of]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, s]
      ring

private lemma neg_two_sub_eigenvector_corona
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    (hG : G.Connected) {θ : ℝ}
    (hex : ∃ x : V₂ → ℝ, x ≠ 0 ∧ (H.adjMatrix ℝ) *ᵥ x = θ • x ∧ ∑ i, x i = 0) :
    ∃ f ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂)),
      (G.corona H).distanceMatrix ℝ *ᵥ f = (-2 - θ) • f := by
  classical
  obtain ⟨x, hx0, hx_eig, hx_sum⟩ := hex
  have : Nonempty V₁ := hG.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hx_sq_pos : 0 < ∑ i : V₂, (x i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))
  let S : ℝ := (Fintype.card V₁ : ℝ) * ∑ i : V₂, (x i) ^ 2
  have hS_pos : 0 < S := mul_pos hcard_pos hx_sq_pos
  let c : ℝ := (Real.sqrt S)⁻¹
  let x' : V₂ → ℝ := c • x
  let lam : ℝ := -2 - θ
  have hx'_sum : ∑ i : V₂, x' i = 0 := by
    simp [x', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum]
  have hx'_ker : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x' = 0 := by
    dsimp [x', lam]
    rw [Matrix.mulVec_smul, Matrix.add_mulVec, hx_eig, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  refine ⟨coronaVec 0 (fun i ↦ (x' i) • (1 : V₁ → ℝ)), ?_⟩
  rw [and_comm, corona_distanceMatrix_eigenvector_qecSphere_iff H hG,
    isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
  refine ⟨?_, fun v ↦ ?_, ?_, ?_⟩
  · have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ ((x' i) • (1 : V₁ → ℝ)) =
        (x' i) • ((G.distanceMatrix ℝ) *ᵥ (1 : V₁ → ℝ)) := fun i ↦ Matrix.mulVec_smul _ _ _
    simp_rw [hterm, ← Finset.sum_smul, hx'_sum, zero_smul]
    ext v
    simp [Matrix.mulVec_zero]
  · simp only [Pi.zero_apply, mul_zero, zero_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact hx'_ker
  · simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hx'_sum, mul_zero]
  · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsq : (∑ i : V₂, (x' i) ^ 2) * (Fintype.card V₁ : ℝ) = c ^ 2 * S := by
      dsimp [x', S]
      simp only [mul_pow, ← Finset.mul_sum]
      ring
    rw [← Finset.mul_sum, mul_comm (Fintype.card V₁ : ℝ), hsq]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hS_pos.le, inv_mul_cancel₀ hS_pos.ne']

/-- For any connected graph `G`, `κ`-regular graph `H` on at least two vertices, and index `j`
with `1 ≤ j.val`, `-2 - H.adjEigenvalues j` is a distance eigenvalue of `G.corona H` admitting an
eigenvector in `SimpleGraph.qecSphere`. -/
theorem neg_two_sub_adjEigenvalues_mem_spectrum_corona
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂] [Nontrivial V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    {j : Fin (Fintype.card V₂)} (hj : 1 ≤ j.val) :
    ∃ f ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂)),
      (G.corona H).distanceMatrix ℝ *ᵥ f = (-2 - H.adjEigenvalues j) • f :=
  neg_two_sub_eigenvector_corona hG
    (exists_zero_sum_eigenvector_adjEigenvalues_of_isRegularOfDegree hH hj)

/-- For any connected graph `G` and `κ`-regular graph `H` on at least two vertices,
`-2 - minAdjEigenvalue H` is a distance eigenvalue of `G.corona H` admitting an eigenvector in
`SimpleGraph.qecSphere`. -/
theorem neg_two_sub_minAdjEigenvalue_mem_spectrum_corona
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nontrivial V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    ∃ f ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂)),
      (G.corona H).distanceMatrix ℝ *ᵥ f = (-2 - minAdjEigenvalue H) • f :=
  neg_two_sub_eigenvector_corona hG
    (exists_zero_sum_eigenvector_minAdjEigenvalue_of_isRegularOfDegree hH)

end Claim1

/-! ### 2. Distance Eigenvalues Arising from `δ₂(D_G)` -/

section Claim2

/-- If `secondDistEigenvalue G` admits a zero-sum unit eigenvector for `G.distanceMatrix ℝ` and
`H` is `κ`-regular on `n = |V₂| ≥ 1` vertices, then every real root `lam` of
`lam ^ 2 - ((n + 1) * δ₂(D_G) - κ - 2) * lam - (κ + 2) * δ₂(D_G) = 0` is a distance eigenvalue
of `G.corona H` admitting an eigenvector in `SimpleGraph.qecSphere`. -/
theorem root_corona_quad_mem_spectrum_of_exists_qecSphere_eigenvector
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (heig : ∃ x ∈ SimpleGraph.qecSphere V₁,
      G.distanceMatrix ℝ *ᵥ x = secondDistEigenvalue G • x)
    {lam : ℝ}
    (hroot : lam ^ 2 - (((Fintype.card V₂ : ℝ) + 1) * secondDistEigenvalue G -
      (κ : ℝ) - 2) * lam - ((κ : ℝ) + 2) * secondDistEigenvalue G = 0) :
    ∃ f ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂)),
      (G.corona H).distanceMatrix ℝ *ᵥ f = lam • f := by
  obtain ⟨x, hx_mem, hx_eig⟩ := heig
  obtain ⟨hx_sq, hx_sum⟩ := SimpleGraph.mem_qecSphere_iff.mp hx_mem
  let d₂ : ℝ := secondDistEigenvalue G
  let n : ℝ := Fintype.card V₂
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  change G.distanceMatrix ℝ *ᵥ x = d₂ • x at hx_eig
  change lam ^ 2 - ((n + 1) * d₂ - (κ : ℝ) - 2) * lam - ((κ : ℝ) + 2) * d₂ = 0 at hroot
  by_cases hlam_eq : lam = d₂
  · subst hlam_eq
    have hd_sq0 : n * d₂ ^ 2 = 0 := by linarith
    have hd0 : d₂ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hd_sq0).resolve_left hn_pos.ne')
    refine ⟨coronaVec x 0, ?_, ?_⟩
    · rw [mem_qecSphere_coronaVec_iff]
      simp [hx_sq, hx_sum]
    · ext (v | ⟨v, i⟩)
      · rw [distanceMatrix_corona_mulVec_inl H hG]
        have hDx : ((G.distanceMatrix ℝ) *ᵥ x) v = 0 := by
          rw [hx_eig, hd0, zero_smul, Pi.zero_apply]
        simp [hDx, hd0]
      · rw [distanceMatrix_corona_mulVec_inr H hG]
        have hDx : ((G.distanceMatrix ℝ) *ᵥ x) v = 0 := by
          rw [hx_eig, hd0, zero_smul, Pi.zero_apply]
        simp [hDx, hx_sum, hd0]
  · have hden_ne : lam - d₂ ≠ 0 := sub_ne_zero.mpr hlam_eq
    let α : ℝ := n * d₂ / (lam - d₂)
    let N : ℝ := α ^ 2 + n
    have hN_pos : 0 < N := add_pos_of_nonneg_of_pos (sq_nonneg α) hn_pos
    let c : ℝ := (Real.sqrt N)⁻¹
    let f₀ : V₁ ⊕ (V₁ × V₂) → ℝ := coronaVec (α • x) (fun _ ↦ x)
    have hf₀_eig : (G.corona H).distanceMatrix ℝ *ᵥ f₀ = lam • f₀ := by
      ext (v | ⟨v, i⟩)
      · rw [distanceMatrix_corona_mulVec_inl H hG]
        have hDx : ((G.distanceMatrix ℝ) *ᵥ x) v = d₂ * x v := by
          simpa using congrFun hx_eig v
        have hDα : ((G.distanceMatrix ℝ) *ᵥ (α • x)) v = α * (d₂ * x v) := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hDx]
        simp only [f₀, hDα, hDx, hx_sum, add_zero, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Pi.smul_apply, coronaVec_inl, smul_eq_mul]
        change α * (d₂ * x v) + n * (d₂ * x v) = lam * (α * x v)
        have hcoef : α * d₂ + n * d₂ = lam * α := by
          dsimp [α]
          field_simp [hden_ne]
          ring
        calc
          α * (d₂ * x v) + n * (d₂ * x v) = (α * d₂ + n * d₂) * x v := by ring
          _ = (lam * α) * x v := by rw [hcoef]
          _ = lam * (α * x v) := by ring
      · rw [distanceMatrix_corona_mulVec_inr H hG]
        have hDx : ((G.distanceMatrix ℝ) *ᵥ x) v = d₂ * x v := by
          simpa using congrFun hx_eig v
        have hDα : ((G.distanceMatrix ℝ) *ᵥ (α • x)) v = α * (d₂ * x v) := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hDx]
        have hsum_α : ∑ y : V₁, α * x y = 0 := by
          rw [← Finset.mul_sum, hx_sum, mul_zero]
        have hadj_sum : (∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) * x v) = (κ : ℝ) * x v := by
          rw [← Finset.sum_mul]
          have hdeg : (∑ j : V₂, if H.Adj i j then (1 : ℝ) else 0) = (κ : ℝ) := by
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (H.Adj i) = H.neighborFinset i := by
              ext j; simp [SimpleGraph.mem_neighborFinset]
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
              SimpleGraph.card_neighborFinset_eq_degree, hH.degree_eq i]
          rw [hdeg]
        have hadj_eq :
            (∑ j : V₂, (@ite ℝ (H.Adj i j) (Classical.propDecidable _) 1 0) * x v) =
              ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) * x v :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases hij : H.Adj i j <;> simp [hij]
        simp only [f₀, hDα, hDx, hx_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Pi.smul_apply, coronaVec_inr, smul_eq_mul]
        rw [hsum_α, hadj_eq, hadj_sum]
        simp only [mul_zero, add_zero]
        change α * (d₂ * x v) + n * (d₂ * x v) - (2 * x v + (κ : ℝ) * x v) = lam * x v
        have hcoef : α * d₂ + n * d₂ - (2 + (κ : ℝ)) = lam := by
          dsimp [α]
          field_simp [hden_ne]
          linarith
        calc
          α * (d₂ * x v) + n * (d₂ * x v) - (2 * x v + (κ : ℝ) * x v)
            = (α * d₂ + n * d₂ - (2 + (κ : ℝ))) * x v := by ring
          _ = lam * x v := by rw [hcoef]
    refine ⟨c • f₀, ?_, ?_⟩
    · have hceq : c • f₀ = coronaVec ((c * α) • x) (fun _ ↦ c • x) := by
        ext (v | ⟨v, i⟩) <;> simp [f₀, mul_assoc]
      rw [hceq, mem_qecSphere_coronaVec_iff]
      refine ⟨?_, ?_⟩
      · have hsq0 : ∑ v : V₁, ((c * α) • x) v ^ 2 = c ^ 2 * α ^ 2 := by
          have h1 : ∑ v : V₁, ((c * α) • x) v ^ 2 = (c * α) ^ 2 * ∑ v : V₁, x v ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by simp; ring
          rw [h1, hx_sq, mul_one]; ring
        have hsqi : ∑ _i : V₂, ∑ v : V₁, (c • x) v ^ 2 = c ^ 2 * n := by
          have h1 : ∑ v : V₁, (c • x) v ^ 2 = c ^ 2 * ∑ v : V₁, x v ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by simp; ring
          simp only [h1, hx_sq, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
        rw [hsq0, hsqi]
        have htot : c ^ 2 * α ^ 2 + c ^ 2 * n = c ^ 2 * N := by dsimp [N]; ring
        rw [htot]
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
      · have hsum0 : ∑ v : V₁, ((c * α) • x) v = 0 := by
          simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum]
        have hsumi : ∑ _i : V₂, ∑ v : V₁, (c • x) v = 0 := by
          simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum]
        rw [hsum0, hsumi, add_zero]
    · rw [Matrix.mulVec_smul, hf₀_eig, smul_comm]

/-- For any `κ`-regular graph `H` on `|V₂| ≥ 1` vertices and any `q : ℝ`, `coronaPsiInv H q`
satisfies the quadratic equation `lam ^ 2 - ((|V₂| + 1) * q - κ - 2) * lam - (κ + 2) * q = 0`. -/
theorem coronaPsiInv_quad_eq_zero {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) (q : ℝ) :
    coronaPsiInv H q ^ 2 - (((Fintype.card V₂ : ℝ) + 1) * q - (κ : ℝ) - 2) *
      coronaPsiInv H q - ((κ : ℝ) + 2) * q = 0 := by
  let lam := coronaPsiInv H q
  have hpsi : coronaPsi H lam = q := coronaPsi_coronaPsiInv H q
  rw [coronaPsi_of_isRegularOfDegree hH] at hpsi
  have hpole := coronaPsiPole_lt_coronaPsiInv H q
  rw [coronaPsiPole_of_isRegularOfDegree hH, ← neg_div] at hpole
  have hn1_pos : (0 : ℝ) < 1 + Fintype.card V₂ := by
    have : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hden_pos : 0 < ((1 : ℝ) + Fintype.card V₂) * lam + 2 + (κ : ℝ) := by
    have hmul := (div_lt_iff₀ hn1_pos).mp hpole
    linarith
  have hmul := (div_eq_iff hden_pos.ne').mp hpsi
  linarith

/-- If `G.qec = secondDistEigenvalue G` on a nontrivial finite connected graph `G`, then for every
`κ`-regular graph `H` on `|V₂| ≥ 1` vertices, `coronaPsiInv H (secondDistEigenvalue G)` is a
distance eigenvalue of `G.corona H` admitting an eigenvector in `SimpleGraph.qecSphere`. -/
theorem coronaPsiInv_secondDistEigenvalue_mem_spectrum_corona
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec = secondDistEigenvalue G) :
    ∃ f ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂)),
      (G.corona H).distanceMatrix ℝ *ᵥ f =
        coronaPsiInv H (secondDistEigenvalue G) • f :=
  root_corona_quad_mem_spectrum_of_exists_qecSphere_eigenvector hG hH
    (exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue hG hqec)
    (coronaPsiInv_quad_eq_zero hH (secondDistEigenvalue G))

end Claim2

/-! ### 3. Characterization of `QEC(G ⊙ H) = δ₂(D[G ⊙ H])` and Counterexample -/

section Theorem11Characterization

private lemma qec_corona_eq_secondDistEigenvalue_of_le_neg_two_sub_minAdj
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hle : coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H) :
    (G.corona H).qec = secondDistEigenvalue (G.corona H) := by
  have hcor_eq : (G.corona H).qec = -2 - minAdjEigenvalue H := by
    rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_right hle]
  rcases subsingleton_or_nontrivial V₂ with hsub | hnt
  · have hcard : Fintype.card V₂ = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
    have hκ0 : κ = 0 := by
      obtain ⟨v₀⟩ := ‹Nonempty V₂›
      have hlt := H.degree_lt_card_verts v₀
      rw [hH.degree_eq v₀, hcard] at hlt
      omega
    have hmin0 : minAdjEigenvalue H = 0 := by
      have habs := abs_le_of_mem_adjSpectrum_of_isRegularOfDegree hH
        (minAdjEigenvalue_mem_adjSpectrum H)
      rw [hκ0, Nat.cast_zero, abs_nonpos_iff] at habs
      exact habs
    have hlt := neg_two_lt_coronaPsiInv_of_card_eq_one (H := H) hcard G.qec
    linarith
  · obtain ⟨f, hf_mem, hf_eig⟩ := neg_two_sub_minAdjEigenvalue_mem_spectrum_corona hG hH
    obtain ⟨hf_sq, -⟩ := SimpleGraph.mem_qecSphere_iff.mp hf_mem
    have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_sq
    rw [← hcor_eq] at hf_eig
    exact qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul (hG.corona H)
      ⟨f, hf_ne, hf_eig⟩

/-- **Sufficiency (`⇐`)**: if `G.qec = secondDistEigenvalue G`, then
`(G.corona H).qec = secondDistEigenvalue (G.corona H)`. -/
theorem qec_corona_eq_secondDistEigenvalue_of_qec_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec = secondDistEigenvalue G) :
    (G.corona H).qec = secondDistEigenvalue (G.corona H) := by
  rcases le_total (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H) with hle | hge
  · exact qec_corona_eq_secondDistEigenvalue_of_le_neg_two_sub_minAdj hG hH hle
  · have hqec_cor : (G.corona H).qec = coronaPsiInv H (secondDistEigenvalue G) := by
      rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_left hge, hqec]
    obtain ⟨f, hf_mem, hf_eig⟩ := coronaPsiInv_secondDistEigenvalue_mem_spectrum_corona hG hH hqec
    obtain ⟨hf_sq, -⟩ := SimpleGraph.mem_qecSphere_iff.mp hf_mem
    have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_sq
    rw [← hqec_cor] at hf_eig
    exact qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul (hG.corona H)
      ⟨f, hf_ne, hf_eig⟩

private lemma mulVec_eq_of_not_mem_adjSpectrum {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ adjSpectrum H)
    {v w : V₂ → ℝ}
    (heq : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ v =
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ w) :
    v = w := by
  let M := (H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    dsimp [M]; rw [add_comm (2 : ℝ) lam]
    exact mt (mem_adjSpectrum_iff_det_eq_zero H lam).mpr h)
  calc
    v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
    _ = M⁻¹ *ᵥ (M *ᵥ w) := by rw [heq]
    _ = (M⁻¹ * M) *ᵥ w := Matrix.mulVec_mulVec w M⁻¹ M
    _ = w := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- **Nonsingular necessity (`⇒`)**: if `(G.corona H).qec = secondDistEigenvalue (G.corona H)`
and `-2 - (G.corona H).qec ∉ adjSpectrum H`, then `G.qec = secondDistEigenvalue G`. -/
theorem qec_eq_secondDistEigenvalue_of_qec_corona_eq_of_not_mem_adjSpectrum
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hcor : (G.corona H).qec = secondDistEigenvalue (G.corona H))
    (hnot : -2 - (G.corona H).qec ∉ adjSpectrum H) :
    G.qec = secondDistEigenvalue G := by
  classical
  let lam : ℝ := (G.corona H).qec
  obtain ⟨g, hg_mem, hg_eig⟩ :=
    exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue (hG.corona H) hcor
  let ξ₀' : V₁ → ℝ := coronaBase g
  let ξ' : V₂ → V₁ → ℝ := coronaFiber g
  have hg_red : IsCoronaReducedLagrange G H ξ₀' ξ' lam 0 := by
    rw [← corona_distanceMatrix_eigenvector_qecSphere_iff H hG,
      coronaVec_coronaBase_coronaFiber]
    exact ⟨by simpa [lam, hcor] using hg_eig, hg_mem⟩
  rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix] at hg_red
  obtain ⟨h11, h12, h13, h14⟩ := hg_red
  let r : V₂ → ℝ := coronaResolventVec H lam
  have hMr : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ r = 1 :=
    shiftedAdj_mulVec_coronaResolventVec H hnot
  have hξ'_eq : ∀ i : V₂, ξ' i = (lam * r i) • ξ₀' := by
    have hv_eq : ∀ x : V₁, (fun j ↦ ξ' j x) = (lam * ξ₀' x) • r := fun x ↦ by
      refine mulVec_eq_of_not_mem_adjSpectrum H hnot ?_
      rw [h12 x, Matrix.mulVec_smul, hMr]
    intro i
    ext x
    have hx := congrFun (hv_eq x) i
    simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    linarith
  have hr_sum : ∑ i : V₂, r i = coronaResolventQuad H lam := by
    simp [coronaResolventQuad_def, r, dotProduct]
  let α : ℝ := 1 + lam * coronaResolventQuad H lam
  have hcor_eq := qec_corona_of_isRegularOfDegree hG hH
  have hinv_le_lam : coronaPsiInv H G.qec ≤ lam := by
    change coronaPsiInv H G.qec ≤ (G.corona H).qec
    rw [hcor_eq]
    exact le_max_left _ _
  have hlam_gt_neg1 : -1 < lam := by
    have h1 := neg_one_le_coronaPsiPole_of_isRegularOfDegree hH
    have h2 := coronaPsiPole_lt_coronaPsiInv H G.qec
    linarith
  have hsum_D : ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ' i) =
      (lam * coronaResolventQuad H lam) • ((G.distanceMatrix ℝ) *ᵥ ξ₀') := by
    have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ' i) =
        (lam * r i) • ((G.distanceMatrix ℝ) *ᵥ ξ₀') := fun i ↦ by
      rw [hξ'_eq i, Matrix.mulVec_smul]
    simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, hr_sum]
  have h11_red : α • ((G.distanceMatrix ℝ) *ᵥ ξ₀') - (∑ x : V₁, ξ₀' x) • (1 : V₁ → ℝ) -
      lam • ξ₀' = 0 := by
    rw [hsum_D] at h11
    ext x
    have hx := congrFun h11 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      zero_div, Pi.zero_apply, α] at hx ⊢
    linarith
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hlam0 : lam ≠ 0 := by
      intro h0
      dsimp [α] at hα0
      rw [h0, zero_mul, add_zero] at hα0
      exact one_ne_zero hα0
    have hJg : ∀ x : V₁, (∑ y : V₁, ξ₀' y) + lam * ξ₀' x = 0 := fun x ↦ by
      have hx := congrFun h11_red x
      rw [hα0, zero_smul, zero_sub] at hx
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Pi.zero_apply] at hx
      linarith
    have hsum_J : ((Fintype.card V₁ : ℝ) + lam) * (∑ y : V₁, ξ₀' y) = 0 := by
      have hsum_eq : ∑ x : V₁, ((∑ y : V₁, ξ₀' y) + lam * ξ₀' x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ hJg x
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at hsum_eq
      linarith
    have hcard2 : (2 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast Fintype.one_lt_card
    have hsum_ξ₀0 : ∑ y : V₁, ξ₀' y = 0 :=
      (mul_eq_zero.mp hsum_J).resolve_left (by linarith)
    have hξ₀_0 : ξ₀' = 0 := by
      ext x
      have hx := hJg x
      rw [hsum_ξ₀0, zero_add] at hx
      exact (mul_eq_zero.mp hx).resolve_left hlam0
    have hξ'_0 : ∀ i : V₂, ξ' i = 0 := fun i ↦ by
      rw [hξ'_eq i, hξ₀_0, smul_zero]
    simp [hξ₀_0, hξ'_0] at h14
  have hsum_ξ₀ : ∑ x : V₁, ξ₀' x = 0 := by
    have hsum_i : ∀ i : V₂, ∑ x : V₁, ξ' i x = (lam * r i) * ∑ x : V₁, ξ₀' x := fun i ↦ by
      simp [hξ'_eq i, ← Finset.mul_sum]
    have h13' : α * ∑ x : V₁, ξ₀' x = 0 := by
      calc
        α * ∑ x : V₁, ξ₀' x
          = (∑ x : V₁, ξ₀' x) + lam * (∑ i : V₂, r i) * (∑ x : V₁, ξ₀' x) := by
              dsimp [α]; rw [hr_sum]; ring
        _ = (∑ x : V₁, ξ₀' x) + ∑ i : V₂, ∑ x : V₁, ξ' i x := by
              congr 1
              simp_rw [hsum_i, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = 0 := h13
    exact (mul_eq_zero.mp h13').resolve_left hα_ne
  have hξ₀_sq_pos : 0 < ∑ x : V₁, ξ₀' x ^ 2 := by
    let β : ℝ := 1 + lam ^ 2 * ∑ i : V₂, (r i) ^ 2
    have hβ_pos : 0 < β := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg lam) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i)))
    have hsum_sq_i : ∀ i : V₂, ∑ x : V₁, (ξ' i x) ^ 2 =
        (lam ^ 2 * (r i) ^ 2) * ∑ x : V₁, ξ₀' x ^ 2 := fun i ↦ by
      rw [hξ'_eq i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp; ring
    have hprod : β * ∑ x : V₁, ξ₀' x ^ 2 = 1 := by
      calc
        β * ∑ x : V₁, ξ₀' x ^ 2
          = (∑ x : V₁, ξ₀' x ^ 2) + lam ^ 2 * (∑ i : V₂, (r i) ^ 2) * (∑ x : V₁, ξ₀' x ^ 2) := by
              dsimp [β]; ring
        _ = (∑ x : V₁, ξ₀' x ^ 2) + ∑ i : V₂, ∑ x : V₁, (ξ' i x) ^ 2 := by
              congr 1
              simp_rw [hsum_sq_i, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = 1 := h14
    by_contra hle
    have h0 : ∑ x : V₁, ξ₀' x ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod
  have hξ₀_ne : ξ₀' ≠ 0 := fun h0 ↦ by simp [h0] at hξ₀_sq_pos
  have hpsi : coronaPsi H lam = lam / α := by
    rw [coronaPsi_eq_resolvent_div H hnot, ← coronaResolventVec_def, ← coronaResolventQuad_def]
  have hDξ₀ : (G.distanceMatrix ℝ) *ᵥ ξ₀' = coronaPsi H lam • ξ₀' := by
    rw [hsum_ξ₀, zero_smul, sub_zero] at h11_red
    rw [hpsi]
    ext x
    have hx := congrFun h11_red x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    field_simp [hα_ne]
    linarith
  have hpsi_le : coronaPsi H lam ≤ G.qec := by
    have hray := G.dotProduct_distanceMatrix_le_qec_mul_sum_sq hsum_ξ₀
    have hdot : dotProduct ξ₀' ((G.distanceMatrix ℝ) *ᵥ ξ₀') =
        coronaPsi H lam * ∑ x : V₁, ξ₀' x ^ 2 := by
      rw [hDξ₀, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, sq]
    rw [hdot] at hray
    exact le_of_mul_le_mul_right hray hξ₀_sq_pos
  have hqec_le : G.qec ≤ coronaPsi H lam := by
    have hpole := coronaPsiPole_lt_coronaPsiInv H G.qec
    rcases eq_or_lt_of_le hinv_le_lam with heq | hlt
    · rw [← heq, coronaPsi_coronaPsiInv]
    · have hlt_psi := strictMonoOn_coronaPsi_Ioi_pole H hpole (hpole.trans hlt) hlt
      rw [coronaPsi_coronaPsiInv] at hlt_psi
      exact hlt_psi.le
  have hpsi_eq : coronaPsi H lam = G.qec := le_antisymm hpsi_le hqec_le
  rw [hpsi_eq] at hDξ₀
  exact qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul hG ⟨ξ₀', hξ₀_ne, hDξ₀⟩

/-- **Sharp characterization of `QEC(G ⊙ H) = δ₂(D[G ⊙ H])`**: for every connected finite
graph `G` on at least two vertices and every `κ`-regular graph `H` on at least one vertex,
`(G.corona H).qec = secondDistEigenvalue (G.corona H)` if and only if either
`G.qec = secondDistEigenvalue G` or `coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H`. -/
theorem qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    (G.corona H).qec = secondDistEigenvalue (G.corona H) ↔
      G.qec = secondDistEigenvalue G ∨
        coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H := by
  constructor
  · intro hcor
    rcases le_or_gt (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H) with hle | hgt
    · exact Or.inr hle
    · left
      have hnot : -2 - (G.corona H).qec ∉ adjSpectrum H := by
        intro hmem
        have hmin := minAdjEigenvalue_le_of_mem_adjSpectrum H hmem
        have hcor_eq : (G.corona H).qec = coronaPsiInv H G.qec := by
          rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_left hgt.le]
        linarith
      exact qec_eq_secondDistEigenvalue_of_qec_corona_eq_of_not_mem_adjSpectrum hG hH hcor hnot
  · rintro (hqec | hle)
    · exact qec_corona_eq_secondDistEigenvalue_of_qec_eq hG hH hqec
    · exact qec_corona_eq_secondDistEigenvalue_of_le_neg_two_sub_minAdj hG hH hle

/-- **Counterexample to the unamended `⇒` implication**: on `G = P₃` and `H = K₂,₂ ≅ C₄`, `H` is
`2`-regular, `(G.corona H).qec = secondDistEigenvalue (G.corona H) = 0`, yet
`G.qec = -2 / 3 ≠ secondDistEigenvalue G`. -/
theorem counterexample_thm11_mp :
    let G := SimpleGraph.pathGraph 3
    let H := completeBipartiteGraph (Fin 2) (Fin 2)
    G.Connected ∧
      2 ≤ Fintype.card (Fin 3) ∧
      1 ≤ Fintype.card (Fin 2 ⊕ Fin 2) ∧
      (∀ [DecidableRel H.Adj], H.IsRegularOfDegree 2) ∧
      (G.corona H).qec = 0 ∧
      (G.corona H).qec = secondDistEigenvalue (G.corona H) ∧
      G.qec ≠ secondDistEigenvalue G := by
  dsimp only
  classical
  let G := SimpleGraph.pathGraph 3
  let H := completeBipartiteGraph (Fin 2) (Fin 2)
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  have hH_all : ∀ [DecidableRel H.Adj], H.IsRegularOfDegree 2 := by
    intro _ v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases v with a | b
    · have hfilt : H.neighborFinset (.inl a) = Finset.univ.image Sum.inr := by
        ext w
        rcases w with x | y <;> simp [H, SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    · have hfilt : H.neighborFinset (.inr b) = Finset.univ.image Sum.inl := by
        ext w
        rcases w with x | y <;> simp [H, SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hH : H.IsRegularOfDegree 2 := hH_all
  have hm2_mem : (-2 : ℝ) ∈ adjSpectrum H := by
    rw [adjSpectrum_def]
    let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    refine ⟨x, Function.ne_iff.mpr ⟨.inl 0, by simp [x]⟩, ?_⟩
    ext v
    rcases v with a | b <;>
      simp [H, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
  have hmin : minAdjEigenvalue H = -2 := by
    refine le_antisymm (minAdjEigenvalue_le_of_mem_adjSpectrum H hm2_mem) ?_
    have habs := abs_le_of_mem_adjSpectrum_of_isRegularOfDegree hH
      (minAdjEigenvalue_mem_adjSpectrum H)
    exact (abs_le.mp habs).1
  have hqec_G : G.qec = -2 / 3 := SimpleGraph.qec_pathGraph_three
  have hinv_neg : coronaPsiInv H G.qec < 0 := by
    rw [coronaPsiInv_neg_iff_of_isRegularOfDegree hH, hqec_G]
    norm_num
  have hle_m2 : coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H := by
    rw [hmin]
    linarith
  have hcor0 : (G.corona H).qec = 0 := by
    rw [qec_corona_of_isRegularOfDegree hG hH, hmin]
    have heq0 : (-2 : ℝ) - (-2) = 0 := by ring
    rw [heq0, max_eq_right (by linarith)]
  have hcor_eq : (G.corona H).qec = secondDistEigenvalue (G.corona H) :=
    (qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree hG hH).mpr (Or.inr hle_m2)
  have hG_ne : G.qec ≠ secondDistEigenvalue G := by
    intro hq
    obtain ⟨f, hf_mem, hf_eig⟩ :=
      exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue hG hq
    obtain ⟨hf_sq, hf_sum⟩ := SimpleGraph.mem_qecSphere_iff.mp hf_mem
    rw [← hq, hqec_G] at hf_eig
    have h0 := congrFun hf_eig 0
    have h1 := congrFun hf_eig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.distanceMatrix_apply,
      G, SimpleGraph.dist_pathGraph, Pi.smul_apply, smul_eq_mul] at h0 h1
    simp only [Fin.sum_univ_three] at hf_sum hf_sq
    norm_num at h0 h1
    have hf1 : f 1 = 0 := by linarith
    have hf0 : f 0 = 0 := by linarith
    have hf2 : f 2 = 0 := by linarith
    rw [hf0, hf1, hf2] at hf_sq
    norm_num at hf_sq
  exact ⟨hG, by decide, by decide, hH_all, hcor0, hcor_eq, hG_ne⟩

end Theorem11Characterization

/-! ### 4. Regular-Spectrum Corollaries and Theorem 8(i) Counterexample -/

section Remark3Corollaries

/-- When `G.qec ≤ 0` and `-2 - minAdjEigenvalue H = 0`, `(G.corona H).qec` equals
`secondDistEigenvalue (G.corona H)`. -/
theorem qec_corona_eq_secondDistEigenvalue_of_minAdj_eq_neg_two
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec ≤ 0) (hmin : -2 - minAdjEigenvalue H = 0) :
    (G.corona H).qec = secondDistEigenvalue (G.corona H) := by
  have hinv_le : coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H := by
    rw [hmin, coronaPsiInv_nonpos_iff_of_isRegularOfDegree hH]
    exact hqec
  exact (qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree hG hH).mpr (Or.inr hinv_le)

/-- Under the repaired pole-guarded spectral threshold (`γ₃ = -2 - minAdjEigenvalue H`,
`0 < γ₃ * (|V₂| + 1) + κ + 2`, and `G.qec ≤ (γ₃^2 + γ₃ * (κ + 2)) / (γ₃ * (|V₂| + 1) + κ + 2)`),
`(G.corona H).qec = secondDistEigenvalue (G.corona H)`. -/
theorem qec_corona_eq_secondDistEigenvalue_of_theoIII_sharp
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hpos : 0 < (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2))
    (hqec : G.qec ≤ ((-2 - minAdjEigenvalue H) ^ 2 +
      (-2 - minAdjEigenvalue H) * ((κ : ℝ) + 2)) /
      ((-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2))) :
    (G.corona H).qec = secondDistEigenvalue (G.corona H) := by
  have hinv_le : coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H :=
    (coronaPsiInv_le_iff_of_isRegularOfDegree hH).mpr ⟨hpos, hqec⟩
  exact (qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree hG hH).mpr (Or.inr hinv_le)

/-- Repaired zero-QEC corollary: under `G.qec = 0` and `-2 - minAdjEigenvalue H ≤ 0` together with
`G.qec = secondDistEigenvalue G ∨ minAdjEigenvalue H = -2`,
`(G.corona H).qec = secondDistEigenvalue (G.corona H)`. -/
theorem qec_corona_eq_secondDistEigenvalue_of_qec_eq_zero_repaired
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec = 0) (hmin : -2 - minAdjEigenvalue H ≤ 0)
    (hcond : G.qec = secondDistEigenvalue G ∨ minAdjEigenvalue H = -2) :
    (G.corona H).qec = secondDistEigenvalue (G.corona H) := by
  rcases hcond with hG_eq | hmin_eq
  · exact qec_corona_eq_secondDistEigenvalue_of_qec_eq hG hH hG_eq
  · exact qec_corona_eq_secondDistEigenvalue_of_minAdj_eq_neg_two hG hH hqec.le
      (le_antisymm hmin (by linarith))

private lemma connected_join_k2_k4bar :
    ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).Connected := by
  let G := (SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))
  have hreach : ∀ u : Fin 2 ⊕ Fin 4, G.Reachable u (.inl 0) := by
    intro u
    rcases u with i | j
    · by_cases hi : i = 0
      · subst hi; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl.mpr hi)
    · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl j 0)
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

private lemma dist_join_k2_k4bar_inl_inl {i₁ i₂ : Fin 2} :
    ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).dist
      (.inl i₁) (.inl i₂) = if i₁ = i₂ then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inl.mpr h)

private lemma dist_join_k2_k4bar_inl_inr (i : Fin 2) (j : Fin 4) :
    ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).dist
      (.inl i) (.inr j) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inl_inr i j)

private lemma dist_join_k2_k4bar_inr_inl (j : Fin 4) (i : Fin 2) :
    ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).dist
      (.inr j) (.inl i) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inr_inl j i)

private lemma dist_join_k2_k4bar_inr_inr {j₁ j₂ : Fin 4} :
    ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).dist
      (.inr j₁) (.inr j₂) = if j₁ = j₂ then 0 else 2 := by
  split_ifs with h
  · subst h; simp
  · rw [SimpleGraph.dist, SimpleGraph.edist_eq_two_iff.mpr
      ⟨Sum.inr_injective.ne h, by simp, ⟨.inl 0, by simp [SimpleGraph.mem_commonNeighbors]⟩⟩]
    rfl

private lemma qec_join_k2_k4bar :
    ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).qec = 0 := by
  let G := (SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))
  have hquad : ∀ f : Fin 2 ⊕ Fin 4 → ℝ, ∑ v, f v = 0 →
      dotProduct f (G.distanceMatrix ℝ *ᵥ f) =
        -(1 / 2 : ℝ) *
          ((f (.inl 0) - f (.inl 1)) ^ 2 + (f (.inr 0) - f (.inr 1)) ^ 2 +
            (f (.inr 0) - f (.inr 2)) ^ 2 + (f (.inr 0) - f (.inr 3)) ^ 2 +
            (f (.inr 1) - f (.inr 2)) ^ 2 + (f (.inr 1) - f (.inr 3)) ^ 2 +
            (f (.inr 2) - f (.inr 3)) ^ 2) := fun f hf ↦ by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four] at hf
    simp only [G, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_four, SimpleGraph.distanceMatrix_apply, dist_join_k2_k4bar_inl_inl,
      dist_join_k2_k4bar_inl_inr, dist_join_k2_k4bar_inr_inl, dist_join_k2_k4bar_inr_inr]
    norm_num
    rw [show f (.inl 0) = -(f (.inl 1) + f (.inr 0) + f (.inr 1) + f (.inr 2) + f (.inr 3)) by
      linarith]
    ring
  refine le_antisymm (SimpleGraph.qec_le_iff.mpr fun f hf ↦ ?_) ?_
  · obtain ⟨-, hf2⟩ := SimpleGraph.mem_qecSphere_iff.mp hf
    rw [hquad f hf2]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · let r : ℝ := Real.sqrt 12
    have hr2 : r ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    let f : Fin 2 ⊕ Fin 4 → ℝ := Sum.elim (fun _ ↦ -(2 / r)) (fun _ ↦ 1 / r)
    have hf_sum : ∑ v, f v = 0 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, f, Sum.elim_inl,
        Sum.elim_inr]
      ring
    have hf_sq : ∑ v, f v ^ 2 = 1 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, f, Sum.elim_inl,
        Sum.elim_inr]
      field_simp [hr_ne]
      linarith
    have hval := hquad f hf_sum
    simp only [f, Sum.elim_inl, Sum.elim_inr, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero] at hval
    exact hval ▸ G.le_qec_of_mem_qecSphere (SimpleGraph.mem_qecSphere_iff.mpr ⟨hf_sq, hf_sum⟩)

private lemma distanceMatrix_join_k2_k4bar_mulVec_eq_zero {f : Fin 2 ⊕ Fin 4 → ℝ}
    (hf : ((SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))).distanceMatrix
      ℝ *ᵥ f = 0) :
    f = 0 := by
  have hi0 := congrFun hf (.inl 0)
  have hi1 := congrFun hf (.inl 1)
  have hj0 := congrFun hf (.inr 0)
  have hj1 := congrFun hf (.inr 1)
  have hj2 := congrFun hf (.inr 2)
  have hj3 := congrFun hf (.inr 3)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_four, SimpleGraph.distanceMatrix_apply, dist_join_k2_k4bar_inl_inl,
    dist_join_k2_k4bar_inl_inr, dist_join_k2_k4bar_inr_inl, dist_join_k2_k4bar_inr_inr,
    Pi.zero_apply] at hi0 hi1 hj0 hj1 hj2 hj3
  norm_num at hi0 hi1 hj0 hj1 hj2 hj3
  have hi0' : f (.inl 0) = 0 := by linarith
  have hi1' : f (.inl 1) = 0 := by linarith
  have hj0' : f (.inr 0) = 0 := by linarith
  have hj1' : f (.inr 1) = 0 := by linarith
  have hj2' : f (.inr 2) = 0 := by linarith
  have hj3' : f (.inr 3) = 0 := by linarith
  ext (i | j)
  · fin_cases i <;> [exact hi0'; exact hi1']
  · fin_cases j <;> [exact hj0'; exact hj1'; exact hj2'; exact hj3']

/-- **Counterexample to the unamended zero-QEC eigenvalue coincidence**: on `G = K₂ + K̄₄` and
`H = K₁`, `G` is connected on `6 ≥ 2` vertices, `H` is `0`-regular with `minAdjEigenvalue H = 0`,
`G.qec = 0` and `-2 - minAdjEigenvalue H = -2 ≤ 0`, and `(G.corona H).qec = 0`, yet
`G.qec ≠ secondDistEigenvalue G` and `(G.corona H).qec ≠ secondDistEigenvalue (G.corona H)`. -/
theorem counterexample_remark3_thm8_case_i :
    let G := (SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))
    let H := SimpleGraph.completeGraph (Fin 1)
    G.Connected ∧
      2 ≤ Fintype.card (Fin 2 ⊕ Fin 4) ∧
      1 ≤ Fintype.card (Fin 1) ∧
      H.IsRegularOfDegree 0 ∧
      G.qec = 0 ∧
      -2 - minAdjEigenvalue H ≤ 0 ∧
      (G.corona H).qec = 0 ∧
      G.qec ≠ secondDistEigenvalue G ∧
      (G.corona H).qec ≠ secondDistEigenvalue (G.corona H) := by
  dsimp only
  let G := (SimpleGraph.completeGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 4))
  let H := SimpleGraph.completeGraph (Fin 1)
  have hG : G.Connected := connected_join_k2_k4bar
  have hH : H.IsRegularOfDegree 0 := by
    intro v
    have hlt := H.degree_lt_card_verts v
    simp only [Fintype.card_fin] at hlt
    omega
  have hmin0 : minAdjEigenvalue H = 0 := by
    have habs := abs_le_of_mem_adjSpectrum_of_isRegularOfDegree hH
      (minAdjEigenvalue_mem_adjSpectrum H)
    simpa using habs
  have hqec_G : G.qec = 0 := qec_join_k2_k4bar
  have hG_ne : G.qec ≠ secondDistEigenvalue G := by
    intro hq
    obtain ⟨f, hf_mem, hf_eig⟩ :=
      exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue hG hq
    obtain ⟨hf_sq, -⟩ := SimpleGraph.mem_qecSphere_iff.mp hf_mem
    rw [← hq, hqec_G, zero_smul] at hf_eig
    have hf0 := distanceMatrix_join_k2_k4bar_mulVec_eq_zero hf_eig
    simp [hf0] at hf_sq
  have hcor0 : (G.corona H).qec = 0 := by
    rw [qec_corona_of_isRegularOfDegree hG hH, hqec_G, coronaPsiInv_zero_of_isRegularOfDegree hH,
      hmin0]
    norm_num
  have hcor_ne : (G.corona H).qec ≠ secondDistEigenvalue (G.corona H) := by
    rw [ne_eq, qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree hG hH]
    rintro (h1 | h2)
    · exact hG_ne h1
    · rw [hqec_G, coronaPsiInv_zero_of_isRegularOfDegree hH, hmin0] at h2
      norm_num at h2
  exact ⟨hG, by decide, by decide, hH, hqec_G, by linarith, hcor0, hG_ne, hcor_ne⟩

end Remark3Corollaries

end Papers.arxiv_2603_14962

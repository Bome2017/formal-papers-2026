module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2606_23556.Gaussian

/-!
# Invariant Form of Theorem 1.2 for Commuting Orthogonal Projections

This module formalizes the coordinate-free invariant version of Theorem 1.2 from Section 1.2
(`lipschitz.tex`, lines 109–112) of Alexander Barvinok, *Computing Gaussian and exponential
integrals in $\mathbb{R}^n$* (`arXiv:2606.23556v3`).

## Main declarations

* `Papers.«arxiv-2606.23556».exists_orthonormalBasis_diagonalizing_projections`: simultaneous
  diagonalization of a finite family of pairwise commuting self-adjoint idempotent operators on a
  finite-dimensional real inner product space.
* `Papers.«arxiv-2606.23556».invariant_gaussian_integral_ne_zero`: coordinate-free Theorem 1.2
  under `ProbabilityTheory.stdGaussian V` for pairwise commuting orthogonal projections `P i`.
* `Papers.«arxiv-2606.23556».invariant_gaussian_integral_ne_zero_starProjection`: specialization to
  `Submodule.starProjection` of subspaces `U i : Submodule ℝ V`.
* `Papers.«arxiv-2606.23556».witness_invariant_gaussian_integral_ne_zero`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 4)` with non-coordinate-aligned orthogonal projections.

## Source correspondence

Corresponds to Section 1.2 (lines 109–112) of `lipschitz.tex`
(`arXiv:2606.23556v3`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2606_23556

private theorem exists_orthonormalBasis_diagonalizing_projections_aux (m : ℕ) :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (P : Fin m → V →L[ℝ] V),
      (∀ i, P i * P i = P i) →
      (∀ i, IsSelfAdjoint (P i)) →
      (∀ i j, P i * P j = P j * P i) →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (b : OrthonormalBasis ι ℝ V) (S : Fin m → Finset ι),
        ∀ (i : Fin m) (j : ι), P i (b j) = if j ∈ S i then b j else 0 := by
  induction m with
  | zero =>
      intro V _ _ _ P _ _ _
      refine ⟨Fin (Module.finrank ℝ V), inferInstance, inferInstance, stdOrthonormalBasis ℝ V,
        fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i⟩
  | succ m ih =>
      intro V _ _ _ P hP_idem hP_sa hP_comm
      classical
      let Q : V →L[ℝ] V := P (Fin.last m)
      have hQ_idem : Q * Q = Q := hP_idem (Fin.last m)
      have hQ_sa : IsSelfAdjoint Q := hP_sa (Fin.last m)
      have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
      let U : Submodule ℝ V := LinearMap.range (Q : V →ₗ[ℝ] V)
      have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
      have : CompleteSpace Uᗮ := FiniteDimensional.completeSpace ℝ Uᗮ
      have hQ_mem : ∀ v : V, Q v ∈ U := fun v ↦ LinearMap.mem_range_self (Q : V →ₗ[ℝ] V) v
      have hQ_eq_self : ∀ v ∈ U, Q v = v := by
        rintro v ⟨w, rfl⟩
        exact ContinuousLinearMap.ext_iff.mp hQ_idem w
      have hQ_sub_mem_orth : ∀ v : V, v - Q v ∈ Uᗮ := by
        intro v
        rw [Submodule.mem_orthogonal']
        rintro u ⟨w, hw⟩
        have hu : u = Q w := hw.symm
        have hsymm : ∀ u₁ u₂ : V, ⟪Q u₁, u₂⟫ = ⟪u₁, Q u₂⟫ :=
          fun u₁ u₂ ↦ hQ_sa.isSymmetric u₁ u₂
        have h1 : ⟪v, Q w⟫ = ⟪Q v, w⟫ := (hsymm v w).symm
        have h2 : ⟪Q v, Q w⟫ = ⟪Q (Q v), w⟫ := (hsymm (Q v) w).symm
        have hQQ : Q (Q v) = Q v := ContinuousLinearMap.ext_iff.mp hQ_idem v
        rw [hu, inner_sub_left, h1, h2, hQQ, sub_self]
      have hQ_orth_eq_zero : ∀ v ∈ Uᗮ, Q v = 0 := by
        intro v hv
        refine ext_inner_right ℝ fun w ↦ ?_
        have hsymm : ∀ u₁ u₂ : V, ⟪Q u₁, u₂⟫ = ⟪u₁, Q u₂⟫ :=
          fun u₁ u₂ ↦ hQ_sa.isSymmetric u₁ u₂
        rw [hsymm v w, inner_zero_left]
        exact (Submodule.mem_orthogonal' U v).mp hv (Q w) (hQ_mem w)
      have hU_inv : ∀ i : Fin m, ∀ v ∈ U, P i.castSucc v ∈ U := by
        intro i v hv
        rcases hv with ⟨w, hw⟩
        have hw' : Q w = v := hw
        have hcomp : P i.castSucc (Q w) = Q (P i.castSucc w) :=
          ContinuousLinearMap.ext_iff.mp (hP_comm i.castSucc (Fin.last m)) w
        rw [← hw', hcomp]
        exact hQ_mem _
      have hUperp_inv : ∀ i : Fin m, ∀ v ∈ Uᗮ, P i.castSucc v ∈ Uᗮ := by
        intro i v hv
        rw [Submodule.mem_orthogonal']
        intro u hu
        have hsymm : ∀ u₁ u₂ : V, ⟪P i.castSucc u₁, u₂⟫ = ⟪u₁, P i.castSucc u₂⟫ :=
          fun u₁ u₂ ↦ (hP_sa i.castSucc).isSymmetric u₁ u₂
        rw [hsymm v u]
        exact (Submodule.mem_orthogonal' U v).mp hv _ (hU_inv i u hu)
      let PU : Fin m → U →L[ℝ] U := fun i ↦ (P i.castSucc).restrict (hU_inv i)
      let PUperp : Fin m → Uᗮ →L[ℝ] Uᗮ := fun i ↦ (P i.castSucc).restrict (hUperp_inv i)
      have hPU_idem : ∀ i, PU i * PU i = PU i := fun i ↦ by
        ext ⟨v, hv⟩
        exact ContinuousLinearMap.ext_iff.mp (hP_idem i.castSucc) v
      have hPU_sa : ∀ i, IsSelfAdjoint (PU i) := fun i ↦ by
        rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro u₁ u₂
        exact (hP_sa i.castSucc).isSymmetric u₁ u₂
      have hPU_comm : ∀ i j, PU i * PU j = PU j * PU i := fun i j ↦ by
        ext ⟨v, hv⟩
        exact ContinuousLinearMap.ext_iff.mp (hP_comm i.castSucc j.castSucc) v
      have hPUperp_idem : ∀ i, PUperp i * PUperp i = PUperp i := fun i ↦ by
        ext ⟨v, hv⟩
        exact ContinuousLinearMap.ext_iff.mp (hP_idem i.castSucc) v
      have hPUperp_sa : ∀ i, IsSelfAdjoint (PUperp i) := fun i ↦ by
        rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro u₁ u₂
        exact (hP_sa i.castSucc).isSymmetric u₁ u₂
      have hPUperp_comm : ∀ i j, PUperp i * PUperp j = PUperp j * PUperp i := fun i j ↦ by
        ext ⟨v, hv⟩
        exact ContinuousLinearMap.ext_iff.mp (hP_comm i.castSucc j.castSucc) v
      obtain ⟨ι₁, _, _, b₁, S₁, hb₁⟩ := ih PU hPU_idem hPU_sa hPU_comm
      obtain ⟨ι₂, _, _, b₂, S₂, hb₂⟩ := ih PUperp hPUperp_idem hPUperp_sa hPUperp_comm
      let vec : ι₁ ⊕ ι₂ → V := Sum.elim (fun j ↦ (b₁ j : V)) (fun j ↦ (b₂ j : V))
      have hvec_orth : Orthonormal ℝ vec := by
        rw [orthonormal_iff_ite]
        intro j₁ j₂
        rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂
        · simp only [vec, Sum.elim_inl, ← Submodule.coe_inner, b₁.inner_eq_ite, Sum.inl.injEq]
        · simp only [vec, Sum.elim_inl, Sum.elim_inr]
          have hzero : ⟪(b₁ j₁ : V), (b₂ j₂ : V)⟫ = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal' U (b₂ j₂ : V)).mp (b₂ j₂).2 _ (b₁ j₁).2
          simpa using hzero
        · simp only [vec, Sum.elim_inr, Sum.elim_inl]
          have hzero : ⟪(b₂ j₁ : V), (b₁ j₂ : V)⟫ = 0 :=
            (Submodule.mem_orthogonal' U (b₂ j₁ : V)).mp (b₂ j₁).2 _ (b₁ j₂).2
          simpa using hzero
        · simp only [vec, Sum.elim_inr, ← Submodule.coe_inner, b₂.inner_eq_ite, Sum.inr.injEq]
      have hvec_span : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
        intro v _
        have hv1 : Q v ∈ Submodule.span ℝ (Set.range vec) := by
          let u : U := ⟨Q v, hQ_mem v⟩
          have hu : u = ∑ j₁ : ι₁, b₁.repr u j₁ • b₁ j₁ := (b₁.sum_repr u).symm
          have huV : Q v = ∑ j₁ : ι₁, b₁.repr u j₁ • vec (Sum.inl j₁) := by
            have := congrArg (Subtype.val : U → V) hu
            simpa [u, vec] using this
          rw [huV]
          exact Submodule.sum_mem _ fun j₁ _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j₁, rfl⟩)
        have hv2 : v - Q v ∈ Submodule.span ℝ (Set.range vec) := by
          let w : Uᗮ := ⟨v - Q v, hQ_sub_mem_orth v⟩
          have hw : w = ∑ j₂ : ι₂, b₂.repr w j₂ • b₂ j₂ := (b₂.sum_repr w).symm
          have hwV : v - Q v = ∑ j₂ : ι₂, b₂.repr w j₂ • vec (Sum.inr j₂) := by
            have := congrArg (Subtype.val : Uᗮ → V) hw
            simpa [w, vec] using this
          rw [hwV]
          exact Submodule.sum_mem _ fun j₂ _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j₂, rfl⟩)
        have hadd : Q v + (v - Q v) = v := add_sub_cancel _ _
        rw [← hadd]
        exact Submodule.add_mem _ hv1 hv2
      let b : OrthonormalBasis (ι₁ ⊕ ι₂) ℝ V := OrthonormalBasis.mk hvec_orth hvec_span
      let inlEmb : ι₁ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inl, Sum.inl_injective⟩
      let inrEmb : ι₂ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inr, Sum.inr_injective⟩
      let S : Fin (m + 1) → Finset (ι₁ ⊕ ι₂) :=
        Fin.snoc (fun i : Fin m ↦ (S₁ i).map inlEmb ∪ (S₂ i).map inrEmb)
          (Finset.univ.map inlEmb)
      refine ⟨ι₁ ⊕ ι₂, inferInstance, inferInstance, b, S, ?_⟩
      intro i j
      refine Fin.lastCases ?_ ?_ i
      · rcases j with j₁ | j₂
        · have hb_eq : b (Sum.inl j₁) = (b₁ j₁ : V) := by simp [b, vec]
          have hmem : Sum.inl j₁ ∈ S (Fin.last m) := by simp [S, inlEmb]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, hb_eq]
          exact hQ_eq_self (b₁ j₁ : V) (b₁ j₁).2
        · have hb_eq : b (Sum.inr j₂) = (b₂ j₂ : V) := by simp [b, vec]
          have hnot : Sum.inr j₂ ∉ S (Fin.last m) := by simp [S, inlEmb]
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, hb_eq]
          exact hQ_orth_eq_zero (b₂ j₂ : V) (b₂ j₂).2
      · intro i'
        rcases j with j₁ | j₂
        · have hb_eq : b (Sum.inl j₁) = (b₁ j₁ : V) := by simp [b, vec]
          have hmem_iff : Sum.inl j₁ ∈ S i'.castSucc ↔ j₁ ∈ S₁ i' := by
            simp [S, inlEmb, inrEmb]
          have hP_eq : P i'.castSucc (b (Sum.inl j₁)) = ((PU i' (b₁ j₁) : U) : V) := by
            rw [hb_eq]
            rfl
          rw [hP_eq, hb₁ i' j₁]
          by_cases hmem : j₁ ∈ S₁ i'
          · have hmem' : Sum.inl j₁ ∈ S i'.castSucc := hmem_iff.mpr hmem
            rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hmem').elim, hb_eq]
          · have hmem' : Sum.inl j₁ ∉ S i'.castSucc := fun h ↦ hmem (hmem_iff.mp h)
            rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hmem' h).elim]
            rfl
        · have hb_eq : b (Sum.inr j₂) = (b₂ j₂ : V) := by simp [b, vec]
          have hmem_iff : Sum.inr j₂ ∈ S i'.castSucc ↔ j₂ ∈ S₂ i' := by
            simp [S, inlEmb, inrEmb]
          have hP_eq : P i'.castSucc (b (Sum.inr j₂)) = ((PUperp i' (b₂ j₂) : Uᗮ) : V) := by
            rw [hb_eq]
            rfl
          rw [hP_eq, hb₂ i' j₂]
          by_cases hmem : j₂ ∈ S₂ i'
          · have hmem' : Sum.inr j₂ ∈ S i'.castSucc := hmem_iff.mpr hmem
            rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hmem').elim, hb_eq]
          · have hmem' : Sum.inr j₂ ∉ S i'.castSucc := fun h ↦ hmem (hmem_iff.mp h)
            rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hmem' h).elim]
            rfl

/-- Simultaneous diagonalization of finitely many pairwise commuting orthogonal projections on a
finite-dimensional real inner product space. -/
theorem exists_orthonormalBasis_diagonalizing_projections {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (P : Fin m → V →L[ℝ] V)
    (hP_idem : ∀ i, P i * P i = P i)
    (hP_sa : ∀ i, IsSelfAdjoint (P i))
    (hP_comm : ∀ i j, P i * P j = P j * P i) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
      (S : Fin m → Finset (Fin (Module.finrank ℝ V))),
      ∀ (i : Fin m) (j : Fin (Module.finrank ℝ V)),
        P i (b j) = if j ∈ S i then b j else 0 := by
  obtain ⟨ι, _, _, b₀, S₀, hdiag⟩ :=
    exists_orthonormalBasis_diagonalizing_projections_aux m P hP_idem hP_sa hP_comm
  have hcard : Fintype.card ι = Module.finrank ℝ V :=
    (Module.finrank_eq_card_basis b₀.toBasis).symm
  let e : ι ≃ Fin (Module.finrank ℝ V) := Fintype.equivFinOfCardEq hcard
  refine ⟨b₀.reindex e, fun i ↦ (S₀ i).map e.toEmbedding, fun i j ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply, hdiag i (e.symm j)]
  simp

private lemma noncommProd_apply_eq_self {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} (P : Fin m → V →L[ℝ] V)
    (hP_comm : ∀ i j, P i * P j = P j * P i)
    (T : Finset (Fin m)) (v : V) (hv : ∀ i ∈ T, P i v = v) :
    (T.noncommProd P (fun a _ b _ _ ↦ hP_comm a b)) v = v := by
  refine Finset.noncommProd_induction T P (fun a _ b _ _ ↦ hP_comm a b)
    (fun Q : V →L[ℝ] V ↦ Q v = v) ?_ rfl hv
  intro Q₁ Q₂ h₁ h₂
  rw [mul_apply_eq_comp, h₂, h₁]

/-- Coordinate-free invariant form of Theorem 1.2 (`arXiv:2606.23556v3`, Section 1.2, lines
109–112): if `P : Fin m → V →L[ℝ] V` are pairwise commuting orthogonal projections on a
finite-dimensional real inner product space `V` such that every nonzero product of distinct `P i`
has at most `c ≥ 1` factors, `ϕ i : V → ℂ` is `L i`-Lipschitz (`0 ≤ L i`), and
`∑_{i : P i * P k ≠ 0} L i ^ 2 ≤ 1 / (64 * c)` for all `k`, then
`∫ x, Complex.exp (∑ i, ϕ i (P i x)) ∂ProbabilityTheory.stdGaussian V ≠ 0`. -/
theorem invariant_gaussian_integral_ne_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {m : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (P : Fin m → V →L[ℝ] V)
    (hP_idem : ∀ i, P i * P i = P i)
    (hP_sa : ∀ i, IsSelfAdjoint (P i))
    (hP_comm : ∀ i j, P i * P j = P j * P i)
    (hP_card : ∀ (S : Finset (Fin m)),
      (S.noncommProd P (fun i _ j _ _ ↦ hP_comm i j)) ≠ 0 → (S.card : ℝ) ≤ c)
    (ϕ : Fin m → V → ℂ) (L : Fin m → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ : ∀ i, ∀ x y : V, ‖ϕ i x - ϕ i y‖ ≤ L i * ‖x - y‖)
    (hsum : ∀ k : Fin m,
      (∑ i ∈ @Finset.filter (Fin m) (fun i ↦ P i * P k ≠ 0)
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * c)) :
    ∫ x : V, Complex.exp (∑ i : Fin m, ϕ i (P i x)) ∂ProbabilityTheory.stdGaussian V ≠ 0 := by
  classical
  let n : ℕ := Module.finrank ℝ V
  obtain ⟨b, S, hdiag⟩ :=
    exists_orthonormalBasis_diagonalizing_projections P hP_idem hP_sa hP_comm
  let E : (Fin n → ℝ) → V := fun x ↦ ∑ j : Fin n, x j • b j
  have hE_cont : Continuous E := by fun_prop
  have hϕ_cont : ∀ i : Fin m, Continuous (ϕ i) := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := (⟨L i, hL0 i⟩ : ℝ≥0)) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hϕ i x y).continuous
  have hf_cont : Continuous (fun x : V ↦ Complex.exp (∑ i : Fin m, ϕ i (P i x))) := by
    have : ∀ i : Fin m, Continuous (fun x : V ↦ ϕ i (P i x)) :=
      fun i ↦ (hϕ_cont i).comp (P i).continuous
    fun_prop
  rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map hE_cont.aemeasurable hf_cont.aestronglyMeasurable, ← stdGaussianPi_def n]
  let ψ : Fin m → (Fin n → ℝ) → ℂ := fun i x ↦ ϕ i (P i (E x))
  have hP_E : ∀ (i : Fin m) (z : Fin n → ℝ),
      P i (E z) = ∑ j : Fin n, (if j ∈ S i then z j else 0) • b j := by
    intro i z
    simp only [E, map_sum, map_smul, hdiag i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hψ_lip : ∀ i : Fin m, IsL2Lipschitz (L i) (ψ i) := by
    intro i x y
    have h1 : ‖ϕ i (P i (E x)) - ϕ i (P i (E y))‖ ≤ L i * ‖P i (E x) - P i (E y)‖ :=
      hϕ i _ _
    have hE_sub : E x - E y = E (x - y) := by
      simp only [E, ← Finset.sum_sub_distrib, ← sub_smul, Pi.sub_apply]
    have hP_sub : P i (E x) - P i (E y) = P i (E (x - y)) := by
      rw [← map_sub, hE_sub]
    let v : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j : Fin n ↦ if j ∈ S i then (x - y) j else 0
    have hP_repr : P i (E (x - y)) = b.repr.symm v := by
      rw [hP_E i (x - y), ← b.sum_repr_symm v]
    have hnorm_v : ‖P i (E (x - y))‖ ≤ l2Norm (x - y) := by
      rw [hP_repr, b.repr.symm.norm_map v, EuclideanSpace.norm_eq, l2Norm_def]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
      simp only [v, Real.norm_eq_abs, sq_abs]
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg ((x - y) j)
    calc ‖ψ i x - ψ i y‖
        ≤ L i * ‖P i (E x) - P i (E y)‖ := h1
      _ = L i * ‖P i (E (x - y))‖ := by rw [hP_sub]
      _ ≤ L i * l2Norm (x - y) := mul_le_mul_of_nonneg_left hnorm_v (hL0 i)
  have hψ_supp : ∀ i : Fin m, coordSupport (ψ i) ⊆ S i := by
    intro i
    refine coordSupport_subset_of_dependsOn (ψ i) (S i) fun x y hxy ↦ ?_
    have hPE_eq : P i (E x) = P i (E y) := by
      rw [hP_E i x, hP_E i y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [hxy j hj]
      · rfl
    simp only [ψ, hPE_eq]
  have hcol : ∀ j : Fin n, ((Finset.univ.filter fun i : Fin m ↦ j ∈ S i).card : ℝ) ≤ c := by
    intro j
    let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ j ∈ S i
    refine hP_card T ?_
    intro hzero
    have hfix : ∀ i ∈ T, P i (b j) = b j := fun i hi ↦ by
      have hj : j ∈ S i := (Finset.mem_filter.mp hi).2
      rw [hdiag i j, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    have hprod := noncommProd_apply_eq_self P hP_comm T (b j) hfix
    rw [hzero, zero_apply] at hprod
    have hnorm : ‖b j‖ = 1 := b.norm_eq_one j
    rw [← hprod, norm_zero] at hnorm
    norm_num at hnorm
  have hsum_S : ∀ k : Fin m,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ Disjoint (S i) (S k)), L i ^ 2) ≤
        1 / (64 * c) := by
    intro k
    have hsub : (Finset.univ.filter fun i : Fin m ↦ ¬ Disjoint (S i) (S k)) ⊆
        Finset.univ.filter fun i : Fin m ↦ P i * P k ≠ 0 := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, fun hmul ↦ ?_⟩
      obtain ⟨j, hji, hjk⟩ := Finset.not_disjoint_iff.mp hi.2
      have h1 : (P i * P k) (b j) = b j := by
        rw [mul_apply_eq_comp, hdiag k j,
          ite_eq_left_iff.mpr fun h ↦ (h hjk).elim, hdiag i j,
          ite_eq_left_iff.mpr fun h ↦ (h hji).elim]
      rw [hmul, zero_apply] at h1
      have hnorm : ‖b j‖ = 1 := b.norm_eq_one j
      rw [← h1, norm_zero] at hnorm
      norm_num at hnorm
    have hk := hsum k
    rw [Finset.filter_congr_decidable] at hk
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans hk
  exact gaussian_integral_ne_zero_of_support_subset hc ψ S L hL0 hψ_lip hψ_supp hcol hsum_S

/-- Specialization of `invariant_gaussian_integral_ne_zero` to orthogonal projections
`Submodule.starProjection` onto subspaces `U : Fin m → Submodule ℝ V`. -/
theorem invariant_gaussian_integral_ne_zero_starProjection {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {m : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (U : Fin m → Submodule ℝ V)
    (hU_comm : ∀ i j,
      (U i).starProjection * (U j).starProjection =
        (U j).starProjection * (U i).starProjection)
    (hU_card : ∀ (S : Finset (Fin m)),
      (⨅ i ∈ S, U i) ≠ ⊥ → (S.card : ℝ) ≤ c)
    (ϕ : Fin m → V → ℂ) (L : Fin m → ℝ) (hL0 : ∀ i, 0 ≤ L i)
    (hϕ : ∀ i, ∀ x y : V, ‖ϕ i x - ϕ i y‖ ≤ L i * ‖x - y‖)
    (hsum : ∀ k : Fin m,
      (∑ i ∈ @Finset.filter (Fin m) (fun i ↦ U i ⊓ U k ≠ ⊥)
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * c)) :
    ∫ x : V, Complex.exp (∑ i : Fin m, ϕ i ((U i).starProjection x))
      ∂ProbabilityTheory.stdGaussian V ≠ 0 := by
  classical
  let P : Fin m → V →L[ℝ] V := fun i ↦ (U i).starProjection
  have hP_idem : ∀ i, P i * P i = P i := fun i ↦ (U i).isIdempotentElem_starProjection.eq
  have hP_sa : ∀ i, IsSelfAdjoint (P i) := fun i ↦ isSelfAdjoint_starProjection (U i)
  have hP_card : ∀ (S : Finset (Fin m)),
      (S.noncommProd P (fun i _ j _ _ ↦ hU_comm i j)) ≠ 0 → (S.card : ℝ) ≤ c := by
    intro S hS_ne
    by_cases hSne : S.Nonempty
    · have hne_bot : (⨅ i ∈ S, U i) ≠ ⊥ := by
        have hv : ∃ v : V, (S.noncommProd P (fun i _ j _ _ ↦ hU_comm i j)) v ≠ 0 := by
          by_contra h
          push Not at h
          exact hS_ne (ContinuousLinearMap.ext h)
        rcases hv with ⟨v, hv⟩
        let w : V := (S.noncommProd P (fun i _ j _ _ ↦ hU_comm i j)) v
        have hw_mem : w ∈ ⨅ i ∈ S, U i := by
          rw [Submodule.mem_iInf]
          intro i
          rw [Submodule.mem_iInf]
          intro hi
          have hPi_w : P i w = w := by
            have hT : insert i (S.erase i) = S := Finset.insert_erase hi
            have hprod_eq : S.noncommProd P (fun a _ b _ _ ↦ hU_comm a b) =
                P i * (S.erase i).noncommProd P (fun a _ b _ _ ↦ hU_comm a b) := by
              conv_lhs => rw [← hT]
              exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase i S)
            dsimp only [w]
            rw [hprod_eq, mul_apply_eq_comp, ← mul_apply_eq_comp, hP_idem i]
          exact (Submodule.starProjection_eq_self_iff (K := U i)).mp hPi_w
        intro hbot
        rw [hbot, Submodule.mem_bot] at hw_mem
        exact hv hw_mem
      exact hU_card S hne_bot
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      simpa using zero_le_one.trans hc
  have hsum_P : ∀ k : Fin m,
      (∑ i ∈ @Finset.filter (Fin m) (fun i ↦ P i * P k ≠ 0)
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * c) := by
    intro k
    have hsub : (@Finset.filter (Fin m) (fun i ↦ P i * P k ≠ 0)
          (Classical.decPred _) Finset.univ) ⊆
        Finset.univ.filter fun i : Fin m ↦ U i ⊓ U k ≠ ⊥ := by
      intro i hi
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hbot ↦ hi.2 ?_⟩
      ext v
      rw [mul_apply_eq_comp, zero_apply]
      let w : V := P i (P k v)
      have hw_i : w ∈ U i := (U i).starProjection_apply_mem (P k v)
      have hw_k : w ∈ U k := by
        have hcomm_v : P i (P k v) = P k (P i v) :=
          ContinuousLinearMap.ext_iff.mp (hU_comm i k) v
        dsimp only [w]
        rw [hcomm_v]
        exact (U k).starProjection_apply_mem (P i v)
      have hw_inf : w ∈ U i ⊓ U k := Submodule.mem_inf.mpr ⟨hw_i, hw_k⟩
      rwa [hbot, Submodule.mem_bot] at hw_inf
    have hk := hsum k
    rw [Finset.filter_congr_decidable] at hk
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans hk
  exact invariant_gaussian_integral_ne_zero hc P hP_idem hP_sa hU_comm hP_card ϕ L hL0 hϕ hsum_P

private noncomputable def rankOneProj {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : V) : V →L[ℝ] V :=
  (innerSL ℝ u).smulRight u

private lemma rankOneProj_apply {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u x : V) :
    rankOneProj u x = ⟪u, x⟫ • u := by
  simp [rankOneProj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private lemma rankOneProj_mul_self {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V} (hu : ⟪u, u⟫ = 1) :
    rankOneProj u * rankOneProj u = rankOneProj u := by
  ext x
  rw [mul_apply_eq_comp, rankOneProj_apply, rankOneProj_apply, real_inner_smul_right,
    hu, mul_one]

private lemma rankOneProj_mul_eq_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v : V} (huv : ⟪u, v⟫ = 0) :
    rankOneProj u * rankOneProj v = 0 := by
  ext x
  rw [mul_apply_eq_comp, rankOneProj_apply, rankOneProj_apply, real_inner_smul_right,
    huv, mul_zero, zero_smul, zero_apply]

private lemma isSelfAdjoint_rankOneProj {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (u : V) :
    IsSelfAdjoint (rankOneProj u) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rankOneProj_apply, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm x u]
  ring

/-- Joint intended-domain non-vacuity witness for
`Papers.«arxiv-2606.23556».invariant_gaussian_integral_ne_zero` on `EuclideanSpace ℝ (Fin 4)`
with `m = 2`, `c = 2`, non-coordinate-aligned commuting orthogonal projections `P 0`, `P 1`,
and genuinely complex non-constant `(1 / 20)`-Lipschitz functions `ϕ 0`, `ϕ 1`. -/
theorem witness_invariant_gaussian_integral_ne_zero :
    let V := EuclideanSpace ℝ (Fin 4)
    let e : Fin 4 → V := fun j ↦ EuclideanSpace.single j (1 : ℝ)
    let u₀ : V := (1 / √2) • (e 0 + e 1)
    let u₁ : V := (1 / √2) • (e 0 - e 1)
    let u₂ : V := (1 / √2) • (e 2 + e 3)
    let P : Fin 2 → V →L[ℝ] V :=
      ![(innerSL ℝ u₀).smulRight u₀ + (innerSL ℝ u₂).smulRight u₂,
        (innerSL ℝ u₁).smulRight u₁ + (innerSL ℝ u₂).smulRight u₂]
    let ϕ : Fin 2 → V → ℂ :=
      ![fun x ↦ ((1 + Complex.I) / 40 : ℂ) * (⟪u₀, x⟫ : ℂ),
        fun x ↦ ((1 - Complex.I) / 40 : ℂ) * (⟪u₂, x⟫ : ℂ)]
    let L : Fin 2 → ℝ := fun _ ↦ (1 / 20 : ℝ)
    (1 : ℝ) ≤ 2 ∧
      (∀ i : Fin 2, P i * P i = P i) ∧
      (∀ i : Fin 2, IsSelfAdjoint (P i)) ∧
      (∀ i j : Fin 2, P i * P j = P j * P i) ∧
      ((P 0 (e 0)) 0 = 1 / 2 ∧ (P 0 (e 0)) 1 = 1 / 2) ∧
      (P 0 (e 0) ≠ 0 ∧ P 0 (e 0) ≠ e 0) ∧
      ((P 0 * P 1) u₂ = u₂ ∧ P 0 * P 1 ≠ 0) ∧
      (∀ (S : Finset (Fin 2))
        (hcomm : (S : Set (Fin 2)).Pairwise (Function.onFun Commute P)),
        S.noncommProd P hcomm ≠ 0 → (S.card : ℝ) ≤ 2) ∧
      (∀ i : Fin 2, 0 ≤ L i) ∧
      (∀ i : Fin 2, ∃ x : V, (ϕ i x).im ≠ 0) ∧
      (∀ i : Fin 2, ∃ x y : V, ϕ i (P i x) ≠ ϕ i (P i y)) ∧
      (∀ i : Fin 2, ∀ x y : V, ‖ϕ i x - ϕ i y‖ ≤ L i * ‖x - y‖) ∧
      (∀ k : Fin 2,
        (∑ i ∈ @Finset.filter (Fin 2) (fun i ↦ P i * P k ≠ 0)
          (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * 2)) ∧
      ∫ x : V, Complex.exp (∑ i : Fin 2, ϕ i (P i x))
        ∂ProbabilityTheory.stdGaussian V ≠ 0 := by
  intro V e u₀ u₁ u₂ P ϕ L
  have he_inner : ∀ i j : Fin 4, ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    intro i j
    rw [show e i = EuclideanSpace.single i (1 : ℝ) from rfl,
      show e j = EuclideanSpace.single j (1 : ℝ) from rfl,
      EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_one, one_mul, PiLp.single_apply]
  have he_coord : ∀ i j : Fin 4, (e i) j = if j = i then 1 else 0 :=
    fun i j ↦ PiLp.single_apply 2 ℝ i 1 j
  have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have hu₀_e0 : ⟪u₀, e 0⟫ = 1 / √2 := by
    simp only [u₀, inner_smul_left, inner_add_left, he_inner]
    norm_num
  have hu₂_e0 : ⟪u₂, e 0⟫ = 0 := by
    simp only [u₂, inner_smul_left, inner_add_left, he_inner]
    norm_num
  have hu₀₀ : ⟪u₀, u₀⟫ = 1 := by
    simp only [u₀, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      he_inner]
    norm_num
    field_simp
    nlinarith [hsq2]
  have hu₁₁ : ⟪u₁, u₁⟫ = 1 := by
    simp only [u₁, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      he_inner]
    norm_num
    field_simp
    nlinarith [hsq2]
  have hu₂₂ : ⟪u₂, u₂⟫ = 1 := by
    simp only [u₂, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      he_inner]
    norm_num
    field_simp
    nlinarith [hsq2]
  have hu₀₁ : ⟪u₀, u₁⟫ = 0 := by
    simp only [u₀, u₁, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      he_inner]
    norm_num
  have hu₁₀ : ⟪u₁, u₀⟫ = 0 := by rw [real_inner_comm, hu₀₁]
  have hu₀₂ : ⟪u₀, u₂⟫ = 0 := by
    simp only [u₀, u₂, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      he_inner]
    norm_num
  have hu₂₀ : ⟪u₂, u₀⟫ = 0 := by rw [real_inner_comm, hu₀₂]
  have hu₁₂ : ⟪u₁, u₂⟫ = 0 := by
    simp only [u₁, u₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
      he_inner]
    norm_num
  have hu₂₁ : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm, hu₁₂]
  let Q₀ : V →L[ℝ] V := rankOneProj u₀
  let Q₁ : V →L[ℝ] V := rankOneProj u₁
  let Q₂ : V →L[ℝ] V := rankOneProj u₂
  have hP0_eq : P 0 = Q₀ + Q₂ := rfl
  have hP1_eq : P 1 = Q₁ + Q₂ := rfl
  have hP0_idem : P 0 * P 0 = P 0 := by
    rw [hP0_eq, add_mul, mul_add, mul_add, rankOneProj_mul_self hu₀₀,
      rankOneProj_mul_eq_zero hu₀₂, rankOneProj_mul_eq_zero hu₂₀,
      rankOneProj_mul_self hu₂₂, add_zero, zero_add]
  have hP1_idem : P 1 * P 1 = P 1 := by
    rw [hP1_eq, add_mul, mul_add, mul_add, rankOneProj_mul_self hu₁₁,
      rankOneProj_mul_eq_zero hu₁₂, rankOneProj_mul_eq_zero hu₂₁,
      rankOneProj_mul_self hu₂₂, add_zero, zero_add]
  have hP_idem : ∀ i : Fin 2, P i * P i = P i := fun i ↦ by
    fin_cases i
    · exact hP0_idem
    · exact hP1_idem
  have hP0_sa : IsSelfAdjoint (P 0) := by
    rw [hP0_eq]
    exact (isSelfAdjoint_rankOneProj u₀).add (isSelfAdjoint_rankOneProj u₂)
  have hP1_sa : IsSelfAdjoint (P 1) := by
    rw [hP1_eq]
    exact (isSelfAdjoint_rankOneProj u₁).add (isSelfAdjoint_rankOneProj u₂)
  have hP_sa : ∀ i : Fin 2, IsSelfAdjoint (P i) := fun i ↦ by
    fin_cases i
    · exact hP0_sa
    · exact hP1_sa
  have hP01 : P 0 * P 1 = Q₂ := by
    rw [hP0_eq, hP1_eq, add_mul, mul_add, mul_add, rankOneProj_mul_eq_zero hu₀₁,
      rankOneProj_mul_eq_zero hu₀₂, rankOneProj_mul_eq_zero hu₂₁,
      rankOneProj_mul_self hu₂₂, add_zero, zero_add, zero_add]
  have hP10 : P 1 * P 0 = Q₂ := by
    rw [hP1_eq, hP0_eq, add_mul, mul_add, mul_add, rankOneProj_mul_eq_zero hu₁₀,
      rankOneProj_mul_eq_zero hu₁₂, rankOneProj_mul_eq_zero hu₂₀,
      rankOneProj_mul_self hu₂₂, add_zero, zero_add, zero_add]
  have hP_comm : ∀ i j : Fin 2, P i * P j = P j * P i := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact hP01.trans hP10.symm
    · exact hP10.trans hP01.symm
    · rfl
  have hP0_e0_val : P 0 (e 0) = (1 / √2) • u₀ := by
    rw [hP0_eq, add_apply, rankOneProj_apply, rankOneProj_apply,
      hu₀_e0, hu₂_e0, zero_smul, add_zero]
  have hP0_e0_coords : (P 0 (e 0)) 0 = 1 / 2 ∧ (P 0 (e 0)) 1 = 1 / 2 := by
    rw [hP0_e0_val]
    have h0 : (1 / √2) * ((1 / √2) * ((e 0) 0 + (e 1) 0)) = 1 / 2 := by
      rw [he_coord 0 0, he_coord 1 0]
      norm_num
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    have h1 : (1 / √2) * ((1 / √2) * ((e 0) 1 + (e 1) 1)) = 1 / 2 := by
      rw [he_coord 0 1, he_coord 1 1]
      norm_num
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    exact ⟨h0, h1⟩
  have hP0_e0_ne : P 0 (e 0) ≠ 0 ∧ P 0 (e 0) ≠ e 0 := by
    constructor
    · intro h0
      have hcoord : (P 0 (e 0)) 0 = (0 : V) 0 := congrArg (fun v : V ↦ v 0) h0
      rw [hP0_e0_coords.1, PiLp.zero_apply] at hcoord
      norm_num at hcoord
    · intro heq
      have hcoord : (P 0 (e 0)) 1 = (e 0) 1 := congrArg (fun v : V ↦ v 1) heq
      have he0_1 : (e 0) 1 = 0 := by rw [he_coord 0 1]; norm_num
      rw [hP0_e0_coords.2, he0_1] at hcoord
      norm_num at hcoord
  have hu2_ne : u₂ ≠ 0 := by
    intro h0
    have h1 := hu₂₂
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  have hP01_u2 : (P 0 * P 1) u₂ = u₂ := by
    rw [hP01, rankOneProj_apply, hu₂₂, one_smul]
  have hP01_ne : P 0 * P 1 ≠ 0 := by
    intro h0
    have hu := hP01_u2
    rw [h0, zero_apply] at hu
    exact hu2_ne hu.symm
  have hcard : ∀ (S : Finset (Fin 2))
      (hcomm : (S : Set (Fin 2)).Pairwise (Function.onFun Commute P)),
      S.noncommProd P hcomm ≠ 0 → (S.card : ℝ) ≤ 2 := fun S _ _ ↦ by
    exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin 2))
  have hP0_u0 : P 0 u₀ = u₀ := by
    rw [hP0_eq, add_apply, rankOneProj_apply, rankOneProj_apply,
      hu₀₀, hu₂₀, one_smul, zero_smul, add_zero]
  have hP1_u2 : P 1 u₂ = u₂ := by
    rw [hP1_eq, add_apply, rankOneProj_apply, rankOneProj_apply,
      hu₁₂, hu₂₂, zero_smul, one_smul, zero_add]
  have hP_zero : ∀ i : Fin 2, P i 0 = 0 := fun i ↦ map_zero (P i)
  have him : ∀ i : Fin 2, ∃ x : V, (ϕ i x).im ≠ 0 := fun i ↦ by
    fin_cases i
    · refine ⟨u₀, ?_⟩
      change (((1 + Complex.I) / 40 : ℂ) * (⟪u₀, u₀⟫ : ℂ)).im ≠ 0
      rw [hu₀₀, Complex.ofReal_one, mul_one]
      norm_num [Complex.add_im, Complex.div_im]
    · refine ⟨u₂, ?_⟩
      change (((1 - Complex.I) / 40 : ℂ) * (⟪u₂, u₂⟫ : ℂ)).im ≠ 0
      rw [hu₂₂, Complex.ofReal_one, mul_one]
      norm_num [Complex.sub_im, Complex.div_im]
  have hnonconst0 : ϕ 0 (P 0 u₀) ≠ ϕ 0 (P 0 0) := by
    rw [hP0_u0, hP_zero 0]
    intro heq
    have him0 : (ϕ 0 u₀).im = (ϕ 0 0).im := congrArg Complex.im heq
    have hval0 : (ϕ 0 0).im = 0 := by
      change (((1 + Complex.I) / 40 : ℂ) * (⟪u₀, 0⟫ : ℂ)).im = 0
      simp
    have hval1 : (ϕ 0 u₀).im ≠ 0 := by
      change (((1 + Complex.I) / 40 : ℂ) * (⟪u₀, u₀⟫ : ℂ)).im ≠ 0
      rw [hu₀₀, Complex.ofReal_one, mul_one]
      norm_num [Complex.add_im, Complex.div_im]
    rw [hval0] at him0
    exact hval1 him0
  have hnonconst1 : ϕ 1 (P 1 u₂) ≠ ϕ 1 (P 1 0) := by
    rw [hP1_u2, hP_zero 1]
    intro heq
    have him0 : (ϕ 1 u₂).im = (ϕ 1 0).im := congrArg Complex.im heq
    have hval0 : (ϕ 1 0).im = 0 := by
      change (((1 - Complex.I) / 40 : ℂ) * (⟪u₂, 0⟫ : ℂ)).im = 0
      simp
    have hval1 : (ϕ 1 u₂).im ≠ 0 := by
      change (((1 - Complex.I) / 40 : ℂ) * (⟪u₂, u₂⟫ : ℂ)).im ≠ 0
      rw [hu₂₂, Complex.ofReal_one, mul_one]
      norm_num [Complex.sub_im, Complex.div_im]
    rw [hval0] at him0
    exact hval1 him0
  have hnonconst : ∀ i : Fin 2, ∃ x y : V, ϕ i (P i x) ≠ ϕ i (P i y) := fun i ↦ by
    fin_cases i
    · exact ⟨u₀, 0, hnonconst0⟩
    · exact ⟨u₂, 0, hnonconst1⟩
  have hc_pos_norm : ‖((1 + Complex.I) / 40 : ℂ)‖ ≤ 1 / 20 := by
    rw [norm_div]
    have h40 : ‖(40 : ℂ)‖ = 40 := by norm_num
    have hnum : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
      calc ‖(1 : ℂ) + Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
        _ = 2 := by norm_num
    rw [h40]
    linarith
  have hc_neg_norm : ‖((1 - Complex.I) / 40 : ℂ)‖ ≤ 1 / 20 := by
    rw [norm_div]
    have h40 : ‖(40 : ℂ)‖ = 40 := by norm_num
    have hnum : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := by
      calc ‖(1 : ℂ) - Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
        _ = 2 := by norm_num
    rw [h40]
    linarith
  have hlip_form : ∀ (c : ℂ) (u : V), ‖c‖ ≤ 1 / 20 → ⟪u, u⟫ = 1 →
      ∀ x y : V, ‖c * (⟪u, x⟫ : ℂ) - c * (⟪u, y⟫ : ℂ)‖ ≤ (1 / 20 : ℝ) * ‖x - y‖ := by
    intro c u hc hu x y
    have hnorm_u : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu]
      nlinarith [norm_nonneg u]
    calc ‖c * (⟪u, x⟫ : ℂ) - c * (⟪u, y⟫ : ℂ)‖
        = ‖c * ((⟪u, x - y⟫ : ℝ) : ℂ)‖ := by
          rw [← mul_sub, ← Complex.ofReal_sub, inner_sub_right]
      _ = ‖c‖ * |⟪u, x - y⟫| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖c‖ * (‖u‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u (x - y)) (norm_nonneg c)
      _ = ‖c‖ * ‖x - y‖ := by rw [hnorm_u, one_mul]
      _ ≤ (1 / 20 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hϕ_lip : ∀ i : Fin 2, ∀ x y : V, ‖ϕ i x - ϕ i y‖ ≤ L i * ‖x - y‖ := fun i x y ↦ by
    fin_cases i
    · exact hlip_form ((1 + Complex.I) / 40 : ℂ) u₀ hc_pos_norm hu₀₀ x y
    · exact hlip_form ((1 - Complex.I) / 40 : ℂ) u₂ hc_neg_norm hu₂₂ x y
  have hsum : ∀ k : Fin 2,
      (∑ i ∈ @Finset.filter (Fin 2) (fun i ↦ P i * P k ≠ 0)
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * 2) := fun k ↦ by
    have hcard_F : (@Finset.filter (Fin 2) (fun i ↦ P i * P k ≠ 0)
        (Classical.decPred _) Finset.univ).card ≤ 2 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    have hL_sq : ∀ i : Fin 2, L i ^ 2 = (1 / 20 : ℝ) ^ 2 := fun _ ↦ rfl
    simp_rw [hL_sq, Finset.sum_const, nsmul_eq_mul]
    calc ((@Finset.filter (Fin 2) (fun i ↦ P i * P k ≠ 0)
            (Classical.decPred _) Finset.univ).card : ℝ) * (1 / 20 : ℝ) ^ 2
        ≤ (2 : ℝ) * (1 / 20 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_F) (by norm_num)
      _ ≤ 1 / (64 * 2) := by norm_num
  have hL0 : ∀ i : Fin 2, 0 ≤ L i := fun _ ↦ by norm_num
  have hint_ne : ∫ x : V, Complex.exp (∑ i : Fin 2, ϕ i (P i x))
      ∂ProbabilityTheory.stdGaussian V ≠ 0 :=
    invariant_gaussian_integral_ne_zero (by norm_num : (1 : ℝ) ≤ 2) P hP_idem hP_sa hP_comm
      (fun S hS ↦ hcard S (fun _ _ _ _ _ ↦ hP_comm _ _) hS) ϕ L hL0 hϕ_lip hsum
  exact ⟨by norm_num, hP_idem, hP_sa, hP_comm, hP0_e0_coords, hP0_e0_ne,
    ⟨hP01_u2, hP01_ne⟩, hcard, hL0, him, hnonconst, hϕ_lip, hsum, hint_ne⟩

end Papers.arxiv_2606_23556

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Papers.arxiv_2603_16481.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Finite-Dimensional Representer Reduction and Strong Lagrangian Duality

This module formalizes Appendix A (`\label{sec:app_auxiliary}`: Lemma 1 `\label{thm:findim}` and
Lemma 2 `\label{thm:strong_duality}`) and the strict-positivity dual reduction in Appendix B
(`\label{eq:dual_optimal_ge}` in `proof_main_theorem_short.tex`) of Lahr et al. (2026), *Optimal
uncertainty bounds for multivariate kernel regression under bounded noise: A Gaussian process-based
dual function* (`arXiv:2603.16481v3`).
-/

public section

open InnerProductSpace Matrix Set
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2603_16481

/-! ### Existence of Full-Column-Rank Gram Factorizations -/

section FeatureFactorization

/-- Every positive-semidefinite block kernel matrix `K ∈ ℝ^{(m·n_f) × (m·n_f)}` admits a
full-column-rank Gram factorization `K = Φ * Φᵀ` with `r ≤ m * n_f`. -/
theorem exists_isFeatureFactorization {m n_f : ℕ}
    {K : Matrix (Fin m × Fin n_f) (Fin m × Fin n_f) ℝ} (hK : K.PosSemidef) :
    ∃ (r : ℕ) (Φ : Matrix (Fin m × Fin n_f) (Fin r) ℝ),
      r ≤ m * n_f ∧ IsFeatureFactorization K Φ := by
  classical
  let ι := Fin m × Fin n_f
  let S : Matrix ι ι ℝ := CFC.sqrt K
  have hS_mul : S * Sᵀ = K := hK.sqrt_mul_transpose_sqrt
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)).isHermitian
  let R : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (toEuclideanLin S)
  let r : ℕ := Module.finrank ℝ R
  have hr : r ≤ m * n_f := by
    calc r ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := Submodule.finrank_le R
      _ = Fintype.card ι := finrank_euclideanSpace
      _ = m * n_f := by simp [ι]
  let b : OrthonormalBasis (Fin r) ℝ R := stdOrthonormalBasis ℝ R
  let Φ : Matrix ι (Fin r) ℝ :=
    Matrix.of fun p k ↦ (toEuclideanLin Sᵀ (b k : EuclideanSpace ℝ ι)).ofLp p
  refine ⟨r, Φ, hr, ?_, ?_⟩
  · ext p q
    dsimp only [Φ]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    let up : EuclideanSpace ℝ ι := toEuclideanLin S (EuclideanSpace.single p 1)
    let uq : EuclideanSpace ℝ ι := toEuclideanLin S (EuclideanSpace.single q 1)
    have hup : up ∈ R := LinearMap.mem_range_self _ _
    have huq : uq ∈ R := LinearMap.mem_range_self _ _
    have hS_sym : ∀ a b : ι, S a b = S b a := by
      intro a b
      have := congr_fun (congr_fun hS_herm.eq b) a
      simpa [conjTranspose_apply] using this
    have hup_entry : ∀ i : ι, up.ofLp i = S p i := by
      intro i
      rw [hS_sym p i]
      simp [up, toEuclideanLin, EuclideanSpace.single, PiLp.ofLp_single]
    have huq_entry : ∀ i : ι, uq.ofLp i = S q i := by
      intro i
      rw [hS_sym q i]
      simp [uq, toEuclideanLin, EuclideanSpace.single, PiLp.ofLp_single]
    have hparseval := b.sum_inner_mul_inner (⟨up, hup⟩ : R) (⟨uq, huq⟩ : R)
    have hinner_eq : ∀ k : Fin r,
        ⟪(⟨up, hup⟩ : R), b k⟫_ℝ * ⟪b k, (⟨uq, huq⟩ : R)⟫_ℝ =
          (toEuclideanLin Sᵀ (b k : EuclideanSpace ℝ ι)).ofLp p *
            (toEuclideanLin Sᵀ (b k : EuclideanSpace ℝ ι)).ofLp q := by
      intro k
      have hk1 : ⟪(⟨up, hup⟩ : R), b k⟫_ℝ =
          (toEuclideanLin Sᵀ (b k : EuclideanSpace ℝ ι)).ofLp p := by
        change ⟪up, (b k : EuclideanSpace ℝ ι)⟫_ℝ = _
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, hup_entry,
          toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hS_sym p i]; ring
      have hk2 : ⟪b k, (⟨uq, huq⟩ : R)⟫_ℝ =
          (toEuclideanLin Sᵀ (b k : EuclideanSpace ℝ ι)).ofLp q := by
        change ⟪(b k : EuclideanSpace ℝ ι), uq⟫_ℝ = _
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, huq_entry,
          toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hS_sym i q]
      rw [hk1, hk2]
    have hK_pq : K p q = ⟪up, uq⟫_ℝ := by
      rw [← hS_mul, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, hup_entry, huq_entry]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hK_pq]
    change ⟪(⟨up, hup⟩ : R), (⟨uq, huq⟩ : R)⟫_ℝ = _
    rw [← hparseval]
    refine Finset.sum_congr rfl fun k _ ↦ hinner_eq k
  · intro α₁ α₂ hα
    let v : EuclideanSpace ℝ ι :=
      ∑ k : Fin r, (α₁ k - α₂ k) • (b k : EuclideanSpace ℝ ι)
    have hv_mem : v ∈ R :=
      Submodule.sum_mem R fun k _ ↦ Submodule.smul_mem R _ (b k).2
    have hSTv : toEuclideanLin Sᵀ v = 0 := by
      ext p
      have hp := congr_fun hα p
      have hsubp : (Φ *ᵥ α₁) p - (Φ *ᵥ α₂) p = 0 := sub_eq_zero.mpr hp
      simp only [toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, transpose_apply,
        WithLp.ofLp_zero, Pi.zero_apply, v, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin r,
          (∑ i : ι, S i p * ((α₁ k - α₂ k) * (b k : EuclideanSpace ℝ ι).ofLp i)) =
            Φ p k * α₁ k - Φ p k * α₂ k := by
        intro k
        simp only [Φ, Matrix.of_apply, toEuclideanLin, Matrix.toLpLin_apply, mulVec,
          dotProduct, transpose_apply]
        have hsum_k : (∑ i : ι, S i p * ((α₁ k - α₂ k) * (b k : EuclideanSpace ℝ ι).ofLp i)) =
            (α₁ k - α₂ k) * ∑ i : ι, S i p * (b k : EuclideanSpace ℝ ι).ofLp i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_k]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simpa [Φ, mulVec, dotProduct] using hsubp
    have hv_orth : v ∈ Rᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      obtain ⟨w, rfl⟩ := hu
      have hinner0 : ⟪w, toEuclideanLin Sᵀ v⟫_ℝ = 0 := by
        rw [hSTv, inner_zero_right]
      have hadj : ⟪toEuclideanLin S w, v⟫_ℝ = ⟪w, toEuclideanLin Sᵀ v⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
          toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [real_inner_comm, hadj]
      exact hinner0
    have hv0 : v = 0 := by
      have hvv : ⟪v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal' R v).mp hv_orth v hv_mem
      exact inner_self_eq_zero.mp hvv
    have hv_sub : (∑ k : Fin r, (α₁ k - α₂ k) • b k) = 0 :=
      Subtype.ext (by simpa [v, Submodule.coe_sum, Submodule.coe_smul] using hv0)
    ext k
    have hk := congr_arg (fun u : R ↦ ⟪b k, u⟫_ℝ) hv_sub
    rw [inner_sum, Finset.sum_eq_single k] at hk
    · have hb_self : ⟪b k, b k⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
      rw [inner_smul_right, hb_self, mul_one, inner_zero_right] at hk
      exact sub_eq_zero.mp hk
    · intro j _ hjk
      rw [inner_smul_right, b.inner_eq_zero (Ne.symm hjk), mul_zero]
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem

end FeatureFactorization

/-! ### Finite-Dimensional Representer Reduction (Lemma 1) -/

section RepresenterReduction

variable {X : Type*} {N n_f n_con r : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Linear combination of RKHS kernel sections at sample and test inputs `z : Fin (N + 1) → X`. -/
@[expose] noncomputable def rkhsFeatureLinComb (z : Fin (N + 1) → X)
    (α : Fin (N + 1) × Fin n_f → ℝ) : H :=
  ∑ p : Fin (N + 1) × Fin n_f,
    α p • RKHS.kerFun H (z p.1) (EuclideanSpace.single p.2 (1 : ℝ))

/-- Unfolding lemma for `rkhsFeatureLinComb`. -/
theorem rkhsFeatureLinComb_def (z : Fin (N + 1) → X)
    (α : Fin (N + 1) × Fin n_f → ℝ) :
    rkhsFeatureLinComb H z α =
      ∑ p : Fin (N + 1) × Fin n_f,
        α p • RKHS.kerFun H (z p.1) (EuclideanSpace.single p.2 (1 : ℝ)) :=
  rfl

/-- Finite-dimensional nodal subspace spanned by the kernel sections at `z : Fin (N + 1) → X`. -/
noncomputable def rkhsNodalSubspace (z : Fin (N + 1) → X) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun p : Fin (N + 1) × Fin n_f ↦
    RKHS.kerFun H (z p.1) (EuclideanSpace.single p.2 (1 : ℝ)))

private instance instFiniteDimensionalRkhsNodalSubspace (z : Fin (N + 1) → X) :
    FiniteDimensional ℝ (rkhsNodalSubspace H z) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Membership in `rkhsNodalSubspace` is equivalent to being a linear combination of kernel
sections at `z`. -/
theorem mem_rkhsNodalSubspace_iff_exists_linComb (z : Fin (N + 1) → X) (g : H) :
    g ∈ rkhsNodalSubspace H z ↔ ∃ α : Fin (N + 1) × Fin n_f → ℝ, rkhsFeatureLinComb H z α = g := by
  constructor
  · intro hg
    rw [rkhsNodalSubspace, Submodule.mem_span_range_iff_exists_fun] at hg
    obtain ⟨α, rfl⟩ := hg
    exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Orthogonal projection of `f : H` onto `rkhsNodalSubspace H z`. -/
noncomputable def rkhsNodalProjection (z : Fin (N + 1) → X) (f : H) : H :=
  ((rkhsNodalSubspace H z).orthogonalProjectionOnto f : H)

/-- The orthogonal projection `rkhsNodalProjection H z f` lies in `rkhsNodalSubspace H z`. -/
theorem rkhsNodalProjection_mem (z : Fin (N + 1) → X) (f : H) :
    rkhsNodalProjection H z f ∈ rkhsNodalSubspace H z :=
  ((rkhsNodalSubspace H z).orthogonalProjectionOnto f).2

/-- Orthogonal projection onto `rkhsNodalSubspace H z` preserves point evaluations at every
`z i`. -/
theorem rkhsNodalProjection_eval_eq (z : Fin (N + 1) → X) (f : H)
    (i : Fin (N + 1)) :
    rkhsNodalProjection H z f (z i) = f (z i) := by
  let proj : rkhsNodalSubspace H z := (rkhsNodalSubspace H z).orthogonalProjectionOnto f
  ext a
  let k_ia : rkhsNodalSubspace H z :=
    ⟨RKHS.kerFun H (z i) (EuclideanSpace.single a (1 : ℝ)),
      Submodule.subset_span ⟨(i, a), rfl⟩⟩
  have hproj : ⟪k_ia, proj⟫_ℝ = ⟪(k_ia : H), f⟫_ℝ :=
    (rkhsNodalSubspace H z).inner_orthogonalProjectionOnto_eq_of_mem_left k_ia f
  have hinner_eq : ⟪EuclideanSpace.single a (1 : ℝ), (proj : H) (z i)⟫_ℝ =
      ⟪EuclideanSpace.single a (1 : ℝ), f (z i)⟫_ℝ := by
    rw [← RKHS.kerFun_inner, ← RKHS.kerFun_inner]
    exact hproj
  change ((proj : H) (z i)).ofLp a = (f (z i)).ofLp a
  simpa [PiLp.inner_apply, EuclideanSpace.single, PiLp.ofLp_single] using hinner_eq

/-- Orthogonal projection onto `rkhsNodalSubspace H z` does not increase the squared RKHS norm. -/
theorem rkhsNodalProjection_norm_sq_le {n_f : ℕ}
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    (z : Fin (N + 1) → X) (f : H) :
    ‖rkhsNodalProjection H z f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hle : ‖(rkhsNodalSubspace H z).orthogonalProjectionOnto f‖ ≤ ‖f‖ :=
    (rkhsNodalSubspace H z).norm_orthogonalProjectionOnto_apply_le f
  rw [rkhsNodalProjection, ← AddSubgroupClass.coe_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private theorem transpose_mulVec_surjective_of_injective
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hinj : Function.Injective Φ.mulVec) :
    Function.Surjective Φᵀ.mulVec := by
  classical
  let ι := Fin (N + 1) × Fin n_f
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    LinearMap.range (toEuclideanLin Φᵀ)
  have hL_top : L = ⊤ := by
    by_contra hne
    have horth_ne : Lᗮ ≠ ⊥ := by
      rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hΦw : Φ.mulVec w.ofLp = 0 := by
      ext p
      have hp : ⟪toEuclideanLin Φᵀ (EuclideanSpace.single p 1), w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' L w).mp hw_orth _ (LinearMap.mem_range_self _ _)
      have hcalc : ⟪toEuclideanLin Φᵀ (EuclideanSpace.single p 1), w⟫_ℝ = (Φ *ᵥ w.ofLp) p := by
        simp only [toEuclideanLin, Matrix.toLpLin_apply,
          PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, transpose_apply,
          mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · simp [mul_comm]
        · intro i _ hip; simp [hip]
        · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
      rwa [hcalc] at hp
    have hw0 : w.ofLp = 0 := hinj (by simpa using hΦw)
    exact hw_ne (WithLp.ofLp_injective 2 hw0)
  intro θ
  have hmem : (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin r)) ∈ L := by
    rw [hL_top]; exact Submodule.mem_top
  obtain ⟨α, hα⟩ := hmem
  refine ⟨α.ofLp, ?_⟩
  ext k
  have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp k) hα
  simpa [toEuclideanLin, Matrix.toLpLin_apply] using hk

private theorem rkhsFeatureLinComb_eval_ofLp (z : Fin (N + 1) → X)
    (α : Fin (N + 1) × Fin n_f → ℝ) (i : Fin (N + 1)) (a : Fin n_f) :
    ((rkhsFeatureLinComb H z α) (z i)).ofLp a =
      (kernelBlockMat H z z *ᵥ α) (i, a) := by
  have hinner : ⟪rkhsFeatureLinComb H z α,
      RKHS.kerFun H (z i) (EuclideanSpace.single a (1 : ℝ))⟫_ℝ =
      ((rkhsFeatureLinComb H z α) (z i)).ofLp a := by
    rw [RKHS.inner_kerFun]
    simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [← hinner, rkhsFeatureLinComb, sum_inner]
  simp only [real_inner_smul_left, mulVec, dotProduct, kernelBlockMat_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [RKHS.inner_kerFun, RKHS.kerFun_apply, real_inner_comm, mul_comm]

private theorem trainFeatureMat_mulVec_eq (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (θ : Fin r → ℝ) (i : Fin N) (a : Fin n_f) :
    (trainFeatureMat Φ *ᵥ θ) (i, a) = (Φ *ᵥ θ) (i.castSucc, a) := by
  simp [trainFeatureMat_apply, mulVec, dotProduct]

private theorem testFeatureMat_mulVec_eq (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (θ : Fin r → ℝ) (a : Fin n_f) :
    (testFeatureMat Φ *ᵥ θ) a = (Φ *ᵥ θ) (Fin.last N, a) := by
  simp [testFeatureMat_apply, mulVec, dotProduct]

/-- **Lemma 1**:
For any full-column-rank Gram factorization `K^f_{1:N+1,1:N+1} = Φ_{1:N+1} Φ_{1:N+1}ᵀ`, the
optimal value of the infinite-dimensional worst-case bound
coincides with the optimal value of the finite-dimensional convex program. -/
theorem finDimWorstCaseBound_eq_infDimWorstCaseBound
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h =
      infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test := by
  let z : Fin (N + 1) → X := Fin.snoc x x_test
  have hz_train : ∀ i : Fin N, z i.castSucc = x i := fun i ↦ by simp [z]
  have hz_test : z (Fin.last N) = x_test := by simp [z]
  have himg_eq :
      ((fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) ''
        finDimFeasibleSet c y P_w Γ_w Γ_f Φ) =
      ((fun p : H × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
        infDimFeasibleSet H x c y P_w Γ_w Γ_f) := by
    ext val
    constructor
    · rintro ⟨θ, ⟨hθ_norm, hθ_noise⟩, rfl⟩
      obtain ⟨α, rfl⟩ := transpose_mulVec_surjective_of_injective hPhi.2 θ
      let f : H := rkhsFeatureLinComb H z α
      let w : Fin N → ℝ := fun i ↦ y i - ⟪c i, f (x i)⟫_ℝ
      have hΦα : Φ *ᵥ (Φᵀ *ᵥ α) = kernelBlockMat H z z *ᵥ α := by
        rw [hPhi.1, Matrix.mulVec_mulVec]
      have hf_eval : ∀ (i : Fin (N + 1)) (a : Fin n_f),
          (f (z i)).ofLp a = (Φ *ᵥ (Φᵀ *ᵥ α)) (i, a) := by
        intro i a
        rw [rkhsFeatureLinComb_eval_ofLp, ← hΦα]
      have hw_eq : w = y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ (Φᵀ *ᵥ α)) := by
        ext i
        simp only [w, Pi.sub_apply, transpose_measBlockMat_mulVec, sub_right_inj]
        congr 1
        ext a
        dsimp only
        rw [trainFeatureMat_mulVec_eq, ← hf_eval, hz_train]
      refine ⟨(f, w), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        simp [w]
      · intro j
        rw [hw_eq]
        exact hθ_noise j
      · have hnorm_f : ‖f‖ ^ 2 = (Φᵀ *ᵥ α) ⬝ᵥ (Φᵀ *ᵥ α) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΦα, dotProduct_comm,
            dotProduct_kernelBlockMat_mulVec]
          rfl
        rw [hnorm_f]
        exact hθ_norm
      · simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [testFeatureMat_mulVec_eq, ← hf_eval, hz_test, mul_comm]
    · rintro ⟨⟨f, w⟩, ⟨hf_data, hf_noise, hf_norm⟩, rfl⟩
      let proj : H := rkhsNodalProjection H z f
      have hproj_mem : proj ∈ rkhsNodalSubspace H z := rkhsNodalProjection_mem H z f
      obtain ⟨α, hα⟩ := (mem_rkhsNodalSubspace_iff_exists_linComb H z proj).mp hproj_mem
      let θ : Fin r → ℝ := Φᵀ *ᵥ α
      have hΦα : Φ *ᵥ θ = kernelBlockMat H z z *ᵥ α := by
        dsimp only [θ]
        rw [hPhi.1, Matrix.mulVec_mulVec]
      have hf_proj_eval : ∀ i : Fin (N + 1), f (z i) = rkhsFeatureLinComb H z α (z i) := by
        intro i
        rw [hα]
        exact (rkhsNodalProjection_eval_eq H z f i).symm
      have hres_eq : y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ) = w := by
        ext i
        simp only [Pi.sub_apply, transpose_measBlockMat_mulVec]
        have hvec : WithLp.toLp 2 (fun a : Fin n_f ↦ (trainFeatureMat Φ *ᵥ θ) (i, a)) =
            f (x i) := by
          ext a
          rw [WithLp.ofLp_toLp, trainFeatureMat_mulVec_eq, hΦα,
            ← rkhsFeatureLinComb_eval_ofLp, ← hf_proj_eval, hz_train]
        have hdi : ⟪c i, f (x i)⟫_ℝ + w i = y i := hf_data i
        rw [hvec, ← hdi]
        ring
      refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
      · have hnorm_proj : θ ⬝ᵥ θ = ‖proj‖ ^ 2 := by
          dsimp only [θ]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΦα, dotProduct_comm,
            dotProduct_kernelBlockMat_mulVec]
          change ‖rkhsFeatureLinComb H z α‖ ^ 2 = ‖proj‖ ^ 2
          rw [hα]
        rw [hnorm_proj]
        exact (rkhsNodalProjection_norm_sq_le H z f).trans hf_norm
      · intro j
        rw [hres_eq]
        exact hf_noise j
      · simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [testFeatureMat_mulVec_eq, hΦα, ← rkhsFeatureLinComb_eval_ofLp,
          ← hf_proj_eval, hz_test, mul_comm]
  rw [finDimWorstCaseBound_def, infDimWorstCaseBound_def, himg_eq]

end RepresenterReduction

/-! ### Strong Lagrangian Duality and Dual Positivity Reduction (Lemma 2) -/

section StrongDuality

variable {X : Type*} {N n_f n_con r : ℕ}

/-- Lagrangian `L(θ, λ₀, λ_{1:n_con})` of the finite-dimensional convex program. -/
@[expose] def finDimLagrangian (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (θ : Fin r → ℝ) (lam0 : ℝ) (lam : Fin n_con → ℝ) : ℝ :=
  h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) -
    lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
    ∑ j : Fin n_con, lam j *
      (let res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
       res ⬝ᵥ ((P_w j) *ᵥ res) - (Γ_w j) ^ 2)

/-- Definitional unfolding of `finDimLagrangian`. -/
theorem finDimLagrangian_def (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (θ : Fin r → ℝ) (lam0 : ℝ) (lam : Fin n_con → ℝ) :
    finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam =
      h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) -
        lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
        ∑ j : Fin n_con, lam j *
          ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
            ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) - (Γ_w j) ^ 2) :=
  rfl

/-- Concave dual function `d(λ₀, λ_{1:n_con}) = sup_{θ ∈ ℝ^r} L(θ, λ₀, λ_{1:n_con})`
(`\label{eq:dual_optimal_geq}`,
`proof_main_theorem_short.tex:22–24`). -/
@[expose] noncomputable def finDimDualFn (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (lam0 : ℝ) (lam : Fin n_con → ℝ) : ℝ :=
  sSup (Set.range fun θ : Fin r → ℝ ↦
    finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam)

/-- Definitional unfolding of `finDimDualFn`. -/
theorem finDimDualFn_def (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (lam0 : ℝ) (lam : Fin n_con → ℝ) :
    finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam =
      sSup (Set.range fun θ : Fin r → ℝ ↦
        finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam) :=
  rfl

/-- Minimum-norm RKHS interpolation constructs a feature vector `θ^tr ∈ ℝ^r` satisfying
`‖θ^tr‖₂² < Γ_f²` and exact residual matching `y - Cᵀ Φ_{1:N} θ^tr = w` under Assumption 2 and
measurement consistency. -/
theorem exists_interpolating_feature_vec
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ} (x_test : X)
    (hrkhs : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    ∃ θ_tr : Fin r → ℝ,
      θ_tr ⬝ᵥ θ_tr < Γ_f ^ 2 ∧
      y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr) = w := by
  let z : Fin (N + 1) → X := Fin.snoc x x_test
  let proj : H := rkhsNodalProjection H z f_tr
  have hproj_mem : proj ∈ rkhsNodalSubspace H z := rkhsNodalProjection_mem H z f_tr
  obtain ⟨α, hα⟩ := (mem_rkhsNodalSubspace_iff_exists_linComb H z proj).mp hproj_mem
  let θ_tr : Fin r → ℝ := Φᵀ *ᵥ α
  have hΦα : Φ *ᵥ θ_tr = kernelBlockMat H z z *ᵥ α := by
    dsimp only [θ_tr]
    rw [hPhi.1, Matrix.mulVec_mulVec]
  have hres_eq : y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr) = w := by
    ext i
    simp only [Pi.sub_apply, transpose_measBlockMat_mulVec]
    have hvec : WithLp.toLp 2 (fun a : Fin n_f ↦ (trainFeatureMat Φ *ᵥ θ_tr) (i, a)) =
        f_tr (x i) := by
      ext a
      rw [WithLp.ofLp_toLp, trainFeatureMat_mulVec_eq, hΦα,
        ← rkhsFeatureLinComb_eval_ofLp, hα, rkhsNodalProjection_eval_eq]
      simp [z]
    rw [hvec, hdata i]
    ring
  refine ⟨θ_tr, ?_, hres_eq⟩
  have hnorm_proj : θ_tr ⬝ᵥ θ_tr = ‖proj‖ ^ 2 := by
    dsimp only [θ_tr]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΦα, dotProduct_comm,
      dotProduct_kernelBlockMat_mulVec]
    change ‖rkhsFeatureLinComb H z α‖ ^ 2 = ‖proj‖ ^ 2
    rw [hα]
  rw [hnorm_proj]
  exact (rkhsNodalProjection_norm_sq_le H z f_tr).trans_lt
    (pow_lt_pow_left₀ hrkhs.2 (norm_nonneg _) (by norm_num))

/-- Existence of a strictly feasible parameter vector `θ^tr ∈ ℝ^r` satisfying Slater's
condition for Problem. -/
theorem exists_strictly_feasible_finDim
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ} (x_test : X)
    (hnoise : BoundedNoiseAssump P_w Γ_w w)
    (hrkhs : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    ∃ θ_tr : Fin r → ℝ,
      θ_tr ⬝ᵥ θ_tr < Γ_f ^ 2 ∧
      ∀ j : Fin n_con,
        let res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr)
        res ⬝ᵥ ((P_w j) *ᵥ res) < (Γ_w j) ^ 2 := by
  obtain ⟨θ_tr, hnorm, hres⟩ := exists_interpolating_feature_vec H x_test hrkhs hdata hPhi
  refine ⟨θ_tr, hnorm, fun j ↦ ?_⟩
  dsimp only
  rw [hres]
  exact hnoise.2.2.2 j

private theorem isCompact_finDimFeasibleSet
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    IsCompact (finDimFeasibleSet c y P_w Γ_w Γ_f Φ) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have hclosed0 : IsClosed {θ : Fin r → ℝ | θ ⬝ᵥ θ ≤ Γ_f ^ 2} :=
      isClosed_le (by fun_prop) continuous_const
    have hclosedj : ∀ j : Fin n_con, IsClosed {θ : Fin r → ℝ |
        (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) ≤ (Γ_w j) ^ 2} := by
      intro j
      exact isClosed_le (by fun_prop) continuous_const
    have heq : finDimFeasibleSet c y P_w Γ_w Γ_f Φ =
        {θ : Fin r → ℝ | θ ⬝ᵥ θ ≤ Γ_f ^ 2} ∩
          ⋂ j : Fin n_con, {θ : Fin r → ℝ |
            (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
              ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) ≤ (Γ_w j) ^ 2} := by
      ext θ
      simp
    rw [heq]
    exact hclosed0.inter (isClosed_iInter hclosedj)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin r → ℝ)]
    refine ⟨|Γ_f| + 1, fun θ hθ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hk_sq : ‖θ k‖ ^ 2 ≤ θ ⬝ᵥ θ := by
      rw [Real.norm_eq_abs, sq_abs, dotProduct]
      simpa only [sq] using
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (θ i)) (Finset.mem_univ k)
    have hle : ‖θ k‖ ^ 2 ≤ (|Γ_f| + 1) ^ 2 := by
      nlinarith [sq_abs Γ_f, abs_nonneg Γ_f, hθ.1]
    nlinarith [norm_nonneg (θ k), abs_nonneg Γ_f]

private theorem convexOn_quadForm_of_posSemidef {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) :
    ConvexOn ℝ Set.univ (fun u : Fin m → ℝ ↦ u ⬝ᵥ (P *ᵥ u)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsym : ∀ x y : Fin m → ℝ, x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
    intro x y
    have hh := hP.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    rw [← Matrix.vecMul_transpose, hh, Matrix.dotProduct_mulVec, dotProduct_comm]
  have hdiff : (u - v) ⬝ᵥ (P *ᵥ (u - v)) =
      u ⬝ᵥ (P *ᵥ u) - 2 * (u ⬝ᵥ (P *ᵥ v)) + v ⬝ᵥ (P *ᵥ v) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym v u]
    ring
  have hdiff_nn : 0 ≤ (u - v) ⬝ᵥ (P *ᵥ (u - v)) := by
    simpa using hP.dotProduct_mulVec_nonneg (u - v)
  have hcomb : (a • u + b • v) ⬝ᵥ (P *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (P *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (P *ᵥ v)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct,
      smul_dotProduct, smul_eq_mul, hsym v u]
    ring
  have ha_eq : a - a ^ 2 = a * b := by
    have : a * (1 - a) = a * b := by congr 1; linarith
    linarith
  have hb_eq : b - b ^ 2 = a * b := by
    have : b * (1 - b) = b * a := by congr 1; linarith
    linarith
  have hquad_nonneg : 0 ≤ a * b * ((u - v) ⬝ᵥ (P *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) hdiff_nn
  rw [hdiff] at hquad_nonneg
  simp only [smul_eq_mul]
  linear_combination hcomb + hquad_nonneg - (u ⬝ᵥ (P *ᵥ u)) * ha_eq - (v ⬝ᵥ (P *ᵥ v)) * hb_eq

/-- **Lemma 2**:
Under Assumptions 1 and 2, strong duality holds for the finite-dimensional convex program: its
optimal value coincides with the infimum of the dual
function `d(λ₀, λ_{1:n_con})` over nonnegative multipliers `λ₀ ≥ 0, λ_j ≥ 0` with bounded
Lagrangian supremum. -/
theorem strong_duality_finDim
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ} (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (hnoise : BoundedNoiseAssump P_w Γ_w w)
    (hrkhs : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h =
      sInf { d : ℝ | ∃ (lam0 : ℝ) (lam : Fin n_con → ℝ),
        0 ≤ lam0 ∧ (∀ j, 0 ≤ lam j) ∧
        BddAbove (Set.range fun θ : Fin r → ℝ ↦
          finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam) ∧
        d = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam } := by
  obtain ⟨θ_tr, hθ_tr0, hθ_trj⟩ :=
    exists_strictly_feasible_finDim H x_test hnoise hrkhs hdata hPhi
  have hfeas_tr : θ_tr ∈ finDimFeasibleSet c y P_w Γ_w Γ_f Φ :=
    ⟨hθ_tr0.le, fun j ↦ (hθ_trj j).le⟩
  have hcomp := isCompact_finDimFeasibleSet c y P_w Γ_w Γ_f Φ
  have hcont_obj : Continuous (fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) := by
    fun_prop
  obtain ⟨θ_star, hθ_star_mem, hθ_star_max⟩ :=
    hcomp.exists_isMaxOn ⟨θ_tr, hfeas_tr⟩ hcont_obj.continuousOn
  have hval_star : finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h =
      h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) := by
    rw [finDimWorstCaseBound_def]
    refine le_antisymm ?_ (le_csSup (hcomp.image hcont_obj).bddAbove
      ⟨θ_star, hθ_star_mem, rfl⟩)
    refine csSup_le (Set.Nonempty.image _ ⟨θ_tr, hfeas_tr⟩) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hθ_star_max hθ
  let ι := Unit ⊕ Fin n_con
  let f₀ : (Fin r → ℝ) → ℝ := fun θ ↦ -(h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ))
  let g : ι → (Fin r → ℝ) → ℝ := fun idx θ ↦ match idx with
    | Sum.inl () => θ ⬝ᵥ θ - Γ_f ^ 2
    | Sum.inr j =>
        let res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
        res ⬝ᵥ ((P_w j) *ᵥ res) - (Γ_w j) ^ 2
  have hf₀_conv : ConvexOn ℝ Set.univ f₀ := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
    simp only [f₀, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  have hg_conv : ∀ idx : ι, ConvexOn ℝ Set.univ (g idx) := by
    rintro (⟨⟩ | j)
    · have h1 := convexOn_quadForm_of_posSemidef (Matrix.PosSemidef.one (R := ℝ) (n := Fin r))
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have h2 := h1.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
      simp only [g, Matrix.one_mulVec, smul_eq_mul] at h2 ⊢
      have hΓ : Γ_f ^ 2 = a * Γ_f ^ 2 + b * Γ_f ^ 2 := by rw [← add_mul, hab, one_mul]
      linarith
    · have hP := convexOn_quadForm_of_posSemidef (hnoise.2.1 j)
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      let res : (Fin r → ℝ) → (Fin N → ℝ) :=
        fun θ ↦ y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
      have hres_aff : res (a • u + b • v) = a • res u + b • res v := by
        ext i
        have hy : y i = a * y i + b * y i := by rw [← add_mul, hab, one_mul]
        simp only [res, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec_add, mulVec_smul]
        linarith
      have h2 := hP.2 (Set.mem_univ (res u)) (Set.mem_univ (res v)) ha hb hab
      change res (a • u + b • v) ⬝ᵥ ((P_w j) *ᵥ res (a • u + b • v)) - (Γ_w j) ^ 2 ≤
        a * (res u ⬝ᵥ ((P_w j) *ᵥ res u) - (Γ_w j) ^ 2) +
        b * (res v ⬝ᵥ ((P_w j) *ᵥ res v) - (Γ_w j) ^ 2)
      rw [hres_aff]
      simp only [smul_eq_mul] at h2
      have hΓ : (Γ_w j) ^ 2 = a * (Γ_w j) ^ 2 + b * (Γ_w j) ^ 2 := by rw [← add_mul, hab, one_mul]
      linarith
  have hsl : TauCeti.HasSlaterCondition Set.univ g := by
    rw [TauCeti.hasSlaterCondition_iff]
    refine ⟨θ_tr, Set.mem_univ θ_tr, ?_⟩
    rintro (⟨⟩ | j)
    · simpa [g] using hθ_tr0
    · simpa [g] using hθ_trj j
  have hfeas_g : θ_star ∈ TauCeti.ineqFeasibleSet Set.univ g := by
    rw [TauCeti.mem_ineqFeasibleSet_iff]
    refine ⟨Set.mem_univ θ_star, ?_⟩
    rintro (⟨⟩ | j)
    · simpa [g] using hθ_star_mem.1
    · simpa [g] using hθ_star_mem.2 j
  have hmin_f₀ : IsMinOn f₀ (TauCeti.ineqFeasibleSet Set.univ g) θ_star := by
    rw [isMinOn_iff]
    intro θ hθ
    rw [TauCeti.mem_ineqFeasibleSet_iff] at hθ
    have hθ_mem : θ ∈ finDimFeasibleSet c y P_w Γ_w Γ_f Φ :=
      ⟨by simpa [g] using hθ.2 (Sum.inl ()), fun j ↦ by simpa [g] using hθ.2 (Sum.inr j)⟩
    have hle : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) ≤ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) :=
      hθ_star_max hθ_mem
    simp only [f₀]
    linarith
  obtain ⟨lamBar, hsad⟩ :=
    TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
      convex_univ hf₀_conv hg_conv hsl hfeas_g hmin_f₀
  obtain ⟨_, hlamBar_nn, hcompl, hmin_lag⟩ :=
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  let lam0_star : ℝ := lamBar (Sum.inl ())
  let lam_star : Fin n_con → ℝ := fun j ↦ lamBar (Sum.inr j)
  have hlam0_star_nn : 0 ≤ lam0_star := hlamBar_nn (Sum.inl ())
  have hlam_star_nn : ∀ j, 0 ≤ lam_star j := fun j ↦ hlamBar_nn (Sum.inr j)
  have hlag_star_eq :
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ_star lam0_star lam_star =
        h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) := by
    have hc0 : lam0_star * (θ_star ⬝ᵥ θ_star - Γ_f ^ 2) = 0 := by
      simpa [lam0_star, g] using hcompl (Sum.inl ())
    have hcj : ∀ j : Fin n_con,
        lam_star j *
          ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_star)) ⬝ᵥ
            ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_star))) -
            (Γ_w j) ^ 2) = 0 := by
      intro j
      simpa [lam_star, g] using hcompl (Sum.inr j)
    simp only [finDimLagrangian, hc0, sub_zero, hcj, Finset.sum_const_zero]
  have hlag_star_le : ∀ θ : Fin r → ℝ,
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0_star lam_star ≤
        h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) := by
    intro θ
    have hle := hmin_lag θ (Set.mem_univ θ)
    rw [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at hle
    have h1 : finDimLagrangian c y P_w Γ_w Γ_f Φ h θ_star lam0_star lam_star =
        -(f₀ θ_star + (lamBar (Sum.inl default) * g (Sum.inl default) θ_star +
          ∑ j : Fin n_con, lamBar (Sum.inr j) * g (Sum.inr j) θ_star)) := by
      simp only [finDimLagrangian, f₀, g, lam0_star, lam_star]; ring
    have h2 : finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0_star lam_star =
        -(f₀ θ + (lamBar (Sum.inl default) * g (Sum.inl default) θ +
          ∑ j : Fin n_con, lamBar (Sum.inr j) * g (Sum.inr j) θ)) := by
      simp only [finDimLagrangian, f₀, g, lam0_star, lam_star]; ring
    rw [← hlag_star_eq, h1, h2]
    linarith
  have hweak : ∀ (lam0 : ℝ) (lam : Fin n_con → ℝ),
      0 ≤ lam0 → (∀ j, 0 ≤ lam j) →
      finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h ≤
        finDimLagrangian c y P_w Γ_w Γ_f Φ h θ_star lam0 lam := by
    intro lam0 lam hlam0 hlam
    rw [hval_star]
    simp only [finDimLagrangian]
    have h0_le : lam0 * (θ_star ⬝ᵥ θ_star - Γ_f ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam0 (sub_nonpos.mpr hθ_star_mem.1)
    have hj_le : ∑ j : Fin n_con, lam j *
        ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_star)) ⬝ᵥ
          ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_star))) -
          (Γ_w j) ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam j) (sub_nonpos.mpr (hθ_star_mem.2 j))
    linarith
  have hbdd_star : BddAbove (Set.range fun θ : Fin r → ℝ ↦
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0_star lam_star) :=
    ⟨h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star), by rintro _ ⟨θ, rfl⟩; exact hlag_star_le θ⟩
  have hdual_star_eq :
      finDimDualFn c y P_w Γ_w Γ_f Φ h lam0_star lam_star =
        finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h := by
    rw [hval_star, finDimDualFn]
    refine le_antisymm ?_ (le_csSup hbdd_star ⟨θ_star, hlag_star_eq⟩)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    exact hlag_star_le θ
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨finDimDualFn c y P_w Γ_w Γ_f Φ h lam0_star lam_star,
        lam0_star, lam_star, hlam0_star_nn, hlam_star_nn, hbdd_star, rfl⟩
    · rintro d ⟨lam0, lam, hlam0, hlam, hbdd, rfl⟩
      exact (hweak lam0 lam hlam0 hlam).trans
        (le_csSup hbdd ⟨θ_star, rfl⟩)
  · refine csInf_le ?_ ?_
    · refine ⟨finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h, ?_⟩
      rintro d ⟨lam0, lam, hlam0, hlam, hbdd, rfl⟩
      exact (hweak lam0 lam hlam0 hlam).trans (le_csSup hbdd ⟨θ_star, rfl⟩)
    · exact ⟨lam0_star, lam_star, hlam0_star_nn, hlam_star_nn, hbdd_star, hdual_star_eq.symm⟩

/-- For any strictly positive multipliers `λ₀ > 0` and `λ_j ≥ 0`, the Lagrangian is bounded
above on `ℝ^r`. -/
theorem bddAbove_range_finDimLagrangian_of_pos
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (hpsd : ∀ j, (P_w j).PosSemidef)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {lam : Fin n_con → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    BddAbove (Set.range fun θ : Fin r → ℝ ↦
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam) := by
  let q : Fin r → ℝ := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
  refine ⟨(q ⬝ᵥ q) / (4 * lam0) + lam0 * Γ_f ^ 2 + ∑ j : Fin n_con, lam j * (Γ_w j) ^ 2, ?_⟩
  rintro _ ⟨θ, rfl⟩
  have hlin : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) = q ⬝ᵥ θ := by
    simp only [q, dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hquad_le : q ⬝ᵥ θ - lam0 * (θ ⬝ᵥ θ) ≤ (q ⬝ᵥ q) / (4 * lam0) := by
    have hsq : 0 ≤ (q - (2 * lam0) • θ) ⬝ᵥ (q - (2 * lam0) • θ) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hexp : (q - (2 * lam0) • θ) ⬝ᵥ (q - (2 * lam0) • θ) =
        q ⬝ᵥ q - 4 * lam0 * (q ⬝ᵥ θ - lam0 * (θ ⬝ᵥ θ)) := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, dotProduct_comm θ q]
      ring
    rw [hexp] at hsq
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hnoise_nonneg : 0 ≤ ∑ j : Fin n_con, lam j *
      ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
        ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj : (0 : ℝ) ≤ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
        ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) := by
      simpa using (hpsd j).dotProduct_mulVec_nonneg
        (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))
    exact mul_nonneg (hlam j) hj
  simp only [finDimLagrangian, hlin]
  have hsum_split : ∑ j : Fin n_con, lam j *
      ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
        ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) - (Γ_w j) ^ 2) =
      (∑ j : Fin n_con, lam j *
        ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))))) -
      ∑ j : Fin n_con, lam j * (Γ_w j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_split]
  linarith

/-- **Strict-positivity dual reduction**
(`\label{eq:dual_optimal_geq}`,
`proof_main_theorem_short.tex:22–24`):
The infimum of the dual function over nonnegative multipliers equals its infimum over strictly
positive multipliers `λ₀ > 0, λ_j > 0`. -/
theorem sInf_dualFn_pos_eq_finDimWorstCaseBound
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ} (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (hnoise : BoundedNoiseAssump P_w Γ_w w)
    (hrkhs : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    sInf { d : ℝ | ∃ (lam0 : ℝ) (lam : Fin n_con → ℝ),
      0 < lam0 ∧ (∀ j, 0 < lam j) ∧
      d = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam } =
      finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h := by
  let S_pos := { d : ℝ | ∃ (lam0 : ℝ) (lam : Fin n_con → ℝ),
    0 < lam0 ∧ (∀ j, 0 < lam j) ∧
    d = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam }
  let S_all := { d : ℝ | ∃ (lam0 : ℝ) (lam : Fin n_con → ℝ),
    0 ≤ lam0 ∧ (∀ j, 0 ≤ lam j) ∧
    BddAbove (Set.range fun θ : Fin r → ℝ ↦
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam) ∧
    d = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam }
  have h1_bdd : BddAbove (Set.range fun θ : Fin r → ℝ ↦
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ 1 (fun _ ↦ 1)) :=
    bddAbove_range_finDimLagrangian_of_pos c y hnoise.2.1 Γ_w Γ_f Φ h
      zero_lt_one (fun _ ↦ zero_le_one)
  have hS_pos_ne : S_pos.Nonempty :=
    ⟨finDimDualFn c y P_w Γ_w Γ_f Φ h 1 (fun _ ↦ 1),
      1, (fun _ ↦ 1), zero_lt_one, (fun _ ↦ zero_lt_one), rfl⟩
  have hS_pos_sub : S_pos ⊆ S_all := by
    rintro d ⟨lam0, lam, hlam0, hlam, rfl⟩
    exact ⟨lam0, lam, hlam0.le, fun j ↦ (hlam j).le,
      bddAbove_range_finDimLagrangian_of_pos c y hnoise.2.1 Γ_w Γ_f Φ h
        hlam0 (fun j ↦ (hlam j).le), rfl⟩
  have hS_all_lb : ∀ d ∈ S_all, finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h ≤ d := by
    rintro d ⟨lam0, lam, hlam0, hlam, hbdd, rfl⟩
    obtain ⟨θ_tr, hθ_tr0, hθ_trj⟩ :=
      exists_strictly_feasible_finDim H x_test hnoise hrkhs hdata hPhi
    have hfeas_tr : θ_tr ∈ finDimFeasibleSet c y P_w Γ_w Γ_f Φ :=
      ⟨hθ_tr0.le, fun j ↦ (hθ_trj j).le⟩
    have hcomp := isCompact_finDimFeasibleSet c y P_w Γ_w Γ_f Φ
    have hcont_obj : Continuous (fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) := by
      fun_prop
    obtain ⟨θ_star, hθ_star_mem, hθ_star_max⟩ :=
      hcomp.exists_isMaxOn ⟨θ_tr, hfeas_tr⟩ hcont_obj.continuousOn
    have hval_star : finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h =
        h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) := by
      rw [finDimWorstCaseBound_def]
      refine le_antisymm ?_ (le_csSup (hcomp.image hcont_obj).bddAbove
        ⟨θ_star, hθ_star_mem, rfl⟩)
      refine csSup_le (Set.Nonempty.image _ ⟨θ_tr, hfeas_tr⟩) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact hθ_star_max hθ
    have hweak : finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h ≤
        finDimLagrangian c y P_w Γ_w Γ_f Φ h θ_star lam0 lam := by
      rw [hval_star]
      simp only [finDimLagrangian]
      have h0_le : lam0 * (θ_star ⬝ᵥ θ_star - Γ_f ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam0 (sub_nonpos.mpr hθ_star_mem.1)
      have hj_le : ∑ j : Fin n_con, lam j *
          ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_star)) ⬝ᵥ
            ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_star))) -
            (Γ_w j) ^ 2) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hlam j) (sub_nonpos.mpr (hθ_star_mem.2 j))
      linarith
    exact hweak.trans (le_csSup hbdd ⟨θ_star, rfl⟩)
  have hS_pos_bdd : BddBelow S_pos :=
    ⟨finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h, fun d hd ↦ hS_all_lb d (hS_pos_sub hd)⟩
  refine le_antisymm ?_ (le_csInf hS_pos_ne fun d hd ↦ hS_all_lb d (hS_pos_sub hd))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsd := strong_duality_finDim H h x_test hnoise hrkhs hdata hPhi
  have hS_all_ne : S_all.Nonempty := ⟨_, hS_pos_sub hS_pos_ne.some_mem⟩
  have hex_all : ∃ d ∈ S_all, d < finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h + ε / 2 := by
    by_cases hex_not : ∃ d ∈ S_all, d < finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h + ε / 2
    · exact hex_not
    · push Not at hex_not
      have hle : finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h + ε / 2 ≤ sInf S_all :=
        le_csInf hS_all_ne hex_not
      rw [← hsd] at hle
      linarith
  obtain ⟨d₀, ⟨lam0, lam, hlam0, hlam, hbdd0, rfl⟩, hd₀_lt⟩ := hex_all
  let d₁ : ℝ := finDimDualFn c y P_w Γ_w Γ_f Φ h 1 (fun _ ↦ 1)
  let M : ℝ := |d₁ - finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam| + 1
  have hM_pos : (0 : ℝ) < M := by
    dsimp only [M]
    positivity
  let t : ℝ := min (1 / 2) ((ε / 2) / M)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hM_pos)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  let lam0' : ℝ := (1 - t) * lam0 + t * 1
  let lam' : Fin n_con → ℝ := fun j ↦ (1 - t) * lam j + t * 1
  have hlam0' : (0 : ℝ) < lam0' :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht1_pos.le hlam0) (mul_pos ht_pos zero_lt_one)
  have hlam' : ∀ j, (0 : ℝ) < lam' j := fun j ↦
    add_pos_of_nonneg_of_pos (mul_nonneg ht1_pos.le (hlam j)) (mul_pos ht_pos zero_lt_one)
  have hlag_conv : ∀ θ : Fin r → ℝ,
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0' lam' =
        (1 - t) * finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam +
          t * finDimLagrangian c y P_w Γ_w Γ_f Φ h θ 1 (fun _ ↦ 1) := by
    intro θ
    dsimp only [finDimLagrangian, lam0', lam']
    have hsum : ∑ j : Fin n_con, ((1 - t) * lam j + t * 1) *
        ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) - (Γ_w j) ^ 2) =
        (1 - t) * ∑ j : Fin n_con, lam j *
          ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
            ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) - (Γ_w j) ^ 2) +
        t * ∑ j : Fin n_con, 1 *
          ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
            ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) - (Γ_w j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  have hd'_le : finDimDualFn c y P_w Γ_w Γ_f Φ h lam0' lam' ≤
      (1 - t) * finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam + t * d₁ := by
    rw [finDimDualFn]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    dsimp only
    rw [hlag_conv]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup hbdd0 ⟨θ, rfl⟩) ht1_pos.le)
      (mul_le_mul_of_nonneg_left (le_csSup h1_bdd ⟨θ, rfl⟩) ht_pos.le)
  have htM : t * (d₁ - finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam) ≤ ε / 2 := by
    calc t * (d₁ - finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam)
        ≤ t * M := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) ht_pos.le
      _ ≤ ((ε / 2) / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have hcombine : (1 - t) * finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam + t * d₁ =
      finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam +
        t * (d₁ - finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam) := by ring
  refine (csInf_le hS_pos_bdd ⟨lam0', lam', hlam0', hlam', rfl⟩).trans ?_
  linarith

end StrongDuality

end Papers.arxiv_2603_16481


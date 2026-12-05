module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Lin, Laura P. Schaposnik, "TAPS:
   Target-Aware Permanent Sampling for Graph Diffusion", arXiv:2609.37247,
   https://arxiv.org/abs/2609.37247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37247.TargetRecovery
public import Papers.arxiv_2609_37247.StableRisk
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Marginal-Gain Factorization, Greedy TAPS Selection, and Conditional Redundancy

This module formalizes schedule-nesting monotonicity (Proposition 2.5), the regularized
information matrix `C_S` and its Woodbury rank-`|𝒯|` inverse update, the marginal-gain
factorization `r_β(S; g)^2 - r_β(S ∪ {v}; g)^2 = A_v(S) η_v(S)` with `0 ≤ η_v(S) ≤ 1`
(Proposition 2.6), greedy TAPS selection and its equivalence to minimizing `r_β(S ∪ {v})` and
maximizing `A_v(S) η_v(S)`, the raw-response ablation, D-optimal and ridge-leverage criteria,
conditional redundancy diagnostics (`d_v(S)`, `s_v(S)`, `Δ_v(S)`, `κ_{uv}(S)`), target-balanced
deployment mass `π_v`, prospective excess-risk reduction, and an intended-domain joint
non-vacuity theorem on a connected weighted path network.

## Source correspondence

- Section 2.3 (`\label{prop:time-monotonicity}` of `arXiv:2609.37247`):
  `normTargetRiskSet`, `fullStateRiskSet`, `targetSpanError_antitone_schedule`,
  `normTargetRiskSet_antitone_schedule`, `fullStateRiskSet_antitone_schedule`.
- Section 2.4 (`\eqref{cs}`, `\eqref{taps}`, `\eqref{dopt}`, `\eqref{lev}`):
  `infoMatrix`, `tapsStepObjective`, `tapsGreedyStep`, `tapsGreedySeq`, `dOptimalObjective`,
  `ridgeLeverage`.
- Section 2.5 (`\eqref{hs}`, `\eqref{qv}`, `\eqref{Gv}`,
  `\eqref{factor}`, `\eqref{av}`, `\eqref{eta}`, `\eqref{vraw}`):
  `unresolvedTargetDir`, `blockTargetResponse`, `blockProjectedCov`, `rawTargetResponse`,
  `finiteUpdateCorrection`, `marginal_gain_factorization`, `finiteUpdateCorrection_nonneg`,
  `finiteUpdateCorrection_le_one`, `rawResponseGreedyStep`, `rawResponseGreedySeq`.
- Sections 3.2, 3.3, and 4.6 (`\eqref{betacal}`, `\eqref{dv}`, `\eqref{sv}`, `\eqref{delta}`,
  `\eqref{kappa}`, `\eqref{mass}`):
  `defaultRegParam`, `woodburyCorrection`, `unresolvedTargetDir_sub_insert`,
  `correctionSignature`, `marginalGain`, `pairwiseInteraction`, `deploymentMass`,
  `deploymentMass_nonneg`, `sum_deploymentMass_eq_one`, `prospectiveExcessReduction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2609_37247

open ElectricalNetwork

private lemma norm_toLp_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ) (w : ι → ℝ) : v ⬝ᵥ Aᵀ.mulVec w = w ⬝ᵥ A.mulVec v := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]

private lemma mulVec_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) : A.mulVec x ⬝ᵥ A.mulVec x = x ⬝ᵥ (Aᵀ * A).mulVec x := by
  rw [← Matrix.mulVec_mulVec, ← dotProduct_transpose_mulVec]

/-! ### 1. Proposition 2.5: Schedule-Nesting Monotonicity -/

section ScheduleMonotonicity

/-- Normalized target risk `r_β(S; g)` for observation schedule `𝒯` and sensor set `S`. -/
noncomputable def normTargetRiskSet {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (β : ℝ) (g : Fin K → ℝ) : ℝ :=
  normTargetRisk (obsMatrix U_K lam 𝒯 S) β g

theorem normTargetRiskSet_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (β : ℝ) (g : Fin K → ℝ) :
    normTargetRiskSet U_K lam 𝒯 S β g = normTargetRisk (obsMatrix U_K lam 𝒯 S) β g := rfl

/-- Worst-direction full-state risk `r_{full,β}(S)` for schedule `𝒯` and sensor set `S`. -/
noncomputable def fullStateRiskSet {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (β : ℝ) : ℝ :=
  fullStateRisk (obsMatrix U_K lam 𝒯 S) β

theorem fullStateRiskSet_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (β : ℝ) :
    fullStateRiskSet U_K lam 𝒯 S β = fullStateRisk (obsMatrix U_K lam 𝒯 S) β := rfl

private lemma obsMatrix_transpose_mul_self_scheduleSplit {V : Type*} {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) {𝒯 𝒯' : Finset ℝ} (h𝒯 : 𝒯 ⊆ 𝒯')
    (S : Finset V) :
    (obsMatrix U_K lam 𝒯' S)ᵀ * obsMatrix U_K lam 𝒯' S =
      (Matrix.fromRows (obsMatrix U_K lam 𝒯 S) (obsMatrix U_K lam (𝒯' \ 𝒯) S))ᵀ *
        Matrix.fromRows (obsMatrix U_K lam 𝒯 S) (obsMatrix U_K lam (𝒯' \ 𝒯) S) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    ← Finset.sum_add_distrib, obsMatrix_apply, obsBlock_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-t * lam i) * U_K v.1 i * (Real.exp (-t * lam j) * U_K v.1 j)
  change ∑ t : 𝒯', f t.1 = (∑ t : 𝒯, f t.1) + ∑ t : ↥(𝒯' \ 𝒯), f t.1
  rw [Finset.sum_coe_sort 𝒯' f, Finset.sum_coe_sort 𝒯 f, Finset.sum_coe_sort (𝒯' \ 𝒯) f,
    ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h𝒯]

/-- **Proposition 2.5 (target-span error monotonicity)**:
adding repeated observation times (`𝒯 ⊆ 𝒯'`) cannot increase `targetSpanError`. -/
theorem targetSpanError_antitone_schedule {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) {𝒯 𝒯' : Finset ℝ} (h𝒯 : 𝒯 ⊆ 𝒯') (S : Finset V) (g : Fin K → ℝ) :
    targetSpanError U_K lam 𝒯' S g ≤ targetSpanError U_K lam 𝒯 S g := by
  classical
  rw [targetSpanError_def, targetSpanError_def]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hbdd : BddBelow
      (Set.range fun w' : S × 𝒯' → ℝ ↦
        ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯' S)ᵀ.mulVec w' - g)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  refine le_ciInf fun w ↦ ?_
  let w' : S × 𝒯' → ℝ := fun p ↦ if ht : p.2.1 ∈ 𝒯 then w ⟨p.1, ⟨p.2.1, ht⟩⟩ else 0
  have hmul : (obsMatrix U_K lam 𝒯' S)ᵀ.mulVec w' = (obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w := by
    funext ℓ
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_prod_type,
      obsMatrix_apply, obsBlock_apply, w']
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let f : ℝ → ℝ := fun t ↦
      Real.exp (-t * lam ℓ) * U_K v.1 ℓ * if ht : t ∈ 𝒯 then w ⟨v, ⟨t, ht⟩⟩ else 0
    change ∑ t : 𝒯', f t.1 = ∑ t : 𝒯, Real.exp (-t.1 * lam ℓ) * U_K v.1 ℓ * w ⟨v, t⟩
    rw [Finset.sum_coe_sort 𝒯' f, ← Finset.sum_subset h𝒯 (fun t _ ht ↦ by simp [f, ht]),
      ← Finset.sum_coe_sort 𝒯 f]
    refine Finset.sum_congr rfl fun t _ ↦ by simp [f, t.2]
  calc (⨅ u : S × 𝒯' → ℝ, ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯' S)ᵀ.mulVec u - g)‖)
      ≤ ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯' S)ᵀ.mulVec w' - g)‖ := ciInf_le hbdd w'
    _ = ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖ := by rw [hmul]

/-- **Proposition 2.5 (regularized target risk monotonicity)**:
for `β > 0` and `𝒯 ⊆ 𝒯'`, `r_{β,𝒯'}(S; g) ≤ r_{β,𝒯}(S; g)`. -/
theorem normTargetRiskSet_antitone_schedule {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) {𝒯 𝒯' : Finset ℝ} (h𝒯 : 𝒯 ⊆ 𝒯') (S : Finset V) {β : ℝ} (hβ : 0 < β)
    (g : Fin K → ℝ) :
    normTargetRiskSet U_K lam 𝒯' S β g ≤ normTargetRiskSet U_K lam 𝒯 S β g := by
  classical
  let B' := Matrix.fromRows (obsMatrix U_K lam 𝒯 S) (obsMatrix U_K lam (𝒯' \ 𝒯) S)
  have hrisk_eq : normTargetRisk (obsMatrix U_K lam 𝒯' S) β g = normTargetRisk B' β g := by
    rw [normTargetRisk_def, normTargetRisk_def, regTargetRiskVal_eq _ hβ g,
      regTargetRiskVal_eq _ hβ g, obsMatrix_transpose_mul_self_scheduleSplit U_K lam h𝒯 S]
  rw [normTargetRiskSet_def, normTargetRiskSet_def, hrisk_eq]
  exact normTargetRisk_fromRows_le _ _ hβ g

private lemma minSingularValue_le_of_norm_sq_eq {m p : Type*} [Fintype m] [Fintype p] {K : ℕ}
    (A₁ : Matrix m (Fin K) ℝ) (A₂ : Matrix p (Fin K) ℝ)
    (hnorm : ∀ x : Fin K → ℝ,
      ‖WithLp.toLp 2 (A₁.mulVec x)‖ ^ 2 = ‖WithLp.toLp 2 (A₂.mulVec x)‖ ^ 2) :
    minSingularValue A₁ ≤ minSingularValue A₂ := by
  by_cases hK : 0 < K
  · let S₂ := LinearMap.adjoint A₂.toEuclideanLin ∘ₗ A₂.toEuclideanLin
    have hidx : K - 1 < K := Nat.sub_lt hK zero_lt_one
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
    have heig : Module.End.HasEigenvalue S₂ (minSingularValue A₂ ^ 2) := by
      rw [minSingularValue_def, ite_eq_left_iff.mpr fun h ↦ absurd hK h]
      exact A₂.toEuclideanLin.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := K - 1)
        (by rw [hn]; exact hidx)
    obtain ⟨u, hu_mem, hu0⟩ := heig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hu_mem
    let x : Fin K → ℝ := u.ofLp
    have hT₂ : ‖WithLp.toLp 2 (A₂.mulVec x)‖ ^ 2 =
        minSingularValue A₂ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
      have h1 : ‖A₂.toEuclideanLin u‖ ^ 2 = ⟪S₂ u, u⟫_ℝ := by
        dsimp only [S₂, LinearMap.comp_apply]
        rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [show ‖WithLp.toLp 2 (A₂.mulVec x)‖ = ‖A₂.toEuclideanLin u‖ from rfl, h1, hu_mem,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hlow := minSingularValue_sq_mul_norm_sq_le A₁ x
    rw [hnorm x, hT₂] at hlow
    have hx_pos : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hsq : minSingularValue A₁ ^ 2 ≤ minSingularValue A₂ ^ 2 := by nlinarith
    nlinarith [minSingularValue_nonneg A₁, minSingularValue_nonneg A₂]
  · simp [minSingularValue_def, hK]

/-- **Proposition 2.5 (full-state risk monotonicity)**:
for `β > 0` and `𝒯 ⊆ 𝒯'`, `r_{full,β,𝒯'}(S) ≤ r_{full,β,𝒯}(S)`. -/
theorem fullStateRiskSet_antitone_schedule {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) {𝒯 𝒯' : Finset ℝ} (h𝒯 : 𝒯 ⊆ 𝒯') (S : Finset V) {β : ℝ} (hβ : 0 < β) :
    fullStateRiskSet U_K lam 𝒯' S β ≤ fullStateRiskSet U_K lam 𝒯 S β := by
  classical
  let B := obsMatrix U_K lam 𝒯' S
  let B' := Matrix.fromRows (obsMatrix U_K lam 𝒯 S) (obsMatrix U_K lam (𝒯' \ 𝒯) S)
  have hnorm : ∀ x : Fin K → ℝ,
      ‖WithLp.toLp 2 (B.mulVec x)‖ ^ 2 = ‖WithLp.toLp 2 (B'.mulVec x)‖ ^ 2 := fun x ↦ by
    rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, mulVec_dotProduct_mulVec,
      mulVec_dotProduct_mulVec, obsMatrix_transpose_mul_self_scheduleSplit U_K lam h𝒯 S]
  have hsv_eq : minSingularValue B = minSingularValue B' :=
    le_antisymm (minSingularValue_le_of_norm_sq_eq B B' hnorm)
      (minSingularValue_le_of_norm_sq_eq B' B fun x ↦ (hnorm x).symm)
  rw [fullStateRiskSet_def, fullStateRiskSet_def, fullStateRisk_def, fullStateRisk_def, hsv_eq,
    ← fullStateRisk_def, ← fullStateRisk_def]
  exact fullStateRisk_fromRows_le _ _ hβ

end ScheduleMonotonicity

/-! ### 2. Regularized Information Matrix and Proposition 2.6 -/

section MarginalGain

/-- Regularized information matrix `C_S = β I + ∑_{v ∈ S} R_vᵀ R_v` (`\eqref{cs}`). -/
noncomputable def infoMatrix {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) : Matrix (Fin K) (Fin K) ℝ :=
  β • 1 + ∑ v ∈ S, (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v

theorem infoMatrix_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) :
    infoMatrix U_K lam 𝒯 β S =
      β • 1 + ∑ v ∈ S, (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v := rfl

/-- Equivalence `C_S = B_Sᵀ B_S + β I` between `infoMatrix` and stacked Gram matrix. -/
theorem infoMatrix_eq_transpose_obsMatrix_mul_self_add {V : Type*} {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) :
    infoMatrix U_K lam 𝒯 β S =
      (obsMatrix U_K lam 𝒯 S)ᵀ * obsMatrix U_K lam 𝒯 S + β • 1 := by
  rw [infoMatrix_def, transpose_obsMatrix_mul_self, add_comm]

/-- For `β > 0`, the regularized information matrix `C_S` is positive definite. -/
theorem posDef_infoMatrix {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β) (S : Finset V) :
    (infoMatrix U_K lam 𝒯 β S).PosDef := by
  rw [infoMatrix_eq_transpose_obsMatrix_mul_self_add]; exact posDef_transpose_mul_add_smul_one _ hβ

/-- Rank-`|𝒯|` additive update `C_{S ∪ {v}} = C_S + R_vᵀ R_v` when `v ∉ S`. -/
theorem infoMatrix_insert {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) {S : Finset V} {v : V} (hv : v ∉ S) :
    infoMatrix U_K lam 𝒯 β (insert v S) =
      infoMatrix U_K lam 𝒯 β S + (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v := by
  rw [infoMatrix_def, infoMatrix_def, Finset.sum_insert hv]; abel

/-- Woodbury inverse update for `C_{S ∪ {v}} = C_S + R_vᵀ R_v` when `β > 0` and `v ∉ S`. -/
theorem woodbury_infoMatrix_inv {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β) {S : Finset V} {v : V} (hv : v ∉ S) :
    (infoMatrix U_K lam 𝒯 β (insert v S))⁻¹ =
      (infoMatrix U_K lam 𝒯 β S)⁻¹ -
        (infoMatrix U_K lam 𝒯 β S)⁻¹ * (obsBlock U_K lam 𝒯 v)ᵀ *
          (1 + obsBlock U_K lam 𝒯 v * (infoMatrix U_K lam 𝒯 β S)⁻¹ *
            (obsBlock U_K lam 𝒯 v)ᵀ)⁻¹ *
          obsBlock U_K lam 𝒯 v * (infoMatrix U_K lam 𝒯 β S)⁻¹ := by
  rw [infoMatrix_insert U_K lam 𝒯 β hv]
  have hC : IsUnit (infoMatrix U_K lam 𝒯 β S) := (posDef_infoMatrix U_K lam 𝒯 hβ S).isUnit
  have hCap : IsUnit ((1 : Matrix 𝒯 𝒯 ℝ) +
      obsBlock U_K lam 𝒯 v * (infoMatrix U_K lam 𝒯 β S)⁻¹ * (obsBlock U_K lam 𝒯 v)ᵀ) := by
    have hpd := (posDef_infoMatrix U_K lam 𝒯 hβ S).capacitance_smul_one_add_smul_posDef
      zero_lt_one zero_le_one (obsBlock U_K lam 𝒯 v)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hpd.isUnit
  exact Matrix.woodbury_inv_add_mul hC hCap

/-- Unresolved target direction `h_S = C_S⁻¹ g` (`\eqref{hs}`). -/
noncomputable def unresolvedTargetDir {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) : Fin K → ℝ :=
  (infoMatrix U_K lam 𝒯 β S)⁻¹.mulVec g

theorem unresolvedTargetDir_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) :
    unresolvedTargetDir U_K lam 𝒯 β S g = (infoMatrix U_K lam 𝒯 β S)⁻¹.mulVec g := rfl

/-- Candidate block response `q_v(S) = R_v h_S` to `h_S` (`\eqref{qv}`). -/
noncomputable def blockTargetResponse {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) : 𝒯 → ℝ :=
  (obsBlock U_K lam 𝒯 v).mulVec (unresolvedTargetDir U_K lam 𝒯 β S g)

theorem blockTargetResponse_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) :
    blockTargetResponse U_K lam 𝒯 β S g v =
      (obsBlock U_K lam 𝒯 v).mulVec (unresolvedTargetDir U_K lam 𝒯 β S g) := rfl

/-- Block projected covariance `G_v(S) = R_v C_S⁻¹ R_vᵀ` (`\eqref{Gv}`). -/
noncomputable def blockProjectedCov {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (v : V) : Matrix 𝒯 𝒯 ℝ :=
  obsBlock U_K lam 𝒯 v * (infoMatrix U_K lam 𝒯 β S)⁻¹ * (obsBlock U_K lam 𝒯 v)ᵀ

theorem blockProjectedCov_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (v : V) :
    blockProjectedCov U_K lam 𝒯 β S v =
      obsBlock U_K lam 𝒯 v * (infoMatrix U_K lam 𝒯 β S)⁻¹ * (obsBlock U_K lam 𝒯 v)ᵀ := rfl

/-- Raw target response `A_v(S) = β ‖q_v(S)‖_2^2 / ‖g‖_2^2` (`\eqref{av}`). -/
noncomputable def rawTargetResponse {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) : ℝ :=
  β * ‖WithLp.toLp 2 (blockTargetResponse U_K lam 𝒯 β S g v)‖ ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2

theorem rawTargetResponse_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) :
    rawTargetResponse U_K lam 𝒯 β S g v =
      β * ‖WithLp.toLp 2 (blockTargetResponse U_K lam 𝒯 β S g v)‖ ^ 2 /
        ‖WithLp.toLp 2 g‖ ^ 2 := rfl

/-- Finite-update correction factor
`η_v(S) = q_v(S)ᵀ (I + G_v(S))⁻¹ q_v(S) / ‖q_v(S)‖_2^2` when `q_v(S) ≠ 0`, and `0` otherwise
(`\eqref{eta}`). -/
noncomputable def finiteUpdateCorrection {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) : ℝ :=
  let q := blockTargetResponse U_K lam 𝒯 β S g v
  @ite ℝ (q = 0) (Classical.propDecidable _) 0
    ((q ⬝ᵥ (1 + blockProjectedCov U_K lam 𝒯 β S v)⁻¹.mulVec q) / ‖WithLp.toLp 2 q‖ ^ 2)

theorem finiteUpdateCorrection_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) :
    finiteUpdateCorrection U_K lam 𝒯 β S g v =
      let q := blockTargetResponse U_K lam 𝒯 β S g v
      @ite ℝ (q = 0) (Classical.propDecidable _) 0
        ((q ⬝ᵥ (1 + blockProjectedCov U_K lam 𝒯 β S v)⁻¹.mulVec q) /
          ‖WithLp.toLp 2 q‖ ^ 2) := rfl

/-- **Proposition 2.6 (`\label{prop:marginal}`, `\eqref{factor}`)**: for `β > 0`, `g ≠ 0`, and
`v ∉ S`, adding sensor location `v` reduces the squared normalized target risk by
`r_β(S; g)^2 - r_β(S ∪ {v}; g)^2 = A_v(S) η_v(S)`. -/
theorem marginal_gain_factorization {V : Type*} [DecidableEq V] {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Fin K → ℝ} (_hg : g ≠ 0) {S : Finset V} {v : V} (hv : v ∉ S) :
    normTargetRiskSet U_K lam 𝒯 S β g ^ 2 - normTargetRiskSet U_K lam 𝒯 (insert v S) β g ^ 2 =
      rawTargetResponse U_K lam 𝒯 β S g v * finiteUpdateCorrection U_K lam 𝒯 β S g v := by
  classical
  have hJ_nonneg : ∀ S₀ : Finset V, 0 ≤ regTargetRiskVal (obsMatrix U_K lam 𝒯 S₀) β g :=
    fun S₀ ↦ Real.iInf_nonneg fun _ ↦ by rw [regTargetObj_def]; positivity
  have hsq : ∀ S₀ : Finset V,
      normTargetRiskSet U_K lam 𝒯 S₀ β g ^ 2 =
        β * (g ⬝ᵥ (infoMatrix U_K lam 𝒯 β S₀)⁻¹.mulVec g) / ‖WithLp.toLp 2 g‖ ^ 2 := fun S₀ ↦ by
    rw [normTargetRiskSet_def, normTargetRisk_def,
      Real.sq_sqrt (div_nonneg (hJ_nonneg S₀) (sq_nonneg _)), regTargetRiskVal_eq _ hβ g,
      infoMatrix_eq_transpose_obsMatrix_mul_self_add]
  rw [hsq S, hsq (insert v S), woodbury_infoMatrix_inv U_K lam 𝒯 hβ hv, Matrix.sub_mulVec,
    dotProduct_sub]
  let C := infoMatrix U_K lam 𝒯 β S
  let R := obsBlock U_K lam 𝒯 v
  let G := blockProjectedCov U_K lam 𝒯 β S v
  let q := blockTargetResponse U_K lam 𝒯 β S g v
  have hCinv_symm : (C⁻¹)ᵀ = C⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_infoMatrix U_K lam 𝒯 hβ S).inv.isHermitian.eq
  have hquad :
      g ⬝ᵥ (C⁻¹ * Rᵀ * (1 + G)⁻¹ * R * C⁻¹).mulVec g = q ⬝ᵥ (1 + G)⁻¹.mulVec q := by
    have h1 : (C⁻¹ * Rᵀ)ᵀ.mulVec g = q := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hCinv_symm, ← Matrix.mulVec_mulVec]; rfl
    have h2 : ((1 + G)⁻¹ * (R * C⁻¹)).mulVec g = (1 + G)⁻¹.mulVec q := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
    calc g ⬝ᵥ (C⁻¹ * Rᵀ * (1 + G)⁻¹ * R * C⁻¹).mulVec g
        = g ⬝ᵥ (C⁻¹ * Rᵀ).mulVec (((1 + G)⁻¹ * (R * C⁻¹)).mulVec g) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ((1 + G)⁻¹ * (R * C⁻¹)).mulVec g ⬝ᵥ (C⁻¹ * Rᵀ)ᵀ.mulVec g :=
          (dotProduct_transpose_mulVec (C⁻¹ * Rᵀ) _ g).symm
      _ = q ⬝ᵥ (1 + G)⁻¹.mulVec q := by rw [h1, h2, dotProduct_comm]
  rw [rawTargetResponse_def, finiteUpdateCorrection_def]; dsimp only
  change β * (g ⬝ᵥ C⁻¹.mulVec g) / ‖WithLp.toLp 2 g‖ ^ 2 -
      β * (g ⬝ᵥ C⁻¹.mulVec g - g ⬝ᵥ (C⁻¹ * Rᵀ * (1 + G)⁻¹ * R * C⁻¹).mulVec g) /
        ‖WithLp.toLp 2 g‖ ^ 2 =
    (β * ‖WithLp.toLp 2 q‖ ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2) *
      @ite ℝ (q = 0) (Classical.propDecidable _) 0
        ((q ⬝ᵥ (1 + G)⁻¹.mulVec q) / ‖WithLp.toLp 2 q‖ ^ 2)
  rw [hquad]
  by_cases hq0 : q = 0
  · simp [hq0]
  · simp only [hq0, ↓reduceIte]
    have hq_pos : 0 < ‖WithLp.toLp 2 q‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hq0 ?_
      funext t; exact congrFun (congrArg WithLp.ofLp h0) t
    field_simp [hq_pos.ne']
    rw [sub_sub_cancel]

/-- The finite-update correction factor `η_v(S)` is nonnegative. -/
theorem finiteUpdateCorrection_nonneg {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β) (S : Finset V) (g : Fin K → ℝ)
    (v : V) : 0 ≤ finiteUpdateCorrection U_K lam 𝒯 β S g v := by
  classical
  rw [finiteUpdateCorrection_def]; dsimp only
  split_ifs with hq
  · exact le_rfl
  · have hpd := (posDef_infoMatrix U_K lam 𝒯 hβ S).capacitance_smul_one_add_smul_posDef
      zero_lt_one zero_le_one (obsBlock U_K lam 𝒯 v)
    have hpd' : (1 + blockProjectedCov U_K lam 𝒯 β S v).PosDef := by
      simpa [blockProjectedCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using hpd
    have hquad : 0 ≤ blockTargetResponse U_K lam 𝒯 β S g v ⬝ᵥ
        (1 + blockProjectedCov U_K lam 𝒯 β S v)⁻¹.mulVec
          (blockTargetResponse U_K lam 𝒯 β S g v) := by
      simpa using hpd'.inv.posSemidef.dotProduct_mulVec_nonneg _
    exact div_nonneg hquad (sq_nonneg _)

/-- For `β > 0`, the finite-update correction factor satisfies `η_v(S) ≤ 1`. -/
theorem finiteUpdateCorrection_le_one {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β) (S : Finset V) (g : Fin K → ℝ)
    (v : V) : finiteUpdateCorrection U_K lam 𝒯 β S g v ≤ 1 := by
  classical
  rw [finiteUpdateCorrection_def]; dsimp only
  split_ifs with hq
  · exact zero_le_one
  · let q := blockTargetResponse U_K lam 𝒯 β S g v
    let G := blockProjectedCov U_K lam 𝒯 β S v
    have hC_pos : (infoMatrix U_K lam 𝒯 β S).PosDef := posDef_infoMatrix U_K lam 𝒯 hβ S
    have hG_psd : G.PosSemidef := by
      dsimp only [G]; rw [blockProjectedCov_def]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC_pos.inv.posSemidef.mul_mul_conjTranspose_same (obsBlock U_K lam 𝒯 v)
    have hCap_pos : (1 + G).PosDef := by
      have hpd := hC_pos.capacitance_smul_one_add_smul_posDef zero_lt_one zero_le_one
        (obsBlock U_K lam 𝒯 v)
      simpa [G, blockProjectedCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using hpd
    let _ : Invertible (1 + G) := hCap_pos.isUnit.invertible
    let z : 𝒯 → ℝ := (1 + G)⁻¹.mulVec q
    have hq_eq : q = z + G.mulVec z := by
      have h1 : (1 + G).mulVec z = q := by
        dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      rw [← h1, Matrix.add_mulVec, Matrix.one_mulVec]
    have hquad_le : q ⬝ᵥ z ≤ ‖WithLp.toLp 2 q‖ ^ 2 := by
      rw [norm_toLp_sq_eq_dotProduct]
      have hdiff : q ⬝ᵥ q - q ⬝ᵥ z = z ⬝ᵥ G.mulVec z + G.mulVec z ⬝ᵥ G.mulVec z := by
        calc q ⬝ᵥ q - q ⬝ᵥ z
            = (z + G.mulVec z) ⬝ᵥ (z + G.mulVec z) - (z + G.mulVec z) ⬝ᵥ z := by rw [hq_eq]
          _ = z ⬝ᵥ G.mulVec z + G.mulVec z ⬝ᵥ G.mulVec z := by
              rw [add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct]; ring
      have h1 : 0 ≤ z ⬝ᵥ G.mulVec z := by simpa using hG_psd.dotProduct_mulVec_nonneg z
      have h2 : 0 ≤ G.mulVec z ⬝ᵥ G.mulVec z := by
        rw [← norm_toLp_sq_eq_dotProduct]; exact sq_nonneg _
      linarith
    exact div_le_one_of_le₀ hquad_le (sq_nonneg _)

end MarginalGain

/-! ### 3. Greedy TAPS, Raw-Response Ablation, D-Optimal, and Ridge Leverage -/

section GreedySelection

/-- One-step regularized target risk objective `β gᵀ (C_S + R_vᵀ R_v)⁻¹ g` (`\eqref{taps}`). -/
noncomputable def tapsStepObjective {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (S : Finset V) (v : V) : ℝ :=
  β * (g ⬝ᵥ (infoMatrix U_K lam 𝒯 β S + (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v)⁻¹.mulVec g)

theorem tapsStepObjective_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (S : Finset V) (v : V) :
    tapsStepObjective U_K lam 𝒯 β g S v =
      β * (g ⬝ᵥ (infoMatrix U_K lam 𝒯 β S +
        (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v)⁻¹.mulVec g) := rfl

/-- Equivalence between `tapsStepObjective` and `‖g‖_2^2 r_β(S ∪ {v}; g)^2`. -/
theorem tapsStepObjective_eq_risk_sq_mul {V : Type*} [DecidableEq V] {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β)
    (g : Fin K → ℝ) {S : Finset V} {v : V} (hv : v ∉ S) :
    tapsStepObjective U_K lam 𝒯 β g S v =
      ‖WithLp.toLp 2 g‖ ^ 2 * normTargetRiskSet U_K lam 𝒯 (insert v S) β g ^ 2 := by
  have hJ_nonneg : 0 ≤ regTargetRiskVal (obsMatrix U_K lam 𝒯 (insert v S)) β g :=
    Real.iInf_nonneg fun _ ↦ by rw [regTargetObj_def]; positivity
  rw [tapsStepObjective_def, ← infoMatrix_insert U_K lam 𝒯 β hv, normTargetRiskSet_def,
    normTargetRisk_def, Real.sq_sqrt (div_nonneg hJ_nonneg (sq_nonneg _)),
    regTargetRiskVal_eq _ hβ g, infoMatrix_eq_transpose_obsMatrix_mul_self_add]
  by_cases hg : g = 0
  · subst hg; simp
  · have hg_pos : 0 < ‖WithLp.toLp 2 g‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hg ?_
      funext ℓ; exact congrFun (congrArg WithLp.ofLp h0) ℓ
    field_simp [hg_pos.ne']

/-- Equivalence between minimizing `tapsStepObjective` and maximizing `A_v(S) η_v(S)`. -/
theorem tapsStepObjective_eq_sub_marginal_gain {V : Type*} {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Fin K → ℝ} (hg : g ≠ 0) {S : Finset V} {v : V} (hv : v ∉ S) :
    tapsStepObjective U_K lam 𝒯 β g S v =
      ‖WithLp.toLp 2 g‖ ^ 2 *
        (normTargetRiskSet U_K lam 𝒯 S β g ^ 2 -
          rawTargetResponse U_K lam 𝒯 β S g v * finiteUpdateCorrection U_K lam 𝒯 β S g v) := by
  classical
  rw [tapsStepObjective_eq_risk_sq_mul U_K lam 𝒯 hβ g hv,
    ← marginal_gain_factorization U_K lam 𝒯 hβ hg hv]; ring

/-- First-encountered minimizer of `f` over `l \ S` (Section 2.4 tie-breaking). -/
noncomputable def argMinCandidate {V : Type*} [DecidableEq V] (f : V → ℝ) (S : Finset V) :
    List V → Option V
  | [] => none
  | v :: vs =>
    if v ∈ S then argMinCandidate f S vs
    else match argMinCandidate f S vs with
      | none => some v
      | some w => if f v ≤ f w then some v else some w

private lemma argMinCandidate_eq_none_iff {V : Type*} [DecidableEq V] (f : V → ℝ) (S : Finset V) :
    ∀ l : List V, argMinCandidate f S l = none ↔ ∀ w ∈ l, w ∈ S
  | [] => by simp [argMinCandidate]
  | v :: vs => by
    simp only [argMinCandidate, List.mem_cons, forall_eq_or_imp]
    split_ifs with hv
    · rw [argMinCandidate_eq_none_iff f S vs]; simp [hv]
    · constructor
      · intro h; cases hrec : argMinCandidate f S vs with
        | none => rw [hrec] at h; simp at h
        | some w => rw [hrec] at h; dsimp only at h; split_ifs at h
      · rintro ⟨hv', _⟩; exact absurd hv' hv

private lemma argMinCandidate_spec {V : Type*} [DecidableEq V] (f : V → ℝ) (S : Finset V) :
    ∀ (l : List V) {u : V}, argMinCandidate f S l = some u →
      u ∈ l ∧ u ∉ S ∧ ∀ w ∈ l, w ∉ S → f u ≤ f w
  | [], _, h => by simp [argMinCandidate] at h
  | v :: vs, u, h => by
    simp only [argMinCandidate] at h
    split_ifs at h with hv
    · obtain ⟨hu_mem, hu_not, hmin⟩ := argMinCandidate_spec f S vs h
      refine ⟨List.mem_cons_of_mem _ hu_mem, hu_not, fun w hw hwS ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd hwS (not_not.mpr hv)
      · exact hmin w hw' hwS
    · cases hrec : argMinCandidate f S vs with
      | none =>
        rw [hrec] at h; injection h with hvu; subst hvu
        have hnone := (argMinCandidate_eq_none_iff f S vs).mp hrec
        refine ⟨List.mem_cons_self .., hv, fun w hw hwS ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact le_rfl
        · exact absurd (hnone w hw') hwS
      | some w₀ =>
        rw [hrec] at h; dsimp only at h
        obtain ⟨hw₀_mem, hw₀_not, hmin⟩ := argMinCandidate_spec f S vs hrec
        split_ifs at h with hle
        · injection h with hvu; subst hvu
          refine ⟨List.mem_cons_self .., hv, fun w hw hwS ↦ ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact le_rfl
          · exact hle.trans (hmin w hw' hwS)
        · injection h with hwu; subst hwu
          refine ⟨List.mem_cons_of_mem _ hw₀_mem, hw₀_not, fun w hw hwS ↦ ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact le_of_not_ge hle
          · exact hmin w hw' hwS

/-- One greedy TAPS selection step over `candidates : List V` (`\eqref{taps}`). -/
noncomputable def tapsGreedyStep {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (candidates : List V)
    (S : Finset V) : Option V :=
  argMinCandidate (tapsStepObjective U_K lam 𝒯 β g S) S candidates

theorem tapsGreedyStep_def {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (candidates : List V)
    (S : Finset V) :
    tapsGreedyStep U_K lam 𝒯 β g candidates S =
      argMinCandidate (tapsStepObjective U_K lam 𝒯 β g S) S candidates := rfl

/-- Nested sequence `S_0, S_1, …, S_m` produced by `m` greedy TAPS steps from `S_0 = ∅`. -/
noncomputable def tapsGreedySeq {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (candidates : List V) :
    ℕ → Finset V
  | 0 => ∅
  | m + 1 =>
    let S := tapsGreedySeq U_K lam 𝒯 β g candidates m
    match tapsGreedyStep U_K lam 𝒯 β g candidates S with | none => S | some v => insert v S

/-- Every TAPS greedy prefix `S_m` is contained in `candidates.toFinset`. -/
theorem tapsGreedySeq_subset {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (candidates : List V) (m : ℕ) :
    tapsGreedySeq U_K lam 𝒯 β g candidates m ⊆ candidates.toFinset := by
  induction m with
  | zero => exact Finset.empty_subset _
  | succ m ih =>
    dsimp only [tapsGreedySeq]
    cases hstep : tapsGreedyStep U_K lam 𝒯 β g candidates
        (tapsGreedySeq U_K lam 𝒯 β g candidates m) with
    | none => exact ih
    | some v =>
      rw [tapsGreedyStep_def] at hstep
      obtain ⟨hv_mem, _, _⟩ := argMinCandidate_spec _ _ candidates hstep
      exact Finset.insert_subset (List.mem_toFinset.mpr hv_mem) ih

/-- For `m ≤ candidates.toFinset.card`, the `m`-th greedy TAPS set has cardinality `m`. -/
theorem tapsGreedySeq_card {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (candidates : List V) {m : ℕ}
    (hm : m ≤ candidates.toFinset.card) :
    (tapsGreedySeq U_K lam 𝒯 β g candidates m).card = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hm)
    dsimp only [tapsGreedySeq]
    set S := tapsGreedySeq U_K lam 𝒯 β g candidates m
    cases hstep : tapsGreedyStep U_K lam 𝒯 β g candidates S with
    | none =>
      exfalso; rw [tapsGreedyStep_def] at hstep
      have hall := (argMinCandidate_eq_none_iff _ S candidates).mp hstep
      have hsub : candidates.toFinset ⊆ S := fun w hw ↦ hall w (List.mem_toFinset.mp hw)
      have hle := Finset.card_le_card hsub; omega
    | some v =>
      rw [tapsGreedyStep_def] at hstep
      obtain ⟨_, hv_not, _⟩ := argMinCandidate_spec _ _ candidates hstep
      rw [Finset.card_insert_of_notMem hv_not, ihm]

/-- Regularized target risk `r_β(S_m; g)` is monotonically nonincreasing along `tapsGreedySeq`. -/
theorem tapsGreedySeq_monotone_risk {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β) (g : Fin K → ℝ) (candidates : List V)
    {m n : ℕ} (hmn : m ≤ n) :
    normTargetRiskSet U_K lam 𝒯 (tapsGreedySeq U_K lam 𝒯 β g candidates n) β g ≤
      normTargetRiskSet U_K lam 𝒯 (tapsGreedySeq U_K lam 𝒯 β g candidates m) β g := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ?_ ih
    dsimp only [tapsGreedySeq]
    set S := tapsGreedySeq U_K lam 𝒯 β g candidates k
    cases hstep : tapsGreedyStep U_K lam 𝒯 β g candidates S with
    | none => exact le_rfl
    | some v =>
      rw [tapsGreedyStep_def] at hstep
      obtain ⟨_, hv_not, _⟩ := argMinCandidate_spec _ _ candidates hstep
      by_cases hg : g = 0
      · subst hg; simp [normTargetRiskSet_def, normTargetRisk_def]
      · have hfac := marginal_gain_factorization U_K lam 𝒯 hβ hg hv_not
        have hA : 0 ≤ rawTargetResponse U_K lam 𝒯 β S g v := by
          rw [rawTargetResponse_def]; positivity
        have hη := finiteUpdateCorrection_nonneg U_K lam 𝒯 hβ S g v
        have hsq : normTargetRiskSet U_K lam 𝒯 (insert v S) β g ^ 2 ≤
            normTargetRiskSet U_K lam 𝒯 S β g ^ 2 := by nlinarith
        nlinarith [normTargetRiskSet_def U_K lam 𝒯 (insert v S) β g,
          normTargetRiskSet_def U_K lam 𝒯 S β g,
          normTargetRisk_nonneg (obsMatrix U_K lam 𝒯 (insert v S)) β g,
          normTargetRisk_nonneg (obsMatrix U_K lam 𝒯 S) β g]

/-- First-encountered maximizer of `f` over `l \ S` (Section 2.4 tie-breaking). -/
noncomputable def argMaxCandidate {V : Type*} [DecidableEq V] (f : V → ℝ) (S : Finset V) :
    List V → Option V
  | [] => none
  | v :: vs =>
    if v ∈ S then argMaxCandidate f S vs
    else match argMaxCandidate f S vs with
      | none => some v
      | some w => if f w ≤ f v then some v else some w

/-- One greedy raw-response ablation step (`\eqref{vraw}`) over `candidates : List V`. -/
noncomputable def rawResponseGreedyStep {V : Type*} [DecidableEq V] {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ)
    (candidates : List V) (S : Finset V) : Option V :=
  argMaxCandidate (rawTargetResponse U_K lam 𝒯 β S g) S candidates

/-- Nested sequence produced by `m` greedy raw-response ablation steps starting from `∅`. -/
noncomputable def rawResponseGreedySeq {V : Type*} [DecidableEq V] {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ)
    (candidates : List V) : ℕ → Finset V
  | 0 => ∅
  | m + 1 =>
    let S := rawResponseGreedySeq U_K lam 𝒯 β g candidates m
    match rawResponseGreedyStep U_K lam 𝒯 β g candidates S with | none => S | some v => insert v S

/-- D-optimal greedy step criterion `\log \det (C_S + R_vᵀ R_v)` (`\eqref{dopt}`). -/
noncomputable def dOptimalObjective {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (v : V) : ℝ :=
  Real.log (infoMatrix U_K lam 𝒯 β S + (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v).det

/-- Block ridge leverage score `\mathrm{lev}_v = \mathrm{tr}(R_v C_V⁻¹ R_vᵀ)` (`\eqref{lev}`). -/
noncomputable def ridgeLeverage {V : Type*} [Fintype V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (v : V) : ℝ :=
  (obsBlock U_K lam 𝒯 v * (infoMatrix U_K lam 𝒯 β Finset.univ)⁻¹ *
    (obsBlock U_K lam 𝒯 v)ᵀ).trace

end GreedySelection

/-! ### 4. Conditional Redundancy, Deployment Mass, and Prospective Evaluation -/

section ConditionalRedundancy

/-- Default calibrated Tikhonov regularization parameter
`β = 0.01 \mathrm{tr}(B_{\mathrm{all}}ᵀ B_{\mathrm{all}}) / K` (`\eqref{betacal}`). -/
noncomputable def defaultRegParam {V : Type*} [Fintype V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) : ℝ :=
  0.01 * ((obsMatrix U_K lam 𝒯 Finset.univ)ᵀ * obsMatrix U_K lam 𝒯 Finset.univ).trace / (K : ℝ)

/-- Woodbury correction `d_v(S) = C_S⁻¹ R_vᵀ (I + G_v(S))⁻¹ q_v(S)` (`\eqref{dv}`). -/
noncomputable def woodburyCorrection {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) :
    Fin K → ℝ :=
  ((infoMatrix U_K lam 𝒯 β S)⁻¹ * (obsBlock U_K lam 𝒯 v)ᵀ *
    (1 + blockProjectedCov U_K lam 𝒯 β S v)⁻¹).mulVec
      (blockTargetResponse U_K lam 𝒯 β S g v)

theorem woodburyCorrection_def {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) :
    woodburyCorrection U_K lam 𝒯 β S g v =
      ((infoMatrix U_K lam 𝒯 β S)⁻¹ * (obsBlock U_K lam 𝒯 v)ᵀ *
        (1 + blockProjectedCov U_K lam 𝒯 β S v)⁻¹).mulVec
          (blockTargetResponse U_K lam 𝒯 β S g v) := rfl

/-- Adding `v ∉ S` shifts `h_S` by `h_S - h_{S ∪ {v}} = d_v(S)` for `β > 0`. -/
theorem unresolvedTargetDir_sub_insert {V : Type*} [DecidableEq V] {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β)
    {S : Finset V} (g : Fin K → ℝ) {v : V} (hv : v ∉ S) :
    unresolvedTargetDir U_K lam 𝒯 β S g - unresolvedTargetDir U_K lam 𝒯 β (insert v S) g =
      woodburyCorrection U_K lam 𝒯 β S g v := by
  rw [unresolvedTargetDir_def, unresolvedTargetDir_def, woodbury_infoMatrix_inv U_K lam 𝒯 hβ hv,
    Matrix.sub_mulVec, sub_sub_cancel, woodburyCorrection_def, blockTargetResponse_def,
    unresolvedTargetDir_def, blockProjectedCov_def]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Normalized correction signature
`s_v(S) = (F_Sᵀ d_v(S)) / ‖F_Sᵀ d_v(S)‖_2` when `‖F_Sᵀ d_v(S)‖_2 > 0`, and `0` otherwise
(`\eqref{sv}`). -/
noncomputable def correctionSignature {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ)
    (F_S : Matrix (Fin K) (Fin K) ℝ) (v : V) : Fin K → ℝ :=
  let y := F_Sᵀ.mulVec (woodburyCorrection U_K lam 𝒯 β S g v)
  @ite (Fin K → ℝ) (0 < ‖WithLp.toLp 2 y‖) (Classical.propDecidable _)
    (‖WithLp.toLp 2 y‖⁻¹ • y) 0

/-- Marginal squared-risk reduction `Δ_v(S) = r_β(S; g)^2 - r_β(S ∪ {v}; g)^2` (`\eqref{delta}`). -/
noncomputable def marginalGain {V : Type*} [DecidableEq V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V) (g : Fin K → ℝ) (v : V) : ℝ :=
  normTargetRiskSet U_K lam 𝒯 S β g ^ 2 - normTargetRiskSet U_K lam 𝒯 (insert v S) β g ^ 2

/-- Pairwise marginal-gain interaction
`κ_{uv}(S) = (Δ_v(S) - Δ_v(S ∪ {u})) / (Δ_u(S) + Δ_v(S ∪ {u}))` (`\eqref{kappa}`). -/
noncomputable def pairwiseInteraction {V : Type*} [DecidableEq V] {K : ℕ}
    (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (S : Finset V)
    (g : Fin K → ℝ) (u v : V) : ℝ :=
  (marginalGain U_K lam 𝒯 β S g v - marginalGain U_K lam 𝒯 β (insert u S) g v) /
    (marginalGain U_K lam 𝒯 β S g u + marginalGain U_K lam 𝒯 β (insert u S) g v)

/-- Target-balanced deployment vertex mass
`π_v = (1 / 2) * (A_v(∅) / ∑_{u ∈ V} A_u(∅)) + 1 / (2 |V|)` (`\eqref{mass}`). -/
noncomputable def deploymentMass {V : Type*} [Fintype V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) *
    (rawTargetResponse U_K lam 𝒯 β ∅ g v / ∑ u : V, rawTargetResponse U_K lam 𝒯 β ∅ g u) +
    1 / (2 * (Fintype.card V : ℝ))

theorem deploymentMass_def {V : Type*} [Fintype V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ) (v : V) :
    deploymentMass U_K lam 𝒯 β g v =
      (1 / 2 : ℝ) *
        (rawTargetResponse U_K lam 𝒯 β ∅ g v / ∑ u : V, rawTargetResponse U_K lam 𝒯 β ∅ g u) +
        1 / (2 * (Fintype.card V : ℝ)) := rfl

/-- For `β > 0`, every deployment vertex mass `π_v` is nonnegative. -/
theorem deploymentMass_nonneg {V : Type*} [Fintype V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) {β : ℝ} (hβ : 0 < β) (g : Fin K → ℝ) (v : V) :
    0 ≤ deploymentMass U_K lam 𝒯 β g v := by
  have hA : ∀ u : V, 0 ≤ rawTargetResponse U_K lam 𝒯 β ∅ g u := fun u ↦ by
    rw [rawTargetResponse_def]; positivity
  have hsum : 0 ≤ ∑ u : V, rawTargetResponse U_K lam 𝒯 β ∅ g u := Finset.sum_nonneg fun u _ ↦ hA u
  rw [deploymentMass_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) *
      (rawTargetResponse U_K lam 𝒯 β ∅ g v / ∑ u : V, rawTargetResponse U_K lam 𝒯 β ∅ g u) :=
    mul_nonneg (by norm_num) (div_nonneg (hA v) hsum)
  have h2 : 0 ≤ 1 / (2 * (Fintype.card V : ℝ)) := by positivity
  linarith

/-- Whenever `0 < ∑ u, A_u(∅)`, the deployment masses sum to `1` (`∑_v π_v = 1`). -/
theorem sum_deploymentMass_eq_one {V : Type*} [Fintype V] {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (β : ℝ) (g : Fin K → ℝ)
    (hsum : 0 < ∑ u : V, rawTargetResponse U_K lam 𝒯 β ∅ g u) :
    ∑ v : V, deploymentMass U_K lam 𝒯 β g v = 1 := by
  have hne : Nonempty V := by by_contra h; rw [not_nonempty_iff] at h; simp at hsum
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [deploymentMass_def, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_self hsum.ne']; field_simp [hcard]; ring

/-- Fraction of baseline regularized target risk excess removed by blind TAPS relative to an
oracle-information greedy benchmark, `(R_B - R_T) / (R_B - R_O)` (Section 4.6). -/
noncomputable def prospectiveExcessReduction (R_B R_T R_O : ℝ) : ℝ :=
  (R_B - R_T) / (R_B - R_O)

end ConditionalRedundancy

/-! ### 5. Intended-Domain Joint Non-Vacuity Verification -/

section JointNonVacuity

/-- Concrete connected weighted path graph `0 —(1)— 1 —(2)— 2` on `Fin 3`. -/
def samplePathNetwork : ResistorNetwork (Fin 3) where
  conductance i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0
  conductance_nonneg i j := by split_ifs <;> norm_num
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> norm_num
  conductance_self i := by fin_cases i <;> norm_num

/-- `samplePathNetwork` is connected. -/
theorem connected_samplePathNetwork : samplePathNetwork.Connected := by
  rw [ResistorNetwork.connected_iff]
  refine ⟨fun i j ↦ ?_⟩
  have h01 : samplePathNetwork.supportGraph.Adj 0 1 := by
    rw [ResistorNetwork.supportGraph_adj]; simp [samplePathNetwork]
  have h12 : samplePathNetwork.supportGraph.Adj 1 2 := by
    rw [ResistorNetwork.supportGraph_adj]; simp [samplePathNetwork]
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- Joint non-vacuity verification on `samplePathNetwork` (`V = Fin 3`, `K = 2`, `τ = 1`,
`𝒯 = {0, 1/2} ⊆ {0, 1/2, 1}`, `c = (1/2, 1/2, 0)`, `β = 1`). -/
theorem exists_joint_nonvacuous_taps_instance :
    let N := samplePathNetwork
    let U_K := retainedModes N 2 (by decide)
    let lam := retainedEigenvalues N 2 (by decide)
    let 𝒯 : Finset ℝ := {0, 1 / 2}
    let 𝒯' : Finset ℝ := {0, 1 / 2, 1}
    let c : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let g := targetDir U_K lam 1 c
    N.Connected ∧ 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ Fintype.card (Fin 3) ∧
      𝒯 ⊆ 𝒯' ∧ (0 : Fin 3) ∉ (∅ : Finset (Fin 3)) ∧ g ≠ 0 ∧
      (infoMatrix U_K lam 𝒯 1 ∅).PosDef ∧
      0 ≤ finiteUpdateCorrection U_K lam 𝒯 1 ∅ g 0 ∧
      finiteUpdateCorrection U_K lam 𝒯 1 ∅ g 0 ≤ 1 ∧
      normTargetRiskSet U_K lam 𝒯' ∅ 1 g ≤ normTargetRiskSet U_K lam 𝒯 ∅ 1 g ∧
      fullStateRiskSet U_K lam 𝒯' ∅ 1 ≤ fullStateRiskSet U_K lam 𝒯 ∅ 1 ∧
      targetSpanError U_K lam 𝒯' ∅ g ≤ targetSpanError U_K lam 𝒯 ∅ g ∧
      (tapsGreedySeq U_K lam 𝒯 1 g [0, 1, 2] 1).card = 1 ∧
      ∑ v : Fin 3, deploymentMass U_K lam 𝒯 1 g v = 1 := by
  dsimp only
  set N := samplePathNetwork
  set U_K := retainedModes N 2 (by decide)
  set lam := retainedEigenvalues N 2 (by decide)
  set 𝒯 : Finset ℝ := {0, 1 / 2}
  set 𝒯' : Finset ℝ := {0, 1 / 2, 1}
  set c : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  set g := targetDir U_K lam 1 c
  have hN : N.Connected := connected_samplePathNetwork
  have h𝒯 : 𝒯 ⊆ 𝒯' := by intro x hx; simp [𝒯, 𝒯'] at hx ⊢; tauto
  have hc : ∑ v : Fin 3, c v = 1 := by simp [c, Fin.sum_univ_three]; norm_num
  have hg : g ≠ 0 := targetDir_retainedModes_ne_zero hN (by decide) (by decide) 1 hc
  have hsumA : 0 < ∑ u : Fin 3, rawTargetResponse U_K lam 𝒯 1 ∅ g u := by
    have ht0 : (0 : ℝ) ∈ 𝒯 := by simp [𝒯]
    have hC0 : (infoMatrix U_K lam 𝒯 1 ∅)⁻¹ = 1 := by simp [infoMatrix_def, inv_one]
    have hg_pos : 0 < ‖WithLp.toLp 2 g‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hg ?_)
      funext ℓ; exact congrFun (congrArg WithLp.ofLp h0) ℓ
    have hge : 1 ≤ ∑ u : Fin 3, rawTargetResponse U_K lam 𝒯 1 ∅ g u := by
      have hterm : ∀ u : Fin 3,
          ((U_K.mulVec g) u) ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2 ≤
            rawTargetResponse U_K lam 𝒯 1 ∅ g u := fun u ↦ by
        rw [rawTargetResponse_def, one_mul]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [norm_toLp_sq_eq_dotProduct, dotProduct]
        have hq0 : blockTargetResponse U_K lam 𝒯 1 ∅ g u (⟨0, ht0⟩ : 𝒯) = (U_K.mulVec g) u := by
          simp [blockTargetResponse_def, unresolvedTargetDir_def, hC0, obsBlock_apply,
            Matrix.mulVec, dotProduct]
        calc ((U_K.mulVec g) u) ^ 2
            = blockTargetResponse U_K lam 𝒯 1 ∅ g u (⟨0, ht0⟩ : 𝒯) *
                blockTargetResponse U_K lam 𝒯 1 ∅ g u (⟨0, ht0⟩ : 𝒯) := by rw [hq0, sq]
          _ ≤ ∑ t : 𝒯, blockTargetResponse U_K lam 𝒯 1 ∅ g u t *
                blockTargetResponse U_K lam 𝒯 1 ∅ g u t :=
              Finset.single_le_sum (fun t _ ↦ mul_self_nonneg _)
                (Finset.mem_univ (⟨0, ht0⟩ : 𝒯))
      have hU := (isRetainedEigenbasis_retainedModes N (K := 2) (by decide)).transpose_mul_self
      have hsum_norm : ∑ u : Fin 3, ((U_K.mulVec g) u) ^ 2 = ‖WithLp.toLp 2 g‖ ^ 2 := by
        have h1 : ∑ u : Fin 3, ((U_K.mulVec g) u) ^ 2 = U_K.mulVec g ⬝ᵥ U_K.mulVec g := by
          simp [dotProduct, sq]
        rw [h1, mulVec_dotProduct_mulVec, hU, Matrix.one_mulVec, norm_toLp_sq_eq_dotProduct]
      calc (1 : ℝ)
          = ‖WithLp.toLp 2 g‖ ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2 := (div_self hg_pos.ne').symm
        _ = (∑ u : Fin 3, ((U_K.mulVec g) u) ^ 2) / ‖WithLp.toLp 2 g‖ ^ 2 := by rw [hsum_norm]
        _ = ∑ u : Fin 3, ((U_K.mulVec g) u) ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2 := Finset.sum_div ..
        _ ≤ ∑ u : Fin 3, rawTargetResponse U_K lam 𝒯 1 ∅ g u :=
            Finset.sum_le_sum fun u _ ↦ hterm u
    linarith
  refine ⟨hN, by decide, by decide, h𝒯, Finset.notMem_empty 0, hg,
    posDef_infoMatrix U_K lam 𝒯 zero_lt_one ∅,
    finiteUpdateCorrection_nonneg U_K lam 𝒯 zero_lt_one ∅ g 0,
    finiteUpdateCorrection_le_one U_K lam 𝒯 zero_lt_one ∅ g 0,
    normTargetRiskSet_antitone_schedule U_K lam h𝒯 ∅ zero_lt_one g,
    fullStateRiskSet_antitone_schedule U_K lam h𝒯 ∅ zero_lt_one,
    targetSpanError_antitone_schedule U_K lam h𝒯 ∅ g,
    tapsGreedySeq_card U_K lam 𝒯 1 g [0, 1, 2] (by decide),
    sum_deploymentMass_eq_one U_K lam 𝒯 1 g hsumA⟩

end JointNonVacuity

end Papers.arxiv_2609_37247

end

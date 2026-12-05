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

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import Papers.arxiv_2603_16481.AnalyticalRelaxation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Results: Optimal Dual Uncertainty Bounds, Invexity, and Multivariate Ellipsoidal Bound

This module formalizes the main theorems of Section III of Lahr et al. (2026), *Optimal uncertainty
bounds for multivariate kernel regression under bounded noise: A Gaussian process-based dual
function* (`arXiv:2603.16481v3`), under standard Lean axioms:

- **Theorem 1(i)** (`dualBound_ge_true`, `containment_interval`, `optimal_containment_interval`,
  `main.tex:344`, `main.tex:403–435`): valid deterministic upper bound
  `hᵀ f_tr(x_{N+1}) ≤ \overline{f}^σ_h(x_{N+1})` for every `σ ∈ ℝ_{>0}^{n_con}` and tight
  two-sided intervals for both `\overline{f}^σ_h` and `\overline{f}_h`.
- **Theorem 1(ii)** (`infDimWorstCaseBound_eq_iInf_dualBound`, `main.tex:403–435`): exactness
  `\overline{f}_h(x_{N+1}) = \inf_{σ ∈ ℝ_{>0}^{n_con}} \overline{f}^σ_h(x_{N+1})`.
- **Theorem 1(iii)** (`differentiableAt_dualBound`, `dualBound_invex_iff`,
  `dualBound_invex_partial_iff`, `dualBound_isDiffInvexOn`, `main.tex:403–435`): smoothness and
  invexity of `\overline{f}^σ_h(x_{N+1})` on `ℝ_{>0}^{n_con}` (`σ⋆` is a global minimizer on
  `ℝ_{>0}^{n_con}` if and only if `fderiv ℝ (dualBound ...) σ⋆ = 0`, equivalently all coordinate
  partial derivatives vanish, and `dualBound` satisfies `VariationalAnalysis.IsDiffInvexOn`).
- **Corollary 1** (`ellipsoidal_bound_dual`, `ellipsoidal_bound_inv_cov`,
  `ellipsoidal_bound_inv_cov_sqrt`, `main.tex:472–479`): both the unconditional dual-ellipsoidal
  bound
  (valid for every positive-semidefinite kernel) and the inverse-covariance Mahalanobis ellipsoid
  `‖f_tr(x_{N+1}) - f^μ_σ(x_{N+1})‖_{\Sigma_\sigma(x_{N+1})^{-1}} ≤ β_σ` when
  `\Sigma_\sigma(x_{N+1})` is positive definite (`main.tex:472–479` omits an explicit
  positive-definiteness/invertibility hypothesis on `\Sigma_\sigma(x_{N+1})` under PSD Assumption 2;
  `hcov` supplies it here).
-/

public section

open InnerProductSpace Matrix Set Filter
open scoped ComplexOrder Topology

namespace Papers.arxiv_2603_16481

/-! ### Internal Duality, Smoothness, and Convexity Helpers -/

section InternalHelpers

variable {X : Type*} {N n_f n_con r : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

omit [CompleteSpace H] in
private theorem true_pair_mem_infDimFeasibleSet {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) :
    (f_tr, w) ∈ infDimFeasibleSet H x c y P_w Γ_w Γ_f := by
  rw [mem_infDimFeasibleSet_iff]
  refine ⟨fun i ↦ (hdata i).symm, fun j ↦ (hw.2.2.2 j).le, ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg f_tr) hf.2.le 2

private theorem infDim_feasible_eval_le_dualBound {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ} (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ)
    {p : H × (Fin N → ℝ)} (hp : p ∈ infDimFeasibleSet H x c y P_w Γ_w Γ_f) :
    ⟪h, p.1 x_test⟫_ℝ ≤ dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
  obtain ⟨r, Φ, _, hPhi⟩ :=
    exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x_test))
  rcases p with ⟨f, w'⟩
  rw [mem_infDimFeasibleSet_iff] at hp
  let z : Fin (N + 1) → X := Fin.snoc x x_test
  let proj : H := rkhsNodalProjection H z f
  have hproj_mem : proj ∈ rkhsNodalSubspace H z := rkhsNodalProjection_mem H z f
  rw [mem_rkhsNodalSubspace_iff_exists_linComb] at hproj_mem
  obtain ⟨α, hα⟩ := hproj_mem
  let θ : Fin r → ℝ := Φᵀ *ᵥ α
  have hΦα : Φ *ᵥ θ = kernelBlockMat H z z *ᵥ α := by
    dsimp only [θ]
    rw [hPhi.1, Matrix.mulVec_mulVec]
  have hproj_eval : ∀ i : Fin (N + 1), proj (z i) = f (z i) :=
    rkhsNodalProjection_eval_eq H z f
  have hproj_norm : ‖proj‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    rkhsNodalProjection_norm_sq_le H z f
  have heval_ofLp : ∀ (i : Fin (N + 1)) (a : Fin n_f),
      (proj (z i)).ofLp a = (Φ *ᵥ θ) (i, a) := by
    intro i a
    have h1 : ⟪proj, RKHS.kerFun H (z i) (EuclideanSpace.single a (1 : ℝ))⟫_ℝ =
        (proj (z i)).ofLp a := by
      rw [RKHS.inner_kerFun]
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [← h1, ← hα, rkhsFeatureLinComb_def, sum_inner, hΦα]
    simp only [real_inner_smul_left, mulVec, dotProduct, kernelBlockMat_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [RKHS.inner_kerFun, RKHS.kerFun_apply, real_inner_comm, mul_comm]
  have hθ_feas : θ ∈ finDimFeasibleSet c y P_w Γ_w Γ_f Φ := by
    rw [mem_finDimFeasibleSet_iff]
    refine ⟨?_, ?_⟩
    · have hnorm_eq : θ ⬝ᵥ θ = ‖proj‖ ^ 2 := by
        dsimp only [θ]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΦα, dotProduct_comm,
          dotProduct_kernelBlockMat_mulVec]
        change ‖rkhsFeatureLinComb H z α‖ ^ 2 = ‖proj‖ ^ 2
        rw [hα]
      rw [hnorm_eq]
      exact hproj_norm.trans hp.2.2
    · have hres : y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ) = w' := by
        ext i
        simp only [Pi.sub_apply, transpose_measBlockMat_mulVec]
        have hvec : WithLp.toLp 2 (fun a : Fin n_f ↦ (trainFeatureMat Φ *ᵥ θ) (i, a)) =
            f (x i) := by
          ext a
          simp only [trainFeatureMat_apply, mulVec, dotProduct]
          have hrow : (∑ k : Fin r, Φ (i.castSucc, a) k * θ k) = (Φ *ᵥ θ) (i.castSucc, a) :=
            rfl
          rw [hrow, ← heval_ofLp, hproj_eval]
          simp [z]
        rw [hvec, ← hp.1 i]
        ring
      intro j
      rw [hres]
      exact hp.2.1 j
  have hrel : θ ∈ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ :=
    finDimFeasibleSet_subset_relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ hθ_feas
  have hobj : ⟪h, f x_test⟫_ℝ = h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrow : (testFeatureMat Φ *ᵥ θ) a = (Φ *ᵥ θ) (Fin.last N, a) := by
      simp [testFeatureMat_apply, mulVec, dotProduct]
    rw [hrow, ← heval_ofLp, hproj_eval]
    simp only [z, Fin.snoc_last]
    ring
  rw [hobj]
  exact relaxedBound_le_dualBound H x c y hw hf hdata h x_test hPhi hσ hrel

private theorem bddAbove_infDim_image {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ} (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) :
    BddAbove ((fun p : H × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
      infDimFeasibleSet H x c y P_w Γ_w Γ_f) := by
  refine ⟨dualBound H x c y P_w Γ_w Γ_f h x_test (fun _ ↦ 1), ?_⟩
  rintro val ⟨p, hp, rfl⟩
  exact infDim_feasible_eval_le_dualBound H h x_test hw hf hdata (fun _ ↦ zero_lt_one) hp

private theorem dualBound_le_dualFn_reparam {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ} (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) {lam0 : ℝ} (hlam0 : 0 < lam0) :
    dualBound H x c y P_w Γ_w Γ_f h x_test σ ≤
      finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) := by
  rw [← sSup_relaxedFeasibleSet_eq_dualBound H x c y hw hf hdata h x_test hPhi hσ]
  have hbdd : BddAbove (Set.range (fun θ ↦ finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0
      (fun j ↦ lam0 * (σ j)⁻¹ ^ 2))) :=
    bddAbove_range_finDimLagrangian_of_pos c y hw.2.1 Γ_w Γ_f Φ h hlam0
      (fun j ↦ mul_nonneg hlam0.le (sq_nonneg _))
  refine csSup_le ?_ ?_
  · obtain ⟨θ_tr, hθ_norm, hθ_res⟩ :=
      exists_interpolating_feature_vec H x_test hf hdata hPhi
    have hθ_feas : θ_tr ∈ finDimFeasibleSet c y P_w Γ_w Γ_f Φ := by
      rw [mem_finDimFeasibleSet_iff]
      refine ⟨hθ_norm.le, fun j ↦ ?_⟩
      rw [hθ_res]
      exact (hw.2.2.2 j).le
    exact ⟨_, ⟨θ_tr, finDimFeasibleSet_subset_relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ hθ_feas, rfl⟩⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_relaxedFeasibleSet_iff] at hθ
    have hweak : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) ≤
        lagrangianRelaxed c y P_w Γ_w Γ_f Φ h lam0 σ θ := by
      rw [lagrangianRelaxed_def]
      have hpen : lam0 * (θ ⬝ᵥ θ +
          (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
            (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
          (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam0.le (sub_nonpos.mpr hθ)
      linarith
    rw [lagrangianRelaxed_eq_finDimLagrangian] at hweak
    exact hweak.trans (le_csSup hbdd ⟨θ, rfl⟩)

private theorem isOpen_posNoiseParams :
    IsOpen { σ : Fin n_con → ℝ | PosNoiseParams σ } := by
  have heq : { σ : Fin n_con → ℝ | PosNoiseParams σ } =
      ⋂ j : Fin n_con, { σ : Fin n_con → ℝ | 0 < σ j } := by
    ext σ
    simp [posNoiseParams_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n_con → ℝ) → ℝ} {x₀ : Fin n_con → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_matrix_inv_entry {n : ℕ}
    {M : (Fin n_con → ℝ) → Matrix (Fin n) (Fin n) ℝ} {σ₀ : Fin n_con → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun σ ↦ M σ i j) σ₀)
    (hunit : IsUnit (M σ₀)) (a b : Fin n) :
    DifferentiableAt ℝ (fun σ ↦ (M σ)⁻¹ a b) σ₀ := by
  have hdet_diff : DifferentiableAt ℝ (fun σ ↦ (M σ).det) σ₀ := by
    simp only [Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun τ _ ↦ ?_
    exact (differentiableAt_finset_prod Finset.univ fun i _ ↦ hM (τ i) i).const_smul _
  have hadj_diff : DifferentiableAt ℝ (fun σ ↦ (M σ).adjugate a b) σ₀ := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun τ _ ↦ ?_
    refine DifferentiableAt.const_smul ?_ _
    refine differentiableAt_finset_prod Finset.univ fun i _ ↦ ?_
    by_cases htb : τ i = b
    · simp only [Matrix.updateRow_apply, htb, ↓reduceIte]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_apply, htb, ↓reduceIte]
      exact hM (τ i) i
  have hdet_ne : (M σ₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M σ₀)).mp hunit)
  have hformula : ∀ σ, (M σ)⁻¹ a b = (M σ).det⁻¹ * (M σ).adjugate a b := by
    intro σ
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hformula]
  exact (hdet_diff.inv hdet_ne).mul hadj_diff

private theorem differentiableAt_noisePrecMat_entry
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    {σ₀ : Fin n_con → ℝ} (hσ₀ : PosNoiseParams σ₀) (a b : Fin N) :
    DifferentiableAt ℝ (fun σ ↦ noisePrecMat P_w σ a b) σ₀ := by
  simp only [noisePrecMat_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hid : DifferentiableAt ℝ (fun σ : Fin n_con → ℝ ↦ σ) σ₀ := differentiableAt_id
  have hinv : DifferentiableAt ℝ (fun σ : Fin n_con → ℝ ↦ ((σ j)⁻¹) ^ 2) σ₀ :=
    ((differentiableAt_pi.mp hid j).inv (ne_of_gt (hσ₀ j))).pow 2
  exact hinv.mul (differentiableAt_const _)

private theorem differentiableAt_schurMat_inv_entry (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    {σ₀ : Fin n_con → ℝ} (hσ₀ : PosNoiseParams σ₀) (a b : Fin r) :
    DifferentiableAt ℝ (fun σ ↦ (schurMat c P_w Φ σ)⁻¹ a b) σ₀ := by
  refine differentiableAt_matrix_inv_entry ?_
    (schurMat_posDef c hpsd hpd hσ₀).isUnit a b
  intro i j
  simp only [schurMat_def, Matrix.add_apply, Matrix.mul_apply]
  refine (differentiableAt_const _).add ?_
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  refine (DifferentiableAt.fun_sum fun l _ ↦ ?_).mul (differentiableAt_const _)
  exact DifferentiableAt.const_mul (differentiableAt_noisePrecMat_entry P_w hσ₀ l k) _

private theorem differentiableAt_gramMat_inv_entry (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ₀ : Fin n_con → ℝ} (hσ₀ : PosNoiseParams σ₀) (a b : Fin N) :
    DifferentiableAt ℝ (fun σ ↦ (gramMat H x c P_w σ)⁻¹ a b) σ₀ := by
  refine differentiableAt_matrix_inv_entry ?_
    (gramMat_posDef H x c hpsd hpd hσ₀).isUnit a b
  intro i j
  simp only [gramMat_def, noiseCovMat_def, Matrix.add_apply]
  refine (differentiableAt_const _).add ?_
  exact differentiableAt_matrix_inv_entry
    (differentiableAt_noisePrecMat_entry P_w hσ₀)
    (noisePrecMat_posDef hpsd hpd hσ₀).isUnit i j

private theorem convexOn_global_min_of_hasFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {g : E → ℝ} {x₀ : E}
    (hconv : ConvexOn ℝ S g) (hx₀ : x₀ ∈ S)
    (hderiv : HasFDerivAt g (0 : E →L[ℝ] ℝ) x₀) :
    ∀ x ∈ S, g x₀ ≤ g x := by
  intro x hx
  have ht_lim : Tendsto (fun t : ℝ ↦ (g (x₀ + t • (x - x₀)) - g x₀) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : E →L[ℝ] ℝ) (x - x₀))) := by
    have hslope := hasFDerivAt_iff_tendsto.mp hderiv
    have hline : Tendsto (fun t : ℝ ↦ x₀ + t • (x - x₀)) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have h0 : Tendsto (fun t : ℝ ↦ x₀ + t • (x - x₀)) (𝓝 (0 : ℝ))
          (𝓝 (x₀ + (0 : ℝ) • (x - x₀))) :=
        Tendsto.add tendsto_const_nhds (tendsto_id.smul tendsto_const_nhds)
      simp only [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hcomp := hslope.comp hline
    have h0' : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x₀ + t • (x - x₀)) - g x₀ -
        (0 : E →L[ℝ] ℝ) ((x₀ + t • (x - x₀)) - x₀)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(x₀ + t • (x - x₀)) - x₀‖⁻¹ *
          ‖g (x₀ + t • (x - x₀)) - g x₀ -
            (0 : E →L[ℝ] ℝ) ((x₀ + t • (x - x₀)) - x₀)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := hcomp
      by_cases hdx : x - x₀ = 0
      · simp [hdx]
      · have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hdx
        have hscale := hnorm_lim.const_mul ‖x - x₀‖
        rw [mul_zero] at hscale
        refine hscale.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hsub : (x₀ + t • (x - x₀)) - x₀ = t • (x - x₀) := add_sub_cancel_left _ _
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        have hne_n : ‖x - x₀‖ ≠ 0 := ne_of_gt hnorm_pos
        field_simp [hne_n]
    refine h0'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [div_eq_inv_mul]
  simp only [zero_apply] at ht_lim
  have hle_rhs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (g (x₀ + t • (x - x₀)) - g x₀) / t ≤ g x - g x₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    have hconv_t := hconv.2 hx₀ hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_t
    rw [div_le_iff₀ ht.1]
    linarith
  have hnonpos : 0 ≤ g x - g x₀ := le_of_tendsto ht_lim hle_rhs
  linarith

end InternalHelpers

/-! ### Theorem 1: Valid Dual Upper Bound, Strong Duality, and Invexity -/

section MainTheorem

variable {X : Type*} {N n_f n_con : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- **Theorem 1(i)** (`main.tex:403–435`):
Under Assumptions 1 and 2 (`BoundedNoiseAssump`, `RKHSNormAssump`) and the measurement model
(`DataConsistent`), the GP-based dual bound `\overline{f}^σ_h(x_{N+1})` upper-bounds
`hᵀ f_tr(x_{N+1})` for every strictly positive vector of noise parameters `σ ∈ ℝ_{>0}^{n_con}`. -/
theorem dualBound_ge_true {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    ⟪h, f_tr x_test⟫_ℝ ≤ dualBound H x c y P_w Γ_w Γ_f h x_test σ :=
  infDim_feasible_eval_le_dualBound H h x_test hw hf hdata hσ
    (true_pair_mem_infDimFeasibleSet H hw hf hdata)

/-- **Two-sided axis containment interval** (`main.tex:403–435`): For every direction `h ∈
ℝ^{n_f}` and every `σ ∈ ℝ_{>0}^{n_con}`,
`-\overline{f}^σ_{-h}(x_{N+1}) ≤ hᵀ f_tr(x_{N+1}) ≤ \overline{f}^σ_h(x_{N+1})`. -/
theorem containment_interval {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    -dualBound H x c y P_w Γ_w Γ_f (-h) x_test σ ≤ ⟪h, f_tr x_test⟫_ℝ ∧
      ⟪h, f_tr x_test⟫_ℝ ≤ dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
  refine ⟨?_, dualBound_ge_true H hw hf hdata h x_test hσ⟩
  have hneg := dualBound_ge_true H hw hf hdata (-h) x_test hσ
  rw [inner_neg_left] at hneg
  linarith

/-- **Optimal two-sided axis containment interval** (`main.tex:344`): For every direction `h ∈
ℝ^{n_f}`,
`-\overline{f}_{-h}(x_{N+1}) ≤ hᵀ f_tr(x_{N+1}) ≤ \overline{f}_h(x_{N+1})`. -/
theorem optimal_containment_interval {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    -infDimWorstCaseBound H x c y P_w Γ_w Γ_f (-h) x_test ≤ ⟪h, f_tr x_test⟫_ℝ ∧
      ⟪h, f_tr x_test⟫_ℝ ≤ infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test := by
  have hmem := true_pair_mem_infDimFeasibleSet H hw hf hdata
  have hup : ⟪h, f_tr x_test⟫_ℝ ≤ infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test := by
    rw [infDimWorstCaseBound_def]
    exact le_csSup (bddAbove_infDim_image H h x_test hw hf hdata) ⟨(f_tr, w), hmem, rfl⟩
  have hlo : ⟪-h, f_tr x_test⟫_ℝ ≤ infDimWorstCaseBound H x c y P_w Γ_w Γ_f (-h) x_test := by
    rw [infDimWorstCaseBound_def]
    exact le_csSup (bddAbove_infDim_image H (-h) x_test hw hf hdata) ⟨(f_tr, w), hmem, rfl⟩
  rw [inner_neg_left] at hlo
  exact ⟨by linarith, hup⟩

/-- **Theorem 1(ii)** (`main.tex:403–435`):
Under Assumptions 1 and 2, the optimal worst-case uncertainty bound `\overline{f}_h(x_{N+1})`
equals the infimum of the GP-based dual bound `\overline{f}^σ_h(x_{N+1})` over all strictly
positive noise parameters `σ ∈ ℝ_{>0}^{n_con}`. -/
theorem infDimWorstCaseBound_eq_iInf_dualBound {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test =
      sInf { d : ℝ | ∃ σ : Fin n_con → ℝ, PosNoiseParams σ ∧
        d = dualBound H x c y P_w Γ_w Γ_f h x_test σ } := by
  obtain ⟨r, Φ, _, hPhi⟩ :=
    exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x_test))
  let S_sigma := { d : ℝ | ∃ σ : Fin n_con → ℝ, PosNoiseParams σ ∧
    d = dualBound H x c y P_w Γ_w Γ_f h x_test σ }
  let S_pos := { d : ℝ | ∃ (lam0 : ℝ) (lam : Fin n_con → ℝ),
    0 < lam0 ∧ (∀ j, 0 < lam j) ∧
    d = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam }
  have hS_sigma_ne : S_sigma.Nonempty :=
    ⟨dualBound H x c y P_w Γ_w Γ_f h x_test (fun _ ↦ 1),
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩⟩
  have hS_sigma_bdd : BddBelow S_sigma := by
    refine ⟨⟪h, f_tr x_test⟫_ℝ, ?_⟩
    rintro d ⟨σ, hσ, rfl⟩
    exact dualBound_ge_true H hw hf hdata h x_test hσ
  have hS_pos_ne : S_pos.Nonempty :=
    ⟨finDimDualFn c y P_w Γ_w Γ_f Φ h 1 (fun _ ↦ 1),
      1, (fun _ ↦ 1), zero_lt_one, (fun _ ↦ zero_lt_one), rfl⟩
  have hS_pos_bdd : BddBelow S_pos := by
    refine ⟨⟪h, f_tr x_test⟫_ℝ, ?_⟩
    rintro d ⟨lam0, lam, hlam0, hlam, rfl⟩
    let σ' : Fin n_con → ℝ := fun j ↦ Real.sqrt (lam0 / lam j)
    have hσ' : PosNoiseParams σ' := fun j ↦ Real.sqrt_pos.mpr (div_pos hlam0 (hlam j))
    have hlam_eq : lam = fun j ↦ lam0 * (σ' j)⁻¹ ^ 2 := by
      ext j
      have hsq : (σ' j) ^ 2 = lam0 / lam j :=
        Real.sq_sqrt (le_of_lt (div_pos hlam0 (hlam j)))
      rw [inv_pow, hsq]
      have hne : lam j ≠ 0 := ne_of_gt (hlam j)
      field_simp [hne]
    have hle := dualBound_le_dualFn_reparam H h x_test hw hf hdata hPhi hσ' hlam0
    rw [← hlam_eq] at hle
    exact (dualBound_ge_true H hw hf hdata h x_test hσ').trans hle
  have hfin_eq : infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test = sInf S_pos := by
    rw [← finDimWorstCaseBound_eq_infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test hPhi,
      ← sInf_dualFn_pos_eq_finDimWorstCaseBound H h x_test hw hf hdata hPhi]
  rw [hfin_eq]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_sigma_ne ?_
    rintro d ⟨σ, hσ, rfl⟩
    rw [← sInf_dualFn_reparam_eq_dualBound H x c y hw hf hdata h x_test hPhi hσ]
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro val ⟨lam0, hlam0, rfl⟩
    exact csInf_le hS_pos_bdd ⟨lam0, (fun j ↦ lam0 * (σ j)⁻¹ ^ 2), hlam0,
      (fun j ↦ mul_pos hlam0 (sq_pos_of_pos (inv_pos.mpr (hσ j)))), rfl⟩
  · refine le_csInf hS_pos_ne ?_
    rintro d ⟨lam0, lam, hlam0, hlam, rfl⟩
    let σ' : Fin n_con → ℝ := fun j ↦ Real.sqrt (lam0 / lam j)
    have hσ' : PosNoiseParams σ' := fun j ↦ Real.sqrt_pos.mpr (div_pos hlam0 (hlam j))
    have hlam_eq : lam = fun j ↦ lam0 * (σ' j)⁻¹ ^ 2 := by
      ext j
      have hsq : (σ' j) ^ 2 = lam0 / lam j :=
        Real.sq_sqrt (le_of_lt (div_pos hlam0 (hlam j)))
      rw [inv_pow, hsq]
      have hne : lam j ≠ 0 := ne_of_gt (hlam j)
      field_simp [hne]
    have hle := dualBound_le_dualFn_reparam H h x_test hw hf hdata hPhi hσ' hlam0
    rw [← hlam_eq] at hle
    exact (csInf_le hS_sigma_bdd ⟨σ', hσ', rfl⟩).trans hle

/-- Smoothness (Fréchet differentiability) of the GP-based dual bound
`σ ↦ \overline{f}^σ_h(x_{N+1})` at every strictly positive noise parameter vector
`σ₀ ∈ ℝ_{>0}^{n_con}` (`main.tex:403–435`). -/
theorem differentiableAt_dualBound {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ₀ : Fin n_con → ℝ} (hσ₀ : PosNoiseParams σ₀) :
    DifferentiableAt ℝ (dualBound H x c y P_w Γ_w Γ_f h x_test) σ₀ := by
  obtain ⟨r, Φ, _, hPhi⟩ :=
    exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x_test))
  have hmean_diff :
      DifferentiableAt ℝ (fun σ ↦ ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ) σ₀ := by
    simp only [gpPosteriorMean_def, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, mulVec, dotProduct, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun a _ ↦ ?_
    refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).mul (differentiableAt_const _)
    refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).mul (differentiableAt_const _)
    refine DifferentiableAt.const_mul ?_ _
    exact differentiableAt_gramMat_inv_entry H x c hw.2.1 hw.2.2.1 hσ₀ k j
  have hbeta_diff :
      DifferentiableAt ℝ (dualBeta H x c y P_w Γ_w Γ_f) σ₀ := by
    have hbeta_fn : dualBeta H x c y P_w Γ_w Γ_f = fun σ ↦
        Real.sqrt (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
          y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y)) := by
      ext σ
      rw [dualBeta_def]
    rw [hbeta_fn]
    refine DifferentiableAt.sqrt ?_ (ne_of_gt (dualBeta_sq_pos H x c y hw hf hdata hσ₀ hPhi))
    refine ((differentiableAt_const _).add ?_).sub ?_
    · refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have hid : DifferentiableAt ℝ (fun σ : Fin n_con → ℝ ↦ σ) σ₀ := differentiableAt_id
      have hsq_diff : DifferentiableAt ℝ (fun σ : Fin n_con → ℝ ↦ (σ j) ^ 2) σ₀ :=
        (differentiableAt_pi.mp hid j).pow 2
      have hsq_ne : (σ₀ j) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hσ₀ j))
      have hterm : (fun σ : Fin n_con → ℝ ↦ (Γ_w j) ^ 2 / (σ j) ^ 2) =
          fun σ ↦ (Γ_w j) ^ 2 * ((σ j) ^ 2)⁻¹ := by
        ext σ
        rw [div_eq_mul_inv]
      rw [hterm]
      exact (hsq_diff.inv hsq_ne).const_mul _
    · simp only [dotProduct, mulVec]
      refine DifferentiableAt.fun_sum fun i _ ↦ ?_
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      exact (differentiableAt_gramMat_inv_entry H x c hw.2.1 hw.2.2.1 hσ₀ i j).mul
        (differentiableAt_const _)
  let q : Fin r → ℝ := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
  have hcov_eq : ∀ {σ : Fin n_con → ℝ}, PosNoiseParams σ →
      h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp) =
        q ⬝ᵥ ((schurMat c P_w Φ σ)⁻¹ *ᵥ q) := by
    intro σ hσ
    rw [gpPosteriorCov_eq_testFeatureMat_mul H x c hw.2.1 hw.2.2.1 hσ x_test hPhi,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hcov_diff :
      DifferentiableAt ℝ (fun σ ↦ h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) σ₀ := by
    simp only [gpPosteriorCov_def, dotProduct, mulVec, Matrix.of_apply, Matrix.sub_apply,
      Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun a _ ↦ ?_
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_sum fun b _ ↦ ?_
    refine ((differentiableAt_const _).sub ?_).mul (differentiableAt_const _)
    refine DifferentiableAt.fun_sum fun p _ ↦ ?_
    refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).mul (differentiableAt_const _)
    refine (DifferentiableAt.fun_sum fun i _ ↦ ?_).mul (differentiableAt_const _)
    refine DifferentiableAt.const_mul ?_ _
    exact differentiableAt_gramMat_inv_entry H x c hw.2.1 hw.2.2.1 hσ₀ i j
  have hsqrt_cov_diff :
      DifferentiableAt ℝ (fun σ ↦
        Real.sqrt (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp))) σ₀ := by
    by_cases hq0 : q = 0
    · have hconst : (fun σ ↦
          Real.sqrt (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp))) =ᶠ[𝓝 σ₀]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_posNoiseParams.mem_nhds hσ₀] with σ hσ
        rw [hcov_eq hσ, hq0, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hconst
    · have hpos : 0 < h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ₀ x_test *ᵥ h.ofLp) := by
        rw [hcov_eq hσ₀]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp
          (schurMat_posDef c hw.2.1 hw.2.2.1 hσ₀).inv).2 hq0
      exact hcov_diff.sqrt (ne_of_gt hpos)
  have hbound_fn : dualBound H x c y P_w Γ_w Γ_f h x_test = fun σ ↦
      ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
        dualBeta H x c y P_w Γ_w Γ_f σ *
          Real.sqrt (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) := by
    ext σ
    rw [dualBound_def]
  rw [hbound_fn]
  exact hmean_diff.add (hbeta_diff.mul hsqrt_cov_diff)

/-- **Theorem 1(iii) — Invexity** (`main.tex:403–435`):
The dual upper bound `\overline{f}^σ_h(x_{N+1})` is invex on `ℝ_{>0}^{n_con}`: a strictly positive
parameter vector `σ⋆ ∈ ℝ_{>0}^{n_con}` is a global minimizer of `\overline{f}^σ_h(x_{N+1})` on
`ℝ_{>0}^{n_con}` if and only if its Fréchet derivative vanishes
(`fderiv ℝ (dualBound ...) σ⋆ = 0`). -/
theorem dualBound_invex_iff {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ_star : Fin n_con → ℝ} (hσ_star : PosNoiseParams σ_star) :
    (∀ σ : Fin n_con → ℝ, PosNoiseParams σ →
        dualBound H x c y P_w Γ_w Γ_f h x_test σ_star ≤
          dualBound H x c y P_w Γ_w Γ_f h x_test σ) ↔
      fderiv ℝ (dualBound H x c y P_w Γ_w Γ_f h x_test) σ_star = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (dualBound H x c y P_w Γ_w Γ_f h x_test) σ_star := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [isOpen_posNoiseParams.mem_nhds hσ_star] with σ hσ
      exact hmin σ hσ
    exact hloc.fderiv_eq_zero
  · intro hgrad σ hσ
    obtain ⟨r, Φ, _, hPhi⟩ :=
      exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x_test))
    let q : Fin r → ℝ := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
    have hcov_eq : ∀ {σ' : Fin n_con → ℝ}, PosNoiseParams σ' →
        h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ' x_test *ᵥ h.ofLp) =
          q ⬝ᵥ ((schurMat c P_w Φ σ')⁻¹ *ᵥ q) := by
      intro σ' hσ'
      rw [gpPosteriorCov_eq_testFeatureMat_mul H x c hw.2.1 hw.2.2.1 hσ' x_test hPhi,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    by_cases hq0 : q = 0
    · have hzero_all : ∀ {σ' : Fin n_con → ℝ}, PosNoiseParams σ' →
          dualBound H x c y P_w Γ_w Γ_f h x_test σ' = 0 := by
        intro σ' hσ'
        rw [dualBound_def,
          gpPosteriorMean_eq_testFeatureMat_mulVec H x c y hw.2.1 hw.2.2.1 hσ' x_test hPhi]
        have hmean0 : ⟪h, WithLp.toLp 2 (testFeatureMat Φ *ᵥ ((schurMat c P_w Φ σ')⁻¹ *ᵥ
            ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ') *ᵥ y)))⟫_ℝ = 0 := by
          have hin : ⟪h, WithLp.toLp 2 (testFeatureMat Φ *ᵥ ((schurMat c P_w Φ σ')⁻¹ *ᵥ
              ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ') *ᵥ y)))⟫_ℝ =
              q ⬝ᵥ ((schurMat c P_w Φ σ')⁻¹ *ᵥ
                ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ') *ᵥ y)) := by
            rw [PiLp.inner_apply]
            simp only [RCLike.inner_apply, RCLike.conj_to_real]
            dsimp only [q]
            rw [Matrix.mulVec_transpose]
            exact ((Matrix.dotProduct_mulVec h.ofLp (testFeatureMat Φ) _).symm.trans
              (dotProduct_comm _ _)).symm
          rw [hin, hq0, zero_dotProduct]
        rw [hmean0, hcov_eq hσ', hq0, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero,
          mul_zero, add_zero]
      rw [hzero_all hσ_star, hzero_all hσ]
    · set v_star := h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ_star x_test *ᵥ h.ofLp)
      set β_star := dualBeta H x c y P_w Γ_w Γ_f σ_star
      have hv_pos : 0 < v_star := by
        dsimp only [v_star]
        rw [hcov_eq hσ_star]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp
          (schurMat_posDef c hw.2.1 hw.2.2.1 hσ_star).inv).2 hq0
      have hβ_pos : 0 < β_star := dualBeta_pos H x c y hw hf hdata hσ_star hPhi
      set lam0_star := Real.sqrt v_star / (2 * β_star)
      have hlam0_star : 0 < lam0_star :=
        div_pos (Real.sqrt_pos.mpr hv_pos) (mul_pos two_pos hβ_pos)
      let lam_star : Fin n_con → ℝ := fun j ↦ lam0_star * (σ_star j)⁻¹ ^ 2
      have hlam_star : ∀ j, 0 < lam_star j := fun j ↦
        mul_pos hlam0_star (sq_pos_of_pos (inv_pos.mpr (hσ_star j)))
      let U : Set (ℝ × (Fin n_con → ℝ)) := { p | 0 < p.1 ∧ ∀ j, 0 < p.2 j }
      let F : ℝ × (Fin n_con → ℝ) → ℝ := fun p ↦ finDimDualFn c y P_w Γ_w Γ_f Φ h p.1 p.2
      have hU_open : IsOpen U := by
        have heq : U = { p : ℝ × (Fin n_con → ℝ) | 0 < p.1 } ∩
            ⋂ j : Fin n_con, { p : ℝ × (Fin n_con → ℝ) | 0 < p.2 j } := by
          ext p; simp [U]
        rw [heq]
        exact (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_iInter_of_finite fun j ↦
            isOpen_lt continuous_const ((continuous_apply j).comp continuous_snd))
      have hF_conv : ConvexOn ℝ U F := by
        refine ⟨?_, ?_⟩
        · rintro ⟨l0₁, l₁⟩ ⟨hl0₁, hl₁⟩ ⟨l0₂, l₂⟩ ⟨hl0₂, hl₂⟩ a b ha hb hab
          refine ⟨?_, fun j ↦ ?_⟩
          · by_cases ha0 : a = 0
            · rw [ha0, zero_add] at hab
              rw [ha0, hab, zero_smul, one_smul, zero_add]
              exact hl0₂
            · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hl0₁)
                (mul_nonneg hb hl0₂.le)
          · by_cases ha0 : a = 0
            · rw [ha0, zero_add] at hab
              rw [ha0, hab, zero_smul, one_smul, zero_add]
              exact hl₂ j
            · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hl₁ j))
                (mul_nonneg hb (hl₂ j).le)
        · rintro ⟨l0₁, l₁⟩ ⟨hl0₁, hl₁⟩ ⟨l0₂, l₂⟩ ⟨hl0₂, hl₂⟩ a b ha hb hab
          dsimp only [F]
          rw [finDimDualFn_def]
          refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨θ, rfl⟩
          dsimp only
          have hlin : finDimLagrangian c y P_w Γ_w Γ_f Φ h θ
              (a • (l0₁, l₁) + b • (l0₂, l₂)).1 (a • (l0₁, l₁) + b • (l0₂, l₂)).2 =
              a * finDimLagrangian c y P_w Γ_w Γ_f Φ h θ l0₁ l₁ +
                b * finDimLagrangian c y P_w Γ_w Γ_f Φ h θ l0₂ l₂ := by
            simp only [finDimLagrangian_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
              Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hsum :
                ∑ j : Fin n_con, (a * l₁ j + b * l₂ j) *
                  ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
                    (P_w j *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
                    (Γ_w j) ^ 2) =
                a * ∑ j : Fin n_con, l₁ j *
                  ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
                    (P_w j *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
                    (Γ_w j) ^ 2) +
                b * ∑ j : Fin n_con, l₂ j *
                  ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
                    (P_w j *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
                    (Γ_w j) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum]
            linear_combination -(h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) * hab
          rw [hlin, finDimDualFn_def, finDimDualFn_def]
          simp only [smul_eq_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (le_csSup (bddAbove_range_finDimLagrangian_of_pos c y
                hw.2.1 Γ_w Γ_f Φ h hl0₁ (fun j ↦ (hl₁ j).le)) ⟨θ, rfl⟩) ha)
            (mul_le_mul_of_nonneg_left
              (le_csSup (bddAbove_range_finDimLagrangian_of_pos c y
                hw.2.1 Γ_w Γ_f Φ h hl0₂ (fun j ↦ (hl₂ j).le)) ⟨θ, rfl⟩) hb)
      let ψ : ℝ × (Fin n_con → ℝ) → (Fin n_con → ℝ) := fun p j ↦ Real.sqrt (p.1 / p.2 j)
      have hψ_pos : ∀ p ∈ U, PosNoiseParams (ψ p) := fun p hp j ↦
        Real.sqrt_pos.mpr (div_pos hp.1 (hp.2 j))
      have hψ_star : ψ (lam0_star, lam_star) = σ_star := by
        ext j
        have hdiv : lam0_star / lam_star j = (σ_star j) ^ 2 := by
          dsimp only [lam_star]
          have hne : lam0_star ≠ 0 := ne_of_gt hlam0_star
          rw [inv_pow]
          field_simp [hne]
        simp only [ψ, hdiv, Real.sqrt_sq (le_of_lt (hσ_star j))]
      let M_fn : (Fin n_con → ℝ) → ℝ := fun σ' ↦ ⟪h, gpPosteriorMean H x c y P_w σ' x_test⟫_ℝ
      let V_fn : (Fin n_con → ℝ) → ℝ := fun σ' ↦
        h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ' x_test *ᵥ h.ofLp)
      let B_fn : (Fin n_con → ℝ) → ℝ := fun σ' ↦ (dualBeta H x c y P_w Γ_w Γ_f σ') ^ 2
      have hM_diff : DifferentiableAt ℝ M_fn σ_star := by
        simp only [M_fn, gpPosteriorMean_def, PiLp.inner_apply, RCLike.inner_apply,
          RCLike.conj_to_real, mulVec, dotProduct, Matrix.mul_apply]
        refine DifferentiableAt.fun_sum fun a _ ↦ ?_
        refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).mul (differentiableAt_const _)
        refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).mul (differentiableAt_const _)
        refine DifferentiableAt.const_mul ?_ _
        exact differentiableAt_gramMat_inv_entry H x c hw.2.1 hw.2.2.1 hσ_star k j
      have hV_diff : DifferentiableAt ℝ V_fn σ_star := by
        simp only [V_fn, gpPosteriorCov_def, dotProduct, mulVec, Matrix.of_apply,
          Matrix.sub_apply, Matrix.mul_apply]
        refine DifferentiableAt.fun_sum fun a _ ↦ ?_
        refine DifferentiableAt.const_mul ?_ _
        refine DifferentiableAt.fun_sum fun b _ ↦ ?_
        refine ((differentiableAt_const _).sub ?_).mul (differentiableAt_const _)
        refine DifferentiableAt.fun_sum fun p _ ↦ ?_
        refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).mul (differentiableAt_const _)
        refine (DifferentiableAt.fun_sum fun i _ ↦ ?_).mul (differentiableAt_const _)
        refine DifferentiableAt.const_mul ?_ _
        exact differentiableAt_gramMat_inv_entry H x c hw.2.1 hw.2.2.1 hσ_star i j
      have hB_eq : ∀ {σ' : Fin n_con → ℝ}, PosNoiseParams σ' →
          B_fn σ' = Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ' j) ^ 2 -
            y ⬝ᵥ ((gramMat H x c P_w σ')⁻¹ *ᵥ y) := by
        intro σ' hσ'
        dsimp only [B_fn]
        rw [dualBeta_def]
        exact Real.sq_sqrt (le_of_lt (dualBeta_sq_pos H x c y hw hf hdata hσ' hPhi))
      have hB_diff : DifferentiableAt ℝ B_fn σ_star := by
        have heq_nhds : B_fn =ᶠ[𝓝 σ_star] fun σ' ↦
            Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ' j) ^ 2 -
              y ⬝ᵥ ((gramMat H x c P_w σ')⁻¹ *ᵥ y) := by
          filter_upwards [isOpen_posNoiseParams.mem_nhds hσ_star] with σ' hσ'
          exact hB_eq hσ'
        refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_nhds
        refine ((differentiableAt_const _).add ?_).sub ?_
        · refine DifferentiableAt.fun_sum fun j _ ↦ ?_
          have hid : DifferentiableAt ℝ (fun σ' : Fin n_con → ℝ ↦ σ') σ_star := differentiableAt_id
          have hsq_diff : DifferentiableAt ℝ (fun σ' : Fin n_con → ℝ ↦ (σ' j) ^ 2) σ_star :=
            (differentiableAt_pi.mp hid j).pow 2
          have hsq_ne : (σ_star j) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hσ_star j))
          have hterm : (fun σ' : Fin n_con → ℝ ↦ (Γ_w j) ^ 2 / (σ' j) ^ 2) =
              fun σ' ↦ (Γ_w j) ^ 2 * ((σ' j) ^ 2)⁻¹ := by
            ext σ'; rw [div_eq_mul_inv]
          rw [hterm]
          exact (hsq_diff.inv hsq_ne).const_mul _
        · simp only [dotProduct, mulVec]
          refine DifferentiableAt.fun_sum fun i _ ↦ ?_
          refine DifferentiableAt.const_mul ?_ _
          refine DifferentiableAt.fun_sum fun j _ ↦ ?_
          exact (differentiableAt_gramMat_inv_entry H x c hw.2.1 hw.2.2.1 hσ_star i j).mul
            (differentiableAt_const _)
      let H_star : (Fin n_con → ℝ) → ℝ := fun σ' ↦
        M_fn σ' + V_fn σ' / (4 * lam0_star) + lam0_star * B_fn σ'
      have hH_deriv : HasFDerivAt H_star (0 : (Fin n_con → ℝ) →L[ℝ] ℝ) σ_star := by
        have hdV_sqrt : HasFDerivAt (fun σ' ↦ Real.sqrt (V_fn σ'))
            ((1 / (2 * Real.sqrt v_star)) • fderiv ℝ V_fn σ_star) σ_star :=
          hV_diff.hasFDerivAt.sqrt (ne_of_gt hv_pos)
        have hsq : Real.sqrt (B_fn σ_star) = β_star := by
          change Real.sqrt (dualBeta H x c y P_w Γ_w Γ_f σ_star ^ 2) = β_star
          exact Real.sqrt_sq (by rw [dualBeta_def]; exact Real.sqrt_nonneg _)
        have hdB_sqrt : HasFDerivAt (fun σ' ↦ Real.sqrt (B_fn σ'))
            ((1 / (2 * β_star)) • fderiv ℝ B_fn σ_star) σ_star := by
          have h1 := hB_diff.hasFDerivAt.sqrt (ne_of_gt (sq_pos_of_pos hβ_pos))
          rwa [hsq] at h1
        have hbound_eq : dualBound H x c y P_w Γ_w Γ_f h x_test = fun σ' ↦
            M_fn σ' + Real.sqrt (B_fn σ') * Real.sqrt (V_fn σ') := by
          ext σ'
          rw [dualBound_def]
          dsimp only [M_fn, B_fn, V_fn]
          rw [Real.sqrt_sq (by rw [dualBeta_def]; exact Real.sqrt_nonneg _)]
        have hbound_has : HasFDerivAt (dualBound H x c y P_w Γ_w Γ_f h x_test)
            (fderiv ℝ M_fn σ_star +
              (Real.sqrt (B_fn σ_star) • ((1 / (2 * Real.sqrt v_star)) • fderiv ℝ V_fn σ_star) +
               Real.sqrt (V_fn σ_star) • ((1 / (2 * β_star)) • fderiv ℝ B_fn σ_star))) σ_star := by
          rw [hbound_eq]
          exact hM_diff.hasFDerivAt.add (hdB_sqrt.mul hdV_sqrt)
        have hbound_fderiv := hbound_has.fderiv
        rw [hgrad] at hbound_fderiv
        have hH_has : HasFDerivAt H_star
            (fderiv ℝ M_fn σ_star +
              ((4 * lam0_star)⁻¹ • fderiv ℝ V_fn σ_star +
               lam0_star • fderiv ℝ B_fn σ_star)) σ_star := by
          have hV_term : HasFDerivAt (fun σ' ↦ V_fn σ' / (4 * lam0_star))
              ((4 * lam0_star)⁻¹ • fderiv ℝ V_fn σ_star) σ_star := by
            have heq : (fun σ' ↦ V_fn σ' / (4 * lam0_star)) =
                fun σ' ↦ (4 * lam0_star)⁻¹ * V_fn σ' := by
              ext σ'; rw [div_eq_mul_inv, mul_comm]
            rw [heq]
            exact hV_diff.hasFDerivAt.const_mul _
          have hraw := (hM_diff.hasFDerivAt.add hV_term).add
            (hB_diff.hasFDerivAt.const_mul lam0_star)
          convert hraw using 1
          exact (add_assoc (fderiv ℝ M_fn σ_star) ((4 * lam0_star)⁻¹ • fderiv ℝ V_fn σ_star)
            (lam0_star • fderiv ℝ B_fn σ_star)).symm
        have hcoeffV : (4 * lam0_star)⁻¹ =
            Real.sqrt (B_fn σ_star) * (1 / (2 * Real.sqrt v_star)) := by
          rw [hsq]
          dsimp only [lam0_star]
          have hv_ne : Real.sqrt v_star ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
          have hβ_ne : β_star ≠ 0 := ne_of_gt hβ_pos
          field_simp [hv_ne, hβ_ne]
          norm_num
        have hcoeffB : lam0_star = Real.sqrt (V_fn σ_star) * (1 / (2 * β_star)) := by
          dsimp only [lam0_star, V_fn]
          ring
        rw [hcoeffV, hcoeffB, mul_smul, mul_smul, ← hbound_fderiv] at hH_has
        exact hH_has
      have hψ_diff : DifferentiableAt ℝ ψ (lam0_star, lam_star) := by
        rw [differentiableAt_pi]
        intro j
        have hp1 : DifferentiableAt ℝ (fun p : ℝ × (Fin n_con → ℝ) ↦ p.1) (lam0_star, lam_star) :=
          differentiableAt_fst (p := (lam0_star, lam_star))
        have hp2 : DifferentiableAt ℝ (fun p : ℝ × (Fin n_con → ℝ) ↦ p.2 j) (lam0_star, lam_star) :=
          differentiableAt_pi.mp (differentiableAt_snd (p := (lam0_star, lam_star))) j
        have hdiv : DifferentiableAt ℝ (fun p : ℝ × (Fin n_con → ℝ) ↦ p.1 / p.2 j)
            (lam0_star, lam_star) := by
          simp_rw [div_eq_mul_inv]
          have hinv2 : DifferentiableAt ℝ (fun p : ℝ × (Fin n_con → ℝ) ↦ (p.2 j)⁻¹)
              (lam0_star, lam_star) :=
            (differentiableAt_inv (𝕜 := ℝ) (ne_of_gt (hlam_star j))).comp
              (lam0_star, lam_star) hp2
          exact DifferentiableAt.mul (𝕜 := ℝ) hp1 hinv2
        exact ⟨_, hdiv.hasFDerivAt.sqrt (ne_of_gt (div_pos hlam0_star (hlam_star j)))⟩
      have hH_comp : HasFDerivAt (fun p ↦ H_star (ψ p))
          (0 : (ℝ × (Fin n_con → ℝ)) →L[ℝ] ℝ) (lam0_star, lam_star) := by
        have h1 := hH_deriv
        rw [← hψ_star] at h1
        have hc := h1.comp (lam0_star, lam_star) hψ_diff.hasFDerivAt
        rwa [ContinuousLinearMap.zero_comp] at hc
      have hV_comp_diff : DifferentiableAt ℝ (fun p ↦ V_fn (ψ p)) (lam0_star, lam_star) := by
        have h1 := hV_diff
        rw [← hψ_star] at h1
        exact h1.comp (lam0_star, lam_star) hψ_diff
      have hB_comp_diff : DifferentiableAt ℝ (fun p ↦ B_fn (ψ p)) (lam0_star, lam_star) := by
        have h1 := hB_diff
        rw [← hψ_star] at h1
        exact h1.comp (lam0_star, lam_star) hψ_diff
      let R_fn : ℝ × (Fin n_con → ℝ) → ℝ := fun p ↦
        V_fn (ψ p) * ((4 * p.1)⁻¹ - (4 * lam0_star)⁻¹) + (p.1 - lam0_star) * B_fn (ψ p)
      have hR_deriv : HasFDerivAt R_fn
          (0 : (ℝ × (Fin n_con → ℝ)) →L[ℝ] ℝ) (lam0_star, lam_star) := by
        have hp1 : HasFDerivAt (fun p : ℝ × (Fin n_con → ℝ) ↦ p.1)
            (ContinuousLinearMap.fst ℝ ℝ (Fin n_con → ℝ)) (lam0_star, lam_star) :=
          hasFDerivAt_fst
        have hg1 : HasFDerivAt (fun p : ℝ × (Fin n_con → ℝ) ↦ (4 * p.1)⁻¹ - (4 * lam0_star)⁻¹)
            ((-((4 * lam0_star) ^ 2)⁻¹ * 4) • ContinuousLinearMap.fst ℝ ℝ (Fin n_con → ℝ))
            (lam0_star, lam_star) := by
          have h4p : HasFDerivAt (fun p : ℝ × (Fin n_con → ℝ) ↦ 4 * p.1)
              ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (Fin n_con → ℝ)) (lam0_star, lam_star) :=
            hp1.const_mul 4
          have hinv :=
            ((hasDerivAt_inv (mul_ne_zero four_ne_zero (ne_of_gt hlam0_star))).comp_hasFDerivAt
              (lam0_star, lam_star) h4p).sub_const (4 * lam0_star)⁻¹
          convert hinv using 1
          · rfl
          · rw [smul_smul]
        have hg2 : HasFDerivAt (fun p : ℝ × (Fin n_con → ℝ) ↦ p.1 - lam0_star)
            (ContinuousLinearMap.fst ℝ ℝ (Fin n_con → ℝ)) (lam0_star, lam_star) :=
          hp1.sub_const lam0_star
        have hprod1 := hV_comp_diff.hasFDerivAt.mul hg1
        have hprod2 := hg2.mul hB_comp_diff.hasFDerivAt
        have hsum := hprod1.add hprod2
        convert hsum using 1
        simp only [hψ_star, sub_self, zero_smul, add_zero, zero_add, smul_smul, ← add_smul]
        have hcoeff0 : V_fn σ_star * (-((4 * lam0_star) ^ 2)⁻¹ * 4) + B_fn σ_star = 0 := by
          have hV_val : V_fn σ_star = v_star := rfl
          have hB_val : B_fn σ_star = β_star ^ 2 := rfl
          rw [hV_val, hB_val]
          dsimp only [lam0_star]
          have hv_ne : Real.sqrt v_star ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
          have hβ_ne : β_star ≠ 0 := ne_of_gt hβ_pos
          have hsq_v : Real.sqrt v_star ^ 2 = v_star := Real.sq_sqrt hv_pos.le
          field_simp [hv_ne, hβ_ne]
          nlinarith [hsq_v]
        rw [hcoeff0, zero_smul]
      have hF_deriv : HasFDerivAt F
          (0 : (ℝ × (Fin n_con → ℝ)) →L[ℝ] ℝ) (lam0_star, lam_star) := by
        have heq_nhds : F =ᶠ[𝓝 (lam0_star, lam_star)] fun p ↦ H_star (ψ p) + R_fn p := by
          filter_upwards [hU_open.mem_nhds ⟨hlam0_star, hlam_star⟩] with p hp
          dsimp only [F, H_star, R_fn, M_fn, V_fn, B_fn]
          rw [dualFn_eq_closedForm H x c y hw hf hdata h x_test hPhi hp.1 hp.2]
          dsimp only [ψ]
          ring
        have htot := hH_comp.add hR_deriv
        rw [add_zero] at htot
        exact htot.congr_of_eventuallyEq heq_nhds
      have hglobal_F := convexOn_global_min_of_hasFDerivAt_zero hF_conv
        ⟨hlam0_star, hlam_star⟩ hF_deriv
      have hF_star : F (lam0_star, lam_star) = dualBound H x c y P_w Γ_w Γ_f h x_test σ_star := by
        dsimp only [F]
        rw [dualFn_eq_closedForm H x c y hw hf hdata h x_test hPhi hlam0_star hlam_star]
        have hpsi_eq : (fun j ↦ Real.sqrt (lam0_star / lam_star j)) = σ_star := hψ_star
        rw [hpsi_eq, dualBound_def]
        dsimp only [lam0_star, v_star, β_star]
        have hv_ne : Real.sqrt v_star ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
        have hβ_ne : β_star ≠ 0 := ne_of_gt hβ_pos
        have hsq_v : Real.sqrt v_star ^ 2 = v_star := Real.sq_sqrt hv_pos.le
        dsimp only [v_star, β_star] at hv_ne hβ_ne hsq_v
        field_simp [hv_ne, hβ_ne]
        nlinarith [hsq_v]
      rw [← sInf_dualFn_reparam_eq_dualBound H x c y hw hf hdata h x_test hPhi hσ, ← hF_star]
      refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
      rintro val ⟨lam0, hlam0, rfl⟩
      exact hglobal_F (lam0, fun j ↦ lam0 * (σ j)⁻¹ ^ 2)
        ⟨hlam0, fun j ↦ mul_pos hlam0 (sq_pos_of_pos (inv_pos.mpr (hσ j)))⟩

/-- **Theorem 1(iii) — Coordinate partial-derivative form** (`main.tex:403–435`):
A strictly positive parameter vector `σ⋆ ∈ ℝ_{>0}^{n_con}` is a global minimizer of
`\overline{f}^σ_h(x_{N+1})` on `ℝ_{>0}^{n_con}` if and only if every coordinate partial derivative
`∂/∂σ_j \overline{f}^σ_h(x_{N+1})|_{σ = σ⋆}` vanishes. -/
theorem dualBound_invex_partial_iff {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ_star : Fin n_con → ℝ} (hσ_star : PosNoiseParams σ_star) :
    (∀ σ : Fin n_con → ℝ, PosNoiseParams σ →
        dualBound H x c y P_w Γ_w Γ_f h x_test σ_star ≤
          dualBound H x c y P_w Γ_w Γ_f h x_test σ) ↔
      ∀ j : Fin n_con,
        deriv (fun t : ℝ ↦
          dualBound H x c y P_w Γ_w Γ_f h x_test (Function.update σ_star j t))
          (σ_star j) = 0 := by
  rw [dualBound_invex_iff H hw hf hdata h x_test hσ_star]
  have hdiff := differentiableAt_dualBound H hw hf hdata h x_test hσ_star
  have hpart : ∀ j : Fin n_con,
      deriv (fun t : ℝ ↦
        dualBound H x c y P_w Γ_w Γ_f h x_test (Function.update σ_star j t)) (σ_star j) =
      fderiv ℝ (dualBound H x c y P_w Γ_w Γ_f h x_test) σ_star (Pi.single j (1 : ℝ)) := by
    intro j
    have hupd_eq : (fun t : ℝ ↦ Function.update σ_star j t) =
        fun t : ℝ ↦ σ_star + (t - σ_star j) • Pi.single j (1 : ℝ) := by
      ext t k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update, hkj]
    have hupd_deriv : HasDerivAt (fun t : ℝ ↦ Function.update σ_star j t)
        (Pi.single j (1 : ℝ)) (σ_star j) := by
      rw [hupd_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ t - σ_star j) 1 (σ_star j) :=
        (hasDerivAt_id (σ_star j)).sub_const (σ_star j)
      simpa using (h1.smul_const (Pi.single j (1 : ℝ))).const_add σ_star
    have hcomp : HasDerivAt (fun t : ℝ ↦
        dualBound H x c y P_w Γ_w Γ_f h x_test (Function.update σ_star j t))
        (fderiv ℝ (dualBound H x c y P_w Γ_w Γ_f h x_test) σ_star (Pi.single j (1 : ℝ)))
        (σ_star j) := by
      have hupd_self : Function.update σ_star j (σ_star j) = σ_star := by simp
      have hf' : HasFDerivAt (dualBound H x c y P_w Γ_w Γ_f h x_test)
          (fderiv ℝ (dualBound H x c y P_w Γ_w Γ_f h x_test) σ_star)
          (Function.update σ_star j (σ_star j)) := by
        simpa [hupd_self] using hdiff.hasFDerivAt
      exact hf'.comp_hasDerivAt (σ_star j) hupd_deriv
    exact hcomp.deriv
  constructor
  · intro hf0 j
    rw [hpart j, hf0, zero_apply]
  · intro hparts
    ext v
    have hv : v = ∑ j : Fin n_con, v j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, ← hpart j, hparts j, smul_zero]

/-- **Theorem 1(iii) — `VariationalAnalysis.IsDiffInvexOn` form** (`main.tex:403–435`):
The GP-based dual bound `σ ↦ \overline{f}^σ_h(x_{N+1})` is differentiably invex on the open
positive orthant `{ σ : Fin n_con → ℝ | PosNoiseParams σ }`. -/
theorem dualBound_isDiffInvexOn {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    VariationalAnalysis.IsDiffInvexOn { σ : Fin n_con → ℝ | PosNoiseParams σ }
      (dualBound H x c y P_w Γ_w Γ_f h x_test) := by
  rw [VariationalAnalysis.isDiffInvexOn_iff]
  refine ⟨fun σ hσ ↦ ?_, fun σ_star hσ_star hgrad σ hσ ↦ ?_⟩
  · exact (differentiableAt_dualBound H hw hf hdata h x_test hσ).differentiableWithinAt
  · exact (dualBound_invex_iff H hw hf hdata h x_test hσ_star).mpr hgrad σ hσ

end MainTheorem

/-! ### Corollary 1: Multivariate Ellipsoidal Uncertainty Bound -/

section MultivariateEllipsoid

variable {X : Type*} {N n_f n_con : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- **Corollary 1 (dual-ellipsoidal form, unconditional on posterior covariance)**
(`main.tex:472–479`):
For every direction `h ∈ ℝ^{n_f}` and every `σ ∈ ℝ_{>0}^{n_con}`,
`|hᵀ (f_tr(x_{N+1}) - f^μ_σ(x_{N+1}))| ≤ β_σ √(hᵀ Σ_\sigma(x_{N+1}) h)`. -/
theorem ellipsoidal_bound_dual {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    |⟪h, f_tr x_test - gpPosteriorMean H x c y P_w σ x_test⟫_ℝ| ≤
      dualBeta H x c y P_w Γ_w Γ_f σ *
        Real.sqrt (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) := by
  have hint := containment_interval H hw hf hdata h x_test hσ
  simp only [dualBound_def] at hint
  rw [inner_sub_right, abs_le]
  refine ⟨?_, ?_⟩
  · have hneg := hint.1
    have hneg_vec : (-h).ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ (-h).ofLp) =
        h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp) := by
      simp [WithLp.ofLp_neg, mulVec_neg, dotProduct_neg, neg_dotProduct]
    rw [inner_neg_left, hneg_vec] at hneg
    linarith
  · linarith [hint.2]

/-- **Corollary 1 (inverse-covariance Mahalanobis ellipsoid)**
(`main.tex:472–479`):
When the posterior covariance `\Sigma_\sigma(x_{N+1})` is positive definite (hence invertible),
the estimation error `d = f_tr(x_{N+1}) - f^μ_σ(x_{N+1})` lies inside the ellipsoid
`dᵀ (\Sigma_\sigma(x_{N+1}))⁻¹ d ≤ β_σ²`. Because `main.tex:472–479` omits an explicit
positive-definiteness/invertibility hypothesis on `\Sigma_\sigma(x_{N+1})` under PSD Assumption 2,
`hcov` makes this invertibility assumption explicit here. -/
theorem ellipsoidal_bound_inv_cov {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ)
    (hcov : (gpPosteriorCov H x c P_w σ x_test).PosDef) :
    let d := (f_tr x_test - gpPosteriorMean H x c y P_w σ x_test).ofLp
    d ⬝ᵥ ((gpPosteriorCov H x c P_w σ x_test)⁻¹ *ᵥ d) ≤
      (dualBeta H x c y P_w Γ_w Γ_f σ) ^ 2 := by
  intro d
  let S_cov := gpPosteriorCov H x c P_w σ x_test
  let h_vec : EuclideanSpace ℝ (Fin n_f) := WithLp.toLp 2 (S_cov⁻¹ *ᵥ d)
  have hbound := ellipsoidal_bound_dual H hw hf hdata h_vec x_test hσ
  have hS_mul_inv : S_cov * S_cov⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S_cov).mp hcov.isUnit)
  have hinner_eq : ⟪h_vec, f_tr x_test - gpPosteriorMean H x c y P_w σ x_test⟫_ℝ =
      d ⬝ᵥ (S_cov⁻¹ *ᵥ d) := by
    simp only [h_vec, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, dotProduct, d]
  have hquad_eq : h_vec.ofLp ⬝ᵥ (S_cov *ᵥ h_vec.ofLp) = d ⬝ᵥ (S_cov⁻¹ *ᵥ d) := by
    simp only [h_vec]
    rw [Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec, dotProduct_comm]
  have hquad_nn : 0 ≤ d ⬝ᵥ (S_cov⁻¹ *ᵥ d) := by
    simpa using hcov.inv.posSemidef.dotProduct_mulVec_nonneg d
  rw [hinner_eq, abs_of_nonneg hquad_nn] at hbound
  change d ⬝ᵥ (S_cov⁻¹ *ᵥ d) ≤ dualBeta H x c y P_w Γ_w Γ_f σ *
    Real.sqrt (h_vec.ofLp ⬝ᵥ (S_cov *ᵥ h_vec.ofLp)) at hbound
  rw [hquad_eq] at hbound
  have hsq_le : (d ⬝ᵥ (S_cov⁻¹ *ᵥ d)) ^ 2 ≤
      (dualBeta H x c y P_w Γ_w Γ_f σ * Real.sqrt (d ⬝ᵥ (S_cov⁻¹ *ᵥ d))) ^ 2 :=
    pow_le_pow_left₀ hquad_nn hbound 2
  rw [mul_pow, Real.sq_sqrt hquad_nn] at hsq_le
  by_cases hq0 : d ⬝ᵥ (S_cov⁻¹ *ᵥ d) = 0
  · rw [hq0]
    exact sq_nonneg _
  · have hq_pos : 0 < d ⬝ᵥ (S_cov⁻¹ *ᵥ d) := lt_of_le_of_ne hquad_nn (Ne.symm hq0)
    nlinarith

/-- **Corollary 1 (square-root Mahalanobis norm form)** (`main.tex:472–479`):
When `\Sigma_\sigma(x_{N+1})` is positive definite,
`‖f_tr(x_{N+1}) - f^μ_σ(x_{N+1})‖_{\Sigma_\sigma(x_{N+1})^{-1}} ≤ β_σ`. Because `main.tex:472–479`
omits an explicit positive-definiteness/invertibility hypothesis on `\Sigma_\sigma(x_{N+1})` under
PSD Assumption 2, `hcov` makes this invertibility assumption explicit here. -/
theorem ellipsoidal_bound_inv_cov_sqrt {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ)
    (hcov : (gpPosteriorCov H x c P_w σ x_test).PosDef) :
    let d := (f_tr x_test - gpPosteriorMean H x c y P_w σ x_test).ofLp
    Real.sqrt (d ⬝ᵥ ((gpPosteriorCov H x c P_w σ x_test)⁻¹ *ᵥ d)) ≤
      dualBeta H x c y P_w Γ_w Γ_f σ := by
  intro d
  have hsq := ellipsoidal_bound_inv_cov H hw hf hdata x_test hσ hcov
  have hβ_nn : 0 ≤ dualBeta H x c y P_w Γ_w Γ_f σ := by
    rw [dualBeta_def]
    exact Real.sqrt_nonneg _
  exact (Real.sqrt_le_iff).mpr ⟨hβ_nn, hsq⟩

/-- **Necessity of positive-definiteness of `\Sigma_\sigma(x_{N+1})` in Corollary 1**
(`main.tex:472–479`):
For a singular (e.g., identically zero) positive-semidefinite kernel, `\Sigma_\sigma(x_{N+1}) = 0`,
which is not positive definite (and not invertible in `GL_{n_f}(ℝ)` whenever `n_f ≥ 1`). -/
theorem gpPosteriorCov_zero_kernel_not_posDef {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {σ : Fin n_con → ℝ}
    (x_test : X) (hn : 0 < n_f)
    (hker_zero : ∀ (z₁ z₂ : X) (v : EuclideanSpace ℝ (Fin n_f)),
      RKHS.kernel H z₁ z₂ v = 0) :
    ¬ (gpPosteriorCov H x c P_w σ x_test).PosDef := by
  have hK_zero : ∀ {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X),
      kernelBlockMat H z₁ z₂ = 0 := by
    intro m₁ m₂ z₁ z₂
    ext p q
    simp [kernelBlockMat_apply, hker_zero]
  have hcov_zero : gpPosteriorCov H x c P_w σ x_test = 0 := by
    rw [gpPosteriorCov_def, hK_zero, hK_zero, hK_zero]
    ext a b
    simp
  rw [hcov_zero]
  intro hpd
  let v : Fin n_f → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congr_fun hv0 ⟨0, hn⟩
    simp [v] at h0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv_ne
  simp at hpos

end MultivariateEllipsoid

end Papers.arxiv_2603_16481

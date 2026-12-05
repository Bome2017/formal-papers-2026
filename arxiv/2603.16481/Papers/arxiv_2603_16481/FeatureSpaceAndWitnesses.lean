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

public import Papers.arxiv_2603_16481.MainResults

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Finite-Dimensional Feature Spaces, Concrete Joint Witness, and Formalization Notes

This module formalizes:

- **General finite-dimensional feature spaces** (Section IV-C, `main.tex:680–687`): for any
  feature map `Φ : X → Matrix (Fin n_f) (Fin r) ℝ` without any injectivity assumption, the
  orthogonal complement `(ker (θ ↦ (x ↦ Φ(x) θ)))ᗮ ⊆ EuclideanSpace ℝ (Fin r)` forms a canonical
  RKHS with matrix-valued reproducing kernel `k(x, x') = Φ(x) Φ(x')ᵀ` (`main.tex:681`), to which
  Theorem 1(i) specializes directly by orthogonal projection.
- **Concrete non-degenerate intended-domain joint witnesses** (`n_f = 2`, `N = 2`, `n_con = 2`):
  simultaneous satisfiability of `BoundedNoiseAssump`, `RKHSNormAssump`, `DataConsistent`, and
  `PosNoiseParams` on both a 2-output `Bool` RKHS (`concrete_multivariate_witness`) and a
  position-dependent matrix-valued kernel on `EuclideanSpace ℝ (Fin 1)`
  (`concrete_euclidean_witness`), the latter also inhabiting positive definiteness of
  `gpPosteriorCov` and verifying Corollary 1 (`ellipsoidal_bound_inv_cov_sqrt`).
- **Concrete joint-assumption counterexamples** for Formalization Notes under standard Lean
  axioms:
  1. `corollary1_singular_cov_counterexample`: a non-zero positive-semidefinite matrix-valued
     kernel satisfying all standing assumptions whose posterior covariance `Σ_σ(x_{N+1})` is
     singular (`det = 0`, non-unit, non-positive-definite) (`main.tex:472–479` omits an explicit
     positive-definiteness/invertibility hypothesis on `Σ_σ(x_{N+1})` under PSD Assumption 2).
  2. `scharnhorstDualObj_missing_h_counterexample`: a joint-assumption witness showing that the
     literal printed equation (`\label{eq:dual_scharnhorst}`, `main.tex:565–570`, with PD kernel
     note at `main.tex:563`) omitting the direction vector `h` has infimum `≥ 3/2`, disagreeing
     with `infDimWorstCaseBound = -1/2`.
-/

public section

open InnerProductSpace Matrix Set
open scoped ComplexOrder

namespace Papers.arxiv_2603_16481

/-! ### General Finite-Dimensional Feature Spaces (Section IV-C) -/

noncomputable section FiniteDimFeatureMap

variable {X : Type*} {N n_f n_con r : ℕ}

/-- Continuous linear evaluation operator `θ ↦ (x ↦ Φ(x) θ)` on `EuclideanSpace ℝ (Fin r)`
for a feature map `Φ : X → ℝ^{n_f × r}` (Section IV-C, `main.tex:680–687`). -/
@[expose] def featureMapCoeCLM (Φ : X → Matrix (Fin n_f) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] (X → EuclideanSpace ℝ (Fin n_f)) :=
  ContinuousLinearMap.pi fun x ↦
    ({ toFun := fun θ : EuclideanSpace ℝ (Fin r) ↦ WithLp.toLp 2 (Φ x *ᵥ θ.ofLp)
       map_add' := fun θ₁ θ₂ ↦ by ext a; simp [Matrix.mulVec_add]
       map_smul' := fun c θ ↦ by ext a; simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_f)).toContinuousLinearMap

/-- Pointwise evaluation of `featureMapCoeCLM`. -/
@[simp] theorem featureMapCoeCLM_apply (Φ : X → Matrix (Fin n_f) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (x : X) :
    featureMapCoeCLM Φ θ x = WithLp.toLp 2 (Φ x *ᵥ θ.ofLp) :=
  rfl

/-- Canonical RKHS subspace `(ker (θ ↦ (x ↦ Φ(x) θ)))ᗮ ⊆ EuclideanSpace ℝ (Fin r)` associated to
an arbitrary feature map `Φ : X → ℝ^{n_f × r}` (Section IV-C, `main.tex:680–687`). Quotienting out
the kernel by passing to its orthogonal complement gives an injective evaluation map without any
injectivity assumption on `Φ`. -/
@[expose] def featureMapRKHS (Φ : X → Matrix (Fin n_f) (Fin r) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  (LinearMap.ker (featureMapCoeCLM Φ).toLinearMap)ᗮ

/-- `RKHS` instance on `featureMapRKHS Φ` induced by an arbitrary feature map
`Φ : X → ℝ^{n_f × r}` with no injectivity hypothesis (Section IV-C, `main.tex:680–687`). -/
@[expose, instance_reducible] def instRKHSFeatureMap (Φ : X → Matrix (Fin n_f) (Fin r) ℝ) :
    RKHS ℝ (featureMapRKHS Φ) X (EuclideanSpace ℝ (Fin n_f)) where
  coeCLM := (featureMapCoeCLM Φ).comp (featureMapRKHS Φ).subtypeL
  coeCLM_injective := by
    intro θ₁ θ₂ h12
    have hker : θ₁.1 - θ₂.1 ∈ LinearMap.ker (featureMapCoeCLM Φ).toLinearMap := by
      rw [LinearMap.mem_ker]
      change featureMapCoeCLM Φ (θ₁.1 - θ₂.1) = 0
      rw [map_sub, sub_eq_zero]
      exact h12
    have horth : θ₁.1 - θ₂.1 ∈ (LinearMap.ker (featureMapCoeCLM Φ).toLinearMap)ᗮ :=
      (featureMapRKHS Φ).sub_mem θ₁.2 θ₂.2
    have hinner : ⟪θ₁.1 - θ₂.1, θ₁.1 - θ₂.1⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp horth _ hker
    have hsub : θ₁.1 - θ₂.1 = 0 := inner_self_eq_zero.mp hinner
    exact Subtype.ext (sub_eq_zero.mp hsub)

private theorem featureMap_adjoint_inner (Φ : X → Matrix (Fin n_f) (Fin r) ℝ)
    (z : X) (u : EuclideanSpace ℝ (Fin n_f)) (θ : EuclideanSpace ℝ (Fin r)) :
    ⟪WithLp.toLp 2 ((Φ z)ᵀ *ᵥ u.ofLp), θ⟫_ℝ = ⟪u, featureMapCoeCLM Φ θ z⟫_ℝ := by
  simp only [featureMapCoeCLM_apply, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, mulVec, dotProduct, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem featureMap_transpose_mem_rkhs (Φ : X → Matrix (Fin n_f) (Fin r) ℝ)
    (z : X) (u : EuclideanSpace ℝ (Fin n_f)) :
    WithLp.toLp 2 ((Φ z)ᵀ *ᵥ u.ofLp) ∈ featureMapRKHS Φ := by
  rw [featureMapRKHS, Submodule.mem_orthogonal]
  intro θ hθ
  rw [real_inner_comm, featureMap_adjoint_inner]
  have hθ0 : featureMapCoeCLM Φ θ = 0 := LinearMap.mem_ker.mp hθ
  rw [hθ0]
  simp

/-- Reproducing kernel of `instRKHSFeatureMap Φ` equals the finite-dimensional feature kernel
`k(x, x') = Φ(x) Φ(x')ᵀ` (`main.tex:681`), without any injectivity assumption on `Φ`. -/
theorem rkhsKernel_featureMap (Φ : X → Matrix (Fin n_f) (Fin r) ℝ)
    (x x' : X) (v : EuclideanSpace ℝ (Fin n_f)) :
    @RKHS.kernel ℝ _ X (EuclideanSpace ℝ (Fin n_f)) _ _ (featureMapRKHS Φ) _ _
      (instRKHSFeatureMap Φ) _ _ x x' v =
      WithLp.toLp 2 ((Φ x * (Φ x')ᵀ) *ᵥ v.ofLp) := by
  let _ : RKHS ℝ (featureMapRKHS Φ) X (EuclideanSpace ℝ (Fin n_f)) := instRKHSFeatureMap Φ
  have hkerFun : ∀ (z : X) (u : EuclideanSpace ℝ (Fin n_f)),
      RKHS.kerFun (featureMapRKHS Φ) z u =
        ⟨WithLp.toLp 2 ((Φ z)ᵀ *ᵥ u.ofLp), featureMap_transpose_mem_rkhs Φ z u⟩ := by
    intro z u
    refine ext_inner_right ℝ fun θ ↦ ?_
    rw [RKHS.kerFun_inner]
    change ⟪u, featureMapCoeCLM Φ θ.1 z⟫_ℝ = ⟪WithLp.toLp 2 ((Φ z)ᵀ *ᵥ u.ofLp), θ.1⟫_ℝ
    exact (featureMap_adjoint_inner Φ z u θ.1).symm
  ext a
  have hinner : ⟪EuclideanSpace.single a (1 : ℝ),
      RKHS.kernel (featureMapRKHS Φ) x x' v⟫_ℝ =
      ⟪EuclideanSpace.single a (1 : ℝ),
        WithLp.toLp 2 ((Φ x * (Φ x')ᵀ) *ᵥ v.ofLp)⟫_ℝ := by
    rw [real_inner_comm, RKHS.kernel_inner, hkerFun, hkerFun]
    change ⟪WithLp.toLp 2 ((Φ x')ᵀ *ᵥ v.ofLp),
        WithLp.toLp 2 ((Φ x)ᵀ *ᵥ (EuclideanSpace.single a (1 : ℝ)).ofLp)⟫_ℝ = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
    calc ∑ k : Fin r,
          (∑ c : Fin n_f, Φ x c k * (EuclideanSpace.single a (1 : ℝ)).ofLp c) *
            (∑ b : Fin n_f, Φ x' b k * v.ofLp b)
        = ∑ k : Fin r, ∑ c : Fin n_f, ∑ b : Fin n_f,
            (Φ x c k * Φ x' b k) * v.ofLp b * (EuclideanSpace.single a (1 : ℝ)).ofLp c := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ c : Fin n_f, ∑ b : Fin n_f, ∑ k : Fin r,
            (Φ x c k * Φ x' b k) * v.ofLp b * (EuclideanSpace.single a (1 : ℝ)).ofLp c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : Fin n_f,
            (∑ b : Fin n_f, (∑ k : Fin r, Φ x c k * Φ x' b k) * v.ofLp b) *
              (EuclideanSpace.single a (1 : ℝ)).ofLp c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
  simpa [PiLp.inner_apply, EuclideanSpace.single] using hinner

/-- **Finite-dimensional linear regression specialization** (Section IV-C, `main.tex:680–687`):
For any feature map `Φ : X → ℝ^{n_f × r}` (without any injectivity hypothesis), any parameter
vector `θ_tr` with `‖θ_tr‖₂ < Γ_f`, and measurements `y_i = c_iᵀ Φ(x_i) θ_tr + w_i` subject to
`BoundedNoiseAssump`, Theorem 1(i) specializes directly to the feature-space dual bound. -/
theorem dualBound_ge_true_featureMap (Φ : X → Matrix (Fin n_f) (Fin r) ℝ)
    {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {θ_tr : EuclideanSpace ℝ (Fin r)} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w)
    (hθ : RKHSNormAssump (EuclideanSpace ℝ (Fin r)) Γ_f θ_tr)
    (hdata : ∀ i : Fin N, y i = ⟪c i, WithLp.toLp 2 (Φ (x i) *ᵥ θ_tr.ofLp)⟫_ℝ + w i)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    ⟪h, WithLp.toLp 2 (Φ x_test *ᵥ θ_tr.ofLp)⟫_ℝ ≤
      @dualBound X N n_f n_con (featureMapRKHS Φ) _ _ _
        (instRKHSFeatureMap Φ) x c y P_w Γ_w Γ_f h x_test σ := by
  let _ : RKHS ℝ (featureMapRKHS Φ) X (EuclideanSpace ℝ (Fin n_f)) := instRKHSFeatureMap Φ
  let f_tr : featureMapRKHS Φ := (featureMapRKHS Φ).orthogonalProjectionOnto θ_tr
  have hsub_ker : θ_tr - (f_tr : EuclideanSpace ℝ (Fin r)) ∈
      LinearMap.ker (featureMapCoeCLM Φ).toLinearMap := by
    have hmem : θ_tr - (f_tr : EuclideanSpace ℝ (Fin r)) ∈ (featureMapRKHS Φ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal θ_tr
    change θ_tr - (f_tr : EuclideanSpace ℝ (Fin r)) ∈
      ((LinearMap.ker (featureMapCoeCLM Φ).toLinearMap)ᗮ)ᗮ at hmem
    rw [Submodule.orthogonal_orthogonal] at hmem
    exact hmem
  have heval : ∀ z : X,
      featureMapCoeCLM Φ f_tr.1 z = WithLp.toLp 2 (Φ z *ᵥ θ_tr.ofLp) := by
    intro z
    have h0 : featureMapCoeCLM Φ (θ_tr - f_tr.1) = 0 := LinearMap.mem_ker.mp hsub_ker
    rw [map_sub, sub_eq_zero] at h0
    rw [← h0, featureMapCoeCLM_apply]
  have hf : RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr := by
    refine ⟨hθ.1, ?_⟩
    exact lt_of_le_of_lt ((featureMapRKHS Φ).norm_orthogonalProjectionOnto_apply_le θ_tr) hθ.2
  have hdata' : DataConsistent (featureMapRKHS Φ) x c y f_tr w := by
    intro i
    change y i = ⟪c i, featureMapCoeCLM Φ f_tr.1 (x i)⟫_ℝ + w i
    rw [heval (x i)]
    exact hdata i
  have hbound := dualBound_ge_true (featureMapRKHS Φ) hw hf hdata' h x_test hσ
  change ⟪h, featureMapCoeCLM Φ f_tr.1 x_test⟫_ℝ ≤ _ at hbound
  rw [heval x_test] at hbound
  exact hbound

end FiniteDimFeatureMap

/-! ### Concrete Non-Degenerate Intended-Domain Joint Witness -/

noncomputable section ConcreteWitness

/-- Finite-dimensional 2-output RKHS `H = EuclideanSpace ℝ (Fin 2)` over `X = Bool` with
position-dependent scaling `(f true) = f` and `(f false)_a = (a + 1) f_a`, inducing a
non-trivial matrix-valued kernel (`k(true, true) = I₂`, `k(true, false) = diag(1, 2)`,
`k(false, false) = diag(1, 4)`). -/
@[expose] def twoOutputBoolCoeCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] Bool → EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun f b ↦ if b then f else WithLp.toLp 2 fun a : Fin 2 ↦ ((a : ℕ) + 1 : ℝ) * f.ofLp a
      map_add' := fun f g ↦ by
        ext b a
        cases b
        · simp; ring
        · simp
      map_smul' := fun r f ↦ by
        ext b a
        cases b <;> simp [mul_left_comm] }
    2
    (fun f ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        have hsum_le :
            (∑ a : Fin 2, ‖((a : ℕ) + 1 : ℝ) * f.ofLp a‖ ^ 2) ≤
              4 * ∑ a : Fin 2, ‖f.ofLp a‖ ^ 2 := by
          simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
            zero_add, one_mul, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (f.ofLp 0), sq_nonneg (f.ofLp 1)]
        calc Real.sqrt (∑ a : Fin 2, ‖((a : ℕ) + 1 : ℝ) * f.ofLp a‖ ^ 2)
            ≤ Real.sqrt (4 * ∑ a : Fin 2, ‖f.ofLp a‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = 2 * Real.sqrt (∑ a : Fin 2, ‖f.ofLp a‖ ^ 2) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num)]
      · simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith [norm_nonneg f])

/-- `RKHS` instance for the 2-output finite-dimensional feature space over `Bool`. -/
@[expose, instance_reducible] def instRKHSConcreteTwoOutput :
    RKHS ℝ (EuclideanSpace ℝ (Fin 2)) Bool (EuclideanSpace ℝ (Fin 2)) where
  coeCLM := twoOutputBoolCoeCLM
  coeCLM_injective := by
    intro f g hfg
    have htrue := congr_fun hfg true
    simpa [twoOutputBoolCoeCLM] using htrue

attribute [local instance] instRKHSConcreteTwoOutput

/-- **Concrete non-degenerate intended-domain joint witness** (`n_f = 2`, `N = 2`, `n_con = 2`):
Demonstrates simultaneous satisfiability of `BoundedNoiseAssump`, `RKHSNormAssump`,
`DataConsistent`, and `PosNoiseParams` for a non-trivial 2-output RKHS with coupled ellipsoidal
noise constraints, and verifies that Theorem 1(i) (`dualBound_ge_true`) holds non-vacuously. -/
theorem concrete_multivariate_witness :
    let x : Fin 2 → Bool := ![true, false]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
    let f_tr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 3 : ℝ)]
    let w : Fin 2 → ℝ := ![(1 / 5 : ℝ), (-1 / 5 : ℝ)]
    let y : Fin 2 → ℝ := fun i ↦ ⟪c i, (twoOutputBoolCoeCLM f_tr) (x i)⟫_ℝ + w i
    let P_w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)], Matrix.diagonal ![(1 / 2 : ℝ), (1 : ℝ)]]
    let Γ_w : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
    let Γ_f : ℝ := 1
    let σ : Fin 2 → ℝ := ![(1 : ℝ), (1 : ℝ)]
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
    BoundedNoiseAssump P_w Γ_w w ∧
      RKHSNormAssump (EuclideanSpace ℝ (Fin 2)) Γ_f f_tr ∧
      DataConsistent (EuclideanSpace ℝ (Fin 2)) x c y f_tr w ∧
      PosNoiseParams σ ∧
      ⟪h, (twoOutputBoolCoeCLM f_tr) true⟫_ℝ ≤
        dualBound (EuclideanSpace ℝ (Fin 2)) x c y P_w Γ_w Γ_f h true σ := by
  intro x c f_tr w y P_w Γ_w Γ_f σ h
  have hpsd : ∀ j : Fin 2, (P_w j).PosSemidef := by
    intro j
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b
      fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [P_w]
    · fin_cases j <;> simp [P_w, dotProduct, mulVec, Fin.sum_univ_two] <;>
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hpd : (∑ j : Fin 2, P_w j).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [P_w, Fin.sum_univ_two]
    · have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hv
        ext i
        fin_cases i <;> simp [h_all]
      simp only [star_trivial, Fin.sum_univ_two, dotProduct, mulVec, P_w,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      rcases hv_ne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hw : BoundedNoiseAssump P_w Γ_w w := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [Γ_w], hpsd, hpd, fun j ↦ ?_⟩
    fin_cases j <;> simp [P_w, Γ_w, w, dotProduct, mulVec, Fin.sum_univ_two] <;> norm_num
  have hf : RKHSNormAssump (EuclideanSpace ℝ (Fin 2)) Γ_f f_tr := by
    refine ⟨by norm_num [Γ_f], ?_⟩
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 2, ‖f_tr.ofLp i‖ ^ 2) < 1 := by
      simp [f_tr, Fin.sum_univ_two]
      norm_num
    calc Real.sqrt (∑ i : Fin 2, ‖f_tr.ofLp i‖ ^ 2)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
      _ = 1 := Real.sqrt_one
  have hdata : DataConsistent (EuclideanSpace ℝ (Fin 2)) x c y f_tr w := fun _ ↦ rfl
  have hσ : PosNoiseParams σ := fun j ↦ by fin_cases j <;> norm_num [σ]
  exact ⟨hw, hf, hdata, hσ,
    dualBound_ge_true (EuclideanSpace ℝ (Fin 2)) hw hf hdata h true hσ⟩

attribute [local instance] instRKHSFeatureMap

/-- **Concrete intended-domain joint witness on `EuclideanSpace ℝ (Fin 1)`**
(`n_f = 2`, `N = 2`, `n_con = 2`): Using the position-dependent matrix feature map
`Φ(z) = [[1, z₀], [0, 1]]`, simultaneously inhabits `BoundedNoiseAssump`, `RKHSNormAssump`,
`DataConsistent`, `PosNoiseParams`, and positive definiteness of `gpPosteriorCov`, verifying
that Theorem 1(i) (`dualBound_ge_true`) and Corollary 1 (`ellipsoidal_bound_inv_cov_sqrt`)
both hold non-vacuously on `EuclideanSpace ℝ (Fin 1)`. -/
theorem concrete_euclidean_witness :
    let Φ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z ↦ Matrix.of ![![(1 : ℝ), z.ofLp 0], ![0, 1]]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![(1 : ℝ)]]
    let x_test : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
    let θ_tr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 3 : ℝ), (1 / 4 : ℝ)]
    let f_tr : featureMapRKHS Φ := (featureMapRKHS Φ).orthogonalProjectionOnto θ_tr
    let w : Fin 2 → ℝ := ![(1 / 5 : ℝ), (-1 / 5 : ℝ)]
    let y : Fin 2 → ℝ := fun i ↦ ⟪c i, (featureMapCoeCLM Φ f_tr.1) (x i)⟫_ℝ + w i
    let P_w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![(1 : ℝ), (1 / 4 : ℝ)], ![(1 / 4 : ℝ), (1 : ℝ)]],
        Matrix.of ![![(1 : ℝ), (-1 / 4 : ℝ)], ![(-1 / 4 : ℝ), (1 : ℝ)]]]
    let Γ_w : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
    let Γ_f : ℝ := 1
    let σ : Fin 2 → ℝ := ![(1 : ℝ), (1 : ℝ)]
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
    let d : Fin 2 → ℝ :=
      ((featureMapCoeCLM Φ f_tr.1) x_test -
        gpPosteriorMean (featureMapRKHS Φ) x c y P_w σ x_test).ofLp
    BoundedNoiseAssump P_w Γ_w w ∧
      RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr ∧
      DataConsistent (featureMapRKHS Φ) x c y f_tr w ∧
      PosNoiseParams σ ∧
      (gpPosteriorCov (featureMapRKHS Φ) x c P_w σ x_test).PosDef ∧
      ⟪h, (featureMapCoeCLM Φ f_tr.1) x_test⟫_ℝ ≤
        dualBound (featureMapRKHS Φ) x c y P_w Γ_w Γ_f h x_test σ ∧
      Real.sqrt (d ⬝ᵥ ((gpPosteriorCov (featureMapRKHS Φ) x c P_w σ x_test)⁻¹ *ᵥ d)) ≤
        dualBeta (featureMapRKHS Φ) x c y P_w Γ_w Γ_f σ := by
  intro Φ x x_test c θ_tr f_tr w y P_w Γ_w Γ_f σ h d
  have hpsd : ∀ j : Fin 2, (P_w j).PosSemidef := by
    intro j
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [P_w]
    · fin_cases j
      · simp [P_w, dotProduct, mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 + v 1 / 4), sq_nonneg (v 1)]
      · simp [P_w, dotProduct, mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 - v 1 / 4), sq_nonneg (v 1)]
  have hpd : (∑ j : Fin 2, P_w j).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [P_w, Fin.sum_univ_two]
    · have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hv
        ext i
        fin_cases i <;> simp [h_all]
      simp only [star_trivial, Fin.sum_univ_two, dotProduct, mulVec, P_w,
        Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hv_ne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hw : BoundedNoiseAssump P_w Γ_w w := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [Γ_w], hpsd, hpd, fun j ↦ ?_⟩
    fin_cases j <;> simp [P_w, Γ_w, w, dotProduct, mulVec, Fin.sum_univ_two] <;> norm_num
  have hf : RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr := by
    refine ⟨by norm_num [Γ_f], ?_⟩
    have hproj_le : ‖f_tr‖ ≤ ‖θ_tr‖ :=
      (featureMapRKHS Φ).norm_orthogonalProjectionOnto_apply_le θ_tr
    have hθ_lt : ‖θ_tr‖ < 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : (∑ i : Fin 2, ‖θ_tr.ofLp i‖ ^ 2) < 1 := by
        simp [θ_tr, Fin.sum_univ_two]
        norm_num
      calc Real.sqrt (∑ i : Fin 2, ‖θ_tr.ofLp i‖ ^ 2)
          < Real.sqrt 1 := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
        _ = 1 := Real.sqrt_one
    exact lt_of_le_of_lt hproj_le hθ_lt
  have hdata : DataConsistent (featureMapRKHS Φ) x c y f_tr w := fun _ ↦ rfl
  have hσ : PosNoiseParams σ := fun j ↦ by fin_cases j <;> norm_num [σ]
  let z : Fin 3 → EuclideanSpace ℝ (Fin 1) := Fin.snoc x x_test
  let Φ_block : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p k ↦ Φ (z p.1) p.2 k
  have hPhi :
      IsFeatureFactorization
        (kernelBlockMat (featureMapRKHS Φ) (Fin.snoc x x_test) (Fin.snoc x x_test))
        Φ_block := by
    rw [isFeatureFactorization_def]
    refine ⟨?_, ?_⟩
    · ext p q
      rw [kernelBlockMat_apply, rkhsKernel_featureMap, Matrix.mul_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mulVec, dotProduct,
        Matrix.mul_apply, transpose_apply, Φ_block, Matrix.of_apply, z]
      rw [Finset.sum_eq_single p.2]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single q.2]
        · simp only [↓reduceIte, mul_one]
        · intro b _ hbq
          simp [hbq]
        · intro hq
          exact absurd (Finset.mem_univ q.2) hq
      · intro a _ hap
        simp [hap]
      · intro hp
        exact absurd (Finset.mem_univ p.2) hp
    · intro u v huv
      have h0 : ∀ a : Fin 2, (Φ_block *ᵥ u) (0, a) = (Φ_block *ᵥ v) (0, a) :=
        fun a ↦ congr_fun huv (0, a)
      have hz0 : z 0 = x 0 := by simp [z]
      ext k
      have hk := h0 k
      simp only [Φ_block, mulVec, dotProduct, Matrix.of_apply, hz0, x, Φ, Fin.sum_univ_two,
        Matrix.cons_val_zero] at hk
      fin_cases k <;> simpa using hk
  have hcov : (gpPosteriorCov (featureMapRKHS Φ) x c P_w σ x_test).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(gpPosteriorCov_posSemidef (featureMapRKHS Φ) x c hpsd hpd hσ x_test hPhi).isHermitian,
      fun v hv ↦ ?_⟩
    rw [gpPosteriorCov_eq_testFeatureMat_mul (featureMapRKHS Φ) x c hpsd hpd hσ x_test hPhi,
      star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    have hu_ne : (testFeatureMat Φ_block)ᵀ *ᵥ v ≠ 0 := by
      intro hu0
      have h0 := congr_fun hu0 0
      have h1 := congr_fun hu0 1
      have htest : ∀ a k : Fin 2, testFeatureMat Φ_block a k = Φ x_test a k := by
        intro a k
        simp only [testFeatureMat_apply, Φ_block, Matrix.of_apply, z, Fin.snoc_last]
      simp only [mulVec, dotProduct, transpose_apply, htest, Fin.sum_univ_two,
        Pi.zero_apply, Φ, x_test, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      apply hv
      ext a
      fin_cases a
      · change v 0 = 0
        linarith
      · change v 1 = 0
        linarith
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp
      (schurMat_posDef c hpsd hpd hσ).inv).2 hu_ne
  exact ⟨hw, hf, hdata, hσ, hcov,
    dualBound_ge_true (featureMapRKHS Φ) hw hf hdata h x_test hσ,
    ellipsoidal_bound_inv_cov_sqrt (featureMapRKHS Φ) hw hf hdata x_test hσ hcov⟩

end ConcreteWitness

/-! ### Concrete Joint-Assumption Counterexamples for Formalization Notes -/

noncomputable section FormalizationNoteCounterexamples

attribute [local instance] instRKHSFeatureMap

/-- **Joint-assumption counterexample for Corollary 1**
(`\label{thm:suboptimal_bound_multivariate}`, `main.tex:472–479`): for the rank-1 feature map
`Φ(_) = [1, 0]ᵀ`, all standing assumptions
(`BoundedNoiseAssump`, `RKHSNormAssump`, `DataConsistent`, `PosNoiseParams`) hold simultaneously
and the reproducing kernel `k((), ()) = diag(1, 0)` is non-zero, yet the posterior covariance
`Σ_σ(x_{N+1})` has determinant `0`, is not a unit in `Matrix (Fin 2) (Fin 2) ℝ`, and is not
positive definite (`main.tex:472–479` omits an explicit positive-definiteness/invertibility
hypothesis under PSD Assumption 2). Thus `(Σ_σ(x_{N+1}))⁻¹` cannot be written as an honest matrix
inverse without an explicit positive-definiteness or invertibility hypothesis. -/
theorem corollary1_singular_cov_counterexample :
    let Φ : Unit → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    let x : Fin 1 → Unit := fun _ ↦ ()
    let x_test : Unit := ()
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let f_tr : featureMapRKHS Φ :=
      (featureMapRKHS Φ).orthogonalProjectionOnto (WithLp.toLp 2 ![(1 / 2 : ℝ)])
    let w : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let y : Fin 1 → ℝ := fun i ↦ ⟪c i, (featureMapCoeCLM Φ f_tr.1) (x i)⟫_ℝ + w i
    let P_w : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![(1 : ℝ)]]
    let Γ_w : Fin 1 → ℝ := fun _ ↦ 1
    let Γ_f : ℝ := 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let cov : Matrix (Fin 2) (Fin 2) ℝ :=
      gpPosteriorCov (featureMapRKHS Φ) x c P_w σ x_test
    BoundedNoiseAssump P_w Γ_w w ∧
      RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr ∧
      DataConsistent (featureMapRKHS Φ) x c y f_tr w ∧
      PosNoiseParams σ ∧
      RKHS.kernel (featureMapRKHS Φ) () () (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 ∧
      cov.det = 0 ∧ ¬ IsUnit cov ∧ ¬ cov.PosDef := by
  intro Φ x x_test c f_tr w y P_w Γ_w Γ_f σ cov
  have hpsd : ∀ j : Fin 1, (P_w j).PosSemidef := by
    intro j
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      fin_cases a; fin_cases b; simp [P_w]
    · simp [P_w, dotProduct, mulVec]
      nlinarith [sq_nonneg (v 0)]
  have hpd : (∑ j : Fin 1, P_w j).PosDef := by
    rw [Fin.sum_univ_one, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      fin_cases a; fin_cases b; simp [P_w]
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        exact h0
      simp [P_w, dotProduct, mulVec]
      nlinarith [sq_pos_of_ne_zero hv0]
  have hw : BoundedNoiseAssump P_w Γ_w w := by
    refine ⟨fun _ ↦ by norm_num [Γ_w], hpsd, hpd, fun j ↦ ?_⟩
    fin_cases j
    simp [P_w, Γ_w, w, dotProduct, mulVec]
    norm_num
  have hf : RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr := by
    refine ⟨by norm_num [Γ_f], ?_⟩
    have hnorm_le : ‖f_tr‖ ≤ ‖(WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ :=
      (featureMapRKHS Φ).norm_orthogonalProjectionOnto_apply_le _
    have hnorm_eq :
        ‖(WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp
    linarith
  have hdata : DataConsistent (featureMapRKHS Φ) x c y f_tr w := fun _ ↦ rfl
  have hσ : PosNoiseParams σ := fun _ ↦ by norm_num [σ]
  have hker_eval : ∀ z₁ z₂ : Unit, ∀ v : EuclideanSpace ℝ (Fin 2),
      RKHS.kernel (featureMapRKHS Φ) z₁ z₂ v =
        WithLp.toLp 2 ((Φ z₁ * (Φ z₂)ᵀ) *ᵥ v.ofLp) :=
    rkhsKernel_featureMap Φ
  have hker_ne :
      RKHS.kernel (featureMapRKHS Φ) () () (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    rw [hker_eval]
    intro h0
    have hcomp := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0
    simp [Φ, mulVec, dotProduct, Matrix.mul_apply, EuclideanSpace.single] at hcomp
  have hrow1_K : ∀ {m₁ m₂ : ℕ} (z₁ : Fin m₁ → Unit) (z₂ : Fin m₂ → Unit)
      (i : Fin m₁) (q : Fin m₂ × Fin 2),
      kernelBlockMat (featureMapRKHS Φ) z₁ z₂ (i, 1) q = 0 := by
    intro m₁ m₂ z₁ z₂ i q
    rw [kernelBlockMat_apply, hker_eval]
    simp [Φ, PiLp.inner_apply, EuclideanSpace.single]
  have hrow1_cov : ∀ b : Fin 2, cov 1 b = 0 := by
    intro b
    dsimp only [cov]
    rw [gpPosteriorCov_def]
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, hrow1_K, zero_mul,
      Finset.sum_const_zero, sub_zero]
  have hdet : cov.det = 0 := by
    rw [Matrix.det_fin_two, hrow1_cov 0, hrow1_cov 1]
    ring
  have hnotUnit : ¬ IsUnit cov := by
    intro hu
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    rw [hdet] at hu
    exact not_isUnit_zero hu
  have hnotPosDef : ¬ cov.PosDef := by
    intro hpdCov
    let e1 : Fin 2 → ℝ := ![0, 1]
    have he1_ne : e1 ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 1
      simp [e1] at h1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpdCov).2 he1_ne
    rw [star_trivial] at hpos
    have hzero : e1 ⬝ᵥ (cov *ᵥ e1) = 0 := by
      simp [e1, dotProduct, mulVec, Fin.sum_univ_two, hrow1_cov 1]
    linarith
  exact ⟨hw, hf, hdata, hσ, hker_ne, hdet, hnotUnit, hnotPosDef⟩

/-- **Joint-assumption counterexample for the missing direction vector `h` in
`\label{eq:dual_scharnhorst}`** (`main.tex:565–570`, with PD kernel note at `main.tex:563`):
Under all standing assumptions with `n_f = 1`, `N = 1`, `y = ![1]`, `w = ![0]`, `Γ_w_bar = 1/2`,
`Γ_f = 2`, and `h = -e_0`, the true worst-case bound is `-(1/2)`, whereas the literal printed
dual objective omitting `h` (using `e_0` in place of `h`) is bounded below by `3/2` for every
`ν ∈ ℝ` and `λ > 0`, so its infimum is at least `3/2` and strictly disagrees with
`infDimWorstCaseBound`. -/
theorem scharnhorstDualObj_missing_h_counterexample :
    let Φ : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![(1 : ℝ)]]
    let x : Fin 1 → Unit := fun _ ↦ ()
    let x_test : Unit := ()
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let f_tr : featureMapRKHS Φ :=
      (featureMapRKHS Φ).orthogonalProjectionOnto (WithLp.toLp 2 ![(1 : ℝ)])
    let w : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let y : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let P_w : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ Matrix.single j j (1 : ℝ)
    let Γ_w_bar : ℝ := (1 / 2 : ℝ)
    let Γ_f : ℝ := (2 : ℝ)
    let h : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
    let printedEq9 : (Fin 1 → ℝ) → ℝ → ℝ := fun ν lam ↦
      y ⬝ᵥ ν + Γ_w_bar * (∑ i : Fin 1, |ν i|) + lam * Γ_f ^ 2 +
        ‖RKHS.kerFun (featureMapRKHS Φ) x_test (EuclideanSpace.single 0 (1 : ℝ)) -
          ∑ i : Fin 1, ν i • RKHS.kerFun (featureMapRKHS Φ) (x i) (c i)‖ ^ 2 / (4 * lam)
    BoundedNoiseAssump P_w (fun _ ↦ Γ_w_bar) w ∧
      RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr ∧
      DataConsistent (featureMapRKHS Φ) x c y f_tr w ∧
      infDimWorstCaseBound (featureMapRKHS Φ) x c y P_w (fun _ ↦ Γ_w_bar) Γ_f h x_test =
        -(1 / 2 : ℝ) ∧
      (∀ (ν : Fin 1 → ℝ) (lam : ℝ), 0 < lam → (3 / 2 : ℝ) ≤ printedEq9 ν lam) ∧
      (3 / 2 : ℝ) ≤ sInf { d : ℝ | ∃ (ν : Fin 1 → ℝ) (lam : ℝ),
        0 < lam ∧ d = printedEq9 ν lam } ∧
      sInf { d : ℝ | ∃ (ν : Fin 1 → ℝ) (lam : ℝ), 0 < lam ∧ d = printedEq9 ν lam } ≠
        infDimWorstCaseBound (featureMapRKHS Φ) x c y P_w (fun _ ↦ Γ_w_bar) Γ_f h x_test := by
  intro Φ x x_test c f_tr w y P_w Γ_w_bar Γ_f h printedEq9
  have hker_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      θ ∈ LinearMap.ker (featureMapCoeCLM Φ).toLinearMap → θ = 0 := by
    intro θ hθ
    have h0 : featureMapCoeCLM Φ θ () = 0 := congr_fun (LinearMap.mem_ker.mp hθ) ()
    ext a
    fin_cases a
    have h0' := congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) h0
    simpa [Φ, mulVec, dotProduct] using h0'
  have hmem_rkhs : ∀ u : EuclideanSpace ℝ (Fin 1), u ∈ featureMapRKHS Φ := by
    intro u
    rw [featureMapRKHS, Submodule.mem_orthogonal]
    intro θ hθ
    rw [hker_eq θ hθ, inner_zero_left]
  have hf_tr_eq : (f_tr : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![(1 : ℝ)] := by
    have hmem : WithLp.toLp 2 ![(1 : ℝ)] - (f_tr : EuclideanSpace ℝ (Fin 1)) ∈
        (featureMapRKHS Φ)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
    change WithLp.toLp 2 ![(1 : ℝ)] - (f_tr : EuclideanSpace ℝ (Fin 1)) ∈
      ((LinearMap.ker (featureMapCoeCLM Φ).toLinearMap)ᗮ)ᗮ at hmem
    rw [Submodule.orthogonal_orthogonal] at hmem
    exact (sub_eq_zero.mp (hker_eq _ hmem)).symm
  have hw : BoundedNoiseAssump P_w (fun _ ↦ Γ_w_bar) w := by
    rw [boundedNoiseAssump_pointwise_iff]
    refine ⟨fun _ ↦ by norm_num [Γ_w_bar], fun _ ↦ by norm_num [w, Γ_w_bar]⟩
  have hf : RKHSNormAssump (featureMapRKHS Φ) Γ_f f_tr := by
    refine ⟨by norm_num [Γ_f], ?_⟩
    have hnorm : ‖f_tr‖ = 1 := by
      change ‖(f_tr : EuclideanSpace ℝ (Fin 1))‖ = 1
      rw [hf_tr_eq, EuclideanSpace.norm_eq]
      simp
    linarith
  have hdata : DataConsistent (featureMapRKHS Φ) x c y f_tr w := by
    intro i
    fin_cases i
    change y 0 = ⟪c 0, featureMapCoeCLM Φ f_tr.1 ()⟫_ℝ + w 0
    rw [hf_tr_eq]
    simp [y, c, w, Φ, PiLp.inner_apply, EuclideanSpace.single]
  have hbound_eq :
      infDimWorstCaseBound (featureMapRKHS Φ) x c y P_w (fun _ ↦ Γ_w_bar) Γ_f h x_test =
        -(1 / 2 : ℝ) := by
    rw [infDimWorstCaseBound_def]
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · refine ⟨(⟨WithLp.toLp 2 ![(1 / 2 : ℝ)], hmem_rkhs _⟩, fun _ ↦ (1 / 2 : ℝ)), ?_, ?_⟩
      · rw [mem_infDimFeasibleSet_iff]
        refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
        · fin_cases i
          change ⟪c 0, featureMapCoeCLM Φ (WithLp.toLp 2 ![(1 / 2 : ℝ)]) ()⟫_ℝ + (1 / 2 : ℝ) = y 0
          simp only [featureMapCoeCLM_apply, c, y, Φ, PiLp.inner_apply, RCLike.inner_apply,
            RCLike.conj_to_real, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
            mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
            ↓reduceIte]
          norm_num
        · fin_cases j
          simp only [P_w, Γ_w_bar, dotProduct, mulVec, Fin.sum_univ_one, Matrix.single_apply,
            and_self]
          norm_num
        · change ‖(WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ Γ_f ^ 2
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Γ_f]
          norm_num
      · change ⟪h, featureMapCoeCLM Φ (WithLp.toLp 2 ![(1 / 2 : ℝ)]) ()⟫_ℝ = -(1 / 2 : ℝ)
        simp only [featureMapCoeCLM_apply, h, Φ, PiLp.inner_apply, RCLike.inner_apply,
          RCLike.conj_to_real, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
          mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          ↓reduceIte]
        norm_num
    · rintro _ ⟨⟨f, w'⟩, hp, rfl⟩
      rw [mem_infDimFeasibleSet_iff] at hp
      have hdata0 := hp.1 0
      change ⟪c 0, featureMapCoeCLM Φ f.1 ()⟫_ℝ + w' 0 = y 0 at hdata0
      simp only [featureMapCoeCLM_apply, c, y, Φ, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
        mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        ↓reduceIte, one_mul, mul_one] at hdata0
      have hw0 := hp.2.1 0
      simp only [P_w, Γ_w_bar, dotProduct, mulVec, Fin.sum_univ_one, Matrix.single_apply,
        and_self, ↓reduceIte, one_mul] at hw0
      have hw_le : w' 0 ≤ 1 / 2 := by nlinarith
      change ⟪h, featureMapCoeCLM Φ f.1 ()⟫_ℝ ≤ -(1 / 2 : ℝ)
      simp only [featureMapCoeCLM_apply, h, Φ, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
        mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        ↓reduceIte, one_mul]
      linarith
  have hkerFun : ∀ (z : Unit) (u : EuclideanSpace ℝ (Fin 1)),
      RKHS.kerFun (featureMapRKHS Φ) z u =
        ⟨WithLp.toLp 2 ((Φ z)ᵀ *ᵥ u.ofLp), featureMap_transpose_mem_rkhs Φ z u⟩ := by
    intro z u
    refine ext_inner_right ℝ fun θ ↦ ?_
    rw [RKHS.kerFun_inner]
    change ⟪u, featureMapCoeCLM Φ θ.1 z⟫_ℝ = ⟪WithLp.toLp 2 ((Φ z)ᵀ *ᵥ u.ofLp), θ.1⟫_ℝ
    exact (featureMap_adjoint_inner Φ z u θ.1).symm
  have hprinted_ge : ∀ (ν : Fin 1 → ℝ) (lam : ℝ), 0 < lam → (3 / 2 : ℝ) ≤ printedEq9 ν lam := by
    intro ν lam hlam
    dsimp only [printedEq9]
    have hnorm_sq :
        ‖RKHS.kerFun (featureMapRKHS Φ) x_test (EuclideanSpace.single 0 (1 : ℝ)) -
          ∑ i : Fin 1, ν i • RKHS.kerFun (featureMapRKHS Φ) (x i) (c i)‖ ^ 2 =
        (1 - ν 0) ^ 2 := by
      simp only [Fin.sum_univ_one, x_test, x, c, hkerFun]
      change ‖(WithLp.toLp 2 ((Φ ())ᵀ *ᵥ (EuclideanSpace.single 0 (1 : ℝ)).ofLp) -
        ν 0 • WithLp.toLp 2 ((Φ ())ᵀ *ᵥ (EuclideanSpace.single 0 (1 : ℝ)).ofLp) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (1 - ν 0) ^ 2
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Φ, mulVec, dotProduct,
        transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, ↓reduceIte, mul_one,
        Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    simp only [y, Γ_w_bar, Γ_f, dotProduct, Fin.sum_univ_one, one_mul]
    have hamgm : 2 * |1 - ν 0| ≤ lam * 2 ^ 2 + (1 - ν 0) ^ 2 / (4 * lam) := by
      have h4lam : 0 < 4 * lam := by linarith
      rw [← mul_le_mul_iff_left₀ h4lam]
      have hdiv : (lam * 2 ^ 2 + (1 - ν 0) ^ 2 / (4 * lam)) * (4 * lam) =
          (4 * lam) ^ 2 + |1 - ν 0| ^ 2 := by
        rw [sq_abs]
        field_simp
        ring
      rw [hdiv]
      nlinarith [sq_nonneg (4 * lam - |1 - ν 0|)]
    have hlin : (3 / 2 : ℝ) ≤ ν 0 + (1 / 2 : ℝ) * |ν 0| + 2 * |1 - ν 0| := by
      rcases le_or_gt (ν 0) 0 with hle0 | hgt0
      · rw [abs_of_nonpos hle0, abs_of_nonneg (by linarith)]
        linarith
      · rcases le_or_gt (ν 0) 1 with hle1 | hgt1
        · rw [abs_of_pos hgt0, abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_pos hgt0, abs_of_neg (by linarith)]
          linarith
    linarith
  have hsInf_ge : (3 / 2 : ℝ) ≤
      sInf { d : ℝ | ∃ (ν : Fin 1 → ℝ) (lam : ℝ), 0 < lam ∧ d = printedEq9 ν lam } := by
    refine le_csInf ⟨printedEq9 0 1, 0, 1, zero_lt_one, rfl⟩ ?_
    rintro d ⟨ν, lam, hlam, rfl⟩
    exact hprinted_ge ν lam hlam
  have hsInf_ne :
      sInf { d : ℝ | ∃ (ν : Fin 1 → ℝ) (lam : ℝ), 0 < lam ∧ d = printedEq9 ν lam } ≠
        infDimWorstCaseBound (featureMapRKHS Φ) x c y P_w (fun _ ↦ Γ_w_bar) Γ_f h x_test := by
    rw [hbound_eq]
    linarith
  exact ⟨hw, hf, hdata, hbound_eq, hprinted_ge, hsInf_ge, hsInf_ne⟩

end FormalizationNoteCounterexamples

end Papers.arxiv_2603_16481

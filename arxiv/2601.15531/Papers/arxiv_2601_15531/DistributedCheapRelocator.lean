module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.DistributedConvergence

/-!
# Inexpensive Fixed-Point Relocators for Distributed Forward-Backward Methods

Formalization of Proposition `\label{p:graph-FPR-cheap-gen}` and Remark 4.12 of Atenas, Dao, and
Tam (`arXiv:2601.15531v2`, *Variable Stepsize Distributed Forward-Backward Splitting Methods as
Relocated Fixed-Point Iterations*):

1. **Inexpensive relocator and Lipschitz constant**: defines the
   first-resolvent-based relocator `fbCheapRelocator` (`\eqref{e:cheap-FPR}`) and its closed-form
   Lipschitz constant `fbCheapRelocatorLipConst` (`\eqref{eq:cheap-Lip}`), proves agreement with
   `fbRelocator` on fixed points, establishes the global Lipschitz bound and
   `IsFixedPointRelocator` property, and proves the resolvent recycling identity
   `\eqref{e:recycle}`.
2. **Stepsize summability and convergence (Remark 4.12)**: proves summability of the Lipschitz
   excess $\sum_k (\mathcal{L}_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$, the one-step
   first-coordinate resolvent recycling identity for the iterates `\eqref{e:var-FB}`, and weak
   (as well as finite-dimensional strong) convergence of the resulting algorithm.

## Main definitions

- `fbCheapRelocator` (`\eqref{e:cheap-FPR}`)
- `fbCheapRelocatorLipConst` (`\eqref{eq:cheap-Lip}`)

## Main results

- `fbCheapRelocator_eqOn_fixedPoints`
- `fbCheapRelocator_norm_sub_le`
- `fbCheapRelocator_isFixedPointRelocator`, `fbCheapRelocator_isFixedPointRelocator_of_stand`
- `fbCheapRelocator_recycle` (`\eqref{e:recycle}`)
- `summable_fbCheapRelocatorLipConst_sub_one`
- `distFBIterX_succ_zero_cheap` (Remark 4.12)
- `distFBIter_cheap_convergence`, `distFBIter_cheap_convergence_of_finiteDimensional`
- `fbCheapRelocator_nonempty_witness`

## Source correspondence

- Section 4: Proposition `\label{p:graph-FPR-cheap-gen}` (`fbCheapRelocator`,
  `fbCheapRelocatorLipConst`, `fbCheapRelocator_eqOn_fixedPoints`,
  `fbCheapRelocator_norm_sub_le`, `fbCheapRelocator_isFixedPointRelocator`,
  `fbCheapRelocator_recycle`), Remark 4.12 (`distFBIterX_succ_zero_cheap`,
  `distFBIter_cheap_convergence`, `distFBIter_cheap_convergence_of_finiteDimensional`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section CheapRelocator

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Inexpensive fixed-point relocator for distributed forward-backward methods
(`\eqref{e:cheap-FPR}`):
$Q'_{\delta \gets \gamma}(\mathbf{z}) = \frac{\delta}{\gamma} \mathbf{z} +
\bigl(1 - \frac{\delta}{\gamma}\bigr) \mathbf{M}^\dagger \bigl[\bigl(d_i -
\sum_{j < i} N_{ij}\bigr)_{i=1}^n \otimes \mathbf{x}_1^\gamma(\mathbf{z})\bigr]$. -/
@[expose] noncomputable def fbCheapRelocator [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin m ↦ X) :=
  (δ / γ) • z + (1 - δ / γ) • kroneckerActLp M.pinv
    (WithLp.toLp 2 fun i : Fin n ↦
      (d i - ∑ j ∈ Finset.Iio i, N i j) • fbResolvent d M N P R A B γ z 0)

/-- Formula evaluation of `fbCheapRelocator`. -/
theorem fbCheapRelocator_eq [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbCheapRelocator d M N P R A B δ γ z =
      (δ / γ) • z + (1 - δ / γ) • kroneckerActLp M.pinv
        (WithLp.toLp 2 fun i : Fin n ↦
          (d i - ∑ j ∈ Finset.Iio i, N i j) • fbResolvent d M N P R A B γ z 0) :=
  rfl

/-- Closed-form Lipschitz constant `\eqref{eq:cheap-Lip}` for `fbCheapRelocator`:
$\mathcal{L}_{\delta \gets \gamma} = \max\Bigl\{1, \frac{\delta}{\gamma} +
\bigl|1 - \frac{\delta}{\gamma}\bigr| \frac{\|(M_{1j})_{j=1}^m\|
\|M^\dagger (d_i - \sum_{j < i} N_{ij})_{i=1}^n\|}{d_1}\Bigr\}$. -/
@[expose] noncomputable def fbCheapRelocatorLipConst [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| *
    (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ *
      ‖WithLp.toLp 2 (M.pinv *ᵥ fun i : Fin n ↦ d i - ∑ j ∈ Finset.Iio i, N i j)‖ / d 0))

/-- Formula evaluation of `fbCheapRelocatorLipConst`. -/
theorem fbCheapRelocatorLipConst_eq [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (δ γ : ℝ) :
    fbCheapRelocatorLipConst d M N δ γ =
      max 1 (δ / γ + |1 - δ / γ| *
        (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ *
          ‖WithLp.toLp 2 (M.pinv *ᵥ fun i : Fin n ↦ d i - ∑ j ∈ Finset.Iio i, N i j)‖ / d 0)) :=
  rfl

private lemma fbResolvent_zero [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbResolvent d M N P R A B γ z 0 =
      resolvent (A 0) (γ / d 0) ((d 0)⁻¹ • kroneckerActLp M z 0) := by
  rw [fbResolvent_apply, fbResolventStep_def, fbStepP_def]
  have hIio : Finset.Iio (0 : Fin n) = ∅ := by ext j; simp
  simp [hIio]

private lemma norm_kroneckerActLp_smul_eq (C : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (x : X) :
    ‖kroneckerActLp C (WithLp.toLp 2 fun i : Fin n ↦ v i • x)‖ =
      ‖WithLp.toLp 2 (C *ᵥ v)‖ * ‖x‖ := by
  have hcoord : ∀ j : Fin m,
      kroneckerActLp C (WithLp.toLp 2 fun i : Fin n ↦ v i • x) j = (C *ᵥ v) j • x := fun j ↦ by
    rw [kroneckerActLp_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ smul_smul (C j i) (v i) x
  have hsq : ‖kroneckerActLp C (WithLp.toLp 2 fun i : Fin n ↦ v i • x)‖ ^ 2 =
      (‖WithLp.toLp 2 (C *ᵥ v)‖ * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖kroneckerActLp C (WithLp.toLp 2 fun i : Fin n ↦ v i • x) j‖ ^ 2 =
      ‖(C *ᵥ v) j‖ ^ 2 * ‖x‖ ^ 2
    rw [hcoord j, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- On `Function.fixedPoints (fbOp d M N P R A B θ γ)`, the inexpensive relocator
`fbCheapRelocator` coincides with `fbRelocator`. -/
theorem fbCheapRelocator_eqOn_fixedPoints [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hN : IsStrictlyLowerTriangular N)
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {θ δ γ : ℝ} (hθ : 0 < θ) :
    Set.EqOn (fbCheapRelocator d M N P R A B δ γ) (fbRelocator d M N P R A B δ γ)
      (Function.fixedPoints (fbOp d M N P R A B θ γ)) := by
  intro z hz
  obtain ⟨xBar, hx, he⟩ := eMap_eq_of_mem_fixedPoints_fbOp hker hN hNsum hθ hz
  rw [fbRelocator_def]
  dsimp only [fbCheapRelocator]
  congr 3
  ext i
  rw [he i, hx 0]

/-- Global Lipschitz bound for `fbCheapRelocator` with constant `fbCheapRelocatorLipConst`
(`\eqref{eq:cheap-Lip}`). -/
theorem fbCheapRelocator_norm_sub_le [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {δ γ : ℝ}
    (hA₀ : IsMaximalMonotone (A 0)) (hd₀ : 0 < d 0) (hδ : 0 < δ) (hγ : 0 < γ)
    (z w : PiLp 2 (fun _ : Fin m ↦ X)) :
    ‖fbCheapRelocator d M N P R A B δ γ z - fbCheapRelocator d M N P R A B δ γ w‖ ≤
      fbCheapRelocatorLipConst d M N δ γ * ‖z - w‖ := by
  let v : Fin n → ℝ := fun i ↦ d i - ∑ j ∈ Finset.Iio i, N i j
  have hM0_cs : ‖kroneckerActLp M z 0 - kroneckerActLp M w 0‖ ≤
      ‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ * ‖z - w‖ := by
    have htri : ‖kroneckerActLp M z 0 - kroneckerActLp M w 0‖ ≤
        ∑ j : Fin m, |M 0 j| * ‖z j - w j‖ := by
      simp only [kroneckerActLp_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      refine (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    have hcs_sq : (∑ j : Fin m, |M 0 j| * ‖z j - w j‖) ^ 2 ≤
        (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ * ‖z - w‖) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun j ↦ |M 0 j|) (fun j ↦ ‖z.ofLp j - w.ofLp j‖)
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using hcs
    exact htri.trans (le_of_sq_le_sq hcs_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hx0_lip : ‖fbResolvent d M N P R A B γ z 0 - fbResolvent d M N P R A B γ w 0‖ ≤
      (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ / d 0) * ‖z - w‖ := by
    rw [fbResolvent_zero, fbResolvent_zero]
    have hres := (hA₀.isFirmlyNonexpansive_resolvent (div_pos hγ hd₀)).lipschitzWith_one.dist_le_mul
      ((d 0)⁻¹ • kroneckerActLp M z 0) ((d 0)⁻¹ • kroneckerActLp M w 0)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
    refine hres.trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le)]
    calc (d 0)⁻¹ * ‖kroneckerActLp M z 0 - kroneckerActLp M w 0‖
        ≤ (d 0)⁻¹ * (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ * ‖z - w‖) :=
          mul_le_mul_of_nonneg_left hM0_cs (inv_nonneg.mpr hd₀.le)
      _ = (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ / d 0) * ‖z - w‖ := by ring
  have hdiff : fbCheapRelocator d M N P R A B δ γ z - fbCheapRelocator d M N P R A B δ γ w =
      (δ / γ) • (z - w) + (1 - δ / γ) • kroneckerActLp M.pinv (WithLp.toLp 2 fun i : Fin n ↦
        v i • (fbResolvent d M N P R A B γ z 0 - fbResolvent d M N P R A B γ w 0)) := by
    have hsub_lp :
        (WithLp.toLp 2 fun i : Fin n ↦ v i • fbResolvent d M N P R A B γ z 0) -
          (WithLp.toLp 2 fun i : Fin n ↦ v i • fbResolvent d M N P R A B γ w 0) =
        WithLp.toLp 2 fun i : Fin n ↦
          v i • (fbResolvent d M N P R A B γ z 0 - fbResolvent d M N P R A B γ w 0) := by
      ext i
      exact (smul_sub (v i) (fbResolvent d M N P R A B γ z 0)
        (fbResolvent d M N P R A B γ w 0)).symm
    dsimp only [fbCheapRelocator]
    rw [← hsub_lp, kroneckerActLp_sub, smul_sub, smul_sub]
    abel
  rw [hdiff]
  calc ‖(δ / γ) • (z - w) + (1 - δ / γ) • kroneckerActLp M.pinv (WithLp.toLp 2 fun i : Fin n ↦
          v i • (fbResolvent d M N P R A B γ z 0 - fbResolvent d M N P R A B γ w 0))‖
      ≤ ‖(δ / γ) • (z - w)‖ + ‖(1 - δ / γ) • kroneckerActLp M.pinv (WithLp.toLp 2 fun i : Fin n ↦
          v i • (fbResolvent d M N P R A B γ z 0 - fbResolvent d M N P R A B γ w 0))‖ :=
        norm_add_le _ _
    _ = (δ / γ) * ‖z - w‖ + |1 - δ / γ| * (‖WithLp.toLp 2 (M.pinv *ᵥ v)‖ *
          ‖fbResolvent d M N P R A B γ z 0 - fbResolvent d M N P R A B γ w 0‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hγ.le),
          Real.norm_eq_abs, norm_kroneckerActLp_smul_eq]
    _ ≤ (δ / γ) * ‖z - w‖ + |1 - δ / γ| * (‖WithLp.toLp 2 (M.pinv *ᵥ v)‖ *
          ((‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ / d 0) * ‖z - w‖)) := by gcongr
    _ = (δ / γ + |1 - δ / γ| *
          (‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ * ‖WithLp.toLp 2 (M.pinv *ᵥ v)‖ / d 0)) *
          ‖z - w‖ := by ring
    _ ≤ fbCheapRelocatorLipConst d M N δ γ * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Proposition `\label{p:graph-FPR-cheap-gen}`**: `fbCheapRelocator` defines a fixed-point
relocator for `(fbOp ... θ γ)` on any `Γ ⊆ (0, ∞)` with Lipschitz constants
`fbCheapRelocatorLipConst`. -/
theorem fbCheapRelocator_isFixedPointRelocator [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    (hN : IsStrictlyLowerTriangular N)
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ fbOp d M N P R A B θ γ)
      (fbCheapRelocator d M N P R A B) (fbCheapRelocatorLipConst d M N) :=
  (fbRelocator_isFixedPointRelocator hA hd_pos hβ hB hker hNsum hN hθ hΓ).of_eqOn
    (fun _ _ _ _ ↦ fbCheapRelocator_eqOn_fixedPoints hker hN hNsum hθ)
    (fun _ hγ _ hδ ↦ ⟨le_max_left _ _,
      fun z w ↦ fbCheapRelocator_norm_sub_le (hA 0) (hd_pos 0) (hΓ hδ) (hΓ hγ) z w⟩)

/-- Specialization of `fbCheapRelocator_isFixedPointRelocator` under `IsDistFBStand` (`n ≥ 2`). -/
theorem fbCheapRelocator_isFixedPointRelocator_of_stand [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ fbOp d M N P R A B θ γ)
      (fbCheapRelocator d M N P R A B) (fbCheapRelocatorLipConst d M N) :=
  fbCheapRelocator_isFixedPointRelocator hA (hStand.pos_diag hn) hβ hB hStand.ker_transpose
    hStand.sum_N_eq_sum_d hStand.strictlyLowerTriangular_N hθ hΓ

/-- **Resolvent recycling identity `\eqref{e:recycle}`** (Proposition
`\label{p:graph-FPR-cheap-gen}`): evaluating the first resolvent at stepsize $\delta$ on the
relocated point $Q'_{\delta \gets \gamma}(\mathbf{z})$ recovers $\mathbf{x}_1^\gamma(\mathbf{z})$.
-/
theorem fbCheapRelocator_recycle [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {δ γ : ℝ}
    (hA₀ : IsMaximalMonotone (A 0)) (hd_pos : ∀ i, 0 < d i)
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    (hN : IsStrictlyLowerTriangular N)
    (hδ : 0 < δ) (hγ : 0 < γ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbResolvent d M N P R A B δ (fbCheapRelocator d M N P R A B δ γ z) 0 =
      fbResolvent d M N P R A B γ z 0 := by
  let x₀ : X := fbResolvent d M N P R A B γ z 0
  let y : PiLp 2 (fun _ : Fin n ↦ X) :=
    WithLp.toLp 2 fun i : Fin n ↦ (d i - ∑ j ∈ Finset.Iio i, N i j) • x₀
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    have hNs : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, N i j = ∑ i : Fin n, ∑ j : Fin n, N i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
        hN i j (not_lt.mp (Finset.mem_Iio.not.mp hj))
    change ∑ i : Fin n, (d i - ∑ j ∈ Finset.Iio i, N i j) • x₀ = 0
    rw [← Finset.sum_smul, Finset.sum_sub_distrib, hNs, hNsum, sub_self, zero_smul]
  have hy0 : y 0 = d 0 • x₀ := by
    have hIio : Finset.Iio (0 : Fin n) = ∅ := by ext j; simp
    change (d 0 - ∑ j ∈ Finset.Iio (0 : Fin n), N 0 j) • x₀ = d 0 • x₀
    simp [hIio]
  have hM_proj : kroneckerActLp M (kroneckerActLp M.pinv y) 0 = d 0 • x₀ := by
    rw [kroneckerActLp_mul_pinv_eq_sub_mean hker y 0, hy0, hy_sum, smul_zero, sub_zero]
  have hMQ : kroneckerActLp M (fbCheapRelocator d M N P R A B δ γ z) 0 =
      (δ / γ) • kroneckerActLp M z 0 + (1 - δ / γ) • (d 0 • x₀) := by
    dsimp only [fbCheapRelocator]
    rw [kroneckerActLp_add, kroneckerActLp_smul, kroneckerActLp_smul, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, hM_proj]
  rw [fbResolvent_zero, hMQ]
  have hd₀ : 0 < d 0 := hd_pos 0
  let u : X := (d 0)⁻¹ • kroneckerActLp M z 0
  have hx₀_eq : x₀ = resolvent (A 0) (γ / d 0) u := fbResolvent_zero d M N P R A B γ z
  have harg : (d 0)⁻¹ • ((δ / γ) • kroneckerActLp M z 0 + (1 - δ / γ) • (d 0 • x₀)) =
      ((δ / d 0) / (γ / d 0)) • u + (1 - (δ / d 0) / (γ / d 0)) • resolvent (A 0) (γ / d 0) u := by
    rw [show (δ / d 0) / (γ / d 0) = δ / γ by field_simp [hd₀.ne'], ← hx₀_eq]
    dsimp only [u]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (d 0)⁻¹ (δ / γ),
      show (d 0)⁻¹ * (1 - δ / γ) * d 0 = 1 - δ / γ by field_simp [hd₀.ne']]
  rw [harg, hA₀.resolvent_relocate (div_pos hδ hd₀) (div_pos hγ hd₀) u, ← hx₀_eq]

/-- Summability of the Lipschitz excess
$\sum_k (\mathcal{L}_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$ for `fbCheapRelocatorLipConst`
when $\gamma_k \to \bar{\gamma} > 0$ and $\sum_k \max(\gamma_{k+1} - \gamma_k, 0) < \infty$. -/
theorem summable_fbCheapRelocatorLipConst_sub_one [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ fbCheapRelocatorLipConst d M N (γ (k + 1)) (γ k) - 1) := by
  have habs_sum : Summable (fun k ↦ |γ (k + 1) - γ k|) :=
    summable_abs_sub_of_tendsto_of_summable_posPart hγ_lim hpos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hγ_lim).1 (γBar / 2) (half_lt_self hγBar_pos))
  let C : ℝ := ‖WithLp.toLp 2 (fun j : Fin m ↦ M 0 j)‖ *
    ‖WithLp.toLp 2 (M.pinv *ᵥ fun i : Fin n ↦ d i - ∑ j ∈ Finset.Iio i, N i j)‖ / d 0
  let Kconst : ℝ := (1 + |C|) / (γBar / 2)
  have habs_shift : Summable (fun k ↦ Kconst * |γ (k + K₀ + 1) - γ (k + K₀)|) := by
    have hs : Summable (fun k ↦ |γ (k + K₀ + 1) - γ (k + K₀)|) := by
      simpa only [Nat.add_right_comm] using (summable_nat_add_iff K₀).mpr habs_sum
    exact hs.mul_left Kconst
  have htail : Summable (fun k ↦
      fbCheapRelocatorLipConst d M N (γ (k + K₀ + 1)) (γ (k + K₀)) - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (le_max_left _ _))
      (fun k ↦ ?_) habs_shift
    have hlow : γBar / 2 < γ (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have hgk_pos : 0 < γ (k + K₀) := hγ_pos (k + K₀)
    have h1_div : |1 - γ (k + K₀ + 1) / γ (k + K₀)| =
        |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) := by
      rw [show (1 : ℝ) - γ (k + K₀ + 1) / γ (k + K₀) =
        -(γ (k + K₀ + 1) - γ (k + K₀)) / γ (k + K₀) by field_simp [hgk_pos.ne']; ring,
        abs_div, abs_neg, abs_of_pos hgk_pos]
    have hdiv_sub : γ (k + K₀ + 1) / γ (k + K₀) - 1 ≤
        |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) := by
      rw [show γ (k + K₀ + 1) / γ (k + K₀) - 1 =
        (γ (k + K₀ + 1) - γ (k + K₀)) / γ (k + K₀) by field_simp [hgk_pos.ne']]
      exact div_le_div_of_nonneg_right (le_abs_self _) hgk_pos.le
    have hC_term : |1 - γ (k + K₀ + 1) / γ (k + K₀)| * C ≤
        (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) * |C| := by
      rw [h1_div]
      exact mul_le_mul_of_nonneg_left (le_abs_self C) (div_nonneg (abs_nonneg _) hgk_pos.le)
    have hsum_gk : (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) * (1 + |C|) ≤
        Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by
      have hdiv_le : |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) ≤
          |γ (k + K₀ + 1) - γ (k + K₀)| / (γBar / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hγBar_pos) hlow.le
      calc (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) * (1 + |C|)
          ≤ (|γ (k + K₀ + 1) - γ (k + K₀)| / (γBar / 2)) * (1 + |C|) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by dsimp only [Kconst]; ring
    have hK_nn : 0 ≤ Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by
      dsimp only [Kconst]; positivity
    refine sub_le_iff_le_add.mpr (max_le (by linarith) ?_)
    change γ (k + K₀ + 1) / γ (k + K₀) + |1 - γ (k + K₀ + 1) / γ (k + K₀)| * C ≤
      Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| + 1
    linarith
  exact (summable_nat_add_iff K₀).mp (by simpa only [Nat.add_right_comm] using htail)

end CheapRelocator

section Remark412

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Remark 4.12 (resolvent reuse in `\eqref{e:var-FB}`)**: when `\eqref{e:var-FB}` is run with
`fbCheapRelocator`, the first resolvent at iteration $k + 1$ satisfies
$\mathbf{x}_{1, k+1} = \mathbf{x}_1^{\gamma_{k+1}}(\mathbf{z}_{k+1}) =
\mathbf{x}_1^{\gamma_k}(\mathbf{w}_k)$, so each iteration requires only $n$ resolvent evaluations
rather than $2n$. -/
theorem distFBIterX_succ_zero_cheap [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA₀ : IsMaximalMonotone (A 0)) (hd_pos : ∀ i, 0 < d i)
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    (hN : IsStrictlyLowerTriangular N)
    {θ γ lam : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    distFBIterX d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀ (k + 1) 0 =
      fbResolvent d M N P R A B (γ k)
        (distFBIterW d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀ k) 0 := by
  rw [distFBIterX_def, distFBIterZ_succ, ← distFBIterW_def]
  exact fbCheapRelocator_recycle hA₀ hd_pos hker hNsum hN (hγ (k + 1)) (hγ k) _

/-- **Weak convergence for `\eqref{e:var-FB}` with `fbCheapRelocator`** (Proposition
`\label{p:graph-FPR-cheap-gen}` and Remark 4.12): under the assumptions of Theorem
`\label{t:dist-FB-convergence}`, using the inexpensive relocator `fbCheapRelocator` yields weak
convergence of $(\mathbf{z}_k)$, $(\mathbf{w}_k)$, and $(\mathbf{x}_k)$ to a fixed point
$\bar{\mathbf{z}}$ and consensus solution $\bar{x} \in \mathrm{zer}(\sum_i A_i + \sum_j B_j)$. -/
theorem distFBIter_cheap_convergence [NeZero n] [CompleteSpace X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin m ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (fbOp d M N P R A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterZ d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterW d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      (let xBar := resolvent (A 0) (γBar / d 0) ((d 0)⁻¹ • kroneckerActLp M zBar 0);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (distFBIterX d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have hQ := fbCheapRelocator_isFixedPointRelocator_of_stand hn hStand hA hβ hB hθMin hΓ_pos
  have hL_sum := summable_fbCheapRelocatorLipConst_sub_one d M N
    (fun k ↦ hΓ_pos (γ k) (hγ_mem k)) (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, _, _, _, _, hx_res⟩ :=
    distFBIter_resolvent_asymptotics hn hStand hA hβ hB hzer hΓ_pos hΓ_upper z₀
      hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf
  exact ⟨zBar, hzBar_fix, hz_weak, hw_weak, hx_res⟩

/-- Strong convergence specialization of `distFBIter_cheap_convergence` when $X$ is
finite-dimensional. -/
theorem distFBIter_cheap_convergence_of_finiteDimensional [NeZero n] [FiniteDimensional ℝ X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin m ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (fbOp d M N P R A B θBar γBar)) ∧
      Tendsto (distFBIterZ d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      Tendsto (distFBIterW d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      (let xBar := resolvent (A 0) (γBar / d 0) ((d 0)⁻¹ • kroneckerActLp M zBar 0);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) ∧
        Tendsto (distFBIterX d M N P R A B (fbCheapRelocator d M N P R A B) θ γ lam z₀)
          atTop (𝓝 (WithLp.toLp 2 fun _ : Fin n ↦ xBar))) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, hxBar_mem, hx_weak⟩ :=
    distFBIter_cheap_convergence hn hStand hA hβ hB hzer hΓ_pos hΓ_upper z₀
      hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hzBar_fix,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw_weak,
    hxBar_mem,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak⟩

end Remark412

section NonVacuity

/-- Non-vacuous witness on `ℝ` (`n = 2`, `p = 1`, `m = 1`) simultaneously inhabiting all hypotheses
and conclusions of `fbCheapRelocator_isFixedPointRelocator_of_stand` and `fbCheapRelocator_recycle`
with nonzero identity operators `A_i = id`, `B_0 = id`. -/
theorem fbCheapRelocator_nonempty_witness :
    ∃ (d : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 1) ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ)
      (P : Matrix (Fin 2) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 2) ℝ)
      (A : Fin 2 → ℝ → Set ℝ) (B : Fin 1 → ℝ → ℝ) (β θ : ℝ) (Γ : Set ℝ),
      IsDistFBStand d M N P R ∧
      (∀ i, IsMaximalMonotone (A i)) ∧
      0 < β ∧
      (∀ j, IsCocoercive β⁻¹ (B j)) ∧
      0 < θ ∧
      Γ ⊆ Set.Ioi 0 ∧
      Γ.Nonempty ∧
      IsFixedPointRelocator Γ (fun γ ↦ fbOp d M N P R A B θ γ)
        (fbCheapRelocator d M N P R A B) (fbCheapRelocatorLipConst d M N) ∧
      (∀ δ ∈ Γ, ∀ γ ∈ Γ, ∀ z : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
        fbResolvent d M N P R A B δ (fbCheapRelocator d M N P R A B δ γ z) 0 =
          fbResolvent d M N P R A B γ z 0) := by
  let d : Fin 2 → ℝ := ![1, 1]
  let M : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2, 0]
  let P : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let R : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let A : Fin 2 → ℝ → Set ℝ := fun _ ↦ ofFun (id : ℝ → ℝ)
  let B : Fin 1 → ℝ → ℝ := fun _ ↦ id
  have hM0 : M 0 0 = 1 := rfl
  have hM1 : M 1 0 = -1 := rfl
  have hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h0 := congr_fun hv 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, hM0, hM1,
        Pi.zero_apply] at h0
      refine ⟨v 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨c, rfl⟩
      ext j
      fin_cases j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, hM0, hM1]
  have hP1 : Pᵀ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext j; fin_cases j
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hR1 : R *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext j; fin_cases j
    simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hMMT : ∀ i j : Fin 2, (M * Mᵀ) i j = if i = j then 1 else -1 := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [hM0, hM1]
  have hPSD : ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [d, N, hMMT]
    · have hval : star x ⬝ᵥ (((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ) *ᵥ x) =
          (x 0 - x 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal_apply, d, N, hMMT]
        ring
      rw [hval]
      exact sq_nonneg _
  have hNsum : ∑ i : Fin 2, ∑ j : Fin 2, N i j = ∑ i : Fin 2, d i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [d, N]
  have hNtri : IsStrictlyLowerTriangular N := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [N]
  have hPtri : ∀ (i : Fin 2) (j : Fin 1), (i : ℕ) ≤ (j : ℕ) → P i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]
  have hRtri : ∀ (j : Fin 1) (t : Fin 2), (j : ℕ) < (t : ℕ) → R j t = 0 := by
    intro j t hjt
    fin_cases j; fin_cases t <;> simp_all [R]
  have hStand : IsDistFBStand d M N P R :=
    ⟨hker, hP1, hR1, hPSD, hNsum, hNtri, hPtri, hRtri⟩
  have hid_coco : IsCocoercive (1 : ℝ)⁻¹ (id : ℝ → ℝ) := fun x y ↦ by simp [sq]
  have hA : ∀ i, IsMaximalMonotone (A i) :=
    fun _ ↦ isMaximalMonotone_ofFun_of_isCocoercive hid_coco (inv_pos.mpr zero_lt_one)
  have hB : ∀ j, IsCocoercive (1 : ℝ)⁻¹ (B j) := fun _ ↦ hid_coco
  have hreloc := fbCheapRelocator_isFixedPointRelocator_of_stand (le_refl 2) hStand hA
    zero_lt_one hB zero_lt_one Set.Subset.rfl
  refine ⟨d, M, N, P, R, A, B, 1, 1, Set.Ioi 0, hStand, hA, zero_lt_one, hB, zero_lt_one,
    Set.Subset.rfl, ⟨1, zero_lt_one⟩, hreloc, fun δ hδ γ hγ z ↦ ?_⟩
  exact fbCheapRelocator_recycle (hA 0) (hStand.pos_diag (le_refl 2)) hker hNsum hNtri hδ hγ z

end NonVacuity

end Papers.arxiv_2601_15531

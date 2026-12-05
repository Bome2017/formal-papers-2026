module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# DEM Coarse-Graining, Conjugate Duality, and Spontaneous Arrest

Formalizes the discrete-element (DEM) upscaling correspondence, boundary-condition conjugate
duality, and fabric-realignment spontaneous arrest in Part 3 of `arXiv:2607.18995v1`, proved under
standard Lean axioms:

1. **Goldhirsch-Weinhart coarse-graining invariance**: linearity of `symmBlock` and `skewBlock`
   under spatial kernel averaging, preservation of skew-symmetry and dissipative positivity,
   homogenisation of VMC contact triads and heterogeneous chains, and survival of
   $\det \langle \mathsf{L} \rangle = 0$ for odd channel count $N$.
2. **Conjugate-variable duality under free-piston vs. clamped boundaries**: flux/force kernel
   identity $\ker \mathsf{L} = \ker \mathsf{L}^T$, steady-state non-existence under non-orthogonal
   null-mode forcing, linear growth of the clamped Lagrange-multiplier reaction impulse, and an
   explicit $N = 3$ VMC clamped trajectory witness.
3. **Spontaneous arrest of dilatancy drift**: vanishing of `boundaryWorkRate` at $L_{MC} = 0$
   with persistent $\det \mathsf{L}_3 = 0$, alignment of `vmcNullVec` onto the configurational
   axis, closed circular $(V, M)$ orbits with zero configurational drift, and continuous limits
   as $L_{MC} \to 0$.

## Main declarations

* `Papers.«arxiv-2607.18995».coarseGrainOp`, `Papers.«arxiv-2607.18995».symmBlock_coarseGrainOp`,
  `Papers.«arxiv-2607.18995».skewBlock_coarseGrainOp`,
  `Papers.«arxiv-2607.18995».posSemidef_coarseGrainOp`,
  `Papers.«arxiv-2607.18995».coarseGrainOp_vmcContactMatrix`,
  `Papers.«arxiv-2607.18995».det_coarseGrainOp_eq_zero_of_skew_of_odd`
* `Papers.«arxiv-2607.18995».mulVec_eq_zero_iff_transpose_mulVec_eq_zero_of_skew`,
  `Papers.«arxiv-2607.18995».ker_mulVecLin_eq_ker_transpose_of_skew`,
  `Papers.«arxiv-2607.18995».not_exists_steadyState_of_skew_null_forcing`,
  `Papers.«arxiv-2607.18995».clamped_lagrange_multiplier_eq`,
  `Papers.«arxiv-2607.18995».hasDerivAt_clamped_reaction_impulse`,
  `Papers.«arxiv-2607.18995».vmcClampedTraj`, `Papers.«arxiv-2607.18995».hasDerivAt_vmcClampedTraj`
* `Papers.«arxiv-2607.18995».boundaryWorkRate_arrest_zero`,
  `Papers.«arxiv-2607.18995».vmcNullVec_arrest_of_pos`, `Papers.«arxiv-2607.18995».vmcArrestTraj`,
  `Papers.«arxiv-2607.18995».vmcArrest_circle_and_zero_config_drift`,
  `Papers.«arxiv-2607.18995».tendsto_boundaryWorkRate_nhds_zero`,
  `Papers.«arxiv-2607.18995».tendsto_vmcNullVec_nhds_zero`

## Source correspondence

* `Paper3_Upscaling.tex` (`arXiv:2607.18995v1`) §6--7: `\label{sec:DEM_classical}`,
  `\label{sec:DEM_implementation}`, `\label{sec:channel_mapping}`, `\label{sec:DEM_protocol}`,
  `\label{sec:DEM_classical_results}`, `\label{sec:conjugate_duality}`,
  `\label{sec:predictions}`, `\label{sec:spontaneous_arrest}`, `\label{fig:spontaneous_arrest}`.
* `Paper2_Analytical_Supplement.tex` (`arXiv:2607.18995v1`) §S2: `\label{sec:S2}`,
  `\label{rem:chord_robustness}`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix

/-! ### 1. Goldhirsch-Weinhart Coarse-Graining Invariance -/

/-- Goldhirsch-Weinhart spatial coarse-graining operator
$\langle \mathsf{A} \rangle = \sum_c \phi_c \mathsf{A}_c$ over a finite contact ensemble. -/
def coarseGrainOp {ι n : Type*} [Fintype ι] (φ : ι → ℝ) (A : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ c, φ c • A c
theorem coarseGrainOp_def {ι n : Type*} [Fintype ι] (φ : ι → ℝ) (A : ι → Matrix n n ℝ) :
    coarseGrainOp φ A = ∑ c, φ c • A c := by rfl
@[simp] theorem coarseGrainOp_apply {ι n : Type*} [Fintype ι] (φ : ι → ℝ) (A : ι → Matrix n n ℝ)
    (i j : n) : coarseGrainOp φ A i j = ∑ c, φ c * A c i j := by
  simp [coarseGrainOp, Matrix.sum_apply]

/-- Coarse-graining commutes with matrix transposition. -/
@[simp] theorem transpose_coarseGrainOp {ι n : Type*} [Fintype ι] (φ : ι → ℝ)
    (A : ι → Matrix n n ℝ) : (coarseGrainOp φ A)ᵀ = coarseGrainOp φ (fun c ↦ (A c)ᵀ) := by
  ext i j; simp

/-- Linearity of the symmetric dissipative Onsager block under coarse-graining. -/
@[simp] theorem symmBlock_coarseGrainOp {ι n : Type*} [Fintype ι] (φ : ι → ℝ)
    (A : ι → Matrix n n ℝ) :
    symmBlock (coarseGrainOp φ A) = coarseGrainOp φ (fun c ↦ symmBlock (A c)) := by
  ext i j
  simp only [symmBlock_apply, coarseGrainOp_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Linearity of the skew-symmetric Casimir block under coarse-graining. -/
@[simp] theorem skewBlock_coarseGrainOp {ι n : Type*} [Fintype ι] (φ : ι → ℝ)
    (A : ι → Matrix n n ℝ) :
    skewBlock (coarseGrainOp φ A) = coarseGrainOp φ (fun c ↦ skewBlock (A c)) := by
  ext i j
  simp only [skewBlock_apply, coarseGrainOp_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Skew-symmetry $\mathsf{L}_c^T = -\mathsf{L}_c$ is preserved under arbitrary kernel weights. -/
theorem transpose_coarseGrainOp_eq_neg_of_skew {ι n : Type*} [Fintype ι] (φ : ι → ℝ)
    {L : ι → Matrix n n ℝ} (hL : ∀ c, (L c)ᵀ = -L c) :
    (coarseGrainOp φ L)ᵀ = -coarseGrainOp φ L := by
  ext i j
  have hc : ∀ c, L c j i = -L c i j := fun c ↦ by change (L c)ᵀ i j = (-L c) i j; rw [hL c]
  simp [hc, Finset.sum_neg_distrib]

/-- Nonnegative kernel averaging preserves positive semidefiniteness of dissipative blocks. -/
theorem posSemidef_coarseGrainOp {ι n : Type*} [Fintype ι] {φ : ι → ℝ} (hφ : ∀ c, 0 ≤ φ c)
    {D : ι → Matrix n n ℝ} (hD : ∀ c, (D c).PosSemidef) : (coarseGrainOp φ D).PosSemidef := by
  rw [coarseGrainOp_def]; exact Matrix.posSemidef_sum Finset.univ fun c _ ↦ (hD c).smul (hφ c)

/-- Normalised nonnegative kernel averaging ($\sum_c \phi_c = 1$) preserves strict positive
definiteness of contact-level dissipative blocks. -/
theorem posDef_coarseGrainOp {ι n : Type*} [Fintype ι] {φ : ι → ℝ} (hφ : ∀ c, 0 ≤ φ c)
    (hnorm : ∑ c, φ c = 1) {D : ι → Matrix n n ℝ} (hD : ∀ c, (D c).PosDef) :
    (coarseGrainOp φ D).PosDef := by
  classical
  have hex : ∃ c₀, 0 < φ c₀ := by
    by_contra! hle; simp [fun c ↦ le_antisymm (hle c) (hφ c)] at hnorm
  obtain ⟨c₀, hc₀⟩ := hex
  rw [coarseGrainOp_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  exact ((hD c₀).smul hc₀).add_posSemidef
    (Matrix.posSemidef_sum _ fun c _ ↦ (hD c).posSemidef.smul (hφ c))

/-- Macroscopic entropy production equals the kernel-weighted sum of symmetric dissipation. -/
theorem entropyProd_coarseGrainOp_eq_symmBlock {ι n : Type*} [Fintype ι] [Fintype n]
    (φ : ι → ℝ) (A : ι → Matrix n n ℝ) (X : n → ℝ) :
    entropyProd (coarseGrainOp φ A) X = ∑ c, φ c * dotProduct X (symmBlock (A c) *ᵥ X) := by
  have hswap : ∀ i, (∑ j, ∑ c, X i * (φ c * symmBlock (A c) i j * X j)) =
      ∑ c, φ c * (X i * ∑ j, symmBlock (A c) i j * X j) := fun i ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [entropyProd_eq_symmBlock, symmBlock_coarseGrainOp, dotProduct, mulVec,
    coarseGrainOp_apply, Finset.mul_sum, Finset.sum_mul, hswap]
  rw [Finset.sum_comm]

/-- Coarse-graining contact-scale VMC Gateway matrices yields a macroscopic VMC Gateway matrix
with homogenised couplings $\langle L_{VM} \rangle$ and $\langle L_{MC} \rangle$, preserving
kinematic shielding $\langle L \rangle_{VC} = 0$. -/
theorem coarseGrainOp_vmcContactMatrix {ι : Type*} [Fintype ι] (φ : ι → ℝ) (lVM lMC : ι → ℝ) :
    coarseGrainOp φ (fun c ↦ vmcContactMatrix (lVM c) (lMC c)) =
      vmcContactMatrix (∑ c, φ c * lVM c) (∑ c, φ c * lMC c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vmcContactMatrix_def, vmcSkewFull_def, Finset.sum_neg_distrib]

/-- Coarse-graining heterogeneous tridiagonal skew chains preserves the tridiagonal chain
topology with averaged nearest-neighbour couplings $\langle \gamma_k \rangle$. -/
theorem coarseGrainOp_skewChain {ι : Type*} [Fintype ι] (N : ℕ) (φ : ι → ℝ) (γ : ι → ℕ → ℝ) :
    coarseGrainOp φ (fun c ↦ skewChain N (γ c)) = skewChain N (fun k ↦ ∑ c, φ c * γ c k) := by
  ext i j; simp only [coarseGrainOp_apply, skewChain_apply]
  split_ifs <;> simp [Finset.sum_neg_distrib]

private lemma det_eq_zero_of_skew_odd_aux {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hN : Odd N) : L.det = 0 := by
  have h : L.det = (-1 : ℝ) ^ N * L.det := by
    conv_lhs => rw [← Matrix.det_transpose, hL, Matrix.det_neg, Fintype.card_fin]
  rw [hN.neg_one_pow, neg_one_mul] at h; linarith

/-- Parity singularity $\det \langle \mathsf{L} \rangle = 0$ survives spatial coarse-graining
for every odd channel count $N$ and every kernel weight profile $\phi$. -/
theorem det_coarseGrainOp_eq_zero_of_skew_of_odd {ι : Type*} [Fintype ι] {N : ℕ} (hN : Odd N)
    (φ : ι → ℝ) {L : ι → Matrix (Fin N) (Fin N) ℝ} (hL : ∀ c, (L c)ᵀ = -L c) :
    (coarseGrainOp φ L).det = 0 :=
  det_eq_zero_of_skew_odd_aux (transpose_coarseGrainOp_eq_neg_of_skew φ hL) hN

/-! ### 2. Conjugate-Variable Duality: Free-Piston vs. Clamped Boundaries -/

private lemma eq_const_of_hasDerivAt_zero_aux {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma hasDerivAt_dotProduct_const_left {N : ℕ} (v : Fin N → ℝ) {q : ℝ → Fin N → ℝ}
    {d : Fin N → ℝ} {t : ℝ} (hq : HasDerivAt q d t) :
    HasDerivAt (fun s ↦ dotProduct v (q s)) (dotProduct v d) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ((hasDerivAt_pi.mp hq) i).const_mul (v i)

private lemma dotProduct_null_mulVec_eq_zero {n : Type*} [Fintype n] {L : Matrix n n ℝ}
    (hL : Lᵀ = -L) {v₀ : n → ℝ} (hv₀ : L *ᵥ v₀ = 0) (q : n → ℝ) :
    dotProduct v₀ (L *ᵥ q) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hL, neg_mulVec, hv₀, neg_zero, zero_dotProduct]

/-- Pointwise equivalence between flux-space and force-space null vectors:
$\mathsf{L}\mathbf{v}_0 = \mathbf{0} \iff \mathsf{L}^T\mathbf{v}_0 = \mathbf{0}$. -/
theorem mulVec_eq_zero_iff_transpose_mulVec_eq_zero_of_skew {n : Type*} [Fintype n]
    {L : Matrix n n ℝ} (hL : Lᵀ = -L) (v₀ : n → ℝ) : L *ᵥ v₀ = 0 ↔ Lᵀ *ᵥ v₀ = 0 := by
  rw [hL, neg_mulVec, neg_eq_zero]

/-- Invariance of the Gateway null subspace under Legendre flux/force exchange:
$\ker \mathsf{L} = \ker \mathsf{L}^T$ whenever $\mathsf{L}^T = -\mathsf{L}$. -/
theorem ker_mulVecLin_eq_ker_transpose_of_skew {n : Type*} [Fintype n] {L : Matrix n n ℝ}
    (hL : Lᵀ = -L) : LinearMap.ker L.mulVecLin = LinearMap.ker Lᵀ.mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact mulVec_eq_zero_iff_transpose_mulVec_eq_zero_of_skew hL v

/-- Steady-state obstruction: if $\mathsf{L}^T = -\mathsf{L}$, $\mathsf{L}\mathbf{v}_0 =
\mathbf{0}$, and $\mathbf{v}_0 \cdot \mathbf{f}_0 \ne 0$, then $\mathsf{L}\mathbf{q} +
\mathbf{f}_0 = \mathbf{0}$ admits no solution $\mathbf{q} \in \mathbb{R}^N$. -/
theorem not_exists_steadyState_of_skew_null_forcing {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {v₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0) (hf₀ : dotProduct v₀ f₀ ≠ 0) :
    ¬ ∃ q : Fin N → ℝ, L *ᵥ q + f₀ = 0 := by
  rintro ⟨q, hq⟩
  have hdot : dotProduct v₀ (L *ᵥ q + f₀) = 0 := by rw [hq, dotProduct_zero]
  rw [dotProduct_add, dotProduct_null_mulVec_eq_zero hL hv₀ q, zero_add] at hdot
  exact hf₀ hdot

/-- Clamped steady-state obstruction: under non-orthogonal null-mode forcing, no stationary state
satisfies both $\mathsf{L}\mathbf{q}^* + \mathbf{f}_0 = \mathbf{0}$ and $\mathbf{v}_0 \cdot
\mathbf{q}^* = 0$. -/
theorem not_exists_clamped_steadyState_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {v₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0) (hf₀ : dotProduct v₀ f₀ ≠ 0) :
    ¬ ∃ q : Fin N → ℝ, L *ᵥ q + f₀ = 0 ∧ dotProduct v₀ q = 0 := by
  rintro ⟨q, hq, _⟩; exact not_exists_steadyState_of_skew_null_forcing hL hv₀ hf₀ ⟨q, hq⟩

/-- Along any kinematically clamped trajectory $\mathbf{v}_0 \cdot \mathbf{q}(t) = 0$ of
$\dot{\mathbf{q}} = \mathsf{L}\mathbf{q} + \mathbf{f}_0 - \lambda(t)\mathbf{v}_0$ with unit null
vector $\mathbf{v}_0$, the reaction multiplier equals $\lambda(t) = \mathbf{v}_0 \cdot
\mathbf{f}_0$ at every time $t$. -/
theorem clamped_lagrange_multiplier_eq {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L)
    {v₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0) (hunit : dotProduct v₀ v₀ = 1)
    {q : ℝ → Fin N → ℝ} {lam : ℝ → ℝ} (hclamp : ∀ t, dotProduct v₀ (q t) = 0)
    (hq : ∀ t, HasDerivAt q (L *ᵥ q t + f₀ - lam t • v₀) t) (t : ℝ) :
    lam t = dotProduct v₀ f₀ := by
  have hconst : HasDerivAt (fun s ↦ dotProduct v₀ (q s)) 0 t := by
    rw [show (fun s ↦ dotProduct v₀ (q s)) = fun _ ↦ (0 : ℝ) from funext hclamp]
    exact hasDerivAt_const t 0
  have hd := (hasDerivAt_dotProduct_const_left v₀ (hq t)).unique hconst
  rw [dotProduct_sub, dotProduct_add, dotProduct_null_mulVec_eq_zero hL hv₀ (q t),
    dotProduct_smul, smul_eq_mul, hunit, mul_one, zero_add, sub_eq_zero] at hd
  exact hd.symm

/-- Linear time growth of the cumulative constraint-reaction impulse $(\mathbf{v}_0 \cdot
\mathbf{f}_0) t$ whose instantaneous rate is the clamped wall multiplier $\lambda(t)$. -/
theorem hasDerivAt_clamped_reaction_impulse {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {v₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0) (hunit : dotProduct v₀ v₀ = 1)
    {q : ℝ → Fin N → ℝ} {lam : ℝ → ℝ} (hclamp : ∀ t, dotProduct v₀ (q t) = 0)
    (hq : ∀ t, HasDerivAt q (L *ᵥ q t + f₀ - lam t • v₀) t) (t : ℝ) :
    HasDerivAt (fun s ↦ dotProduct v₀ f₀ * s) (lam t) t := by
  rw [clamped_lagrange_multiplier_eq hL hv₀ hunit hclamp hq t]
  simpa using (hasDerivAt_id' t).const_mul (dotProduct v₀ f₀)

/-- Explicit kinematically clamped $N = 3$ VMC trajectory from rest under axial forcing $f_0$. -/
noncomputable def vmcClampedTraj (lVM lMC f₀ t : ℝ) : Fin 3 → ℝ :=
  let ω := Real.sqrt (lVM ^ 2 + lMC ^ 2)
  ![f₀ * (lVM ^ 2 / ω ^ 3) * Real.sin (ω * t), f₀ * (lVM / ω ^ 2) * (Real.cos (ω * t) - 1),
    -(f₀ * (lVM * lMC / ω ^ 3) * Real.sin (ω * t))]
theorem vmcClampedTraj_def (lVM lMC f₀ t : ℝ) :
    vmcClampedTraj lVM lMC f₀ t =
      let ω := Real.sqrt (lVM ^ 2 + lMC ^ 2)
      ![f₀ * (lVM ^ 2 / ω ^ 3) * Real.sin (ω * t), f₀ * (lVM / ω ^ 2) * (Real.cos (ω * t) - 1),
        -(f₀ * (lVM * lMC / ω ^ 3) * Real.sin (ω * t))] := by rfl
@[simp] theorem vmcClampedTraj_zero (lVM lMC f₀ : ℝ) : vmcClampedTraj lVM lMC f₀ 0 = 0 := by
  ext i; fin_cases i <;> simp [vmcClampedTraj_def]

private lemma vmc_norm_sq_pos {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) : 0 < lVM ^ 2 + lMC ^ 2 :=
  hω.elim (fun h ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg lMC))
    (fun h ↦ add_pos_of_nonneg_of_pos (sq_nonneg lVM) (sq_pos_of_ne_zero h))

/-- `vmcClampedTraj` is identically orthogonal to `vmcNullVec` at every time $t$. -/
theorem dotProduct_vmcNullVec_vmcClampedTraj (lVM lMC f₀ t : ℝ) :
    dotProduct (vmcNullVec lVM lMC) (vmcClampedTraj lVM lMC f₀ t) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, vmcNullVec_zero, vmcNullVec_one,
    vmcNullVec_two, vmcClampedTraj_def, cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons]; ring

/-- Non-vacuous realisation of the clamped dynamics on the $N = 3$ VMC triad with constant
Lagrange reaction multiplier `boundaryWorkRate lVM lMC f₀`. -/
theorem hasDerivAt_vmcClampedTraj {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) (f₀ t : ℝ) :
    HasDerivAt (vmcClampedTraj lVM lMC f₀)
      (vmcContactMatrix lVM lMC *ᵥ vmcClampedTraj lVM lMC f₀ t + axialForcing 3 f₀ -
        boundaryWorkRate lVM lMC f₀ • vmcNullVec lVM lMC) t := by
  have hω_ne : Real.sqrt (lVM ^ 2 + lMC ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (vmc_norm_sq_pos hω)).ne'
  have hω_sq : Real.sqrt (lVM ^ 2 + lMC ^ 2) ^ 2 = lVM ^ 2 + lMC ^ 2 :=
    Real.sq_sqrt (vmc_norm_sq_pos hω).le
  have hlin : HasDerivAt (fun s ↦ Real.sqrt (lVM ^ 2 + lMC ^ 2) * s)
      (Real.sqrt (lVM ^ 2 + lMC ^ 2)) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.sqrt (lVM ^ 2 + lMC ^ 2))
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vmcClampedTraj_def,
      vmcContactMatrix_def, vmcSkewFull_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, of_apply, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons, axialForcing_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      boundaryWorkRate_def, vmcNullVec_zero, vmcNullVec_one, vmcNullVec_two]
  · convert hlin.sin.const_mul (f₀ * (lVM ^ 2 / Real.sqrt (lVM ^ 2 + lMC ^ 2) ^ 3)) using 1
    field_simp [hω_ne]
    rw [show Real.sqrt (lVM ^ 2 + lMC ^ 2) ^ 3 =
      Real.sqrt (lVM ^ 2 + lMC ^ 2) ^ 2 * Real.sqrt (lVM ^ 2 + lMC ^ 2) by ring, hω_sq]; ring
  · convert (hlin.cos.sub_const 1).const_mul
      (f₀ * (lVM / Real.sqrt (lVM ^ 2 + lMC ^ 2) ^ 2)) using 1
    field_simp [hω_ne]; rw [hω_sq]; ring
  · convert (hlin.sin.const_mul
      (f₀ * (lVM * lMC / Real.sqrt (lVM ^ 2 + lMC ^ 2) ^ 3))).neg using 1
    field_simp [hω_ne]; ring

/-! ### 3. Spontaneous Arrest of Dilatancy Drift -/

/-- At complete shear-fabric decoupling ($L_{MC} = 0$), `boundaryWorkRate` vanishes. -/
@[simp] theorem boundaryWorkRate_arrest_zero (lVM f₀ : ℝ) : boundaryWorkRate lVM 0 f₀ = 0 := by
  rw [boundaryWorkRate_def]; simp

/-- At $L_{MC} = 0$, the VMC contact operator remains singular ($\det \mathsf{L}_3 = 0$). -/
theorem det_vmcContactMatrix_arrest (lVM : ℝ) : (vmcContactMatrix lVM 0).det = 0 := by
  simp [vmcContactMatrix_def, vmcSkewFull_def, Matrix.det_fin_three]

/-- At $L_{MC} = 0$, `vmcNullVec` equals $(0, 0, L_{VM} / |L_{VM}|)^T$. -/
theorem vmcNullVec_arrest (lVM : ℝ) : vmcNullVec lVM 0 = ![0, 0, lVM / |lVM|] := by
  ext i; fin_cases i <;> simp [Real.sqrt_sq_eq_abs]

/-- For $L_{VM} > 0$ and $L_{MC} = 0$, `vmcNullVec` aligns with $(0, 0, 1)^T$. -/
theorem vmcNullVec_arrest_of_pos {lVM : ℝ} (hlVM : 0 < lVM) :
    vmcNullVec lVM 0 = ![0, 0, 1] := by
  rw [vmcNullVec_arrest, abs_of_pos hlVM, div_self hlVM.ne']

/-- At $L_{MC} = 0$, the rotated VMC null vector is orthogonal to axial boundary forcing. -/
theorem dotProduct_vmcNullVec_arrest_axialForcing (lVM f₀ : ℝ) :
    dotProduct (vmcNullVec lVM 0) (axialForcing 3 f₀) = 0 := by
  simp [dotProduct, vmcNullVec_arrest]

/-- Closed-form harmonic $(V, M)$ trajectory at spontaneous arrest ($L_{MC} = 0$) from rest. -/
noncomputable def vmcArrestTraj (lVM f₀ t : ℝ) : Fin 3 → ℝ :=
  ![(f₀ / lVM) * Real.sin (lVM * t), (f₀ / lVM) * (Real.cos (lVM * t) - 1), 0]
theorem vmcArrestTraj_def (lVM f₀ t : ℝ) :
    vmcArrestTraj lVM f₀ t =
      ![(f₀ / lVM) * Real.sin (lVM * t), (f₀ / lVM) * (Real.cos (lVM * t) - 1), 0] := by rfl
@[simp] theorem vmcArrestTraj_apply_zero (lVM f₀ t : ℝ) :
    vmcArrestTraj lVM f₀ t 0 = (f₀ / lVM) * Real.sin (lVM * t) := by rfl
@[simp] theorem vmcArrestTraj_apply_one (lVM f₀ t : ℝ) :
    vmcArrestTraj lVM f₀ t 1 = (f₀ / lVM) * (Real.cos (lVM * t) - 1) := by rfl
@[simp] theorem vmcArrestTraj_apply_two (lVM f₀ t : ℝ) : vmcArrestTraj lVM f₀ t 2 = 0 := by rfl
@[simp] theorem vmcArrestTraj_zero (lVM f₀ : ℝ) : vmcArrestTraj lVM f₀ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- For $L_{VM} \ne 0$, `vmcArrestTraj` satisfies the forced VMC dynamics at $L_{MC} = 0$. -/
theorem hasDerivAt_vmcArrestTraj {lVM : ℝ} (hlVM : lVM ≠ 0) (f₀ t : ℝ) :
    HasDerivAt (vmcArrestTraj lVM f₀)
      (vmcContactMatrix lVM 0 *ᵥ vmcArrestTraj lVM f₀ t + axialForcing 3 f₀) t := by
  have hlin : HasDerivAt (fun s ↦ lVM * s) lVM t := by
    simpa using (hasDerivAt_id' t).const_mul lVM
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vmcArrestTraj_apply_zero,
      vmcArrestTraj_apply_one, vmcArrestTraj_apply_two, vmcContactMatrix_def, vmcSkewFull_def,
      Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, of_apply, cons_val_zero,
      cons_val_one, cons_val_two, head_cons, tail_cons, axialForcing_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  · convert hlin.sin.const_mul (f₀ / lVM) using 1; field_simp [hlVM]; ring
  · convert (hlin.cos.sub_const 1).const_mul (f₀ / lVM) using 1; field_simp [hlVM]; ring
  · simpa using hasDerivAt_const t (0 : ℝ)

private lemma forced_skew_unique_fin3 {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : Lᵀ = -L)
    {f₀ : Fin 3 → ℝ} {q₁ q₂ : ℝ → Fin 3 → ℝ} (hq₁0 : q₁ 0 = 0) (hq₂0 : q₂ 0 = 0)
    (hq₁ : ∀ t, HasDerivAt q₁ (L *ᵥ q₁ t + f₀) t)
    (hq₂ : ∀ t, HasDerivAt q₂ (L *ᵥ q₂ t + f₀) t) : q₁ = q₂ := by
  let δ : ℝ → Fin 3 → ℝ := fun t ↦ q₁ t - q₂ t
  have hδ : ∀ t, HasDerivAt δ (L *ᵥ δ t) t := fun t ↦ by
    convert (hq₁ t).fun_sub (hq₂ t) using 1; simp only [δ, mulVec_sub]; abel
  have hnorm : ∀ t, HasDerivAt (fun s ↦ dotProduct (δ s) (δ s)) 0 t := fun t ↦ by
    have hpi := hasDerivAt_pi.mp (hδ t)
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hpi i).fun_mul (hpi i)) using 1
    · rfl
    · have h2 : (∑ i : Fin 3, ((L *ᵥ δ t) i * δ t i + δ t i * (L *ᵥ δ t) i)) =
          2 * dotProduct (δ t) (L *ᵥ δ t) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2, dotProduct_mulVec_self_eq_zero_of_skew hL (δ t), mul_zero]
  funext t i
  have ht := eq_const_of_hasDerivAt_zero_aux hnorm t
  rw [show δ 0 = 0 by simp [δ, hq₁0, hq₂0], dotProduct_zero] at ht
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (δ t j)).mp ht
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hsum i (Finset.mem_univ i)))

/-- At spontaneous arrest ($L_{MC} = 0$, $L_{VM} \ne 0$), every differentiable forced VMC
trajectory from rest coincides with `vmcArrestTraj`, lies on a closed $(V, M)$ circle, and
exhibits identically zero configurational drift $q_2(t) = 0$. -/
theorem vmcArrest_circle_and_zero_config_drift {lVM : ℝ} (hlVM : lVM ≠ 0) (f₀ : ℝ)
    {q : ℝ → Fin 3 → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t, HasDerivAt q (vmcContactMatrix lVM 0 *ᵥ q t + axialForcing 3 f₀) t) (t : ℝ) :
    q t = vmcArrestTraj lVM f₀ t ∧ q t 2 = 0 ∧
      (q t 0) ^ 2 + (q t 1 + f₀ / lVM) ^ 2 = (f₀ / lVM) ^ 2 := by
  have heq : q = vmcArrestTraj lVM f₀ :=
    forced_skew_unique_fin3 (transpose_vmcContactMatrix lVM 0) hq0 (vmcArrestTraj_zero lVM f₀)
      hq (hasDerivAt_vmcArrestTraj hlVM f₀)
  rw [heq]; refine ⟨rfl, rfl, ?_⟩
  simp only [vmcArrestTraj_apply_zero, vmcArrestTraj_apply_one]
  linear_combination (f₀ / lVM) ^ 2 * Real.sin_sq_add_cos_sq (lVM * t)

/-- Continuous spontaneous-arrest limit: for $L_{VM} \ne 0$, `boundaryWorkRate` tends to $0$ as
$L_{MC} \to 0$. -/
theorem tendsto_boundaryWorkRate_nhds_zero {lVM : ℝ} (hlVM : lVM ≠ 0) (f₀ : ℝ) :
    Filter.Tendsto (fun lMC ↦ boundaryWorkRate lVM lMC f₀) (nhds 0) (nhds 0) := by
  have hcont : ContinuousAt (fun lMC : ℝ ↦ lMC * f₀ / Real.sqrt (lVM ^ 2 + lMC ^ 2)) 0 :=
    ContinuousAt.div (continuous_id.mul continuous_const).continuousAt
      (continuous_const.add (continuous_pow 2)).continuousAt.sqrt
      (by simp [Real.sqrt_sq_eq_abs, hlVM])
  have hval : (0 : ℝ) * f₀ / Real.sqrt (lVM ^ 2 + (0 : ℝ) ^ 2) = 0 := by simp
  simpa only [boundaryWorkRate_def, hval] using hcont.tendsto

/-- Continuous alignment limit of `vmcNullVec` onto $(0, 0, L_{VM} / |L_{VM}|)^T$ as
$L_{MC} \to 0$ for $L_{VM} \ne 0$. -/
theorem tendsto_vmcNullVec_nhds_zero {lVM : ℝ} (hlVM : lVM ≠ 0) :
    Filter.Tendsto (fun lMC ↦ vmcNullVec lVM lMC) (nhds 0) (nhds ![0, 0, lVM / |lVM|]) := by
  have hden : ContinuousAt (fun lMC : ℝ ↦ Real.sqrt (lVM ^ 2 + lMC ^ 2)) 0 :=
    (continuous_const.add (continuous_pow 2)).continuousAt.sqrt
  have hne : Real.sqrt (lVM ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by simp [Real.sqrt_sq_eq_abs, hlVM]
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · have hc : ContinuousAt (fun lMC : ℝ ↦ lMC / Real.sqrt (lVM ^ 2 + lMC ^ 2)) 0 :=
      ContinuousAt.div continuous_id.continuousAt hden hne
    simpa [vmcNullVec_zero, Real.sqrt_sq_eq_abs] using hc.tendsto
  · simp
  · have hc : ContinuousAt (fun lMC : ℝ ↦ lVM / Real.sqrt (lVM ^ 2 + lMC ^ 2)) 0 :=
      ContinuousAt.div continuousAt_const hden hne
    simpa [vmcNullVec_two, Real.sqrt_sq_eq_abs] using hc.tendsto

/-- For $L_{VM} > 0$, `vmcNullVec lVM lMC` converges to $(0, 0, 1)^T$ as $L_{MC} \to 0$. -/
theorem tendsto_vmcNullVec_nhds_zero_of_pos {lVM : ℝ} (hlVM : 0 < lVM) :
    Filter.Tendsto (fun lMC ↦ vmcNullVec lVM lMC) (nhds 0) (nhds ![0, 0, 1]) := by
  simpa [abs_of_pos hlVM, div_self hlVM.ne'] using tendsto_vmcNullVec_nhds_zero hlVM.ne'

end Papers.arxiv_2607_18995

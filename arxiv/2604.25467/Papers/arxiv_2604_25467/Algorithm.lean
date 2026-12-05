module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.Defs

/-!
# Algorithm 1 (SSF) Iterates and Deterministic Identities

Algorithm 1 (`alg:ssf-method`) local projected iterates, full-space reconstructions, server
aggregation and backfill updates, control-variate updates, multi-round state recursion
(`ssfStep` / `ssfIterates`), and deterministic subspace decomposition identities used in Lemmas
2--4.

## Main declarations

* Stepsize & local iterates: `effectiveStepSize`, `localProjIterates`, `localFullIterates`,
  `localGrad`, `localNoise`, `avgLocalGrad`, `avgLocalFullGrad`, `avgLocalNoise`.
* Round updates: `nextXProj`, `nextX`, `nextClientCtrl`, `nextGlobCtrl`, `RoundState`, `ssfStep`,
  `ssfIterates`.
* Key identities: `nextXProj_eq_alg_method`, `localProjIterates_sub_xProj_eq`,
  `xProj_sub_localProjIterates_K`, `nextGlobCtrl_eq_avg_nextClientCtrl`, `nextX_eq_sub_projMat`,
  `ssfIterates_ctrl_avg`, `norm_nextClientCtrl_sub_sq_eq`.

## Source correspondence

* `method.tex` (`sec:method`): Equations (5)--(7) and Algorithm 1.
* `theory.tex` (`sec:theory`): `eq:Delta_sum_representation_tight`, `eq:proj_gap_expansion`,
  `eq:full_update_final`, `eq:AiBi-orthogonal-tight`.
-/

public section

noncomputable section

open Filter Finset
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section Algorithm1

/-- Effective global step size `η̃ := η_g * η_l * K`. -/
def effectiveStepSize (ηg ηl : ℝ) (K : ℕ) : ℝ := ηg * ηl * K

/-- Definitional expansion of `effectiveStepSize`. -/
theorem effectiveStepSize_def (ηg ηl : ℝ) (K : ℕ) :
    effectiveStepSize ηg ηl K = ηg * ηl * K := by rfl

/-- Projected local iterates `y_{i,proj}^{t,k} ∈ ℝ^r` initialized at `P x`. -/
def localProjIterates {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) : ℕ → EuclideanSpace ℝ (Fin r)
  | 0 => xProj P x
  | k + 1 =>
    if hk : k < K then
      let yk := Pᵀ.toEuclideanLin (localProjIterates g ηl P x cClient cGlob ξ i k) + xRes P x
      let gk := g i yk (ξ i ⟨k, hk⟩)
      localProjIterates g ηl P x cClient cGlob ξ i k -
        ηl • (xProj P gk - xProj P (cClient i) + xProj P cGlob)
    else localProjIterates g ηl P x cClient cGlob ξ i k

@[simp]
theorem localProjIterates_zero {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) :
    localProjIterates g ηl P x cClient cGlob ξ i 0 = xProj P x := by rfl

theorem localProjIterates_succ_of_lt {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) {k : ℕ} (hk : k < K) :
    localProjIterates g ηl P x cClient cGlob ξ i (k + 1) =
      localProjIterates g ηl P x cClient cGlob ξ i k -
        ηl • (xProj P (g i
          (Pᵀ.toEuclideanLin (localProjIterates g ηl P x cClient cGlob ξ i k) + xRes P x)
          (ξ i ⟨k, hk⟩)) - xProj P (cClient i) + xProj P cGlob) := by
  simp [localProjIterates, hk]

theorem localProjIterates_succ_of_not_lt {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) {k : ℕ} (hk : ¬ k < K) :
    localProjIterates g ηl P x cClient cGlob ξ i (k + 1) =
      localProjIterates g ηl P x cClient cGlob ξ i k := by
  simp [localProjIterates, hk]

/-- Reconstructed full-space local iterate `y_i^{t,k} = Pᵀ y_{i,proj}^{t,k} + x_res`. -/
def localFullIterates {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  Pᵀ.toEuclideanLin (localProjIterates g ηl P x cClient cGlob ξ i k) + xRes P x

/-- Definitional expansion of `localFullIterates`. -/
theorem localFullIterates_def {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : ℕ) :
    localFullIterates g ηl P x cClient cGlob ξ i k =
      Pᵀ.toEuclideanLin (localProjIterates g ηl P x cClient cGlob ξ i k) + xRes P x := by rfl

/-- At local step `0`, the reconstructed iterate equals `x`. -/
@[simp]
theorem localFullIterates_zero {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) :
    localFullIterates g ηl P x cClient cGlob ξ i 0 = x := by
  rw [localFullIterates_def, localProjIterates_zero, transpose_xProj_add_xRes]

/-- Local stochastic gradient `g_i^{t,k} = g_i(y_i^{t,k}; ξ_i^{t,k})`. -/
def localGrad {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  g i (localFullIterates g ηl P x cClient cGlob ξ i k.1) (ξ i k)

/-- Definitional expansion of `localGrad`. -/
theorem localGrad_def {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : Fin K) :
    localGrad g ηl P x cClient cGlob ξ i k =
      g i (localFullIterates g ηl P x cClient cGlob ξ i k.1) (ξ i k) := by rfl

/-- Local gradient noise `ξ_i^{t,k} := g_i^{t,k} - ∇F_i(y_i^{t,k})`. -/
def localNoise {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  localGrad g ηl P x cClient cGlob ξ i k -
    gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1)

/-- Definitional expansion of `localNoise`. -/
theorem localNoise_def {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : Fin K) :
    localNoise gradF g ηl P x cClient cGlob ξ i k =
      localGrad g ηl P x cClient cGlob ξ i k -
        gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) := by rfl

/-- Averaged full gradients `ḡ_t = (1 / (N K)) ∑_{i,k} ∇F_i(y_i^{t,k})`. -/
def avgLocalFullGrad {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) : EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
    gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1)

/-- Definitional expansion of `avgLocalFullGrad`. -/
theorem avgLocalFullGrad_def {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    avgLocalFullGrad gradF g ηl P x cClient cGlob ξ =
      ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) := by rfl

/-- Averaged local noise `ξ̄_t = (1 / (N K)) ∑_{i,k} ξ_i^{t,k}`. -/
def avgLocalNoise {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) : EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, localNoise gradF g ηl P x cClient cGlob ξ i k

/-- Definitional expansion of `avgLocalNoise`. -/
theorem avgLocalNoise_def {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    avgLocalNoise gradF g ηl P x cClient cGlob ξ =
      ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        localNoise gradF g ηl P x cClient cGlob ξ i k := by rfl

/-- Decomposition of the averaged stochastic gradient as `ḡ_t + ξ̄_t`. -/
theorem avgLocalGrad_eq_add {d r N K : ℕ} {Ωs : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k =
      avgLocalFullGrad gradF g ηl P x cClient cGlob ξ +
        avgLocalNoise gradF g ηl P x cClient cGlob ξ := by
  rw [avgLocalFullGrad_def, avgLocalNoise_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localNoise_def, add_sub_cancel]

/-- Reconstruction difference `y_i^{t,k} - x = Pᵀ (y_{i,proj}^{t,k} - x_proj)`. -/
theorem localFullIterates_sub_eq_proj_transpose {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : ℕ) :
    localFullIterates g ηl P x cClient cGlob ξ i k - x =
      Pᵀ.toEuclideanLin (localProjIterates g ηl P x cClient cGlob ξ i k - xProj P x) := by
  rw [localFullIterates_def, map_sub]
  conv_lhs => rhs; rw [← transpose_xProj_add_xRes P x]
  abel

/-- Norm equality `‖y_i^{t,k} - x‖ = ‖y_{i,proj}^{t,k} - x_proj‖` when
`Pᵀ.IsOrthonormalCols`. -/
theorem norm_localFullIterates_sub {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) {P : Matrix (Fin r) (Fin d) ℝ} (hP : Pᵀ.IsOrthonormalCols)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ωs) (i : Fin N) (k : ℕ) :
    ‖localFullIterates g ηl P x cClient cGlob ξ i k - x‖ =
      ‖localProjIterates g ηl P x cClient cGlob ξ i k - xProj P x‖ := by
  rw [localFullIterates_sub_eq_proj_transpose, norm_transpose_toEuclideanLin hP]

/-- Updated projected model
`x_proj^{t+1} = x_proj^t - (η_g / N) ∑_i (x_proj^t - y_{i,proj}^{t,K})`. -/
def nextXProj {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) : EuclideanSpace ℝ (Fin r) :=
  xProj P x -
    (ηg / N) • ∑ i : Fin N, (xProj P x - localProjIterates g ηl P x cClient cGlob ξ i K)

/-- Definitional expansion of `nextXProj`. -/
theorem nextXProj_def {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    nextXProj g ηg ηl P x cClient cGlob ξ =
      xProj P x -
        (ηg / N) • ∑ i : Fin N,
          (xProj P x - localProjIterates g ηl P x cClient cGlob ξ i K) := by rfl

/-- Backfilled ambient model `x^{t+1} = Pᵀ x_proj^{t+1} + x_res^t`. -/
def nextX {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) : EuclideanSpace ℝ (Fin d) :=
  Pᵀ.toEuclideanLin (nextXProj g ηg ηl P x cClient cGlob ξ) + xRes P x

/-- Definitional expansion of `nextX`. -/
theorem nextX_def {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    nextX g ηg ηl P x cClient cGlob ξ =
      Pᵀ.toEuclideanLin (nextXProj g ηg ηl P x cClient cGlob ξ) + xRes P x := by rfl

/-- Updated client control variate `c_i^{t+1} = (I - 𝒫) c_i^t + (1 / K) 𝒫 ∑_k g_i^{t,k}`. -/
def nextClientCtrl {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (1 - projMat P).toEuclideanLin (cClient i) +
    (K : ℝ)⁻¹ • (projMat P).toEuclideanLin (∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k)

/-- Definitional expansion of `nextClientCtrl`. -/
theorem nextClientCtrl_def {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) :
    nextClientCtrl g ηl P x cClient cGlob ξ i =
      (1 - projMat P).toEuclideanLin (cClient i) +
        (K : ℝ)⁻¹ • (projMat P).toEuclideanLin
          (∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) := by rfl

/-- Updated global control variate `c^{t+1} = (1 / (N K)) 𝒫 ∑_{i,k} g_i^{t,k} + c_res^t`. -/
def nextGlobCtrl {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) : EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ) * K)⁻¹ • (projMat P).toEuclideanLin
    (∑ i : Fin N, ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) + xRes P cGlob

/-- Definitional expansion of `nextGlobCtrl`. -/
theorem nextGlobCtrl_def {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    nextGlobCtrl g ηl P x cClient cGlob ξ =
      ((N : ℝ) * K)⁻¹ • (projMat P).toEuclideanLin
        (∑ i : Fin N, ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) + xRes P cGlob := by
  rfl

/-- Exact match with Algorithm 1 (`method.tex:95`) when `η_l ≠ 0` and `K ≠ 0`. -/
theorem nextXProj_eq_alg_method {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    {ηg ηl : ℝ} (hηl : ηl ≠ 0) (hK : K ≠ 0) (P : Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ωs) :
    nextXProj g ηg ηl P x cClient cGlob ξ =
      xProj P x - (ηg * (ηl * K / N)) • ∑ i : Fin N,
        (ηl * K)⁻¹ • (xProj P x - localProjIterates g ηl P x cClient cGlob ξ i K) := by
  have hden : ηl * K ≠ 0 := mul_ne_zero hηl (Nat.cast_ne_zero.2 hK)
  rw [nextXProj_def, ← Finset.smul_sum, smul_smul]
  congr 2
  field_simp [hden]

/-- Unrolling local projected iterates (`eq:Delta_sum_representation_tight`,
`eq:proj_gap_expansion`). -/
theorem localProjIterates_sub_xProj_eq {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) :
    ∀ (k : ℕ) (hk : k ≤ K), localProjIterates g ηl P x cClient cGlob ξ i k - xProj P x =
      -ηl • ∑ j : Fin k,
        (xProj P (localGrad g ηl P x cClient cGlob ξ i ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) -
          xProj P (cClient i) + xProj P cGlob) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    rw [localProjIterates_succ_of_lt g ηl P x cClient cGlob ξ i hk_lt]
    have ihk := ih hk_lt.le
    rw [sub_right_comm, ihk, Fin.sum_univ_castSucc]
    simp only [localGrad_def, localFullIterates_def, Fin.val_last, Fin.val_castSucc,
      neg_smul, smul_add]
    abel

/-- At `k = K`, the projected gap equals `-η_l ∑_{k : Fin K} (P g_i^{t,k} - c_{i,proj} + c_proj)`.
-/
theorem xProj_sub_localProjIterates_K {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) (i : Fin N) :
    xProj P x - localProjIterates g ηl P x cClient cGlob ξ i K =
      ηl • ∑ k : Fin K,
        (xProj P (localGrad g ηl P x cClient cGlob ξ i k) -
          xProj P (cClient i) + xProj P cGlob) := by
  have h := localProjIterates_sub_xProj_eq g ηl P x cClient cGlob ξ i K le_rfl
  have h' : xProj P x - localProjIterates g ηl P x cClient cGlob ξ i K =
      -(localProjIterates g ηl P x cClient cGlob ξ i K - xProj P x) := (neg_sub _ _).symm
  rw [h', h, neg_smul, neg_neg]

/-- `nextGlobCtrl` preserves the control-variate average `c^{t+1} = (1 / N) ∑_i c_i^{t+1}`
whenever `c^t = (1 / N) ∑_i c_i^t`. -/
theorem nextGlobCtrl_eq_avg_nextClientCtrl {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) {cGlob : EuclideanSpace ℝ (Fin d)}
    (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    (ξ : Fin N → Fin K → Ωs) :
    nextGlobCtrl g ηl P x cClient cGlob ξ =
      (N : ℝ)⁻¹ • ∑ i : Fin N, nextClientCtrl g ηl P x cClient cGlob ξ i := by
  rw [nextGlobCtrl_def]
  simp_rw [nextClientCtrl_def]
  rw [Finset.sum_add_distrib, smul_add]
  have h1 : xRes P cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, (1 - projMat P).toEuclideanLin (cClient i) := by
    rw [xRes_eq_one_sub_projMat, hc, map_smul, map_sum]
  have h2 : ((N : ℝ) * K)⁻¹ • (projMat P).toEuclideanLin
      (∑ i : Fin N, ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) =
      (N : ℝ)⁻¹ • ∑ i : Fin N,
        (K : ℝ)⁻¹ • (projMat P).toEuclideanLin
          (∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) := by
    rw [← Finset.smul_sum, map_sum, smul_smul, mul_inv_rev, mul_comm (K : ℝ)⁻¹ (N : ℝ)⁻¹]
  rw [h1, h2, add_comm]

/-- Full-space update identity (`theory.tex:391`): when `cGlob = (1 / N) ∑_i cClient i`,
`nextX = x - η̃ 𝒫 ((1 / (N K)) ∑_{i,k} g_i^{t,k})`. -/
theorem nextX_eq_sub_projMat {d r N K : ℕ} {Ωs : Type*} (hN : 0 < N) (hK : 0 < K)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) {cGlob : EuclideanSpace ℝ (Fin d)}
    (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    (ξ : Fin N → Fin K → Ωs) :
    nextX g ηg ηl P x cClient cGlob ξ =
      x - effectiveStepSize ηg ηl K • (projMat P).toEuclideanLin
        (((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hc_sum : ∑ i : Fin N, (xProj P (cClient i) - xProj P cGlob) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hc, xProj_def, map_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne,
      one_smul, map_sum]
    simp only [xProj_def, sub_self]
  have hgap : ∑ i : Fin N, (xProj P x - localProjIterates g ηl P x cClient cGlob ξ i K) =
      ηl • ∑ i : Fin N, ∑ k : Fin K, xProj P (localGrad g ηl P x cClient cGlob ξ i k) := by
    simp_rw [xProj_sub_localProjIterates_K]
    rw [← Finset.smul_sum]
    congr 1
    calc ∑ i : Fin N, ∑ k : Fin K,
            (xProj P (localGrad g ηl P x cClient cGlob ξ i k) - xProj P (cClient i) +
              xProj P cGlob)
        = (∑ i : Fin N, ∑ k : Fin K, xProj P (localGrad g ηl P x cClient cGlob ξ i k)) -
            (K : ℕ) • ∑ i : Fin N, (xProj P (cClient i) - xProj P cGlob) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_sub, Finset.smul_sum]
          rw [← mul_smul, mul_comm N K, mul_smul]
          abel
      _ = ∑ i : Fin N, ∑ k : Fin K, xProj P (localGrad g ηl P x cClient cGlob ξ i k) := by
          rw [hc_sum, smul_zero, sub_zero]
  rw [nextX_def, nextXProj_def, hgap, smul_smul, map_sub, map_smul, sub_add_eq_add_sub,
    transpose_xProj_add_xRes, effectiveStepSize_def]
  congr 1
  have hproj_sum : Pᵀ.toEuclideanLin
      (∑ i : Fin N, ∑ k : Fin K, xProj P (localGrad g ηl P x cClient cGlob ξ i k)) =
      (projMat P).toEuclideanLin
        (∑ i : Fin N, ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) := by
    simp only [xProj_def]
    simp_rw [← map_sum]
    rw [← mul_toEuclideanLin, projMat_def]
  rw [hproj_sum, map_smul, smul_smul]
  congr 1
  field_simp [hN_ne, hK_ne]

/-- Full-space update decomposed into averaged true gradients and noise (`eq:full_update_final`). -/
theorem nextX_eq_sub_projMat_avg {d r N K : ℕ} {Ωs : Type*} (hN : 0 < N) (hK : 0 < K)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) {cGlob : EuclideanSpace ℝ (Fin d)}
    (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    (ξ : Fin N → Fin K → Ωs) :
    nextX g ηg ηl P x cClient cGlob ξ =
      x - effectiveStepSize ηg ηl K • (projMat P).toEuclideanLin
        (avgLocalFullGrad gradF g ηl P x cClient cGlob ξ +
          avgLocalNoise gradF g ηl P x cClient cGlob ξ) := by
  rw [nextX_eq_sub_projMat hN hK g ηg ηl P x cClient hc ξ, avgLocalGrad_eq_add]

/-- Orthogonal subspace split of `‖c_i^{t+1} - v‖ ^ 2` (`eq:AiBi-orthogonal-tight`). -/
theorem norm_nextClientCtrl_sub_sq_eq {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) {P : Matrix (Fin r) (Fin d) ℝ} (hP : Pᵀ.IsOrthonormalCols)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ωs) (i : Fin N)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖nextClientCtrl g ηl P x cClient cGlob ξ i - v‖ ^ 2 =
      ‖(1 - projMat P).toEuclideanLin (cClient i - v)‖ ^ 2 +
        ‖(projMat P).toEuclideanLin
          ((K : ℝ)⁻¹ • ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k - v)‖ ^ 2 := by
  have hsplit : v = (1 - projMat P).toEuclideanLin v + (projMat P).toEuclideanLin v := by
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin, sub_add_cancel]
  have h1 : (1 - projMat P).toEuclideanLin (cClient i - v) =
      (1 - projMat P).toEuclideanLin (cClient i) - (1 - projMat P).toEuclideanLin v :=
    map_sub _ _ _
  have h2 : (projMat P).toEuclideanLin
      ((K : ℝ)⁻¹ • ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k - v) =
      (K : ℝ)⁻¹ • (projMat P).toEuclideanLin
        (∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k) -
        (projMat P).toEuclideanLin v := by
    rw [map_sub, map_smul]
  have hdiff : nextClientCtrl g ηl P x cClient cGlob ξ i - v =
      (1 - projMat P).toEuclideanLin (cClient i - v) +
        (projMat P).toEuclideanLin
          ((K : ℝ)⁻¹ • ∑ k : Fin K, localGrad g ηl P x cClient cGlob ξ i k - v) := by
    rw [nextClientCtrl_def, h1, h2]
    conv_lhs => rhs; rw [hsplit]
    abel
  rw [hdiff, norm_one_sub_projMat_add_projMat_sq hP]

/-- One-round state bundle `(x, c_client, c_glob)`. -/
structure RoundState (d N : ℕ) where
  /-- Current global model vector `x^t ∈ ℝ^d`. -/
  model : EuclideanSpace ℝ (Fin d)
  /-- Per-client control variates `c_i^t ∈ ℝ^d`. -/
  clientCtrl : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Global averaged control variate `c^t ∈ ℝ^d`. -/
  globCtrl : EuclideanSpace ℝ (Fin d)

/-- Single-round SSF transition `(x^t, c_i^t, c^t) ↦ (x^{t+1}, c_i^{t+1}, c^{t+1})`. -/
def ssfStep {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (s : RoundState d N)
    (ξ : Fin N → Fin K → Ωs) : RoundState d N :=
  ⟨nextX g ηg ηl P s.model s.clientCtrl s.globCtrl ξ,
   nextClientCtrl g ηl P s.model s.clientCtrl s.globCtrl ξ,
   nextGlobCtrl g ηl P s.model s.clientCtrl s.globCtrl ξ⟩

@[simp]
theorem ssfStep_model {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (s : RoundState d N)
    (ξ : Fin N → Fin K → Ωs) :
    (ssfStep g ηg ηl P s ξ).model = nextX g ηg ηl P s.model s.clientCtrl s.globCtrl ξ := by rfl

@[simp]
theorem ssfStep_clientCtrl {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (s : RoundState d N)
    (ξ : Fin N → Fin K → Ωs) :
    (ssfStep g ηg ηl P s ξ).clientCtrl =
      nextClientCtrl g ηl P s.model s.clientCtrl s.globCtrl ξ := by rfl

@[simp]
theorem ssfStep_globCtrl {d r N K : ℕ} {Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (s : RoundState d N)
    (ξ : Fin N → Fin K → Ωs) :
    (ssfStep g ηg ηl P s ξ).globCtrl =
      nextGlobCtrl g ηl P s.model s.clientCtrl s.globCtrl ξ := by rfl

/-- Multi-round SSF iterate sequence generated by projector stream `P` and noise stream `ξ`. -/
def ssfIterates {d r N K : ℕ} {Ω Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (s₀ : RoundState d N)
    (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
    (ξ : ℕ → Ω → Fin N → Fin K → Ωs) : ℕ → Ω → RoundState d N
  | 0, _ => s₀
  | t + 1, ω => ssfStep g ηg ηl (P t ω) (ssfIterates g ηg ηl s₀ P ξ t ω) (ξ t ω)

@[simp]
theorem ssfIterates_zero {d r N K : ℕ} {Ω Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (s₀ : RoundState d N) (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
    (ξ : ℕ → Ω → Fin N → Fin K → Ωs) (ω : Ω) :
    ssfIterates g ηg ηl s₀ P ξ 0 ω = s₀ := by rfl

@[simp]
theorem ssfIterates_succ {d r N K : ℕ} {Ω Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) (s₀ : RoundState d N) (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
    (ξ : ℕ → Ω → Fin N → Fin K → Ωs) (t : ℕ) (ω : Ω) :
    ssfIterates g ηg ηl s₀ P ξ (t + 1) ω =
      ssfStep g ηg ηl (P t ω) (ssfIterates g ηg ηl s₀ P ξ t ω) (ξ t ω) := by rfl

/-- Inductive preservation of `c^t = (1 / N) ∑_i c_i^t` across all rounds `t`. -/
theorem ssfIterates_ctrl_avg {d r N K : ℕ} {Ω Ωs : Type*}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηg ηl : ℝ) {s₀ : RoundState d N}
    (hs₀ : s₀.globCtrl = (N : ℝ)⁻¹ • ∑ i : Fin N, s₀.clientCtrl i)
    (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
    (ξ : ℕ → Ω → Fin N → Fin K → Ωs) (t : ℕ) (ω : Ω) :
    (ssfIterates g ηg ηl s₀ P ξ t ω).globCtrl =
      (N : ℝ)⁻¹ • ∑ i : Fin N, (ssfIterates g ηg ηl s₀ P ξ t ω).clientCtrl i := by
  induction t with
  | zero => exact hs₀
  | succ t ih =>
    rw [ssfIterates_succ, ssfStep_globCtrl, ssfStep_clientCtrl]
    exact nextGlobCtrl_eq_avg_nextClientCtrl g ηl (P t ω)
      (ssfIterates g ηg ηl s₀ P ξ t ω).model
      (ssfIterates g ηg ηl s₀ P ξ t ω).clientCtrl ih (ξ t ω)

end Algorithm1

end Papers.arxiv_2604_25467

end

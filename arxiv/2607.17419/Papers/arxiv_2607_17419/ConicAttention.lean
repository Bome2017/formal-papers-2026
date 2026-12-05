module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayoub Ghriss, Sourav Chakraborty,
   "Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones",
   arXiv:2607.17419 (v1), https://arxiv.org/abs/2607.17419. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmetricCone
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Symmetric-Cone Linear Attention, RKHS Feature Geometry, and Output-Level Gating

This module formalizes the kernelized linear attention recurrence, exponential RKHS feature norm
and RMSNorm temperature lift, symmetric-cone admissibility assumptions, parameter-free output-level
convex gating, Koecher–Vinberg decomposition into irreducible symmetric cones, and classical
orthant, Lorentz, and positive semidefinite feature maps from `arXiv:2607.17419v1` under standard
Lean axioms:

1. **Causal softmax attention and linearized Hilbert-space recurrence**: `causalSoftmaxDenom`,
   `causalSoftmaxAttention`, `conicRankOneCLM`, `linAttStateS`, `linAttStateZ`, `linAttReadout`,
   `linAttStateMat`, strict softmax-denominator positivity, additive state recurrences, coordinate
   matrix correspondence, and exact bilinear kernel factorization.
2. **Exponential RKHS feature norm and RMSNorm temperature lift**: `expTensorVec`, `expKernel`,
   `expFeatureTerm`, `expFeatureSeq`, `expKernelMatrix`, `posSemidef_expKernelMatrix`, Hilbert
   direct-sum reproducing identity `inner_expFeatureSeq`, sphere feature norm `lem_exp_norm`, and
   the `ℝ^{d+1}` unit-vector lift `rmsDiagGain`, `rmsFusedKey`, `rmsLiftedQuery`, `rmsLiftedKey`,
   `rms_temperature_lift`.
3. **Standing cone assumptions and parameter-free output gating**: `IsSelfDualConeFeature`,
   `IsIsometricEquivariantFeature`, `ProperCone.IsHomogeneous`, nonnegativity and orthogonal
   kernel invariance, and convex readout interpolation `linAttReadout_eq_outputGate` with boundary
   reduction `linAttReadout_eq_of_outputGatePrevDenom_eq_zero`.
4. **Koecher–Vinberg decomposition, classical feature maps, and joint non-vacuity**:
   `koecher_vinberg_decomposition`, `koecher_vinberg_uniqueness`,
   `koecher_vinberg_ordinary_real_families`, `reluEpsFeature`, `eluPlusOneFeature`,
   `lorentzBoundaryFeature`, `kataLorentzFeature`, `kataLorentzSplitFeature`, `psdRankOneFeature`,
   `cholesky_frobenius_trace_eq_sum_sq`, `ldl_frobenius_trace_eq_sum_sq`, and simultaneous
   intended-domain non-vacuity `conic_attention_joint_nonvacuity`.

## Source correspondence

Compiled source in `arXiv:2607.17419v1`:
- : `causalSoftmaxDenom`, `causalSoftmaxDenom_pos`,
  `causalSoftmaxAttention`.
- : `conicRankOneCLM`, `linAttStateS`, `linAttStateZ`, `linAttReadout`,
  `linAttStateMat`, `linAttStateMat_transpose_mulVec`, `linAttStateS_succ`, `linAttStateZ_succ`,
  `linAttReadout_eq_kernel_weighted_sum`.
- : `expTensorVec`, `expKernel`, `expFeatureSeq`, `inner_expFeatureSeq`,
  `norm_expFeatureSeq_sq`, `norm_expFeatureSeq_of_mem_sphere`, `lem_exp_norm`,
  `posSemidef_expKernelMatrix`, `rkhs_kerFun_norm_sq_expKernel`.
- , , :
  `rmsUnitNormalize`, `rmsDiagGain`, `rmsLogit`, `rmsFusedKey`, `rmsLogit_eq_inner_rmsFusedKey`,
  `norm_rmsFusedKey_sq_le_l2_opNorm_sq`, `rmsLiftedQuery`, `rmsLiftedKey`, `rms_temperature_lift`.
- , , : `IsSelfDualConeFeature`,
  `IsSelfDualConeFeature.inner_nonneg`, `IsIsometricEquivariantFeature`,
  `IsIsometricEquivariantFeature.inner_map_eq`,
  `isSymmetricCone_of_selfDualConeFeature_and_homogeneous`.
- , : `linAttPrevStateS`, `linAttPrevStateZ`,
  `outputGatePrevDenom`, `outputGateCurScore`, `outputGateCurDenom`, `outputGateAlpha`,
  `outputGateBeta`, `outputGatePrevReadout`, `outputGate_weights_convex`,
  `linAttReadout_eq_outputGate`, `linAttReadout_eq_of_outputGatePrevDenom_eq_zero`.
- , : `koecher_vinberg_decomposition`,
  `koecher_vinberg_uniqueness`, `koecher_vinberg_ordinary_real_families`, `reluEpsFeature`,
  `eluPlusOneFeature`, `lorentzBoundaryFeature`, `kataLorentzFeature`, `kataLorentzSplitFeature`,
  `psdRankOneFeature`, `cholesky_frobenius_trace_eq_sum_sq`, `ldl_frobenius_trace_eq_sum_sq`,
  `conic_attention_joint_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_17419

open scoped ENNReal Matrix

/-! ### 1. Causal Softmax Attention and Linearized Attention -/

section CausalAndLinearAttention

variable {T d d_v n_ψ : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Causal softmax denominator $\sum_{i \le t} \exp(\langle q_t, k_i \rangle)$ at token `t`. -/
noncomputable def causalSoftmaxDenom (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : ℝ :=
  ∑ i : Fin T, if i ≤ t then Real.exp (inner ℝ (q t) (k i)) else 0

/-- Definitional expansion of `causalSoftmaxDenom`. -/
lemma causalSoftmaxDenom_def (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    causalSoftmaxDenom q k t =
      ∑ i : Fin T, if i ≤ t then Real.exp (inner ℝ (q t) (k i)) else 0 := rfl
/-- Evaluation formula for `causalSoftmaxDenom`. -/
@[simp, grind =] lemma causalSoftmaxDenom_apply (q k : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : causalSoftmaxDenom q k t =
      ∑ i : Fin T, if i ≤ t then Real.exp (inner ℝ (q t) (k i)) else 0 := rfl
/-- The causal softmax denominator is strictly positive at every token `t : Fin T`. -/
theorem causalSoftmaxDenom_pos (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    0 < causalSoftmaxDenom q k t := by
  rw [causalSoftmaxDenom_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨t, Finset.mem_univ t, ?_⟩
  · split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]; exact Real.exp_pos _

/-- Per-head causal softmax attention readout
$(\sum_{i \le t} \exp(\langle q_t, k_i \rangle))^{-1}
  \sum_{i \le t} \exp(\langle q_t, k_i \rangle) v_i$. -/
noncomputable def causalSoftmaxAttention (q k : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) : EuclideanSpace ℝ (Fin d_v) :=
  (causalSoftmaxDenom q k t)⁻¹ •
    ∑ i : Fin T, if i ≤ t then Real.exp (inner ℝ (q t) (k i)) • v i else 0

/-- Definitional expansion of `causalSoftmaxAttention`. -/
lemma causalSoftmaxAttention_def (q k : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    causalSoftmaxAttention q k v t = (causalSoftmaxDenom q k t)⁻¹ •
      ∑ i : Fin T, if i ≤ t then Real.exp (inner ℝ (q t) (k i)) • v i else 0 := rfl
/-- Evaluation formula for `causalSoftmaxAttention`. -/
@[simp, grind =] lemma causalSoftmaxAttention_apply (q k : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    causalSoftmaxAttention q k v t = (causalSoftmaxDenom q k t)⁻¹ •
      ∑ i : Fin T, if i ≤ t then Real.exp (inner ℝ (q t) (k i)) • v i else 0 := rfl
/-- At the initial token `t.val = 0`, causal softmax attention returns `v t`. -/
theorem causalSoftmaxAttention_zero (q k : Fin T → EuclideanSpace ℝ (Fin d))
    (v : Fin T → EuclideanSpace ℝ (Fin d_v)) {t : Fin T} (ht : t.val = 0) :
    causalSoftmaxAttention q k v t = v t := by
  have hle : ∀ i : Fin T, i ≤ t ↔ i = t := fun i ↦ by rw [Fin.le_def, Fin.ext_iff, ht]; omega
  rw [causalSoftmaxAttention_def, causalSoftmaxDenom_def]
  simp only [hle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact inv_smul_smul₀ (Real.exp_pos _).ne' (v t)

/-- Continuous linear rank-one operator `x ↦ ⟪x, u⟫ • w` from `E` to
`EuclideanSpace ℝ (Fin d_v)`. -/
noncomputable def conicRankOneCLM (u : E) (w : EuclideanSpace ℝ (Fin d_v)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin d_v) :=
  (innerSL ℝ u).smulRight w

/-- Definitional expansion of `conicRankOneCLM`. -/
lemma conicRankOneCLM_def (u : E) (w : EuclideanSpace ℝ (Fin d_v)) :
    conicRankOneCLM u w = (innerSL ℝ u).smulRight w := rfl
/-- Evaluation of `conicRankOneCLM u w` at `x`. -/
@[simp, grind =] lemma conicRankOneCLM_apply (u x : E) (w : EuclideanSpace ℝ (Fin d_v)) :
    conicRankOneCLM u w x = inner ℝ x u • w := by
  rw [conicRankOneCLM_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_comm]

/-- Linear attention numerator state operator
$S_t = \sum_{i \le t} |v_i\rangle \langle \psi(k_i)| : E \to \mathbb{R}^{d_v}$. -/
noncomputable def linAttStateS (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    E →L[ℝ] EuclideanSpace ℝ (Fin d_v) :=
  ∑ i : Fin T, if i ≤ t then conicRankOneCLM (ψ (k i)) (v i) else 0

/-- Definitional expansion of `linAttStateS`. -/
lemma linAttStateS_def (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    linAttStateS ψ k v t = ∑ i : Fin T, if i ≤ t then conicRankOneCLM (ψ (k i)) (v i) else 0 := rfl
/-- Vector evaluation of `linAttStateS ψ k v t` at `x : E`. -/
@[simp, grind =] lemma linAttStateS_apply_vec (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    (t : Fin T) (x : E) :
    linAttStateS ψ k v t x = ∑ i : Fin T, if i ≤ t then inner ℝ x (ψ (k i)) • v i else 0 := by
  rw [linAttStateS_def, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Linear attention normalizer state $Z_t = \sum_{i \le t} \psi(k_i) \in E$. -/
noncomputable def linAttStateZ (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : E :=
  ∑ i : Fin T, if i ≤ t then ψ (k i) else 0

omit [InnerProductSpace ℝ E] in
/-- Definitional expansion of `linAttStateZ`. -/
lemma linAttStateZ_def (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    linAttStateZ ψ k t = ∑ i : Fin T, if i ≤ t then ψ (k i) else 0 := rfl
/-- Inner product of `x` against the normalizer state `linAttStateZ ψ k t`. -/
@[simp, grind =] lemma inner_linAttStateZ_right (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) (x : E) :
    inner ℝ x (linAttStateZ ψ k t) = ∑ i : Fin T, if i ≤ t then inner ℝ x (ψ (k i)) else 0 := by
  rw [linAttStateZ_def, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Normalized linear attention readout
$z_t = \langle \psi(q_t), Z_t \rangle^{-1} S_t(\psi(q_t))$. -/
noncomputable def linAttReadout (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    (t : Fin T) : EuclideanSpace ℝ (Fin d_v) :=
  (inner ℝ (ψ (q t)) (linAttStateZ ψ k t))⁻¹ • linAttStateS ψ k v t (ψ (q t))

/-- Definitional expansion of `linAttReadout`. -/
lemma linAttReadout_def (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    (t : Fin T) : linAttReadout ψ q k v t =
      (inner ℝ (ψ (q t)) (linAttStateZ ψ k t))⁻¹ • linAttStateS ψ k v t (ψ (q t)) := rfl
/-- Coordinate matrix representation $S_t = \sum_{i \le t} \psi(k_i) v_i^\top \in
\mathbb{R}^{n_\psi \times d_v}$ when $E = \mathbb{R}^{n_\psi}$. -/
noncomputable def linAttStateMat
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n_ψ))
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  ∑ i : Fin T, if i ≤ t then Matrix.of (fun r c ↦ (ψ (k i)).ofLp r * (v i).ofLp c) else 0

/-- Definitional expansion of `linAttStateMat`. -/
lemma linAttStateMat_def (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n_ψ))
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    linAttStateMat ψ k v t =
      ∑ i : Fin T, if i ≤ t then Matrix.of (fun r c ↦ (ψ (k i)).ofLp r * (v i).ofLp c) else 0 := rfl
/-- Bridge between the matrix form $S_t^\top \psi(q_t)$ and the Hilbert-space state operator
`linAttStateS ψ k v t (ψ (q t))` on `EuclideanSpace ℝ (Fin n_ψ)`. -/
theorem linAttStateMat_transpose_mulVec
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n_ψ))
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T)
    (x : EuclideanSpace ℝ (Fin n_ψ)) :
    (linAttStateMat ψ k v t)ᵀ *ᵥ x.ofLp = (linAttStateS ψ k v t x).ofLp := by
  ext c
  rw [linAttStateMat_def, linAttStateS_apply_vec, WithLp.ofLp_sum]
  simp only [Matrix.transpose_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp

/-- Additive recurrence $S_{m+1} = S_m + |v_{m+1}\rangle \langle \psi(k_{m+1})|$ for the linear
attention numerator state. -/
theorem linAttStateS_succ (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    {m : ℕ} (hm : m + 1 < T) :
    linAttStateS ψ k v ⟨m + 1, hm⟩ =
      linAttStateS ψ k v ⟨m, by omega⟩ + conicRankOneCLM (ψ (k ⟨m + 1, hm⟩)) (v ⟨m + 1, hm⟩) := by
  rw [linAttStateS_def, linAttStateS_def]
  have hiff : ∀ i : Fin T, i < (⟨m + 1, hm⟩ : Fin T) ↔ i ≤ (⟨m, by omega⟩ : Fin T) := fun i ↦ by
    rw [Fin.lt_def, Fin.le_def]; dsimp; omega
  have hnot_le : ¬ (⟨m + 1, hm⟩ : Fin T) ≤ ⟨m, by omega⟩ := by rw [Fin.le_def]; dsimp; omega
  have hsplit : ∀ i : Fin T,
      (if i ≤ ⟨m + 1, hm⟩ then conicRankOneCLM (ψ (k i)) (v i) else 0) =
        (if i ≤ ⟨m, by omega⟩ then conicRankOneCLM (ψ (k i)) (v i) else 0) +
          (if i = ⟨m + 1, hm⟩ then conicRankOneCLM (ψ (k i)) (v i) else 0) := fun i ↦ by
    rcases lt_trichotomy i ⟨m + 1, hm⟩ with hlt | rfl | hgt
    · simp [hlt.le, hlt.ne, (hiff i).mp hlt]
    · simp [hnot_le]
    · have hi₀ : ¬ i ≤ ⟨m, by omega⟩ := fun h ↦ not_lt.mpr hgt.le ((hiff i).mpr h)
      simp [not_le.mpr hgt, hgt.ne', hi₀]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

omit [InnerProductSpace ℝ E] in
/-- Additive recurrence $Z_{m+1} = Z_m + \psi(k_{m+1})$ for the linear attention normalizer
state. -/
theorem linAttStateZ_succ (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : m + 1 < T) :
    linAttStateZ ψ k ⟨m + 1, hm⟩ = linAttStateZ ψ k ⟨m, by omega⟩ + ψ (k ⟨m + 1, hm⟩) := by
  rw [linAttStateZ_def, linAttStateZ_def]
  have hiff : ∀ i : Fin T, i < (⟨m + 1, hm⟩ : Fin T) ↔ i ≤ (⟨m, by omega⟩ : Fin T) := fun i ↦ by
    rw [Fin.lt_def, Fin.le_def]; dsimp; omega
  have hnot_le : ¬ (⟨m + 1, hm⟩ : Fin T) ≤ ⟨m, by omega⟩ := by rw [Fin.le_def]; dsimp; omega
  have hsplit : ∀ i : Fin T,
      (if i ≤ ⟨m + 1, hm⟩ then ψ (k i) else 0) =
        (if i ≤ ⟨m, by omega⟩ then ψ (k i) else 0) +
          (if i = ⟨m + 1, hm⟩ then ψ (k i) else 0) := fun i ↦ by
    rcases lt_trichotomy i ⟨m + 1, hm⟩ with hlt | rfl | hgt
    · simp [hlt.le, hlt.ne, (hiff i).mp hlt]
    · simp [hnot_le]
    · have hi₀ : ¬ i ≤ ⟨m, by omega⟩ := fun h ↦ not_lt.mpr hgt.le ((hiff i).mpr h)
      simp [not_le.mpr hgt, hgt.ne', hi₀]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Bilinear factorization equivalence between recurrent state readout and causal kernel-weighted
attention $(\sum_{i \le t} \langle \psi(q_t), \psi(k_i) \rangle)^{-1}
\sum_{i \le t} \langle \psi(q_t), \psi(k_i) \rangle v_i$. -/
theorem linAttReadout_eq_kernel_weighted_sum (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    linAttReadout ψ q k v t =
      (∑ i : Fin T, if i ≤ t then inner ℝ (ψ (q t)) (ψ (k i)) else 0)⁻¹ •
        ∑ i : Fin T, if i ≤ t then inner ℝ (ψ (q t)) (ψ (k i)) • v i else 0 := by
  rw [linAttReadout_def, inner_linAttStateZ_right, linAttStateS_apply_vec]

end CausalAndLinearAttention

/-! ### 2. Exponential RKHS Feature Norm and RMSNorm Temperature Lift -/

section ExponentialRKHSAndRMSNorm

variable {d : ℕ}
/-- Vectorized `r`-fold tensor power $x^{\otimes r} \in \mathbb{R}^{d^r}$ indexed by tuples
`Fin r → Fin d`. -/
noncomputable def expTensorVec (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin r → Fin d) :=
  WithLp.toLp 2 fun idx : Fin r → Fin d ↦ ∏ m : Fin r, x.ofLp (idx m)

/-- Definitional expansion of `expTensorVec`. -/
lemma expTensorVec_def (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    expTensorVec r x = WithLp.toLp 2 (fun idx : Fin r → Fin d ↦ ∏ m : Fin r, x.ofLp (idx m)) := rfl
/-- Coordinate evaluation of `expTensorVec r x` at `idx`. -/
@[simp, grind =] lemma expTensorVec_apply (r : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (idx : Fin r → Fin d) : (expTensorVec r x).ofLp idx = ∏ m : Fin r, x.ofLp (idx m) := rfl
/-- Inner product of `r`-fold tensor powers equals the `r`-th power of the input inner product:
$\langle x^{\otimes r}, y^{\otimes r} \rangle = \langle x, y \rangle^r$. -/
theorem inner_expTensorVec (r : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (expTensorVec r x) (expTensorVec r y) = inner ℝ x y ^ r := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [expTensorVec_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.sum_pow (fun j : Fin d ↦ y.ofLp j * x.ofLp j) r).symm

/-- Euclidean norm of `expTensorVec r x` equals `‖x‖ ^ r`. -/
theorem norm_expTensorVec (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖expTensorVec r x‖ = ‖x‖ ^ r := by
  refine (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) r)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_expTensorVec, real_inner_self_eq_norm_sq, ← pow_mul,
    mul_comm 2 r, pow_mul]

/-- Temperature-scaled exponential dot-product kernel
$K_\tau(q, k) = \exp(\langle q, k \rangle / \tau)$. -/
noncomputable def expKernel (τ : ℝ) (q k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (inner ℝ q k / τ)

/-- Definitional expansion of `expKernel`. -/
lemma expKernel_def (τ : ℝ) (q k : EuclideanSpace ℝ (Fin d)) :
    expKernel τ q k = Real.exp (inner ℝ q k / τ) := rfl
/-- Evaluation formula for `expKernel`. -/
@[simp, grind =] lemma expKernel_apply (τ : ℝ) (q k : EuclideanSpace ℝ (Fin d)) :
    expKernel τ q k = Real.exp (inner ℝ q k / τ) := rfl
/-- `r`-th component $(r! \tau^r)^{-1/2} x^{\otimes r}$ of the canonical exponential RKHS feature
map. -/
noncomputable def expFeatureTerm (τ : ℝ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin r → Fin d) :=
  √(((r.factorial : ℝ) * τ ^ r)⁻¹) • expTensorVec r x

/-- Definitional expansion of `expFeatureTerm`. -/
lemma expFeatureTerm_def (τ : ℝ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    expFeatureTerm τ r x = √(((r.factorial : ℝ) * τ ^ r)⁻¹) • expTensorVec r x := rfl
/-- The sequence `r ↦ expFeatureTerm τ r x` is square-summable in the Hilbert direct sum `lp _ 2`
for every `τ : ℝ`. -/
theorem memℓp_expFeatureTerm (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Memℓp (fun r : ℕ ↦ expFeatureTerm τ r x) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [memℓp_gen_iff (by rw [h2]; exact zero_lt_two)]
  simp only [h2, Real.rpow_two]
  have hsum : Summable (fun r : ℕ ↦ (‖x‖ ^ 2 * |τ|⁻¹) ^ r / (r.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖x‖ ^ 2 * |τ|⁻¹)).summable.congr fun r ↦ by
      simp [div_eq_inv_mul, mul_comm]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_) hsum
  rw [expFeatureTerm_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_expTensorVec,
    ← pow_mul, mul_comm r 2, pow_mul]
  set c : ℝ := ((r.factorial : ℝ) * τ ^ r)⁻¹
  have hc_le : √c ^ 2 ≤ |c| := by
    by_cases hc : 0 ≤ c
    · rw [Real.sq_sqrt hc, abs_of_nonneg hc]
    · push Not at hc
      rw [Real.sqrt_eq_zero_of_nonpos hc.le, zero_pow two_ne_zero]; exact abs_nonneg c
  have habs_c : |c| = (|τ|⁻¹) ^ r / (r.factorial : ℝ) := by
    dsimp [c]
    rw [abs_inv, abs_mul, abs_of_pos (Nat.cast_pos.mpr r.factorial_pos), abs_pow, mul_inv,
      inv_pow, div_eq_inv_mul]
  calc
    √c ^ 2 * (‖x‖ ^ 2) ^ r ≤ |c| * (‖x‖ ^ 2) ^ r :=
      mul_le_mul_of_nonneg_right hc_le (by positivity)
    _ = (‖x‖ ^ 2 * |τ|⁻¹) ^ r / (r.factorial : ℝ) := by rw [habs_c, mul_pow]; ring

/-- Canonical infinite Hilbert direct-sum RKHS feature map
$\phi_\tau(x) = \bigoplus_{r \ge 0} \frac{x^{\otimes r}}{\sqrt{r! \tau^r}}$ in
`lp (fun r : ℕ ↦ EuclideanSpace ℝ (Fin r → Fin d)) 2`. -/
noncomputable def expFeatureSeq (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lp (fun r : ℕ ↦ EuclideanSpace ℝ (Fin r → Fin d)) 2 :=
  ⟨fun r ↦ expFeatureTerm τ r x, memℓp_expFeatureTerm τ x⟩

/-- Definitional expansion of `expFeatureSeq`. -/
lemma expFeatureSeq_def (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expFeatureSeq τ x = ⟨fun r ↦ expFeatureTerm τ r x, memℓp_expFeatureTerm τ x⟩ := rfl
/-- Component projection of `expFeatureSeq τ x` at degree `r`. -/
@[simp, grind =] lemma expFeatureSeq_apply (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    expFeatureSeq τ x r = expFeatureTerm τ r x := rfl
/-- Reproducing inner-product expansion: for `0 < τ`, the Hilbert direct-sum inner product of
`expFeatureSeq τ q` and `expFeatureSeq τ k` equals `expKernel τ q k`. -/
theorem inner_expFeatureSeq {τ : ℝ} (hτ : 0 < τ) (q k : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (expFeatureSeq τ q) (expFeatureSeq τ k) = expKernel τ q k := by
  rw [lp.inner_eq_tsum, expKernel_def, Real.exp_eq_exp_ℝ]
  have hterm : ∀ r : ℕ,
      inner ℝ (expFeatureSeq τ q r) (expFeatureSeq τ k r) =
        (inner ℝ q k / τ) ^ r / (r.factorial : ℝ) := fun r ↦ by
    have hc : 0 ≤ ((r.factorial : ℝ) * τ ^ r)⁻¹ := by positivity
    rw [expFeatureSeq_apply, expFeatureSeq_apply, expFeatureTerm_def, expFeatureTerm_def,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_expTensorVec, ← mul_assoc,
      Real.mul_self_sqrt hc, div_pow, div_eq_inv_mul, mul_inv]
    ring
  simp_rw [hterm]
  simpa [div_eq_inv_mul, mul_comm] using
    (NormedSpace.expSeries_div_hasSum_exp (inner ℝ q k / τ)).tsum_eq

/-- Diagonal norm identity for `expFeatureSeq`: for `0 < τ`,
`‖expFeatureSeq τ x‖ ^ 2 = expKernel τ x x` and `expKernel τ x x = Real.exp (‖x‖ ^ 2 / τ)`. -/
theorem norm_expFeatureSeq_sq {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖expFeatureSeq τ x‖ ^ 2 = expKernel τ x x ∧
      expKernel τ x x = Real.exp (‖x‖ ^ 2 / τ) :=
  ⟨by rw [← real_inner_self_eq_norm_sq, inner_expFeatureSeq hτ],
    by rw [expKernel_def, real_inner_self_eq_norm_sq]⟩

/-- On the unit sphere $\mathbb{S}^{d-1}$, `‖expFeatureSeq τ x‖ ^ 2 = Real.exp (1 / τ)` and
`‖expFeatureSeq τ x‖ = Real.exp (1 / (2 * τ))`. -/
theorem norm_expFeatureSeq_of_mem_sphere {τ : ℝ} (hτ : 0 < τ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere 0 1) :
    ‖expFeatureSeq τ x‖ ^ 2 = Real.exp (1 / τ) ∧
      ‖expFeatureSeq τ x‖ = Real.exp (1 / (2 * τ)) := by
  have hnorm : ‖x‖ = 1 := by simpa using hx
  obtain ⟨h1, h2⟩ := norm_expFeatureSeq_sq hτ x
  have hsq : ‖expFeatureSeq τ x‖ ^ 2 = Real.exp (1 / τ) := by rw [h1, h2, hnorm, one_pow]
  have hexp_sq : Real.exp (1 / (2 * τ)) ^ 2 = Real.exp (1 / τ) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  exact ⟨hsq, (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp (hsq.trans hexp_sq.symm)⟩

/-- Full statement of the exponential RKHS feature norm identity across $\mathbb{R}^d$ and on the
unit sphere $\mathbb{S}^{d-1}$. -/
theorem lem_exp_norm {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖expFeatureSeq τ x‖ ^ 2 = expKernel τ x x ∧
      expKernel τ x x = Real.exp (‖x‖ ^ 2 / τ) ∧
      (‖x‖ = 1 →
        ‖expFeatureSeq τ x‖ ^ 2 = Real.exp (1 / τ) ∧
          ‖expFeatureSeq τ x‖ = Real.exp (1 / (2 * τ))) := by
  obtain ⟨h1, h2⟩ := norm_expFeatureSeq_sq hτ x
  exact ⟨h1, h2, fun hx ↦ norm_expFeatureSeq_of_mem_sphere hτ (by simpa using hx)⟩

/-- Scalar operator-valued kernel matrix associated to `expKernel τ` for Mathlib's `RKHS.OfKernel`
construction. -/
noncomputable def expKernelMatrix (τ : ℝ) (d : ℕ) :
    Matrix (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun q k ↦ expKernel τ q k • ContinuousLinearMap.id ℝ ℝ

/-- Positive semidefiniteness of `expKernelMatrix τ d` in the sense of `RKHS` for `0 < τ`. -/
theorem posSemidef_expKernelMatrix {τ : ℝ} (hτ : 0 < τ) (d : ℕ) :
    (expKernelMatrix τ d).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · refine Matrix.ext fun q k ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp [expKernelMatrix, Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, real_inner_comm]
  · have hterm : ∀ x x' : EuclideanSpace ℝ (Fin d), ∀ w w' : ℝ,
        inner ℝ (expKernelMatrix τ d x' x w) w' =
          inner ℝ (w • expFeatureSeq τ x) (w' • expFeatureSeq τ x') := fun x x' w w' ↦ by
      simp only [expKernelMatrix, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, inner_smul_left, inner_smul_right,
        ← inner_expFeatureSeq hτ x' x]
      rw [real_inner_comm (expFeatureSeq τ x') (expFeatureSeq τ x)]; ring
    simp only [RCLike.re_to_real, hterm]
    have hbilin : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
          inner ℝ (w • expFeatureSeq τ x) (w' • expFeatureSeq τ x')) =
        inner ℝ (vv.sum fun x w ↦ w • expFeatureSeq τ x)
          (vv.sum fun x' w' ↦ w' • expFeatureSeq τ x') := by
      simp only [Finsupp.sum]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun x _ ↦ (inner_sum _ _ _).symm
    rw [hbilin, real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Reproducing-kernel norm identity inside Mathlib's `RKHS.OfKernel (expKernelMatrix τ d)`: the
canonical kernel evaluation vector `RKHS.kerFun _ x 1` has squared norm `Real.exp (‖x‖ ^ 2 / τ)`. -/
theorem rkhs_kerFun_norm_sq_expKernel {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    let _ : Fact (expKernelMatrix τ d).PosSemidef := ⟨posSemidef_expKernelMatrix hτ d⟩
    ‖RKHS.kerFun (RKHS.OfKernel (expKernelMatrix τ d)) x 1‖ ^ 2 = Real.exp (‖x‖ ^ 2 / τ) := by
  dsimp only
  let _ : Fact (expKernelMatrix τ d).PosSemidef := ⟨posSemidef_expKernelMatrix hτ d⟩
  rw [← real_inner_self_eq_norm_sq,
    ← RKHS.kernel_inner (RKHS.OfKernel (expKernelMatrix τ d)) x x 1 1,
    RKHS.OfKernel.kernel_ofKernel]
  simp only [expKernelMatrix, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial, one_mul, expKernel_apply,
    real_inner_self_eq_norm_sq]

/-- Direction normalization $\widehat{x} = x / \lVert x \rVert_2$ underlying zero-$\epsilon$
RMSNorm. -/
noncomputable def rmsUnitNormalize (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

/-- Definitional expansion of `rmsUnitNormalize`. -/
lemma rmsUnitNormalize_def (x : EuclideanSpace ℝ (Fin d)) : rmsUnitNormalize x = ‖x‖⁻¹ • x := rfl
/-- Every nonzero vector normalizes to unit norm under `rmsUnitNormalize`. -/
theorem norm_rmsUnitNormalize {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖rmsUnitNormalize x‖ = 1 := by
  rw [rmsUnitNormalize_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Diagonal RMSNorm gain matrix $D_\gamma = c_d \, \mathrm{diag}(\gamma_q \odot \gamma_k)$. -/
def rmsDiagGain (c_d : ℝ) (γ_q γ_k : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  c_d • Matrix.diagonal fun i ↦ γ_q i * γ_k i

/-- Definitional expansion of `rmsDiagGain`. -/
lemma rmsDiagGain_def (c_d : ℝ) (γ_q γ_k : Fin d → ℝ) :
    rmsDiagGain c_d γ_q γ_k = c_d • Matrix.diagonal (fun i ↦ γ_q i * γ_k i) := rfl
/-- Entrywise formula for `rmsDiagGain`. -/
@[simp, grind =] lemma rmsDiagGain_apply (c_d : ℝ) (γ_q γ_k : Fin d → ℝ) (i j : Fin d) :
    rmsDiagGain c_d γ_q γ_k i j = if i = j then c_d * (γ_q i * γ_k i) else 0 := by
  simp [rmsDiagGain_def, Matrix.diagonal_apply, mul_ite]

/-- Scaled RMSNorm attention logit $\ell(q, k) = \widehat{q}^\top D_\gamma \widehat{k}$. -/
def rmsLogit (D_γ : Matrix (Fin d) (Fin d) ℝ) (q_hat k_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  q_hat.ofLp ⬝ᵥ (D_γ *ᵥ k_hat.ofLp)

/-- Definitional expansion of `rmsLogit`. -/
lemma rmsLogit_def (D_γ : Matrix (Fin d) (Fin d) ℝ) (q_hat k_hat : EuclideanSpace ℝ (Fin d)) :
    rmsLogit D_γ q_hat k_hat = q_hat.ofLp ⬝ᵥ (D_γ *ᵥ k_hat.ofLp) := rfl
/-- Fused key $\bar{k} = D_\gamma \widehat{k} \in \mathbb{R}^d$. -/
noncomputable def rmsFusedKey (D_γ : Matrix (Fin d) (Fin d) ℝ)
    (k_hat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (D_γ *ᵥ k_hat.ofLp)

/-- Definitional expansion of `rmsFusedKey`. -/
lemma rmsFusedKey_def (D_γ : Matrix (Fin d) (Fin d) ℝ) (k_hat : EuclideanSpace ℝ (Fin d)) :
    rmsFusedKey D_γ k_hat = WithLp.toLp 2 (D_γ *ᵥ k_hat.ofLp) := rfl
/-- Coordinate representation of `rmsFusedKey`. -/
@[simp, grind =] lemma rmsFusedKey_ofLp (D_γ : Matrix (Fin d) (Fin d) ℝ)
    (k_hat : EuclideanSpace ℝ (Fin d)) : (rmsFusedKey D_γ k_hat).ofLp = D_γ *ᵥ k_hat.ofLp := rfl
/-- Fused-key logit identity $\widehat{q}^\top D_\gamma \widehat{k} = \langle \widehat{q}, \bar{k}
\rangle$. -/
theorem rmsLogit_eq_inner_rmsFusedKey (D_γ : Matrix (Fin d) (Fin d) ℝ)
    (q_hat k_hat : EuclideanSpace ℝ (Fin d)) :
    rmsLogit D_γ q_hat k_hat = inner ℝ q_hat (rmsFusedKey D_γ k_hat) := by
  rw [rmsLogit_def, PiLp.inner_apply, rmsFusedKey_ofLp, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- Context-independent operator-norm bound: for any unit key `‖k_hat‖ = 1`, the squared norm of
`rmsFusedKey D_γ k_hat` is at most the squared $\ell_2$ operator norm `‖D_γ‖ ^ 2`. -/
theorem norm_rmsFusedKey_sq_le_l2_opNorm_sq (D_γ : Matrix (Fin d) (Fin d) ℝ)
    {k_hat : EuclideanSpace ℝ (Fin d)} (hk : ‖k_hat‖ = 1) :
    ‖rmsFusedKey D_γ k_hat‖ ^ 2 ≤ ‖D_γ‖ ^ 2 := by
  have hle : ‖rmsFusedKey D_γ k_hat‖ ≤ ‖D_γ‖ := by
    rw [rmsFusedKey_def]
    simpa [hk] using D_γ.l2_opNorm_mulVec k_hat
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Lifted query $\widetilde{q} = (\widehat{q}, 0) \in \mathbb{R}^{d+1}$. -/
noncomputable def rmsLiftedQuery (q_hat : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc q_hat.ofLp 0)

/-- Definitional expansion of `rmsLiftedQuery`. -/
lemma rmsLiftedQuery_def (q_hat : EuclideanSpace ℝ (Fin d)) :
    rmsLiftedQuery q_hat = WithLp.toLp 2 (Fin.snoc q_hat.ofLp 0) := rfl
/-- Lifted key $\widetilde{k} = M^{-1/2} (\bar{k}, \sqrt{M - \lVert \bar{k} \rVert_2^2}) \in
\mathbb{R}^{d+1}$. -/
noncomputable def rmsLiftedKey (M : ℝ) (k_bar : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (√M)⁻¹ • WithLp.toLp 2 (Fin.snoc k_bar.ofLp √(M - ‖k_bar‖ ^ 2))

/-- Definitional expansion of `rmsLiftedKey`. -/
lemma rmsLiftedKey_def (M : ℝ) (k_bar : EuclideanSpace ℝ (Fin d)) :
    rmsLiftedKey M k_bar =
      (√M)⁻¹ • WithLp.toLp 2 (Fin.snoc k_bar.ofLp √(M - ‖k_bar‖ ^ 2)) := rfl
/-- `rmsLiftedQuery` preserves Euclidean norm, hence maps unit queries to unit vectors in
$\mathbb{R}^{d+1}$. -/
theorem norm_rmsLiftedQuery (q_hat : EuclideanSpace ℝ (Fin d)) :
    ‖rmsLiftedQuery q_hat‖ = ‖q_hat‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [rmsLiftedQuery_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Whenever `0 < M` and `‖k_bar‖ ^ 2 ≤ M`, `rmsLiftedKey M k_bar` is a unit vector in
$\mathbb{R}^{d+1}$. -/
theorem norm_rmsLiftedKey {M : ℝ} (hM : 0 < M)
    {k_bar : EuclideanSpace ℝ (Fin d)} (hk : ‖k_bar‖ ^ 2 ≤ M) :
    ‖rmsLiftedKey M k_bar‖ = 1 := by
  have hsub : 0 ≤ M - ‖k_bar‖ ^ 2 := sub_nonneg.mpr hk
  have hsq : ‖(WithLp.toLp 2 (Fin.snoc k_bar.ofLp √(M - ‖k_bar‖ ^ 2)) :
      EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = M := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsub]
    have hk_sq : ∑ x : Fin d, k_bar.ofLp x ^ 2 = ‖k_bar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    rw [hk_sq]; ring
  have hnorm_inner : ‖(WithLp.toLp 2 (Fin.snoc k_bar.ofLp √(M - ‖k_bar‖ ^ 2)) :
      EuclideanSpace ℝ (Fin (d + 1)))‖ = √M :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg M)).mp (by rw [hsq, Real.sq_sqrt hM.le])
  rw [rmsLiftedKey_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg M)), hnorm_inner,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hM).ne']

/-- Exact RMSNorm temperature-lift identity: both lifted vectors have unit norm in
$\mathbb{R}^{d+1}$ and
$\ell(q, k) = \langle \widehat{q}, \bar{k} \rangle =
\sqrt{M} \langle \widetilde{q}, \widetilde{k} \rangle$. -/
theorem rms_temperature_lift (D_γ : Matrix (Fin d) (Fin d) ℝ)
    {q_hat k_hat : EuclideanSpace ℝ (Fin d)} (hq : ‖q_hat‖ = 1)
    {M : ℝ} (hM : 0 < M) (hbound : ‖rmsFusedKey D_γ k_hat‖ ^ 2 ≤ M) :
    ‖rmsLiftedQuery q_hat‖ = 1 ∧
      ‖rmsLiftedKey M (rmsFusedKey D_γ k_hat)‖ = 1 ∧
      inner ℝ q_hat (rmsFusedKey D_γ k_hat) =
        √M * inner ℝ (rmsLiftedQuery q_hat) (rmsLiftedKey M (rmsFusedKey D_γ k_hat)) ∧
      rmsLogit D_γ q_hat k_hat =
        √M * inner ℝ (rmsLiftedQuery q_hat) (rmsLiftedKey M (rmsFusedKey D_γ k_hat)) := by
  have hq_lift : ‖rmsLiftedQuery q_hat‖ = 1 := by rw [norm_rmsLiftedQuery, hq]
  have hk_lift : ‖rmsLiftedKey M (rmsFusedKey D_γ k_hat)‖ = 1 := norm_rmsLiftedKey hM hbound
  have hinner : inner ℝ q_hat (rmsFusedKey D_γ k_hat) =
      √M * inner ℝ (rmsLiftedQuery q_hat) (rmsLiftedKey M (rmsFusedKey D_γ k_hat)) := by
    rw [rmsLiftedQuery_def, rmsLiftedKey_def, inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', one_mul, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨hq_lift, hk_lift, hinner, (rmsLogit_eq_inner_rmsFusedKey D_γ q_hat k_hat).trans hinner⟩

end ExponentialRKHSAndRMSNorm

/-! ### 3. Standing Cone Assumptions
and Output-Level Convex Gating -/

section ConeAssumptionsAndOutputGate

variable {T d d_v : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Self-dual nonnegative feature geometry: `K` is self-dual (`K = K*`) and `ψ` maps every input in
`EuclideanSpace ℝ (Fin d)` into `K`. -/
def IsSelfDualConeFeature [CompleteSpace E] (K : ProperCone ℝ E)
    (ψ : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  K.IsSelfDual ∧ ∀ x : EuclideanSpace ℝ (Fin d), ψ x ∈ K

/-- Definitional expansion of `IsSelfDualConeFeature`. -/
lemma isSelfDualConeFeature_def [CompleteSpace E] (K : ProperCone ℝ E)
    (ψ : EuclideanSpace ℝ (Fin d) → E) :
    IsSelfDualConeFeature K ψ = (K.IsSelfDual ∧ ∀ x, ψ x ∈ K) := rfl
/-- Equivalence characterization of `IsSelfDualConeFeature`. -/
@[simp, grind =] lemma isSelfDualConeFeature_iff [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} :
    IsSelfDualConeFeature K ψ ↔ K.IsSelfDual ∧ ∀ x, ψ x ∈ K := .rfl

/-- Extracts self-duality of `K` from `IsSelfDualConeFeature K ψ`. -/
theorem IsSelfDualConeFeature.isSelfDual [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (h : IsSelfDualConeFeature K ψ) : K.IsSelfDual := h.1

/-- Extracts cone membership `ψ x ∈ K` from `IsSelfDualConeFeature K ψ`. -/
theorem IsSelfDualConeFeature.mem_cone [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (h : IsSelfDualConeFeature K ψ)
    (x : EuclideanSpace ℝ (Fin d)) : ψ x ∈ K := h.2 x

/-- Nonnegativity consequence of self-dual cone membership: `0 ≤ ⟪ψ x, ψ y⟫` for all `x, y`. -/
theorem IsSelfDualConeFeature.inner_nonneg [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (h : IsSelfDualConeFeature K ψ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ inner ℝ (ψ x) (ψ y) :=
  (h.isSelfDual.mem_iff_forall_inner_nonneg.mp (h.mem_cone x)) (ψ y) (h.mem_cone y)

/-- Isometric equivariance of `ψ` into `K`: every input linear isometry `U` of $\mathbb{R}^d$
intertwines through a cone-preserving linear isometry `T_U` of `E`. -/
def IsIsometricEquivariantFeature (K : ProperCone ℝ E)
    (ψ : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
    ∃ T_U : E ≃ₗᵢ[ℝ] E, (∀ z : E, T_U z ∈ K ↔ z ∈ K) ∧ ∀ x, ψ (U x) = T_U (ψ x)

/-- Definitional expansion of `IsIsometricEquivariantFeature`. -/
lemma isIsometricEquivariantFeature_def (K : ProperCone ℝ E)
    (ψ : EuclideanSpace ℝ (Fin d) → E) : IsIsometricEquivariantFeature K ψ =
      ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        ∃ T_U : E ≃ₗᵢ[ℝ] E, (∀ z : E, T_U z ∈ K ↔ z ∈ K) ∧ ∀ x, ψ (U x) = T_U (ψ x) := rfl
/-- Equivalence characterization of `IsIsometricEquivariantFeature`. -/
@[simp, grind =] lemma isIsometricEquivariantFeature_iff {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} : IsIsometricEquivariantFeature K ψ ↔
      ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        ∃ T_U : E ≃ₗᵢ[ℝ] E, (∀ z : E, T_U z ∈ K ↔ z ∈ K) ∧ ∀ x, ψ (U x) = T_U (ψ x) := .rfl

/-- Characterization of `IsIsometricEquivariantFeature` via isometric cone automorphisms
`ProperCone.ConeIso K K`. -/
theorem isIsometricEquivariantFeature_iff_coneIso {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} : IsIsometricEquivariantFeature K ψ ↔
      ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        ∃ T_U : ProperCone.ConeIso K K, ∀ x, ψ (U x) = T_U (ψ x) :=
  ⟨fun h U ↦ let ⟨T, hK, hψ⟩ := h U; ⟨⟨T, hK⟩, hψ⟩,
    fun h U ↦ let ⟨T, hψ⟩ := h U; ⟨T.toLinearIsometryEquiv, fun z ↦ T.map_mem_iff (x := z), hψ⟩⟩

/-- Orthogonal invariance of the induced feature kernel:
`⟪ψ (U x), ψ (U y)⟫ = ⟪ψ x, ψ y⟫` for every `U : O(ℝ^d)`. -/
theorem IsIsometricEquivariantFeature.inner_map_eq {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (h : IsIsometricEquivariantFeature K ψ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (ψ (U x)) (ψ (U y)) = inner ℝ (ψ x) (ψ y) := by
  obtain ⟨T_U, -, hT⟩ := h U
  rw [hT x, hT y, T_U.inner_map_map]

/-- In finite dimensions, combining `IsSelfDualConeFeature K ψ` with homogeneity `K.IsHomogeneous`
places `K` in the class of symmetric cones (`ProperCone.IsSymmetricCone`). -/
theorem isSymmetricCone_of_selfDualConeFeature_and_homogeneous [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {ψ : EuclideanSpace ℝ (Fin d) → E}
    (hpos : IsSelfDualConeFeature K ψ) (hhom : K.IsHomogeneous) : K.IsSymmetricCone :=
  ProperCone.isSymmetricCone_iff_isSelfDual_and_isHomogeneous.mpr ⟨hpos.isSelfDual, hhom⟩

/-- Strict-prefix numerator state $S_{< t} = \sum_{i < t} |v_i\rangle \langle \psi(k_i)|$
(agreeing with $0$ at the initial token $t = 0$ and with $S_{t-1}$ for $t > 0$). -/
noncomputable def linAttPrevStateS (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    E →L[ℝ] EuclideanSpace ℝ (Fin d_v) :=
  ∑ i : Fin T, if i < t then conicRankOneCLM (ψ (k i)) (v i) else 0

/-- Definitional expansion of `linAttPrevStateS`. -/
lemma linAttPrevStateS_def (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    linAttPrevStateS ψ k v t = ∑ i : Fin T, if i < t then conicRankOneCLM (ψ (k i)) (v i) else 0 :=
  rfl

/-- Vector evaluation of `linAttPrevStateS ψ k v t` at `x : E`. -/
@[simp, grind =] lemma linAttPrevStateS_apply_vec (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    (t : Fin T) (x : E) :
    linAttPrevStateS ψ k v t x = ∑ i : Fin T, if i < t then inner ℝ x (ψ (k i)) • v i else 0 := by
  rw [linAttPrevStateS_def, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Strict-prefix normalizer state $Z_{< t} = \sum_{i < t} \psi(k_i)$ (equal to $0$ at $t = 0$ and
to $Z_{t-1}$ for $t > 0$). -/
noncomputable def linAttPrevStateZ (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : E :=
  ∑ i : Fin T, if i < t then ψ (k i) else 0

omit [InnerProductSpace ℝ E] in
/-- Definitional expansion of `linAttPrevStateZ`. -/
lemma linAttPrevStateZ_def (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    linAttPrevStateZ ψ k t = ∑ i : Fin T, if i < t then ψ (k i) else 0 := rfl
/-- Inner product of `x` against `linAttPrevStateZ ψ k t`. -/
@[simp, grind =] lemma inner_linAttPrevStateZ_right (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) (x : E) :
    inner ℝ x (linAttPrevStateZ ψ k t) = ∑ i : Fin T, if i < t then inner ℝ x (ψ (k i)) else 0 := by
  rw [linAttPrevStateZ_def, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- At the initial token `t.val = 0`, `linAttPrevStateS` vanishes. -/
theorem linAttPrevStateS_zero (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    {t : Fin T} (ht : t.val = 0) : linAttPrevStateS ψ k v t = 0 := by
  rw [linAttPrevStateS_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hlt ↦ by
    exfalso; have := Fin.lt_def.mp hlt; omega

omit [InnerProductSpace ℝ E] in
/-- At the initial token `t.val = 0`, `linAttPrevStateZ` vanishes. -/
theorem linAttPrevStateZ_zero (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) {t : Fin T} (ht : t.val = 0) :
    linAttPrevStateZ ψ k t = 0 := by
  rw [linAttPrevStateZ_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hlt ↦ by
    exfalso; have := Fin.lt_def.mp hlt; omega

/-- At step `m + 1`, `linAttPrevStateS` equals `linAttStateS` at step `m`. -/
theorem linAttPrevStateS_succ_eq_linAttStateS (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    {m : ℕ} (hm : m + 1 < T) :
    linAttPrevStateS ψ k v ⟨m + 1, hm⟩ = linAttStateS ψ k v ⟨m, by omega⟩ := by
  rw [linAttPrevStateS_def, linAttStateS_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : i < (⟨m + 1, hm⟩ : Fin T) ↔ i ≤ (⟨m, by omega⟩ : Fin T) := by
    rw [Fin.lt_def, Fin.le_def]; dsimp; omega
  simp [hiff]

omit [InnerProductSpace ℝ E] in
/-- At step `m + 1`, `linAttPrevStateZ` equals `linAttStateZ` at step `m`. -/
theorem linAttPrevStateZ_succ_eq_linAttStateZ (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : m + 1 < T) :
    linAttPrevStateZ ψ k ⟨m + 1, hm⟩ = linAttStateZ ψ k ⟨m, by omega⟩ := by
  rw [linAttPrevStateZ_def, linAttStateZ_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : i < (⟨m + 1, hm⟩ : Fin T) ↔ i ≤ (⟨m, by omega⟩ : Fin T) := by
    rw [Fin.lt_def, Fin.le_def]; dsimp; omega
  simp [hiff]

/-- Decomposition $S_t = S_{< t} + |v_t\rangle \langle \psi(k_t)|$ valid for every token `t`. -/
theorem linAttStateS_eq_prev_add (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T) :
    linAttStateS ψ k v t = linAttPrevStateS ψ k v t + conicRankOneCLM (ψ (k t)) (v t) := by
  rw [linAttStateS_def, linAttPrevStateS_def]
  have hsplit : ∀ i : Fin T,
      (if i ≤ t then conicRankOneCLM (ψ (k i)) (v i) else 0) =
        (if i < t then conicRankOneCLM (ψ (k i)) (v i) else 0) +
          (if i = t then conicRankOneCLM (ψ (k i)) (v i) else 0) := fun i ↦ by
    rcases lt_trichotomy i t with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

omit [InnerProductSpace ℝ E] in
/-- Decomposition $Z_t = Z_{< t} + \psi(k_t)$ valid for every token `t`. -/
theorem linAttStateZ_eq_prev_add (ψ : EuclideanSpace ℝ (Fin d) → E)
    (k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    linAttStateZ ψ k t = linAttPrevStateZ ψ k t + ψ (k t) := by
  rw [linAttStateZ_def, linAttPrevStateZ_def]
  have hsplit : ∀ i : Fin T,
      (if i ≤ t then ψ (k i) else 0) =
        (if i < t then ψ (k i) else 0) + (if i = t then ψ (k i) else 0) := fun i ↦ by
    rcases lt_trichotomy i t with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Prior normalizer pairing $D_{t-1} = \langle \psi(q_t), Z_{t-1} \rangle$. -/
noncomputable def outputGatePrevDenom (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : ℝ :=
  inner ℝ (ψ (q t)) (linAttPrevStateZ ψ k t)

/-- Current query-key kernel score $c_t = \langle \psi(q_t), \psi(k_t) \rangle$. -/
noncomputable def outputGateCurScore (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : ℝ :=
  inner ℝ (ψ (q t)) (ψ (k t))

/-- Current normalizer pairing $D_t = \langle \psi(q_t), Z_t \rangle$. -/
noncomputable def outputGateCurDenom (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : ℝ :=
  inner ℝ (ψ (q t)) (linAttStateZ ψ k t)

/-- Retention gate weight $\alpha_t(q_t) = D_{t-1} / D_t$. -/
noncomputable def outputGateAlpha (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : ℝ :=
  outputGatePrevDenom ψ q k t / outputGateCurDenom ψ q k t

/-- Injection gate weight $\beta_t(q_t) = c_t / D_t$. -/
noncomputable def outputGateBeta (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) : ℝ :=
  outputGateCurScore ψ q k t / outputGateCurDenom ψ q k t

/-- Prior normalized readout $\bar{z}_{t \mid t-1} = D_{t-1}^{-1} S_{t-1}(\psi(q_t))$. -/
noncomputable def outputGatePrevReadout (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    (t : Fin T) : EuclideanSpace ℝ (Fin d_v) :=
  (outputGatePrevDenom ψ q k t)⁻¹ • linAttPrevStateS ψ k v t (ψ (q t))

/-- Additive denominator decomposition $D_t = D_{t-1} + c_t$. -/
theorem outputGateCurDenom_eq_add (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    outputGateCurDenom ψ q k t = outputGatePrevDenom ψ q k t + outputGateCurScore ψ q k t := by
  rw [outputGateCurDenom, linAttStateZ_eq_prev_add, inner_add_right]; rfl

/-- Under `IsSelfDualConeFeature K ψ`, both $D_{t-1} \ge 0$ and $c_t \ge 0$. -/
theorem outputGatePrevDenom_and_curScore_nonneg [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hpos : IsSelfDualConeFeature K ψ)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    0 ≤ outputGatePrevDenom ψ q k t ∧ 0 ≤ outputGateCurScore ψ q k t := by
  refine ⟨?_, hpos.inner_nonneg (q t) (k t)⟩
  rw [outputGatePrevDenom, inner_linAttPrevStateZ_right]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs; exacts [hpos.inner_nonneg (q t) (k i), le_rfl]

/-- Under `IsSelfDualConeFeature K ψ` and `0 < D_t`, the output-gate weights satisfy
`0 ≤ α_t`, `0 ≤ β_t`, and `α_t + β_t = 1`. -/
theorem outputGate_weights_convex [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hpos : IsSelfDualConeFeature K ψ)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (t : Fin T)
    (hD : 0 < outputGateCurDenom ψ q k t) :
    0 ≤ outputGateAlpha ψ q k t ∧ 0 ≤ outputGateBeta ψ q k t ∧
      outputGateAlpha ψ q k t + outputGateBeta ψ q k t = 1 := by
  obtain ⟨hprev, hcur⟩ := outputGatePrevDenom_and_curScore_nonneg hpos q k t
  refine ⟨div_nonneg hprev hD.le, div_nonneg hcur hD.le, ?_⟩
  rw [outputGateAlpha, outputGateBeta, ← add_div, ← outputGateCurDenom_eq_add, div_self hD.ne']

/-- Output-level convex gating: when `0 < D_t` and `0 < D_{t-1}`, the normalized linear attention
readout decomposes as the convex combination $z_t = \alpha_t \bar{z}_{t \mid t-1} + \beta_t v_t$.
-/
theorem linAttReadout_eq_outputGate [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hpos : IsSelfDualConeFeature K ψ)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T)
    (hD : 0 < outputGateCurDenom ψ q k t) (hDprev : 0 < outputGatePrevDenom ψ q k t) :
    0 ≤ outputGateAlpha ψ q k t ∧ 0 ≤ outputGateBeta ψ q k t ∧
      outputGateAlpha ψ q k t + outputGateBeta ψ q k t = 1 ∧
      linAttReadout ψ q k v t =
        outputGateAlpha ψ q k t • outputGatePrevReadout ψ q k v t +
          outputGateBeta ψ q k t • v t := by
  obtain ⟨hα, hβ, hsum⟩ := outputGate_weights_convex hpos q k t hD
  refine ⟨hα, hβ, hsum, ?_⟩
  have hcancel : outputGatePrevDenom ψ q k t / outputGateCurDenom ψ q k t *
      (outputGatePrevDenom ψ q k t)⁻¹ = (outputGateCurDenom ψ q k t)⁻¹ := by
    field_simp [hDprev.ne']
  rw [linAttReadout_def, linAttStateS_eq_prev_add, add_apply, conicRankOneCLM_apply, smul_add,
    outputGateAlpha, outputGatePrevReadout, outputGateBeta, smul_smul, smul_smul, hcancel,
    div_eq_inv_mul]
  rfl

/-- Under `IsSelfDualConeFeature K ψ`, if `D_{t-1} = 0`, then every prior feature inner product
`⟪ψ (q t), ψ (k i)⟫` (`i < t`) vanishes. -/
theorem inner_prior_eq_zero_of_outputGatePrevDenom_eq_zero [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hpos : IsSelfDualConeFeature K ψ)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) {t i : Fin T}
    (hDprev0 : outputGatePrevDenom ψ q k t = 0) (hi : i < t) :
    inner ℝ (ψ (q t)) (ψ (k i)) = 0 := by
  rw [outputGatePrevDenom, inner_linAttPrevStateZ_right] at hDprev0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    split_ifs; exacts [hpos.inner_nonneg (q t) (k j), le_rfl]).mp hDprev0 i (Finset.mem_univ i)
  simpa [hi] using hall

/-- Under `IsSelfDualConeFeature K ψ`, if `D_{t-1} = 0` (including the initial token `t = 0`) and
`0 < D_t`, then `S_{t-1} (ψ (q t)) = 0`, `(α_t, β_t) = (0, 1)`, and `linAttReadout ψ q k v t = v t`.
-/
theorem linAttReadout_eq_of_outputGatePrevDenom_eq_zero [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hpos : IsSelfDualConeFeature K ψ)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v)) (t : Fin T)
    (hD : 0 < outputGateCurDenom ψ q k t) (hDprev0 : outputGatePrevDenom ψ q k t = 0) :
    linAttPrevStateS ψ k v t (ψ (q t)) = 0 ∧ 0 < outputGateCurScore ψ q k t ∧
      outputGateAlpha ψ q k t = 0 ∧ outputGateBeta ψ q k t = 1 ∧
      linAttReadout ψ q k v t = v t := by
  have hS0 : linAttPrevStateS ψ k v t (ψ (q t)) = 0 := by
    rw [linAttPrevStateS_apply_vec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · rw [inner_prior_eq_zero_of_outputGatePrevDenom_eq_zero hpos q k hDprev0 hi, zero_smul]
    · rfl
  have hD_eq : outputGateCurDenom ψ q k t = outputGateCurScore ψ q k t := by
    rw [outputGateCurDenom_eq_add, hDprev0, zero_add]
  have hc_pos : 0 < outputGateCurScore ψ q k t := hD_eq ▸ hD
  refine ⟨hS0, hc_pos, ?_, ?_, ?_⟩
  · rw [outputGateAlpha, hDprev0, zero_div]
  · rw [outputGateBeta, hD_eq, div_self hc_pos.ne']
  · rw [linAttReadout_def, linAttStateS_eq_prev_add, add_apply, hS0, zero_add,
      conicRankOneCLM_apply]
    change (outputGateCurDenom ψ q k t)⁻¹ • (outputGateCurScore ψ q k t • v t) = v t
    rw [hD_eq, inv_smul_smul₀ hc_pos.ne']

/-- Initial-token specialization (`t.val = 0`): `D_{t-1} = 0`, `(α_t, β_t) = (0, 1)`, and
`linAttReadout ψ q k v t = v t` whenever `0 < D_t`. -/
theorem linAttReadout_initial_token_gate [CompleteSpace E] {K : ProperCone ℝ E}
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hpos : IsSelfDualConeFeature K ψ)
    (q k : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin d_v))
    {t : Fin T} (ht : t.val = 0) (hD : 0 < outputGateCurDenom ψ q k t) :
    outputGatePrevDenom ψ q k t = 0 ∧ outputGateAlpha ψ q k t = 0 ∧
      outputGateBeta ψ q k t = 1 ∧ linAttReadout ψ q k v t = v t := by
  have hDprev0 : outputGatePrevDenom ψ q k t = 0 := by
    rw [outputGatePrevDenom, linAttPrevStateZ_zero ψ k ht, inner_zero_right]
  obtain ⟨-, -, hα, hβ, hz⟩ :=
    linAttReadout_eq_of_outputGatePrevDenom_eq_zero hpos q k v t hD hDprev0
  exact ⟨hDprev0, hα, hβ, hz⟩

end ConeAssumptionsAndOutputGate

/-! ### 4. Koecher–Vinberg Decomposition, Classical Feature Maps, and Joint
Intended-Domain Non-Vacuity -/

section KoecherVinbergAndClassicalFeatures
/-- Koecher–Vinberg existence and symmetric-cone classification: every pointed, full-dimensional,
self-dual, homogeneous `ProperCone ℝ (EuclideanSpace ℝ (Fin n_ψ))` is a symmetric cone and
decomposes orthogonally as an $L^2$ Cartesian product of irreducible symmetric cones. -/
theorem koecher_vinberg_decomposition {n_ψ : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n_ψ)))
    (hsal : K.IsSalient) (hsol : K.IsSolid) (hsd : K.IsSelfDual) (hhom : K.IsHomogeneous) :
    K.IsSymmetricCone ∧
      ∃ (r : ℕ) (V : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n_ψ)))
        (C : ∀ i, ProperCone ℝ (V i)),
        (Pairwise fun i j ↦ V i ⟂ V j) ∧ (∀ i, (C i).IsIrreducibleSymmetricCone) ∧
        Nonempty (ProperCone.ConeIso K (ProperCone.piLp C)) := by
  have hsymm : K.IsSymmetricCone := ⟨hsal, hsol, hsd, hhom⟩
  exact ⟨hsymm, ProperCone.exists_coneIso_piLp_irreducible hsymm⟩

/-- Koecher–Vinberg uniqueness: any two decompositions of `K` as $L^2$ Cartesian products of
irreducible symmetric cones have the same number of factors and agree up to factor permutation and
linear isometric cone equivalence (`ProperCone.ConeIso`). -/
theorem koecher_vinberg_uniqueness {n_ψ r₁ r₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n_ψ))}
    {V : Fin r₁ → Type*} {W : Fin r₂ → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)]
    [∀ j, FiniteDimensional ℝ (W j)]
    {C : ∀ i, ProperCone ℝ (V i)} {D : ∀ j, ProperCone ℝ (W j)}
    (hC : ∀ i, (C i).IsIrreducibleSymmetricCone) (hD : ∀ j, (D j).IsIrreducibleSymmetricCone)
    (Φ₁ : ProperCone.ConeIso K (ProperCone.piLp C))
    (Φ₂ : ProperCone.ConeIso K (ProperCone.piLp D)) :
    r₁ = r₂ ∧
      ∃ (σ : Fin r₁ ≃ Fin r₂) (ϕ : ∀ i, ProperCone.ConeIso (C i) (D (σ i))),
        ∀ x i, Φ₂ (Φ₁.symm x) (σ i) = ϕ i (x i) := by
  obtain ⟨σ, ϕ, happly⟩ :=
    ProperCone.coneIso_piLp_irreducible_unique hC hD (Φ₁.symm.trans Φ₂)
  exact ⟨Fintype.card_fin r₁ ▸ Fintype.card_fin r₂ ▸ Fintype.card_congr σ, σ, ϕ, happly⟩

/-- Same-arity permutation form (`Equiv.Perm (Fin r)`) of Koecher–Vinberg decomposition
uniqueness. -/
theorem koecher_vinberg_uniqueness_perm {n_ψ r : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n_ψ))} {V W : Fin r → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)]
    [∀ j, FiniteDimensional ℝ (W j)]
    {C : ∀ i, ProperCone ℝ (V i)} {D : ∀ j, ProperCone ℝ (W j)}
    (hC : ∀ i, (C i).IsIrreducibleSymmetricCone) (hD : ∀ j, (D j).IsIrreducibleSymmetricCone)
    (Φ₁ : ProperCone.ConeIso K (ProperCone.piLp C))
    (Φ₂ : ProperCone.ConeIso K (ProperCone.piLp D)) :
    ∃ (σ : Equiv.Perm (Fin r)) (ϕ : ∀ i, ProperCone.ConeIso (C i) (D (σ i))),
      ∀ x i, Φ₂ (Φ₁.symm x) (σ i) = ϕ i (x i) :=
  (koecher_vinberg_uniqueness hC hD Φ₁ Φ₂).2

/-- Irreducibility, product structure, and low-dimensional isomorphism for the three ordinary real
symmetric-cone families: $\mathbb{R}_+$ and $\mathbb{R}^d_+ \simeq (\mathbb{R}_+)^d$,
$\mathcal{L}^m_+$ for $m \ge 3$, and $\mathbb{S}^m_+$ for $m \ge 2$ together with
$\mathbb{S}^2_+ \simeq \mathcal{L}^3_+$. -/
theorem koecher_vinberg_ordinary_real_families (d : ℕ) {mL mS : ℕ}
    (hmL : 3 ≤ mL) (hmS : 2 ≤ mS) :
    (ProperCone.nonnegOrthant (Fin 1)).IsIrreducibleSymmetricCone ∧
      (ProperCone.nonnegOrthant (Fin d)).IsSymmetricCone ∧
      Nonempty (ProperCone.ConeIso (ProperCone.nonnegOrthant (Fin d))
        (ProperCone.piLp fun _ : Fin d ↦ ProperCone.nonnegOrthant (Fin 1))) ∧
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (mL - 1)))).IsIrreducibleSymmetricCone ∧
      (ProperCone.psdCone (Fin mS)).IsIrreducibleSymmetricCone ∧
      Nonempty (ProperCone.ConeIso (ProperCone.psdCone (Fin 2))
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)))) := by
  have _ : Nonempty (Fin mS) := ⟨⟨0, by omega⟩⟩
  exact ⟨ProperCone.isIrreducibleSymmetricCone_nonnegOrthant_unique (Fin 1),
    ProperCone.isSymmetricCone_nonnegOrthant (Fin d),
    ⟨ProperCone.nonnegOrthantPiLpIso (Fin d)⟩,
    ProperCone.isIrreducibleSymmetricCone_secondOrderCone
      (by rw [finrank_euclideanSpace_fin]; omega),
    ProperCone.isIrreducibleSymmetricCone_psdCone (Fin mS),
    ⟨ProperCone.psdTwoLorentzIso⟩⟩

/-- Shifted ReLU orthant feature map $\psi^{\mathrm{ReLU}}_\varepsilon(x)_i = \max(x_i, 0) +
\varepsilon$. -/
noncomputable def reluEpsFeature (ε : ℝ) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max (x.ofLp i) 0 + ε

/-- Definitional expansion of `reluEpsFeature`. -/
lemma reluEpsFeature_def (ε : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    reluEpsFeature ε x = WithLp.toLp 2 (fun i ↦ max (x.ofLp i) 0 + ε) := rfl
/-- Coordinate evaluation of `reluEpsFeature`. -/
@[simp, grind =] lemma reluEpsFeature_apply (ε : ℝ) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (reluEpsFeature ε x).ofLp i = max (x.ofLp i) 0 + ε := rfl
/-- For `0 < ε`, `reluEpsFeature ε` maps into `interior (ProperCone.nonnegOrthant (Fin d))` and
satisfies `IsSelfDualConeFeature`. -/
theorem reluEpsFeature_mem_interior_and_selfDual {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      reluEpsFeature ε x ∈
        interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) ∧
      IsSelfDualConeFeature (ProperCone.nonnegOrthant (Fin d)) (reluEpsFeature ε) := by
  have hint : ∀ x : EuclideanSpace ℝ (Fin d),
      reluEpsFeature ε x ∈
        interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) := fun x ↦
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun i ↦ by
      rw [reluEpsFeature_apply]; linarith [le_max_right (x.ofLp i) 0]
  exact ⟨hint, ProperCone.isSelfDual_nonnegOrthant (Fin d), fun x ↦ interior_subset (hint x)⟩

/-- Scalar activation $\mathrm{ELU}(t) + 1 = t + 1$ for $t \ge 0$ and $e^t$ for $t < 0$. -/
noncomputable def eluPlusOneScalar (t : ℝ) : ℝ :=
  if 0 ≤ t then t + 1 else Real.exp t

/-- Strict positivity of `eluPlusOneScalar` over all of `ℝ`. -/
lemma eluPlusOneScalar_pos (t : ℝ) : 0 < eluPlusOneScalar t := by
  rw [eluPlusOneScalar]; split_ifs with ht; · linarith
  · exact Real.exp_pos t

/-- Coordinatewise $\mathrm{ELU}(x) + 1$ orthant feature map. -/
noncomputable def eluPlusOneFeature {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ eluPlusOneScalar (x.ofLp i)

/-- Definitional expansion of `eluPlusOneFeature`. -/
lemma eluPlusOneFeature_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    eluPlusOneFeature x = WithLp.toLp 2 (fun i ↦ eluPlusOneScalar (x.ofLp i)) := rfl
/-- Coordinate evaluation of `eluPlusOneFeature`. -/
@[simp, grind =] lemma eluPlusOneFeature_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (eluPlusOneFeature x).ofLp i = eluPlusOneScalar (x.ofLp i) := rfl
/-- `eluPlusOneFeature` maps every vector into `interior (ProperCone.nonnegOrthant (Fin d))` and
satisfies `IsSelfDualConeFeature`. -/
theorem eluPlusOneFeature_mem_interior_and_selfDual (d : ℕ) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      eluPlusOneFeature x ∈
        interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) ∧
      IsSelfDualConeFeature (ProperCone.nonnegOrthant (Fin d)) eluPlusOneFeature := by
  have hint : ∀ x : EuclideanSpace ℝ (Fin d),
      eluPlusOneFeature x ∈
        interior (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) := fun x ↦
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun i ↦ eluPlusOneScalar_pos (x.ofLp i)
  exact ⟨hint, ProperCone.isSelfDual_nonnegOrthant (Fin d), fun x ↦ interior_subset (hint x)⟩

/-- Lorentz boundary feature map $\psi^{\mathrm{L}}(y) = (\lVert y \rVert_2, y) \in
\mathcal{L}^{d+1}_+$. -/
noncomputable def lorentzBoundaryFeature {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (‖y‖, y)

/-- Definitional expansion of `lorentzBoundaryFeature`. -/
lemma lorentzBoundaryFeature_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    lorentzBoundaryFeature y = WithLp.toLp 2 (‖y‖, y) := rfl
/-- Scalar coordinate of `lorentzBoundaryFeature y`. -/
@[simp, grind =] lemma lorentzBoundaryFeature_fst {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    (lorentzBoundaryFeature y).fst = ‖y‖ := rfl
/-- Spatial vector coordinate of `lorentzBoundaryFeature y`. -/
@[simp, grind =] lemma lorentzBoundaryFeature_snd {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    (lorentzBoundaryFeature y).snd = y := rfl
/-- `lorentzBoundaryFeature y` lies in `ProperCone.secondOrderCone` on the boundary (outside the
interior), generates an extreme ray for `y ≠ 0`, and induces the nonnegative kernel
$\langle x, y \rangle + \lVert x \rVert_2 \lVert y \rVert_2 \ge 0$ with unit-sphere normalization
$2^{-1/2} \psi^{\mathrm{L}}(x)$ when $\lVert x \rVert_2 = 1$. -/
theorem lorentzBoundaryFeature_properties {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lorentzBoundaryFeature y ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) ∧
      lorentzBoundaryFeature y ∉
        interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) ∧
      (y ≠ 0 →
        (PointedCone.hull ℝ ({lorentzBoundaryFeature y} :
            Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))).IsFaceOf
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).toPointedCone) ∧
      inner ℝ (lorentzBoundaryFeature x) (lorentzBoundaryFeature y) =
        inner ℝ x y + ‖x‖ * ‖y‖ ∧
      0 ≤ inner ℝ x y + ‖x‖ * ‖y‖ ∧
      ‖lorentzBoundaryFeature x‖ ^ 2 = 2 * ‖x‖ ^ 2 ∧
      (‖x‖ = 1 →
        ‖lorentzBoundaryFeature x‖ ^ 2 = 2 ∧
          ‖(1 / √2 : ℝ) • lorentzBoundaryFeature x‖ = 1) := by
  have hmem : lorentzBoundaryFeature y ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
    rw [ProperCone.mem_secondOrderCone_iff]; simp
  have hnot_int : lorentzBoundaryFeature y ∉
      interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
    rw [ProperCone.mem_interior_secondOrderCone_iff]; simp
  have hface : y ≠ 0 →
      (PointedCone.hull ℝ ({lorentzBoundaryFeature y} : Set _)).IsFaceOf
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).toPointedCone := fun hy0 ↦
    ProperCone.isFaceOf_secondOrderCone_of_norm_eq hmem
      (fun h0 ↦ hy0 (congrArg WithLp.snd h0)) rfl
  have hinner (u v : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (lorentzBoundaryFeature u) (lorentzBoundaryFeature v) =
        inner ℝ u v + ‖u‖ * ‖v‖ := by
    rw [WithLp.prod_inner_apply]; dsimp [lorentzBoundaryFeature]; simp only [conj_trivial]; ring
  have hnonneg : 0 ≤ inner ℝ x y + ‖x‖ * ‖y‖ := by
    linarith [neg_le_of_abs_le (abs_real_inner_le_norm x y)]
  have hnorm_sq : ‖lorentzBoundaryFeature x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner x x, real_inner_self_eq_norm_sq]; ring
  refine ⟨hmem, hnot_int, hface, hinner x y, hnonneg, hnorm_sq, fun hx1 ↦ ?_⟩
  have hsq2 : ‖lorentzBoundaryFeature x‖ ^ 2 = 2 := by rw [hnorm_sq, hx1, one_pow, mul_one]
  have hn : ‖lorentzBoundaryFeature x‖ = √2 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp (by rw [hsq2, Real.sq_sqrt zero_le_two])
  refine ⟨hsq2, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hn, one_div,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- `lorentzBoundaryFeature` satisfies both `IsSelfDualConeFeature` and
`IsIsometricEquivariantFeature` on `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem isSelfDual_and_isometricEquivariant_lorentzBoundary (d : ℕ) :
    IsSelfDualConeFeature (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)))
        lorentzBoundaryFeature ∧
      IsIsometricEquivariantFeature (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)))
        lorentzBoundaryFeature := by
  refine ⟨⟨ProperCone.isSelfDual_secondOrderCone, fun y ↦
      (lorentzBoundaryFeature_properties y y).1⟩, fun U ↦ ?_⟩
  let iso : ProperCone.ConeIso
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)))
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))) :=
    ProperCone.ConeIso.ofNormSq
      (fun z ↦ WithLp.toLp 2 (z.fst, U z.snd))
      (fun w ↦ WithLp.toLp 2 (w.fst, U.symm w.snd))
      (fun z ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (U.symm_apply_apply z.snd)))
      (fun w ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (U.apply_symm_apply w.snd)))
      (fun z₁ z₂ ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (U.map_add z₁.snd z₂.snd)))
      (fun c z ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (U.map_smul c z.snd)))
      (fun z ↦ by rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp)
      (fun z ↦ by simp [ProperCone.mem_secondOrderCone_iff])
  exact ⟨iso.toLinearIsometryEquiv, fun z ↦ iso.map_mem_iff (x := z), fun x ↦
    (WithLp.equiv 2 _).injective (Prod.ext (U.norm_map x) rfl)⟩

/-- KATA-Lorentz split feature $(\lVert y \rVert_2 (1 + s^2), y) \in \mathcal{L}^{p+1}_+$. -/
noncomputable def kataLorentzFeature {p : ℕ}
    (y : EuclideanSpace ℝ (Fin p)) (s : ℝ) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin p)) :=
  WithLp.toLp 2 (‖y‖ * (1 + s ^ 2), y)

/-- KATA-Lorentz map on $x \in \mathbb{R}^{p+1}$ splitting $y = x_{1:p}$ and $s = x_{p+1}$. -/
noncomputable def kataLorentzSplitFeature {p : ℕ}
    (x : EuclideanSpace ℝ (Fin (p + 1))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin p)) :=
  kataLorentzFeature (WithLp.toLp 2 fun i : Fin p ↦ x.ofLp i.castSucc) (x.ofLp (Fin.last p))

/-- Every `kataLorentzFeature y s` belongs to `ProperCone.secondOrderCone`. -/
theorem kataLorentzFeature_mem_secondOrderCone {p : ℕ}
    (y : EuclideanSpace ℝ (Fin p)) (s : ℝ) :
    kataLorentzFeature y s ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  change ‖y‖ ≤ ‖y‖ * (1 + s ^ 2)
  nlinarith [norm_nonneg y, sq_nonneg s]

/-- `kataLorentzSplitFeature` satisfies `IsSelfDualConeFeature` on `ProperCone.secondOrderCone`. -/
theorem isSelfDualConeFeature_kataLorentzSplit (p : ℕ) :
    IsSelfDualConeFeature (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)))
      kataLorentzSplitFeature :=
  ⟨ProperCone.isSelfDual_secondOrderCone, fun _ ↦ kataLorentzFeature_mem_secondOrderCone _ _⟩

/-- Rank-one positive semidefinite feature map $\psi^{\mathrm{S}}(u) = u u^\top \in
\mathbb{S}^p_+$. -/
noncomputable def psdRankOneFeature {p : ℕ}
    (u : EuclideanSpace ℝ (Fin p)) : Matrix.SymmFrobenius (Fin p) :=
  Matrix.SymmFrobenius.outerSelf u

/-- Definitional expansion of `psdRankOneFeature`. -/
lemma psdRankOneFeature_def {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    psdRankOneFeature u = Matrix.SymmFrobenius.outerSelf u := rfl
/-- Frobenius inner product of rank-one PSD features equals the squared Euclidean inner product. -/
@[simp, grind =] lemma inner_psdRankOneFeature {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    inner ℝ (psdRankOneFeature u) (psdRankOneFeature v) = inner ℝ u v ^ 2 :=
  ProperCone.inner_outerSelf_outerSelf u v

/-- Orthogonal congruence construction showing `psdRankOneFeature` satisfies both
`IsSelfDualConeFeature` and `IsIsometricEquivariantFeature` on `ProperCone.psdCone (Fin p)`. -/
theorem isSelfDual_and_isometricEquivariant_psdRankOne (p : ℕ) :
    IsSelfDualConeFeature (ProperCone.psdCone (Fin p)) psdRankOneFeature ∧
      IsIsometricEquivariantFeature (ProperCone.psdCone (Fin p)) psdRankOneFeature := by
  refine ⟨⟨ProperCone.isSelfDual_psdCone (Fin p), fun u ↦
      ProperCone.outerSelf_mem_psdCone u⟩, fun U ↦ ?_⟩
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (U (PiLp.single 2 j (1 : ℝ))).ofLp i
  have hU_mulVec : ∀ x : EuclideanSpace ℝ (Fin p), (U x).ofLp = M *ᵥ x.ofLp := fun x ↦ by
    have hx : x = ∑ j : Fin p, x.ofLp j • PiLp.single 2 j (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [hkj.symm]) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp
    conv_lhs => rw [hx, map_sum]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [U.map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  have hMTM : Mᵀ * M = 1 := by
    ext i j; rw [Matrix.mul_apply]
    have h1 : ∑ k : Fin p, (Mᵀ) i k * M k j =
        inner ℝ (U (PiLp.single 2 j (1 : ℝ))) (U (PiLp.single 2 i (1 : ℝ))) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [M, RCLike.inner_apply]
    rw [h1, U.inner_map_map, PiLp.inner_apply]
    rcases eq_or_ne i j with rfl | hne
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
    · rw [Matrix.one_apply_ne hne]
      exact Finset.sum_eq_zero fun k _ ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [*]
  have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hMTM
  have hsymm (N : Matrix (Fin p) (Fin p) ℝ) (X : Matrix.SymmFrobenius (Fin p)) :
      (N * X.toMatrix * Nᵀ).IsSymm := by
    change (N * X.toMatrix * Nᵀ)ᵀ = N * X.toMatrix * Nᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc]
  have hpsd (N : Matrix (Fin p) (Fin p) ℝ) {X : Matrix.SymmFrobenius (Fin p)}
      (hX : X.toMatrix.PosSemidef) : (N * X.toMatrix * Nᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hX.mul_mul_conjTranspose_same N
  let iso : ProperCone.ConeIso (ProperCone.psdCone (Fin p)) (ProperCone.psdCone (Fin p)) :=
    ProperCone.ConeIso.ofNormSq
      (fun X ↦ Matrix.SymmFrobenius.ofIsSymm (M * X.toMatrix * Mᵀ) (hsymm M X))
      (fun Y ↦ Matrix.SymmFrobenius.ofIsSymm (Mᵀ * Y.toMatrix * M) (by simpa using hsymm Mᵀ Y))
      (fun X ↦ Matrix.SymmFrobenius.toMatrix_injective <| by
        change Mᵀ * (M * X.toMatrix * Mᵀ) * M = X.toMatrix
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMTM, Matrix.one_mul, Matrix.mul_assoc, hMTM,
          Matrix.mul_one])
      (fun Y ↦ Matrix.SymmFrobenius.toMatrix_injective <| by
        change M * (Mᵀ * Y.toMatrix * M) * Mᵀ = Y.toMatrix
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMMT, Matrix.one_mul, Matrix.mul_assoc, hMMT,
          Matrix.mul_one])
      (fun X₁ X₂ ↦ by ext i j; simp [Matrix.mul_add, Matrix.add_mul])
      (fun c X ↦ by ext i j; simp)
      (fun X ↦ by
        rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.norm_sq_eq_trace_sq]
        change ((M * X.toMatrix * Mᵀ) * (M * X.toMatrix * Mᵀ)).trace =
          (X.toMatrix * X.toMatrix).trace
        have hsq_mat : (M * X.toMatrix * Mᵀ) * (M * X.toMatrix * Mᵀ) =
            M * (X.toMatrix * X.toMatrix) * Mᵀ := by
          calc
            (M * X.toMatrix * Mᵀ) * (M * X.toMatrix * Mᵀ) =
                M * X.toMatrix * (Mᵀ * M) * X.toMatrix * Mᵀ := by simp only [Matrix.mul_assoc]
            _ = M * (X.toMatrix * X.toMatrix) * Mᵀ := by
              rw [hMTM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hsq_mat, Matrix.trace_mul_cycle M (X.toMatrix * X.toMatrix) Mᵀ, ← Matrix.mul_assoc,
          hMTM, Matrix.one_mul])
      (fun X ↦ ⟨fun h ↦ by
          have hb := hpsd Mᵀ h
          rwa [Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            hMTM, Matrix.one_mul, Matrix.mul_assoc, Matrix.transpose_transpose, hMTM,
            Matrix.mul_one] at hb,
        fun h ↦ hpsd M h⟩)
  refine ⟨iso.toLinearIsometryEquiv, fun Z ↦ iso.map_mem_iff (x := Z), fun x ↦ ?_⟩
  ext i j
  change (psdRankOneFeature (U x)).toMatrix i j = (M * (psdRankOneFeature x).toMatrix * Mᵀ) i j
  simp only [psdRankOneFeature_def, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, hU_mulVec x,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Cholesky Frobenius trace identity:
$\mathrm{tr}((L L^\top)(M M^\top)) = \mathrm{tr}(L^\top M (L^\top M)^\top) =
\sum_{i, j} ((L^\top M)_{i j})^2$. -/
theorem cholesky_frobenius_trace_eq_sum_sq {m : ℕ} (L M : Matrix (Fin m) (Fin m) ℝ) :
    ((L * Lᵀ) * (M * Mᵀ)).trace = ((Lᵀ * M) * (Lᵀ * M)ᵀ).trace ∧
      ((L * Lᵀ) * (M * Mᵀ)).trace = ∑ i : Fin m, ∑ j : Fin m, ((Lᵀ * M) i j) ^ 2 := by
  have hcyc : ((L * Lᵀ) * (M * Mᵀ)).trace = ((Lᵀ * M) * (Lᵀ * M)ᵀ).trace := by
    calc
      ((L * Lᵀ) * (M * Mᵀ)).trace = (L * (Lᵀ * (M * Mᵀ))).trace := by rw [Matrix.mul_assoc]
      _ = ((Lᵀ * (M * Mᵀ)) * L).trace := Matrix.trace_mul_comm L _
      _ = ((Lᵀ * M) * (Lᵀ * M)ᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨hcyc, hcyc.trans ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Symmetric LDL parameterization $L \, \mathrm{diag}(d) \, L^\top$. -/
def ldlMatrix {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (d_diag : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  L * Matrix.diagonal d_diag * Lᵀ

/-- Symmetric Frobenius element represented by `ldlMatrix L d_diag`. -/
noncomputable def ldlSymm {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (d_diag : Fin m → ℝ) :
    Matrix.SymmFrobenius (Fin m) :=
  Matrix.SymmFrobenius.ofIsSymm (ldlMatrix L d_diag) (by
    change (L * Matrix.diagonal d_diag * Lᵀ)ᵀ = L * Matrix.diagonal d_diag * Lᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc])

/-- When `∀ k, 0 ≤ d_diag k`, `ldlSymm L d_diag` belongs to `ProperCone.psdCone (Fin m)`. -/
theorem ldlSymm_mem_psdCone {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    {d_diag : Fin m → ℝ} (hd : ∀ k, 0 ≤ d_diag k) :
    ldlSymm L d_diag ∈ ProperCone.psdCone (Fin m) := by
  rw [ProperCone.mem_psdCone_iff]
  change (L * Matrix.diagonal d_diag * Lᵀ).PosSemidef
  have hdiag : (Matrix.diagonal d_diag).PosSemidef := Matrix.PosSemidef.diagonal hd
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same L

/-- Exact LDL Frobenius inner-product identity: for nonnegative diagonals $d_A, d_B \ge 0$,
$\langle L_A D_A L_A^\top, L_B D_B L_B^\top \rangle_F =
\lVert D_B^{1/2} L_B^\top L_A D_A^{1/2} \rVert_F^2$. -/
theorem ldl_frobenius_trace_eq_sum_sq {m : ℕ} (L_A L_B : Matrix (Fin m) (Fin m) ℝ)
    {d_A d_B : Fin m → ℝ} (hd_A : ∀ k, 0 ≤ d_A k) (hd_B : ∀ k, 0 ≤ d_B k) :
    inner ℝ (ldlSymm L_A d_A) (ldlSymm L_B d_B) =
        (ldlMatrix L_A d_A * ldlMatrix L_B d_B).trace ∧
      (ldlMatrix L_A d_A * ldlMatrix L_B d_B).trace =
        ∑ i : Fin m, ∑ j : Fin m,
          ((Matrix.diagonal (fun k ↦ √(d_B k)) * L_Bᵀ * L_A *
            Matrix.diagonal (fun k ↦ √(d_A k))) i j) ^ 2 := by
  refine ⟨by rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; rfl, ?_⟩
  let F_A := L_A * Matrix.diagonal (fun k ↦ √(d_A k))
  let F_B := L_B * Matrix.diagonal (fun k ↦ √(d_B k))
  have hFA : F_A * F_Aᵀ = ldlMatrix L_A d_A := by
    dsimp [F_A, ldlMatrix]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      L_A * Matrix.diagonal (fun k ↦ √(d_A k)) * (Matrix.diagonal (fun k ↦ √(d_A k)) * L_Aᵀ) =
          L_A * (Matrix.diagonal (fun k ↦ √(d_A k)) *
            Matrix.diagonal (fun k ↦ √(d_A k))) * L_Aᵀ := by simp only [Matrix.mul_assoc]
      _ = L_A * Matrix.diagonal d_A * L_Aᵀ := by
        rw [Matrix.diagonal_mul_diagonal]; congr 3; funext k; exact Real.mul_self_sqrt (hd_A k)
  have hFB : F_B * F_Bᵀ = ldlMatrix L_B d_B := by
    dsimp [F_B, ldlMatrix]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      L_B * Matrix.diagonal (fun k ↦ √(d_B k)) * (Matrix.diagonal (fun k ↦ √(d_B k)) * L_Bᵀ) =
          L_B * (Matrix.diagonal (fun k ↦ √(d_B k)) *
            Matrix.diagonal (fun k ↦ √(d_B k))) * L_Bᵀ := by simp only [Matrix.mul_assoc]
      _ = L_B * Matrix.diagonal d_B * L_Bᵀ := by
        rw [Matrix.diagonal_mul_diagonal]; congr 3; funext k; exact Real.mul_self_sqrt (hd_B k)
  rw [← hFA, ← hFB, Matrix.trace_mul_comm (F_A * F_Aᵀ) (F_B * F_Bᵀ),
    (cholesky_frobenius_trace_eq_sum_sq F_B F_A).2]
  have hprod : F_Bᵀ * F_A =
      Matrix.diagonal (fun k ↦ √(d_B k)) * L_Bᵀ * L_A * Matrix.diagonal (fun k ↦ √(d_A k)) := by
    dsimp [F_A, F_B]; rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [hprod]

/-- Joint intended-domain non-vacuity across all `p ≥ 2` and `d_v ≥ 1`: both
`(ProperCone.psdCone (Fin p), psdRankOneFeature)` and
`(ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)), lorentzBoundaryFeature)` simultaneously
inhabit irreducible symmetric cones satisfying all three standing geometric assumptions, and admit
non-degenerate multi-token sequences with strictly interior convex output-gate weights
`0 < α_1 < 1`. -/
theorem conic_attention_joint_nonvacuity {p d_v : ℕ} (hp : 2 ≤ p) (hdv : 1 ≤ d_v) :
    ((ProperCone.psdCone (Fin p)).IsIrreducibleSymmetricCone ∧
        IsSelfDualConeFeature (ProperCone.psdCone (Fin p)) psdRankOneFeature ∧
        IsIsometricEquivariantFeature (ProperCone.psdCone (Fin p)) psdRankOneFeature ∧
        (ProperCone.psdCone (Fin p)).IsHomogeneous) ∧
      ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))).IsIrreducibleSymmetricCone ∧
        IsSelfDualConeFeature (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)))
          lorentzBoundaryFeature ∧
        IsIsometricEquivariantFeature (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)))
          lorentzBoundaryFeature ∧
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))).IsHomogeneous) ∧
      ∃ (q k : Fin 2 → EuclideanSpace ℝ (Fin p)) (v : Fin 2 → EuclideanSpace ℝ (Fin d_v)),
        v 0 ≠ v 1 ∧
        0 < outputGatePrevDenom psdRankOneFeature q k 1 ∧
        0 < outputGateCurScore psdRankOneFeature q k 1 ∧
        0 < outputGateAlpha psdRankOneFeature q k 1 ∧
        outputGateAlpha psdRankOneFeature q k 1 < 1 ∧
        0 < outputGatePrevDenom lorentzBoundaryFeature q k 1 ∧
        0 < outputGateCurScore lorentzBoundaryFeature q k 1 ∧
        0 < outputGateAlpha lorentzBoundaryFeature q k 1 ∧
        outputGateAlpha lorentzBoundaryFeature q k 1 < 1 := by
  have _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hpsd_pos, hpsd_iso⟩ := isSelfDual_and_isometricEquivariant_psdRankOne p
  obtain ⟨hlor_pos, hlor_iso⟩ := isSelfDual_and_isometricEquivariant_lorentzBoundary p
  refine ⟨⟨ProperCone.isIrreducibleSymmetricCone_psdCone (Fin p), hpsd_pos, hpsd_iso,
      ProperCone.isHomogeneous_psdCone (Fin p)⟩,
    ⟨ProperCone.isIrreducibleSymmetricCone_secondOrderCone
        (by rw [finrank_euclideanSpace_fin]; exact hp),
      hlor_pos, hlor_iso, ProperCone.isHomogeneous_secondOrderCone⟩, ?_⟩
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let e0 : EuclideanSpace ℝ (Fin p) := PiLp.single 2 i0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin p) := PiLp.single 2 i1 (1 : ℝ)
  let q : Fin 2 → EuclideanSpace ℝ (Fin p) := ![e0 + e1, e0 + e1]
  let k : Fin 2 → EuclideanSpace ℝ (Fin p) := ![e0, e1]
  let j0 : Fin d_v := ⟨0, by omega⟩
  let v : Fin 2 → EuclideanSpace ℝ (Fin d_v) := ![0, PiLp.single 2 j0 (1 : ℝ)]
  have hv_ne : v 0 ≠ v 1 := fun h ↦ by
    simpa [v] using congrArg (fun w : EuclideanSpace ℝ (Fin d_v) ↦ w.ofLp j0) h
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have he01_inner : inner ℝ e0 e1 = 0 := by
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rcases eq_or_ne r i0 with rfl | hr0
      · simp [e0, e1, hi01]
      · simp [e0, hr0]
  have hq_e0 : inner ℝ (q 1) e0 = 1 := by
    change inner ℝ (e0 + e1) e0 = 1
    rw [inner_add_left, real_inner_self_eq_norm_sq, he0_norm, real_inner_comm, he01_inner]
    norm_num
  have hq_e1 : inner ℝ (q 1) e1 = 1 := by
    change inner ℝ (e0 + e1) e1 = 1
    rw [inner_add_left, he01_inner, real_inner_self_eq_norm_sq, he1_norm]; norm_num
  have hprevZ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (ψ : EuclideanSpace ℝ (Fin p) → F) : linAttPrevStateZ ψ k (1 : Fin 2) = ψ e0 := by
    rw [linAttPrevStateZ_def, Fin.sum_univ_two]; simp [k]
  have hpsd_prev : outputGatePrevDenom psdRankOneFeature q k 1 = 1 := by
    rw [outputGatePrevDenom, hprevZ psdRankOneFeature, inner_psdRankOneFeature, hq_e0]; norm_num
  have hpsd_cur : outputGateCurScore psdRankOneFeature q k 1 = 1 := by
    rw [outputGateCurScore, show k 1 = e1 from rfl, inner_psdRankOneFeature, hq_e1]; norm_num
  have hpsd_D : outputGateCurDenom psdRankOneFeature q k 1 = 2 := by
    rw [outputGateCurDenom_eq_add, hpsd_prev, hpsd_cur]; norm_num
  have hq1_nonneg : 0 ≤ ‖q 1‖ := norm_nonneg _
  have hlor_prev : 0 < outputGatePrevDenom lorentzBoundaryFeature q k 1 := by
    rw [outputGatePrevDenom, hprevZ lorentzBoundaryFeature,
      (lorentzBoundaryFeature_properties (q 1) e0).2.2.2.1, hq_e0, he0_norm]
    linarith
  have hlor_cur : 0 < outputGateCurScore lorentzBoundaryFeature q k 1 := by
    rw [outputGateCurScore, show k 1 = e1 from rfl,
      (lorentzBoundaryFeature_properties (q 1) e1).2.2.2.1, hq_e1, he1_norm]
    linarith
  have hlor_D : outputGateCurDenom lorentzBoundaryFeature q k 1 =
      outputGatePrevDenom lorentzBoundaryFeature q k 1 +
        outputGateCurScore lorentzBoundaryFeature q k 1 :=
    outputGateCurDenom_eq_add _ _ _ _
  refine ⟨q, k, v, hv_ne, by linarith, by linarith, ?_, ?_, hlor_prev, hlor_cur, ?_, ?_⟩
  · rw [outputGateAlpha, hpsd_prev, hpsd_D]; norm_num
  · rw [outputGateAlpha, hpsd_prev, hpsd_D]; norm_num
  · rw [outputGateAlpha, hlor_D]; exact div_pos hlor_prev (by linarith)
  · rw [outputGateAlpha, hlor_D, div_lt_one (by linarith)]; linarith

end KoecherVinbergAndClassicalFeatures

end Papers.arxiv_2607_17419

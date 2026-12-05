module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Generalized Context-Aware Local Polynomial Regression: Core Carriers and Estimators

This module formalizes the polynomial basis, bandwidth-rescaled Euclidean kernels, decomposed
context-aware predictor kernels, classical LPR specialization, and empirical GC-LPR weighted
least-squares estimators of `arXiv:2604.25237v1`.

## Main declarations

- `Papers.«arxiv-2604.25237».MultiIndex`: multi-indices `α ∈ ℕ^d` of total degree at most `p`,
  with `card_multiIndex : Fintype.card (MultiIndex d p) = (p + d).choose d`.
- `Papers.«arxiv-2604.25237».monomialBasis`, `Papers.«arxiv-2604.25237».localPoly`,
  `Papers.«arxiv-2604.25237».interceptVec`: polynomial basis `r_p`, local polynomial `g_z(u; β)`,
  and intercept unit vector `e_1`.
- `Papers.«arxiv-2604.25237».rescaledKernel`, `Papers.«arxiv-2604.25237».DecomposedKernel`,
  `Papers.«arxiv-2604.25237».standardLprKernel`: bandwidth-rescaled Euclidean kernel `K_{0,H}`,
  compound context-aware predictor kernel `K_c`, and context-free (`J = 0`) classical LPR kernel.
- `Papers.«arxiv-2604.25237».DecomposedKernel.loss`, `DecomposedKernel.localGram`,
  `DecomposedKernel.betaHat`, `DecomposedKernel.estimator`,
  `DecomposedKernel.betaHat_isUniqueMin`: empirical GC-LPR objective, local Gram matrix `G_n(x)`,
  coefficient vector `β̂(x)`, intercept estimator `m̂(x)`, and unique weighted least-squares
  optimality under nonsingular `G_n(x)`.

## Source correspondence

- Section 2.1 (`gclpr.tex:83-112`, `\label{eq:lpr_loss}`)
- Section 3.2 (`gclpr.tex:169-230`, `\label{eq:kc_def}`, `\label{eq:gc_lpr_loss}`)

-/

public section

namespace Papers.arxiv_2604_25237

open scoped BigOperators Matrix

/-! ### Multi-index basis and cardinality -/

/-- Multi-indices `α ∈ ℕ^d` of total degree `∑ j, α j ≤ p`, representing `𝒜_p` in Section 2.1. -/
@[ext]
structure MultiIndex (d p : ℕ) where
  /-- Coordinate exponent tuple `α : Fin d → ℕ`. -/
  exp : Fin d → ℕ
  /-- Total-degree bound `|α| ≤ p`. -/
  sum_le : ∑ j, exp j ≤ p
  deriving DecidableEq

/-- Total degree `|α| = ∑ j, α_j` of a multi-index. -/
def MultiIndex.degree {d p : ℕ} (α : MultiIndex d p) : ℕ :=
  ∑ j, α.exp j

lemma MultiIndex.degree_def {d p : ℕ} (α : MultiIndex d p) :
    α.degree = ∑ j, α.exp j := by rfl

@[simp]
lemma MultiIndex.degree_le {d p : ℕ} (α : MultiIndex d p) :
    α.degree ≤ p := α.sum_le

lemma MultiIndex.exp_le {d p : ℕ} (α : MultiIndex d p) (j : Fin d) :
    α.exp j ≤ p :=
  le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) α.sum_le

/-- Equivalence between `MultiIndex d p` and bounded exponent tuples in `Fin (p + 1)`. -/
def multiIndexEquivSubtype (d p : ℕ) :
    MultiIndex d p ≃ {f : Fin d → Fin (p + 1) // ∑ j, (f j : ℕ) ≤ p} where
  toFun α := ⟨fun j ↦ ⟨α.exp j, Nat.lt_succ_of_le (α.exp_le j)⟩, α.sum_le⟩
  invFun f := ⟨fun j ↦ (f.1 j : ℕ), f.2⟩
  left_inv α := by ext j; rfl
  right_inv f := by ext j; rfl

instance instFintypeMultiIndex (d p : ℕ) : Fintype (MultiIndex d p) :=
  Fintype.ofEquiv _ (multiIndexEquivSubtype d p).symm

/-- The zero multi-index `0 ∈ 𝒜_p`, corresponding to the constant polynomial term. -/
def zeroMultiIndex (d p : ℕ) : MultiIndex d p where
  exp := 0
  sum_le := by simp

@[simp]
lemma zeroMultiIndex_exp (d p : ℕ) (j : Fin d) :
    (zeroMultiIndex d p).exp j = 0 := by rfl

@[simp]
lemma zeroMultiIndex_degree (d p : ℕ) :
    (zeroMultiIndex d p).degree = 0 := by
  simp [MultiIndex.degree]

instance instInhabitedMultiIndex (d p : ℕ) : Inhabited (MultiIndex d p) :=
  ⟨zeroMultiIndex d p⟩

private def multiIndexSuccEquiv (d p : ℕ) :
    MultiIndex (d + 1) p ≃ Σ k : Fin (p + 1), MultiIndex d (p - k.1) where
  toFun α :=
    ⟨⟨α.exp 0, Nat.lt_succ_of_le (α.exp_le 0)⟩,
      ⟨fun j ↦ α.exp j.succ, by
        have h := α.sum_le
        rw [Fin.sum_univ_succ] at h
        dsimp only
        omega⟩⟩
  invFun s :=
    ⟨Fin.cons (s.1 : ℕ) s.2.exp, by
      rw [Fin.sum_univ_succ]
      have h1 : (s.1 : ℕ) ≤ p := Nat.le_of_lt_succ s.1.2
      have h2 := s.2.sum_le
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega⟩
  left_inv α := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp
  right_inv s := by
    rcases s with ⟨k, β⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext j
    simp

private lemma sum_choose_sub (d : ℕ) :
    ∀ p : ℕ, ∑ k ∈ Finset.range (p + 1), (p - k + d).choose d = (p + (d + 1)).choose (d + 1)
  | 0 => by simp
  | p + 1 => by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [sum_choose_sub d p]
      have h1 : p + 1 + d = p + (d + 1) := by omega
      have h2 : p + 1 + (d + 1) = (p + (d + 1)) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (p + (d + 1)) d, add_comm]

/-- The multi-index set `𝒜_p` on `ℝ^d` has cardinality `M = (p + d).choose d`. -/
theorem card_multiIndex (d p : ℕ) :
    Fintype.card (MultiIndex d p) = (p + d).choose d := by
  induction d generalizing p with
  | zero =>
      have : Unique (MultiIndex 0 p) :=
        { default := zeroMultiIndex 0 p
          uniq := fun a ↦ by ext j; exact Fin.elim0 j }
      simp
  | succ d ih =>
      rw [Fintype.card_congr (multiIndexSuccEquiv d p), Fintype.card_sigma]
      simp_rw [ih]
      rw [Fin.sum_univ_eq_sum_range fun k ↦ (p - k + d).choose d]
      exact sum_choose_sub d p

/-- Monomial basis vector `r_p(t) = (t^α)_{α ∈ 𝒜_p}` on `EuclideanSpace ℝ (Fin d)`. -/
def monomialBasis (d p : ℕ) (t : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d p) : ℝ :=
  ∏ j : Fin d, (t.ofLp j) ^ (α.exp j)

lemma monomialBasis_def (d p : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    monomialBasis d p t = fun α ↦ ∏ j : Fin d, (t.ofLp j) ^ (α.exp j) := by rfl

lemma monomialBasis_apply (d p : ℕ) (t : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d p) :
    monomialBasis d p t α = ∏ j : Fin d, (t.ofLp j) ^ (α.exp j) := by rfl

@[simp]
lemma monomialBasis_zero_index (d p : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    monomialBasis d p t (zeroMultiIndex d p) = 1 := by
  simp [monomialBasis]

@[simp]
lemma monomialBasis_at_zero {d p : ℕ} (α : MultiIndex d p) :
    monomialBasis d p 0 α = if α = zeroMultiIndex d p then 1 else 0 := by
  by_cases hα : α = zeroMultiIndex d p
  · subst hα; simp
  · simp only [hα, ↓reduceIte]
    have hex : ∃ j : Fin d, α.exp j ≠ 0 := by
      by_contra! hall
      apply hα
      ext j
      exact hall j
    rcases hex with ⟨j₀, hj₀⟩
    rw [monomialBasis_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [zero_pow hj₀])

lemma abs_monomialBasis_le {d p : ℕ} (t : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d p) :
    |monomialBasis d p t α| ≤ ‖t‖ ^ α.degree := by
  rw [monomialBasis_apply, Finset.abs_prod, MultiIndex.degree_def, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le t j) _

/-- Intercept selector `e_1 : MultiIndex d p → ℝ` picking out the `α = 0` coordinate. -/
def interceptVec (d p : ℕ) : MultiIndex d p → ℝ :=
  Pi.single (zeroMultiIndex d p) 1

lemma interceptVec_def (d p : ℕ) :
    interceptVec d p = Pi.single (zeroMultiIndex d p) 1 := by rfl

@[simp]
lemma interceptVec_apply (d p : ℕ) (α : MultiIndex d p) :
    interceptVec d p α = if α = zeroMultiIndex d p then 1 else 0 := by
  by_cases h : α = zeroMultiIndex d p <;> simp [interceptVec, h]

@[simp]
lemma dotProduct_interceptVec_left {d p : ℕ} (β : MultiIndex d p → ℝ) :
    dotProduct (interceptVec d p) β = β (zeroMultiIndex d p) := by
  simp [interceptVec]

@[simp]
lemma dotProduct_interceptVec_right {d p : ℕ} (β : MultiIndex d p → ℝ) :
    dotProduct β (interceptVec d p) = β (zeroMultiIndex d p) := by
  simp [interceptVec]

/-- Local polynomial `g_z(u; β) = r_p(u - z)ᵀ β` centered at `z`. -/
def localPoly {d p : ℕ} (z u : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d p → ℝ) : ℝ :=
  dotProduct (monomialBasis d p (u - z)) β

lemma localPoly_def {d p : ℕ} (z u : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d p → ℝ) :
    localPoly z u β = dotProduct (monomialBasis d p (u - z)) β := by rfl

@[simp]
lemma localPoly_self {d p : ℕ} (z : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d p → ℝ) :
    localPoly z z β = β (zeroMultiIndex d p) := by
  have h0 : monomialBasis d p (z - z) = interceptVec d p := by
    ext α
    rw [sub_self, monomialBasis_at_zero, interceptVec_apply]
  rw [localPoly_def, h0, dotProduct_interceptVec_left]

/-! ### Euclidean matrix action and rescaled kernel -/

/-- Action of a `d × d` real matrix on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def applyMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin A v

lemma applyMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    applyMatrix A = Matrix.toEuclideanLin A := by rfl

@[simp]
lemma applyMatrix_ofLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (applyMatrix A v).ofLp = A.mulVec v.ofLp := by rfl

@[simp]
lemma applyMatrix_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    applyMatrix A 0 = 0 :=
  map_zero (Matrix.toEuclideanLin A)

@[simp]
lemma applyMatrix_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix 1 v = v := by
  ext j
  simp [applyMatrix_ofLp]

lemma applyMatrix_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix A (u + v) = applyMatrix A u + applyMatrix A v :=
  map_add (Matrix.toEuclideanLin A) u v

lemma applyMatrix_sub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix A (u - v) = applyMatrix A u - applyMatrix A v :=
  map_sub (Matrix.toEuclideanLin A) u v

@[simp]
lemma applyMatrix_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix A (-v) = -applyMatrix A v :=
  map_neg (Matrix.toEuclideanLin A) v

lemma applyMatrix_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix A (c • v) = c • applyMatrix A v :=
  map_smul (Matrix.toEuclideanLin A) c v

@[simp]
lemma applyMatrix_smul_one {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix (c • (1 : Matrix (Fin d) (Fin d) ℝ)) v = c • v := by
  ext j
  simp [applyMatrix_ofLp, Matrix.smul_mulVec]

lemma applyMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix (A * B) v = applyMatrix A (applyMatrix B v) := by
  ext j
  simp [applyMatrix_ofLp, Matrix.mulVec_mulVec]

lemma applyMatrix_inv_cancel_left {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix A⁻¹ (applyMatrix A v) = v := by
  rw [← applyMatrix_mul, Matrix.nonsing_inv_mul A hA, applyMatrix_one]

lemma applyMatrix_inv_cancel_right {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (v : EuclideanSpace ℝ (Fin d)) :
    applyMatrix A (applyMatrix A⁻¹ v) = v := by
  rw [← applyMatrix_mul, Matrix.mul_nonsing_inv A hA, applyMatrix_one]

/-- Induced Euclidean operator norm `‖H‖` of a bandwidth matrix `H` on `ℝ^d`. -/
noncomputable def bandwidthOpNorm {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H)‖

lemma bandwidthOpNorm_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    bandwidthOpNorm H = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H)‖ := by rfl

lemma bandwidthOpNorm_nonneg {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ bandwidthOpNorm H :=
  norm_nonneg _

lemma norm_applyMatrix_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖applyMatrix H v‖ ≤ bandwidthOpNorm H * ‖v‖ :=
  (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H)).le_opNorm v

/-- Bandwidth-rescaled Euclidean kernel `K_{0,H}(t) = |det H|⁻¹ K_0(H⁻¹ t)`. -/
noncomputable def rescaledKernel {d : ℕ} (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |H.det|⁻¹ * K₀ (applyMatrix H⁻¹ t)

lemma rescaledKernel_def {d : ℕ} (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    rescaledKernel K₀ H = fun t ↦ |H.det|⁻¹ * K₀ (applyMatrix H⁻¹ t) := by rfl

@[simp]
lemma rescaledKernel_apply {d : ℕ} (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel K₀ H t = |H.det|⁻¹ * K₀ (applyMatrix H⁻¹ t) := by rfl

lemma rescaledKernel_nonneg {d : ℕ} {K₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₀ : ∀ t, 0 ≤ K₀ t) (H : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rescaledKernel K₀ H t :=
  mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hK₀ _)

lemma rescaledKernel_neg {d : ℕ} {K₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hEven : ∀ t, K₀ (-t) = K₀ t) (H : Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel K₀ H (-t) = rescaledKernel K₀ H t := by
  simp [rescaledKernel, hEven]

/-- Isotropic specialization `H = h I_d` yields `K_{0, h I_d}(t) = (h^d)⁻¹ K_0(h⁻¹ • t)`. -/
theorem rescaledKernel_isotropic {d : ℕ} (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) (t : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel K₀ (h • (1 : Matrix (Fin d) (Fin d) ℝ)) t =
      (h ^ d)⁻¹ * K₀ (h⁻¹ • t) := by
  have hne : h ≠ 0 := hh.ne'
  have hinv : (h • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = h⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hne, one_smul]
  simp [rescaledKernel, abs_of_pos (pow_pos hh d), hinv]

/-! ### Decomposed context-aware predictor kernel and GC-LPR estimators -/

/-- A decomposed context-aware predictor kernel family over predictor space `𝒳`, decoupling the
Euclidean fitting coordinate chart `chart : 𝒳 → ℝ^d` and base kernel `baseKernel` from `J`
auxiliary context feature maps and symmetric context kernels (`\label{eq:kc_def}`). -/
@[ext]
structure DecomposedKernel (𝒳 : Type*) (d J : ℕ) (𝒞 Η : Fin J → Type*) where
  /-- Euclidean fitting coordinate chart `ψ_0 : 𝒳 → ℝ^d`. -/
  chart : 𝒳 → EuclideanSpace ℝ (Fin d)
  /-- Base Euclidean kernel `K_0 : ℝ^d → ℝ`. -/
  baseKernel : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Auxiliary context feature maps `ψ_j : 𝒳 → 𝒞_j`. -/
  contextMap : (j : Fin J) → 𝒳 → 𝒞 j
  /-- Context similarity kernels `K_j(·, ·; η_j)` on `𝒞_j`. -/
  contextFactor : (j : Fin J) → Η j → 𝒞 j → 𝒞 j → ℝ
  /-- Fixed context bandwidth parameters `(η_1, ..., η_J)`. -/
  contextBandwidth : (j : Fin J) → Η j

/-- Context-free (`J = 0`) classical Euclidean local polynomial regression kernel on `ℝ^d`
(Section 2.1, `\label{eq:lpr_loss}`). -/
def standardLprKernel (d : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    DecomposedKernel (EuclideanSpace ℝ (Fin d)) d 0 Fin.elim0 Fin.elim0 where
  chart := id
  baseKernel := K₀
  contextMap j := Fin.elim0 j
  contextFactor j := Fin.elim0 j
  contextBandwidth j := Fin.elim0 j

section EstimatorAPI

variable {𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
  (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)

/-- Auxiliary product context weight `W(x, u) = ∏_{j=1}^J K_j(ψ_j(x), ψ_j(u); η_j)`. -/
def DecomposedKernel.contextWeight (x u : 𝒳) : ℝ :=
  ∏ j : Fin J, 𝒟.contextFactor j (𝒟.contextBandwidth j) (𝒟.contextMap j x) (𝒟.contextMap j u)

lemma DecomposedKernel.contextWeight_def :
    𝒟.contextWeight = fun x u ↦
      ∏ j : Fin J, 𝒟.contextFactor j (𝒟.contextBandwidth j)
        (𝒟.contextMap j x) (𝒟.contextMap j u) := by rfl

@[simp]
lemma DecomposedKernel.contextWeight_apply (x u : 𝒳) :
    𝒟.contextWeight x u =
      ∏ j : Fin J, 𝒟.contextFactor j (𝒟.contextBandwidth j)
        (𝒟.contextMap j x) (𝒟.contextMap j u) := by rfl

lemma standardLprKernel_contextWeight (d : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z u : EuclideanSpace ℝ (Fin d)) :
    (standardLprKernel d K₀).contextWeight z u = 1 := by
  simp

/-- Compound predictor kernel `K_c(x, u; ℋ_c) = K_{0,H}(ψ_0(x) - ψ_0(u)) W(x, u)`
(`\label{eq:kc_def}`). -/
noncomputable def DecomposedKernel.eval (H : Matrix (Fin d) (Fin d) ℝ) (x u : 𝒳) : ℝ :=
  rescaledKernel 𝒟.baseKernel H (𝒟.chart x - 𝒟.chart u) * 𝒟.contextWeight x u

lemma DecomposedKernel.eval_def (H : Matrix (Fin d) (Fin d) ℝ) :
    𝒟.eval H = fun x u ↦
      rescaledKernel 𝒟.baseKernel H (𝒟.chart x - 𝒟.chart u) * 𝒟.contextWeight x u := by rfl

@[simp]
lemma DecomposedKernel.eval_apply (H : Matrix (Fin d) (Fin d) ℝ) (x u : 𝒳) :
    𝒟.eval H x u =
      rescaledKernel 𝒟.baseKernel H (𝒟.chart x - 𝒟.chart u) * 𝒟.contextWeight x u := by rfl

/-- When `K_0` is even, `K_c(x, u; ℋ_c) = K_{0,H}(ψ_0(u) - ψ_0(x)) W(x, u)` (`gclpr.tex:199`). -/
lemma DecomposedKernel.eval_eq_chart_sub (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (H : Matrix (Fin d) (Fin d) ℝ) (x u : 𝒳) :
    𝒟.eval H x u =
      rescaledKernel 𝒟.baseKernel H (𝒟.chart u - 𝒟.chart x) * 𝒟.contextWeight x u := by
  have hsub : 𝒟.chart x - 𝒟.chart u = -(𝒟.chart u - 𝒟.chart x) := by abel
  rw [DecomposedKernel.eval_apply, hsub, rescaledKernel_neg hEven]

lemma DecomposedKernel.contextWeight_nonneg
    (hNonneg : ∀ j c₁ c₂, 0 ≤ 𝒟.contextFactor j (𝒟.contextBandwidth j) c₁ c₂)
    (x u : 𝒳) :
    0 ≤ 𝒟.contextWeight x u :=
  Finset.prod_nonneg fun j _ ↦ hNonneg j _ _

lemma DecomposedKernel.eval_nonneg
    (hK₀ : ∀ t, 0 ≤ 𝒟.baseKernel t)
    (hNonneg : ∀ j c₁ c₂, 0 ≤ 𝒟.contextFactor j (𝒟.contextBandwidth j) c₁ c₂)
    (H : Matrix (Fin d) (Fin d) ℝ) (x u : 𝒳) :
    0 ≤ 𝒟.eval H x u :=
  mul_nonneg (rescaledKernel_nonneg hK₀ H _) (𝒟.contextWeight_nonneg hNonneg x u)

/-- Empirical GC-LPR weighted least-squares objective `\mathcal{L}_{\mathrm{gc\text{-}lpr}}(x)`
(`\label{eq:gc_lpr_loss}`). -/
noncomputable def DecomposedKernel.loss (p : ℕ) {n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) (β : MultiIndex d p → ℝ) : ℝ :=
  ∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β) ^ 2 * 𝒟.eval H x (X i)

lemma DecomposedKernel.loss_def (p : ℕ) {n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    𝒟.loss p H x X Y = fun β ↦
      ∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β) ^ 2 * 𝒟.eval H x (X i) := by
  rfl

@[simp]
lemma DecomposedKernel.loss_apply (p : ℕ) {n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) (β : MultiIndex d p → ℝ) :
    𝒟.loss p H x X Y β =
      ∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β) ^ 2 * 𝒟.eval H x (X i) := by
  rfl

@[simp]
lemma standardLprKernel_chart (d : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (standardLprKernel d K₀).chart = id := by rfl

@[simp]
lemma standardLprKernel_baseKernel (d : ℕ) (K₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (standardLprKernel d K₀).baseKernel = K₀ := by rfl

/-- For even `K_0`, the context-free (`J = 0`) GC-LPR objective equals `|det H|⁻¹` times the
unnormalized classical LPR objective `\label{eq:lpr_loss}` (`gclpr.tex:93-97`). -/
theorem standardLprKernel_loss_eq_unnormalized {d p n : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hEven : ∀ t, K₀ (-t) = K₀ t)
    (H : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (β : MultiIndex d p → ℝ) :
    (standardLprKernel d K₀).loss p H z Z Y β =
      |H.det|⁻¹ *
        ∑ i : Fin n, (Y i - localPoly z (Z i) β) ^ 2 * K₀ (applyMatrix H⁻¹ (Z i - z)) := by
  rw [DecomposedKernel.loss_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(standardLprKernel d K₀).eval_eq_chart_sub hEven]
  simp only [standardLprKernel_chart, standardLprKernel_baseKernel,
    standardLprKernel_contextWeight, id_eq, rescaledKernel_apply, mul_one]
  ring

/-- Empirical local Gram matrix `G_n(x) = ∑_{i=1}^n K_c(x, X_i) r_p(Z_i - z) r_p(Z_i - z)ᵀ`
(`gclpr.tex:190`). -/
noncomputable def DecomposedKernel.localGram (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) :
    Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
  Matrix.of fun α γ ↦
    ∑ i : Fin n, 𝒟.eval H x (X i) *
      monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
      monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) γ

@[simp]
lemma DecomposedKernel.localGram_apply (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳)
    (α γ : MultiIndex d p) :
    𝒟.localGram p H x X α γ =
      ∑ i : Fin n, 𝒟.eval H x (X i) *
        monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
        monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) γ := by rfl

/-- Empirical right-hand side `∑_{i=1}^n K_c(x, X_i) r_p(Z_i - z) Y_i` of the normal equations. -/
noncomputable def DecomposedKernel.rhsVec (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    (α : MultiIndex d p) : ℝ :=
  ∑ i : Fin n, 𝒟.eval H x (X i) * monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α * Y i

@[simp]
lemma DecomposedKernel.rhsVec_apply (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    (α : MultiIndex d p) :
    𝒟.rhsVec p H x X Y α =
      ∑ i : Fin n, 𝒟.eval H x (X i) * monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α * Y i := by
  rfl

/-- GC-LPR coefficient vector `β̂(x) = G_n(x)⁻¹ ∑_{i=1}^n K_c(x, X_i) r_p(Z_i - z) Y_i`
(`gclpr.tex:194`). -/
noncomputable def DecomposedKernel.betaHat (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    MultiIndex d p → ℝ :=
  (𝒟.localGram p H x X)⁻¹.mulVec (𝒟.rhsVec p H x X Y)

lemma DecomposedKernel.betaHat_def (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    𝒟.betaHat p H x X Y = (𝒟.localGram p H x X)⁻¹.mulVec (𝒟.rhsVec p H x X Y) := by rfl

/-- GC-LPR intercept estimator `m̂(x) = e_1ᵀ β̂(x) = β̂_0(x)` (`gclpr.tex:100, 428`). -/
noncomputable def DecomposedKernel.estimator (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) : ℝ :=
  dotProduct (interceptVec d p) (𝒟.betaHat p H x X Y)

lemma DecomposedKernel.estimator_def (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    𝒟.estimator p H x X Y = dotProduct (interceptVec d p) (𝒟.betaHat p H x X Y) := by rfl

@[simp]
lemma DecomposedKernel.estimator_eq_betaHat_zero (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    𝒟.estimator p H x X Y = 𝒟.betaHat p H x X Y (zeroMultiIndex d p) := by
  simp [DecomposedKernel.estimator]

/-- Normal-equations identity `G_n(x) β̂(x) = rhsVec(x)` when `G_n(x)` is nonsingular. -/
lemma DecomposedKernel.localGram_mulVec_betaHat {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    (hGram : IsUnit (𝒟.localGram p H x X).det) :
    (𝒟.localGram p H x X).mulVec (𝒟.betaHat p H x X Y) = 𝒟.rhsVec p H x X Y := by
  rw [DecomposedKernel.betaHat_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hGram, Matrix.one_mulVec]

/-- Exact quadratic expansion of `𝒟.loss` around `β̂(x)` when `G_n(x)` is nonsingular. -/
theorem DecomposedKernel.loss_eq_loss_betaHat_add_quad {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    (hGram : IsUnit (𝒟.localGram p H x X).det) (β : MultiIndex d p → ℝ) :
    𝒟.loss p H x X Y β =
      𝒟.loss p H x X Y (𝒟.betaHat p H x X Y) +
        ∑ i : Fin n,
          (localPoly (𝒟.chart x) (𝒟.chart (X i)) (β - 𝒟.betaHat p H x X Y)) ^ 2 *
            𝒟.eval H x (X i) := by
  set β₀ := 𝒟.betaHat p H x X Y
  set δ := β - β₀
  have hNormal := 𝒟.localGram_mulVec_betaHat Y hGram
  have hLin : ∀ i : Fin n,
      Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β =
        (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) -
          localPoly (𝒟.chart x) (𝒟.chart (X i)) δ := by
    intro i
    simp only [localPoly, δ, dotProduct_sub]
    ring
  have hCross :
      ∑ i : Fin n,
        2 * (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) *
          localPoly (𝒟.chart x) (𝒟.chart (X i)) δ * 𝒟.eval H x (X i) = 0 := by
    have hEach : ∀ α : MultiIndex d p,
        ∑ i : Fin n, 𝒟.eval H x (X i) *
            monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
            (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) = 0 := by
      intro α
      have hα := congr_fun hNormal α
      simp only [Matrix.mulVec, dotProduct, DecomposedKernel.localGram_apply,
        DecomposedKernel.rhsVec_apply, Finset.sum_mul] at hα
      rw [Finset.sum_comm] at hα
      simp only [localPoly, dotProduct, mul_sub, Finset.sum_sub_distrib]
      have hLhs :
          (∑ i : Fin n, 𝒟.eval H x (X i) *
            monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
            ∑ γ : MultiIndex d p,
              monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) γ * β₀ γ) =
          ∑ i : Fin n, ∑ γ : MultiIndex d p,
            𝒟.eval H x (X i) * monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
              monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) γ * β₀ γ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hLhs, hα, sub_self]
    calc
      ∑ i : Fin n,
          2 * (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) *
            localPoly (𝒟.chart x) (𝒟.chart (X i)) δ * 𝒟.eval H x (X i)
        = 2 * ∑ α : MultiIndex d p, δ α *
            ∑ i : Fin n, 𝒟.eval H x (X i) *
              monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
              (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) := by
            simp only [localPoly, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun α _ ↦ by ring
      _ = 0 := by simp_rw [hEach, mul_zero, Finset.sum_const_zero, mul_zero]
  simp only [DecomposedKernel.loss_apply]
  have hStep :
      ∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β) ^ 2 * 𝒟.eval H x (X i) =
        (∑ i : Fin n, (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) ^ 2 * 𝒟.eval H x (X i)) -
        (∑ i : Fin n,
          2 * (Y i - localPoly (𝒟.chart x) (𝒟.chart (X i)) β₀) *
            localPoly (𝒟.chart x) (𝒟.chart (X i)) δ * 𝒟.eval H x (X i)) +
        ∑ i : Fin n,
          (localPoly (𝒟.chart x) (𝒟.chart (X i)) δ) ^ 2 * 𝒟.eval H x (X i) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hLin i]
    ring
  rw [hStep, hCross, sub_zero]

/-- When `G_n(x)` is nonsingular and weights are nonnegative, `β̂(x)` is the unique global
minimizer of the empirical GC-LPR objective (`gclpr.tex:192-195`). -/
theorem DecomposedKernel.betaHat_isUniqueMin {p n : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : 𝒳} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    (hWeight : ∀ i, 0 ≤ 𝒟.eval H x (X i))
    (hGram : IsUnit (𝒟.localGram p H x X).det) :
    (∀ β, 𝒟.loss p H x X Y (𝒟.betaHat p H x X Y) ≤ 𝒟.loss p H x X Y β) ∧
      (∀ β, 𝒟.loss p H x X Y β = 𝒟.loss p H x X Y (𝒟.betaHat p H x X Y) ↔
        β = 𝒟.betaHat p H x X Y) := by
  refine ⟨fun β ↦ ?_, fun β ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩⟩
  · rw [𝒟.loss_eq_loss_betaHat_add_quad Y hGram β]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hWeight i))
  · rw [𝒟.loss_eq_loss_betaHat_add_quad Y hGram β] at hEq
    have hZero :
        ∑ i : Fin n,
          (localPoly (𝒟.chart x) (𝒟.chart (X i)) (β - 𝒟.betaHat p H x X Y)) ^ 2 *
            𝒟.eval H x (X i) = 0 := by linarith
    have hTermZero : ∀ i : Fin n,
        (localPoly (𝒟.chart x) (𝒟.chart (X i)) (β - 𝒟.betaHat p H x X Y)) ^ 2 *
          𝒟.eval H x (X i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg _) (hWeight j)).mp hZero i (Finset.mem_univ i)
    have hProdZero : ∀ i : Fin n,
        𝒟.eval H x (X i) *
          localPoly (𝒟.chart x) (𝒟.chart (X i)) (β - 𝒟.betaHat p H x X Y) = 0 := by
      intro i
      rcases mul_eq_zero.mp (hTermZero i) with hsq | hw
      · rw [sq_eq_zero_iff.mp hsq, mul_zero]
      · rw [hw, zero_mul]
    have hGramZero : (𝒟.localGram p H x X).mulVec (β - 𝒟.betaHat p H x X Y) = 0 := by
      ext α
      simp only [Matrix.mulVec, dotProduct, DecomposedKernel.localGram_apply, Pi.zero_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      have hInner : ∀ i : Fin n,
          (∑ γ : MultiIndex d p, 𝒟.eval H x (X i) *
            monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
            monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) γ *
            (β - 𝒟.betaHat p H x X Y) γ) =
          monomialBasis d p (𝒟.chart (X i) - 𝒟.chart x) α *
            (𝒟.eval H x (X i) *
              localPoly (𝒟.chart x) (𝒟.chart (X i)) (β - 𝒟.betaHat p H x X Y)) := by
        intro i
        simp only [localPoly, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      simp_rw [hInner, hProdZero, mul_zero, Finset.sum_const_zero]
    have hDiffZero : β - 𝒟.betaHat p H x X Y = 0 := by
      calc
        β - 𝒟.betaHat p H x X Y
          = (𝒟.localGram p H x X)⁻¹.mulVec
              ((𝒟.localGram p H x X).mulVec (β - 𝒟.betaHat p H x X Y)) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGram, Matrix.one_mulVec]
        _ = 0 := by rw [hGramZero, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hDiffZero

/-- Rescaling every context factor `K_j` by a positive constant `K̄_j > 0` rescales the GC-LPR
objective by `(∏_j K̄_j)⁻¹ > 0` and preserves its global minimizers (`\label{ass:context}`,
`gclpr.tex:359-361`). -/
theorem DecomposedKernel.loss_rescale_contextFactors
    {Kbar : Fin J → ℝ} (hPos : ∀ j, 0 < Kbar j) :
    let 𝒟' : DecomposedKernel 𝒳 d J 𝒞 Η :=
      { chart := 𝒟.chart
        baseKernel := 𝒟.baseKernel
        contextMap := 𝒟.contextMap
        contextFactor := fun j η c₁ c₂ ↦ 𝒟.contextFactor j η c₁ c₂ / Kbar j
        contextBandwidth := 𝒟.contextBandwidth }
    ∀ (p n : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ),
      (∀ β, 𝒟'.loss p H x X Y β = (∏ j : Fin J, Kbar j)⁻¹ * 𝒟.loss p H x X Y β) ∧
      (∀ β₀, (∀ β, 𝒟'.loss p H x X Y β₀ ≤ 𝒟'.loss p H x X Y β) ↔
        (∀ β, 𝒟.loss p H x X Y β₀ ≤ 𝒟.loss p H x X Y β)) := by
  intro 𝒟' p n H x X Y
  have hScale : ∀ β, 𝒟'.loss p H x X Y β = (∏ j : Fin J, Kbar j)⁻¹ * 𝒟.loss p H x X Y β := by
    intro β
    have hW : ∀ u, 𝒟'.contextWeight x u = (∏ j : Fin J, Kbar j)⁻¹ * 𝒟.contextWeight x u := by
      intro u
      simp only [DecomposedKernel.contextWeight_apply, 𝒟', div_eq_mul_inv, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]
      ring
    simp only [DecomposedKernel.loss_apply, DecomposedKernel.eval_apply, hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hInvPos : 0 < (∏ j : Fin J, Kbar j)⁻¹ :=
    inv_pos.mpr (Finset.prod_pos fun j _ ↦ hPos j)
  refine ⟨hScale, fun β₀ ↦ ?_⟩
  simp only [hScale]
  exact ⟨fun h β ↦ le_of_mul_le_mul_left (h β) hInvPos,
    fun h β ↦ mul_le_mul_of_nonneg_left (h β) hInvPos.le⟩

/-- Scaled local moment matrix
`S_n(x) = (n |det H|)⁻¹ ∑_{i=1}^n K_0(t_i) W(x, X_i) r_p(t_i) r_p(t_i)ᵀ`
with `t_i = H⁻¹ (Z_i - z)` (Appendix A.1, `gclpr.tex:846`). -/
noncomputable def DecomposedKernel.scaledMomentMatrix (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) :
    Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
  Matrix.of fun α γ ↦
    ((n : ℝ) * |H.det|)⁻¹ *
      ∑ i : Fin n,
        𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
          𝒟.contextWeight x (X i) *
          monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) α *
          monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) γ

@[simp]
lemma DecomposedKernel.scaledMomentMatrix_apply (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳)
    (α γ : MultiIndex d p) :
    𝒟.scaledMomentMatrix p H x X α γ =
      ((n : ℝ) * |H.det|)⁻¹ *
        ∑ i : Fin n,
          𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
            𝒟.contextWeight x (X i) *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) α *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) γ := by rfl

/-- Scaled projection vector `T_n(x; V) = (n |det H|)⁻¹ ∑_{i=1}^n K_0(t_i) W(x, X_i) r_p(t_i) V_i`
with `t_i = H⁻¹ (Z_i - z)` (Appendix A.1 & A.4, `gclpr.tex:846, 973`). -/
noncomputable def DecomposedKernel.scaledVec (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (V : Fin n → ℝ)
    (α : MultiIndex d p) : ℝ :=
  ((n : ℝ) * |H.det|)⁻¹ *
    ∑ i : Fin n,
      𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
        𝒟.contextWeight x (X i) *
        monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) α *
        V i

@[simp]
lemma DecomposedKernel.scaledVec_apply (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (V : Fin n → ℝ)
    (α : MultiIndex d p) :
    𝒟.scaledVec p H x X V α =
      ((n : ℝ) * |H.det|)⁻¹ *
        ∑ i : Fin n,
          𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) *
            𝒟.contextWeight x (X i) *
            monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart (X i) - 𝒟.chart x)) α *
            V i := by rfl

/-- Scaled-basis coefficient estimator `ϑ̂(x) = S_n(x)⁻¹ T_n(x)` (Appendix A.1, `gclpr.tex:842`). -/
noncomputable def DecomposedKernel.thetaHat (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    MultiIndex d p → ℝ :=
  (𝒟.scaledMomentMatrix p H x X)⁻¹.mulVec (𝒟.scaledVec p H x X Y)

lemma DecomposedKernel.thetaHat_def (p : ℕ) {n : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (x : 𝒳) (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    𝒟.thetaHat p H x X Y =
      (𝒟.scaledMomentMatrix p H x X)⁻¹.mulVec (𝒟.scaledVec p H x X Y) := by rfl

end EstimatorAPI

end Papers.arxiv_2604_25237

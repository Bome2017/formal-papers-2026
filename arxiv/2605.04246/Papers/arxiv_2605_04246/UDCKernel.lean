module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04246.Setup

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Affine-Gaussian Markov Kernels and Joint Gaussian Pushforwards

Formalizes affine-Gaussian Markov feedback kernels `x ↦ N(v + K (x - m), Q)` on Euclidean spaces,
their joint block-Gaussian composition-product laws with Gaussian and unbalanced Gaussian state
measures, their pushforwards through discrete-time linear control dynamics, and closed-form
quadratic control effort integrals under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04246.rowPair`,
  `Papers.arxiv_2605_04246.rowPair_toEuclideanLin_apply`,
  `Papers.arxiv_2605_04246.rowPair_mul_fromBlocks_mul_transpose`.
* `Papers.arxiv_2605_04246.affineGaussianKernel`,
  `Papers.arxiv_2605_04246.instIsMarkovKernelAffineGaussianKernel`,
  `Papers.arxiv_2605_04246.posSemidef_jointCov_affineGaussianKernel`,
  `Papers.arxiv_2605_04246.compProd_affineGaussianKernel`.
* `Papers.arxiv_2605_04246.map_snd_compProd_affineGaussianKernel`,
  `Papers.arxiv_2605_04246.map_stepMap_compProd_affineGaussianKernel`,
  `Papers.arxiv_2605_04246.integrable_norm_snd_sq_compProd_affineGaussianKernel`,
  `Papers.arxiv_2605_04246.integral_norm_snd_sq_compProd_affineGaussianKernel`.

## Source correspondence

* `\label{lemma:udc:moment-match}`, `\label{thm:udc_gaussian_restriction}` in
  `sections/4-Glob_Sol_UDC.tex` (`arXiv:2605.04246`): `affineGaussianKernel`,
  `compProd_affineGaussianKernel`, `map_stepMap_compProd_affineGaussianKernel`,
  `integral_norm_snd_sq_compProd_affineGaussianKernel`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

/-- Coordinate representation of `Matrix.toEuclideanLin` as `Matrix.mulVec` on `ofLp`. -/
theorem ofLp_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A.toEuclideanLin x).ofLp = A.mulVec x.ofLp := by
  classical
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin 2 2 A x

/-- Horizontal block concatenation `[A  B]` of two real matrices with common row index `m`. -/
def rowPair {m p q : Type*} (A : Matrix m p ℝ) (B : Matrix m q ℝ) : Matrix m (p ⊕ q) ℝ :=
  Matrix.of fun i ↦ Sum.elim (A i) (B i)

/-- Definitional unfolding of `rowPair`. -/
theorem rowPair_def {m p q : Type*} (A : Matrix m p ℝ) (B : Matrix m q ℝ) :
    rowPair A B = Matrix.of fun i ↦ Sum.elim (A i) (B i) := by rfl

/-- Entrywise evaluation of `rowPair`. -/
@[simp, grind =]
theorem rowPair_apply {m p q : Type*} (A : Matrix m p ℝ) (B : Matrix m q ℝ) (i : m) (j : p ⊕ q) :
    rowPair A B i j = Sum.elim (A i) (B i) j := by rfl

/-- Action of `(rowPair A B).toEuclideanLin` on `EuclideanSpace ℝ (p ⊕ q)` via `sumEquivProd`. -/
theorem rowPair_toEuclideanLin_apply {m p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix m p ℝ) (B : Matrix m q ℝ)
    (z : EuclideanSpace ℝ (p ⊕ q)) :
    (rowPair A B).toEuclideanLin z =
      A.toEuclideanLin (EuclideanSpace.sumEquivProd z).1 +
        B.toEuclideanLin (EuclideanSpace.sumEquivProd z).2 := by
  ext i
  change ((rowPair A B).toEuclideanLin z).ofLp i =
    (A.toEuclideanLin (EuclideanSpace.sumEquivProd z).1 +
      B.toEuclideanLin (EuclideanSpace.sumEquivProd z).2).ofLp i
  rw [ofLp_toEuclideanLin, WithLp.ofLp_add, Pi.add_apply, ofLp_toEuclideanLin,
    ofLp_toEuclideanLin]
  simp [rowPair, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, EuclideanSpace.sumEquivProd]

/-- Quadratic expansion of `rowPair A B * fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * (rowPair A B)ᵀ`. -/
theorem rowPair_mul_fromBlocks_mul_transpose {m p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (M₁₁ : Matrix p p ℝ) (M₁₂ : Matrix p q ℝ)
    (M₂₁ : Matrix q p ℝ) (M₂₂ : Matrix q q ℝ) :
    rowPair A B * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * (rowPair A B)ᵀ =
      A * M₁₁ * Aᵀ + B * M₂₁ * Aᵀ + A * M₁₂ * Bᵀ + B * M₂₂ * Bᵀ := by
  ext i j
  simp only [rowPair, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.add_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, add_mul,
    Finset.sum_add_distrib]
  ac_rfl

section AffineGaussianKernel

variable {d d' : ℕ}

/-- Affine-Gaussian Markov feedback kernel `x ↦ N(v + K (x - m), Q)`. -/
noncomputable def affineGaussianKernel (m : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d')) (K : Matrix (Fin d') (Fin d) ℝ)
    (Q : Matrix (Fin d') (Fin d') ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d')) where
  toFun x := multivariateGaussian (v + K.toEuclideanLin (x - m)) Q
  measurable' := measurable_multivariateGaussian.comp
    ((by fun_prop : Measurable fun x ↦ v + K.toEuclideanLin (x - m)).prodMk measurable_const)

/-- Evaluation of `affineGaussianKernel` at state `x`. -/
@[simp, grind =]
theorem affineGaussianKernel_apply (m : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d')) (K : Matrix (Fin d') (Fin d) ℝ)
    (Q : Matrix (Fin d') (Fin d') ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    affineGaussianKernel m v K Q x = multivariateGaussian (v + K.toEuclideanLin (x - m)) Q := by
  rfl

/-- Every `affineGaussianKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelAffineGaussianKernel (m : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d')) (K : Matrix (Fin d') (Fin d) ℝ)
    (Q : Matrix (Fin d') (Fin d') ℝ) :
    IsMarkovKernel (affineGaussianKernel m v K Q) :=
  ⟨fun x ↦ by rw [affineGaussianKernel_apply]; infer_instance⟩

private lemma prod_multivariateGaussian_eq_map_sumEquivProd (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    (multivariateGaussian m S).prod (multivariateGaussian 0 Q) =
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim m.ofLp 0))
        (Matrix.fromBlocks S 0 0 Q)).map EuclideanSpace.sumEquivProd := by
  set μ₀ : EuclideanSpace ℝ (Fin d ⊕ Fin d') := WithLp.toLp 2 (Sum.elim m.ofLp 0)
  set M₀ : Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') ℝ := Matrix.fromBlocks S 0 0 Q
  have hM₀ : M₀.PosSemidef := Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hS, hQ⟩
  have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff μ₀ hM₀).mpr
    (by ext; rfl)
  have hlaw₁ : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian m S) (multivariateGaussian μ₀ M₀) := ⟨by fun_prop, by
    have hfn : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d') ↦ (EuclideanSpace.sumEquivProd z).1) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inl k) := by funext z; ext k; rfl
    rw [hfn, TauCeti.Probability.map_comp_multivariateGaussian μ₀ hM₀ Sum.inl]; congr 1⟩
  have hlaw₂ : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian 0 Q) (multivariateGaussian μ₀ M₀) := ⟨by fun_prop, by
    have hfn : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d') ↦ (EuclideanSpace.sumEquivProd z).2) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k) := by funext z; ext k; rfl
    rw [hfn, TauCeti.Probability.map_comp_multivariateGaussian μ₀ hM₀ Sum.inr]; congr 1⟩
  have hprod := (hind.hasLaw_prod hlaw₁ hlaw₂).map_eq
  have heta : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d') ↦
      ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2)) =
      EuclideanSpace.sumEquivProd := funext fun _ ↦ Prod.mk.eta
  rw [heta] at hprod; exact hprod.symm

private lemma compProd_affineGaussianKernel_eq_map_prod (m : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d')) (K : Matrix (Fin d') (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q =
      ((multivariateGaussian m S).prod (multivariateGaussian 0 Q)).map
        (fun p ↦ (p.1, v + K.toEuclideanLin (p.1 - m) + p.2)) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  congr with x
  have hshift : affineGaussianKernel m v K Q x =
      (multivariateGaussian 0 Q).map (fun w ↦ v + K.toEuclideanLin (x - m) + w) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian 0 hQ 1
      (v + K.toEuclideanLin (x - m))
    have hfn : (fun w : EuclideanSpace ℝ (Fin d') ↦
        (1 : Matrix (Fin d') (Fin d') ℝ).toEuclideanLin w + (v + K.toEuclideanLin (x - m))) =
        fun w ↦ v + K.toEuclideanLin (x - m) + w := funext fun w ↦ by simp [add_comm]
    simpa only [affineGaussianKernel_apply, hfn, map_zero, zero_add, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one] using h.symm
  rw [hshift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl

/-- Joint positive-semidefiniteness of the state-control block covariance matrix induced by PSD
state covariance `S`, feedback gain `K`, and PSD innovation covariance `Q`. -/
theorem posSemidef_jointCov_affineGaussianKernel {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (K : Matrix (Fin d') (Fin d) ℝ)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + Q)).PosSemidef := by
  let L : Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') ℝ := Matrix.fromBlocks 1 0 K 1
  have hmul : L * Matrix.fromBlocks S 0 0 Q * Lᴴ =
      Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + Q) := by
    simp only [L, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]
  exact hmul ▸ (Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hS, hQ⟩).mul_mul_conjTranspose_same L

/-- **Joint law of a Gaussian state and an affine-Gaussian Markov kernel**: when `S` and `Q` are
positive semidefinite, `multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q` is the image
under `EuclideanSpace.sumEquivProd` of the block multivariate Gaussian with mean `(m, v)` and
covariance `fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + Q)`. -/
theorem compProd_affineGaussianKernel (m : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d')) (K : Matrix (Fin d') (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q =
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim m.ofLp v.ofLp))
        (Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + Q))).map
        EuclideanSpace.sumEquivProd := by
  let μ₀ : EuclideanSpace ℝ (Fin d ⊕ Fin d') := WithLp.toLp 2 (Sum.elim m.ofLp 0)
  let M₀ : Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') ℝ := Matrix.fromBlocks S 0 0 Q
  let L : Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') ℝ := Matrix.fromBlocks 1 0 K 1
  let b : EuclideanSpace ℝ (Fin d ⊕ Fin d') :=
    WithLp.toLp 2 (Sum.elim 0 (v - K.toEuclideanLin m).ofLp)
  have hM₀ : M₀.PosSemidef := Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hS, hQ⟩
  have hcomp : ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
        (p.1, v + K.toEuclideanLin (p.1 - m) + p.2)) ∘ EuclideanSpace.sumEquivProd) =
      (EuclideanSpace.sumEquivProd ∘ fun z ↦ L.toEuclideanLin z + b) := by
    funext z; refine Prod.ext ?_ ?_
    · ext i; change z.ofLp (Sum.inl i) = (L.toEuclideanLin z + b).ofLp (Sum.inl i)
      rw [WithLp.ofLp_add, ofLp_toEuclideanLin]; simp [L, b, Matrix.fromBlocks_mulVec]
    · ext j
      change (v + K.toEuclideanLin ((EuclideanSpace.sumEquivProd z).1 - m) +
          (EuclideanSpace.sumEquivProd z).2).ofLp j = (L.toEuclideanLin z + b).ofLp (Sum.inr j)
      rw [WithLp.ofLp_add, WithLp.ofLp_add, map_sub, WithLp.ofLp_sub, ofLp_toEuclideanLin,
        ofLp_toEuclideanLin, WithLp.ofLp_add, ofLp_toEuclideanLin]
      simp only [L, b, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Sum.elim_inr,
        WithLp.ofLp_sub, ofLp_toEuclideanLin, Pi.add_apply, Pi.sub_apply]
      change v.ofLp j + ((K.mulVec (z.ofLp ∘ Sum.inl)) j - (K.mulVec m.ofLp) j) +
        z.ofLp (Sum.inr j) =
        (K.mulVec (z.ofLp ∘ Sum.inl)) j + z.ofLp (Sum.inr j) + (v.ofLp j - (K.mulVec m.ofLp) j)
      ring
  have hmean : L.toEuclideanLin μ₀ + b = WithLp.toLp 2 (Sum.elim m.ofLp v.ofLp) := by
    ext x; rcases x with i | j
    · change (L.toEuclideanLin μ₀ + b).ofLp (Sum.inl i) = m.ofLp i
      rw [WithLp.ofLp_add, ofLp_toEuclideanLin]; simp [L, b, μ₀, Matrix.fromBlocks_mulVec]
    · change (L.toEuclideanLin μ₀ + b).ofLp (Sum.inr j) = v.ofLp j
      rw [WithLp.ofLp_add, ofLp_toEuclideanLin]
      simp only [L, b, μ₀, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Sum.elim_inr,
        WithLp.ofLp_sub, ofLp_toEuclideanLin, Pi.add_apply, Pi.sub_apply, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Pi.zero_apply]
      ring
  have hcov : L * M₀ * Lᵀ = Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + Q) := by
    simp [L, M₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  rw [compProd_affineGaussianKernel_eq_map_prod m v K hQ,
    prod_multivariateGaussian_eq_map_sumEquivProd m hS hQ,
    Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_affine_multivariateGaussian μ₀ hM₀ L b, hmean, hcov]

/-- Left scalar-multiplication linearity `(c • μ) ⊗ₘ κ = c • (μ ⊗ₘ κ)` for finite `c : ℝ≥0∞` on
s-finite measures and kernels. -/
theorem compProd_smul_left_ennreal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] :
    (c • μ) ⊗ₘ κ = c • (μ ⊗ₘ κ) := by
  have : SFinite (c • μ) := by
    lift c to ℝ≥0 using hc; rw [Measure.coe_nnreal_smul]; infer_instance
  ext s hs
  rw [Measure.compProd_apply hs, smul_apply, Measure.compProd_apply hs,
    lintegral_smul_measure, smul_eq_mul]

/-- Control-marginal distribution of `multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q`
for positive-semidefinite `S` and `Q`. -/
theorem map_snd_compProd_affineGaussianKernel (m : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d')) (K : Matrix (Fin d') (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    (multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q).map Prod.snd =
      multivariateGaussian v (K * S * Kᵀ + Q) := by
  have hj := posSemidef_jointCov_affineGaussianKernel hS K hQ
  rw [compProd_affineGaussianKernel m v K hS hQ, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfn : (Prod.snd ∘ (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin d ⊕ Fin d') →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d'))) =
      fun z ↦ WithLp.toLp 2 fun j ↦ z (Sum.inr j) := by funext z; ext j; rfl
  rw [hfn, TauCeti.Probability.map_comp_multivariateGaussian _ hj Sum.inr]; congr 1

/-- One-step pushforward of an unbalanced Gaussian state measure and an affine-Gaussian feedback
kernel through the linear control dynamics `sys.stepMap`. -/
theorem map_stepMap_compProd_affineGaussianKernel (sys : LinearControlSystem d d')
    (c : ℝ) (m : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d'))
    (K : Matrix (Fin d') (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    (unbalancedGaussian c m S ⊗ₘ affineGaussianKernel m v K Q).map sys.stepMap =
      unbalancedGaussian c (sys.A.toEuclideanLin m + sys.B.toEuclideanLin v)
        ((sys.A + sys.B * K) * S * (sys.A + sys.B * K)ᵀ + sys.B * Q * sys.Bᵀ) := by
  have hj := posSemidef_jointCov_affineGaussianKernel hS K hQ
  let F := rowPair sys.A sys.B
  have hstep : (sys.stepMap ∘ (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin d ⊕ Fin d') →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d'))) =
      fun z ↦ F.toEuclideanLin z + 0 := by
    funext z; simp only [F, Function.comp_apply, LinearControlSystem.stepMap_apply, add_zero,
      rowPair_toEuclideanLin_apply]
  have hmean : F.toEuclideanLin (WithLp.toLp 2 (Sum.elim m.ofLp v.ofLp)) + 0 =
      sys.A.toEuclideanLin m + sys.B.toEuclideanLin v := by
    rw [add_zero, rowPair_toEuclideanLin_apply]; congr 2
  have hcov : F * Matrix.fromBlocks S (S * Kᵀ) (K * S) (K * S * Kᵀ + Q) * Fᵀ =
      (sys.A + sys.B * K) * S * (sys.A + sys.B * K)ᵀ + sys.B * Q * sys.Bᵀ := by
    rw [rowPair_mul_fromBlocks_mul_transpose]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]; abel
  rw [unbalancedGaussian_def, unbalancedGaussian_def,
    compProd_smul_left_ennreal _ ENNReal.ofReal_ne_top, Measure.map_smul,
    compProd_affineGaussianKernel m v K hS hQ,
    Measure.map_map sys.measurable_stepMap (by fun_prop), hstep,
    TauCeti.Probability.map_affine_multivariateGaussian _ hj F 0, hmean, hcov]
  exact sys.measurable_stepMap.aemeasurable

/-- Square-integrability of the control input under `unbalancedGaussian c m S ⊗ₘ
affineGaussianKernel m v K Q` when `S` and `Q` are positive semidefinite. -/
theorem integrable_norm_snd_sq_compProd_affineGaussianKernel (c : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d'))
    (K : Matrix (Fin d') (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦ ‖p.2‖ ^ 2)
      (unbalancedGaussian c m S ⊗ₘ affineGaussianKernel m v K Q) := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d') ↦ ‖u‖ ^ 2)
      ((multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q).map Prod.snd) := by
    rw [map_snd_compProd_affineGaussianKernel m v K hS hQ]
    exact (hasFiniteSecondMoment_multivariateGaussian v (K * S * Kᵀ + Q)).integrable_norm_sq
  rw [unbalancedGaussian_def, compProd_smul_left_ennreal _ ENNReal.ofReal_ne_top]
  exact ((integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp hint).smul_measure
    ENNReal.ofReal_ne_top

/-- Closed-form quadratic control effort `c * (‖v‖ ^ 2 + tr(K * S * Kᵀ) + tr Q)` under an
unbalanced Gaussian state measure and affine-Gaussian feedback kernel (`0 ≤ c`). -/
theorem integral_norm_snd_sq_compProd_affineGaussianKernel {c : ℝ} (hc : 0 ≤ c)
    (m : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d'))
    (K : Matrix (Fin d') (Fin d) ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    ∫ p, ‖p.2‖ ^ 2 ∂(unbalancedGaussian c m S ⊗ₘ affineGaussianKernel m v K Q) =
      c * (‖v‖ ^ 2 + (K * S * Kᵀ).trace + Q.trace) := by
  have hKSK : (K * S * Kᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same K
  have hprob : ∫ p, ‖p.2‖ ^ 2 ∂(multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q) =
      ‖v‖ ^ 2 + (K * S * Kᵀ).trace + Q.trace := by
    have hmap : ∫ p, ‖p.2‖ ^ 2 ∂(multivariateGaussian m S ⊗ₘ affineGaussianKernel m v K Q) =
        ∫ u, ‖u - 0‖ ^ 2 ∂multivariateGaussian v (K * S * Kᵀ + Q) := by
      rw [← map_snd_compProd_affineGaussianKernel m v K hS hQ,
        integral_map measurable_snd.aemeasurable (by fun_prop)]; simp only [sub_zero]
    rw [hmap, TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      _ IsGaussian.memLp_two_id 0, integral_id_multivariateGaussian, sub_zero,
      TauCeti.Probability.covMatrix_multivariateGaussian v (hKSK.add hQ), Matrix.trace_add,
      add_assoc]
  rw [unbalancedGaussian_def, compProd_smul_left_ennreal _ ENNReal.ofReal_ne_top,
    integral_smul_measure, hprob, ENNReal.toReal_ofReal hc, smul_eq_mul]

end AffineGaussianKernel

end Papers.arxiv_2605_04246

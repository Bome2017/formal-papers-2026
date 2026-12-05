module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Generation of
   Custom Solvers in Rust for Convex Optimization", arXiv:2609.13875v1,
   https://arxiv.org/abs/2609.13875v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ExponentialCone
public import Papers.arxiv_2609_13875.ParameterizedConvex

/-!
# Machine Learning Benchmark Families: Lasso, Soft-Margin SVM, and Logistic Regression

This module formalizes the three parameterized convex machine learning benchmark problem families
from §5.3 (`\label{sec:eg_ml}`) of `arXiv:2609.13875v1` under standard Lean axioms, proving
objective convexity, global attainment (and single-class unpenalized non-attainment sharpness),
positive semidefinite canonical quadratic forms, and exact Clarabel quadratic-cone reductions and
affine-solve-affine canonicalizers:

1. **Lasso regression**: `Optimization.lassoObj`, `Optimization.convexOn_lassoObj`, attainment
   `Optimization.exists_isMinOn_lasso` (`0 < lam`), jointly affine `Optimization.lassoCanonicalizer`
   over `{0}^m × ℝ₊^n × ℝ₊^n`, and unique `Fin 2` soft-thresholding witness.
2. **Soft-margin support vector machine**: `Optimization.svmIsBinaryLabel`, `Optimization.svmObj`,
   `Optimization.convexOn_svmObj`, attainment `Optimization.exists_isMinOn_svm`, exact conic
   reduction `Optimization.svmReduction`, fixed-label and signed-design canonicalizers, and unique
   `Fin 2` maximum-margin witness.
3. **Logistic regression via the exponential cone**: `Optimization.logregObj`,
   `Optimization.convexOn_logregObj`, `Optimization.logregExpProductCone`, exact Clarabel reduction
   `Optimization.logregExpReduction`, fixed-label and signed-design canonicalizers, unique `Fin 2`
   optimum of value `Real.log 2`, and single-class unpenalized non-attainment witness.

## Main declarations

- **Lasso**: `Optimization.lassoCone`, `Optimization.lassoObj`, `Optimization.convexOn_lassoObj`,
  `Optimization.exists_isMinOn_lasso`, `Optimization.lassoCanonicalizer`,
  `Optimization.posSemidef_lassoCanonicalizer_P`, `Optimization.isExactAt_lassoCanonicalizer`,
  `Optimization.exists_isOptimal_lassoCanonicalizer`,
  `Optimization.isMinOn_lassoObj_softThreshold_fin2`,
  `Optimization.eq_of_isMinOn_lassoObj_softThreshold_fin2`,
  `Optimization.isOptimal_lassoCanonicalizer_softThreshold_fin2`.
- **SVM**: `Optimization.svmIsBinaryLabel`, `Optimization.svmSignedDesign`, `Optimization.svmCone`,
  `Optimization.svmObj`, `Optimization.convexOn_svmObj`, `Optimization.exists_isMinOn_svm`,
  `Optimization.svmSignedDesignCanonicalizer`, `Optimization.svmFixedLabelCanonicalizer`,
  `Optimization.svmReduction`, `Optimization.posSemidef_svmReduction_P`,
  `Optimization.isExact_svmReduction`, `Optimization.isExactFamily_svmFixedLabelCanonicalizer`,
  `Optimization.isExactAt_svmSignedDesignCanonicalizer`, `Optimization.svmTwoPointDesign`,
  `Optimization.svmTwoPointLabels`, `Optimization.isMinOn_svmObj_twoPoint`,
  `Optimization.eq_of_isMinOn_svmObj_twoPoint`, `Optimization.isOptimal_svmReduction_twoPoint`.
- **Logistic regression**: `Optimization.logregExpProductCone`, `Optimization.logregCone`,
  `Optimization.logregObj`, `Optimization.convexOn_logregObj`,
  `Optimization.logregSignedDesignCanonicalizer`, `Optimization.logregFixedLabelCanonicalizer`,
  `Optimization.logregExpReduction`, `Optimization.posSemidef_logregExpReduction_P`,
  `Optimization.isExact_logregExpReduction`,
  `Optimization.isExactFamily_logregFixedLabelCanonicalizer`,
  `Optimization.isExactAt_logregSignedDesignCanonicalizer`,
  `Optimization.isMinOn_logregObj_twoSample`, `Optimization.eq_zero_of_isMinOn_logregObj_twoSample`,
  `Optimization.isOptimal_logregExpReduction_twoSample`,
  `Optimization.logreg_singleClass_unpenalized_sInf_eq_zero`,
  `Optimization.logreg_singleClass_unpenalized_not_exists_isMinOn`.

## Source correspondence

Formalizes §5.3 (`\label{sec:eg_ml}`) alongside `\label{sec:bench_prob}` and `\label{prob:cone_qp}`
of Hao Zhu and Joschka Boedecker, *Generation of Custom Solvers in Rust for Convex Optimization*,
`article.tex` (`arXiv:2609.13875v1`):
- `\label{sec:eg_ml}`, `\label{sec:bench_prob}`, `\label{prob:cone_qp}`: `Optimization.lassoObj`,
  `Optimization.lassoCanonicalizer`, `Optimization.svmObj`, `Optimization.svmReduction`,
  `Optimization.logregObj`, `Optimization.logregExpProductCone`, `Optimization.logregExpReduction`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_13875

namespace Optimization

section PrivateHelpers

private noncomputable def diagMat {ι : Type*} (d : ι → ℝ) : Matrix ι ι ℝ :=
  let _ := Classical.decEq ι; Matrix.diagonal d

private lemma diagMat_mulVec {ι : Type*} [Fintype ι] (d v : ι → ℝ) (i : ι) :
    (diagMat d *ᵥ v) i = d i * v i := by
  classical
  rw [show diagMat d = Matrix.diagonal d by ext r c; simp [diagMat, Matrix.diagonal_apply],
    Matrix.mulVec_diagonal]

private lemma dotProduct_diagMat_mulVec {ι : Type*} [Fintype ι] (d v : ι → ℝ) :
    dotProduct v (diagMat d *ᵥ v) = ∑ i : ι, d i * v i ^ 2 := by
  simp only [dotProduct, diagMat_mulVec]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma smul_diagMat {ι : Type*} (r : ℝ) (d : ι → ℝ) :
    r • diagMat d = diagMat (fun i ↦ r * d i) := by
  ext i j; simp [diagMat, Matrix.diagonal_apply, mul_ite]

private lemma posSemidef_diagMat {ι : Type*} [Finite ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagMat d).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp [diagMat]; simp [diagMat, hij, hij.symm]]
  · simp only [star_trivial, dotProduct_diagMat_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg (v i))

private def affineOfLinearAddConst {Ω W : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    [AddCommGroup W] [Module ℝ W] (L : Ω →ₗ[ℝ] W) (c : W) : Ω →ᵃ[ℝ] W where
  toFun ω := L ω + c
  linear := L
  map_vadd' p v := by change L (v + p) + c = L v + (L p + c); rw [map_add, add_assoc]

@[simp] private lemma affineOfLinearAddConst_apply {Ω W : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    [AddCommGroup W] [Module ℝ W] (L : Ω →ₗ[ℝ] W) (c : W) (ω : Ω) :
    affineOfLinearAddConst L c ω = L ω + c := rfl

section CLMCombinators
variable {Ω E S F₁ F₂ : Type*} [AddCommGroup Ω] [Module ℝ Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

private noncomputable def mkCLM [FiniteDimensional ℝ E] (f : E → S)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) : E →L[ℝ] S :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := hadd, map_smul' := hsmul }
@[simp] private lemma mkCLM_apply [FiniteDimensional ℝ E] (f : E → S)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) (x : E) :
    mkCLM f hadd hsmul x = f x := rfl

private noncomputable def pairLpCLM (f : E →L[ℝ] F₁) (g : E →L[ℝ] F₂) :
    E →L[ℝ] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap.comp (f.prod g)
@[simp] private lemma pairLpCLM_fst (f : E →L[ℝ] F₁) (g : E →L[ℝ] F₂) (x : E) :
    (pairLpCLM f g x).fst = f x := rfl
@[simp] private lemma pairLpCLM_snd (f : E →L[ℝ] F₁) (g : E →L[ℝ] F₂) (x : E) :
    (pairLpCLM f g x).snd = g x := rfl

private noncomputable def pairLinearCLM (f : Ω →ₗ[ℝ] (E →L[ℝ] F₁)) (g : Ω →ₗ[ℝ] (E →L[ℝ] F₂)) :
    Ω →ₗ[ℝ] (E →L[ℝ] WithLp 2 (F₁ × F₂)) where
  toFun ω := pairLpCLM (f ω) (g ω)
  map_add' _ _ := by ext x; apply (WithLp.equiv 2 _).injective; exact Prod.ext (by simp) (by simp)
  map_smul' _ _ := by ext x; apply (WithLp.equiv 2 _).injective; exact Prod.ext (by simp) (by simp)
@[simp] private lemma pairLinearCLM_apply (f : Ω →ₗ[ℝ] (E →L[ℝ] F₁)) (g : Ω →ₗ[ℝ] (E →L[ℝ] F₂))
    (ω : Ω) : pairLinearCLM f g ω = pairLpCLM (f ω) (g ω) := rfl
end CLMCombinators

section EuclideanCombinators
variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

private noncomputable def rowDotLinearCLM (proj : n → d) (scale : m → ℝ) :
    Matrix m n ℝ →ₗ[ℝ] (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ m) where
  toFun X := mkCLM
    (fun xt ↦ WithLp.toLp 2 (fun i ↦ scale i * dotProduct (X i) (fun j ↦ xt.ofLp (proj j))))
    (fun x₁ x₂ ↦ by
      ext i; simp only [WithLp.ofLp_add, Pi.add_apply]
      have hd := dotProduct_add (X i) (fun j ↦ x₁.ofLp (proj j)) (fun j ↦ x₂.ofLp (proj j))
      change _ = scale i * _ + scale i * _; rw [← mul_add, ← hd]; rfl)
    (fun r x ↦ by
      ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hd : dotProduct (X i) (fun j ↦ r * x.ofLp (proj j)) =
          r * dotProduct (X i) (fun j ↦ x.ofLp (proj j)) := by
        change dotProduct (X i) (r • fun j ↦ x.ofLp (proj j)) = _
        rw [dotProduct_smul, smul_eq_mul]
      rw [hd]; ring)
  map_add' X₁ X₂ := by
    ext xt i; simp only [mkCLM_apply, add_apply, WithLp.ofLp_add, Pi.add_apply]
    have hd := add_dotProduct (X₁ i) (X₂ i) (fun j ↦ xt.ofLp (proj j))
    change scale i * dotProduct (X₁ i + X₂ i) _ = _; rw [hd]; ring
  map_smul' r X := by
    ext xt i; simp only [mkCLM_apply, RingHom.id_apply, smul_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    have hd : dotProduct ((r • X) i) (fun j ↦ xt.ofLp (proj j)) =
        r * dotProduct (X i) (fun j ↦ xt.ofLp (proj j)) := by
      change dotProduct (r • X i) _ = _; rw [smul_dotProduct, smul_eq_mul]
    rw [hd]; ring
@[simp] private lemma rowDotLinearCLM_apply (proj : n → d) (scale : m → ℝ) (X : Matrix m n ℝ)
    (xt : EuclideanSpace ℝ d) (i : m) :
    (rowDotLinearCLM proj scale X xt).ofLp i =
      scale i * dotProduct (X i) (fun j ↦ xt.ofLp (proj j)) := rfl

private noncomputable def coordSmulLinearCLM (idx : d) (sign : ℝ) :
    EuclideanSpace ℝ m →ₗ[ℝ] (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ m) where
  toFun y := mkCLM (fun xt ↦ WithLp.toLp 2 (fun i ↦ sign * y.ofLp i * xt.ofLp idx))
    (fun _ _ ↦ by ext i; simp; ring) (fun _ _ ↦ by ext i; simp; ring)
  map_add' _ _ := by
    ext xt i; simp only [mkCLM_apply, add_apply, WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    ext xt i; simp only [mkCLM_apply, RingHom.id_apply, smul_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]; ring
@[simp] private lemma coordSmulLinearCLM_apply (idx : d) (sign : ℝ) (y : EuclideanSpace ℝ m)
    (xt : EuclideanSpace ℝ d) (i : m) :
    (coordSmulLinearCLM idx sign y xt).ofLp i = sign * y.ofLp i * xt.ofLp idx := rfl

private noncomputable def expFstPiCLM :
    EuclideanSpace ℝ m →L[ℝ] PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) :=
  mkCLM (fun v ↦ WithLp.toLp 2 (fun i ↦ ProperCone.expTriple (v.ofLp i) 0 0))
    (fun _ _ ↦ by ext i k; fin_cases k <;> simp) (fun _ _ ↦ by ext i k; fin_cases k <;> simp)
@[simp] private lemma expFstPiCLM_apply (v : EuclideanSpace ℝ m) (i : m) :
    (expFstPiCLM v).ofLp i = ProperCone.expTriple (v.ofLp i) 0 0 := rfl

private noncomputable def expPairPiCLM (idx0 idx2 : m → d) :
    EuclideanSpace ℝ d →L[ℝ] PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) :=
  mkCLM (fun xt ↦ WithLp.toLp 2 (fun i ↦
      ProperCone.expTriple (xt.ofLp (idx0 i)) 0 (-xt.ofLp (idx2 i))))
    (fun _ _ ↦ by
      apply PiLp.ext; intro i
      simp only [WithLp.ofLp_add, Pi.add_apply, ProperCone.expTriple_add]; congr 1 <;> ring)
    (fun _ _ ↦ by
      apply PiLp.ext; intro i
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ProperCone.expTriple_smul]
      congr 1 <;> ring)
@[simp] private lemma expPairPiCLM_apply (idx0 idx2 : m → d) (xt : EuclideanSpace ℝ d) (i : m) :
    (expPairPiCLM idx0 idx2 xt).ofLp i =
      ProperCone.expTriple (xt.ofLp (idx0 i)) 0 (-xt.ofLp (idx2 i)) := rfl
end EuclideanCombinators

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

private lemma half_norm_smul_add_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (1 / 2 : ℝ) * ‖a • u + b • v‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 = a * b * (‖u‖ - ‖v‖) ^ 2 := by
    calc
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2
        = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 := by
            rw [hab]; ring
      _ = a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u‖ - ‖v‖))]

private lemma euclidean_norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ j : ι, x.ofLp j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma dotProduct_eq_inner_euclidean {n : Type*} [Fintype n]
    (r : n → ℝ) (w : EuclideanSpace ℝ n) :
    dotProduct r w.ofLp = inner ℝ (WithLp.toLp 2 r) w := by
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma continuous_dotProduct_fst {n : Type*} [Fintype n] (r : n → ℝ) :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ n × ℝ) ↦ dotProduct r z.fst.ofLp + z.snd) := by
  rw [show (fun z : WithLp 2 (EuclideanSpace ℝ n × ℝ) ↦ dotProduct r z.fst.ofLp + z.snd) =
    fun z ↦ inner ℝ (WithLp.toLp 2 r) z.fst + z.snd by ext z; rw [dotProduct_eq_inner_euclidean]]
  exact (continuous_const.inner (WithLp.fstL 2 ℝ (EuclideanSpace ℝ n) ℝ).continuous).add
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ n) ℝ).continuous

private lemma margin_affine_comb {n : Type*} [Fintype n] (r : n → ℝ)
    (z₁ z₂ : WithLp 2 (EuclideanSpace ℝ n × ℝ)) (a b : ℝ) :
    dotProduct r (a • z₁ + b • z₂).fst.ofLp + (a • z₁ + b • z₂).snd =
      a * (dotProduct r z₁.fst.ofLp + z₁.snd) + b * (dotProduct r z₂.fst.ofLp + z₂.snd) := by
  have hfst : (a • z₁ + b • z₂).fst.ofLp = a • z₁.fst.ofLp + b • z₂.fst.ofLp := rfl
  have hsnd : (a • z₁ + b • z₂).snd = a * z₁.snd + b * z₂.snd := rfl
  rw [hfst, hsnd, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

end PrivateHelpers

/-! ### 1. Benchmark 7: Lasso regression -/

section LassoRegression

/-- Product proper cone `{0}^m × ℝ₊^n × ℝ₊^n` for Clarabel canonicalization of Lasso regression. -/
noncomputable def lassoCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ
      (WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ n))) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ m)).prodLp
    ((ProperCone.nonnegOrthant n).prodLp (ProperCone.nonnegOrthant n))
lemma lassoCone_def (m n : Type*) [Fintype m] [Fintype n] :
    lassoCone m n = (⊥ : ProperCone ℝ (EuclideanSpace ℝ m)).prodLp
      ((ProperCone.nonnegOrthant n).prodLp (ProperCone.nonnegOrthant n)) := by rfl
@[simp, grind =] lemma mem_lassoCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {s : WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ n))} :
    s ∈ lassoCone m n ↔
      s.fst = 0 ∧ (∀ j : n, 0 ≤ s.snd.fst.ofLp j) ∧ (∀ j : n, 0 ≤ s.snd.snd.ofLp j) := by
  rw [lassoCone_def, ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff,
    ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]; rfl

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Lasso regression objective `(1 / 2) * ‖A x - b‖₂² + lam * ∑ j, |x_j|` on `ℝⁿ`. -/
noncomputable def lassoObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + lam * ∑ j : n, |x j|
lemma lassoObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ n) : lassoObj A b lam x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + lam * ∑ j : n, |x j| := by rfl
@[simp, grind =] lemma lassoObj_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) :
    lassoObj A b lam 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by simp [lassoObj_def]

/-- Nonnegativity of `Optimization.lassoObj A b lam x` when `0 ≤ lam`. -/
theorem lassoObj_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ n) : 0 ≤ lassoObj A b lam x := by
  rw [lassoObj_def]
  exact add_nonneg (by positivity) (mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)))

/-- Continuity of `Optimization.lassoObj A b lam` on `EuclideanSpace ℝ n`. -/
theorem continuous_lassoObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) :
    Continuous (lassoObj A b lam) := by
  let L := mkCLM (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp))
    (fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]) (fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul])
  rw [show lassoObj A b lam = fun x ↦ (1 / 2 : ℝ) * ‖L x - b‖ ^ 2 + lam * ∑ j : n, |x.ofLp j| by
    ext x; rfl]
  exact (continuous_const.mul (((L.continuous.sub continuous_const).norm).pow 2)).add
    (continuous_const.mul (continuous_sum_univ fun j ↦
      continuous_abs.comp (PiLp.continuous_apply 2 _ j)))

/-- Convexity of `Optimization.lassoObj A b lam` on `EuclideanSpace ℝ n` when `0 ≤ lam`. -/
theorem convexOn_lassoObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lassoObj A b lam) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [lassoObj_def, smul_eq_mul]
  have hres : WithLp.toLp 2 (A *ᵥ (a • x + c • y).ofLp) - b =
      a • (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) + c • (WithLp.toLp 2 (A *ᵥ y.ofLp) - b) := by
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc
      a * (A *ᵥ x.ofLp) i + c * (A *ᵥ y.ofLp) i - b.ofLp i
        = a * (A *ᵥ x.ofLp) i + c * (A *ᵥ y.ofLp) i - (a + c) * b.ofLp i := by rw [hac, one_mul]
      _ = a * ((A *ᵥ x.ofLp) i - b.ofLp i) + c * ((A *ᵥ y.ofLp) i - b.ofLp i) := by ring
  have hquad : (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (a • x + c • y).ofLp) - b‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2) +
        c * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ y.ofLp) - b‖ ^ 2) := by
    rw [hres]; exact half_norm_smul_add_sq_le _ _ ha hc hac
  have hl1 : ∑ j : n, |(a • x + c • y) j| ≤ a * ∑ j : n, |x j| + c * ∑ j : n, |y j| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change |a * x j + c * y j| ≤ a * |x j| + c * |y j|
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])
  linarith [mul_le_mul_of_nonneg_left hl1 hlam]

private lemma norm_le_l1_sum (x : EuclideanSpace ℝ n) : ‖x‖ ≤ ∑ j : n, |x j| := by
  rw [← sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)),
    euclidean_norm_sq_eq_sum, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show x.ofLp i ^ 2 = |x i| * |x i| by rw [← sq, sq_abs]]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    (Finset.mem_univ i)

/-- Unconditional global attainment for Lasso regression when `0 < lam`. -/
theorem exists_isMinOn_lasso (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 < lam) : ∃ x : EuclideanSpace ℝ n, IsMinOn (lassoObj A b lam) Set.univ x := by
  let R : ℝ := lassoObj A b lam 0 / lam
  have h0B : (0 : EuclideanSpace ℝ n) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self (div_nonneg (lassoObj_nonneg A b hlam.le 0) hlam.le)
  obtain ⟨xOpt, _, hxOpt_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ n) R).exists_isMinOn ⟨0, h0B⟩
      (continuous_lassoObj A b lam).continuousOn
  refine ⟨xOpt, fun y _ ↦ ?_⟩
  change lassoObj A b lam xOpt ≤ lassoObj A b lam y
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) R
  · exact hxOpt_min hy
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h0_le : lassoObj A b lam xOpt ≤ lassoObj A b lam 0 := hxOpt_min h0B
    have hcoerc : lam * ‖y‖ ≤ lassoObj A b lam y :=
      (mul_le_mul_of_nonneg_left (norm_le_l1_sum y) hlam.le).trans
        (by rw [lassoObj_def]; linarith [show 0 ≤ (1 / 2 : ℝ) *
          ‖WithLp.toLp 2 (A *ᵥ y.ofLp) - b‖ ^ 2 by positivity])
    have hgt : lassoObj A b lam 0 < lam * ‖y‖ := by
      rw [← mul_div_cancel₀ (lassoObj A b lam 0) hlam.ne']; exact mul_lt_mul_of_pos_left hy hlam
    linarith

/-- Parameterized Clarabel `AffineCanonicalizer` for Lasso regression, jointly affine in
`(A, b, lam) : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ` over `EuclideanSpace ℝ ((n ⊕ m) ⊕ n)`. -/
noncomputable def lassoCanonicalizer :
    AffineCanonicalizer (Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) (EuclideanSpace ℝ n) ((n ⊕ m) ⊕ n)
      (WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ n))) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _
      (diagMat (Sum.elim (Sum.elim (fun _ : n ↦ 0) (fun _ : m ↦ 1)) (fun _ : n ↦ 0))))
    (LinearMap.toAffineMap
      { toFun := fun ω ↦ WithLp.toLp 2
          (Sum.elim (Sum.elim (fun _ : n ↦ 0) (fun _ : m ↦ 0)) (fun _ : n ↦ ω.2.2))
        map_add' := fun _ _ ↦ by ext (⟨j | i⟩ | j) <;> simp
        map_smul' := fun _ _ ↦ by ext (⟨j | i⟩ | j) <;> simp })
    (affineOfLinearAddConst
      (pairLinearCLM
        ((rowDotLinearCLM (fun j : n ↦ Sum.inl (Sum.inl j)) (fun _ : m ↦ 1)).comp
          (LinearMap.fst ℝ (Matrix m n ℝ) (EuclideanSpace ℝ m × ℝ))) 0)
      (pairLpCLM
        (mkCLM (fun xt ↦ WithLp.toLp 2 (fun i ↦ -xt.ofLp (Sum.inl (Sum.inr i))))
          (fun _ _ ↦ by ext i; simp; ring) (fun _ _ ↦ by ext i; simp))
        (pairLpCLM
          (mkCLM (fun xt ↦ WithLp.toLp 2 (fun j ↦ xt.ofLp (Sum.inl (Sum.inl j)) -
              xt.ofLp (Sum.inr j)))
            (fun _ _ ↦ by ext j; simp; ring) (fun _ _ ↦ by ext j; simp; ring))
          (mkCLM (fun xt ↦ WithLp.toLp 2 (fun j ↦ -xt.ofLp (Sum.inl (Sum.inl j)) -
              xt.ofLp (Sum.inr j)))
            (fun _ _ ↦ by ext j; simp; ring) (fun _ _ ↦ by ext j; simp; ring)))))
    (LinearMap.toAffineMap
      { toFun := fun ω ↦ WithLp.toLp 2 (ω.2.1, 0)
        map_add' := fun _ _ ↦ by apply (WithLp.equiv 2 _).injective; simp
        map_smul' := fun _ _ ↦ by apply (WithLp.equiv 2 _).injective; simp })
  extract := LinearMap.toAffineMap
    { toFun := fun xt ↦ WithLp.toLp 2 (fun j ↦ xt.ofLp (Sum.inl (Sum.inl j)))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  lift ω x := WithLp.toLp 2
    (Sum.elim (Sum.elim x.ofLp (WithLp.toLp 2 (ω.1 *ᵥ x.ofLp) - ω.2.1).ofLp) (fun j ↦ |x j|))

/-- Positive semidefiniteness of `(lassoCanonicalizer.paramMap ω).P` for all `ω`. -/
theorem posSemidef_lassoCanonicalizer_P (ω : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ) :
    ((lassoCanonicalizer (m := m) (n := n)).paramMap ω).P.PosSemidef := by
  dsimp only [lassoCanonicalizer]; rw [QuadraticConeProgram.mkAffineMap_P]
  refine posSemidef_diagMat fun idx ↦ ?_; rcases idx with (j | i) | j <;> simp

private lemma evalObj_lassoCanonicalizer (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (xt : EuclideanSpace ℝ ((n ⊕ m) ⊕ n)) :
    (lassoCanonicalizer.paramMap (A, b, lam)).evalObj xt =
      (1 / 2 : ℝ) * (∑ i : m, xt.ofLp (Sum.inl (Sum.inr i)) ^ 2) +
        lam * ∑ j : n, xt.ofLp (Sum.inr j) := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct]; dsimp only [lassoCanonicalizer]
  rw [QuadraticConeProgram.mkAffineMap_P, QuadraticConeProgram.mkAffineMap_q]
  simp only [AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct, diagMat_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    mul_zero, Finset.sum_const_zero, zero_add, add_zero, one_mul, ← sq, Finset.mul_sum]

private lemma lassoCanonicalizer_slack (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (xt : EuclideanSpace ℝ ((n ⊕ m) ⊕ n)) :
    (∀ i : m, ((lassoCanonicalizer.paramMap (A, b, lam)).b -
        (lassoCanonicalizer.paramMap (A, b, lam)).A xt).fst.ofLp i =
        b.ofLp i - ((A *ᵥ fun j ↦ xt.ofLp (Sum.inl (Sum.inl j))) i -
          xt.ofLp (Sum.inl (Sum.inr i)))) ∧
      (∀ j : n, ((lassoCanonicalizer.paramMap (A, b, lam)).b -
        (lassoCanonicalizer.paramMap (A, b, lam)).A xt).snd.fst.ofLp j =
        xt.ofLp (Sum.inr j) - xt.ofLp (Sum.inl (Sum.inl j))) ∧
      (∀ j : n, ((lassoCanonicalizer.paramMap (A, b, lam)).b -
        (lassoCanonicalizer.paramMap (A, b, lam)).A xt).snd.snd.ofLp j =
        xt.ofLp (Sum.inr j) + xt.ofLp (Sum.inl (Sum.inl j))) := by
  refine ⟨fun i ↦ ?_, fun j ↦ by simp [lassoCanonicalizer], fun j ↦ by simp [lassoCanonicalizer]⟩
  have h : ((lassoCanonicalizer.paramMap (A, b, lam)).b -
      (lassoCanonicalizer.paramMap (A, b, lam)).A xt).fst.ofLp i =
      b.ofLp i - (dotProduct (A i) (fun j ↦ xt.ofLp (Sum.inl (Sum.inl j))) +
        -xt.ofLp (Sum.inl (Sum.inr i))) := by simp [lassoCanonicalizer]
  rw [h]; simp only [Matrix.mulVec]; ring

/-- Exactness of `Optimization.lassoCanonicalizer` at `(A, b, lam)` for all `A`, `b`, and
`0 ≤ lam`. -/
theorem isExactAt_lassoCanonicalizer (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    lassoCanonicalizer.IsExactAt (lassoCone m n) Set.univ (lassoObj A b lam) (A, b, lam) := by
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ⟨trivial, ?_⟩, fun x _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      mem_lassoCone_iff] at hxt
    obtain ⟨heq, hpos, hneg⟩ := hxt
    obtain ⟨hs1, hs2, hs3⟩ := lassoCanonicalizer_slack A b lam xt
    rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
      evalObj_lassoCanonicalizer, lassoObj_def, euclidean_norm_sq_eq_sum]
    have hres : ∀ i : m, ((A *ᵥ fun j ↦ xt.ofLp (Sum.inl (Sum.inl j))) i - b.ofLp i) =
        xt.ofLp (Sum.inl (Sum.inr i)) := fun i ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) heq
      rw [hs1 i] at hi; change _ = 0 at hi; linarith
    have hsum_res :
        ∑ i : m, (WithLp.toLp 2 (A *ᵥ (lassoCanonicalizer.extract xt).ofLp) - b).ofLp i ^ 2 =
          ∑ i : m, xt.ofLp (Sum.inl (Sum.inr i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ((A *ᵥ fun j ↦ xt.ofLp (Sum.inl (Sum.inl j))) i - b.ofLp i) ^ 2 = _; rw [hres i]
    have habs : ∀ j : n, |(lassoCanonicalizer.extract xt) j| ≤ xt.ofLp (Sum.inr j) := fun j ↦ by
      have hp := hpos j; have hn := hneg j; rw [hs2 j] at hp; rw [hs3 j] at hn
      change |xt.ofLp (Sum.inl (Sum.inl j))| ≤ _; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hsum_res]
    linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ habs j)
      hlam]
  · obtain ⟨hs1, hs2, hs3⟩ := lassoCanonicalizer_slack A b lam
      (lassoCanonicalizer.lift (A, b, lam) x)
    rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
      QuadraticConeProgram.mem_feasibleSet_iff, mem_lassoCone_iff]
    refine ⟨by ext i; rw [hs1 i]; dsimp [lassoCanonicalizer]; ring,
      fun j ↦ by rw [hs2 j]; dsimp [lassoCanonicalizer]; linarith [le_abs_self (x j)],
      fun j ↦ by rw [hs3 j]; dsimp [lassoCanonicalizer]; linarith [neg_abs_le (x j)]⟩
  · ext j; simp [lassoCanonicalizer]
  · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
      evalObj_lassoCanonicalizer, lassoObj_def, euclidean_norm_sq_eq_sum]
    simp [lassoCanonicalizer]

/-- Every Lasso instance with `0 < lam` admits an optimal canonical solution. -/
theorem exists_isOptimal_lassoCanonicalizer (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ xt, (lassoCanonicalizer.paramMap (A, b, lam)).IsOptimal (lassoCone m n) xt := by
  obtain ⟨x, hx⟩ := exists_isMinOn_lasso A b hlam
  exact ⟨lassoCanonicalizer.lift (A, b, lam) x,
    (isExactAt_lassoCanonicalizer A b hlam.le).isOptimal_lift_of_isMinOn trivial hx⟩

end LassoRegression

section LassoWitness

private lemma lassoObj_softThreshold_fin2_decomp (x : EuclideanSpace ℝ (Fin 2)) :
    lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[(3 : ℝ), (1 / 2 : ℝ)] 1 x =
      (21 / 8 : ℝ) + (1 / 2 : ℝ) * (x.ofLp 0 - 2) ^ 2 + (|x.ofLp 0| - x.ofLp 0) +
        (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + (|x.ofLp 1| - (1 / 2 : ℝ) * x.ofLp 1) := by
  rw [lassoObj_def, euclidean_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  have hm0 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) 0 = x.ofLp 0 := by simp [Matrix.one_mulVec]
  have hm1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) 1 = x.ofLp 1 := by simp [Matrix.one_mulVec]
  change (1 / 2 : ℝ) * ((((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) 0 - 3) ^ 2 +
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) 1 - (1 / 2 : ℝ)) ^ 2) +
    1 * (|x.ofLp 0| + |x.ofLp 1|) = _
  rw [hm0, hm1]; ring

/-- Concrete `Fin 2` soft-thresholding witness (`A = I₂`, `b = [3, 1/2]`, `lam = 1`): `!₂[2, 0]`
is globally optimal, shrinking `3` to `2` and thresholding `1/2` to `0`. -/
theorem isMinOn_lassoObj_softThreshold_fin2 :
    IsMinOn (lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[(3 : ℝ), (1 / 2 : ℝ)] 1) Set.univ
      !₂[(2 : ℝ), (0 : ℝ)] := by
  intro x _; change lassoObj _ _ _ !₂[(2 : ℝ), (0 : ℝ)] ≤ lassoObj _ _ _ x
  rw [lassoObj_softThreshold_fin2_decomp !₂[(2 : ℝ), (0 : ℝ)], lassoObj_softThreshold_fin2_decomp x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  nlinarith [sub_nonneg.mpr (le_abs_self (x.ofLp 0)), le_abs_self (x.ofLp 1),
    abs_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 0 - 2), sq_nonneg (x.ofLp 1)]

/-- Uniqueness of the soft-thresholding global minimizer `!₂[2, 0]`. -/
theorem eq_of_isMinOn_lassoObj_softThreshold_fin2 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsMinOn (lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[(3 : ℝ), (1 / 2 : ℝ)] 1)
      Set.univ x) : x = !₂[(2 : ℝ), (0 : ℝ)] := by
  have hle : lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[(3 : ℝ), (1 / 2 : ℝ)] 1 x ≤
      lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[(3 : ℝ), (1 / 2 : ℝ)] 1
        !₂[(2 : ℝ), (0 : ℝ)] := hx (Set.mem_univ _)
  rw [lassoObj_softThreshold_fin2_decomp x,
    lassoObj_softThreshold_fin2_decomp !₂[(2 : ℝ), (0 : ℝ)]] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle; norm_num at hle
  have h0 : 0 ≤ |x.ofLp 0| - x.ofLp 0 := sub_nonneg.mpr (le_abs_self _)
  have h1 : 0 ≤ |x.ofLp 1| - (1 / 2 : ℝ) * x.ofLp 1 := by
    linarith [le_abs_self (x.ofLp 1), abs_nonneg (x.ofLp 1)]
  have hx0 : x.ofLp 0 = 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith [sq_nonneg (x.ofLp 0 - 2), sq_nonneg (x.ofLp 1)]) (sq_nonneg _)))
  have hx1 : x.ofLp 1 = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith [sq_nonneg (x.ofLp 0 - 2), sq_nonneg (x.ofLp 1)]) (sq_nonneg _))
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- Optimal canonical lift of `!₂[2, 0]` in `Optimization.lassoCanonicalizer`. -/
theorem isOptimal_lassoCanonicalizer_softThreshold_fin2 :
    (lassoCanonicalizer.paramMap
      ((1 : Matrix (Fin 2) (Fin 2) ℝ), !₂[(3 : ℝ), (1 / 2 : ℝ)], (1 : ℝ))).IsOptimal
      (lassoCone (Fin 2) (Fin 2))
      (lassoCanonicalizer.lift
        ((1 : Matrix (Fin 2) (Fin 2) ℝ), !₂[(3 : ℝ), (1 / 2 : ℝ)], (1 : ℝ))
        !₂[(2 : ℝ), (0 : ℝ)]) :=
  (isExactAt_lassoCanonicalizer (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[(3 : ℝ), (1 / 2 : ℝ)]
    zero_le_one).isOptimal_lift_of_isMinOn trivial isMinOn_lassoObj_softThreshold_fin2

end LassoWitness

/-! ### 2. Benchmark 8: Soft-margin support vector machine -/

section SoftMarginSVM

/-- Binary class-label predicate `y ∈ {-1, 1}^m` for soft-margin SVM and logistic regression. -/
def svmIsBinaryLabel {m : Type*} (y : m → ℝ) : Prop := ∀ i : m, y i = 1 ∨ y i = -1
lemma svmIsBinaryLabel_def {m : Type*} (y : m → ℝ) :
    svmIsBinaryLabel y = ∀ i : m, y i = 1 ∨ y i = -1 := by rfl
@[simp, grind =] lemma svmIsBinaryLabel_iff {m : Type*} {y : m → ℝ} :
    svmIsBinaryLabel y ↔ ∀ i : m, y i = 1 ∨ y i = -1 := by rfl

/-- Signed feature design matrix `X̃_{ij} = y_i * X_{ij}` for jointly affine DPP
canonicalization. -/
def svmSignedDesign {m n : Type*} (X : Matrix m n ℝ) (y : m → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ y i * X i j
lemma svmSignedDesign_def {m n : Type*} (X : Matrix m n ℝ) (y : m → ℝ) :
    svmSignedDesign X y = Matrix.of (fun i j ↦ y i * X i j) := by rfl
@[simp, grind =] lemma svmSignedDesign_apply {m n : Type*} (X : Matrix m n ℝ) (y : m → ℝ)
    (i : m) (j : n) : svmSignedDesign X y i j = y i * X i j := by rfl

private lemma dotProduct_svmSignedDesign_row {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (y : m → ℝ) (i : m) (w : n → ℝ) :
    dotProduct (svmSignedDesign X y i) w = y i * dotProduct (X i) w := by
  simp only [dotProduct, svmSignedDesign_apply, Finset.mul_sum, mul_assoc]

private noncomputable def svmSignedEmbed {m n : Type*} (y : m → ℝ) :
    Matrix m n ℝ →ᵃ[ℝ] Matrix m n ℝ × EuclideanSpace ℝ m :=
  affineOfLinearAddConst
    { toFun := fun X ↦ (svmSignedDesign X y, 0)
      map_add' := fun _ _ ↦ Prod.ext (by ext i j; simp [svmSignedDesign, mul_add]) (zero_add _).symm
      map_smul' := fun _ _ ↦ Prod.ext (by ext i j; simp [svmSignedDesign]; ring)
        (smul_zero _).symm }
    (0, WithLp.toLp 2 y)
@[simp] private lemma svmSignedEmbed_apply {m n : Type*} (y : m → ℝ) (X : Matrix m n ℝ) :
    svmSignedEmbed y X = (svmSignedDesign X y, WithLp.toLp 2 y) :=
  Prod.ext (add_zero _) (zero_add _)

/-- Product nonnegative orthant `ℝ₊^m × ℝ₊^m` for hinge-loss slack canonicalization of SVM. -/
noncomputable def svmCone (m : Type*) [Fintype m] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ m)) :=
  (ProperCone.nonnegOrthant m).prodLp (ProperCone.nonnegOrthant m)
lemma svmCone_def (m : Type*) [Fintype m] :
    svmCone m = (ProperCone.nonnegOrthant m).prodLp (ProperCone.nonnegOrthant m) := by rfl
@[simp, grind =] lemma mem_svmCone_iff {m : Type*} [Fintype m]
    {s : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ m)} :
    s ∈ svmCone m ↔ (∀ i : m, 0 ≤ s.fst.ofLp i) ∧ (∀ i : m, 0 ≤ s.snd.ofLp i) := by
  rw [svmCone_def, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff,
    ProperCone.mem_nonnegOrthant_iff]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Soft-margin SVM objective `(w, β) ↦ (1 / 2) * ‖w‖₂² + ∑ i, max (1 - y_i * (X_i w + β)) 0`. -/
noncomputable def svmObj (X : Matrix m n ℝ) (y : m → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ n × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 + ∑ i : m, max (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0
lemma svmObj_def (X : Matrix m n ℝ) (y : m → ℝ) (z : WithLp 2 (EuclideanSpace ℝ n × ℝ)) :
    svmObj X y z = (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 +
      ∑ i : m, max (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0 := by rfl

/-- Nonnegativity of `Optimization.svmObj` for all `X`, `y`, and `z`. -/
theorem svmObj_nonneg (X : Matrix m n ℝ) (y : m → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ n × ℝ)) : 0 ≤ svmObj X y z := by
  rw [svmObj_def]; exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- Continuity of `Optimization.svmObj X y` on `WithLp 2 (EuclideanSpace ℝ n × ℝ)`. -/
theorem continuous_svmObj (X : Matrix m n ℝ) (y : m → ℝ) : Continuous (svmObj X y) := by
  rw [funext (svmObj_def X y)]
  exact (continuous_const.mul
    (((WithLp.fstL 2 ℝ (EuclideanSpace ℝ n) ℝ).continuous.norm).pow 2)).add
    (continuous_sum_univ fun i ↦
      (continuous_const.sub (continuous_const.mul (continuous_dotProduct_fst (X i)))).max
        continuous_const)

/-- Convexity of `Optimization.svmObj X y` on `WithLp 2 (EuclideanSpace ℝ n × ℝ)`. -/
theorem convexOn_svmObj (X : Matrix m n ℝ) (y : m → ℝ) : ConvexOn ℝ Set.univ (svmObj X y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [svmObj_def, smul_eq_mul]
  have hfst : (a • z₁ + b • z₂).fst = a • z₁.fst + b • z₂.fst := rfl
  have hquad : (1 / 2 : ℝ) * ‖(a • z₁ + b • z₂).fst‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖z₁.fst‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖z₂.fst‖ ^ 2) := by
    rw [hfst]; exact half_norm_smul_add_sq_le z₁.fst z₂.fst ha hb hab
  have hhinge :
      ∑ i : m, max (1 - y i * (dotProduct (X i) (a • z₁ + b • z₂).fst.ofLp +
          (a • z₁ + b • z₂).snd)) 0 ≤
        a * ∑ i : m, max (1 - y i * (dotProduct (X i) z₁.fst.ofLp + z₁.snd)) 0 +
          b * ∑ i : m, max (1 - y i * (dotProduct (X i) z₂.fst.ofLp + z₂.snd)) 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [margin_affine_comb]
    set u₁ := 1 - y i * (dotProduct (X i) z₁.fst.ofLp + z₁.snd)
    set u₂ := 1 - y i * (dotProduct (X i) z₂.fst.ofLp + z₂.snd)
    rw [show 1 - y i * (a * (dotProduct (X i) z₁.fst.ofLp + z₁.snd) +
        b * (dotProduct (X i) z₂.fst.ofLp + z₂.snd)) = a * u₁ + b * u₂ by
      calc
        1 - y i * (a * (dotProduct (X i) z₁.fst.ofLp + z₁.snd) +
            b * (dotProduct (X i) z₂.fst.ofLp + z₂.snd))
          = (a + b) - y i * (a * (dotProduct (X i) z₁.fst.ofLp + z₁.snd) +
              b * (dotProduct (X i) z₂.fst.ofLp + z₂.snd)) := by rw [hab]
        _ = a * u₁ + b * u₂ := by dsimp [u₁, u₂]; ring]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left u₁ 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left u₂ 0) hb))
      (add_nonneg (mul_nonneg ha (le_max_right u₁ 0)) (mul_nonneg hb (le_max_right u₂ 0)))
  linarith

/-- Unconditional existence of a global minimizer `(w⋆, β⋆)` for soft-margin SVM across every
design matrix `X` and binary label vector `hy : svmIsBinaryLabel y`. -/
theorem exists_isMinOn_svm (X : Matrix m n ℝ) {y : m → ℝ} (hy : svmIsBinaryLabel y) :
    ∃ z : WithLp 2 (EuclideanSpace ℝ n × ℝ), IsMinOn (svmObj X y) Set.univ z := by
  by_cases hall_pos : ∀ i : m, y i = 1
  · refine ⟨WithLp.toLp 2 (0, 1), fun z _ ↦ ?_⟩
    have h0 : svmObj X y (WithLp.toLp 2 (0, 1)) = 0 := by
      rw [svmObj_def, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, mul_zero,
        zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [WithLp.ofLp_zero, dotProduct_zero, zero_add, hall_pos i, mul_one, sub_self, max_self]
    change svmObj X y (WithLp.toLp 2 (0, 1)) ≤ svmObj X y z; rw [h0]; exact svmObj_nonneg X y z
  · by_cases hall_neg : ∀ i : m, y i = -1
    · refine ⟨WithLp.toLp 2 (0, -1), fun z _ ↦ ?_⟩
      have h0 : svmObj X y (WithLp.toLp 2 (0, -1)) = 0 := by
        rw [svmObj_def, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, mul_zero,
          zero_add]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [WithLp.ofLp_zero, dotProduct_zero, zero_add, hall_neg i, mul_neg, mul_one, neg_neg,
            sub_self, max_self]
      change svmObj X y (WithLp.toLp 2 (0, -1)) ≤ svmObj X y z; rw [h0]; exact svmObj_nonneg X y z
    · push Not at hall_pos hall_neg
      obtain ⟨iNeg, hiNeg_ne⟩ := hall_pos; obtain ⟨iPos, hiPos_ne⟩ := hall_neg
      have hiPos : y iPos = 1 := (hy iPos).resolve_right hiPos_ne
      have hiNeg : y iNeg = -1 := (hy iNeg).resolve_left hiNeg_ne
      let M₀ : ℝ := svmObj X y 0
      let sublvl : Set (WithLp 2 (EuclideanSpace ℝ n × ℝ)) := {z | svmObj X y z ≤ M₀}
      have h0_sub : (0 : WithLp 2 (EuclideanSpace ℝ n × ℝ)) ∈ sublvl := Set.mem_ofPred_eq.mpr le_rfl
      have hsub_closed : IsClosed sublvl := isClosed_le (continuous_svmObj X y) continuous_const
      let Rw : ℝ := M₀ + 1
      let Rb : ℝ := M₀ + (‖WithLp.toLp 2 (X iPos)‖ + ‖WithLp.toLp 2 (X iNeg)‖) * Rw
      have hsub_bdd : Bornology.IsBounded sublvl := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨Rw + Rb, fun z hz ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz_le : svmObj X y z ≤ M₀ := Set.mem_ofPred_eq.mp hz
        have hsum_nn : 0 ≤ ∑ i : m, max (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0 :=
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
        have hw_sq : ‖z.fst‖ ^ 2 ≤ 2 * M₀ := by rw [svmObj_def] at hz_le; linarith
        have hRw_nn : 0 ≤ Rw := add_nonneg (svmObj_nonneg X y 0) zero_le_one
        have hw_le : ‖z.fst‖ ≤ Rw := by
          rw [← sq_le_sq₀ (norm_nonneg _) hRw_nn]; dsimp [Rw]; nlinarith [sq_nonneg M₀]
        have hhinge_le : ∀ i : m, 1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd) ≤ M₀ := fun i ↦ by
          have hsingle := Finset.single_le_sum
            (f := fun k : m ↦ max (1 - y k * (dotProduct (X k) z.fst.ofLp + z.snd)) 0)
            (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
          rw [svmObj_def] at hz_le
          linarith [le_max_left (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0,
            show 0 ≤ (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 by positivity]
        have hcs : ∀ i : m, |dotProduct (X i) z.fst.ofLp| ≤ ‖WithLp.toLp 2 (X i)‖ * Rw := fun i ↦ by
          rw [dotProduct_eq_inner_euclidean]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
        have hp := hhinge_le iPos; rw [hiPos, one_mul] at hp
        have hn := hhinge_le iNeg; rw [hiNeg, neg_one_mul] at hn
        have hb_abs : |z.snd| ≤ Rb := by
          rw [abs_le]; dsimp [Rb]
          exact ⟨by linarith [hcs iPos, le_abs_self (dotProduct (X iPos) z.fst.ofLp),
              mul_nonneg (norm_nonneg (WithLp.toLp 2 (X iNeg))) hRw_nn],
            by linarith [hcs iNeg, neg_abs_le (dotProduct (X iNeg) z.fst.ofLp),
              mul_nonneg (norm_nonneg (WithLp.toLp 2 (X iPos))) hRw_nn]⟩
        have hRb_nn : 0 ≤ Rb := (abs_nonneg z.snd).trans hb_abs
        have hnorm_z_sq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + z.snd ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
            real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial]
          change ‖z.fst‖ ^ 2 + z.snd * z.snd = _; ring
        rw [← sq_le_sq₀ (norm_nonneg z) (add_nonneg hRw_nn hRb_nn), hnorm_z_sq]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw_le 2,
          sq_abs z.snd ▸ pow_le_pow_left₀ (abs_nonneg _) hb_abs 2, mul_nonneg hRw_nn hRb_nn]
      obtain ⟨zOpt, _, hzOpt_min⟩ :=
        (Metric.isCompact_of_isClosed_isBounded hsub_closed hsub_bdd).exists_isMinOn
          ⟨0, h0_sub⟩ (continuous_svmObj X y).continuousOn
      refine ⟨zOpt, fun z _ ↦ ?_⟩
      change svmObj X y zOpt ≤ svmObj X y z
      by_cases hz : z ∈ sublvl
      · exact hzOpt_min hz
      · exact (hzOpt_min h0_sub).trans (not_le.mp (fun h ↦ hz (Set.mem_ofPred_eq.mpr h))).le

/-- Signed-design Clarabel `AffineCanonicalizer` for soft-margin SVM, jointly affine in
`(X̃, y) : Matrix m n ℝ × EuclideanSpace ℝ m`. -/
noncomputable def svmSignedDesignCanonicalizer :
    AffineCanonicalizer (Matrix m n ℝ × EuclideanSpace ℝ m)
      (WithLp 2 (EuclideanSpace ℝ n × ℝ)) ((n ⊕ Unit) ⊕ m)
      (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ m)) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _
      (diagMat (Sum.elim (Sum.elim (fun _ : n ↦ 1) (fun _ : Unit ↦ 0)) (fun _ : m ↦ 0))))
    (AffineMap.const ℝ _
      (WithLp.toLp 2 (Sum.elim (Sum.elim (fun _ : n ↦ 0) (fun _ : Unit ↦ 0)) (fun _ : m ↦ 1))))
    (affineOfLinearAddConst
      (pairLinearCLM 0
        ((rowDotLinearCLM (fun j : n ↦ Sum.inl (Sum.inl j)) (fun _ : m ↦ -1)).comp
          (LinearMap.fst ℝ (Matrix m n ℝ) (EuclideanSpace ℝ m)) +
         (coordSmulLinearCLM (Sum.inl (Sum.inr PUnit.unit)) (-1)).comp
          (LinearMap.snd ℝ (Matrix m n ℝ) (EuclideanSpace ℝ m))))
      (pairLpCLM
        (mkCLM (fun xt ↦ WithLp.toLp 2 (fun i ↦ -xt.ofLp (Sum.inr i)))
          (fun _ _ ↦ by ext i; simp; ring) (fun _ _ ↦ by ext i; simp))
        (mkCLM (fun xt ↦ WithLp.toLp 2 (fun i ↦ -xt.ofLp (Sum.inr i)))
          (fun _ _ ↦ by ext i; simp; ring) (fun _ _ ↦ by ext i; simp))))
    (AffineMap.const ℝ _ (WithLp.toLp 2 (0, WithLp.toLp 2 (fun _ ↦ -1))))
  extract := LinearMap.toAffineMap
    { toFun := fun xt ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun j ↦ xt.ofLp (Sum.inl (Sum.inl j))),
         xt.ofLp (Sum.inl (Sum.inr PUnit.unit)))
      map_add' := fun _ _ ↦ by
        apply (WithLp.equiv 2 _).injective; exact Prod.ext (by ext j; simp) (by simp)
      map_smul' := fun _ _ ↦ by
        apply (WithLp.equiv 2 _).injective; exact Prod.ext (by ext j; simp) (by simp) }
  lift ω z := WithLp.toLp 2
    (Sum.elim (Sum.elim z.fst.ofLp (fun _ ↦ z.snd))
      (fun i ↦ max (1 - (dotProduct (ω.1 i) z.fst.ofLp + ω.2.ofLp i * z.snd)) 0))

/-- Fixed-label Clarabel `AffineCanonicalizer` for soft-margin SVM, affine in `X : Matrix m n ℝ`
for fixed label vector `y : m → ℝ`. -/
noncomputable def svmFixedLabelCanonicalizer (y : m → ℝ) :
    AffineCanonicalizer (Matrix m n ℝ) (WithLp 2 (EuclideanSpace ℝ n × ℝ)) ((n ⊕ Unit) ⊕ m)
      (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ m)) where
  paramMap := svmSignedDesignCanonicalizer.paramMap.comp (svmSignedEmbed y)
  extract := svmSignedDesignCanonicalizer.extract
  lift X z := WithLp.toLp 2
    (Sum.elim (Sum.elim z.fst.ofLp (fun _ ↦ z.snd))
      (fun i ↦ max (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0))

/-- Clarabel `ConeQPReduction` for soft-margin SVM over canonical variable `(w, β, u)` and cone
`svmCone m`. -/
noncomputable def svmReduction (X : Matrix m n ℝ) (y : m → ℝ) :
    ConeQPReduction (WithLp 2 (EuclideanSpace ℝ n × ℝ)) ((n ⊕ Unit) ⊕ m)
      (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ m)) :=
  (svmFixedLabelCanonicalizer y).toReduction X
@[simp, grind =] lemma svmFixedLabelCanonicalizer_toReduction (y : m → ℝ) (X : Matrix m n ℝ) :
    (svmFixedLabelCanonicalizer y).toReduction X = svmReduction X y := by rfl

/-- Evaluating `Optimization.svmSignedDesignCanonicalizer` on `(svmSignedDesign X y.ofLp, y)`
recovers `Optimization.svmReduction X y.ofLp`. -/
theorem svmSignedDesignCanonicalizer_toReduction_signed (X : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) :
    svmSignedDesignCanonicalizer.toReduction (svmSignedDesign X y.ofLp, y) =
      svmReduction X y.ofLp := by
  ext : 1
  · change svmSignedDesignCanonicalizer.paramMap (svmSignedDesign X y.ofLp, y) =
      svmSignedDesignCanonicalizer.paramMap (svmSignedEmbed y.ofLp X)
    rw [svmSignedEmbed_apply]
  · dsimp [svmReduction, svmFixedLabelCanonicalizer]
  · ext z (⟨j | u⟩ | i) <;>
      dsimp [svmSignedDesignCanonicalizer, svmReduction, svmFixedLabelCanonicalizer]
    rw [dotProduct_svmSignedDesign_row, mul_add]

/-- Positive semidefiniteness of `(svmReduction X y).program.P` for all `X` and `y`. -/
theorem posSemidef_svmReduction_P (X : Matrix m n ℝ) (y : m → ℝ) :
    (svmReduction X y).program.P.PosSemidef := by
  rw [show (svmReduction X y).program = (svmFixedLabelCanonicalizer y).paramMap X by rfl]
  dsimp only [svmFixedLabelCanonicalizer, AffineMap.comp_apply, svmSignedDesignCanonicalizer]
  rw [QuadraticConeProgram.mkAffineMap_P]
  refine posSemidef_diagMat fun idx ↦ ?_; rcases idx with (j | u) | i <;> simp

private lemma evalObj_svmReduction (X : Matrix m n ℝ) (y : m → ℝ)
    (xt : EuclideanSpace ℝ ((n ⊕ Unit) ⊕ m)) :
    (svmReduction X y).program.evalObj xt =
      (1 / 2 : ℝ) * (∑ j : n, xt.ofLp (Sum.inl (Sum.inl j)) ^ 2) +
        ∑ i : m, xt.ofLp (Sum.inr i) := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct,
    show (svmReduction X y).program = (svmFixedLabelCanonicalizer y).paramMap X by rfl]
  dsimp only [svmFixedLabelCanonicalizer, AffineMap.comp_apply, svmSignedDesignCanonicalizer]
  rw [QuadraticConeProgram.mkAffineMap_P, QuadraticConeProgram.mkAffineMap_q]
  simp only [AffineMap.const_apply, dotProduct, diagMat_mulVec, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ← sq]

private lemma svmReduction_slack (X : Matrix m n ℝ) (y : m → ℝ)
    (xt : EuclideanSpace ℝ ((n ⊕ Unit) ⊕ m)) (i : m) :
    ((svmReduction X y).program.b - (svmReduction X y).program.A xt).fst.ofLp i =
        xt.ofLp (Sum.inr i) ∧
      ((svmReduction X y).program.b - (svmReduction X y).program.A xt).snd.ofLp i =
        xt.ofLp (Sum.inr i) + y i * (dotProduct (X i) ((svmReduction X y).extract xt).fst.ofLp +
          ((svmReduction X y).extract xt).snd) - 1 := by
  rw [show (svmReduction X y).program =
    svmSignedDesignCanonicalizer.paramMap (svmSignedEmbed y X) by rfl, svmSignedEmbed_apply]
  refine ⟨by simp [svmSignedDesignCanonicalizer], ?_⟩
  have hs : ((svmSignedDesignCanonicalizer.paramMap (svmSignedDesign X y, WithLp.toLp 2 y)).b -
      (svmSignedDesignCanonicalizer.paramMap (svmSignedDesign X y, WithLp.toLp 2 y)).A xt).snd.ofLp
        i = -1 - (-dotProduct (svmSignedDesign X y i) (fun j ↦ xt.ofLp (Sum.inl (Sum.inl j))) +
          -(y i * xt.ofLp (Sum.inl (Sum.inr PUnit.unit))) + -xt.ofLp (Sum.inr i)) := by
    simp [svmSignedDesignCanonicalizer]
  rw [hs, dotProduct_svmSignedDesign_row]
  dsimp [svmReduction, svmFixedLabelCanonicalizer, svmSignedDesignCanonicalizer]; ring

/-- Exactness of `Optimization.svmReduction X y` for all `X` and `y`. -/
theorem isExact_svmReduction (X : Matrix m n ℝ) (y : m → ℝ) :
    (svmReduction X y).IsExact (svmCone m) Set.univ (svmObj X y) := by
  rw [ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ⟨trivial, ?_⟩, fun z _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [QuadraticConeProgram.mem_feasibleSet_iff, mem_svmCone_iff] at hxt
    obtain ⟨hu0, hhinge⟩ := hxt
    rw [evalObj_svmReduction, svmObj_def, euclidean_norm_sq_eq_sum]
    have hle : ∀ i : m,
        max (1 - y i * (dotProduct (X i) ((svmReduction X y).extract xt).fst.ofLp +
          ((svmReduction X y).extract xt).snd)) 0 ≤ xt.ofLp (Sum.inr i) := fun i ↦ by
      have h1 := hu0 i; have h2 := hhinge i
      rw [(svmReduction_slack X y xt i).1] at h1; rw [(svmReduction_slack X y xt i).2] at h2
      exact max_le (by linarith) (by linarith)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i
    simp only [svmReduction, svmFixedLabelCanonicalizer, AffineCanonicalizer.toReduction_extract,
      svmSignedDesignCanonicalizer, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.toLp_fst] at hsum ⊢
    linarith
  · rw [QuadraticConeProgram.mem_feasibleSet_iff, mem_svmCone_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [(svmReduction_slack X y _ i).1]; dsimp [svmReduction, svmFixedLabelCanonicalizer]
      linarith [le_max_right (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0]
    · rw [(svmReduction_slack X y _ i).2]
      dsimp [svmReduction, svmFixedLabelCanonicalizer, svmSignedDesignCanonicalizer]
      linarith [le_max_left (1 - y i * (dotProduct (X i) z.fst.ofLp + z.snd)) 0]
  · apply (WithLp.equiv 2 _).injective
    exact Prod.ext (by ext j; simp [svmReduction, svmFixedLabelCanonicalizer,
      svmSignedDesignCanonicalizer]) (by simp [svmReduction, svmFixedLabelCanonicalizer,
      svmSignedDesignCanonicalizer])
  · rw [evalObj_svmReduction, svmObj_def, euclidean_norm_sq_eq_sum]
    simp [svmReduction, svmFixedLabelCanonicalizer]

/-- Family-wide exactness of `Optimization.svmFixedLabelCanonicalizer y` across all `X`. -/
theorem isExactFamily_svmFixedLabelCanonicalizer (y : m → ℝ) :
    (svmFixedLabelCanonicalizer (n := n) y).IsExactFamily (svmCone m) (fun _ ↦ Set.univ)
      (fun X ↦ svmObj X y) := fun X ↦ isExact_svmReduction X y

/-- Exactness of `Optimization.svmSignedDesignCanonicalizer` at `(svmSignedDesign X y.ofLp, y)`. -/
theorem isExactAt_svmSignedDesignCanonicalizer (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    svmSignedDesignCanonicalizer.IsExactAt (svmCone m) Set.univ (svmObj X y.ofLp)
      (svmSignedDesign X y.ofLp, y) := by
  rw [AffineCanonicalizer.isExactAt_iff, svmSignedDesignCanonicalizer_toReduction_signed]
  exact isExact_svmReduction X y.ofLp

end SoftMarginSVM

section SVMWitness

/-- Concrete two-sample, two-feature design matrix with rows `[1, 0]` and `[-1, 0]`. -/
def svmTwoPointDesign : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -1 else 0)
/-- Binary labels `![1, -1]` for `Optimization.svmTwoPointDesign`. -/
def svmTwoPointLabels : Fin 2 → ℝ := ![1, -1]
/-- `Optimization.svmTwoPointLabels` satisfies `Optimization.svmIsBinaryLabel`. -/
theorem svmIsBinaryLabel_svmTwoPointLabels : svmIsBinaryLabel svmTwoPointLabels := by
  intro i; fin_cases i <;> simp [svmTwoPointLabels]

private lemma svmObj_twoPoint_eq (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    svmObj svmTwoPointDesign svmTwoPointLabels z =
      (1 / 2 : ℝ) * (z.fst.ofLp 0 ^ 2 + z.fst.ofLp 1 ^ 2) +
        max (1 - (z.fst.ofLp 0 + z.snd)) 0 + max (1 - (z.fst.ofLp 0 - z.snd)) 0 := by
  rw [svmObj_def, euclidean_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [show dotProduct (svmTwoPointDesign 0) z.fst.ofLp = z.fst.ofLp 0 by
      simp [dotProduct, svmTwoPointDesign],
    show dotProduct (svmTwoPointDesign 1) z.fst.ofLp = -z.fst.ofLp 0 by
      simp [dotProduct, svmTwoPointDesign]]
  simp only [svmTwoPointLabels, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf

/-- Global optimality of the maximum-margin hyperplane `w⋆ = !₂[1, 0]`, `β⋆ = 0`. -/
theorem isMinOn_svmObj_twoPoint :
    IsMinOn (svmObj svmTwoPointDesign svmTwoPointLabels) Set.univ
      (WithLp.toLp 2 (!₂[(1 : ℝ), (0 : ℝ)], (0 : ℝ))) := by
  intro z _; change svmObj _ _ _ ≤ svmObj _ _ z; rw [svmObj_twoPoint_eq, svmObj_twoPoint_eq]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hm0_nn : 0 ≤ max (1 - (z.fst.ofLp 0 + z.snd)) 0 := le_max_right _ _
  have hm1_nn : 0 ≤ max (1 - (z.fst.ofLp 0 - z.snd)) 0 := le_max_right _ _
  have hm0_le : 1 - (z.fst.ofLp 0 + z.snd) ≤ max (1 - (z.fst.ofLp 0 + z.snd)) 0 := le_max_left _ _
  have hm1_le : 1 - (z.fst.ofLp 0 - z.snd) ≤ max (1 - (z.fst.ofLp 0 - z.snd)) 0 := le_max_left _ _
  rcases le_total 1 (z.fst.ofLp 0) with hw0 | hw0 <;>
    nlinarith [sq_nonneg (z.fst.ofLp 1), sq_nonneg (z.fst.ofLp 0 - 1)]

/-- Uniqueness of the maximum-margin hyperplane `(w⋆, β⋆) = (!₂[1, 0], 0)`. -/
theorem eq_of_isMinOn_svmObj_twoPoint {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hz : IsMinOn (svmObj svmTwoPointDesign svmTwoPointLabels) Set.univ z) :
    z = WithLp.toLp 2 (!₂[(1 : ℝ), (0 : ℝ)], (0 : ℝ)) := by
  have hle := hz (Set.mem_univ (WithLp.toLp 2 (!₂[(1 : ℝ), (0 : ℝ)], (0 : ℝ))))
  change svmObj _ _ z ≤ svmObj _ _ _ at hle; rw [svmObj_twoPoint_eq, svmObj_twoPoint_eq] at hle
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  rw [show (1 / 2 : ℝ) * (1 ^ 2 + 0 ^ 2) + max (1 - (1 + 0)) 0 + max (1 - (1 - 0)) 0 = 1 / 2 by
    norm_num] at hle
  have hm0_nn : 0 ≤ max (1 - (z.fst.ofLp 0 + z.snd)) 0 := le_max_right _ _
  have hm1_nn : 0 ≤ max (1 - (z.fst.ofLp 0 - z.snd)) 0 := le_max_right _ _
  have hm0_le : 1 - (z.fst.ofLp 0 + z.snd) ≤ max (1 - (z.fst.ofLp 0 + z.snd)) 0 := le_max_left _ _
  have hm1_le : 1 - (z.fst.ofLp 0 - z.snd) ≤ max (1 - (z.fst.ofLp 0 - z.snd)) 0 := le_max_left _ _
  have hw0_eq : z.fst.ofLp 0 = 1 := by
    rcases le_total 1 (z.fst.ofLp 0) with hw0 | hw0 <;>
      nlinarith [sq_nonneg (z.fst.ofLp 1), sq_nonneg (z.fst.ofLp 0 - 1)]
  rw [hw0_eq] at hle hm0_nn hm1_nn hm0_le hm1_le; rw [one_pow 2] at hle
  have hw1_eq : z.fst.ofLp 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (z.fst.ofLp 1)))
  have hb_eq : z.snd = 0 := by rw [hw1_eq] at hle; linarith
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext (by ext j; fin_cases j <;> simp [hw0_eq, hw1_eq]) hb_eq

/-- Canonical optimality of the lifted maximum-margin solution in `Optimization.svmReduction`. -/
theorem isOptimal_svmReduction_twoPoint :
    (svmReduction svmTwoPointDesign svmTwoPointLabels).program.IsOptimal (svmCone (Fin 2))
      ((svmReduction svmTwoPointDesign svmTwoPointLabels).lift
        (WithLp.toLp 2 (!₂[(1 : ℝ), (0 : ℝ)], (0 : ℝ)))) :=
  (isExact_svmReduction svmTwoPointDesign svmTwoPointLabels).isOptimal_lift_of_isMinOn
    trivial isMinOn_svmObj_twoPoint

end SVMWitness

/-! ### 3. Benchmark 9: Logistic regression via the exponential cone -/

section LogisticRegression

private noncomputable def logregSignedEmbed {m n : Type*} (y : m → ℝ) :
    (Matrix m n ℝ × ℝ) →ᵃ[ℝ] Matrix m n ℝ × EuclideanSpace ℝ m × ℝ :=
  affineOfLinearAddConst
    { toFun := fun ω ↦ (svmSignedDesign ω.1 y, 0, ω.2)
      map_add' := fun _ _ ↦ Prod.ext (by ext i j; simp [svmSignedDesign, mul_add])
        (Prod.ext (zero_add _).symm rfl)
      map_smul' := fun _ _ ↦ Prod.ext (by ext i j; simp [svmSignedDesign]; ring)
        (Prod.ext (smul_zero _).symm rfl) }
    (0, WithLp.toLp 2 y, 0)
@[simp] private lemma logregSignedEmbed_apply {m n : Type*} (y : m → ℝ) (X : Matrix m n ℝ)
    (lam : ℝ) : logregSignedEmbed y (X, lam) = (svmSignedDesign X y, WithLp.toLp 2 y, lam) :=
  Prod.ext (add_zero _) (Prod.ext (zero_add _) (add_zero _))

/-- Product exponential cone `K_exp^m` inside `PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def logregExpProductCone (m : Type*) :
    ProperCone ℝ (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))) where
  carrier := {v | ∀ i : m, v i ∈ ProperCone.exponentialCone}
  add_mem' ha hb i := ProperCone.exponentialCone.add_mem (ha i) (hb i)
  zero_mem' _ := ProperCone.exponentialCone.zero_mem
  smul_mem' c _ ha i := ProperCone.exponentialCone.smul_mem (ha i) c.2
  isClosed' := by
    rw [show {v : PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) |
          ∀ i : m, v i ∈ ProperCone.exponentialCone} =
        ⋂ i : m, {v | v i ∈ ProperCone.exponentialCone} by ext v; simp]
    exact isClosed_iInter fun i ↦
      ProperCone.exponentialCone.isClosed.preimage (PiLp.continuous_apply 2 _ i)
lemma logregExpProductCone_def (m : Type*) :
    (logregExpProductCone m : Set (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)))) =
      {v | ∀ i : m, v i ∈ ProperCone.exponentialCone} := by rfl
@[simp, grind =] lemma mem_logregExpProductCone_iff {m : Type*}
    {v : PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))} :
    v ∈ logregExpProductCone m ↔ ∀ i : m, v i ∈ ProperCone.exponentialCone := by rfl

/-- Clarabel composite cone `ℝ₊^m × K_exp^m × K_exp^m` for logistic regression. -/
noncomputable def logregCone (m : Type*) [Fintype m] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ m ×
      WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
        PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))))) :=
  (ProperCone.nonnegOrthant m).prodLp ((logregExpProductCone m).prodLp (logregExpProductCone m))
lemma logregCone_def (m : Type*) [Fintype m] :
    logregCone m = (ProperCone.nonnegOrthant m).prodLp
      ((logregExpProductCone m).prodLp (logregExpProductCone m)) := by rfl
@[simp, grind =] lemma mem_logregCone_iff {m : Type*} [Fintype m]
    {s : WithLp 2 (EuclideanSpace ℝ m ×
      WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
        PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))))} :
    s ∈ logregCone m ↔
      (∀ i : m, 0 ≤ s.fst.ofLp i) ∧ (∀ i : m, s.snd.fst i ∈ ProperCone.exponentialCone) ∧
        (∀ i : m, s.snd.snd i ∈ ProperCone.exponentialCone) := by
  rw [logregCone_def, ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff,
    ProperCone.mem_nonnegOrthant_iff, mem_logregExpProductCone_iff, mem_logregExpProductCone_iff]

private lemma softplus_convex_comb (u₁ u₂ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Real.log (1 + Real.exp (a * u₁ + b * u₂)) ≤
      a * Real.log (1 + Real.exp u₁) + b * Real.log (1 + Real.exp u₂) := by
  set t₁ := Real.log (1 + Real.exp u₁); set t₂ := Real.log (1 + Real.exp u₂)
  obtain ⟨p₁, q₁, hpq₁, hp₁, hq₁⟩ :=
    ProperCone.log_one_add_exp_le_iff_exists_exponentialCone.mp (le_refl t₁)
  obtain ⟨p₂, q₂, hpq₂, hp₂, hq₂⟩ :=
    ProperCone.log_one_add_exp_le_iff_exists_exponentialCone.mp (le_refl t₂)
  refine ProperCone.log_one_add_exp_le_iff_exists_exponentialCone.mpr
    ⟨a * p₁ + b * p₂, a * q₁ + b * q₂,
      by linarith [mul_le_mul_of_nonneg_left hpq₁ ha, mul_le_mul_of_nonneg_left hpq₂ hb], ?_, ?_⟩
  · have hc := ProperCone.exponentialCone.convex hp₁ hp₂ ha hb hab
    rwa [ProperCone.expTriple_smul, ProperCone.expTriple_smul, ProperCone.expTriple_add,
      mul_one, mul_one, hab, show a * (u₁ - t₁) + b * (u₂ - t₂) =
        (a * u₁ + b * u₂) - (a * t₁ + b * t₂) by ring] at hc
  · have hc := ProperCone.exponentialCone.convex hq₁ hq₂ ha hb hab
    rwa [ProperCone.expTriple_smul, ProperCone.expTriple_smul, ProperCone.expTriple_add,
      mul_one, mul_one, hab, show a * (-t₁) + b * (-t₂) = -(a * t₁ + b * t₂) by ring] at hc

section ObjectiveAndCanonicalization

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Regularized logistic regression objective
`(w, β) ↦ (1 / card m) * ∑ i, log (1 + exp (-y_i * (X_i w + β))) + (lam / 2) * ‖w‖₂²`. -/
noncomputable def logregObj (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ n × ℝ)) : ℝ :=
  (1 / (Fintype.card m : ℝ)) *
      ∑ i : m, Real.log (1 + Real.exp (-y i * (dotProduct (X i) z.fst.ofLp + z.snd))) +
    (lam / 2) * ‖z.fst‖ ^ 2
lemma logregObj_def (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ n × ℝ)) : logregObj X y lam z =
      (1 / (Fintype.card m : ℝ)) *
          ∑ i : m, Real.log (1 + Real.exp (-y i * (dotProduct (X i) z.fst.ofLp + z.snd))) +
        (lam / 2) * ‖z.fst‖ ^ 2 := by rfl

/-- Strict positivity of `Optimization.logregObj X y lam z` when `[Nonempty m]` and `0 ≤ lam`. -/
theorem logregObj_pos [Nonempty m] (X : Matrix m n ℝ) (y : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (z : WithLp 2 (EuclideanSpace ℝ n × ℝ)) : 0 < logregObj X y lam z := by
  rw [logregObj_def]
  have hcard : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ i : m,
      Real.log (1 + Real.exp (-y i * (dotProduct (X i) z.fst.ofLp + z.snd))) :=
    Finset.sum_pos (fun i _ ↦ Real.log_pos
      (by linarith [Real.exp_pos (-y i * (dotProduct (X i) z.fst.ofLp + z.snd))]))
      Finset.univ_nonempty
  linarith [mul_pos (one_div_pos.mpr hcard) hsum,
    mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg ‖z.fst‖)]

/-- Continuity of `Optimization.logregObj X y lam` on `WithLp 2 (EuclideanSpace ℝ n × ℝ)`. -/
theorem continuous_logregObj (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) :
    Continuous (logregObj X y lam) := by
  rw [funext (logregObj_def X y lam)]
  exact (continuous_const.mul (continuous_sum_univ fun i ↦
    Continuous.log (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul (continuous_dotProduct_fst (X i)))))
      fun _ ↦ ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))).add
    (continuous_const.mul (((WithLp.fstL 2 ℝ (EuclideanSpace ℝ n) ℝ).continuous.norm).pow 2))

/-- Convexity of `Optimization.logregObj X y lam` when `0 ≤ lam`. -/
theorem convexOn_logregObj (X : Matrix m n ℝ) (y : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (logregObj X y lam) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [logregObj_def, smul_eq_mul]
  have hfst : (a • z₁ + b • z₂).fst = a • z₁.fst + b • z₂.fst := rfl
  have hquad : (lam / 2) * ‖(a • z₁ + b • z₂).fst‖ ^ 2 ≤
      a * ((lam / 2) * ‖z₁.fst‖ ^ 2) + b * ((lam / 2) * ‖z₂.fst‖ ^ 2) := by
    rw [hfst]
    calc
      (lam / 2) * ‖a • z₁.fst + b • z₂.fst‖ ^ 2
        = lam * ((1 / 2 : ℝ) * ‖a • z₁.fst + b • z₂.fst‖ ^ 2) := by ring
      _ ≤ lam * (a * ((1 / 2 : ℝ) * ‖z₁.fst‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖z₂.fst‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (half_norm_smul_add_sq_le z₁.fst z₂.fst ha hb hab) hlam
      _ = a * ((lam / 2) * ‖z₁.fst‖ ^ 2) + b * ((lam / 2) * ‖z₂.fst‖ ^ 2) := by ring
  have hsum :
      ∑ i : m, Real.log (1 + Real.exp (-y i *
          (dotProduct (X i) (a • z₁ + b • z₂).fst.ofLp + (a • z₁ + b • z₂).snd))) ≤
        a * ∑ i : m, Real.log (1 + Real.exp (-y i * (dotProduct (X i) z₁.fst.ofLp + z₁.snd))) +
          b * ∑ i : m, Real.log (1 + Real.exp (-y i *
            (dotProduct (X i) z₂.fst.ofLp + z₂.snd))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [margin_affine_comb, show -y i * (a * (dotProduct (X i) z₁.fst.ofLp + z₁.snd) +
        b * (dotProduct (X i) z₂.fst.ofLp + z₂.snd)) =
      a * (-y i * (dotProduct (X i) z₁.fst.ofLp + z₁.snd)) +
        b * (-y i * (dotProduct (X i) z₂.fst.ofLp + z₂.snd)) by ring]
    exact softplus_convex_comb _ _ ha hb hab
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / (Fintype.card m : ℝ)))]

private noncomputable def logregBaseDiag : (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m)) → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ : n ↦ 1) (fun _ : Unit ↦ 0)) (fun _ : m ↦ 0))
    (Sum.elim (fun _ : m ↦ 0) (fun _ : m ↦ 0))

private noncomputable def logregConstA :
    EuclideanSpace ℝ (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
        PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)))) :=
  pairLpCLM
    (mkCLM (fun xt ↦ WithLp.toLp 2 (fun i ↦
        xt.ofLp (Sum.inr (Sum.inl i)) + xt.ofLp (Sum.inr (Sum.inr i))))
      (fun _ _ ↦ by ext i; simp; ring) (fun _ _ ↦ by ext i; simp; ring))
    (pairLpCLM
      (expPairPiCLM (fun i ↦ Sum.inl (Sum.inr i)) (fun i ↦ Sum.inr (Sum.inl i)))
      (expPairPiCLM (fun i ↦ Sum.inl (Sum.inr i)) (fun i ↦ Sum.inr (Sum.inr i))))

private noncomputable def logregConstB :
    WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
      PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)))) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 1),
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ ProperCone.expTriple 0 1 0),
      WithLp.toLp 2 (fun _ ↦ ProperCone.expTriple 0 1 0)))

private noncomputable def postcompExpFstLinearCLM {Ω d : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (L : Ω →ₗ[ℝ] (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ m)) :
    Ω →ₗ[ℝ] (EuclideanSpace ℝ d →L[ℝ] PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))) where
  toFun ω := expFstPiCLM.comp (L ω)
  map_add' _ _ := by ext x i k; simp
  map_smul' _ _ := by ext x i k; simp
@[simp] private lemma postcompExpFstLinearCLM_apply {Ω d : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (L : Ω →ₗ[ℝ] (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ m)) (ω : Ω) :
    postcompExpFstLinearCLM L ω = expFstPiCLM.comp (L ω) := rfl

/-- Signed-design Clarabel `AffineCanonicalizer` for regularized logistic regression, jointly
affine in `(X̃, y, lam) : Matrix m n ℝ × EuclideanSpace ℝ m × ℝ`. -/
noncomputable def logregSignedDesignCanonicalizer :
    AffineCanonicalizer (Matrix m n ℝ × EuclideanSpace ℝ m × ℝ)
      (WithLp 2 (EuclideanSpace ℝ n × ℝ)) (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m))
      (WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
        PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))))) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (LinearMap.toAffineMap
      { toFun := fun ω ↦ ω.2.2 • diagMat (logregBaseDiag (m := m) (n := n))
        map_add' := fun ω₁ ω₂ ↦ add_smul ω₁.2.2 ω₂.2.2 _
        map_smul' := fun r ω ↦ mul_smul r ω.2.2 _ })
    (AffineMap.const ℝ _ (WithLp.toLp 2
      (Sum.elim (Sum.elim (Sum.elim (fun _ : n ↦ 0) (fun _ : Unit ↦ 0))
          (fun _ : m ↦ 1 / (Fintype.card m : ℝ)))
        (Sum.elim (fun _ : m ↦ 0) (fun _ : m ↦ 0)))))
    (affineOfLinearAddConst
      (pairLinearCLM 0
        (pairLinearCLM
          (postcompExpFstLinearCLM
            ((rowDotLinearCLM
                (fun j : n ↦ (Sum.inl (Sum.inl (Sum.inl j)) : ((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m)))
                (fun _ : m ↦ 1)).comp
              (LinearMap.fst ℝ (Matrix m n ℝ) (EuclideanSpace ℝ m × ℝ)) +
             (coordSmulLinearCLM
                (Sum.inl (Sum.inl (Sum.inr PUnit.unit)) : ((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m)) 1).comp
              ((LinearMap.fst ℝ (EuclideanSpace ℝ m) ℝ).comp
                (LinearMap.snd ℝ (Matrix m n ℝ) (EuclideanSpace ℝ m × ℝ))))) 0))
      logregConstA)
    (AffineMap.const ℝ _ logregConstB)
  extract := LinearMap.toAffineMap
    { toFun := fun xt ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun j ↦ xt.ofLp (Sum.inl (Sum.inl (Sum.inl j)))),
         xt.ofLp (Sum.inl (Sum.inl (Sum.inr PUnit.unit))))
      map_add' := fun _ _ ↦ by
        apply (WithLp.equiv 2 _).injective; exact Prod.ext (by ext j; simp) (by simp)
      map_smul' := fun _ _ ↦ by
        apply (WithLp.equiv 2 _).injective; exact Prod.ext (by ext j; simp) (by simp) }
  lift ω z :=
    let η : m → ℝ := fun i ↦ -(dotProduct (ω.1 i) z.fst.ofLp + ω.2.1.ofLp i * z.snd)
    let t : m → ℝ := fun i ↦ Real.log (1 + Real.exp (η i))
    WithLp.toLp 2
      (Sum.elim (Sum.elim (Sum.elim z.fst.ofLp (fun _ ↦ z.snd)) t)
        (Sum.elim (fun i ↦ Real.exp (η i - t i)) (fun i ↦ Real.exp (-t i))))

/-- Fixed-label Clarabel `AffineCanonicalizer` for regularized logistic regression, jointly affine
in `(X, lam) : Matrix m n ℝ × ℝ` for fixed label vector `y : m → ℝ`. -/
noncomputable def logregFixedLabelCanonicalizer (y : m → ℝ) :
    AffineCanonicalizer (Matrix m n ℝ × ℝ) (WithLp 2 (EuclideanSpace ℝ n × ℝ))
      (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m))
      (WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
        PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))))) where
  paramMap := logregSignedDesignCanonicalizer.paramMap.comp (logregSignedEmbed y)
  extract := logregSignedDesignCanonicalizer.extract
  lift ω z :=
    let η : m → ℝ := fun i ↦ -y i * (dotProduct (ω.1 i) z.fst.ofLp + z.snd)
    let t : m → ℝ := fun i ↦ Real.log (1 + Real.exp (η i))
    WithLp.toLp 2
      (Sum.elim (Sum.elim (Sum.elim z.fst.ofLp (fun _ ↦ z.snd)) t)
        (Sum.elim (fun i ↦ Real.exp (η i - t i)) (fun i ↦ Real.exp (-t i))))

/-- Clarabel exponential-cone `ConeQPReduction` for regularized logistic regression over canonical
variables `(w, β, t, u, v)` and cone `logregCone m`. -/
noncomputable def logregExpReduction (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) :
    ConeQPReduction (WithLp 2 (EuclideanSpace ℝ n × ℝ)) (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m))
      (WithLp 2 (EuclideanSpace ℝ m × WithLp 2 (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3)) ×
        PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 3))))) :=
  (logregFixedLabelCanonicalizer y).toReduction (X, lam)
@[simp, grind =] lemma logregFixedLabelCanonicalizer_toReduction (y : m → ℝ)
    (ω : Matrix m n ℝ × ℝ) :
    (logregFixedLabelCanonicalizer y).toReduction ω = logregExpReduction ω.1 y ω.2 := by rfl

/-- Evaluating `Optimization.logregSignedDesignCanonicalizer` on
`(svmSignedDesign X y.ofLp, y, lam)` recovers `Optimization.logregExpReduction X y.ofLp lam`. -/
theorem logregSignedDesignCanonicalizer_toReduction_signed (X : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (lam : ℝ) :
    logregSignedDesignCanonicalizer.toReduction (svmSignedDesign X y.ofLp, y, lam) =
      logregExpReduction X y.ofLp lam := by
  ext : 1
  · change logregSignedDesignCanonicalizer.paramMap (svmSignedDesign X y.ofLp, y, lam) =
      logregSignedDesignCanonicalizer.paramMap (logregSignedEmbed y.ofLp (X, lam))
    rw [logregSignedEmbed_apply]
  · dsimp [logregExpReduction, logregFixedLabelCanonicalizer]
  · ext z (((j | u) | i) | (i | i)) <;>
      dsimp [logregSignedDesignCanonicalizer, logregExpReduction, logregFixedLabelCanonicalizer] <;>
      (rw [dotProduct_svmSignedDesign_row]; ring_nf)

/-- Positive semidefiniteness of `(logregExpReduction X y lam).program.P` whenever `0 ≤ lam`. -/
theorem posSemidef_logregExpReduction_P (X : Matrix m n ℝ) (y : m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : (logregExpReduction X y lam).program.P.PosSemidef := by
  rw [show (logregExpReduction X y lam).program =
    logregSignedDesignCanonicalizer.paramMap (logregSignedEmbed y (X, lam)) by rfl,
    logregSignedEmbed_apply]
  dsimp only [logregSignedDesignCanonicalizer]; rw [QuadraticConeProgram.mkAffineMap_P]
  change (lam • diagMat _).PosSemidef; rw [smul_diagMat]
  refine posSemidef_diagMat fun idx ↦ ?_
  rcases idx with ((j | u) | i) | (i | i) <;> simp [logregBaseDiag, hlam]

private lemma evalObj_logregExpReduction (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ)
    (xt : EuclideanSpace ℝ (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m))) :
    (logregExpReduction X y lam).program.evalObj xt =
      (1 / (Fintype.card m : ℝ)) * (∑ i : m, xt.ofLp (Sum.inl (Sum.inr i))) +
        (lam / 2) * ∑ j : n, xt.ofLp (Sum.inl (Sum.inl (Sum.inl j))) ^ 2 := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct, show (logregExpReduction X y lam).program =
    logregSignedDesignCanonicalizer.paramMap (logregSignedEmbed y (X, lam)) by rfl,
    logregSignedEmbed_apply]
  dsimp only [logregSignedDesignCanonicalizer]
  rw [QuadraticConeProgram.mkAffineMap_P, QuadraticConeProgram.mkAffineMap_q]
  simp only [AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
    smul_diagMat, dotProduct, diagMat_mulVec, logregBaseDiag, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  rw [show ∑ j : n, xt.ofLp (Sum.inl (Sum.inl (Sum.inl j))) *
      (lam * xt.ofLp (Sum.inl (Sum.inl (Sum.inl j)))) =
    lam * ∑ j : n, xt.ofLp (Sum.inl (Sum.inl (Sum.inl j))) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma logregExpReduction_slack (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ)
    (xt : EuclideanSpace ℝ (((n ⊕ Unit) ⊕ m) ⊕ (m ⊕ m))) (i : m) :
    ((logregExpReduction X y lam).program.b -
        (logregExpReduction X y lam).program.A xt).fst.ofLp i =
        1 - (xt.ofLp (Sum.inr (Sum.inl i)) + xt.ofLp (Sum.inr (Sum.inr i))) ∧
      ((logregExpReduction X y lam).program.b -
        (logregExpReduction X y lam).program.A xt).snd.fst i =
        ProperCone.expTriple
          (-y i * (dotProduct (X i) ((logregExpReduction X y lam).extract xt).fst.ofLp +
            ((logregExpReduction X y lam).extract xt).snd) - xt.ofLp (Sum.inl (Sum.inr i)))
          1 (xt.ofLp (Sum.inr (Sum.inl i))) ∧
      ((logregExpReduction X y lam).program.b -
        (logregExpReduction X y lam).program.A xt).snd.snd i =
        ProperCone.expTriple (-xt.ofLp (Sum.inl (Sum.inr i))) 1
          (xt.ofLp (Sum.inr (Sum.inr i))) := by
  rw [show (logregExpReduction X y lam).program =
    logregSignedDesignCanonicalizer.paramMap (logregSignedEmbed y (X, lam)) by rfl,
    logregSignedEmbed_apply]
  refine ⟨by simp [logregSignedDesignCanonicalizer, logregConstA, logregConstB], ?_,
    by ext k; fin_cases k <;> simp [logregSignedDesignCanonicalizer, logregConstA, logregConstB]⟩
  ext k; fin_cases k
  · have h0 : (((logregSignedDesignCanonicalizer.paramMap
        (svmSignedDesign X y, WithLp.toLp 2 y, lam)).b -
        (logregSignedDesignCanonicalizer.paramMap
          (svmSignedDesign X y, WithLp.toLp 2 y, lam)).A xt).snd.fst.ofLp i).ofLp 0 =
        -(dotProduct (svmSignedDesign X y i) (fun j ↦ xt.ofLp (Sum.inl (Sum.inl (Sum.inl j)))) +
          y i * xt.ofLp (Sum.inl (Sum.inl (Sum.inr PUnit.unit))) +
          xt.ofLp (Sum.inl (Sum.inr i))) := by
      simp [logregSignedDesignCanonicalizer, logregConstA, logregConstB]
    change (((logregSignedDesignCanonicalizer.paramMap
        (svmSignedDesign X y, WithLp.toLp 2 y, lam)).b -
        (logregSignedDesignCanonicalizer.paramMap
          (svmSignedDesign X y, WithLp.toLp 2 y, lam)).A xt).snd.fst.ofLp i).ofLp 0 = _
    rw [h0, dotProduct_svmSignedDesign_row]
    dsimp [logregExpReduction, logregFixedLabelCanonicalizer, logregSignedDesignCanonicalizer]; ring
  · simp [logregSignedDesignCanonicalizer, logregConstA, logregConstB]
  · simp [logregSignedDesignCanonicalizer, logregConstA, logregConstB]

/-- Exactness of `Optimization.logregExpReduction` for `[Nonempty m]` and all `X`, `y`, `lam`. -/
theorem isExact_logregExpReduction [Nonempty m] (X : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) :
    (logregExpReduction X y lam).IsExact (logregCone m) Set.univ (logregObj X y lam) := by
  have hcard : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  rw [ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ⟨trivial, ?_⟩, fun z _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [QuadraticConeProgram.mem_feasibleSet_iff, mem_logregCone_iff] at hxt
    obtain ⟨hsum_uv, hexp1, hexp2⟩ := hxt
    rw [evalObj_logregExpReduction, logregObj_def, euclidean_norm_sq_eq_sum]
    have hti : ∀ i : m,
        Real.log (1 + Real.exp (-y i *
          (dotProduct (X i) ((logregExpReduction X y lam).extract xt).fst.ofLp +
            ((logregExpReduction X y lam).extract xt).snd))) ≤
          xt.ofLp (Sum.inl (Sum.inr i)) := fun i ↦ by
      obtain ⟨hs1, hs2, hs3⟩ := logregExpReduction_slack X y lam xt i
      refine ProperCone.log_one_add_exp_le_iff_exists_exponentialCone.mpr
        ⟨xt.ofLp (Sum.inr (Sum.inl i)), xt.ofLp (Sum.inr (Sum.inr i)), ?_, ?_, ?_⟩
      · have hs := hsum_uv i; rw [hs1] at hs; linarith
      · have he1 := hexp1 i; rwa [hs2] at he1
      · have he2 := hexp2 i; rwa [hs3] at he2
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hti i) (one_div_pos.mpr hcard).le
    simp only [logregExpReduction, logregFixedLabelCanonicalizer,
      AffineCanonicalizer.toReduction_extract, logregSignedDesignCanonicalizer,
      LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst] at hsum ⊢
    linarith
  · rw [QuadraticConeProgram.mem_feasibleSet_iff, mem_logregCone_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [(logregExpReduction_slack X y lam _ i).1]
      set η := -y i * (dotProduct (X i) z.fst.ofLp + z.snd)
      set t := Real.log (1 + Real.exp η)
      have huv : Real.exp (η - t) + Real.exp (-t) = 1 := by
        apply mul_right_cancel₀ (Real.exp_pos t).ne'
        rw [add_mul, ← Real.exp_add, ← Real.exp_add, sub_add_cancel, neg_add_cancel,
          Real.exp_zero, one_mul, Real.exp_log (by positivity : 0 < 1 + Real.exp η)]; ring
      dsimp [logregExpReduction, logregFixedLabelCanonicalizer]; linarith
    · rw [(logregExpReduction_slack X y lam _ i).2.1]
      dsimp [logregExpReduction, logregFixedLabelCanonicalizer, logregSignedDesignCanonicalizer]
      exact ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl
    · rw [(logregExpReduction_slack X y lam _ i).2.2]
      dsimp [logregExpReduction, logregFixedLabelCanonicalizer]
      exact ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mp le_rfl
  · apply (WithLp.equiv 2 _).injective
    exact Prod.ext (by ext j; simp [logregExpReduction, logregFixedLabelCanonicalizer,
      logregSignedDesignCanonicalizer]) (by simp [logregExpReduction,
      logregFixedLabelCanonicalizer, logregSignedDesignCanonicalizer])
  · rw [evalObj_logregExpReduction, logregObj_def, euclidean_norm_sq_eq_sum]
    simp [logregExpReduction, logregFixedLabelCanonicalizer]

/-- Family-wide exactness of `Optimization.logregFixedLabelCanonicalizer y` across all
`(X, lam)`. -/
theorem isExactFamily_logregFixedLabelCanonicalizer [Nonempty m] (y : m → ℝ) :
    (logregFixedLabelCanonicalizer (n := n) y).IsExactFamily (logregCone m) (fun _ ↦ Set.univ)
      (fun ω ↦ logregObj ω.1 y ω.2) := fun ω ↦ isExact_logregExpReduction ω.1 y ω.2

/-- Exactness of `Optimization.logregSignedDesignCanonicalizer` at
`(svmSignedDesign X y.ofLp, y, lam)`. -/
theorem isExactAt_logregSignedDesignCanonicalizer [Nonempty m] (X : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (lam : ℝ) :
    logregSignedDesignCanonicalizer.IsExactAt (logregCone m) Set.univ (logregObj X y.ofLp lam)
      (svmSignedDesign X y.ofLp, y, lam) := by
  rw [AffineCanonicalizer.isExactAt_iff, logregSignedDesignCanonicalizer_toReduction_signed]
  exact isExact_logregExpReduction X y.ofLp lam

end ObjectiveAndCanonicalization

section LogisticWitnesses

private lemma logregObj_twoSample_formula (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1 z =
      (1 / 2 : ℝ) * (Real.log (1 + Real.exp (-z.snd)) + Real.log (1 + Real.exp z.snd)) +
        (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 := by
  rw [logregObj_def, Fin.sum_univ_two,
    show dotProduct ((0 : Matrix (Fin 2) (Fin 2) ℝ) 0) z.fst.ofLp = 0 from zero_dotProduct _,
    show dotProduct ((0 : Matrix (Fin 2) (Fin 2) ℝ) 1) z.fst.ofLp = 0 from zero_dotProduct _]
  simp [Fintype.card_fin]

private lemma exp_prod_twoSample_id (β : ℝ) :
    (1 + Real.exp (-β)) * (1 + Real.exp β) = 4 + Real.exp (-β) * (Real.exp β - 1) ^ 2 := by
  have hmul : Real.exp (-β) * Real.exp β = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul2 : Real.exp (-β) * (Real.exp β) ^ 2 = Real.exp β := by
    rw [sq, ← mul_assoc, hmul, one_mul]
  calc
    (1 + Real.exp (-β)) * (1 + Real.exp β)
      = 1 + Real.exp β + Real.exp (-β) + Real.exp (-β) * Real.exp β := by ring
    _ = 4 + (Real.exp (-β) * (Real.exp β) ^ 2 - 2 * (Real.exp (-β) * Real.exp β) +
          Real.exp (-β)) := by rw [hmul, hmul2]; ring
    _ = 4 + Real.exp (-β) * (Real.exp β - 1) ^ 2 := by ring

private lemma log_one_add_exp_pair_ge (β : ℝ) :
    2 * Real.log 2 ≤ Real.log (1 + Real.exp (-β)) + Real.log (1 + Real.exp β) := by
  rw [← Real.log_mul (by positivity) (by positivity),
    show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring,
    exp_prod_twoSample_id]
  exact Real.log_le_log (by norm_num)
    (by linarith [mul_nonneg (Real.exp_pos (-β)).le (sq_nonneg (Real.exp β - 1))])

/-- At `(w⋆, β⋆) = 0`, balanced two-sample logistic regression attains value `Real.log 2`. -/
theorem logregObj_twoSample_zero_eq :
    logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1 0 = Real.log 2 := by
  rw [logregObj_twoSample_formula]
  simp only [WithLp.zero_fst, WithLp.zero_snd, neg_zero, Real.exp_zero, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero]
  norm_num; ring

/-- Global optimality of `(w⋆, β⋆) = 0` for
`logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1`. -/
theorem isMinOn_logregObj_twoSample :
    IsMinOn (logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1) Set.univ 0 := by
  intro z _; change logregObj _ _ _ 0 ≤ logregObj _ _ _ z
  rw [logregObj_twoSample_zero_eq, logregObj_twoSample_formula]
  linarith [log_one_add_exp_pair_ge z.snd, sq_nonneg ‖z.fst‖]

/-- Uniqueness of the global minimizer `(w⋆, β⋆) = 0` for
`logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1`. -/
theorem eq_zero_of_isMinOn_logregObj_twoSample {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hz : IsMinOn (logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1) Set.univ z) :
    z = 0 := by
  have hle : logregObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1 z ≤ Real.log 2 :=
    logregObj_twoSample_zero_eq ▸ hz (Set.mem_univ 0)
  rw [logregObj_twoSample_formula] at hle
  have hpair := log_one_add_exp_pair_ge z.snd
  have hw_zero : z.fst = 0 := norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖z.fst‖]) (sq_nonneg _)))
  have hlog_le : Real.log ((1 + Real.exp (-z.snd)) * (1 + Real.exp z.snd)) ≤ Real.log 4 := by
    rw [Real.log_mul (by positivity) (by positivity), show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring]
    linarith [sq_nonneg ‖z.fst‖]
  have hprod_le := (Real.log_le_log_iff (by positivity) (by norm_num)).mp hlog_le
  rw [exp_prod_twoSample_id] at hprod_le
  have hsq0 : (Real.exp z.snd - 1) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (Real.exp_pos (-z.snd))
  have hexp_eq : Real.exp z.snd = Real.exp 0 := by
    rw [Real.exp_zero]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  exact (WithLp.equiv 2 _).injective (Prod.ext hw_zero (Real.exp_injective hexp_eq))

/-- Canonical optimality of the lifted zero solution in `Optimization.logregExpReduction`. -/
theorem isOptimal_logregExpReduction_twoSample :
    (logregExpReduction (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1).program.IsOptimal
      (logregCone (Fin 2))
      ((logregExpReduction (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1).lift 0) :=
  (isExact_logregExpReduction (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] 1).isOptimal_lift_of_isMinOn
    trivial isMinOn_logregObj_twoSample

private lemma logregObj_singleClass_formula (z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) :
    logregObj (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 z = Real.log (1 + Real.exp (-z.snd)) := by
  rw [logregObj_def, Fin.sum_univ_one]
  rw [show dotProduct ((0 : Matrix (Fin 1) (Fin 1) ℝ) 0) z.fst.ofLp = 0 from zero_dotProduct _]
  simp

/-- Unpenalized single-class logistic regression (`m = Fin 1`, `X = 0`, `y = ![1]`, `lam = 0`) has
infimum `sInf (logregObj 0 ![1] 0 '' Set.univ) = 0`. -/
theorem logreg_singleClass_unpenalized_sInf_eq_zero :
    sInf ((logregObj (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0) '' Set.univ) = 0 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨logregObj 0 ![1] 0 0, 0, trivial, rfl⟩
    (fun _ ⟨z, _, h⟩ ↦ h ▸ (logregObj_pos 0 ![1] le_rfl z).le) fun ε hε ↦ ?_
  let β : ℝ := -Real.log (ε / 2)
  refine ⟨logregObj 0 ![1] 0 (WithLp.toLp 2 (0, β)), ⟨WithLp.toLp 2 (0, β), trivial, rfl⟩, ?_⟩
  rw [logregObj_singleClass_formula, WithLp.toLp_snd, show -β = Real.log (ε / 2) from neg_neg _,
    Real.exp_log (half_pos hε)]
  linarith [(Real.log_le_iff_le_exp (by positivity)).mpr
    (by linarith [Real.add_one_le_exp (ε / 2)] : 1 + ε / 2 ≤ Real.exp (ε / 2))]

/-- Unpenalized single-class logistic regression (`m = Fin 1`, `X = 0`, `y = ![1]`, `lam = 0`)
admits no global minimizer on `ℝ¹ × ℝ`. -/
theorem logreg_singleClass_unpenalized_not_exists_isMinOn :
    ¬ ∃ z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ),
      IsMinOn (logregObj (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0) Set.univ z := by
  rintro ⟨z, hz⟩
  let z' : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) := WithLp.toLp 2 (z.fst, z.snd + 1)
  have hle := hz (Set.mem_univ z')
  change logregObj _ _ _ z ≤ logregObj _ _ _ z' at hle
  rw [logregObj_singleClass_formula, logregObj_singleClass_formula,
    show z'.snd = z.snd + 1 from rfl] at hle
  have hexp_lt : Real.exp (-(z.snd + 1)) < Real.exp (-z.snd) := Real.exp_lt_exp.mpr (by linarith)
  linarith [Real.log_lt_log (by positivity) (by linarith : 1 + Real.exp (-(z.snd + 1)) <
    1 + Real.exp (-z.snd))]

end LogisticWitnesses

end LogisticRegression

end Optimization

end Papers.arxiv_2609_13875

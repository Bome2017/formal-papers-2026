module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01406.TemporalJointDisintegration

/-!
# Future Conditional Gaussian Distributions

This module formalizes the future conditional Gaussian distributions
$\pi(z_{k+1:T} \mid z_{1:k})$ of joint input-output trajectories given past trajectories,
their sequential density factorization, and suffix-invariance lemmas from Section 3 of Daran Xu and
Amirhossein Taghvaei, *"Causal Optimal Coupling for Gaussian Input-Output Distributional Data"*
(`arXiv:2604.01406v1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

/-! ### Future conditional distribution $\pi(z_{k+1:T} \mid z_{1:k})$ -/

section FutureConditional

/-- Index type for future joint coordinates $z_{k+1:T} = (u_{k+1:T}, y_{k+1:T})$. -/
abbrev FutureIdx (T k : ℕ) := Fin (T - k) ⊕ Fin (T - k)

/-- Definitional unfolding of `FutureIdx`. -/
theorem FutureIdx_def (T k : ℕ) : FutureIdx T k = (Fin (T - k) ⊕ Fin (T - k)) := rfl

/-- Index type for past joint coordinates $z_{1:k} = (u_{1:k}, y_{1:k})$. -/
abbrev PastIdx (k : ℕ) := Fin k ⊕ Fin k

/-- Definitional unfolding of `PastIdx`. -/
theorem PastIdx_def (k : ℕ) : PastIdx k = (Fin k ⊕ Fin k) := rfl

/-- Conditional Gaussian distribution $\pi(z_{k+1:T} \mid z_{1:k})$ of future joint trajectories
given past joint trajectories, with the gain matrix decomposed into blocks for $u_{1:k}$,
$y_{1:k-1}$, and $y_k$. -/
@[ext]
structure FutureCondGaussian (T k : ℕ) (hk : k ≤ T) where
  /-- Linear gain on past inputs $u_{1:k}$. -/
  gainU : Matrix (FutureIdx T k) (Fin k) ℝ
  /-- Linear gain on earlier past outputs $y_{1:k-1}$. -/
  gainYPrev : Matrix (FutureIdx T k) (Fin (k - 1)) ℝ
  /-- Linear gain on the most recent past output $y_k$ (zero when `k = 0`). -/
  gainYLast : Matrix (FutureIdx T k) Unit ℝ
  /-- Constant affine offset $m^\pi_{z_{k+1:T}\mid z_{1:k}}$. -/
  offset : EuclideanSpace ℝ (FutureIdx T k)
  /-- Conditional covariance matrix $\Sigma^\pi_{z_{k+1:T}\mid z_{1:k}}$. -/
  cov : Matrix (FutureIdx T k) (FutureIdx T k) ℝ
  /-- Positive definiteness of the conditional covariance. -/
  cov_posDef : cov.PosDef

/-- Combined conditional gain matrix $K^\pi_{z_{k+1:T}\mid z_{1:k}}$ on `PastIdx k`. -/
@[expose] def FutureCondGaussian.fullGain {T k : ℕ} {hk : k ≤ T}
    (fc : FutureCondGaussian T k hk) : Matrix (FutureIdx T k) (PastIdx k) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl i => fc.gainU r i
    | Sum.inr j => if hj : j.val + 1 < k then fc.gainYPrev r ⟨j.val, by omega⟩
      else fc.gainYLast r ()

/-- Defining equation for `FutureCondGaussian.fullGain`. -/
theorem FutureCondGaussian.fullGain_def {T k : ℕ} {hk : k ≤ T} (fc : FutureCondGaussian T k hk) :
    fc.fullGain = Matrix.of fun r c ↦ match c with
      | Sum.inl i => fc.gainU r i
      | Sum.inr j => if hj : j.val + 1 < k then fc.gainYPrev r ⟨j.val, by omega⟩
        else fc.gainYLast r () := rfl

/-- Conditional mean vector $K^\pi_{z_{k+1:T}\mid z_{1:k}} z_{1:k} +
m^\pi_{z_{k+1:T}\mid z_{1:k}}$. -/
@[expose] def FutureCondGaussian.condMean {T k : ℕ} {hk : k ≤ T}
    (fc : FutureCondGaussian T k hk) (zPast : EuclideanSpace ℝ (PastIdx k)) :
    EuclideanSpace ℝ (FutureIdx T k) :=
  fc.fullGain.toEuclideanLin zPast + fc.offset

/-- Defining equation for `FutureCondGaussian.condMean`. -/
theorem FutureCondGaussian.condMean_def {T k : ℕ} {hk : k ≤ T} (fc : FutureCondGaussian T k hk)
    (zPast : EuclideanSpace ℝ (PastIdx k)) :
    fc.condMean zPast = fc.fullGain.toEuclideanLin zPast + fc.offset := rfl

/-- Reindexing equivalence splitting `(Fin T ⊕ Fin T)` into future `(k..T)` and past `(0..k)`. -/
@[expose] def futurePastEquiv {T k : ℕ} (hk : k ≤ T) :
    FutureIdx T k ⊕ PastIdx k ≃ Fin T ⊕ Fin T where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl ⟨k + i.val, by omega⟩
    | Sum.inl (Sum.inr i) => Sum.inr ⟨k + i.val, by omega⟩
    | Sum.inr (Sum.inl j) => Sum.inl (Fin.castLE hk j)
    | Sum.inr (Sum.inr j) => Sum.inr (Fin.castLE hk j)
  invFun
    | Sum.inl t => if ht : t.val < k then Sum.inr (Sum.inl ⟨t.val, ht⟩)
        else Sum.inl (Sum.inl ⟨t.val - k, by omega⟩)
    | Sum.inr t => if ht : t.val < k then Sum.inr (Sum.inr ⟨t.val, ht⟩)
        else Sum.inl (Sum.inr ⟨t.val - k, by omega⟩)
  left_inv
    | Sum.inl (Sum.inl i) => by
        dsimp only; split_ifs with h
        · omega
        · congr 2; apply Fin.ext; dsimp; omega
    | Sum.inl (Sum.inr i) => by
        dsimp only; split_ifs with h
        · omega
        · congr 2; apply Fin.ext; dsimp; omega
    | Sum.inr (Sum.inl j) => by
        dsimp only; split_ifs with h
        · rfl
        · exact absurd j.isLt h
    | Sum.inr (Sum.inr j) => by
        dsimp only; split_ifs with h
        · rfl
        · exact absurd j.isLt h
  right_inv
    | Sum.inl t => by
        dsimp only; split_ifs with ht
        · rfl
        · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | Sum.inr t => by
        dsimp only; split_ifs with ht
        · rfl
        · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

/-- Joint vector reindexed along `futurePastEquiv hk` into `(z_{k+1:T}, z_{1:k})`. -/
@[expose] def futureJointMean {T k : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T)) (hk : k ≤ T) :
    EuclideanSpace ℝ (FutureIdx T k ⊕ PastIdx k) :=
  WithLp.toLp 2 fun a ↦ m (futurePastEquiv hk a)

private def futureJointCov {T k : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ) (hk : k ≤ T) :
    Matrix (FutureIdx T k ⊕ PastIdx k) (FutureIdx T k ⊕ PastIdx k) ℝ :=
  S.submatrix (futurePastEquiv hk) (futurePastEquiv hk)

private lemma posDef_futureJointCov {T k : ℕ}
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) (hk : k ≤ T) :
    (futureJointCov S hk).PosDef :=
  hS.submatrix (futurePastEquiv hk).injective

/-- Extracts the future conditional Gaussian parameters `FutureCondGaussian T k hk` of
$z_{k+1:T} \mid z_{1:k}$ from a nondegenerate joint Gaussian distribution on
`Fin T ⊕ Fin T`. -/
noncomputable def futureCondOfGaussian {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) (k : ℕ) (hk : k ≤ T) :
    FutureCondGaussian T k hk :=
  let mFP := futureJointMean m hk
  let SFP := futureJointCov S hk
  let K := (SFP.submatrix Sum.inl Sum.inr) * ((SFP.submatrix Sum.inr Sum.inr)⁻¹)
  { gainU := fun r i ↦ K r (Sum.inl i)
    gainYPrev := fun r j ↦ K r (Sum.inr ⟨j.val, by omega⟩)
    gainYLast := fun r _ ↦ if hk0 : 0 < k then K r (Sum.inr ⟨k - 1, by omega⟩) else 0
    offset := mFP.gaussianCondMean SFP 0
    cov := SFP.gaussianCondCov
    cov_posDef := posDef_gaussianCondCov (posDef_futureJointCov hS hk) }

private lemma futureCondOfGaussian_fullGain {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) (k : ℕ) (hk : k ≤ T) :
    (futureCondOfGaussian m hS k hk).fullGain =
      (futureJointCov S hk).submatrix Sum.inl Sum.inr *
        ((futureJointCov S hk).submatrix Sum.inr Sum.inr)⁻¹ := by
  ext r (i | j)
  · rfl
  · simp only [FutureCondGaussian.fullGain, futureCondOfGaussian, Matrix.of_apply]
    split_ifs with hj hk0
    · rfl
    · have hj_eq : j = ⟨k - 1, by omega⟩ := by ext; dsimp; have h1 := j.isLt; omega
      rw [hj_eq]
    · omega

private lemma futureCondOfGaussian_condMean {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) (k : ℕ) (hk : k ≤ T)
    (zPast : EuclideanSpace ℝ (PastIdx k)) :
    (futureCondOfGaussian m hS k hk).condMean zPast =
      (futureJointMean m hk).gaussianCondMean (futureJointCov S hk) zPast := by
  have hS₂₂ := posDef_submatrix_inr (posDef_futureJointCov hS hk)
  rw [FutureCondGaussian.condMean_def, futureCondOfGaussian_fullGain,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂]
  have hoff : (futureCondOfGaussian m hS k hk).offset =
      (EuclideanSpace.sumEquivProd (futureJointMean m hk)).1 -
        ((futureJointCov S hk).submatrix Sum.inl Sum.inr *
          ((futureJointCov S hk).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (EuclideanSpace.sumEquivProd (futureJointMean m hk)).2 := by
    change (futureJointMean m hk).gaussianCondMean (futureJointCov S hk) 0 = _
    rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, zero_sub, map_neg, ← sub_eq_add_neg]
  rw [hoff, map_sub]; abel

/-- Future subvector $z_{k+1:T}$ extracted from a joint trajectory `z`. -/
@[expose] def splitFutureVec {T k : ℕ} (hk : k ≤ T) (z : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    EuclideanSpace ℝ (FutureIdx T k) :=
  (EuclideanSpace.sumEquivProd (futureJointMean z hk)).1

/-- Past subvector $z_{1:k}$ extracted from a joint trajectory `z`. -/
@[expose] def splitPastVec {T k : ℕ} (hk : k ≤ T) (z : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    EuclideanSpace ℝ (PastIdx k) :=
  (EuclideanSpace.sumEquivProd (futureJointMean z hk)).2

theorem futureJointMean_def {T k : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T)) (hk : k ≤ T) :
    futureJointMean m hk = WithLp.toLp 2 fun a ↦ m (futurePastEquiv hk a) := rfl

theorem splitFutureVec_def {T k : ℕ} (hk : k ≤ T) (z : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    splitFutureVec hk z = (EuclideanSpace.sumEquivProd (futureJointMean z hk)).1 := rfl

theorem splitPastVec_def {T k : ℕ} (hk : k ≤ T) (z : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    splitPastVec hk z = (EuclideanSpace.sumEquivProd (futureJointMean z hk)).2 := rfl

private lemma marginalCondOfGaussian_eq_of_pfx_eq {n₁ n₂ r : ℕ}
    (m₁ : EuclideanSpace ℝ (Fin n₁)) {S₁ : Matrix (Fin n₁) (Fin n₁) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin n₂)) {S₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hS₂ : S₂.PosDef)
    (hr₁ : r < n₁) (hr₂ : r < n₂)
    (hm : pfxVec m₁ ⟨r, hr₁⟩ = pfxVec m₂ ⟨r, hr₂⟩)
    (hS : pfxCov S₁ ⟨r, hr₁⟩ = pfxCov S₂ ⟨r, hr₂⟩) :
    (∀ s : Fin r,
      (marginalCondOfGaussian m₁ hS₁).gain ⟨r, hr₁⟩ s =
        (marginalCondOfGaussian m₂ hS₂).gain ⟨r, hr₂⟩ s) ∧
    (marginalCondOfGaussian m₁ hS₁).offset ⟨r, hr₁⟩ =
      (marginalCondOfGaussian m₂ hS₂).offset ⟨r, hr₂⟩ ∧
    (marginalCondOfGaussian m₁ hS₁).condVar ⟨r, hr₁⟩ =
      (marginalCondOfGaussian m₂ hS₂).condVar ⟨r, hr₂⟩ := by
  have hgain : ∀ s : Fin r,
      (marginalCondOfGaussian m₁ hS₁).gain ⟨r, hr₁⟩ s =
        (marginalCondOfGaussian m₂ hS₂).gain ⟨r, hr₂⟩ s := fun s ↦ by
    have hg1 := marginalCondOfGaussian_gain m₁ hS₁ ⟨r, hr₁⟩ s
    have hg2 := marginalCondOfGaussian_gain m₂ hS₂ ⟨r, hr₂⟩ s
    change (marginalCondOfGaussian m₁ hS₁).gain ⟨r, hr₁⟩ s =
      ((pfxCov S₁ ⟨r, hr₁⟩).submatrix Sum.inl Sum.inr *
        ((pfxCov S₁ ⟨r, hr₁⟩).submatrix Sum.inr Sum.inr)⁻¹) () s at hg1
    change (marginalCondOfGaussian m₂ hS₂).gain ⟨r, hr₂⟩ s =
      ((pfxCov S₂ ⟨r, hr₂⟩).submatrix Sum.inl Sum.inr *
        ((pfxCov S₂ ⟨r, hr₂⟩).submatrix Sum.inr Sum.inr)⁻¹) () s at hg2
    rw [hg1, hg2, hS]
  refine ⟨hgain, ?_, ?_⟩
  · rw [marginalCondOfGaussian_offset, marginalCondOfGaussian_offset]
    have hm0 : m₁ ⟨r, hr₁⟩ = m₂ ⟨r, hr₂⟩ :=
      congrFun (congrArg WithLp.ofLp (congrArg (fun x ↦ (EuclideanSpace.sumEquivProd x).1) hm)) ()
    have hms : ∀ s : Fin r, m₁ (Fin.castLE hr₁.le s) = m₂ (Fin.castLE hr₂.le s) := fun s ↦
      congrFun (congrArg WithLp.ofLp (congrArg (fun x ↦ (EuclideanSpace.sumEquivProd x).2) hm)) s
    rw [hm0]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hgain s, hms s]
  · have hv1 := marginalCondOfGaussian_condVar m₁ hS₁ ⟨r, hr₁⟩
    have hv2 := marginalCondOfGaussian_condVar m₂ hS₂ ⟨r, hr₂⟩
    change (marginalCondOfGaussian m₁ hS₁).condVar ⟨r, hr₁⟩ =
      (pfxCov S₁ ⟨r, hr₁⟩).gaussianCondCov () () at hv1
    change (marginalCondOfGaussian m₂ hS₂).condVar ⟨r, hr₂⟩ =
      (pfxCov S₂ ⟨r, hr₂⟩).gaussianCondCov () () at hv2
    rw [hv1, hv2, hS]

lemma multivariateGaussianPDFReal_futureCond_eq_prod {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (k : ℕ) (hk : k ≤ T) (z : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    multivariateGaussianPDFReal ((futureCondOfGaussian m hS k hk).condMean (splitPastVec hk z))
        (futureCondOfGaussian m hS k hk).cov (splitFutureVec hk z) =
      ∏ i : Fin (T - k),
        stepUPDF (temporalJointOfGaussian m hS) ⟨k + i.val, by omega⟩
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2 *
        stepYPDF (temporalJointOfGaussian m hS) ⟨k + i.val, by omega⟩
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2 := by
  let mFP := futureJointMean m hk; let SFP := futureJointCov S hk
  have hSFP := posDef_futureJointCov hS hk; let zFP := futureJointMean z hk
  let mPast := (EuclideanSpace.sumEquivProd mFP).2; let SPast := SFP.submatrix Sum.inr Sum.inr
  have hSPast := posDef_submatrix_inr hSFP; let zPast := splitPastVec hk z
  have hsplit := multivariateGaussianPDFReal_eq_mul_gaussianCond mFP hSFP zFP
  have hreidx : multivariateGaussianPDFReal mFP SFP zFP = multivariateGaussianPDFReal m S z := by
    simp only [multivariateGaussianPDFReal_def, Fintype.card_congr (futurePastEquiv hk)]
    have hdet : SFP.det = S.det := by
      simp [SFP, futureJointCov]
    have hquad : ⟪zFP - mFP, SFP⁻¹.toEuclideanLin (zFP - mFP)⟫ =
        ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp (futurePastEquiv hk)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_apply]
      congr 1
      have hinv : SFP⁻¹ = S⁻¹.submatrix (futurePastEquiv hk) (futurePastEquiv hk) := by
        simp [SFP, futureJointCov]
      rw [hinv, ← Equiv.sum_comp (futurePastEquiv hk)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [zFP, mFP, futureJointMean, Matrix.submatrix_apply]
    rw [hdet, hquad]
  rw [hreidx, multivariateGaussianPDFReal_eq_prod_temporalJoint m hS z] at hsplit
  change _ = multivariateGaussianPDFReal mPast SPast zPast * _ at hsplit
  rw [multivariateGaussianPDFReal_eq_prod_temporalJoint mPast hSPast zPast] at hsplit
  simp_rw [← stepUPDF_def, ← stepYPDF_def] at hsplit
  have hidx_eq : ∀ {M : ℕ} (r : Fin (2 * M)) (hr : r.val < 2 * k),
      futurePastEquiv hk (Sum.inr (interleaveEquiv k ⟨r.val, hr⟩)) =
        interleaveEquiv T ⟨r.val, by omega⟩ := by
    intro M r hr
    simp only [interleaveEquiv_apply, futurePastEquiv]
    split_ifs <;> rfl
  have hpast_match : ∀ j : Fin k,
      stepUPDF (temporalJointOfGaussian mPast hSPast) j
          (EuclideanSpace.sumEquivProd zPast).1 (EuclideanSpace.sumEquivProd zPast).2 *
        stepYPDF (temporalJointOfGaussian mPast hSPast) j
          (EuclideanSpace.sumEquivProd zPast).1 (EuclideanSpace.sumEquivProd zPast).2 =
      stepUPDF (temporalJointOfGaussian m hS) (Fin.castLE hk j)
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2 *
        stepYPDF (temporalJointOfGaussian m hS) (Fin.castLE hk j)
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2 := by
    intro j
    have hm_even : pfxVec (interleaveVec mPast) ⟨2 * j.val, by omega⟩ =
        pfxVec (interleaveVec m) ⟨2 * (Fin.castLE hk j).val, by omega⟩ := by
      ext (_ | s)
      · exact congrArg m (hidx_eq (⟨2 * j.val, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg m (hidx_eq (⟨s.val, by omega⟩ : Fin (2 * k)) (by omega))
    have hS_even : pfxCov (interleaveCov SPast) ⟨2 * j.val, by omega⟩ =
        pfxCov (interleaveCov S) ⟨2 * (Fin.castLE hk j).val, by omega⟩ := by
      ext (_ | a) (_ | b)
      · exact congrArg₂ S
          (hidx_eq (⟨2 * j.val, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨2 * j.val, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg₂ S
          (hidx_eq (⟨2 * j.val, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨b.val, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg₂ S
          (hidx_eq (⟨a.val, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨2 * j.val, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg₂ S
          (hidx_eq (⟨a.val, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨b.val, by omega⟩ : Fin (2 * k)) (by omega))
    have hm_odd : pfxVec (interleaveVec mPast) ⟨2 * j.val + 1, by omega⟩ =
        pfxVec (interleaveVec m) ⟨2 * (Fin.castLE hk j).val + 1, by omega⟩ := by
      ext (_ | s)
      · exact congrArg m (hidx_eq (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg m (hidx_eq (⟨s.val, by omega⟩ : Fin (2 * k)) (by omega))
    have hS_odd : pfxCov (interleaveCov SPast) ⟨2 * j.val + 1, by omega⟩ =
        pfxCov (interleaveCov S) ⟨2 * (Fin.castLE hk j).val + 1, by omega⟩ := by
      ext (_ | a) (_ | b)
      · exact congrArg₂ S
          (hidx_eq (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg₂ S
          (hidx_eq (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨b.val, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg₂ S
          (hidx_eq (⟨a.val, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) (by omega))
      · exact congrArg₂ S
          (hidx_eq (⟨a.val, by omega⟩ : Fin (2 * k)) (by omega))
          (hidx_eq (⟨b.val, by omega⟩ : Fin (2 * k)) (by omega))
    obtain ⟨hgain_even, _, hvar_even⟩ := marginalCondOfGaussian_eq_of_pfx_eq
      (interleaveVec mPast) (posDef_interleaveCov hSPast)
      (interleaveVec m) (posDef_interleaveCov hS)
      (by omega) (by omega) hm_even hS_even
    obtain ⟨hgain_odd, _, hvar_odd⟩ := marginalCondOfGaussian_eq_of_pfx_eq
      (interleaveVec mPast) (posDef_interleaveCov hSPast)
      (interleaveVec m) (posDef_interleaveCov hS)
      (by omega) (by omega) hm_odd hS_odd
    congr 1
    · simp only [stepUPDF_def]
      have hv : (⟨(temporalJointOfGaussian mPast hSPast).varU j,
          ((temporalJointOfGaussian mPast hSPast).varU_pos j).le⟩ : ℝ≥0) =
          ⟨(temporalJointOfGaussian m hS).varU (Fin.castLE hk j),
            ((temporalJointOfGaussian m hS).varU_pos (Fin.castLE hk j)).le⟩ :=
        Subtype.ext hvar_even
      rw [hv]; congr 1
      rw [temporalJointOfGaussian_def, temporalJointOfGaussian_def]
      dsimp only
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hgain_even]; rfl
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hgain_even]; rfl
    · simp only [stepYPDF_def]
      have hv : (⟨(temporalJointOfGaussian mPast hSPast).varY j,
          ((temporalJointOfGaussian mPast hSPast).varY_pos j).le⟩ : ℝ≥0) =
          ⟨(temporalJointOfGaussian m hS).varY (Fin.castLE hk j),
            ((temporalJointOfGaussian m hS).varY_pos (Fin.castLE hk j)).le⟩ :=
        Subtype.ext hvar_odd
      rw [hv]; congr 1
      rw [temporalJointOfGaussian_def, temporalJointOfGaussian_def]
      dsimp only
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hgain_odd]; rfl
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hgain_odd]; rfl
  let eSplit : Fin k ⊕ Fin (T - k) ≃ Fin T :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hk))
  have hprod_split :
      (∏ t : Fin T,
        stepUPDF (temporalJointOfGaussian m hS) t
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2 *
        stepYPDF (temporalJointOfGaussian m hS) t
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2) =
      (∏ j : Fin k,
        stepUPDF (temporalJointOfGaussian mPast hSPast) j
          (EuclideanSpace.sumEquivProd zPast).1 (EuclideanSpace.sumEquivProd zPast).2 *
        stepYPDF (temporalJointOfGaussian mPast hSPast) j
          (EuclideanSpace.sumEquivProd zPast).1 (EuclideanSpace.sumEquivProd zPast).2) *
      (∏ i : Fin (T - k),
        stepUPDF (temporalJointOfGaussian m hS) ⟨k + i.val, by omega⟩
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2 *
        stepYPDF (temporalJointOfGaussian m hS) ⟨k + i.val, by omega⟩
          (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2) := by
    rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have he : eSplit (Sum.inl j) = Fin.castLE hk j := by ext; simp [eSplit]
    dsimp only [eSplit] at he
    rw [he]; exact (hpast_match j).symm
  have hpos_past : 0 <
      ∏ j : Fin k,
        stepUPDF (temporalJointOfGaussian mPast hSPast) j
          (EuclideanSpace.sumEquivProd zPast).1 (EuclideanSpace.sumEquivProd zPast).2 *
        stepYPDF (temporalJointOfGaussian mPast hSPast) j
          (EuclideanSpace.sumEquivProd zPast).1 (EuclideanSpace.sumEquivProd zPast).2 := by
    have hpos := multivariateGaussianPDFReal_pos hSPast.det_pos mPast zPast
    rw [multivariateGaussianPDFReal_eq_prod_temporalJoint mPast hSPast zPast] at hpos
    simp_rw [← stepUPDF_def, ← stepYPDF_def] at hpos
    exact hpos
  rw [hprod_split] at hsplit; rw [futureCondOfGaussian_condMean]
  exact mul_left_cancel₀ hpos_past.ne' hsplit.symm

private lemma gaussianPDFReal_eq_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (h : ∀ x, multivariateGaussianPDFReal m₁ S₁ x = multivariateGaussianPDFReal m₂ S₂ x) :
    m₁ = m₂ ∧ S₁ = S₂ := by
  have hlog : ∀ x, Real.log (S₂.det / S₁.det) -
      ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ + ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ = 0 := by
    intro x; have hx := congrArg Real.log (h x)
    have hdet₁ := hS₁.det_pos; have hdet₂ := hS₂.det_pos
    simp only [multivariateGaussianPDFReal_def] at hx
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₁ _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₂ _).ne',
      Real.log_rpow hdet₁, Real.log_rpow hdet₂, Real.log_exp, Real.log_exp] at hx
    rw [Real.log_div hdet₂.ne' hdet₁.ne']
    linarith
  have hquad_nonneg : ∀ {A : Matrix ι ι ℝ} (_ : A.PosDef) (w : EuclideanSpace ℝ ι),
      0 ≤ ⟪w, A⁻¹.toEuclideanLin w⟫ := by
    intro A hA w
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    change 0 ≤ ∑ i, (A⁻¹.toEuclideanLin w).ofLp i * w.ofLp i
    simp_rw [toEuclideanLin_ofLp_apply, mul_comm _ (w.ofLp _)]
    simpa [dotProduct, Matrix.mulVec, mul_comm] using hA.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h1 := hlog m₁; have h2 := hlog m₂
  simp only [sub_self, map_zero, inner_zero_right, sub_zero, add_zero] at h1 h2
  have hq1 := hquad_nonneg hS₂ (m₁ - m₂); have hq2 := hquad_nonneg hS₁ (m₂ - m₁)
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have hv : (fun i : ι ↦ (m₁ - m₂).ofLp i) ≠ 0 :=
      fun h0 ↦ hne (sub_eq_zero.mp (PiLp.ext fun i ↦ congrFun h0 i))
    have hpos : 0 < ⟪m₁ - m₂, S₂⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      change 0 < ∑ i, (S₂⁻¹.toEuclideanLin (m₁ - m₂)).ofLp i * (m₁ - m₂).ofLp i
      simp_rw [toEuclideanLin_ofLp_apply, mul_comm _ ((m₁ - m₂).ofLp _)]
      simpa [dotProduct, Matrix.mulVec, mul_comm] using hS₂.inv.dotProduct_mulVec_pos hv
    linarith
  subst hm_eq
  have hdet_log : Real.log (S₂.det / S₁.det) = 0 := by linarith
  have hquad_eq : ∀ v : EuclideanSpace ℝ ι,
      ⟪v, S₁⁻¹.toEuclideanLin v⟫ = ⟪v, S₂⁻¹.toEuclideanLin v⟫ := fun v ↦ by
    have hv := hlog (m₁ + v); simp only [add_sub_cancel_left, hdet_log, zero_sub] at hv; linarith
  have hsym₁ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₁.inv.isHermitian
  have hsym₂ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₂.inv.isHermitian
  have hbilin : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, S₁⁻¹.toEuclideanLin v⟫ = ⟪u, S₂⁻¹.toEuclideanLin v⟫ := fun u v ↦ by
    have h1' := hquad_eq (u + v); have h2' := hquad_eq u; have h3' := hquad_eq v
    have hc1 := (hsym₁ v u).symm.trans (real_inner_comm _ _)
    have hc2 := (hsym₂ v u).symm.trans (real_inner_comm _ _)
    simp only [map_add, inner_add_left, inner_add_right, hc1, hc2] at h1'; linarith
  have hinv_eq : S₁⁻¹ = S₂⁻¹ := by
    ext i j
    have hb := hbilin (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have happly (A : Matrix ι ι ℝ) :
        ⟪EuclideanSpace.single i 1, A.toEuclideanLin (EuclideanSpace.single j 1)⟫ = A i j := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      change ∑ r, (A.toEuclideanLin (EuclideanSpace.single j 1)).ofLp r *
        (EuclideanSpace.single i 1).ofLp r = A i j
      simp [EuclideanSpace.single, toEuclideanLin_ofLp_apply]
    rwa [happly S₁⁻¹, happly S₂⁻¹] at hb
  have h1 : S₁ = S₁⁻¹⁻¹ :=
    (Matrix.nonsing_inv_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')).symm
  have h2 : S₂ = S₂⁻¹⁻¹ :=
    (Matrix.nonsing_inv_nonsing_inv S₂ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne')).symm
  exact ⟨rfl, by rw [h1, h2, hinv_eq]⟩

lemma futureCondOfGaussian_eq_of_suffix_eq {T : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S₁ S₂ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (k : ℕ) (hk : k ≤ T)
    (hsuff : ∀ t : Fin T, k ≤ t.val →
      (temporalJointOfGaussian m₁ hS₁).gainUU t = (temporalJointOfGaussian m₂ hS₂).gainUU t ∧
      (temporalJointOfGaussian m₁ hS₁).gainUY t = (temporalJointOfGaussian m₂ hS₂).gainUY t ∧
      (temporalJointOfGaussian m₁ hS₁).offsetU t = (temporalJointOfGaussian m₂ hS₂).offsetU t ∧
      (temporalJointOfGaussian m₁ hS₁).varU t = (temporalJointOfGaussian m₂ hS₂).varU t ∧
      (temporalJointOfGaussian m₁ hS₁).gainYU t = (temporalJointOfGaussian m₂ hS₂).gainYU t ∧
      (temporalJointOfGaussian m₁ hS₁).gainYY t = (temporalJointOfGaussian m₂ hS₂).gainYY t ∧
      (temporalJointOfGaussian m₁ hS₁).offsetY t = (temporalJointOfGaussian m₂ hS₂).offsetY t ∧
      (temporalJointOfGaussian m₁ hS₁).varY t = (temporalJointOfGaussian m₂ hS₂).varY t) :
    futureCondOfGaussian m₁ hS₁ k hk = futureCondOfGaussian m₂ hS₂ k hk := by
  let fc₁ := futureCondOfGaussian m₁ hS₁ k hk; let fc₂ := futureCondOfGaussian m₂ hS₂ k hk
  have hpdf_eq : ∀ (zPast : EuclideanSpace ℝ (PastIdx k))
      (zFut : EuclideanSpace ℝ (FutureIdx T k)),
      multivariateGaussianPDFReal (fc₁.condMean zPast) fc₁.cov zFut =
        multivariateGaussianPDFReal (fc₂.condMean zPast) fc₂.cov zFut := by
    intro zPast zFut
    let z : EuclideanSpace ℝ (Fin T ⊕ Fin T) := WithLp.toLp 2 fun x ↦
      (EuclideanSpace.sumEquivProd.symm (zFut, zPast)) ((futurePastEquiv hk).symm x)
    have hzp : splitPastVec hk z = zPast := by
      ext (i | j) <;> simp [splitPastVec, futureJointMean, z]
    have hzf : splitFutureVec hk z = zFut := by
      ext (i | j) <;> simp [splitFutureVec, futureJointMean, z]
    rw [← hzp, ← hzf,
      multivariateGaussianPDFReal_futureCond_eq_prod m₁ hS₁ k hk z,
      multivariateGaussianPDFReal_futureCond_eq_prod m₂ hS₂ k hk z]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsuff ⟨k + i.val, by omega⟩ (by simp)
    congr 1
    · simp only [stepUPDF_def]
      have hv : (⟨(temporalJointOfGaussian m₁ hS₁).varU ⟨k + i.val, by omega⟩,
          ((temporalJointOfGaussian m₁ hS₁).varU_pos _).le⟩ : ℝ≥0) =
          ⟨(temporalJointOfGaussian m₂ hS₂).varU ⟨k + i.val, by omega⟩,
            ((temporalJointOfGaussian m₂ hS₂).varU_pos _).le⟩ := Subtype.ext h4
      rw [hv, h1, h2, h3]
    · simp only [stepYPDF_def]
      have hv : (⟨(temporalJointOfGaussian m₁ hS₁).varY ⟨k + i.val, by omega⟩,
          ((temporalJointOfGaussian m₁ hS₁).varY_pos _).le⟩ : ℝ≥0) =
          ⟨(temporalJointOfGaussian m₂ hS₂).varY ⟨k + i.val, by omega⟩,
            ((temporalJointOfGaussian m₂ hS₂).varY_pos _).le⟩ := Subtype.ext h8
      rw [hv, h5, h6, h7]
  have hcov_eq := (gaussianPDFReal_eq_of_forall fc₁.cov_posDef fc₂.cov_posDef (hpdf_eq 0)).2
  have hmean_eq : ∀ zPast, fc₁.condMean zPast = fc₂.condMean zPast := fun zPast ↦
    (gaussianPDFReal_eq_of_forall fc₁.cov_posDef fc₂.cov_posDef (hpdf_eq zPast)).1
  have hoff_eq : fc₁.offset = fc₂.offset := by
    have h0 := hmean_eq 0; simpa [FutureCondGaussian.condMean] using h0
  have hgain_eq : fc₁.fullGain = fc₂.fullGain := by
    ext r c
    have hc := congrFun (congrArg WithLp.ofLp (hmean_eq (EuclideanSpace.single c 1))) r
    simp only [FutureCondGaussian.condMean, PiLp.add_apply, hoff_eq] at hc
    change (fc₁.fullGain.toEuclideanLin (EuclideanSpace.single c 1)).ofLp r + fc₂.offset.ofLp r =
      (fc₂.fullGain.toEuclideanLin (EuclideanSpace.single c 1)).ofLp r + fc₂.offset.ofLp r at hc
    simp [EuclideanSpace.single, toEuclideanLin_ofLp_apply] at hc; linarith
  ext r c
  · exact congrFun (congrFun hgain_eq r) (Sum.inl c)
  · have h := congrFun (congrFun hgain_eq r) (Sum.inr ⟨c.val, by have := c.isLt; omega⟩)
    have hc : c.val + 1 < k := by have := c.isLt; omega
    dsimp only [FutureCondGaussian.fullGain, Matrix.of_apply] at h
    rw [dite_eq_left hc, dite_eq_left hc] at h
    exact h
  · by_cases hk0 : 0 < k
    · have h := congrFun (congrFun hgain_eq r) (Sum.inr ⟨k - 1, by omega⟩)
      have hc : ¬ ((k - 1) + 1 < k) := by omega
      dsimp only [FutureCondGaussian.fullGain, Matrix.of_apply] at h
      rw [dite_eq_right hc, dite_eq_right hc] at h
      exact h
    · dsimp only [futureCondOfGaussian]
      rw [dite_eq_right hk0, dite_eq_right hk0]
  · exact congrFun (congrArg WithLp.ofLp hoff_eq) r
  · exact congrFun (congrFun hcov_eq r) c

end FutureConditional

end Papers.arxiv_2604_01406

end

end

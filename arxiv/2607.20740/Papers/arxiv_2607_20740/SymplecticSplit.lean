module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20740.HighResEnergyStorage
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Symplectic Splitting and Sub-Factor Pull-Back/Push-Forward Operators

This module formalizes the differential-geometric splitting identities of Section 4.3 of Kaja Krhac
and Frederic P. Schuller, *High-resolution decomposition of canonical Hamiltonian systems*
(`arXiv:2607.20740v1`, `eqs. 768, 773, 823–833`):

1. **`$N$`-fold Liouville and canonical symplectic form splitting**:
   `mpullback_cotangentBundleSplit_sum_liouvilleForm` (`eq. 773`) and
   `mpullback_cotangentBundleSplit_sum_symplecticForm` (`eq. 768`).
2. **Split evaluation of the canonical symplectic form**:
   `canonicalSymplecticForm_merge_eq_sum` (`eqs. 823–833`).
3. **Sub-factor covector pull-back and tangent push-forward operators**:
   `subFactorCovectorPullback`, `subFactorTangentPushforward`, rank-one singleton identities
   `subFactorTangentPushforward_singleton` and `sum_subFactorTangentPushforward_singleton`, and
   `singleFactorFlow`.

## Main declarations

- `Papers.«arxiv-2607.20740».mpullback_cotangentBundleSplit_sum_liouvilleForm`,
  `Papers.«arxiv-2607.20740».mpullback_cotangentBundleSplit_sum_symplecticForm`,
  `Papers.«arxiv-2607.20740».canonicalSymplecticForm_merge_eq_sum`.
- `Papers.«arxiv-2607.20740».subFactorCovectorPullback`,
  `Papers.«arxiv-2607.20740».subFactorTangentPushforward`,
  `Papers.«arxiv-2607.20740».rankOneMultiIndex`,
  `Papers.«arxiv-2607.20740».rankOneTotalIndex`,
  `Papers.«arxiv-2607.20740».singleFactorFlow`.

## Source correspondence

- `main.tex`: Section 4.3 (`\label{bigandsmallomega}`,
  `\label{canoneform}`).
-/

@[expose] public section

noncomputable section

open Bundle Finset Manifold TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2607_20740

section SymplecticSplit

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]
  [∀ n, IsManifold (I n) ∞ (Q n)]

private lemma mpullback_sum_apply {E' H' M' E'' H'' M'' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
    [IsManifold I' 2 M'] [IsManifold I'' 2 M'']
    {k : ℕ} {f : M' → M''} (hf : ContMDiff I' I'' ∞ f)
    {ι : Type*} (s : Finset ι) (η : ι → SmoothForm I'' M'' ℝ k)
    (z : M') (v : Fin k → TangentSpace I' z) :
    (SmoothForm.mpullback f hf (∑ i ∈ s, η i)).1 z v =
      ∑ i ∈ s, (SmoothForm.mpullback f hf (η i)).1 z v := by
  have hsum : (∑ i ∈ s, η i).1 = ∑ i ∈ s, (η i).1 := by
    induction s using Finset.cons_induction_on with
    | empty => rfl
    | @cons a s' ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      rfl
  simp only [SmoothForm.mpullback_apply, hsum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]

/-- **$N$-fold Liouville form splitting (`eq. 773`)**:
`(S^{Q\times})^* \big(\sum_{n=1}^N (s^{T^*Q}_n)^* \pi_n^*\big) = \Pi^*`. -/
theorem mpullback_cotangentBundleSplit_sum_liouvilleForm :
    SmoothForm.mpullback (cotangentBundleSplit I Q) (contMDiff_cotangentBundleSplit I Q)
        (∑ n : Fin N,
          SmoothForm.mpullback (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
              (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (canonicalLiouvilleForm (I n) (Q n))) =
      canonicalLiouvilleForm (totalConfigModel I) (TotalConfig Q) := by
  have : IsManifold (splitPhaseModel I) ∞ (SplitPhaseSpace I Q) := TauCeti.instIsManifoldPi
  apply Subtype.ext
  funext z
  ext v
  rw [mpullback_sum_apply]
  simp only [SmoothForm.mpullback_apply, canonicalLiouvilleForm_def,
    CotangentBundle.liouvilleForm_apply]
  have hterm : ∀ n : Fin N,
      (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n
        (cotangentBundleSplit I Q z)).2
        (mfderiv (cotangentModel (I n)) (I n)
          (π (E n →L[ℝ] ℝ) (fun x : Q n ↦ TangentSpace (I n) x →L[ℝ] ℝ))
          (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n
            (cotangentBundleSplit I Q z))
          (mfderiv (splitPhaseModel I) (cotangentModel (I n))
            (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (cotangentBundleSplit I Q z)
            (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
              (cotangentBundleSplit I Q) z (v 0)))) =
      z.2 ((mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge Q n z.proj ∘ pointSplitSingle Q n) z.proj
        (mfderiv (cotangentModel (totalConfigModel I)) (ModelWithCorners.pi I)
          (π ((∀ m : Fin N, E m) →L[ℝ] ℝ)
            (fun x : TotalConfig Q ↦ TangentSpace (ModelWithCorners.pi I) x →L[ℝ] ℝ))
          z (v 0)) : ∀ m : Fin N, E m)) := by
    intro n
    have hπn : MDifferentiableAt (cotangentModel (I n)) (I n)
        (π (E n →L[ℝ] ℝ) (fun x : Q n ↦ TangentSpace (I n) x →L[ℝ] ℝ))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n
          (cotangentBundleSplit I Q z)) :=
      (contMDiff_proj (IB := I n) (F := E n →L[ℝ] ℝ) (n := ∞)
        (fun x : Q n ↦ TangentSpace (I n) x →L[ℝ] ℝ)).mdifferentiable (by simp) _
    have hs : MDifferentiableAt (splitPhaseModel I) (cotangentModel (I n))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
        (cotangentBundleSplit I Q z) :=
      (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) n (k := ∞)).mdifferentiable (by simp) _
    have hS : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
        (cotangentBundleSplit I Q) z :=
      (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) z
    have hπ : MDifferentiableAt (cotangentModel (totalConfigModel I)) (totalConfigModel I)
        (π ((∀ m : Fin N, E m) →L[ℝ] ℝ)
          (fun x : TotalConfig Q ↦ TangentSpace (totalConfigModel I) x →L[ℝ] ℝ)) z :=
      (contMDiff_proj (IB := totalConfigModel I) (F := (∀ m : Fin N, E m) →L[ℝ] ℝ) (n := ∞)
        (fun x : TotalConfig Q ↦ TangentSpace (totalConfigModel I) x →L[ℝ] ℝ)).mdifferentiable
        (by simp) z
    have hsn : MDifferentiableAt (totalConfigModel I) (I n)
        (pointSplitSingle Q n) z.proj :=
      (contMDiff_pointSplitSingle I Q n (k := ∞)).mdifferentiable (by simp) _
    have hmn : MDifferentiableAt (I n) (totalConfigModel I)
        (pointMerge Q n z.proj) (z.proj n) :=
      (contMDiff_pointMerge I Q n z.proj (k := ∞)).mdifferentiable (by simp) _
    have hcov :
        ((π (E n →L[ℝ] ℝ) (fun x : Q n ↦ TangentSpace (I n) x →L[ℝ] ℝ) ∘
          pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n) ∘
          cotangentBundleSplit I Q) =
        pointSplitSingle Q n ∘
          π ((∀ m : Fin N, E m) →L[ℝ] ℝ)
            (fun x : TotalConfig Q ↦ TangentSpace (totalConfigModel I) x →L[ℝ] ℝ) :=
      rfl
    have hdiff_eq :
        mfderiv (cotangentModel (I n)) (I n)
          (π (E n →L[ℝ] ℝ) (fun x : Q n ↦ TangentSpace (I n) x →L[ℝ] ℝ))
          (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n
            (cotangentBundleSplit I Q z))
          (mfderiv (splitPhaseModel I) (cotangentModel (I n))
            (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (cotangentBundleSplit I Q z)
            (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
              (cotangentBundleSplit I Q) z (v 0))) =
        mfderiv (totalConfigModel I) (I n) (pointSplitSingle Q n) z.proj
          (mfderiv (cotangentModel (totalConfigModel I)) (totalConfigModel I)
            (π ((∀ m : Fin N, E m) →L[ℝ] ℝ)
              (fun x : TotalConfig Q ↦ TangentSpace (totalConfigModel I) x →L[ℝ] ℝ))
            z (v 0)) := by
      have hc1 := mfderiv_comp_apply (cotangentBundleSplit I Q z) hπn hs
        (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
          (cotangentBundleSplit I Q) z (v 0))
      have hc2 := mfderiv_comp_apply z (hπn.comp (cotangentBundleSplit I Q z) hs) hS (v 0)
      rw [← hc1, ← hc2, hcov, mfderiv_comp_apply z hsn hπ]
    rw [hdiff_eq, mfderiv_comp_apply z.proj hmn hsn, mfderiv_pointMerge]
    rfl
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
  exact sum_cotangentPullback_pointMerge_comp_pointSplitSingle I Q (fun _ ↦ z.proj) z.proj z.2 _

private lemma mpullback_pointSplitSingle_symplecticForm_apply
    [IsManifold (splitPhaseModel I) 2 (SplitPhaseSpace I Q)]
    (n : Fin N) (z : SplitPhaseSpace I Q)
    (v : Fin 2 → TangentSpace (splitPhaseModel I) z) :
    (SmoothForm.mpullback (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
      (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) n)
      (canonicalSymplecticForm (I n) (Q n))).1 z v =
    -(mextDerivₗ (splitPhaseModel I) 1
      (SmoothForm.mpullback (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
        (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
          (fun m ↦ CotangentBundle (I m) (Q m)) n)
        (canonicalLiouvilleForm (I n) (Q n)))).1 z v := by
  rw [SmoothForm.mextDerivₗ_mpullback]
  simp only [SmoothForm.mpullback_apply, canonicalSymplecticForm_def, canonicalLiouvilleForm_def,
    CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
  rfl

/-- **$N$-fold canonical symplectic form splitting (`eq. 768`)**:
`(S^{Q\times})^* \big(\sum_{n=1}^N (s^{T^*Q}_n)^* \omega_n\big) = \Omega`. -/
theorem mpullback_cotangentBundleSplit_sum_symplecticForm :
    SmoothForm.mpullback (cotangentBundleSplit I Q) (contMDiff_cotangentBundleSplit I Q)
        (∑ n : Fin N,
          SmoothForm.mpullback (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
              (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (canonicalSymplecticForm (I n) (Q n))) =
      canonicalSymplecticForm (totalConfigModel I) (TotalConfig Q) := by
  have : IsManifold (splitPhaseModel I) 2 (SplitPhaseSpace I Q) := TauCeti.instIsManifoldPi
  have hd := congrArg (mextDerivₗ (cotangentModel (totalConfigModel I)) 1)
    (mpullback_cotangentBundleSplit_sum_liouvilleForm I Q)
  rw [SmoothForm.mextDerivₗ_mpullback, map_sum] at hd
  apply Subtype.ext
  funext z
  ext v
  have hd_eval := congrArg Neg.neg (congrFun (congrArg Subtype.val hd) z)
  have hd_v := DFunLike.congr_fun hd_eval v
  rw [mpullback_sum_apply]
  have h1 :
      (∑ n : Fin N,
        (SmoothForm.mpullback (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
          (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
            (fun m ↦ CotangentBundle (I m) (Q m)) n)
          (canonicalSymplecticForm (I n) (Q n))).1
          (cotangentBundleSplit I Q z)
          (fun j ↦ mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
            (cotangentBundleSplit I Q) z (v j))) =
      -(∑ n : Fin N,
        (mextDerivₗ (splitPhaseModel I) 1
          (SmoothForm.mpullback (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
              (fun m ↦ CotangentBundle (I m) (Q m)) n)
            (canonicalLiouvilleForm (I n) (Q n)))).1
          (cotangentBundleSplit I Q z)
          (fun j ↦ mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
            (cotangentBundleSplit I Q) z (v j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact mpullback_pointSplitSingle_symplecticForm_apply I Q n (cotangentBundleSplit I Q z) _
  rw [ContinuousAlternatingMap.neg_apply, mpullback_sum_apply] at hd_v
  simp only [SmoothForm.mpullback_apply] at h1 hd_v ⊢
  rw [h1]
  refine hd_v.trans ?_
  rw [canonicalSymplecticForm_def, canonicalLiouvilleForm_def,
    CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
  rfl

/-- **Split evaluation of the canonical symplectic form (`eq. 768` & `eqs. 823–833`)**:
`\Omega_{M^{Q\times}(z)}(M^{Q\times}_* M^{T^*Q}_\times(A), M^{Q\times}_* M^{T^*Q}_\times(B))`
`= \sum_{n=1}^N \omega_{n, z_n}(A_n, B_n)`. -/
theorem canonicalSymplecticForm_merge_eq_sum (z : SplitPhaseSpace I Q)
    (A B : ∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n)) :
    (canonicalSymplecticForm (totalConfigModel I) (TotalConfig Q)).bilinFormAt
        (cotangentBundleMerge I Q z)
        (mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
          (cotangentBundleMerge I Q) z
          (mergeTangentPushforward (fun n ↦ cotangentModel (I n))
            (fun n ↦ CotangentBundle (I n) (Q n)) z A))
        (mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
          (cotangentBundleMerge I Q) z
          (mergeTangentPushforward (fun n ↦ cotangentModel (I n))
            (fun n ↦ CotangentBundle (I n) (Q n)) z B)) =
      ∑ n : Fin N,
        (canonicalSymplecticForm (I n) (Q n)).bilinFormAt (z n) (A n) (B n) := by
  have : IsManifold (splitPhaseModel I) ∞ (SplitPhaseSpace I Q) := TauCeti.instIsManifoldPi
  let w := cotangentBundleMerge I Q z
  have hS_inv : cotangentBundleSplit I Q w = z := cotangentBundleSplit_cotangentBundleMerge I Q z
  have hS_diff : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) w
  have hM_diff : MDifferentiableAt (splitPhaseModel I) (cotangentModel (totalConfigModel I))
      (cotangentBundleMerge I Q) z :=
    (contMDiff_cotangentBundleMerge I Q).mdifferentiable (by simp) z
  have hSM_id : ∀ v : TangentSpace (splitPhaseModel I) z,
      mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
        (cotangentBundleSplit I Q) w
        (mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
          (cotangentBundleMerge I Q) z v) = v := by
    intro v
    have hcomp : cotangentBundleSplit I Q ∘ cotangentBundleMerge I Q = id :=
      funext (cotangentBundleSplit_cotangentBundleMerge I Q)
    have h1 := mfderiv_comp_apply z hS_diff hM_diff v
    rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  have hform := congrFun (congrArg Subtype.val
    (mpullback_cotangentBundleSplit_sum_symplecticForm I Q)) w
  let vA := mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
    (cotangentBundleMerge I Q) z
    (mergeTangentPushforward (fun n ↦ cotangentModel (I n))
      (fun n ↦ CotangentBundle (I n) (Q n)) z A)
  let vB := mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
    (cotangentBundleMerge I Q) z
    (mergeTangentPushforward (fun n ↦ cotangentModel (I n))
      (fun n ↦ CotangentBundle (I n) (Q n)) z B)
  have heval := DFunLike.congr_fun hform ![vA, vB]
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  have hco : (canonicalSymplecticForm (totalConfigModel I) (TotalConfig Q)).1
      (cotangentBundleMerge I Q z) ![vA, vB] =
      (canonicalSymplecticForm (totalConfigModel I) (TotalConfig Q)).1 w ![vA, vB] := rfl
  rw [hco, ← heval, mpullback_sum_apply]
  simp only [SmoothForm.mpullback_apply, SmoothForm.bilinFormAt_apply,
    SmoothBundleForm.eval₂_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hvA_n :
      mfderiv (splitPhaseModel I) (cotangentModel (I n))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
        (cotangentBundleSplit I Q w)
        (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
          (cotangentBundleSplit I Q) w vA) = A n := by
    have h1 := hSM_id (mergeTangentPushforward (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) z A)
    have h2 : mfderiv (splitPhaseModel I) (cotangentModel (I n))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n) z
        (mergeTangentPushforward (fun m ↦ cotangentModel (I m))
          (fun m ↦ CotangentBundle (I m) (Q m)) z A) = A n := by
      have h2' := congrFun (splitTangentPushforward_mergeTangentPushforward
        (fun m ↦ cotangentModel (I m)) (fun m ↦ CotangentBundle (I m) (Q m)) z A) n
      rw [splitTangentPushforward_apply, tangentPiProj_apply] at h2'
      rw [mfderiv_pointSplitSingle]
      exact h2'
    generalize hx : mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w vA = x
    rw [hx] at h1
    generalize cotangentBundleSplit I Q w = z' at hS_inv x h1 ⊢
    cases hS_inv
    rw [h1]
    exact h2
  have hvB_n :
      mfderiv (splitPhaseModel I) (cotangentModel (I n))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
        (cotangentBundleSplit I Q w)
        (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
          (cotangentBundleSplit I Q) w vB) = B n := by
    have h1 := hSM_id (mergeTangentPushforward (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) z B)
    have h2 : mfderiv (splitPhaseModel I) (cotangentModel (I n))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n) z
        (mergeTangentPushforward (fun m ↦ cotangentModel (I m))
          (fun m ↦ CotangentBundle (I m) (Q m)) z B) = B n := by
      have h2' := congrFun (splitTangentPushforward_mergeTangentPushforward
        (fun m ↦ cotangentModel (I m)) (fun m ↦ CotangentBundle (I m) (Q m)) z B) n
      rw [splitTangentPushforward_apply, tangentPiProj_apply] at h2'
      rw [mfderiv_pointSplitSingle]
      exact h2'
    generalize hx : mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w vB = x
    rw [hx] at h1
    generalize cotangentBundleSplit I Q w = z' at hS_inv x h1 ⊢
    cases hS_inv
    rw [h1]
    exact h2
  have hpt_n : pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n
      (cotangentBundleSplit I Q w) = z n :=
    congrFun hS_inv n
  generalize pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n
    (cotangentBundleSplit I Q w) = zn at hpt_n hvA_n hvB_n ⊢
  cases hpt_n
  congr 1
  funext i
  fin_cases i
  · exact hvA_n
  · exact hvB_n

/-! ### Sub-factor covector pull-backs, tangent push-forwards, and rank-one singletons -/

/-- Pullback of a covector
`e_\alpha \in T^*_{s^{T^*Q}_{\alpha}(z)}(T^*Q_{i_1}\times\dots\times T^*Q_{i_r})`
along
`s^{T^*Q}_{\alpha} \circ m^{T^*Q}_n(\overline{z}) : T^*Q_n \to`
`T^*Q_{i_1}\times\dots\times T^*Q_{i_r}`. -/
def subFactorCovectorPullback (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N)
    (e : TangentSpace (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i z) →L[ℝ] ℝ) :
    TangentSpace (cotangentModel (I n)) (z n) →L[ℝ] ℝ :=
  e ∘L mfderiv (cotangentModel (I n)) (subPhaseModel I i)
    (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
      pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)

theorem subFactorCovectorPullback_def (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N)
    (e : TangentSpace (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i z) →L[ℝ] ℝ) :
    subFactorCovectorPullback I Q z i n e =
      e ∘L mfderiv (cotangentModel (I n)) (subPhaseModel I i)
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
          pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n) :=
  rfl

/-- Push-forward of a tangent vector `f_n \in T_{z_n}(T^*Q_n)` along
`s^{T^*Q}_{\alpha} \circ m^{T^*Q}_n(\overline{z})`. -/
def subFactorTangentPushforward (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N) (fn : TangentSpace (cotangentModel (I n)) (z n)) :
    TangentSpace (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i z) :=
  mfderiv (cotangentModel (I n)) (subPhaseModel I i)
    (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
      pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n) fn

theorem subFactorTangentPushforward_def (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N) (fn : TangentSpace (cotangentModel (I n)) (z n)) :
    subFactorTangentPushforward I Q z i n fn =
      mfderiv (cotangentModel (I n)) (subPhaseModel I i)
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
          pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n) fn :=
  rfl

theorem subFactorCovectorPullback_apply (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N)
    (e : TangentSpace (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i z) →L[ℝ] ℝ)
    (fn : TangentSpace (cotangentModel (I n)) (z n)) :
    subFactorCovectorPullback I Q z i n e fn = e (subFactorTangentPushforward I Q z i n fn) :=
  rfl

/-- Rank-`1` multi-index selecting the single coordinate `n : Fin N`. -/
abbrev rankOneMultiIndex {N : ℕ} (n : Fin N) : MultiIndex N 1 :=
  ⟨fun _ : Fin 1 ↦ n, fun a b h ↦ by
    fin_cases a
    fin_cases b
    exact absurd rfl (ne_of_lt h)⟩

/-- For `r = 1` (`\alpha = \mathrm{rankOneMultiIndex}\ n`), `subFactorTangentPushforward` is
`f_n` when `m = n` and `0` when `m \ne n`. -/
theorem subFactorTangentPushforward_singleton (z : SplitPhaseSpace I Q) (n m : Fin N)
    (fm : TangentSpace (cotangentModel (I m)) (z m)) :
    subFactorTangentPushforward I Q z (rankOneMultiIndex n) m fm =
      fun _ : Fin 1 ↦ if h : (rankOneMultiIndex n).1 0 = m then h ▸ fm else 0 := by
  funext a
  fin_cases a
  exact mfderiv_pointSplit_comp_pointMerge_apply (fun k ↦ cotangentModel (I k))
    (fun k ↦ CotangentBundle (I k) (Q k)) (rankOneMultiIndex n) m z (z m) fm
    ⟨0, Nat.zero_lt_one⟩

/-- For `r = 1` (`\alpha = \mathrm{rankOneMultiIndex}\ n`), the sum over `m : Fin N` of
`subFactorTangentPushforward` equals `f_n` (identified along `Fin 1`). -/
theorem sum_subFactorTangentPushforward_singleton (z : SplitPhaseSpace I Q) (n : Fin N)
    (f : ∀ m : Fin N, TangentSpace (cotangentModel (I m)) (z m)) :
    (∑ m : Fin N, subFactorTangentPushforward I Q z (rankOneMultiIndex n) m (f m)) =
      fun _ : Fin 1 ↦ f n := by
  funext a
  fin_cases a
  have hsum : (∑ m : Fin N, (subFactorTangentPushforward I Q z (rankOneMultiIndex n) m (f m) :
      ∀ _ : Fin 1, TangentSpace (cotangentModel (I n)) (z n))) 0 =
      ∑ m : Fin N, subFactorTangentPushforward I Q z (rankOneMultiIndex n) m (f m) 0 :=
    Finset.sum_apply 0 Finset.univ _
  change (∑ m : Fin N, (subFactorTangentPushforward I Q z (rankOneMultiIndex n) m (f m) :
      ∀ _ : Fin 1, TangentSpace (cotangentModel (I n)) (z n))) 0 = f n
  rw [hsum, Finset.sum_eq_single n]
  · rw [subFactorTangentPushforward_singleton]
    simp only [↓reduceDIte]
    rfl
  · intro m _ hmn
    rw [subFactorTangentPushforward_singleton]
    simp only [Ne.symm hmn, ↓reduceDIte]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Canonical `TotalMultiIndex N` of rank `1` selecting the single index `n : Fin N`. -/
def rankOneTotalIndex {N : ℕ} (n : Fin N) : TotalMultiIndex N :=
  ⟨⟨1, le_rfl, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le n) n.isLt)⟩,
    rankOneMultiIndex n⟩

theorem rankOneTotalIndex_def {N : ℕ} (n : Fin N) :
    rankOneTotalIndex n =
      ⟨⟨1, le_rfl, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le n) n.isLt)⟩,
        rankOneMultiIndex n⟩ :=
  rfl

/-- Extract the single-factor tangent vector `f_{\{n\}} \in T_{z_n}(T^*Q_n)` from a total
high-resolution port element. -/
def singleFactorFlow {z : SplitPhaseSpace I Q}
    (p : TotalHighResPortFiber I Q z) (n : Fin N) :
    TangentSpace (cotangentModel (I n)) (z n) :=
  (p (rankOneTotalIndex n)).2 (0 : Fin 1)

theorem singleFactorFlow_def {z : SplitPhaseSpace I Q}
    (p : TotalHighResPortFiber I Q z) (n : Fin N) :
    singleFactorFlow I Q p n = (p (rankOneTotalIndex n)).2 (0 : Fin 1) :=
  rfl

@[simp]
theorem singleFactorFlow_add {z : SplitPhaseSpace I Q}
    (p q : TotalHighResPortFiber I Q z) (n : Fin N) :
    singleFactorFlow I Q (p + q) n = singleFactorFlow I Q p n + singleFactorFlow I Q q n :=
  rfl

@[simp]
theorem singleFactorFlow_smul {z : SplitPhaseSpace I Q}
    (c : ℝ) (p : TotalHighResPortFiber I Q z) (n : Fin N) :
    singleFactorFlow I Q (c • p) n = c • singleFactorFlow I Q p n :=
  rfl

@[simp]
theorem singleFactorFlow_zero {z : SplitPhaseSpace I Q} (n : Fin N) :
    singleFactorFlow I Q (0 : TotalHighResPortFiber I Q z) n = 0 :=
  rfl

end SymplecticSplit

end Papers.arxiv_2607_20740

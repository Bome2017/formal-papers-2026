module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.JointWitness

/-!
# Base-Direction Statement-Discrepancy Counterexamples for `arXiv:2607.26603`

This module gives compiling counterexamples showing the necessity of two repaired hypotheses in
Theorem 2 of `arXiv:2607.26603`:

- `erratum2_nonzero_zero_section_counterexample`: omitting `φ_x(0) = 0` breaks basewise Hölder
  regularity of `h` even with `δ = 0` and arbitrarily small `B_φ = ε > 0`.
- `erratum3_non_bilipschitz_counterexample`: dropping inverse-Lipschitzness of `f` breaks
  basewise Hölder regularity of `h` even when `f` is `3`-Lipschitz.

All declarations live in `namespace Papers.arxiv_2607_26603`.

## Main declarations

- `erratum2A`, `erratum2Phi`, `erratum2_nonzero_zero_section_counterexample`
- `erratum3Homeo`, `erratum3A`, `erratum3Phi`, `erratum3_non_bilipschitz_counterexample`

## Source correspondence

- Section 1 (`arXiv:2607.26603`, lines 240–258): Theorem 2 basewise Hölder linearization.
- Section 3 (`arXiv:2607.26603`, lines 716, 773): inverse-Lipschitz factor `ℓ_f` and zero-section
  vanishing used in the proof of Lemma 3.2.
-/

@[expose] public section

open Bundle Function Set Topology
open scoped Topology

namespace Papers.arxiv_2607_26603

noncomputable section

section Erratum2Defs

/-- Base-dependent hyperbolic bundle automorphism `(u, s) ↦ ((2 + x) * u, s / 2)`. -/
def erratum2A (x : Set.Icc (0 : ℝ) 1) :
    Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x ≃L[ℝ]
      Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x :=
  diag2CLE (2 + x.1) (1 / 2) (by linarith [x.2.1]) (by norm_num)

/-- Constant nonzero-at-zero-section perturbation `(u, s) ↦ (ε, 0)`. -/
def erratum2Phi (ε : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x →
      Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x :=
  fun _ ↦ vec2 ε 0

end Erratum2Defs

section Erratum2Proof

private lemma erratum2_invStep (x : Set.Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin 2)) :
    bundleInvStep (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A x w =
      vec2 ((2 + x.1)⁻¹ * w 0) (2 * w 1) := by
  apply (erratum2A x).injective
  have hA := A_apply_bundleInvStep (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A x w
  have htr := bundleFiberTransport_trivial (X := Set.Icc (0 : ℝ) 1) (F := EuclideanSpace ℝ (Fin 2))
    ((Homeomorph.refl (Set.Icc (0 : ℝ) 1)).apply_symm_apply x).symm w
  rw [htr] at hA; change erratum2A x (bundleInvStep (Homeomorph.refl (Set.Icc (0 : ℝ) 1))
    erratum2A x w) = w at hA
  rw [hA]; ext i; fin_cases i
  · simp [erratum2A, mul_inv_cancel_left₀ (by linarith [x.2.1] : 2 + x.1 ≠ 0)]
  · simp [erratum2A]

private lemma erratum2_isHyperbolic :
    IsHyperbolicBundleAutoWith (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A (fun _ ↦ projSecondCLM) 1 (1 / 2) := by
  rw [isHyperbolicBundleAutoWith_iff]
  refine ⟨one_pos, by norm_num, by norm_num, ?_, fun _ ↦ projSecondCLM_idempotent,
    fun x ↦ diag2CLE_comm_projSecond _ _ (by linarith [x.2.1]) (by norm_num), ?_, ?_, ?_⟩
  · rw [trivial_continuousBundleMap_iff]
    exact continuous_trivial_proj.prodMk (continuous_vec2.comp
      (((continuous_const.add (continuous_subtype_val.comp continuous_trivial_proj)).mul
        (continuous_trivial_coord 0)).prodMk (continuous_const.mul (continuous_trivial_coord 1))))
  · rw [trivial_continuousBundleMap_iff]
    exact continuous_trivial_proj.prodMk (projSecondCLM.continuous.comp continuous_trivial_snd)
  · intro x n v hv; rw [mem_range_projSecond_iff] at hv
    have hfwd : ∀ m : ℕ, ∀ (y : Set.Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin 2)), w 0 = 0 →
        bundleFwdIter (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A m y w =
          (1 / 2 : ℝ) ^ m • w := fun m ↦ by induction m with
      | zero => intro y w _; simp [bundleFwdIter_zero]
      | succ m ih =>
        intro y w hw0; rw [bundleFwdIter_succ]
        have hstep : erratum2A y w = (1 / 2 : ℝ) • w := by
          ext i; fin_cases i <;> simp [erratum2A, hw0]
        rw [hstep, ih _ _ (by simp [hw0]), smul_smul, ← pow_succ]
    rw [hfwd n x v hv, norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
  · intro x n v hv; rw [mem_ker_projSecond_iff] at hv
    have hbwd : ∀ m : ℕ, ∀ (y : Set.Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin 2)), w 1 = 0 →
        bundleBwdIter (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A m y w =
          (2 + y.1)⁻¹ ^ m • w := fun m ↦ by induction m with
      | zero => intro y w _; simp [bundleBwdIter_zero]
      | succ m ih =>
        intro y w hw1; rw [bundleBwdIter_succ, erratum2_invStep y w]
        have hvec : vec2 ((2 + y.1)⁻¹ * w 0) (2 * w 1) = (2 + y.1)⁻¹ • w := by
          ext i; fin_cases i <;> simp [hw1]
        have hrefl : (Homeomorph.refl (Set.Icc (0 : ℝ) 1)).symm y = y := rfl
        rw [hrefl, hvec, ih _ _ (by simp [hw1]), smul_smul, ← pow_succ]
    have hpos : 0 ≤ (2 + x.1)⁻¹ := inv_nonneg.mpr (by linarith [x.2.1])
    rw [hbwd n x v hv, norm_smul, Real.norm_of_nonneg (pow_nonneg hpos n), one_mul]
    have hinv_le : (2 + x.1)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_le_comm₀ (by linarith [x.2.1]) (by norm_num)]; linarith [x.2.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hinv_le n) (norm_nonneg _)

private lemma erratum2_baseHolderA :
    IsBaseHolderAuto (Homeomorph.refl (Set.Icc (0 : ℝ) 1))
      (fun x ↦ (erratum2A x).toContinuousLinearMap)
      (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) := by
  rw [isBaseHolderAuto_iff]; refine ⟨one_pos, by norm_num, by norm_num, fun _ _ x x' _ _ _ _ ↦ ?_⟩
  simp only [trivSingleCover_apply, Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hdiff : ((erratum2A x).toContinuousLinearMap -
      (erratum2A x').toContinuousLinearMap) v = vec2 ((x.1 - x'.1) * v 0) 0 := by
    ext k; fin_cases k; · simp [erratum2A]; ring
    · simp [erratum2A]
  rw [hdiff, norm_vec2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_sq_eq_abs, abs_mul, one_mul]
  exact mul_le_mul (icc_dist_le_rpow_half x x') (coord0_le_norm v) (abs_nonneg _)
    (Real.rpow_nonneg dist_nonneg _)

/-- **Nonzero zero-section counterexample**: on `Set.Icc (0 : ℝ) 1` with
`A x (u, s) = ((2 + x) u, s/2)` and constant perturbation `φ x (u, s) = (ε, 0)` for any `ε > 0`,
all standing hyperbolic, adapted-norm, two-sided bound, admissibility (`δ = 0`, `B_φ = ε`),
bi-Lipschitzness (`ℓ_f = L_f = 1`), and basewise Hölder (`M_A = M_φ = 1`, `β = 1/2`) hypotheses
except `φ_x(0) = 0` hold, yet no bounded conjugacy `id + h` with `α > 0` satisfies the basewise
Hölder condition. -/
theorem erratum2_nonzero_zero_section_counterexample (ε : ℝ) (hε : 0 < ε) :
    IsHyperbolicBundleAutoWith (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A (fun _ ↦ projSecondCLM) 1 (1 / 2) ∧
      IsContinuousBundleNorm (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ maxCoordNorm) ∧
      IsUniformlyEquivBundleNorms (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (riemannianBundleNorm (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ maxCoordNorm) ∧
      IsAdaptedBundleNorm (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) (1 / 2) ∧
      IsMaxSplittingNorm
        (E := Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) ∧
      HasTwoSidedBundleBounds (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A
        (fun _ ↦ maxCoordNorm) (1 / 2) 3 ∧
      IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A (fun _ ↦ maxCoordNorm)
        (1 / 2) (1 / 2) 0 (erratum2Phi ε) ∧
      IsBiLipschitzHomeomorph (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) 1 1 ∧
      IsLinearTrivCover (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) ∧
      IsBaseHolderAuto (Homeomorph.refl (Set.Icc (0 : ℝ) 1))
        (fun x ↦ (erratum2A x).toContinuousLinearMap)
        (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) ∧
      IsBaseHolderFiberMap (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) (erratum2Phi ε)
        (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) ∧
      bundlePerturbationBound (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) (fun _ ↦ maxCoordNorm) (erratum2Phi ε) = ε ∧
      ¬ ∃ (h : ∀ x : Set.Icc (0 : ℝ) 1,
          Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x →
            Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x)
        (Mtilde alphatilde α : ℝ), 0 < α ∧
        IsConjugacyOverId (Homeomorph.refl (Set.Icc (0 : ℝ) 1))
          (fun x v ↦ erratum2A x v + erratum2Phi ε x v) (fun x v ↦ erratum2A x v)
          (fun x v ↦ v + h x v) ∧
        IsFiberBounded (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
          (fun _ ↦ maxCoordNorm) h ∧
        IsLocalBaseHolderFiberMap
          (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
          Mtilde alphatilde α h := by
  have hAdap : IsAdaptedBundleNorm (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A
      (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) (1 / 2) := by
    rw [isAdaptedBundleNorm_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro x v hv; rw [mem_range_projSecond_iff] at hv
      simp only [erratum2A, diag2CLE_apply, hv, mul_zero, maxCoordNorm_def, vec2_zero, vec2_one,
        abs_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [max_eq_right (by positivity), mul_max_of_nonneg _ _ (by norm_num)]; exact le_max_right _ _
    · intro x v hv; rw [mem_ker_projSecond_iff] at hv; rw [erratum2_invStep x v]
      simp only [hv, mul_zero, maxCoordNorm_def, vec2_zero, vec2_one, abs_zero, abs_mul,
        abs_of_pos (inv_pos.mpr (by linarith [x.2.1] : 0 < 2 + x.1))]
      rw [max_eq_left (mul_nonneg (inv_nonneg.mpr (by linarith [x.2.1])) (abs_nonneg _))]
      have hinv_le : (2 + x.1)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ (by linarith [x.2.1]) (by norm_num)]; linarith [x.2.1]
      exact (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hTwo : HasTwoSidedBundleBounds (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A
      (fun _ ↦ maxCoordNorm) (1 / 2) 3 := by
    rw [hasTwoSidedBundleBounds_iff]; refine ⟨by norm_num, by norm_num, fun x v ↦ ?_⟩
    simp only [erratum2A, diag2CLE_apply, maxCoordNorm_def, vec2_zero, vec2_one, abs_mul,
      abs_of_pos (by linarith [x.2.1] : 0 < 2 + x.1), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor
    · rw [mul_max_of_nonneg _ _ (by norm_num)]
      exact max_le_max (by nlinarith [x.2.1, abs_nonneg (v 0)]) le_rfl
    · rw [mul_max_of_nonneg _ _ (by norm_num)]
      exact max_le_max (by nlinarith [x.2.2, abs_nonneg (v 0)]) (by linarith [abs_nonneg (v 1)])
  have hAdm : IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) erratum2A (fun _ ↦ maxCoordNorm) (1 / 2) (1 / 2) 0
      (erratum2Phi ε) := by
    rw [isAdmissiblePerturbation_iff]; refine ⟨le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [trivial_continuousBundleMap_iff]; exact continuous_trivial_proj.prodMk continuous_const
    · intro x v₁ v₂; simp [erratum2Phi, maxCoordNorm_def]
    · intro x; have hx0 : 2 + x.1 ≠ 0 := by linarith [x.2.1]
      let p0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      let p1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      refine ⟨{
        toFun := fun v ↦ vec2 ((2 + x.1) * v 0 + ε) (1 / 2 * v 1)
        invFun := fun v ↦ vec2 ((2 + x.1)⁻¹ * (v 0 - ε)) (2 * v 1)
        left_inv := fun v ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hx0]
        right_inv := fun v ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hx0]
        continuous_toFun := continuous_vec2.comp
          (((continuous_const.mul p0).add continuous_const).prodMk (continuous_const.mul p1))
        continuous_invFun := continuous_vec2.comp
          ((continuous_const.mul (p0.sub continuous_const)).prodMk (continuous_const.mul p1)) },
        ?_⟩
      ext v i; fin_cases i <;> simp [erratum2A, erratum2Phi]
    · refine ⟨ε, fun x v ↦ ?_⟩; simp [erratum2Phi, maxCoordNorm_def, abs_of_pos hε, hε.le]
  have hBound : bundlePerturbationBound (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) (fun _ ↦ maxCoordNorm) (erratum2Phi ε) = ε := by
    rw [bundlePerturbationBound_def]
    have hconst : ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))),
        maxCoordNorm (erratum2Phi ε p.proj p.2) = ε := fun p ↦ by
      simp [erratum2Phi, maxCoordNorm_def, abs_of_pos hε, hε.le]
    have hne : Nonempty (TotalSpace (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨⟨⟨0, le_rfl, zero_le_one⟩, 0⟩⟩
    simp_rw [hconst]; rw [Set.range_const, csSup_singleton]
  refine ⟨erratum2_isHyperbolic, isContinuousBundleNorm_maxCoord, maxCoordNorm_equiv_riemannian,
    hAdap, isMaxSplittingNorm_maxCoord, hTwo, hAdm, ?_, isLinearTrivCover_single,
    erratum2_baseHolderA,
    isBaseHolderFiberMap_const (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) (fun _ ↦ vec2 ε 0),
    hBound, ?_⟩
  · rw [isBiLipschitzHomeomorph_iff]; exact ⟨one_pos, one_pos, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · rintro ⟨h, Mtilde, alphatilde, α, hα, hconj, ⟨B, hbd⟩, hloc⟩
    rw [isConjugacyOverId_iff] at hconj; rw [isLocalBaseHolderFiberMap_iff] at hloc
    have hh_coord : ∀ x : Set.Icc (0 : ℝ) 1, (h x 0) 0 = ε / (1 + x.1) := fun x ↦ by
      let a := 2 + x.1
      let Gx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun v ↦ erratum2A x v + erratum2Phi ε x v
      have hGx_iter : ∀ n : ℕ, ((Gx^[n]) 0) 0 = (a ^ n - 1) * ε / (1 + x.1) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          change (erratum2A x ((Gx^[n]) 0) + erratum2Phi ε x ((Gx^[n]) 0)) 0 = _
          rw [PiLp.add_apply, erratum2A, diag2CLE_apply, erratum2Phi, vec2_zero, vec2_zero, ih]
          have h1x : 1 + x.1 ≠ 0 := by linarith [x.2.1]
          field_simp [h1x]; dsimp [a]; ring
      have hconj_iter : ∀ n : ℕ, ((Gx^[n]) 0) + h x ((Gx^[n]) 0) = ((erratum2A x)^[n]) (h x 0) :=
        fun n ↦ by induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (hconj x ((Gx^[n]) 0)).trans (congrArg (erratum2A x) ih)
      have hA_iter : ∀ n : ℕ, ∀ w : EuclideanSpace ℝ (Fin 2),
          (((erratum2A x)^[n]) w) 0 = a ^ n * w 0 := fun n w ↦ by
        have hA0 : ∀ v : EuclideanSpace ℝ (Fin 2), (erratum2A x v) 0 = a * v 0 := fun _ ↦ rfl
        induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply', hA0, ih]; ring
      have h2 : ∀ n : ℕ, 2 ^ n * |(h x 0) 0 - ε / (1 + x.1)| ≤ ε / (1 + x.1) + B := fun n ↦ by
        have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hconj_iter n)
        rw [PiLp.add_apply, hGx_iter n, hA_iter n (h x 0)] at hc
        have heq : a ^ n * ((h x 0) 0 - ε / (1 + x.1)) =
            (h x ((Gx^[n]) 0)) 0 - ε / (1 + x.1) := by linear_combination -hc
        have habs : a ^ n * |(h x 0) 0 - ε / (1 + x.1)| =
            |(h x ((Gx^[n]) 0)) 0 - ε / (1 + x.1)| := by
          rw [← abs_of_pos (pow_pos (by linarith [x.2.1] : 0 < a) n), ← abs_mul, heq]
        have hb := (le_max_left _ _).trans (hbd x ((Gx^[n]) 0))
        have hepos : 0 ≤ ε / (1 + x.1) := div_nonneg hε.le (by linarith [x.2.1])
        have htri : |(h x ((Gx^[n]) 0)) 0 - ε / (1 + x.1)| ≤ B + ε / (1 + x.1) :=
          (abs_sub _ _).trans (by linarith [abs_of_nonneg hepos])
        calc (2 : ℝ) ^ n * |(h x 0) 0 - ε / (1 + x.1)|
            ≤ a ^ n * |(h x 0) 0 - ε / (1 + x.1)| :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith [x.2.1]) n)
                (abs_nonneg _)
          _ ≤ ε / (1 + x.1) + B := by linarith
      linarith [pow_bounded_implies_zero (a := 2) (by norm_num) h2]
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    have hloc0 := hloc.2.2 0 x₀ x₁ 0 (Set.mem_univ _) (Set.mem_univ _)
    simp only [trivSingleCover_apply, Bundle.Trivial.continuousLinearMapAt_trivialization,
      Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.coe_id', id_eq, norm_zero,
      Real.zero_rpow hα.ne', mul_zero, norm_le_zero_iff, sub_eq_zero] at hloc0
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hloc0
    rw [hh_coord x₀, hh_coord x₁] at hc0
    have hnum : ε / (1 + (0 : ℝ)) = ε / (1 + 1) := hc0; linarith

end Erratum2Proof

section Erratum3Defs

/-- Base homeomorphism `x ↦ x ^ 3` on `Set.Icc (0 : ℝ) 1` with inverse `x ^ (1/3)`. -/
def erratum3Homeo : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨x.1 ^ 3, pow_nonneg x.2.1 3, pow_le_one₀ x.2.1 x.2.2⟩
  invFun x := ⟨x.1 ^ (3 : ℝ)⁻¹, Real.rpow_nonneg x.2.1 _,
    Real.rpow_le_one x.2.1 x.2.2 (by norm_num)⟩
  left_inv x := by
    ext; dsimp; rw [← Real.rpow_natCast x.1 3, ← Real.rpow_mul x.2.1]; simp
  right_inv x := by
    ext; dsimp; rw [← Real.rpow_natCast (x.1 ^ (3 : ℝ)⁻¹) 3, ← Real.rpow_mul x.2.1]; simp
  continuous_toFun := (continuous_subtype_val.pow 3).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.rpow_const (fun _ ↦ Or.inr (by norm_num))).subtype_mk _

@[simp] lemma erratum3Homeo_apply_val (x : Set.Icc (0 : ℝ) 1) :
    (erratum3Homeo x).1 = x.1 ^ 3 := rfl
@[simp] lemma erratum3Homeo_symm_apply_val (x : Set.Icc (0 : ℝ) 1) :
    (erratum3Homeo.symm x).1 = x.1 ^ (3 : ℝ)⁻¹ := rfl

/-- Hyperbolic bundle automorphism `(u, s) ↦ (2u, s/2)` covering `erratum3Homeo`. -/
def erratum3A (x : Set.Icc (0 : ℝ) 1) :
    Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x ≃L[ℝ]
      Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) (erratum3Homeo x) :=
  diag2CLE 2 (1 / 2) two_ne_zero (by norm_num)

/-- Perturbation `(u, s) ↦ (0, ε * x * clampUnit s)` covering `erratum3Homeo`. -/
def erratum3Phi (ε : ℝ) (x : Set.Icc (0 : ℝ) 1)
    (v : Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x) :
    Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) (erratum3Homeo x) :=
  vec2 0 (ε * x.1 * clampUnit (v 1))

end Erratum3Defs

section Erratum3Proof

private lemma erratum3_symm_iter_val (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ((erratum3Homeo.symm^[n]) x).1 = x.1 ^ ((3 : ℝ)⁻¹ ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, erratum3Homeo_symm_apply_val,
      ← Real.rpow_mul x.2.1, pow_succ, mul_comm]

private lemma erratum3_baseHolderPhi (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    IsBaseHolderFiberMap erratum3Homeo (erratum3Phi ε)
      (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) := by
  rw [isBaseHolderFiberMap_iff]
  refine ⟨one_pos, by norm_num, by norm_num, fun _ _ x x' v _ _ _ _ ↦ ?_⟩
  simp only [trivSingleCover_apply, Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.coe_id', id_eq]
  have hdiff : erratum3Phi ε x v - erratum3Phi ε x' v =
      vec2 0 (ε * (x.1 - x'.1) * clampUnit (v 1)) := by
    ext k; fin_cases k <;> simp [erratum3Phi]; ring
  rw [hdiff, norm_vec2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hε₀, one_mul]
  have hε_le : ε ≤ 1 := by linarith
  calc ε * |x.1 - x'.1| * |clampUnit (v 1)|
      ≤ 1 * dist x x' ^ (1 / 2 : ℝ) * ‖v‖ :=
        mul_le_mul (mul_le_mul hε_le (icc_dist_le_rpow_half x x') (abs_nonneg _) zero_le_one)
          ((clampUnit_abs_le _).trans (coord1_le_norm v)) (abs_nonneg _)
          (mul_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg _))
    _ = dist x x' ^ (1 / 2 : ℝ) * ‖v‖ := by rw [one_mul]

private def erratum3SSeq (ε : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℕ → ℝ
  | 0 => 4
  | k + 1 => 2 * erratum3SSeq ε x k - 2 * ε * ((erratum3Homeo.symm^[k + 1]) x).1

private lemma erratum3SSeq_ge {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 4) (x : Set.Icc (0 : ℝ) 1)
    (n : ℕ) : 4 ≤ erratum3SSeq ε x n := by
  induction n with
  | zero => simp [erratum3SSeq]
  | succ k ih =>
    have hy0 : 0 ≤ ((erratum3Homeo.symm^[k + 1]) x).1 := ((erratum3Homeo.symm^[k + 1]) x).2.1
    have hy1 : ((erratum3Homeo.symm^[k + 1]) x).1 ≤ 1 := ((erratum3Homeo.symm^[k + 1]) x).2.2
    rw [erratum3SSeq]; nlinarith

private lemma erratum3SSeq_step {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 4) (x : Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    erratum3A ((erratum3Homeo.symm^[k + 1]) x) (vec2 0 (erratum3SSeq ε x (k + 1))) +
      erratum3Phi ε ((erratum3Homeo.symm^[k + 1]) x) (vec2 0 (erratum3SSeq ε x (k + 1))) =
      vec2 0 (erratum3SSeq ε x k) := by
  have hclamp : clampUnit (erratum3SSeq ε x (k + 1)) = 1 := by
    rw [clampUnit_def, min_eq_left (by linarith [erratum3SSeq_ge hε₀ hε₁ x (k + 1)]),
      max_eq_right (by norm_num)]
  simp only [erratum3A, diag2CLE_apply, vec2_zero, mul_zero, erratum3Phi, vec2_one, hclamp,
    vec2_add]
  rw [erratum3SSeq]; congr 1 <;> ring

private lemma erratum3SSeq_div (ε : ℝ) (x : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    erratum3SSeq ε x n / 2 ^ n = 4 - ε * ∑ j ∈ Finset.range n,
      ((erratum3Homeo.symm^[j + 1]) x).1 / 2 ^ j := by
  induction n with
  | zero => simp [erratum3SSeq]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : erratum3SSeq ε x (k + 1) / 2 ^ (k + 1) =
        erratum3SSeq ε x k / 2 ^ k - ε * (((erratum3Homeo.symm^[k + 1]) x).1 / 2 ^ k) := by
      rw [erratum3SSeq, pow_succ']; ring
    linarith

/-- **Non-bi-Lipschitz base homeomorphism counterexample**: on `Set.Icc (0 : ℝ) 1` with
`f(x) = x ^ 3` (`3`-Lipschitz forward, non-Lipschitz inverse `x ^ (1/3)`),
`A x (u, s) = (2u, s/2)`, and `φ x (u, s) = (0, ε x clampUnit(s))` for `0 < ε < 1/4`, every
hyperbolic, adapted-norm, admissibility, zero-section, and basewise Hölder hypothesis except
inverse-Lipschitzness of `f` holds, yet no bounded conjugacy `id + h` with `α > 0` satisfies the
basewise Hölder condition. -/
theorem erratum3_non_bilipschitz_counterexample (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    IsHyperbolicBundleAutoWith (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) erratum3Homeo
        erratum3A (fun _ ↦ projSecondCLM) 1 (1 / 2) ∧
      IsContinuousBundleNorm (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ maxCoordNorm) ∧
      IsUniformlyEquivBundleNorms (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (riemannianBundleNorm (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ maxCoordNorm) ∧
      IsAdaptedBundleNorm erratum3Homeo erratum3A (fun _ ↦ projSecondCLM)
        (fun _ ↦ maxCoordNorm) (1 / 2) ∧
      IsMaxSplittingNorm
        (E := Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) ∧
      HasTwoSidedBundleBounds erratum3Homeo erratum3A (fun _ ↦ maxCoordNorm) (1 / 2) 2 ∧
      IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) erratum3Homeo erratum3A
        (fun _ ↦ maxCoordNorm) (1 / 2) (1 / 2) ε (erratum3Phi ε) ∧
      (∀ x, erratum3Phi ε x 0 = 0) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, dist (erratum3Homeo x) (erratum3Homeo y) ≤ 3 * dist x y) ∧
      IsLinearTrivCover (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
        (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) ∧
      IsBaseHolderAuto erratum3Homeo (fun x ↦ (erratum3A x).toContinuousLinearMap)
        (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) ∧
      IsBaseHolderFiberMap erratum3Homeo (erratum3Phi ε)
        (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) ∧
      bundlePerturbationBound (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) erratum3Homeo
        (fun _ ↦ maxCoordNorm) (erratum3Phi ε) ≤ ε ∧
      ¬ ∃ (h : ∀ x : Set.Icc (0 : ℝ) 1,
          Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x →
            Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) x)
        (Mtilde alphatilde α : ℝ), 0 < α ∧
        IsConjugacyOverId erratum3Homeo (fun x v ↦ erratum3A x v + erratum3Phi ε x v)
          (fun x v ↦ erratum3A x v) (fun x v ↦ v + h x v) ∧
        IsFiberBounded (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
          (fun _ ↦ maxCoordNorm) h ∧
        IsLocalBaseHolderFiberMap
          (trivSingleCover (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
          Mtilde alphatilde α h := by
  have hAdm : IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))) erratum3Homeo erratum3A
      (fun _ ↦ maxCoordNorm) (1 / 2) (1 / 2) ε (erratum3Phi ε) := by
    refine isAdmissible_const_diag_second erratum3Homeo erratum3Homeo.continuous 2 (1 / 2)
      two_ne_zero (by norm_num) (1 / 2) (1 / 2) ε ε ε hε₀.le
      (lt_min (by linarith) (by linarith)) le_rfl (by linarith) (fun x s ↦ ε * x.1 * clampUnit s)
      ((continuous_const.mul (continuous_subtype_val.comp continuous_trivial_proj)).mul
        (continuous_const.max (continuous_const.min (continuous_trivial_coord 1))))
      (fun _ ↦ continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))
      ?_ ?_
    · intro x s
      rw [abs_mul, abs_of_nonneg (mul_nonneg hε₀.le x.2.1)]
      calc ε * x.1 * |clampUnit s| ≤ ε * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left x.2.2 hε₀.le) (clampUnit_abs_le_one _)
              (abs_nonneg _) (mul_nonneg hε₀.le zero_le_one)
        _ = ε := by ring
    · intro x s₁ s₂
      rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hε₀.le x.2.1)]
      calc ε * x.1 * |clampUnit s₁ - clampUnit s₂| ≤ ε * 1 * |s₁ - s₂| :=
            mul_le_mul (mul_le_mul_of_nonneg_left x.2.2 hε₀.le) (clampUnit_lipschitz _ _)
              (abs_nonneg _) (mul_nonneg hε₀.le zero_le_one)
        _ = ε * |s₁ - s₂| := by ring
  refine ⟨isHyperbolic_const_diag erratum3Homeo 2 (1 / 2) two_ne_zero (by norm_num) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isContinuousBundleNorm_maxCoord, maxCoordNorm_equiv_riemannian,
    isAdapted_const_diag erratum3Homeo 2 (1 / 2) two_ne_zero (by norm_num) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isMaxSplittingNorm_maxCoord,
    hasTwoSided_const_diag erratum3Homeo 2 (1 / 2) two_ne_zero (by norm_num) (1 / 2) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hAdm, fun _ ↦ by simp [erratum3Phi, clampUnit_def], ?_, isLinearTrivCover_single,
    isBaseHolderAuto_const erratum3Homeo
      (diag2CLE 2 (1 / 2) two_ne_zero (by norm_num)).toContinuousLinearMap,
    erratum3_baseHolderPhi ε hε₀ hε₁, ?_, ?_⟩
  · intro x y; simp only [Subtype.dist_eq, Real.dist_eq, erratum3Homeo_apply_val]
    have hfact : x.1 ^ 3 - y.1 ^ 3 = (x.1 - y.1) * (x.1 ^ 2 + x.1 * y.1 + y.1 ^ 2) := by ring
    rw [hfact, abs_mul, mul_comm |x.1 - y.1|]
    have hquad : |x.1 ^ 2 + x.1 * y.1 + y.1 ^ 2| ≤ 3 := by
      rw [abs_of_nonneg (by nlinarith [x.2.1, y.2.1])]; nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]
    exact mul_le_mul_of_nonneg_right hquad (abs_nonneg _)
  · rw [bundlePerturbationBound_def]
    refine csSup_le ⟨_, ⟨⟨⟨0, le_rfl, zero_le_one⟩, 0⟩, rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩; simp only [erratum3Phi, maxCoordNorm_def, vec2_zero, vec2_one, abs_zero,
      abs_mul, abs_of_pos hε₀, abs_of_nonneg p.proj.2.1]
    rw [max_eq_right (mul_nonneg (mul_nonneg hε₀.le p.proj.2.1) (abs_nonneg _))]
    calc ε * p.proj.1 * |clampUnit (p.2 1)| ≤ ε * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left p.proj.2.2 hε₀.le) (clampUnit_abs_le_one _)
            (abs_nonneg _) (mul_nonneg hε₀.le zero_le_one)
      _ = ε := by ring
  · rintro ⟨h, Mtilde, alphatilde, α, _, hconj, ⟨B, hbd⟩, hloc⟩
    rw [isConjugacyOverId_iff] at hconj; rw [isLocalBaseHolderFiberMap_iff] at hloc
    rcases hloc with ⟨_, halt, hholder⟩
    let H : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x v ↦ v + h x v
    have hconj_s : ∀ x : Set.Icc (0 : ℝ) 1, ∀ n : ℕ, 2 ^ n * (H x (vec2 0 4)) 1 =
        (H ((erratum3Homeo.symm^[n]) x) (vec2 0 (erratum3SSeq ε x n))) 1 := fun x n ↦ by
      induction n with
      | zero => simp [erratum3SSeq]
      | succ k ih =>
        have hc := hconj ((erratum3Homeo.symm^[k + 1]) x) (vec2 0 (erratum3SSeq ε x (k + 1)))
        have hf : erratum3Homeo ((erratum3Homeo.symm^[k + 1]) x) = (erratum3Homeo.symm^[k]) x := by
          rw [Function.iterate_succ_apply']; exact erratum3Homeo.apply_symm_apply _
        rw [hf, erratum3SSeq_step hε₀.le hε₁ x k] at hc
        have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
        simp only [erratum3A, diag2CLE_apply, vec2_one] at hc1
        change (H ((erratum3Homeo.symm^[k]) x) (vec2 0 (erratum3SSeq ε x k))) 1 =
          1 / 2 * (H ((erratum3Homeo.symm^[k + 1]) x)
            (vec2 0 (erratum3SSeq ε x (k + 1)))) 1 at hc1
        rw [pow_succ']; linarith
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have hh₀ : (h x₀ (vec2 0 4)) 1 = 0 := by
      have hy₀ : ∀ j : ℕ, ((erratum3Homeo.symm^[j]) x₀).1 = 0 := fun j ↦ by
        rw [erratum3_symm_iter_val]; exact Real.zero_rpow (pow_ne_zero j (by norm_num))
      have h2 : ∀ n : ℕ, (2 : ℝ) ^ n * |(h x₀ (vec2 0 4)) 1| ≤ B := fun n ↦ by
        have hc := hconj_s x₀ n
        have hsum0 : ∑ j ∈ Finset.range n, ((erratum3Homeo.symm^[j + 1]) x₀).1 / 2 ^ j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hy₀ (j + 1), zero_div]
        have hsn : erratum3SSeq ε x₀ n = 4 * 2 ^ n := by
          have hs := erratum3SSeq_div ε x₀ n
          rw [hsum0, mul_zero, sub_zero, div_eq_iff (by positivity)] at hs; exact hs
        have hH_rhs : (H ((erratum3Homeo.symm^[n]) x₀) (vec2 0 (erratum3SSeq ε x₀ n))) 1 =
            4 * 2 ^ n + (h ((erratum3Homeo.symm^[n]) x₀) (vec2 0 (erratum3SSeq ε x₀ n))) 1 := by
          simp [H, hsn]
        have hH_lhs : (H x₀ (vec2 0 4)) 1 = 4 + (h x₀ (vec2 0 4)) 1 := by simp [H]
        rw [hH_lhs, hH_rhs] at hc
        have heq : (2 : ℝ) ^ n * (h x₀ (vec2 0 4)) 1 =
            (h ((erratum3Homeo.symm^[n]) x₀) (vec2 0 (erratum3SSeq ε x₀ n))) 1 := by linarith
        rw [← abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n), ← abs_mul, heq]
        exact (le_max_right _ _).trans (hbd _ _)
      exact pow_bounded_implies_zero (a := 2) (by norm_num) h2
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one halt (by norm_num : (3 : ℝ)⁻¹ < 1)
    have hkey : ∀ x : Set.Icc (0 : ℝ) 1,
        ε * (x.1 ^ ((3 : ℝ)⁻¹ ^ (k + 1)) / 2 ^ k) ≤ -(h x (vec2 0 4)) 1 := fun x ↦ by
      by_contra hlt; push Not at hlt
      let d := ε * (x.1 ^ ((3 : ℝ)⁻¹ ^ (k + 1)) / 2 ^ k) + (h x (vec2 0 4)) 1
      have hd : 0 < d := by dsimp [d]; linarith
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((max B 0 + 1) / d) (by norm_num : (1 : ℝ) < 2)
      let N := max (k + 1) m
      have hterm : ((erratum3Homeo.symm^[k + 1]) x).1 / 2 ^ k ≤
          ∑ j ∈ Finset.range N, ((erratum3Homeo.symm^[j + 1]) x).1 / 2 ^ j :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg ((erratum3Homeo.symm^[j + 1]) x).2.1
          (by positivity)) (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
            (le_max_left _ _)))
      rw [erratum3_symm_iter_val] at hterm
      have hN := hconj_s x N
      have hsN : erratum3SSeq ε x N ≤ 2 ^ N * (4 - ε * (x.1 ^ ((3 : ℝ)⁻¹ ^ (k + 1)) / 2 ^ k)) := by
        rw [← div_le_iff₀' (by positivity), erratum3SSeq_div]
        linarith [mul_le_mul_of_nonneg_left hterm hε₀.le]
      have hH_rhs : (H ((erratum3Homeo.symm^[N]) x) (vec2 0 (erratum3SSeq ε x N))) 1 ≤
          erratum3SSeq ε x N + B := by
        have hb := (le_abs_self _).trans ((le_max_right _ _).trans (hbd ((erratum3Homeo.symm^[N]) x)
          (vec2 0 (erratum3SSeq ε x N))))
        simp [H]; linarith
      have hH_lhs : (H x (vec2 0 4)) 1 = 4 + (h x (vec2 0 4)) 1 := by simp [H]
      rw [hH_lhs] at hN
      have hmN : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      have hB1 : max B 0 + 1 < (2 : ℝ) ^ N * d :=
        ((div_lt_iff₀ hd).mp hm).trans_le (mul_le_mul_of_nonneg_right hmN hd.le)
      have hB2 : B ≤ max B 0 := le_max_left _ _
      have hd_eq : (2 : ℝ) ^ N * d = (2 : ℝ) ^ N * (ε * (x.1 ^ ((3 : ℝ)⁻¹ ^ (k + 1)) / 2 ^ k) +
          (h x (vec2 0 4)) 1) := rfl
      linarith
    have hupper : ∀ x : Set.Icc (0 : ℝ) 1,
        ε * (x.1 ^ ((3 : ℝ)⁻¹ ^ (k + 1)) / 2 ^ k) ≤ Mtilde * 4 ^ α * x.1 ^ alphatilde :=
      fun x ↦ by
        have hhl := hholder 0 x x₀ (vec2 0 4) (Set.mem_univ _) (Set.mem_univ _)
        simp only [trivSingleCover_apply, Bundle.Trivial.continuousLinearMapAt_trivialization,
          Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.coe_id', id_eq] at hhl
        have hcoord : -(h x (vec2 0 4)) 1 ≤ ‖h x (vec2 0 4) - h x₀ (vec2 0 4)‖ :=
          (neg_le_abs _).trans
            (by simpa [hh₀] using coord1_le_norm (h x (vec2 0 4) - h x₀ (vec2 0 4)))
        have hdist : dist x x₀ = x.1 := by simp [Subtype.dist_eq, x₀, abs_of_nonneg x.2.1]
        have hv4 : ‖vec2 0 4‖ = 4 := by
          rw [norm_vec2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
        rw [hdist, hv4] at hhl; linarith [hkey x]
    let K : ℕ := 3 ^ (k + 1)
    let q : ℝ := (1 / 2 : ℝ) ^ ((K : ℝ) * alphatilde)
    have hK_pos : (0 : ℝ) < K := by positivity
    have hk_succ : (3 : ℝ)⁻¹ ^ (k + 1) < alphatilde :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hk
    have hK_alt : 1 < (K : ℝ) * alphatilde := by
      have hK_inv : (3 : ℝ)⁻¹ ^ (k + 1) = (K : ℝ)⁻¹ := by simp [K, inv_pow]
      rw [hK_inv] at hk_succ; rwa [← div_lt_iff₀' hK_pos, div_eq_mul_inv, one_mul]
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt : q < 1 / 2 := calc
      q = (1 / 2 : ℝ) ^ ((K : ℝ) * alphatilde) := rfl
      _ < (1 / 2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt (by norm_num)
          (by norm_num) hK_alt
      _ = 1 / 2 := Real.rpow_one _
    have h_unbd : ∀ m : ℕ, ((1 / 2 : ℝ) / q) ^ m * (ε / 2 ^ k) ≤ Mtilde * 4 ^ α := fun m ↦ by
      let xm : Set.Icc (0 : ℝ) 1 := ⟨(1 / 2 : ℝ) ^ (K * m), by positivity,
        pow_le_one₀ (by norm_num) (by norm_num)⟩
      have hup := hupper xm
      have hleft : xm.1 ^ ((3 : ℝ)⁻¹ ^ (k + 1)) = (1 / 2 : ℝ) ^ m := by
        dsimp [xm]; rw [← Real.rpow_natCast (1 / 2 : ℝ) (K * m), ← Real.rpow_mul (by norm_num)]
        have hK_inv : (3 : ℝ)⁻¹ ^ (k + 1) = (K : ℝ)⁻¹ := by simp [K, inv_pow]
        rw [hK_inv, Nat.cast_mul, mul_assoc, mul_comm (m : ℝ) (K : ℝ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hK_pos.ne', one_mul, Real.rpow_natCast]
      have hright : xm.1 ^ alphatilde = q ^ m := by
        dsimp [xm, q]
        rw [← Real.rpow_natCast (1 / 2 : ℝ) (K * m), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((K : ℝ) * alphatilde)) m,
          ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hleft, hright] at hup
      rw [show ε * ((1 / 2 : ℝ) ^ m / 2 ^ k) = (1 / 2 : ℝ) ^ m * (ε / 2 ^ k) by ring] at hup
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hq_pos m)]; exact hup
    have h_abs : ∀ m : ℕ, ((1 / 2 : ℝ) / q) ^ m * |ε / 2 ^ k| ≤ Mtilde * 4 ^ α := fun m ↦ by
      rw [abs_of_pos (div_pos hε₀ (by positivity))]; exact h_unbd m
    exact (div_pos hε₀ (by positivity)).ne'
      (pow_bounded_implies_zero ((one_lt_div hq_pos).mpr hq_lt) h_abs)

end Erratum3Proof

end

end Papers.arxiv_2607_26603

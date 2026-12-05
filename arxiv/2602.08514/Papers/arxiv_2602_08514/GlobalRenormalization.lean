module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514, https://arxiv.org/abs/2602.08514. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08514.LocalNormalForm
public import PaperLib.Dynamics.Torus.CompactCocycle.Renormalization
public import PaperLib.Dynamics.Torus.CompactCocycle.RenormalizationLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Global Renormalization Convergence and Proposition 1

Connects the global continued-fraction renormalization convergence of zero-degree,
non-null-homotopic `SO(3)` cocycles (`Dynamics.renormalizedAction`) with the local gluing
normalizer (`Dynamics.su2GlueNormalizer`) and the local Fibonacci-exponent KAM normal form
(`localKam_exact_reducibility`, `localKam_normalForm_arbitrarily_small`), establishing
Proposition 1 (`article.tex` lines 261-274 and Section 2, lines 415-483).
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib
open scoped ContDiff Topology Matrix Matrix.Norms.L2Operator

/-! ### Section 1: Fractional-Part Reduction and Homotopy-to-Antiperiodicity Bridge -/

section ReductionAndModel

/-- For a `1`-periodic cocycle `A`, cocycle iterates over `Int.fract α` coincide with cocycle
iterates over `α`. -/
theorem cocycleIterate_fract_eq (α : ℝ) {G : Type*} [Group G] {A : ℝ → G}
    (hper : Function.Periodic A 1) (m : ℤ) (x : ℝ) :
    Dynamics.cocycleIterate (Int.fract α) A m x = Dynamics.cocycleIterate α A m x := by
  have hshift (k : ℤ) (y : ℝ) :
      A (y + (k : ℝ) * Int.fract α) = A (y + (k : ℝ) * α) := by
    rw [show y + (k : ℝ) * Int.fract α =
        (y + (k : ℝ) * α) + (-(k * ⌊α⌋) : ℤ) • (1 : ℝ) by
      rw [Int.fract, zsmul_eq_mul, mul_one]; push_cast; ring]
    exact hper.zsmul (-(k * ⌊α⌋)) (y + (k : ℝ) * α)
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simp only [Dynamics.cocycleIterate_add_one, ih, hshift]
  | pred k ih =>
    set j : ℤ := -(k : ℤ)
    have h1 := Dynamics.cocycleIterate_add_one (Int.fract α) A (j - 1) x
    have h2 := Dynamics.cocycleIterate_add_one α A (j - 1) x
    rw [sub_add_cancel, ih, hshift (j - 1) x] at h1
    rw [sub_add_cancel] at h2
    exact mul_left_cancel (h1.symm.trans h2)

/-- Zero degree depends only on the fractional part of the rotation frequency when `A` is
`1`-periodic. -/
theorem hasZeroDegreeSO3_fract_iff (α : ℝ)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hper : Function.Periodic A 1) :
    Dynamics.HasZeroDegreeSO3 (Int.fract α) A ↔ Dynamics.HasZeroDegreeSO3 α A := by
  simp only [Dynamics.hasZeroDegreeSO3_def,
    show ∀ (n : ℕ) (y : ℝ),
        Dynamics.cocycleIterate (Int.fract α) A (n : ℤ) y =
          Dynamics.cocycleIterate α A (n : ℤ) y from
      fun n y ↦ cocycleIterate_fract_eq α hper (n : ℤ) y]

/-- Any continuous `1`-periodic `SO(3)` loop not homotopic to a constant loop admits an
antiperiodic `SU(2)` lift. -/
theorem not_homotopic_const_implies_hasAntiperiodicSU2Lift
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hcont : Continuous A) (hper : Function.Periodic A 1)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hper hcont)
        (ContinuousMap.const UnitAddCircle c)) :
    Dynamics.HasAntiperiodicSU2Lift A := by
  rw [Dynamics.homotopic_const_iff_su2LoopLiftParity_eq_one hcont hper] at hnon
  rw [← Dynamics.su2LoopLiftParity_eq_neg_one_iff hcont hper]
  exact (Dynamics.su2LoopLiftParity_eq_one_or_neg_one hcont hper).resolve_left hnon

/-- Explicit `SO(3)` projection of `su2Model y = su2AntiDiag * su2Geodesic (1 / 2) y`. -/
theorem toSO3_su2Model (y : ℝ) :
    TauCeti.SU2.toSO3 (su2Model y) = Dynamics.so3AntiDiag * Dynamics.so3RotZ (-y) := by
  have hgeo : Dynamics.su2Geodesic (1 / 2) y = Dynamics.su2Geodesic (-1 / 2) (-y) := by
    simp only [Dynamics.su2Geodesic_def]; congr 1; ring
  rw [su2Model_apply, map_mul, Dynamics.toSO3_su2AntiDiag, hgeo,
    Dynamics.toSO3_su2Geodesic_neg_half]

/-- Smoothness and `1`-periodicity of `TauCeti.SU2.toSO3 ∘ su2Model`. -/
theorem isSmoothPeriodicSO3_toSO3_su2Model :
    Dynamics.IsSmoothPeriodicSO3 1 (TauCeti.SU2.toSO3 ∘ su2Model) := by
  have hfun : TauCeti.SU2.toSO3 ∘ su2Model =
      fun y ↦ Dynamics.so3AntiDiag * (Dynamics.so3RotZ y)⁻¹ :=
    funext fun y ↦ by rw [Function.comp_apply, toSO3_su2Model, Dynamics.so3RotZ_neg]
  rw [hfun]
  exact (Dynamics.isSmoothPeriodicSO3_const 1 Dynamics.so3AntiDiag).mul
    Dynamics.isSmoothPeriodicSO3_so3RotZ.inv

end ReductionAndModel

/-! ### Section 2: Pointwise Derivative Estimates and Gluing Conjugation -/

section GlobalGluing

private noncomputable def su2ConjTransCLM_gl :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Mᴴ, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }

private noncomputable def su2ConjSwapCLM : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (-p.1, starRingEnd ℂ p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp [Complex.real_smul] }
    1 fun p ↦ by
      change ‖(-p.1, starRingEnd ℂ p.2)‖ ≤ 1 * ‖p‖; simp [Prod.norm_def]

private lemma coe_inv_su2_gl (U : TauCeti.SU2) :
    ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  rfl

private lemma norm_coe_su2_gl (g : TauCeti.SU2) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have hu : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hsq : ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]
    simp
  nlinarith [norm_nonneg (g : Matrix (Fin 2) (Fin 2) ℂ)]

private lemma norm_su2_mul_left_gl (U : TauCeti.SU2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) * M‖ = ‖M‖ :=
  le_antisymm ((norm_mul_le _ _).trans (by rw [norm_coe_su2_gl, one_mul])) (by
    have h := (norm_mul_le ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * M)).trans (by rw [norm_coe_su2_gl, one_mul])
    rwa [← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul] at h)

private lemma su2AntiDiag_inv_conj_su2Exp (t : ℝ) (z : ℂ) :
    Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Exp t z * Dynamics.su2AntiDiag =
      Dynamics.su2Exp (-t) (starRingEnd ℂ z) := by
  have heq : Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Exp t z * Dynamics.su2AntiDiag =
      Dynamics.su2AntiDiag * Dynamics.su2Exp t z * Dynamics.su2AntiDiag⁻¹ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, Dynamics.su2AntiDiag_inv, neg_mul, mul_neg]
  exact heq.trans (Dynamics.su2AntiDiag_conj_su2Exp t z)

private lemma su2AntiDiag_inv_mul_su2Geodesic (r y : ℝ) :
    Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Geodesic r y =
      Dynamics.su2Geodesic r (-y) * Dynamics.su2AntiDiag⁻¹ := by
  have h := congrArg (· * Dynamics.su2AntiDiag) (Dynamics.su2AntiDiag_conj_su2Geodesic r y)
  rw [mul_assoc, inv_mul_cancel, mul_one] at h
  apply Subtype.ext
  have hmat := congrArg (fun g : TauCeti.SU2 ↦ -(g : Matrix (Fin 2) (Fin 2) ℂ)) h
  simpa only [Submonoid.coe_mul, Dynamics.su2AntiDiag_inv, neg_mul, mul_neg] using hmat

private lemma su2Geodesic_quarter_one_eq_half_half :
    Dynamics.su2Geodesic (1 / 4) 1 = Dynamics.su2Geodesic (1 / 2) (1 / 2) := by
  simp only [Dynamics.su2Geodesic_def]; congr 1; ring

private lemma isSmoothBounded_coe_su2Geodesic_quarter (r : ℝ)
    (hr : r = 1 / 4 ∨ r = -1 / 4) :
    Dynamics.IsSmoothBounded
      (fun y : ℝ ↦ (Dynamics.su2Geodesic r y : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun y ↦ (Dynamics.su2Geodesic r y : Matrix (Fin 2) (Fin 2) ℂ)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := Dynamics.contDiff_coe_su2Geodesic r
  have hf_per : Function.Periodic f 4 := fun y ↦ by
    dsimp only [f]
    rw [Dynamics.su2Geodesic_add, Submonoid.coe_mul, Dynamics.coe_su2Geodesic]
    have h4 : (Dynamics.su2Geodesic r 4 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Dynamics.coe_su2Geodesic]
      rcases hr with rfl | rfl
      · rw [show ((2 * Real.pi * (1 / 4) * 4 : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · rw [show ((2 * Real.pi * (-1 / 4) * 4 : ℝ) : ℂ) * Complex.I =
            -(2 * Real.pi * Complex.I) by push_cast; ring,
          neg_neg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h4, mul_one]
  refine ⟨hf_cd, fun j ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (hf_cd.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  refine ⟨M, fun y hy ↦ ?_⟩
  rcases hy with ⟨x, rfl⟩
  let t : ℝ := Int.fract (x / 4) * 4
  have ht : t ∈ Set.Icc (0 : ℝ) 4 :=
    ⟨mul_nonneg (Int.fract_nonneg _) (by norm_num),
      mul_le_of_le_one_left (by norm_num) (Int.fract_lt_one _).le⟩
  have hper_j : Function.Periodic (fun z ↦ ‖iteratedFDeriv ℝ j f z‖) 4 := fun z ↦ by
    dsimp only
    have hfun : (fun w ↦ f (w + 4)) = f := funext hf_per
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ← congrFun (iteratedDeriv_comp_add_const j f 4) z, hfun]
  have heq : ‖iteratedFDeriv ℝ j f x‖ = ‖iteratedFDeriv ℝ j f t‖ := by
    rw [show x = t + (⌊x / 4⌋ : ℤ) • (4 : ℝ) by
      dsimp only [t]; rw [Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ (by norm_num)]; ring]
    exact hper_j.zsmul ⌊x / 4⌋ t
  change ‖iteratedFDeriv ℝ j f x‖ ≤ M
  rw [heq]; exact hM t ht

private lemma norm_iteratedDeriv_mul_le_pointwise {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ)
    (k : ℕ) {Mf Mg : ℝ} (hMf0 : 0 ≤ Mf) (_hMg0 : 0 ≤ Mg)
    (hMf : ∀ j ≤ k, ‖iteratedDeriv j f x‖ ≤ Mf) (hMg : ∀ j ≤ k, ‖iteratedDeriv j g x‖ ≤ Mg) :
    ‖iteratedDeriv k (fun y ↦ f y * g y) x‖ ≤ (2 : ℝ) ^ k * Mf * Mg := by
  rw [show (fun y ↦ f y * g y) = f * g from rfl,
    iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (k + 1),
        ‖(k.choose i : A) * iteratedDeriv i f x * iteratedDeriv (k - i) g x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Mf * Mg) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show (k.choose i : A) * iteratedDeriv i f x * iteratedDeriv (k - i) g x =
            (k.choose i : ℝ) • (iteratedDeriv i f x * iteratedDeriv (k - i) g x) by
          rw [Algebra.smul_def, map_natCast, mul_assoc], norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul (hMf i hik) (hMg (k - i) (Nat.sub_le k i)) (norm_nonneg _) hMf0))
          (Nat.cast_nonneg _)
    _ = ((∑ i ∈ Finset.range (k + 1), k.choose i : ℕ) : ℝ) * (Mf * Mg) := by
        rw [← Finset.sum_mul, Nat.cast_sum]
    _ = (2 : ℝ) ^ k * Mf * Mg := by rw [Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring

private lemma norm_sub_le_of_deriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {y z : ℝ} {B : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hderiv : ∀ x : ℝ, ‖deriv f x‖ ≤ B) :
    ‖f y - f z‖ ≤ B * |y - z| := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]
      exact hderiv x)
    convex_univ (Set.mem_univ z) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using h

private lemma norm_iteratedDeriv_conj_su2_eq (P : TauCeti.SU2) (f : ℝ → TauCeti.SU2)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (f y : Matrix (Fin 2) (Fin 2) ℂ)))
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun y ↦ ((P * f y * P⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) x‖ =
      ‖iteratedDeriv k (fun y ↦ (f y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗᵢ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun M ↦ (P : Matrix (Fin 2) (Fin 2) ℂ) * M *
        ((P⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun A B ↦ by noncomm_ring
      map_smul' := fun c A ↦ by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      norm_map' := fun M ↦ by
        have hR (N : Matrix (Fin 2) (Fin 2) ℂ) (U : TauCeti.SU2) :
            ‖N * (U : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖N‖ :=
          le_antisymm ((norm_mul_le _ _).trans (by rw [norm_coe_su2_gl, mul_one])) (by
            have h := (norm_mul_le (N * (U : Matrix (Fin 2) (Fin 2) ℂ))
              ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)).trans
              (by rw [norm_coe_su2_gl, mul_one])
            rwa [mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
              mul_one] at h)
        change ‖(P : Matrix (Fin 2) (Fin 2) ℂ) * M *
          ((P⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖M‖
        rw [hR, norm_su2_mul_left_gl] }
  have hfun : (fun y ↦ ((P * f y * P⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) =
      L ∘ (fun y ↦ (f y : Matrix (Fin 2) (Fin 2) ℂ)) :=
    funext fun y ↦ by simp [L, Submonoid.coe_mul]
  rw [hfun, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    L.norm_iteratedFDeriv_comp_left (hf.of_le (by simp)).contDiffAt le_rfl,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private lemma norm_iteratedDeriv_left_mul_su2_eq (U : TauCeti.SU2) (f : ℝ → TauCeti.SU2)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (f y : Matrix (Fin 2) (Fin 2) ℂ)))
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun y ↦ ((U * f y : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) x‖ =
      ‖iteratedDeriv k (fun y ↦ (f y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗᵢ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun M ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) * M
      map_add' := fun A B ↦ mul_add _ A B
      map_smul' := fun c A ↦ Algebra.mul_smul_comm c _ A
      norm_map' := norm_su2_mul_left_gl U }
  have hfun : (fun y ↦ ((U * f y : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) =
      L ∘ (fun y ↦ (f y : Matrix (Fin 2) (Fin 2) ℂ)) :=
    funext fun y ↦ by simp [L, Submonoid.coe_mul]
  rw [hfun, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    L.norm_iteratedFDeriv_comp_left (hf.of_le (by simp)).contDiffAt le_rfl,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private lemma iteratedDeriv_sub_one_eq_of_pos {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℝ → A} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    iteratedDeriv j (fun y ↦ f y - 1) x = iteratedDeriv j f x := by
  rw [show (fun y ↦ f y - 1) = f - fun _ ↦ (1 : A) from rfl,
    iteratedDeriv_sub (hf.contDiffAt.of_le (by simp))
      ((contDiff_const (c := (1 : A)) (n := (⊤ : ℕ∞))).contDiffAt.of_le (by simp)),
    iteratedDeriv_const]
  simp [show j ≠ 0 by omega]

private lemma bddAbove_renormalized_deriv {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (n k : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv (k + 1)
      (fun y ↦ ((Dynamics.renormalizedAction α A n).map₀ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖) ∧
    BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv (k + 1)
      (fun y ↦ ((Dynamics.renormalizedAction α A n).map₁ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖) := by
  obtain ⟨C, _, hC⟩ := Dynamics.norm_iteratedDeriv_cocycleIterate_le zero_lt_one hA (k + 1)
  have hQ0 : 0 ≤ Dynamics.cfScaleQ α n := (Dynamics.cfScaleQ_pos hα h0 h1 n).le
  have hbd (m : ℤ) : BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv (k + 1)
      (fun y ↦ (↑(Dynamics.cocycleIterate α A m (Dynamics.cfScaleQ α n * y)) :
        Matrix (Fin 3) (Fin 3) ℝ)) x‖) := by
    refine ⟨Dynamics.cfScaleQ α n ^ (k + 1) * (C * ((m.natAbs : ℝ) + 1) ^ (k + 1)), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [congrFun (iteratedDeriv_comp_const_smul
        ((hA.cocycleIterate α m).contDiff.of_le (by simp)) (Dynamics.cfScaleQ α n)) x,
      norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hQ0]
    exact mul_le_mul_of_nonneg_left (hC α m _) (by positivity)
  simpa only [Dynamics.renormalizedAction_map₀, Dynamics.renormalizedAction_map₁] using
    ⟨hbd _, hbd _⟩

private lemma norm_iteratedDeriv_conj_prod_sub_one_le
    {E₁ E₂ E₃ Z Zinv : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hE₁ : ContDiff ℝ (⊤ : ℕ∞) E₁) (hE₂ : ContDiff ℝ (⊤ : ℕ∞) E₂)
    (hE₃ : ContDiff ℝ (⊤ : ℕ∞) E₃) (hZ : ContDiff ℝ (⊤ : ℕ∞) Z)
    (hZinv : ContDiff ℝ (⊤ : ℕ∞) Zinv)
    {r₀ : ℕ} {η C_Z : ℝ} (hη : 0 ≤ η) (hCZ : 0 ≤ C_Z) {y : ℝ}
    (hΔ₁ : ∀ j ≤ r₀, ‖iteratedDeriv j (fun u ↦ E₁ u - 1) y‖ ≤ η)
    (hΔ₂ : ∀ j ≤ r₀, ‖iteratedDeriv j (fun u ↦ E₂ u - 1) y‖ ≤ η)
    (hΔ₃ : ∀ j ≤ r₀, ‖iteratedDeriv j (fun u ↦ E₃ u - 1) y‖ ≤ η)
    (hE₂_bd : ∀ j ≤ r₀, ‖iteratedDeriv j E₂ y‖ ≤ 1)
    (hE₃_bd : ∀ j ≤ r₀, ‖iteratedDeriv j E₃ y‖ ≤ 1)
    (hZ_bd : ∀ j ≤ r₀, ‖iteratedDeriv j Z y‖ ≤ C_Z)
    (hZinv_bd : ∀ j ≤ r₀, ‖iteratedDeriv j Zinv y‖ ≤ C_Z)
    (j : ℕ) (hj : j ≤ r₀) :
    ‖iteratedDeriv j (fun u ↦ Zinv u * (E₁ u * E₂ u * E₃ u - 1) * Z u) y‖ ≤
      4 ^ r₀ * C_Z ^ 2 * ((4 ^ r₀ + 2 ^ r₀ + 1) * η) := by
  let Δ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ E₁ u - 1
  let Δ₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ E₂ u - 1
  let Δ₃ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ E₃ u - 1
  let Δ_prod : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ E₁ u * E₂ u * E₃ u - 1
  let f₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ Δ₁ u * (E₂ u * E₃ u)
  let f₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ Δ₂ u * E₃ u
  have hΔ_eq : Δ_prod = (f₁ + f₂) + Δ₃ := funext fun u ↦ by
    simp only [Pi.add_apply, Δ_prod, f₁, f₂, Δ₁, Δ₂, Δ₃]; noncomm_ring
  have hΔ₁_cd : ContDiff ℝ (⊤ : ℕ∞) Δ₁ := hE₁.sub contDiff_const
  have hΔ₂_cd : ContDiff ℝ (⊤ : ℕ∞) Δ₂ := hE₂.sub contDiff_const
  have hΔ₃_cd : ContDiff ℝ (⊤ : ℕ∞) Δ₃ := hE₃.sub contDiff_const
  have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ := hΔ₁_cd.mul (hE₂.mul hE₃)
  have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂ := hΔ₂_cd.mul hE₃
  have hΔ_cd : ContDiff ℝ (⊤ : ℕ∞) Δ_prod := ((hE₁.mul hE₂).mul hE₃).sub contDiff_const
  have hΔ_prod_bd (i : ℕ) (hi : i ≤ r₀) :
      ‖iteratedDeriv i Δ_prod y‖ ≤ (4 ^ r₀ + 2 ^ r₀ + 1) * η := by
    have h23 (m : ℕ) (hm : m ≤ i) : ‖iteratedDeriv m (fun u ↦ E₂ u * E₃ u) y‖ ≤ (2 : ℝ) ^ r₀ :=
      (norm_iteratedDeriv_mul_le_pointwise hE₂ hE₃ y m zero_le_one zero_le_one
        (fun k hk ↦ hE₂_bd k (hk.trans (hm.trans hi)))
        (fun k hk ↦ hE₃_bd k (hk.trans (hm.trans hi)))).trans (by
        rw [mul_one, mul_one]; exact pow_le_pow_right₀ one_le_two (hm.trans hi))
    have ht1 : ‖iteratedDeriv i f₁ y‖ ≤ (4 : ℝ) ^ r₀ * η :=
      (norm_iteratedDeriv_mul_le_pointwise hΔ₁_cd (hE₂.mul hE₃) y i hη (by positivity)
        (fun k hk ↦ hΔ₁ k (hk.trans hi)) h23).trans (by
        have hp : (2 : ℝ) ^ i * (2 : ℝ) ^ r₀ ≤ (4 : ℝ) ^ r₀ := by
          calc (2 : ℝ) ^ i * (2 : ℝ) ^ r₀ ≤ (2 : ℝ) ^ r₀ * (2 : ℝ) ^ r₀ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (by positivity)
            _ = (4 : ℝ) ^ r₀ := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ i * η * (2 : ℝ) ^ r₀ = ((2 : ℝ) ^ i * (2 : ℝ) ^ r₀) * η := by ring
          _ ≤ (4 : ℝ) ^ r₀ * η := mul_le_mul_of_nonneg_right hp hη)
    have ht2 : ‖iteratedDeriv i f₂ y‖ ≤ (2 : ℝ) ^ r₀ * η :=
      (norm_iteratedDeriv_mul_le_pointwise hΔ₂_cd hE₃ y i hη zero_le_one
        (fun k hk ↦ hΔ₂ k (hk.trans hi)) (fun k hk ↦ hE₃_bd k (hk.trans hi))).trans (by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hη)
    have ht3 : ‖iteratedDeriv i Δ₃ y‖ ≤ η := hΔ₃ i hi
    have hcd1 : ContDiffAt ℝ i f₁ y := hf₁_cd.contDiffAt.of_le (by simp)
    have hcd2 : ContDiffAt ℝ i f₂ y := hf₂_cd.contDiffAt.of_le (by simp)
    have hcd12 : ContDiffAt ℝ i (f₁ + f₂) y := (hf₁_cd.add hf₂_cd).contDiffAt.of_le (by simp)
    have hcd3 : ContDiffAt ℝ i Δ₃ y := hΔ₃_cd.contDiffAt.of_le (by simp)
    rw [hΔ_eq, iteratedDeriv_add hcd12 hcd3, iteratedDeriv_add hcd1 hcd2]
    exact (norm_add₃_le).trans (by linarith)
  have hnn : 0 ≤ (4 ^ r₀ + 2 ^ r₀ + 1) * η := by positivity
  have hL (i : ℕ) (hi : i ≤ j) :
      ‖iteratedDeriv i (fun u ↦ Zinv u * Δ_prod u) y‖ ≤
        (2 : ℝ) ^ r₀ * C_Z * ((4 ^ r₀ + 2 ^ r₀ + 1) * η) :=
    (norm_iteratedDeriv_mul_le_pointwise hZinv hΔ_cd y i hCZ hnn
      (fun k hk ↦ hZinv_bd k (hk.trans (hi.trans hj)))
      (fun k hk ↦ hΔ_prod_bd k (hk.trans (hi.trans hj)))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hi.trans hj)) hCZ) hnn)
  have hfin := norm_iteratedDeriv_mul_le_pointwise (hZinv.mul hΔ_cd) hZ y j
    (by positivity) hCZ hL (fun k hk ↦ hZ_bd k (hk.trans hj))
  refine hfin.trans ?_
  have h2 : (2 : ℝ) ^ j * (2 : ℝ) ^ r₀ ≤ (4 : ℝ) ^ r₀ := by
    calc (2 : ℝ) ^ j * (2 : ℝ) ^ r₀ ≤ (2 : ℝ) ^ r₀ * (2 : ℝ) ^ r₀ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity)
      _ = (4 : ℝ) ^ r₀ := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ j * ((2 : ℝ) ^ r₀ * C_Z * ((4 ^ r₀ + 2 ^ r₀ + 1) * η)) * C_Z
      = ((2 : ℝ) ^ j * (2 : ℝ) ^ r₀) * C_Z ^ 2 * ((4 ^ r₀ + 2 ^ r₀ + 1) * η) := by ring
    _ ≤ 4 ^ r₀ * C_Z ^ 2 * ((4 ^ r₀ + 2 ^ r₀ + 1) * η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg C_Z)) hnn

private lemma renormalization_su2_model_step (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hanti : Dynamics.HasAntiperiodicSU2Lift A) (r₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in Filter.atTop,
      Dynamics.IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) ∧
      ∃ (B : ℝ → TauCeti.SU2) (U : ℝ → ℝ × ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        Dynamics.IsSmoothBounded U ∧ Function.Periodic U 1 ∧ Dynamics.cNorm r₀ U < ε ∧
        (∀ x : ℝ, Dynamics.conjugateCocycle 1 (TauCeti.SU2.toSO3 ∘ B)
          (Dynamics.renormalizedAction (Int.fract α) A n).map₀ x = 1) ∧
        (∀ x : ℝ, Dynamics.conjugateCocycle (GenContFract.gaussMap^[n] (Int.fract α))
          (TauCeti.SU2.toSO3 ∘ B) (Dynamics.renormalizedAction (Int.fract α) A n).map₁ x =
          TauCeti.SU2.toSO3 (su2Model x * Dynamics.su2Exp (U x).1 (U x).2)) := by
  let α₀ : ℝ := Int.fract α
  have hα_irr : Irrational α := (Dynamics.isDualRDC_iff.mp hdual).1
  have hα₀_irr : Irrational α₀ := by
    simpa [α₀] using GenContFract.Irrational.iterate_gaussMap_fract hα_irr 0
  have hα₀_nonneg : 0 ≤ α₀ := Int.fract_nonneg α
  have hα₀_lt : α₀ < 1 := Int.fract_lt_one α
  have hα₀_pos : 0 < α₀ := lt_of_le_of_ne hα₀_nonneg hα₀_irr.ne_zero.symm
  have hdeg₀ : Dynamics.HasZeroDegreeSO3 α₀ A := (hasZeroDegreeSO3_fract_iff α hA.periodic).mpr hdeg
  let αn : ℕ → ℝ := fun n ↦ GenContFract.gaussMap^[n] α₀
  have hαn_pos (n : ℕ) : 0 < αn n :=
    lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico ⟨hα₀_nonneg, hα₀_lt⟩ n).1
      (GenContFract.Irrational.iterate_gaussMap_fract_ne_zero hα_irr n).symm
  have hαn_lt (n : ℕ) : αn n < 1 :=
    (GenContFract.iterate_gaussMap_mem_Ico ⟨hα₀_nonneg, hα₀_lt⟩ n).2
  let M : ℕ → ℕ → ℝ := fun n k ↦
    max (⨆ x : ℝ, ‖iteratedDeriv (k + 1)
          (fun y ↦ ((Dynamics.renormalizedAction α₀ A n).map₀ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
      (⨆ x : ℝ, ‖iteratedDeriv (k + 1)
          (fun y ↦ ((Dynamics.renormalizedAction α₀ A n).map₁ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
  have hM_nn (n k : ℕ) : 0 ≤ M n k := le_max_of_le_left (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  have hM_lim (k : ℕ) : Filter.Tendsto (fun n ↦ M n k) Filter.atTop (𝓝 0) := by
    have ht := Dynamics.tendsto_renormalizedAction_iteratedDeriv hA hdeg₀ hα₀_irr hα₀_pos hα₀_lt k
    simpa only [max_self] using ht.1.max ht.2
  obtain ⟨Bn, hBn_nn, hBn_lim, hBn⟩ :=
    Dynamics.tendsto_su2Lift_iteratedDeriv_bound hM_nn hM_lim r₀
  obtain ⟨C_glue, hC_glue, δ₀, hδ₀_pos, hδ₀_le, hglue⟩ := Dynamics.su2GlueNormalizer_eq_on_Icc r₀
  obtain ⟨C_exp, hC_exp, hexp⟩ := cNorm_coe_su2Exp_sub_one_le r₀
  obtain ⟨_, C_plr, _, hC_plr, hpl⟩ := Dynamics.cNorm_plateauLog_le (1 : TauCeti.SU2) r₀
  have hZp_sb := isSmoothBounded_coe_su2Geodesic_quarter (1 / 4) (Or.inl rfl)
  have hZm_sb := isSmoothBounded_coe_su2Geodesic_quarter (-1 / 4) (Or.inr rfl)
  let C_Z : ℝ := max 1 (max
    (Dynamics.cNorm r₀ (fun y ↦ (Dynamics.su2Geodesic (1 / 4) y : Matrix (Fin 2) (Fin 2) ℂ)))
    (Dynamics.cNorm r₀ (fun y ↦ (Dynamics.su2Geodesic (-1 / 4) y : Matrix (Fin 2) (Fin 2) ℂ))))
  have hCZ_ge1 : 1 ≤ C_Z := le_max_left _ _
  let C₁ : ℝ := 18 + C_exp * C_glue * 18
  have hC₁_pos : 0 < C₁ := by positivity
  let C_M : ℝ := 4 ^ r₀ * C_Z ^ 2 * ((4 ^ r₀ + 2 ^ r₀ + 1) * C₁)
  have hCM_pos : 0 < C_M := by positivity
  have hmul_lim (c : ℝ) : Filter.Tendsto (fun n ↦ c * Bn n) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hBn_lim
  have hev1 : ∀ᶠ n in Filter.atTop, 2 * Bn n ≤ 1 / 4 :=
    (hmul_lim 2).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev2 : ∀ᶠ n in Filter.atTop, 18 * Bn n ≤ δ₀ :=
    (hmul_lim 18).eventually (Iic_mem_nhds hδ₀_pos)
  have hev3 : ∀ᶠ n in Filter.atTop, C_glue * (18 * Bn n) ≤ 1 / 16 := by
    simpa only [mul_assoc] using
      (hmul_lim (C_glue * 18)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hev4 : ∀ᶠ n in Filter.atTop, C_exp * C_glue * (18 * Bn n) ≤ 1 := by
    simpa only [mul_assoc] using
      (hmul_lim (C_exp * C_glue * 18)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev5 : ∀ᶠ n in Filter.atTop, Bn n ≤ 1 :=
    hBn_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev6 : ∀ᶠ n in Filter.atTop, C_M * Bn n ≤ 1 / 4 :=
    (hmul_lim C_M).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev7 : ∀ᶠ n in Filter.atTop, C_plr * (C_M * Bn n) < ε := by
    simpa only [mul_assoc] using (hmul_lim (C_plr * C_M)).eventually (Iio_mem_nhds hε)
  have hev_all : ∀ᶠ n in Filter.atTop,
      2 * Bn n ≤ 1 / 4 ∧ 18 * Bn n ≤ δ₀ ∧ C_glue * (18 * Bn n) ≤ 1 / 16 ∧
      C_exp * C_glue * (18 * Bn n) ≤ 1 ∧ Bn n ≤ 1 ∧
      C_M * Bn n ≤ 1 / 4 ∧ C_plr * (C_M * Bn n) < ε :=
    hev1.and (hev2.and (hev3.and (hev4.and (hev5.and (hev6.and hev7)))))
  refine ((Dynamics.isDualRDC_iff.mp hdual).2.and_eventually hev_all).mono
    fun n ⟨hn_dc, hn_bd⟩ ↦ ?_
  rcases hn_bd with ⟨hn_anti, hn_δ0, hn_W16, hn_exp1, hn_B1, hn_CM4, hn_eps⟩
  refine ⟨hn_dc, ?_⟩
  obtain ⟨Ft, Gt, hFt_cont, hGt_cont, hFt_lift, hGt_lift, hsign⟩ :=
    Dynamics.renormalizedAction_hasSU2Lift_antiCommute hanti hα₀_irr hα₀_pos hα₀_lt n
  have hF0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      ((Dynamics.renormalizedAction α₀ A n).map₀ x : Matrix (Fin 3) (Fin 3) ℝ)) := by
    simp only [Dynamics.renormalizedAction_map₀]
    exact (hA.cocycleIterate α₀ _).contDiff.comp (contDiff_const.mul contDiff_id)
  have hF1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      ((Dynamics.renormalizedAction α₀ A n).map₁ x : Matrix (Fin 3) (Fin 3) ℝ)) := by
    simp only [Dynamics.renormalizedAction_map₁]
    exact (hA.cocycleIterate α₀ _).contDiff.comp (contDiff_const.mul contDiff_id)
  have hFt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Ft x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Dynamics.contDiff_of_toSO3_eq hFt_cont hF0_cd hFt_lift
  have hGt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Gt x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Dynamics.contDiff_of_toSO3_eq hGt_cont hF1_cd hGt_lift
  have hF_bdd := fun k ↦ bddAbove_renormalized_deriv hA hα₀_irr hα₀_pos hα₀_lt n k
  have hFt_bd : ∀ j ≤ r₀, ∀ x : ℝ,
      ‖iteratedDeriv (j + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ Bn n :=
    hBn n hFt_cont hF0_cd hFt_lift fun k x ↦
      (le_ciSup (hF_bdd k).1 x).trans (le_max_left _ _)
  have hGt_bd : ∀ j ≤ r₀, ∀ x : ℝ,
      ‖iteratedDeriv (j + 1) (fun y ↦ (Gt y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ Bn n :=
    hBn n hGt_cont hF1_cd hGt_lift fun k x ↦
      (le_ciSup (hF_bdd k).2 x).trans (le_max_right _ _)
  have hanti_0 :
      ‖(Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * Bn n := by
    have hcomm0 := congrArg (fun g : TauCeti.SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))
      (((Dynamics.CocycleAction.hasCommutatorSign_iff _ _).mp hsign).2 0)
    simp only [zero_add, Submonoid.coe_mul] at hcomm0
    have hzero : (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      have : (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) =
          -((Gt 1 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        simpa [αn] using hcomm0
      rw [this, neg_add_cancel]
    have hsplit : (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ)) *
          (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ)
          = (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
              (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) -
              ((Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ) * (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
                (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ) * (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [hzero, sub_zero]
        _ = _ := by noncomm_ring
    have hFt_d1 (x : ℝ) : ‖deriv (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ Bn n := by
      rw [← iteratedDeriv_one]; exact hFt_bd 0 (Nat.zero_le r₀) x
    have hGt_d1 (x : ℝ) : ‖deriv (fun y ↦ (Gt y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ Bn n := by
      rw [← iteratedDeriv_one]; exact hGt_bd 0 (Nat.zero_le r₀) x
    have hFdiff : ‖(Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
        Bn n := (norm_sub_le_of_deriv_le hFt_cd hFt_d1).trans (by
      have habs : |(0 : ℝ) - αn n| ≤ 1 := by
        rw [abs_sub_comm, sub_zero, abs_of_pos (hαn_pos n)]; exact (hαn_lt n).le
      exact mul_le_of_le_one_right (hBn_nn n) habs)
    have hGdiff : ‖(Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
        Bn n := (norm_sub_le_of_deriv_le hGt_cd hGt_d1).trans (by
      rw [show |(0 : ℝ) - 1| = 1 by norm_num, mul_one])
    rw [hsplit]
    calc ‖((Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ)) *
            (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) +
            ((Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ)‖
        ≤ ‖((Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ)) *
            (Gt 0 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
          ‖((Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (Ft 0 : Matrix (Fin 2) (Fin 2) ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(Ft 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Ft (αn n) : Matrix (Fin 2) (Fin 2) ℂ)‖ * 1 +
          ‖(Gt 0 : Matrix (Fin 2) (Fin 2) ℂ) - (Gt 1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * 1 :=
          add_le_add
            ((norm_mul_le _ _).trans (by rw [norm_coe_su2_gl (Gt 0)]))
            ((norm_mul_le _ _).trans (by rw [norm_coe_su2_gl (Ft 0)]))
      _ ≤ Bn n * 1 + Bn n * 1 := by linarith
      _ = 2 * Bn n := by ring
  obtain ⟨P, hPF0, hPG0⟩ :=
    Dynamics.su2_almost_antiCommute_normalForm (mul_nonneg zero_le_two (hBn_nn n)) hn_anti hanti_0
  let Ft' : ℝ → TauCeti.SU2 := fun x ↦ P * Ft x * P⁻¹
  let Gt' : ℝ → TauCeti.SU2 := fun x ↦ P * Gt x * P⁻¹
  have hFt'_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Ft' x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (contDiff_const.mul hFt_cd).mul contDiff_const
  have hGt'_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Gt' x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (contDiff_const.mul hGt_cd).mul contDiff_const
  have hFt'_bd (j : ℕ) (hj : j ≤ r₀) (x : ℝ) :
      ‖iteratedDeriv (j + 1) (fun y ↦ (Ft' y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ Bn n := by
    rw [norm_iteratedDeriv_conj_su2_eq P Ft hFt_cd]; exact hFt_bd j hj x
  have hGt'_bd (j : ℕ) (hj : j ≤ r₀) (x : ℝ) :
      ‖iteratedDeriv (j + 1) (fun y ↦ (Gt' y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ Bn n := by
    rw [norm_iteratedDeriv_conj_su2_eq P Gt hGt_cd]; exact hGt_bd j hj x
  let δ : ℝ := 18 * Bn n
  have hδ0 : 0 ≤ δ := mul_nonneg (by norm_num) (hBn_nn n)
  have hBn_δ : Bn n ≤ δ := by dsimp only [δ]; linarith [hBn_nn n]
  have hFt'_close (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 2) :
      ‖((Dynamics.su2Geodesic (1 / 4) (-1) * Ft' x : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ := by
    have hinv : (Dynamics.su2Geodesic (1 / 4) (-1) : Matrix (Fin 2) (Fin 2) ℂ) *
        (Dynamics.su2Geodesic (1 / 4) 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, ← Dynamics.su2Geodesic_add, neg_add_cancel,
        Dynamics.su2Geodesic_zero, OneMemClass.coe_one]
    have hmul : ((Dynamics.su2Geodesic (1 / 4) (-1) * Ft' x : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        (Dynamics.su2Geodesic (1 / 4) (-1) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((Ft' x : Matrix (Fin 2) (Fin 2) ℂ) -
            (Dynamics.su2Geodesic (1 / 4) 1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [Submonoid.coe_mul, mul_sub, hinv]
    rw [hmul, norm_su2_mul_left_gl]
    have hx_abs : |x - 0| ≤ 2 := by rw [sub_zero, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hmvt := (norm_sub_le_of_deriv_le hFt'_cd fun y ↦ by
        rw [← iteratedDeriv_one]; exact hFt'_bd 0 (Nat.zero_le r₀) y).trans
      (mul_le_mul_of_nonneg_left hx_abs (hBn_nn n))
    have h0' : ‖(Ft' 0 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Dynamics.su2Geodesic (1 / 4) 1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 16 * Bn n := by
      simpa only [Ft', su2Geodesic_quarter_one_eq_half_half] using hPF0.trans_eq (by ring)
    calc ‖(Ft' x : Matrix (Fin 2) (Fin 2) ℂ) -
            (Dynamics.su2Geodesic (1 / 4) 1 : Matrix (Fin 2) (Fin 2) ℂ)‖
        ≤ ‖(Ft' x : Matrix (Fin 2) (Fin 2) ℂ) - (Ft' 0 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖(Ft' 0 : Matrix (Fin 2) (Fin 2) ℂ) -
              (Dynamics.su2Geodesic (1 / 4) 1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Bn n * 2 + 16 * Bn n := add_le_add hmvt h0'
      _ = δ := by dsimp only [δ]; ring
  have hGt'_close (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 2) :
      ‖((Dynamics.su2AntiDiag⁻¹ * Gt' x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ := by
    have hinv : ((Dynamics.su2AntiDiag⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    have hmul : ((Dynamics.su2AntiDiag⁻¹ * Gt' x : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        ((Dynamics.su2AntiDiag⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((Gt' x : Matrix (Fin 2) (Fin 2) ℂ) -
            (Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [Submonoid.coe_mul, mul_sub, hinv]
    rw [hmul, norm_su2_mul_left_gl]
    have hx_abs : |x - 0| ≤ 2 := by rw [sub_zero, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hmvt := (norm_sub_le_of_deriv_le hGt'_cd fun y ↦ by
        rw [← iteratedDeriv_one]; exact hGt'_bd 0 (Nat.zero_le r₀) y).trans
      (mul_le_mul_of_nonneg_left hx_abs (hBn_nn n))
    have h0' : ‖(Gt' 0 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 16 * Bn n := by
      simpa only [Gt'] using hPG0.trans_eq (by ring)
    calc ‖(Gt' x : Matrix (Fin 2) (Fin 2) ℂ) -
            (Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ)‖
        ≤ ‖(Gt' x : Matrix (Fin 2) (Fin 2) ℂ) - (Gt' 0 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖(Gt' 0 : Matrix (Fin 2) (Fin 2) ℂ) -
              (Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Bn n * 2 + 16 * Bn n := add_le_add hmvt h0'
      _ = δ := by dsimp only [δ]; ring
  obtain ⟨W, hW_sb, hW_cr, hW_eq⟩ := hglue Ft' δ hδ0 hn_δ0 hFt'_cd hFt'_close
    (fun j hj x _ ↦ (hFt'_bd j hj.le x).trans hBn_δ)
  let H : ℝ → TauCeti.SU2 := Dynamics.su2GlueNormalizer Ft'
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (H x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Dynamics.contDiff_su2GlueNormalizer hFt'_cd fun x hx ↦
      (hFt'_close x hx).trans_lt ((hn_δ0.trans hδ₀_le).trans_lt (by norm_num))
  let C_n : TauCeti.SU2 := Dynamics.su2Geodesic (1 / 4) (αn n / 2)
  let B : ℝ → TauCeti.SU2 := fun x ↦ C_n * H x * P
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (contDiff_const.mul hH_cd).mul contDiff_const
  have hB_inv_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (((B x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hfun : (fun x ↦ (((B x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) =
        su2ConjTransCLM_gl ∘ fun x ↦ (B x : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun x ↦ by simp [su2ConjTransCLM_gl, coe_inv_su2_gl]
    rw [hfun]; exact su2ConjTransCLM_gl.contDiff.comp hB_cd
  let conj : ℝ → TauCeti.SU2 := Dynamics.conjugateCocycle (αn n) B Gt
  have hconj_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (conj x : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hfun : (fun x ↦ (conj x : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun x ↦ (B (x + αn n) : Matrix (Fin 2) (Fin 2) ℂ) * (Gt x : Matrix (Fin 2) (Fin 2) ℂ) *
          (((B x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun x ↦ by simp [conj, Submonoid.coe_mul]
    rw [hfun]
    exact ((hB_cd.comp (contDiff_id.add contDiff_const)).mul hGt_cd).mul hB_inv_cd
  have hB_coc1 (x : ℝ) : Dynamics.conjugateCocycle 1 B Ft x = 1 := by
    rw [Dynamics.conjugateCocycle_apply]
    calc (C_n * H (x + 1) * P) * Ft x * (C_n * H x * P)⁻¹
        = C_n * (H (x + 1) * Ft' x * (H x)⁻¹) * C_n⁻¹ := by
          dsimp only [Ft']; simp only [mul_inv_rev, mul_assoc]
      _ = C_n * 1 * C_n⁻¹ := by rw [Dynamics.su2GlueNormalizer_cocycle]
      _ = 1 := by simp
  have hsign_B := hsign.conjugate B
  have hconj_anti (x : ℝ) :
      (conj (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) = -(conj x : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hcom := ((Dynamics.CocycleAction.hasCommutatorSign_iff _ _).mp hsign_B).2 x
    simp only [Dynamics.CocycleAction.conjugate_step₀, Dynamics.CocycleAction.conjugate_step₁,
      Dynamics.CocycleAction.conjugate_map₀_apply, Dynamics.CocycleAction.conjugate_map₁_apply]
      at hcom
    change Dynamics.conjugateCocycle 1 B Ft (x + αn n) * conj x =
      Dynamics.su2NegOne * conj (x + 1) * Dynamics.conjugateCocycle 1 B Ft x at hcom
    rw [hB_coc1 (x + αn n), hB_coc1 x, one_mul, mul_one] at hcom
    have hmul : Dynamics.su2NegOne * conj x = conj (x + 1) := by
      calc Dynamics.su2NegOne * conj x
          = Dynamics.su2NegOne * (Dynamics.su2NegOne * conj (x + 1)) := by rw [← hcom]
        _ = (Dynamics.su2NegOne * Dynamics.su2NegOne) * conj (x + 1) := by rw [mul_assoc]
        _ = conj (x + 1) := by rw [Dynamics.su2NegOne_mul_self, one_mul]
    rw [← hmul, Dynamics.su2NegOne_mul]
  let M_su2 : ℝ → TauCeti.SU2 := fun x ↦ (su2Model x)⁻¹ * conj x
  have hmod_inv_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (((su2Model x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hfun : (fun x ↦ (((su2Model x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) =
        su2ConjTransCLM_gl ∘ fun x ↦ (Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) *
          (Dynamics.su2Geodesic (1 / 2) x : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun x ↦ by
        simp [su2ConjTransCLM_gl, coe_inv_su2_gl, su2Model_apply, Submonoid.coe_mul]
    rw [hfun]
    exact su2ConjTransCLM_gl.contDiff.comp
      (contDiff_const.mul (Dynamics.contDiff_coe_su2Geodesic (1 / 2)))
  have hM_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (M_su2 x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    hmod_inv_cd.mul hconj_cd
  have hM_per : Function.Periodic M_su2 1 := fun x ↦ by
    apply Subtype.ext
    have hminv : (((su2Model (x + 1))⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        -(((su2Model x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [coe_inv_su2_gl, su2Model_add_one, Matrix.conjTranspose_neg, coe_inv_su2_gl]
    simp only [M_su2, Submonoid.coe_mul, hminv, hconj_anti x, neg_mul_neg]
  let Z : ℝ → TauCeti.SU2 := fun y ↦ Dynamics.su2Geodesic (1 / 4) (y - αn n / 2)
  let Z_mat : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ (Z y : Matrix (Fin 2) (Fin 2) ℂ)
  let Zinv_mat : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun y ↦ (((Z y)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hZ_eq : Z_mat = fun y ↦ (Dynamics.su2Geodesic (1 / 4) (y - αn n / 2) :
      Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hZinv_eq : Zinv_mat = fun y ↦ (Dynamics.su2Geodesic (-1 / 4) (y - αn n / 2) :
      Matrix (Fin 2) (Fin 2) ℂ) := funext fun y ↦ by
    dsimp only [Zinv_mat, Z]; congr 1
    rw [← Dynamics.su2Geodesic_neg]; simp only [Dynamics.su2Geodesic_def]; congr 1; ring
  have hZ_sb := (Dynamics.isSmoothBounded_comp_sub_const hZp_sb (αn n / 2)).1
  have hZ_cn := (Dynamics.isSmoothBounded_comp_sub_const hZp_sb (αn n / 2)).2 r₀
  have hZinv_sb := (Dynamics.isSmoothBounded_comp_sub_const hZm_sb (αn n / 2)).1
  have hZinv_cn := (Dynamics.isSmoothBounded_comp_sub_const hZm_sb (αn n / 2)).2 r₀
  have hZ_bd (j : ℕ) (hj : j ≤ r₀) (y : ℝ) : ‖iteratedDeriv j Z_mat y‖ ≤ C_Z := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hZ_eq]
    exact (Dynamics.norm_iteratedFDeriv_le_cNorm hj (hZ_sb.2 j) y).trans
      (hZ_cn.le.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hZinv_bd (j : ℕ) (hj : j ≤ r₀) (y : ℝ) : ‖iteratedDeriv j Zinv_mat y‖ ≤ C_Z := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hZinv_eq]
    exact (Dynamics.norm_iteratedFDeriv_le_cNorm hj (hZinv_sb.2 j) y).trans
      (hZinv_cn.le.trans (le_trans (le_max_right _ _) (le_max_right _ _)))
  let W₁ : ℝ → ℝ × ℂ := fun y ↦ su2ConjSwapCLM (W (y + αn n))
  have hW₁_tr := Dynamics.isSmoothBounded_comp_sub_const hW_sb (-αn n)
  have hW₁_in_sb : Dynamics.IsSmoothBounded (fun y ↦ W (y + αn n)) := by
    simpa only [sub_neg_eq_add] using hW₁_tr.1
  have hW₁_sb : Dynamics.IsSmoothBounded W₁ := hW₁_in_sb.comp_clm_left su2ConjSwapCLM
  have hW₁_cn : Dynamics.cNorm r₀ W₁ ≤ C_glue * δ := by
    have hCLM : ‖su2ConjSwapCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hc1 := Dynamics.cNorm_comp_clm_left_le r₀ su2ConjSwapCLM hW₁_in_sb
    refine hc1.trans ((mul_le_of_le_one_left (Dynamics.cNorm_nonneg r₀ _) hCLM).trans ?_)
    have heq := hW₁_tr.2 r₀
    simpa only [sub_neg_eq_add] using heq.le.trans hW_cr
  have hW₁_0 : Dynamics.cNorm 0 W₁ ≤ 1 / 16 :=
    ((Dynamics.cNorm_mono (Nat.zero_le r₀) W₁).trans hW₁_cn).trans hn_W16
  let W₃ : ℝ → ℝ × ℂ := -W
  have hW₃_sb : Dynamics.IsSmoothBounded W₃ := hW_sb.neg
  have hW₃_cn : Dynamics.cNorm r₀ W₃ ≤ C_glue * δ := by
    simpa only [W₃, Dynamics.cNorm_neg] using hW_cr
  have hW₃_0 : Dynamics.cNorm 0 W₃ ≤ 1 / 16 :=
    ((Dynamics.cNorm_mono (Nat.zero_le r₀) W₃).trans hW₃_cn).trans hn_W16
  let E₁ : ℝ → TauCeti.SU2 := fun y ↦ Dynamics.su2Exp (W₁ y).1 (W₁ y).2
  let E₂ : ℝ → TauCeti.SU2 := fun y ↦ Dynamics.su2AntiDiag⁻¹ * Gt' y
  let E₃ : ℝ → TauCeti.SU2 := fun y ↦ Dynamics.su2Exp (W₃ y).1 (W₃ y).2
  let Δ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ (E₁ y : Matrix (Fin 2) (Fin 2) ℂ) - 1
  let Δ₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ (E₂ y : Matrix (Fin 2) (Fin 2) ℂ) - 1
  let Δ₃ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ (E₃ y : Matrix (Fin 2) (Fin 2) ℂ) - 1
  obtain ⟨hΔ₁_sb, hΔ₁_cr⟩ := hexp W₁ hW₁_sb hW₁_0
  obtain ⟨hΔ₃_sb, hΔ₃_cr⟩ := hexp W₃ hW₃_sb hW₃_0
  have hΔ₁_le : Dynamics.cNorm r₀ Δ₁ ≤ C_exp * C_glue * (18 * Bn n) :=
    hΔ₁_cr.trans ((mul_le_mul_of_nonneg_left hW₁_cn hC_exp.le).trans_eq (by dsimp only [δ]; ring))
  have hΔ₃_le : Dynamics.cNorm r₀ Δ₃ ≤ C_exp * C_glue * (18 * Bn n) :=
    hΔ₃_cr.trans ((mul_le_mul_of_nonneg_left hW₃_cn hC_exp.le).trans_eq (by dsimp only [δ]; ring))
  have hE₁_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (E₁ y : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Dynamics.contDiff_coe_su2Exp.comp hW₁_sb.1
  have hE₂_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (E₂ y : Matrix (Fin 2) (Fin 2) ℂ)) :=
    contDiff_const.mul hGt'_cd
  have hE₃_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (E₃ y : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Dynamics.contDiff_coe_su2Exp.comp hW₃_sb.1
  have hΔ₁_pt (j : ℕ) (hj : j ≤ r₀) (y : ℝ) : ‖iteratedDeriv j Δ₁ y‖ ≤ C₁ * Bn n := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (Dynamics.norm_iteratedFDeriv_le_cNorm hj (hΔ₁_sb.2 j) y).trans (hΔ₁_le.trans ?_)
    have h18 : 0 ≤ 18 * Bn n := mul_nonneg (by norm_num) (hBn_nn n)
    calc C_exp * C_glue * (18 * Bn n)
        ≤ 18 * Bn n + C_exp * C_glue * (18 * Bn n) := le_add_of_nonneg_left h18
      _ = C₁ * Bn n := by dsimp only [C₁]; ring
  have hΔ₃_pt (j : ℕ) (hj : j ≤ r₀) (y : ℝ) : ‖iteratedDeriv j Δ₃ y‖ ≤ C₁ * Bn n := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (Dynamics.norm_iteratedFDeriv_le_cNorm hj (hΔ₃_sb.2 j) y).trans (hΔ₃_le.trans ?_)
    have h18 : 0 ≤ 18 * Bn n := mul_nonneg (by norm_num) (hBn_nn n)
    calc C_exp * C_glue * (18 * Bn n)
        ≤ 18 * Bn n + C_exp * C_glue * (18 * Bn n) := le_add_of_nonneg_left h18
      _ = C₁ * Bn n := by dsimp only [C₁]; ring
  have hΔ₂_pt (j : ℕ) (hj : j ≤ r₀) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDeriv j Δ₂ y‖ ≤ C₁ * Bn n := by
    rcases j with _ | m
    · rw [iteratedDeriv_zero]
      refine (hGt'_close y ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans ?_
      have h_le : 18 ≤ C₁ := by
        dsimp only [C₁]; linarith [show 0 ≤ C_exp * C_glue * 18 by positivity]
      exact (mul_le_mul_of_nonneg_right h_le (hBn_nn n)).trans_eq' (by dsimp only [δ])
    · rw [iteratedDeriv_sub_one_eq_of_pos hE₂_cd (Nat.succ_pos m),
        norm_iteratedDeriv_left_mul_su2_eq Dynamics.su2AntiDiag⁻¹ Gt' hGt'_cd (m + 1) y]
      have h1_le : 1 ≤ C₁ := by
        dsimp only [C₁]; linarith [show 0 ≤ C_exp * C_glue * 18 by positivity]
      exact (hGt'_bd m (by omega) y).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (hBn_nn n))
  have hE₁_bd (j : ℕ) (hj : j ≤ r₀) (y : ℝ) :
      ‖iteratedDeriv j (fun u ↦ (E₁ u : Matrix (Fin 2) (Fin 2) ℂ)) y‖ ≤ 1 := by
    rcases j with _ | m
    · rw [iteratedDeriv_zero, norm_coe_su2_gl]
    · rw [← iteratedDeriv_sub_one_eq_of_pos hE₁_cd (Nat.succ_pos m) y,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (Dynamics.norm_iteratedFDeriv_le_cNorm hj (hΔ₁_sb.2 (m + 1)) y).trans
        (hΔ₁_le.trans (by simpa only [mul_assoc] using hn_exp1))
  have hE₃_bd (j : ℕ) (hj : j ≤ r₀) (y : ℝ) :
      ‖iteratedDeriv j (fun u ↦ (E₃ u : Matrix (Fin 2) (Fin 2) ℂ)) y‖ ≤ 1 := by
    rcases j with _ | m
    · rw [iteratedDeriv_zero, norm_coe_su2_gl]
    · rw [← iteratedDeriv_sub_one_eq_of_pos hE₃_cd (Nat.succ_pos m) y,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (Dynamics.norm_iteratedFDeriv_le_cNorm hj (hΔ₃_sb.2 (m + 1)) y).trans
        (hΔ₃_le.trans (by simpa only [mul_assoc] using hn_exp1))
  have hE₂_bd (j : ℕ) (hj : j ≤ r₀) (y : ℝ) :
      ‖iteratedDeriv j (fun u ↦ (E₂ u : Matrix (Fin 2) (Fin 2) ℂ)) y‖ ≤ 1 := by
    rcases j with _ | m
    · rw [iteratedDeriv_zero, norm_coe_su2_gl]
    · rw [norm_iteratedDeriv_left_mul_su2_eq Dynamics.su2AntiDiag⁻¹ Gt' hGt'_cd (m + 1) y]
      exact (hGt'_bd m (by omega) y).trans hn_B1
  let R_diff : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦
    Zinv_mat y * (((E₁ y * E₂ y * E₃ y : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1) * Z_mat y
  have hR_bd (j : ℕ) (hj : j ≤ r₀) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDeriv j R_diff y‖ ≤ C_M * Bn n := by
    have hbd := norm_iteratedDeriv_conj_prod_sub_one_le hE₁_cd hE₂_cd hE₃_cd
      (hZ_eq ▸ hZ_sb.1) (hZinv_eq ▸ hZinv_sb.1)
      (mul_nonneg hC₁_pos.le (hBn_nn n)) (by linarith)
      (fun k hk ↦ hΔ₁_pt k hk y) (fun k hk ↦ hΔ₂_pt k hk y hy)
      (fun k hk ↦ hΔ₃_pt k hk y) (fun k hk ↦ hE₂_bd k hk y)
      (fun k hk ↦ hE₃_bd k hk y) (fun k hk ↦ hZ_bd k hk y)
      (fun k hk ↦ hZinv_bd k hk y) j hj
    have hR_eq : R_diff = fun u ↦ Zinv_mat u * ((E₁ u : Matrix (Fin 2) (Fin 2) ℂ) *
        (E₂ u : Matrix (Fin 2) (Fin 2) ℂ) * (E₃ u : Matrix (Fin 2) (Fin 2) ℂ) - 1) * Z_mat u :=
      funext fun u ↦ by simp only [R_diff, Submonoid.coe_mul]
    rw [hR_eq]
    refine hbd.trans_eq ?_
    dsimp only [C_M]; ring
  have hM_eq_Icc (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      M_su2 y = (Z y)⁻¹ * (E₁ y * E₂ y * E₃ y) * Z y := by
    have hy02 : y ∈ Set.Icc (0 : ℝ) 2 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    have hya02 : y + αn n ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by linarith [hy.1, hαn_pos n], by linarith [hy.2, hαn_lt n]⟩
    have hH1 := hW_eq (y + αn n) hya02
    have hH0 := hW_eq y hy02
    have hCH1 : C_n * H (y + αn n) =
        Dynamics.su2Geodesic (1 / 4) (-y - αn n / 2) *
          Dynamics.su2Exp (W (y + αn n)).1 (W (y + αn n)).2 := by
      dsimp only [C_n, H]; rw [hH1, ← mul_assoc, ← Dynamics.su2Geodesic_add]; congr 2; ring
    have hCH0_inv : (C_n * H y)⁻¹ = E₃ y * Z y := by
      dsimp only [C_n, H, E₃, Z, W₃]
      rw [hH0, mul_inv_rev, mul_inv_rev, ← Dynamics.su2Exp_neg, ← Dynamics.su2Geodesic_neg,
        ← Dynamics.su2Geodesic_neg, mul_assoc, ← Dynamics.su2Geodesic_add, neg_neg,
        ← sub_eq_add_neg]
      rfl
    have hmod_inv : (su2Model y)⁻¹ =
        Dynamics.su2Geodesic (1 / 4) (-2 * y) * Dynamics.su2AntiDiag⁻¹ := by
      rw [su2Model_apply, mul_inv_rev, ← Dynamics.su2Geodesic_neg]
      congr 1; simp only [Dynamics.su2Geodesic_def]; congr 1; ring
    have hconj_y : conj y = (C_n * H (y + αn n)) * Gt' y * (C_n * H y)⁻¹ := by
      simp only [conj, Dynamics.conjugateCocycle_apply, B, Gt', mul_inv_rev, mul_assoc]
    have hZ_inv : (Z y)⁻¹ = Dynamics.su2Geodesic (1 / 4) (-y + αn n / 2) := by
      dsimp only [Z]; rw [← Dynamics.su2Geodesic_neg]; congr 1; ring
    calc M_su2 y
        = (Dynamics.su2Geodesic (1 / 4) (-2 * y) * Dynamics.su2AntiDiag⁻¹) *
            ((Dynamics.su2Geodesic (1 / 4) (-y - αn n / 2) *
              Dynamics.su2Exp (W (y + αn n)).1 (W (y + αn n)).2) * Gt' y * (E₃ y * Z y)) := by
          dsimp only [M_su2]; rw [hconj_y, hCH1, hCH0_inv, hmod_inv]
      _ = Dynamics.su2Geodesic (1 / 4) (-2 * y) *
            (Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Geodesic (1 / 4) (-y - αn n / 2)) *
            Dynamics.su2Exp (W (y + αn n)).1 (W (y + αn n)).2 * Gt' y * E₃ y * Z y := by
          simp only [mul_assoc]
      _ = (Dynamics.su2Geodesic (1 / 4) (-2 * y) *
            Dynamics.su2Geodesic (1 / 4) (y + αn n / 2)) *
            (Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Exp (W (y + αn n)).1 (W (y + αn n)).2 *
              Dynamics.su2AntiDiag) * (Dynamics.su2AntiDiag⁻¹ * Gt' y) * E₃ y * Z y := by
          rw [su2AntiDiag_inv_mul_su2Geodesic, show -(-y - αn n / 2) = y + αn n / 2 by ring]
          simp only [mul_assoc, mul_inv_cancel_left]
      _ = (Z y)⁻¹ * (E₁ y * E₂ y * E₃ y) * Z y := by
          rw [← Dynamics.su2Geodesic_add, show -2 * y + (y + αn n / 2) = -y + αn n / 2 by ring,
            ← hZ_inv, su2AntiDiag_inv_conj_su2Exp]
          simp only [E₁, E₂, W₁, su2ConjSwapCLM, LinearMap.mkContinuous_apply,
            LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  have hM_diff_Ioo (j : ℕ) (hj : j ≤ r₀) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
      ‖iteratedDeriv j (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) y‖ ≤ C_M * Bn n := by
    have hev : (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) =ᶠ[𝓝 y] R_diff :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun u hu ↦ by
        have hMu := congrArg (fun g : TauCeti.SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))
          (hM_eq_Icc u ⟨hu.1.le, hu.2.le⟩)
        simp only [hMu, R_diff, Zinv_mat, Z_mat, mul_sub, sub_mul,
          mul_one, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    rw [hev.iteratedDeriv_eq]
    exact hR_bd j hj y ⟨hy.1.le, hy.2.le⟩
  have hM_diff_Icc (j : ℕ) (hj : j ≤ r₀) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDeriv j (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) y‖ ≤ C_M * Bn n := by
    have hcont : Continuous fun u : ℝ ↦
        ‖iteratedDeriv j (fun v ↦ (M_su2 v : Matrix (Fin 2) (Fin 2) ℂ) - 1) u‖ :=
      ((hM_cd.sub contDiff_const).continuous_iteratedDeriv j (by simp)).norm
    have hclosed : IsClosed {u : ℝ | ‖iteratedDeriv j
        (fun v ↦ (M_su2 v : Matrix (Fin 2) (Fin 2) ℂ) - 1) u‖ ≤ C_M * Bn n} :=
      isClosed_le hcont continuous_const
    rw [← closure_Ioo (zero_ne_one' ℝ)] at hy
    exact hclosed.closure_subset_iff.mpr (fun u hu ↦ hM_diff_Ioo j hj u hu) hy
  have hM_diff_all (j : ℕ) (hj : j ≤ r₀) (x : ℝ) :
      ‖iteratedDeriv j (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) x‖ ≤ C_M * Bn n := by
    let t : ℝ := Int.fract x
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hper_f : Function.Periodic (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) 1 :=
      fun u ↦ by simp [hM_per u]
    have heq_f : (fun u ↦ (M_su2 (u + ((⌊x⌋ : ℤ) : ℝ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1) =
        fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1 :=
      funext fun u ↦ by simpa [smul_eq_mul, mul_one] using hper_f.zsmul ⌊x⌋ u
    have hxt : x = t + ((⌊x⌋ : ℤ) : ℝ) := by dsimp only [t]; rw [Int.fract]; ring
    have heq_d : iteratedDeriv j (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) x =
        iteratedDeriv j (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) t := by
      conv_lhs => rw [hxt]
      rw [← congrFun (iteratedDeriv_comp_add_const j
          (fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1) ((⌊x⌋ : ℤ) : ℝ)) t]
      have hshift : (fun u ↦ (M_su2 (u + ((⌊x⌋ : ℤ) : ℝ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1) =
          fun u ↦ (M_su2 u : Matrix (Fin 2) (Fin 2) ℂ) - 1 := heq_f
      rw [show (fun x_1 ↦ (M_su2 (x_1 + ((⌊x⌋ : ℤ) : ℝ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1) =
          _ from hshift]
    rw [heq_d]; exact hM_diff_Icc j hj t ht
  obtain ⟨hpl_sb, _, hpl_cr⟩ := hpl M_su2 (C_M * Bn n) (mul_nonneg hCM_pos.le (hBn_nn n))
    (hn_CM4.trans (by norm_num)) hM_cd
    (fun x _ ↦ by simpa only [one_mul, iteratedDeriv_zero] using hM_diff_all 0 (Nat.zero_le r₀) x)
    (fun j hj x _ ↦ by
      rw [← iteratedDeriv_sub_one_eq_of_pos hM_cd (Nat.succ_pos j) x]
      exact hM_diff_all (j + 1) hj x)
  let U : ℝ → ℝ × ℂ := fun x ↦ Dynamics.su2LogCoord (M_su2 x)
  have hU_per : Function.Periodic U 1 := fun x ↦ by dsimp only [U]; rw [hM_per x]
  have hU_local (x : ℝ) :
      U =ᶠ[𝓝 x] fun y ↦ Dynamics.su2PlateauLog 1 M_su2 (y - (⌊x⌋ : ℝ)) := by
    let s : Set ℝ := Set.Ioo ((⌊x⌋ : ℝ) - 3 / 4) ((⌊x⌋ : ℝ) + 7 / 4)
    have hxs : x ∈ s := ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxs) fun y hy ↦ ?_
    have hper_y : U y = U (y - (⌊x⌋ : ℝ)) := by
      have := hU_per.zsmul ⌊x⌋ (y - (⌊x⌋ : ℝ))
      simpa [zsmul_eq_mul, mul_one, sub_add_cancel] using this
    have hy_mem : y - (⌊x⌋ : ℝ) ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hper_y]
    simpa only [U, one_mul] using (Dynamics.su2PlateauLog_eq_su2LogCoord 1 M_su2 hy_mem).symm
  have hU_cd : ContDiff ℝ (⊤ : ℕ∞) U := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact ((hpl_sb.1.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (hU_local x)
  have hU_deriv (j : ℕ) (x : ℝ) :
      iteratedDeriv j U x = iteratedDeriv j (Dynamics.su2PlateauLog 1 M_su2) (Int.fract x) := by
    rw [(hU_local x).iteratedDeriv_eq,
      show (fun y ↦ Dynamics.su2PlateauLog 1 M_su2 (y - (⌊x⌋ : ℝ))) =
        fun y ↦ Dynamics.su2PlateauLog 1 M_su2 (y + (-(⌊x⌋ : ℝ))) from
          funext fun y ↦ by rw [sub_eq_add_neg],
      congrFun (iteratedDeriv_comp_add_const j (Dynamics.su2PlateauLog 1 M_su2) (-(⌊x⌋ : ℝ))) x,
      ← sub_eq_add_neg, Int.fract]
  have hU_sb : Dynamics.IsSmoothBounded U := ⟨hU_cd, fun j ↦ by
    obtain ⟨K, hK⟩ := hpl_sb.2 j
    refine ⟨K, ?_⟩; rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hU_deriv j x,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hK ⟨Int.fract x, rfl⟩⟩
  have hU_cr : Dynamics.cNorm r₀ U ≤ Dynamics.cNorm r₀ (Dynamics.su2PlateauLog 1 M_su2) := by
    refine Finset.sum_le_sum fun j _ ↦ Dynamics.derivSup_le fun x ↦ ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hU_deriv j x,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact Dynamics.norm_iteratedFDeriv_le_derivSup (hpl_sb.2 j) (Int.fract x)
  have hU_small : Dynamics.cNorm r₀ U < ε := hU_cr.trans_lt (hpl_cr.trans_lt hn_eps)
  have hM_exp (x : ℝ) : su2Model x * Dynamics.su2Exp (U x).1 (U x).2 = conj x := by
    have hnorm0 : ‖(M_su2 x : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ C_M * Bn n := by
      simpa only [iteratedDeriv_zero] using hM_diff_all 0 (Nat.zero_le r₀) x
    have hnorm_lt : ‖(M_su2 x : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 1 / 2 :=
      hnorm0.trans_lt (hn_CM4.trans_lt (by norm_num))
    rw [show Dynamics.su2Exp (U x).1 (U x).2 = M_su2 x from
      Dynamics.su2Exp_su2LogCoord (Dynamics.su2DistOneSq_lt_one_of_norm_lt hnorm_lt)]
    simp only [M_su2, mul_inv_cancel_left]
  refine ⟨B, U, hB_cd, hU_sb, hU_per, hU_small, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hto := congrArg TauCeti.SU2.toSO3 (hB_coc1 x)
    simpa [Dynamics.conjugateCocycle_apply, map_mul, map_inv, hFt_lift, α₀] using hto
  · have hto := congrArg TauCeti.SU2.toSO3 (hM_exp x)
    simpa only [Function.comp_apply, conj, Dynamics.conjugateCocycle_apply, map_mul, map_inv,
      hGt_lift, su2Model_apply, α₀, αn] using hto.symm

end GlobalGluing

/-! ### Section 3: Proposition 1 — Renormalization Representatives in Normal Form -/

section PropositionOne

/-- **Exact model normal form for renormalization representatives**: if `(α, A)` is `C^∞`
`1`-periodic in `SO(3)`, has zero degree, is not homotopic to any constant loop, and
`α ∈ IsDualRDC γ τ`, then infinitely many renormalization steps `n` are smoothly conjugate in
`SO(3)` to the exact model `(α_n, toSO3 ∘ su2Model)`. -/
theorem prop1_renormalization_exact_model (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c)) :
    ∃ᶠ n in Filter.atTop,
      Dynamics.IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) ∧
      ∃ B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 3) (Fin 3) ℝ)) ∧
        (Dynamics.renormalizedAction (Int.fract α) A n).conjugate B =
          Dynamics.CocycleAction.ofPeriodic (GenContFract.gaussMap^[n] (Int.fract α))
            (TauCeti.SU2.toSO3 ∘ su2Model) := by
  have hanti := not_homotopic_const_implies_hasAntiperiodicSU2Lift hA.continuous hA.periodic hnon
  obtain ⟨ε, hε, r₀, hkam⟩ := localKam_exact_reducibility γ τ
  refine (renormalization_su2_model_step γ τ α hdual hA hdeg hanti r₀ ε hε).mono
    fun n ⟨hn_dc, B_gl, U, hB_gl_cd, hU_sb, hU_per, hU_small, hB0, hB1⟩ ↦ ?_
  obtain ⟨Φ, hΦ_reg, hΦ_conj⟩ :=
    hkam (GenContFract.gaussMap^[n] (Int.fract α)) U hn_dc hU_sb hU_per hU_small
  let B_su2 : ℝ → TauCeti.SU2 := fun x ↦ Φ x * B_gl x
  let B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := TauCeti.SU2.toSO3 ∘ B_su2
  have hB_su2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B_su2 x : Matrix (Fin 2) (Fin 2) ℂ)) :=
    hΦ_reg.contDiff.mul hB_gl_cd
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 3) (Fin 3) ℝ)) :=
    Dynamics.contDiff_toSO3_of_su2 hB_su2_cd
  have hB_eq : B = fun x ↦ (TauCeti.SU2.toSO3 ∘ Φ) x * (TauCeti.SU2.toSO3 ∘ B_gl) x :=
    funext fun x ↦ map_mul TauCeti.SU2.toSO3 (Φ x) (B_gl x)
  refine ⟨hn_dc, B, hB_cd,
    Dynamics.CocycleAction.ext
      (by simp only [Dynamics.CocycleAction.conjugate_step₀,
        Dynamics.renormalizedAction_step₀, Dynamics.CocycleAction.ofPeriodic_step₀])
      (funext fun x ↦ ?_)
      (by simp only [Dynamics.CocycleAction.conjugate_step₁,
        Dynamics.renormalizedAction_step₁, Dynamics.CocycleAction.ofPeriodic_step₁])
      (funext fun x ↦ ?_)⟩
  · have hcomp : Dynamics.conjugateCocycle 1 B
        (Dynamics.renormalizedAction (Int.fract α) A n).map₀ x =
        Dynamics.conjugateCocycle 1 (TauCeti.SU2.toSO3 ∘ Φ)
          (Dynamics.conjugateCocycle 1 (TauCeti.SU2.toSO3 ∘ B_gl)
            (Dynamics.renormalizedAction (Int.fract α) A n).map₀) x := by
      rw [hB_eq, ← Dynamics.conjugateCocycle_comp]
    rw [Dynamics.CocycleAction.conjugate_map₀_apply, Dynamics.renormalizedAction_step₀, hcomp]
    simp only [hB0, Dynamics.conjugateCocycle_apply, Function.comp_apply,
      congrArg TauCeti.SU2.toSO3 (hΦ_reg.periodic x), mul_one, mul_inv_cancel,
      Dynamics.CocycleAction.ofPeriodic_map₀_apply]
  · have hcomp : Dynamics.conjugateCocycle (GenContFract.gaussMap^[n] (Int.fract α)) B
        (Dynamics.renormalizedAction (Int.fract α) A n).map₁ x =
        Dynamics.conjugateCocycle (GenContFract.gaussMap^[n] (Int.fract α)) (TauCeti.SU2.toSO3 ∘ Φ)
          (Dynamics.conjugateCocycle (GenContFract.gaussMap^[n] (Int.fract α))
            (TauCeti.SU2.toSO3 ∘ B_gl) (Dynamics.renormalizedAction (Int.fract α) A n).map₁) x := by
      rw [hB_eq, ← Dynamics.conjugateCocycle_comp]
    rw [Dynamics.CocycleAction.conjugate_map₁_apply, Dynamics.renormalizedAction_step₁, hcomp]
    have hU_eq : (fun y ↦ TauCeti.SU2.toSO3 (su2Model y * Dynamics.su2Exp (U y).1 (U y).2)) =
        Dynamics.conjugateCocycle (GenContFract.gaussMap^[n] (Int.fract α))
          (TauCeti.SU2.toSO3 ∘ B_gl) (Dynamics.renormalizedAction (Int.fract α) A n).map₁ :=
      funext fun y ↦ (hB1 y).symm
    rw [← hU_eq, Dynamics.conjugateCocycle_apply]
    simp only [Function.comp_apply, ← map_inv, ← map_mul,
      Dynamics.CocycleAction.ofPeriodic_map₁_apply]
    rw [← Dynamics.conjugateCocycle_apply (α := GenContFract.gaussMap^[n] (Int.fract α)) Φ
      (fun y ↦ su2Model y * Dynamics.su2Exp (U y).1 (U y).2) x, hΦ_conj x]

/-- **Proposition 1 (`article.tex` lines 261-274)**: for any `δ > 0`, a smooth `1`-periodic
`SO(3)` cocycle of zero degree, non-homotopic to constants, with `α ∈ IsDualRDC γ τ` admits
infinitely many renormalization steps `n` smoothly conjugate in `SO(3)` to the normal form
`(α_n, toSO3 ∘ (su2Model * su2Exp 0 z_n))` with `‖z_n‖ < δ`, together with the anti-commutation
and complex-conjugation laws of `su2AntiDiag`. -/
theorem prop1_renormalization_normalForm (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n in Filter.atTop,
      Dynamics.IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) ∧
      ∃ (B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (z : ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 3) (Fin 3) ℝ)) ∧
        ‖z‖ < δ ∧
        ((Dynamics.renormalizedAction (Int.fract α) A n).conjugate B =
          Dynamics.CocycleAction.ofPeriodic (GenContFract.gaussMap^[n] (Int.fract α))
            (TauCeti.SU2.toSO3 ∘ fun y ↦ su2Model y * Dynamics.su2Exp 0 z)) ∧
        (∀ x : ℝ, Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) x *
          Dynamics.su2AntiDiag⁻¹ = Dynamics.su2Geodesic (1 / 2) (-x)) ∧
        ((Dynamics.su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ) * Dynamics.su2Bracket 0 z *
          ((Dynamics.su2AntiDiag⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          Dynamics.su2Bracket 0 (starRingEnd ℂ z)) := by
  refine (prop1_renormalization_exact_model γ τ α hdual hA hdeg hnon).mono
    fun n ⟨hn_dc, B, hB_cd, hconj⟩ ↦ ?_
  refine ⟨hn_dc, B, 0, hB_cd, by simpa using hδ, ?_,
    fun x ↦ Dynamics.su2AntiDiag_conj_su2Geodesic (1 / 2) x, by simp⟩
  simpa only [Dynamics.su2Exp_zero, mul_one] using hconj

end PropositionOne

end Papers.arxiv_2602_08514

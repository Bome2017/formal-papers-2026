module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23147.ChainRule

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.MetricSpace.Dilation
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Correlated Quadratic Comparison and Main Matrix-Family Estimate

Formalizes Proposition 3.1 and Theorem 1.1 for finite
matrix families under standard Lean axioms for Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound* (`arXiv:2609.23147`,
Sections 1 and 3).

## Main declarations

- `Papers.arxiv_2609_23147.quadCompConst`,
  `Papers.arxiv_2609_23147.correlated_quad_comparison`: Proposition 3.1 (`\label{prop:Q}`,
  `\eqref{eq:Qbound}`), `Q ≤ C (D S + B W)`.
- `Papers.arxiv_2609_23147.matrixMainConst`,
  `Papers.arxiv_2609_23147.matrix_family_main_bound_finset`,
  `Papers.arxiv_2609_23147.matrix_family_p_bound_finset`,
  `Papers.arxiv_2609_23147.exists_matrix_family_main_bound_finset`: Theorem 1.1
  (`\label{thm:main}`, `\eqref{eq:main}` and `\eqref{eq:pbound}`) on nonempty finite matrix
  families.

## Source correspondence

- `arXiv:2609.23147`, Section 3 (`\label{prop:Q}`, `\eqref{eq:Qbound}`, `\eqref{eq:symmetrization}`,
  `\eqref{eq:quadratic-closure}`): `correlated_quad_comparison`.
- `arXiv:2609.23147`, Section 1 (`\label{thm:main}`, `\eqref{eq:main}`, `\eqref{eq:pbound}`):
  `matrix_family_main_bound_finset`, `matrix_family_p_bound_finset`,
  `exists_matrix_family_main_bound_finset`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

/-! ### Private Gaussian Second-Moment and Symmetrization Helpers -/

private lemma csSup_image_le_of_forall'' {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} {b : ℝ} (hf : ∀ x ∈ S, f x ≤ b) : sSup (f '' S) ≤ b :=
  csSup_le (hS.image f) fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hf x hx

private lemma abs_sSup_image_sub_le_of_forall {α : Type*} {S : Set α} (hS : S.Nonempty)
    {g₁ g₂ : α → ℝ} (hb1 : BddAbove (g₁ '' S)) (hb2 : BddAbove (g₂ '' S)) {b : ℝ}
    (hdiff : ∀ a ∈ S, |g₁ a - g₂ a| ≤ b) :
    |sSup (g₁ '' S) - sSup (g₂ '' S)| ≤ b := by
  have h12 : sSup (g₁ '' S) ≤ sSup (g₂ '' S) + b := by
    refine csSup_image_le_of_forall'' hS fun a ha ↦ ?_
    have hle := le_csSup hb2 ⟨a, ha, rfl⟩
    linarith [(abs_le.mp (hdiff a ha)).2]
  have h21 : sSup (g₂ '' S) ≤ sSup (g₁ '' S) + b := by
    refine csSup_image_le_of_forall'' hS fun a ha ↦ ?_
    have hle := le_csSup hb1 ⟨a, ha, rfl⟩
    linarith [(abs_le.mp (hdiff a ha)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_sSup_of_abs_le {α X : Type*} [TopologicalSpace X] (S : Set α)
    {f : α → X → ℝ} (_hf : ∀ a, Continuous (f a))
    {M : X → X → ℝ} (hM0 : ∀ x, M x x = 0) (hMc : ∀ x, Continuous (M x))
    (hdiff : ∀ x y, |sSup ((fun a ↦ f a x) '' S) - sSup ((fun a ↦ f a y) '' S)| ≤ M x y) :
    Continuous (fun x ↦ sSup ((fun a ↦ f a x) '' S)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (M x) (𝓝 x) (𝓝 0) := hM0 x ▸ (hMc x).continuousAt
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun y ↦ (Real.norm_eq_abs _).trans_le ((abs_sub_comm _ _).trans_le (hdiff x y))) hlim

private lemma integrable_finset_sup'_stdGaussian' {n : ℕ} {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun z ↦ s.sup' hs (fun i ↦ f i z)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine (h1.sup h2).congr (ae_of_all _ fun z ↦ ?_)
      exact (Finset.sup'_insert ht (f := fun i ↦ f i z)).symm

private lemma abs_coord_le_norm' {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |g i| ≤ ‖g‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j ↦ (g j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma continuous_coord' {n : ℕ} (i : Fin n) :
    Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ g i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

private lemma integrable_norm_sq_stdGaussian (n : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h := (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal 2)
    (by simp)).integrable_norm_rpow (by norm_num) (by simp)
  exact h.congr (ae_of_all _ fun g ↦ by simp)

private lemma integrable_coord_mul_stdGaussian {n : ℕ} (i j : Fin n) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ g i * g j)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h2 := integrable_norm_sq_stdGaussian n
  have hc : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ g i * g j) :=
    (continuous_coord' i).mul (continuous_coord' j)
  refine h2.mono' hc.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (abs_coord_le_norm' g i) (abs_coord_le_norm' g j) (abs_nonneg _) (norm_nonneg _)

private lemma integral_sq_inner_stdGaussian {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∫ g : EuclideanSpace ℝ (Fin n), ⟪v, g⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ‖v‖ ^ 2 := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ v
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map L = gaussianReal 0 (‖v‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
    congr 1; ext; simp [NNReal.coe_pow]
  have h1 := TauCeti.Probability.integral_sq_gaussianReal 0 (‖v‖₊ ^ 2)
  rw [← hmap, integral_map L.continuous.measurable.aemeasurable
    (continuous_pow 2).aestronglyMeasurable] at h1
  have hcongr : (∫ g, ⟪v, g⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ g, (L g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun g ↦ by simp [L])
  rw [hcongr, h1]
  simp [NNReal.coe_pow]

private lemma integrable_sq_inner_stdGaussian {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪v, g⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ((integrable_norm_sq_stdGaussian n).const_mul (‖v‖ ^ 2)).mono'
    ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |⟪v, g⟫| ^ 2 ≤ (‖v‖ * ‖g‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v g) 2
    _ = ‖v‖ ^ 2 * ‖g‖ ^ 2 := by ring

private lemma integral_coord_mul_stdGaussian {n : ℕ} (i j : Fin n) :
    ∫ g : EuclideanSpace ℝ (Fin n), g i * g j ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      if i = j then 1 else 0 := by
  let ei : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i 1
  let ej : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j 1
  have hei : ∀ g : EuclideanSpace ℝ (Fin n), g i = ⟪ei, g⟫ := fun g ↦ by
    simp [ei, PiLp.inner_apply]
  have hej : ∀ g : EuclideanSpace ℝ (Fin n), g j = ⟪ej, g⟫ := fun g ↦ by
    simp [ej, PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ g : EuclideanSpace ℝ (Fin n), g i * g i = ⟪ei, g⟫ ^ 2 := fun g ↦ by
      rw [hei g, sq]
    simp_rw [hsq]
    rw [integral_sq_inner_stdGaussian ei]
    simp [ei, PiLp.norm_single]
  · have hpol : ∀ g : EuclideanSpace ℝ (Fin n),
        g i * g j = (1 / 4 : ℝ) * (⟪ei + ej, g⟫ ^ 2 - ⟪ei - ej, g⟫ ^ 2) := fun g ↦ by
      rw [inner_add_left, inner_sub_left, ← hei g, ← hej g]
      ring
    simp_rw [hpol]
    rw [integral_const_mul,
      integral_sub (integrable_sq_inner_stdGaussian (ei + ej))
        (integrable_sq_inner_stdGaussian (ei - ej)),
      integral_sq_inner_stdGaussian (ei + ej), integral_sq_inner_stdGaussian (ei - ej)]
    have horth : ⟪ei, ej⟫ = 0 := by
      simp [ei, ej, PiLp.inner_apply, PiLp.single_apply, hij]
    have hplus : ‖ei + ej‖ ^ 2 = ‖ei‖ ^ 2 + ‖ej‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    have hminus : ‖ei - ej‖ ^ 2 = ‖ei‖ ^ 2 + ‖ej‖ ^ 2 := by
      rw [norm_sub_sq_real, horth]; ring
    rw [hplus, hminus]
    simp [hij]

private lemma integral_norm_sq_transpose_toEuclideanLin {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin m), ‖Aᵀ.toEuclideanLin g‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = Matrix.matrixFrobNorm A ^ 2 := by
  have hpt : ∀ g : EuclideanSpace ℝ (Fin m),
      ‖Aᵀ.toEuclideanLin g‖ ^ 2 =
        ∑ j : Fin d, ∑ i : Fin m, ∑ k : Fin m, (A i j * A k j) * (g i * g k) := fun g ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (∑ i : Fin m, Aᵀ j i * g i) ^ 2 = _
    simp only [Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_coord_mul_stdGaussian i k).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_coord_mul_stdGaussian i k).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_coord_mul_stdGaussian _ k).const_mul _]
  simp_rw [integral_const_mul, integral_coord_mul_stdGaussian]
  rw [Matrix.matrixFrobNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [sq, Real.norm_eq_abs]
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma mul_transpose_toEuclideanLin_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) :
    (A * Aᵀ).toEuclideanLin g = A.toEuclideanLin (Aᵀ.toEuclideanLin g) := by
  ext i
  change ((A * Aᵀ).mulVec g.ofLp) i = (A.mulVec (Aᵀ.mulVec g.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma quad_diff_rotation_identity {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (g g' : EuclideanSpace ℝ (Fin m)) :
    ‖Aᵀ.toEuclideanLin g‖ ^ 2 - ‖Aᵀ.toEuclideanLin g'‖ ^ 2 =
      2 * ⟪(1 / Real.sqrt 2 : ℝ) • g + (1 / Real.sqrt 2 : ℝ) • g',
        (A * Aᵀ).toEuclideanLin ((1 / Real.sqrt 2 : ℝ) • g - (1 / Real.sqrt 2 : ℝ) • g')⟫ := by
  let u : EuclideanSpace ℝ (Fin m) := (1 / Real.sqrt 2 : ℝ) • g + (1 / Real.sqrt 2 : ℝ) • g'
  let v : EuclideanSpace ℝ (Fin m) := (1 / Real.sqrt 2 : ℝ) • g - (1 / Real.sqrt 2 : ℝ) • g'
  change ‖Aᵀ.toEuclideanLin g‖ ^ 2 - ‖Aᵀ.toEuclideanLin g'‖ ^ 2 =
    2 * ⟪u, (A * Aᵀ).toEuclideanLin v⟫
  have hadj : ⟪u, A.toEuclideanLin (Aᵀ.toEuclideanLin v)⟫ =
      ⟪Aᵀ.toEuclideanLin u, Aᵀ.toEuclideanLin v⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hu : Aᵀ.toEuclideanLin u =
      (1 / Real.sqrt 2 : ℝ) • Aᵀ.toEuclideanLin g +
        (1 / Real.sqrt 2 : ℝ) • Aᵀ.toEuclideanLin g' := by
    dsimp [u]; rw [map_add, map_smul, map_smul]
  have hv : Aᵀ.toEuclideanLin v =
      (1 / Real.sqrt 2 : ℝ) • Aᵀ.toEuclideanLin g -
        (1 / Real.sqrt 2 : ℝ) • Aᵀ.toEuclideanLin g' := by
    dsimp [v]; rw [map_sub, map_smul, map_smul]
  rw [mul_transpose_toEuclideanLin_apply, hadj, hu, hv, inner_add_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (Aᵀ.toEuclideanLin g') (Aᵀ.toEuclideanLin g)]
  simp only [starRingEnd_apply, star_trivial, one_div]
  ring_nf
  rw [inv_pow, Real.sq_sqrt zero_le_two]
  ring

private lemma map_prod_ortho_stdGaussian (m : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin m)))).map
        (fun gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          ((1 / Real.sqrt 2 : ℝ) • gg.1 + (1 / Real.sqrt 2 : ℝ) • gg.2,
           (1 / Real.sqrt 2 : ℝ) • gg.1 - (1 / Real.sqrt 2 : ℝ) • gg.2)) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : 2 * s ^ 2 = 1 := by
    dsimp [s]; rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]; ring
  let Φ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.prod
      (s • ContinuousLinearMap.fst ℝ _ _ + s • ContinuousLinearMap.snd ℝ _ _)
      (s • ContinuousLinearMap.fst ℝ _ _ - s • ContinuousLinearMap.snd ℝ _ _)
  change (γ.prod γ).map Φ = γ.prod γ
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := L.comp (.inl ℝ _ _)
  let L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := L.comp (.inr ℝ _ _)
  have hL_split : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      L p = L₁ p.1 + L₂ p.2 := fun p ↦ by
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add]; rfl
  have hcomp_inl : (L.comp Φ).comp (.inl ℝ _ _) = s • L₁ + s • L₂ := by
    ext x
    change L (Φ (x, 0)) = (s • L₁ + s • L₂) x
    have hΦ : Φ (x, 0) = (s • x, s • x) := by
      ext i <;> simp [Φ]
    rw [hΦ, hL_split]
    simp [L₁, L₂, map_smul]
  have hcomp_inr : (L.comp Φ).comp (.inr ℝ _ _) = s • L₁ - s • L₂ := by
    ext x
    change L (Φ (0, x)) = (s • L₁ - s • L₂) x
    have hΦ : Φ (0, x) = (s • x, -(s • x)) := by
      ext i <;> simp [Φ]
    rw [hΦ, hL_split]
    simp [L₁, L₂, map_smul, map_neg, sub_eq_add_neg]
  rw [hcomp_inl, hcomp_inr, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  let v₁ : EuclideanSpace ℝ (Fin m) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm L₁
  let v₂ : EuclideanSpace ℝ (Fin m) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm L₂
  have hL₁_eq : L₁ = innerSL ℝ v₁ := by
    ext x; simp [v₁]
  have hL₂_eq : L₂ = innerSL ℝ v₂ := by
    ext x; simp [v₂]
  have hn1 : ‖L₁‖ = ‖v₁‖ := by rw [hL₁_eq, innerSL_apply_norm]
  have hn2 : ‖L₂‖ = ‖v₂‖ := by rw [hL₂_eq, innerSL_apply_norm]
  have hnp : ‖s • L₁ + s • L₂‖ = ‖s • v₁ + s • v₂‖ := by
    have heq : s • L₁ + s • L₂ = innerSL ℝ (s • v₁ + s • v₂) := by
      ext x; rw [hL₁_eq, hL₂_eq]; simp
    rw [heq, innerSL_apply_norm]
  have hnm : ‖s • L₁ - s • L₂‖ = ‖s • v₁ - s • v₂‖ := by
    have heq : s • L₁ - s • L₂ = innerSL ℝ (s • v₁ - s • v₂) := by
      ext x; rw [hL₁_eq, hL₂_eq]; simp
    rw [heq, innerSL_apply_norm]
  have hpara : ‖s • L₁ + s • L₂‖ ^ 2 + ‖s • L₁ - s • L₂‖ ^ 2 = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
    rw [hnp, hnm, hn1, hn2, parallelogram_law_with_norm ℝ (s • v₁) (s • v₂),
      norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) * hs2
  have hparaC : (((‖s • L₁ + s • L₂‖ : ℂ) ^ 2) + ((‖s • L₁ - s • L₂‖ : ℂ) ^ 2)) =
      (((‖L₁‖ : ℂ) ^ 2) + ((‖L₂‖ : ℂ) ^ 2)) := by exact_mod_cast hpara
  change -((‖s • L₁ + s • L₂‖ : ℂ) ^ 2) / 2 + -((‖s • L₁ - s • L₂‖ : ℂ) ^ 2) / 2 =
    -((‖L₁‖ : ℂ) ^ 2) / 2 + -((‖L₂‖ : ℂ) ^ 2) / 2
  rw [show ∀ a b : ℂ, -a / 2 + -b / 2 = -(a + b) / 2 from fun a b ↦ by ring,
    show ∀ a b : ℂ, -a / 2 + -b / 2 = -(a + b) / 2 from fun a b ↦ by ring, hparaC]

/-! ### 1. Proposition 3.1: Correlated Quadratic Comparison -/

section CorrelatedQuad

/-- Universal constant in Proposition 3.1 (`\label{prop:Q}`, `\eqref{eq:Qbound}`). -/
def quadCompConst : ℝ := chainRuleConst

theorem quadCompConst_def : quadCompConst = chainRuleConst := by rfl

theorem quadCompConst_pos : 0 < quadCompConst := chainRuleConst_pos

/-- Conditional image set `T_g = {0} ∪ {± Aᵀ g : A ∈ 𝒜}` (`\eqref{eq:conditional-parameters}`). -/
def condImageSet {m d : ℕ} (cA : Finset (Matrix (Fin m) (Fin d) ℝ))
    (g : EuclideanSpace ℝ (Fin m)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  insert 0 (cA.image (fun A ↦ Aᵀ.toEuclideanLin g) ∪ cA.image (fun A ↦ -Aᵀ.toEuclideanLin g))

theorem zero_mem_condImageSet {m d : ℕ} (cA : Finset (Matrix (Fin m) (Fin d) ℝ))
    (g : EuclideanSpace ℝ (Fin m)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ condImageSet cA g :=
  Finset.mem_insert_self 0 _

theorem transpose_apply_mem_condImageSet {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ∈ cA)
    (g : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin g ∈ condImageSet cA g :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA))

theorem condImageSet_symm {m d : ℕ} (cA : Finset (Matrix (Fin m) (Fin d) ℝ))
    (g : EuclideanSpace ℝ (Fin m)) :
    ∀ x ∈ condImageSet cA g, -x ∈ condImageSet cA g := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx_union
  · simp [zero_mem_condImageSet]
  · rcases Finset.mem_union.mp hx_union with hpos | hneg
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hpos
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA))
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hneg
      rw [neg_neg]
      exact transpose_apply_mem_condImageSet hA g

theorem euclideanRadius_condImageSet {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty)
    (g : EuclideanSpace ℝ (Fin m)) :
    euclideanRadius (condImageSet cA g : Set (EuclideanSpace ℝ (Fin d))) =
      cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖) := by
  rw [euclideanRadius_coe_finset_of_nonempty ⟨0, zero_mem_condImageSet cA g⟩]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le ⟨0, zero_mem_condImageSet cA g⟩ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx_union
    · rw [norm_zero]
      obtain ⟨A₀, hA₀⟩ := hcA
      exact (norm_nonneg _).trans (Finset.le_sup' (fun A ↦ ‖Aᵀ.toEuclideanLin g‖) hA₀)
    · rcases Finset.mem_union.mp hx_union with hpos | hneg
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hpos
        exact Finset.le_sup' (fun A ↦ ‖Aᵀ.toEuclideanLin g‖) hA
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hneg
        rw [norm_neg]
        exact Finset.le_sup' (fun A ↦ ‖Aᵀ.toEuclideanLin g‖) hA
  · refine Finset.sup'_le hcA _ fun A hA ↦ ?_
    exact Finset.le_sup' (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (transpose_apply_mem_condImageSet hA g)

theorem setGaussianWidth_condImageSet {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty)
    (g : EuclideanSpace ℝ (Fin m)) :
    setGaussianWidth (condImageSet cA g : Set (EuclideanSpace ℝ (Fin d))) =
      ∫ h, cA.sup' hcA (fun A ↦ |⟪h, Aᵀ.toEuclideanLin g⟫|)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [setGaussianWidth_coe_finset,
    gaussianWidthFinset_eq_abs_of_symm ⟨0, zero_mem_condImageSet cA g⟩ (condImageSet_symm cA g)]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le ⟨0, zero_mem_condImageSet cA g⟩ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx_union
    · simp only [inner_zero_right, abs_zero]
      obtain ⟨A₀, hA₀⟩ := hcA
      exact (abs_nonneg _).trans (Finset.le_sup' (fun A ↦ |⟪h, Aᵀ.toEuclideanLin g⟫|) hA₀)
    · rcases Finset.mem_union.mp hx_union with hpos | hneg
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hpos
        exact Finset.le_sup' (fun A ↦ |⟪h, Aᵀ.toEuclideanLin g⟫|) hA
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hneg
        rw [inner_neg_right, abs_neg]
        exact Finset.le_sup' (fun A ↦ |⟪h, Aᵀ.toEuclideanLin g⟫|) hA
  · refine Finset.sup'_le hcA _ fun A hA ↦ ?_
    exact Finset.le_sup' (fun x : EuclideanSpace ℝ (Fin d) ↦ |⟪h, x⟫|)
      (transpose_apply_mem_condImageSet hA g)

/-- **Proposition 3.1 (`\label{prop:Q}`, `\eqref{eq:Qbound}`).**
For every nonempty finite family `cA` of real `m × d` matrices,
`Q(cA) ≤ quadCompConst * (D(cA) * S(cA) + B(cA) * W(cA))`. -/
theorem correlated_quad_comparison {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    correlatedQuadSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) ≤
      quadCompConst *
        (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
            decoupledChaosSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
          fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
            matrixGaussianWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ))) := by
  set γm := stdGaussian (EuclideanSpace ℝ (Fin m))
  set γd := stdGaussian (EuclideanSpace ℝ (Fin d))
  let cAs : Set (Matrix (Fin m) (Fin d) ℝ) := cA
  have hbdd : Bornology.IsBounded cAs := cA.finite_toSet.isBounded
  let r : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦ cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖)
  let s : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦
    ∫ h, cA.sup' hcA (fun A ↦ |⟪h, Aᵀ.toEuclideanLin g⟫|) ∂γd
  have hr_eq : ∀ g,
      r g = sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' cAs) :=
    fun g ↦ Finset.sup'_eq_csSup_image cA hcA _
  have hr_int : Integrable r γm := by
    rw [funext hr_eq]; exact integrable_sSup_norm_transpose_stdGaussian hbdd
  have hW_eq : ∫ g, r g ∂γm = matrixGaussianWidth cAs :=
    (matrixGaussianWidth_coe_finset_of_nonempty hcA).symm
  have hs_pt : ∀ g, s g =
      ∫ h, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ |⟪g, A.toEuclideanLin h⟫|) '' cAs) ∂γd :=
    fun g ↦ integral_congr_ae (ae_of_all _ fun h ↦ by
      dsimp only [cAs]
      rw [Finset.sup'_eq_csSup_image cA hcA]
      congr 1; ext v; constructor <;> rintro ⟨A, hA, rfl⟩ <;> refine ⟨A, hA, ?_⟩ <;> dsimp only
      · rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm]
      · rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          real_inner_comm])
  have hs_int : Integrable s γm := by
    rw [funext hs_pt]
    exact (integrable_sSup_abs_bilinear_prod_stdGaussian hbdd).integral_prod_left
  have hS_eq : ∫ g, s g ∂γm = decoupledChaosSup cAs := by
    simp_rw [hs_pt]
    exact (integral_prod _ (integrable_sSup_abs_bilinear_prod_stdGaussian hbdd)).symm.trans
      (decoupledChaosSup_def cAs).symm
  have hcond_step : ∀ g : EuclideanSpace ℝ (Fin m),
      (∫ z, cA.sup' hcA (fun A ↦ |⟪z, (A * Aᵀ).toEuclideanLin g⟫|) ∂γm) ≤
        quadCompConst * (ProbabilityTheory.matrixOpRadius cAs * s g +
          fixedInputWidth cAs * r g) := fun g ↦ by
    have hdiag_le : ∀ z : EuclideanSpace ℝ (Fin m),
        cA.sup' hcA (fun A ↦ |⟪z, (A * Aᵀ).toEuclideanLin g⟫|) ≤
          (cA ×ˢ condImageSet cA g).sup'
            (hcA.product ⟨0, zero_mem_condImageSet cA g⟩)
            (fun p ↦ |⟪z, p.1.toEuclideanLin p.2⟫|) := fun z ↦ by
      refine Finset.sup'_le hcA _ fun A hA ↦ ?_
      rw [mul_transpose_toEuclideanLin_apply]
      let q0 : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) :=
        (A, Aᵀ.toEuclideanLin g)
      have hq0 : q0 ∈ cA ×ˢ condImageSet cA g :=
        Finset.mem_product.mpr ⟨hA, transpose_apply_mem_condImageSet hA g⟩
      exact Finset.le_sup' (fun p : Matrix (Fin m) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        |⟪z, p.1.toEuclideanLin p.2⟫|) hq0
    have hint1 : Integrable (fun z ↦ cA.sup' hcA (fun A ↦ |⟪z, (A * Aᵀ).toEuclideanLin g⟫|)) γm :=
      integrable_finset_sup'_stdGaussian' hcA fun A _ ↦
        (((TauCeti.Probability.memLp_inner_stdGaussian ((A * Aᵀ).toEuclideanLin g) 1
          (by norm_num)).integrable le_rfl).norm).congr
          (ae_of_all _ fun z ↦ by dsimp only; rw [Real.norm_eq_abs, real_inner_comm])
    have hint2 : Integrable (fun z ↦ (cA ×ˢ condImageSet cA g).sup'
        (hcA.product ⟨0, zero_mem_condImageSet cA g⟩)
        (fun p ↦ |⟪z, p.1.toEuclideanLin p.2⟫|)) γm :=
      integrable_finset_sup'_stdGaussian' (hcA.product ⟨0, zero_mem_condImageSet cA g⟩)
        fun p _ ↦
          (((TauCeti.Probability.memLp_inner_stdGaussian (p.1.toEuclideanLin p.2) 1
            (by norm_num)).integrable le_rfl).norm).congr
            (ae_of_all _ fun z ↦ by dsimp only; rw [Real.norm_eq_abs, real_inner_comm])
    have hchain :=
      linear_gaussian_chain_rule hcA (zero_mem_condImageSet cA g) (condImageSet_symm cA g)
    rw [setGaussianWidth_condImageSet hcA g, euclideanRadius_condImageSet hcA g] at hchain
    exact (integral_mono hint1 hint2 hdiag_le).trans hchain
  rw [correlatedQuadSup_def, integral_prod _ (integrable_sSup_abs_quad_prod_stdGaussian hbdd)]
  have houter_le :
      (∫ g, ∫ z, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
          |⟪z, (A * Aᵀ).toEuclideanLin g⟫|) '' cAs) ∂γm ∂γm) ≤
      ∫ g, quadCompConst * (ProbabilityTheory.matrixOpRadius cAs * s g +
        fixedInputWidth cAs * r g) ∂γm := by
    refine integral_mono
      (integrable_sSup_abs_quad_prod_stdGaussian hbdd).integral_prod_left
      (((hs_int.const_mul _).add (hr_int.const_mul _)).const_mul _) fun g ↦ ?_
    have heq_g : (∫ z, sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
          |⟪z, (A * Aᵀ).toEuclideanLin g⟫|) '' cAs) ∂γm) =
        ∫ z, cA.sup' hcA (fun A ↦ |⟪z, (A * Aᵀ).toEuclideanLin g⟫|) ∂γm :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [cAs]; exact (Finset.sup'_eq_csSup_image cA hcA _).symm)
    rw [heq_g]
    exact hcond_step g
  refine houter_le.trans_eq ?_
  rw [integral_const_mul, integral_add (hs_int.const_mul _) (hr_int.const_mul _),
    integral_const_mul, integral_const_mul, hS_eq, hW_eq]

end CorrelatedQuad

/-! ### 2. Theorem 1.1: Main Matrix-Family Estimate (Finite Families) -/

section MainMatrixFamily

/-- Universal constant in Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:main}` and
`\eqref{eq:pbound}`). -/
def matrixMainConst : ℝ := max (Real.sqrt 2) (2 * quadCompConst)

theorem matrixMainConst_def : matrixMainConst = max (Real.sqrt 2) (2 * quadCompConst) := by rfl

theorem matrixMainConst_pos : 0 < matrixMainConst :=
  lt_max_of_lt_left (Real.sqrt_pos.mpr zero_lt_two)

private lemma norm_toEuclideanLin_le_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin d)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x
  rwa [← Matrix.l2_opNorm_def] at h

private lemma norm_transpose_apply_le_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) : ‖Aᵀ.toEuclideanLin g‖ ≤ ‖A‖ * ‖g‖ := by
  have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin m)).trans
    LinearMap.toContinuousLinearMap Aᵀ).le_opNorm g
  rw [← Matrix.l2_opNorm_def] at h
  have htr : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  rwa [htr] at h

private lemma integrable_sup'_quad_diff_prod_stdGaussian {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    Integrable (fun gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2))
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let cAs : Set (Matrix (Fin m) (Fin d) ℝ) := cA
  have hbdd : Bornology.IsBounded cAs := cA.finite_toSet.isBounded
  set D := ProbabilityTheory.matrixOpRadius cAs
  have hD_nn : 0 ≤ D := ProbabilityTheory.matrixOpRadius_nonneg cAs
  have hdom1 : Integrable (fun gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      D ^ 2 * ‖gg.1‖ ^ 2) (γ.prod γ) :=
    ((integrable_norm_sq_stdGaussian m).const_mul (D ^ 2)).comp_fst (ν := γ)
  have hdom2 : Integrable (fun gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      D ^ 2 * ‖gg.2‖ ^ 2) (γ.prod γ) :=
    ((integrable_norm_sq_stdGaussian m).const_mul (D ^ 2)).comp_snd (μ := γ)
  have hdom := hdom1.add hdom2
  have hcont : Continuous (fun gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2)) := by
    have heq_sSup : ∀ gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2) =
          sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
            ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2) '' cAs) :=
      fun gg ↦ Finset.sup'_eq_csSup_image cA hcA _
    rw [funext heq_sSup]
    refine continuous_sSup_of_abs_le cAs
      (fun A ↦
        ((continuous_norm.comp
          ((LinearMap.continuous_of_finiteDimensional Aᵀ.toEuclideanLin).comp
            continuous_fst)).pow 2).sub
        ((continuous_norm.comp
          ((LinearMap.continuous_of_finiteDimensional Aᵀ.toEuclideanLin).comp
            continuous_snd)).pow 2))
      (M := fun gg₁ gg₂ ↦ 2 * D ^ 2 * (‖gg₁‖ + ‖gg₂‖) * dist gg₁ gg₂)
      (fun _ ↦ by simp)
      (fun gg₁ ↦ by fun_prop) ?_
    intro gg₁ gg₂
    refine abs_sSup_image_sub_le_of_forall hcA (cA.finite_toSet.image _).bddAbove
      (cA.finite_toSet.image _).bddAbove fun A hA ↦ ?_
    have hleA : ‖A‖ ≤ D := ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA
    have h1 : |‖Aᵀ.toEuclideanLin gg₁.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₂.1‖ ^ 2| ≤
        D ^ 2 * (‖gg₁‖ + ‖gg₂‖) * ‖gg₁ - gg₂‖ := by
      have ha : ‖Aᵀ.toEuclideanLin gg₁.1‖ ≤ D * ‖gg₁.1‖ :=
        (norm_transpose_apply_le_opNorm A gg₁.1).trans
          (mul_le_mul_of_nonneg_right hleA (norm_nonneg _))
      have hb : ‖Aᵀ.toEuclideanLin gg₂.1‖ ≤ D * ‖gg₂.1‖ :=
        (norm_transpose_apply_le_opNorm A gg₂.1).trans
          (mul_le_mul_of_nonneg_right hleA (norm_nonneg _))
      have hsub : |‖Aᵀ.toEuclideanLin gg₁.1‖ - ‖Aᵀ.toEuclideanLin gg₂.1‖| ≤
          D * ‖gg₁.1 - gg₂.1‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← map_sub]
        exact (norm_transpose_apply_le_opNorm A (gg₁.1 - gg₂.1)).trans
          (mul_le_mul_of_nonneg_right hleA (norm_nonneg _))
      have hsub1 := (abs_le.mp hsub).1
      have hsub2 := (abs_le.mp hsub).2
      have hn1 : ‖gg₁.1 - gg₂.1‖ ≤ ‖gg₁ - gg₂‖ := le_max_left _ _
      have hnorm1 : ‖gg₁.1‖ ≤ ‖gg₁‖ := le_max_left _ _
      have hnorm2 : ‖gg₂.1‖ ≤ ‖gg₂‖ := le_max_left _ _
      have hstep : |‖Aᵀ.toEuclideanLin gg₁.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₂.1‖ ^ 2| ≤
          D ^ 2 * (‖gg₁.1‖ + ‖gg₂.1‖) * ‖gg₁.1 - gg₂.1‖ := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [norm_nonneg (Aᵀ.toEuclideanLin gg₁.1), norm_nonneg (Aᵀ.toEuclideanLin gg₂.1),
            norm_nonneg gg₁.1, norm_nonneg gg₂.1, norm_nonneg (gg₁.1 - gg₂.1)]
      exact hstep.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add hnorm1 hnorm2) (sq_nonneg D))
        hn1 (norm_nonneg _)
        (mul_nonneg (sq_nonneg D) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    have h2 : |‖Aᵀ.toEuclideanLin gg₂.2‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₁.2‖ ^ 2| ≤
        D ^ 2 * (‖gg₁‖ + ‖gg₂‖) * ‖gg₁ - gg₂‖ := by
      have ha : ‖Aᵀ.toEuclideanLin gg₂.2‖ ≤ D * ‖gg₂.2‖ :=
        (norm_transpose_apply_le_opNorm A gg₂.2).trans
          (mul_le_mul_of_nonneg_right hleA (norm_nonneg _))
      have hb : ‖Aᵀ.toEuclideanLin gg₁.2‖ ≤ D * ‖gg₁.2‖ :=
        (norm_transpose_apply_le_opNorm A gg₁.2).trans
          (mul_le_mul_of_nonneg_right hleA (norm_nonneg _))
      have hsub : |‖Aᵀ.toEuclideanLin gg₂.2‖ - ‖Aᵀ.toEuclideanLin gg₁.2‖| ≤
          D * ‖gg₂.2 - gg₁.2‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← map_sub]
        exact (norm_transpose_apply_le_opNorm A (gg₂.2 - gg₁.2)).trans
          (mul_le_mul_of_nonneg_right hleA (norm_nonneg _))
      have hsub1 := (abs_le.mp hsub).1
      have hsub2 := (abs_le.mp hsub).2
      have hn2 : ‖gg₂.2 - gg₁.2‖ ≤ ‖gg₁ - gg₂‖ := by
        rw [norm_sub_rev]; exact le_max_right _ _
      have hnorm3 : ‖gg₂.2‖ ≤ ‖gg₂‖ := le_max_right _ _
      have hnorm4 : ‖gg₁.2‖ ≤ ‖gg₁‖ := le_max_right _ _
      have hstep : |‖Aᵀ.toEuclideanLin gg₂.2‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₁.2‖ ^ 2| ≤
          D ^ 2 * (‖gg₁.2‖ + ‖gg₂.2‖) * ‖gg₂.2 - gg₁.2‖ := by
        rw [abs_le]
        refine ⟨?_, ?_⟩ <;>
          nlinarith [norm_nonneg (Aᵀ.toEuclideanLin gg₁.2), norm_nonneg (Aᵀ.toEuclideanLin gg₂.2),
            norm_nonneg gg₁.2, norm_nonneg gg₂.2, norm_nonneg (gg₂.2 - gg₁.2)]
      exact hstep.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add hnorm4 hnorm3) (sq_nonneg D))
        hn2 (norm_nonneg _)
        (mul_nonneg (sq_nonneg D) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    have htri : |(‖Aᵀ.toEuclideanLin gg₁.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₁.2‖ ^ 2) -
          (‖Aᵀ.toEuclideanLin gg₂.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₂.2‖ ^ 2)| ≤
        |‖Aᵀ.toEuclideanLin gg₁.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₂.1‖ ^ 2| +
          |‖Aᵀ.toEuclideanLin gg₂.2‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₁.2‖ ^ 2| := by
      have hid : (‖Aᵀ.toEuclideanLin gg₁.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₁.2‖ ^ 2) -
            (‖Aᵀ.toEuclideanLin gg₂.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₂.2‖ ^ 2) =
          (‖Aᵀ.toEuclideanLin gg₁.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₂.1‖ ^ 2) +
            (‖Aᵀ.toEuclideanLin gg₂.2‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg₁.2‖ ^ 2) := by ring
      rw [hid]
      exact abs_add_le _ _
    rw [dist_eq_norm]
    linarith
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun gg ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  refine ⟨?_, ?_⟩
  · rcases hcA with ⟨A₀, hA₀⟩
    have hle0 : ‖A₀ᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖A₀ᵀ.toEuclideanLin gg.2‖ ^ 2 ≤
        cA.sup' ⟨A₀, hA₀⟩ (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2) :=
      Finset.le_sup' (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2) hA₀
    have h2 : ‖A₀ᵀ.toEuclideanLin gg.2‖ ^ 2 ≤ D ^ 2 * ‖gg.2‖ ^ 2 := by
      have hle := (norm_transpose_apply_le_opNorm A₀ gg.2).trans
        (mul_le_mul_of_nonneg_right
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA₀) (norm_nonneg _))
      calc ‖A₀ᵀ.toEuclideanLin gg.2‖ ^ 2 ≤ (D * ‖gg.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = D ^ 2 * ‖gg.2‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖A₀ᵀ.toEuclideanLin gg.1‖, sq_nonneg ‖gg.1‖, sq_nonneg D]
  · refine Finset.sup'_le hcA _ fun A hA ↦ ?_
    have h1 : ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 ≤ D ^ 2 * ‖gg.1‖ ^ 2 := by
      have hle := (norm_transpose_apply_le_opNorm A gg.1).trans
        (mul_le_mul_of_nonneg_right
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) (norm_nonneg _))
      calc ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 ≤ (D * ‖gg.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = D ^ 2 * ‖gg.1‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖Aᵀ.toEuclideanLin gg.2‖, sq_nonneg ‖gg.2‖, sq_nonneg D]

private lemma integrable_abs_quad_single_prod_stdGaussian {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) :
    Integrable (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  have hdom : Integrable (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ‖A‖ ^ 2 * ‖uv.1‖ ^ 2 + ‖A‖ ^ 2 * ‖uv.2‖ ^ 2) (γ.prod γ) :=
    (((integrable_norm_sq_stdGaussian m).const_mul (‖A‖ ^ 2)).comp_fst (ν := γ)).add
      (((integrable_norm_sq_stdGaussian m).const_mul (‖A‖ ^ 2)).comp_snd (μ := γ))
  have hcont : Continuous (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|) :=
    continuous_abs.comp (continuous_inner.comp
      (continuous_fst.prodMk
        ((LinearMap.continuous_of_finiteDimensional (A * Aᵀ).toEuclideanLin).comp
          continuous_snd)))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun uv ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hAAt : ‖(A * Aᵀ).toEuclideanLin uv.2‖ ≤ ‖A‖ ^ 2 * ‖uv.2‖ := by
    rw [mul_transpose_toEuclideanLin_apply]
    calc ‖A.toEuclideanLin (Aᵀ.toEuclideanLin uv.2)‖
        ≤ ‖A‖ * ‖Aᵀ.toEuclideanLin uv.2‖ := norm_toEuclideanLin_le_opNorm A _
      _ ≤ ‖A‖ * (‖A‖ * ‖uv.2‖) := mul_le_mul_of_nonneg_left
          (norm_transpose_apply_le_opNorm A uv.2) (norm_nonneg A)
      _ = ‖A‖ ^ 2 * ‖uv.2‖ := by ring
  have hmul : ‖uv.1‖ * ‖uv.2‖ ≤ ‖uv.1‖ ^ 2 + ‖uv.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖uv.1‖ - ‖uv.2‖)]
  calc |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|
      ≤ ‖uv.1‖ * ‖(A * Aᵀ).toEuclideanLin uv.2‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖uv.1‖ * (‖A‖ ^ 2 * ‖uv.2‖) :=
        mul_le_mul_of_nonneg_left hAAt (norm_nonneg _)
    _ = ‖A‖ ^ 2 * (‖uv.1‖ * ‖uv.2‖) := by ring
    _ ≤ ‖A‖ ^ 2 * (‖uv.1‖ ^ 2 + ‖uv.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖A‖)
    _ = ‖A‖ ^ 2 * ‖uv.1‖ ^ 2 + ‖A‖ ^ 2 * ‖uv.2‖ ^ 2 := by ring

private lemma integrable_sup'_abs_quad_prod_stdGaussian {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    Integrable (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|))
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  classical
  induction cA using Finset.induction_on with
  | empty => exact absurd hcA Finset.not_nonempty_empty
  | @insert A₀ t hA₀ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using integrable_abs_quad_single_prod_stdGaussian A₀
    · refine ((integrable_abs_quad_single_prod_stdGaussian A₀).sup (ih ht)).congr
        (ae_of_all _ fun uv ↦ ?_)
      exact (Finset.sup'_insert ht
        (f := fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)).symm

private lemma integral_sup'_quad_diff_le_two_mul_correlatedQuadSup {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    (∫ gg, cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m))))) ≤
      2 * correlatedQuadSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let cAs : Set (Matrix (Fin m) (Fin d) ℝ) := cA
  let rot : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) := fun gg ↦
    ((1 / Real.sqrt 2 : ℝ) • gg.1 + (1 / Real.sqrt 2 : ℝ) • gg.2,
     (1 / Real.sqrt 2 : ℝ) • gg.1 - (1 / Real.sqrt 2 : ℝ) • gg.2)
  have hrot_meas : Measurable rot := by dsimp [rot]; fun_prop
  have hrot_map : (γ.prod γ).map rot = γ.prod γ := map_prod_ortho_stdGaussian m
  have hrew : ∀ gg : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2) ≤
        2 * cA.sup' hcA (fun A ↦ |⟪(rot gg).1, (A * Aᵀ).toEuclideanLin (rot gg).2⟫|) :=
    fun gg ↦ by
      refine Finset.sup'_le hcA _ fun A hA ↦ ?_
      rw [quad_diff_rotation_identity A gg.1 gg.2]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (Finset.le_sup' (fun C ↦ |⟪(rot gg).1, (C * Cᵀ).toEuclideanLin (rot gg).2⟫|) hA))
        zero_le_two
  have hQ_int : Integrable (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)) (γ.prod γ) :=
    integrable_sup'_abs_quad_prod_stdGaussian hcA
  have hQ_rot_int : Integrable (fun gg ↦
      2 * cA.sup' hcA (fun A ↦ |⟪(rot gg).1, (A * Aᵀ).toEuclideanLin (rot gg).2⟫|))
      (γ.prod γ) := by
    have h1 : Integrable (fun uv ↦
        cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)) ((γ.prod γ).map rot) := by
      rw [hrot_map]; exact hQ_int
    exact ((integrable_map_measure h1.aestronglyMeasurable hrot_meas.aemeasurable).mp
      h1).const_mul 2
  have hswap_map : (γ.prod γ).map Prod.swap = γ.prod γ :=
    (Measure.measurePreserving_swap (μ := γ) (ν := γ)).map_eq
  have hswap_int : (∫ uv, cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)
      ∂(γ.prod γ)) = correlatedQuadSup cAs := by
    rw [correlatedQuadSup_coe_finset_of_nonempty hcA]
    calc (∫ uv, cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|) ∂(γ.prod γ))
        = ∫ uv, cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)
            ∂((γ.prod γ).map Prod.swap) := by rw [hswap_map]
      _ = ∫ gz, cA.sup' hcA (fun A ↦ |⟪gz.2, (A * Aᵀ).toEuclideanLin gz.1⟫|) ∂(γ.prod γ) :=
          integral_map measurable_swap.aemeasurable
            (by rw [hswap_map]; exact hQ_int.aestronglyMeasurable)
  have hmap_eq : (∫ uv, cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)
        ∂((γ.prod γ).map rot)) =
      ∫ gg, cA.sup' hcA (fun A ↦ |⟪(rot gg).1, (A * Aᵀ).toEuclideanLin (rot gg).2⟫|)
        ∂(γ.prod γ) :=
    integral_map hrot_meas.aemeasurable (by rw [hrot_map]; exact hQ_int.aestronglyMeasurable)
  calc (∫ gg, cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2)
          ∂(γ.prod γ))
      ≤ ∫ gg, 2 * cA.sup' hcA (fun A ↦ |⟪(rot gg).1, (A * Aᵀ).toEuclideanLin (rot gg).2⟫|)
          ∂(γ.prod γ) :=
        integral_mono (integrable_sup'_quad_diff_prod_stdGaussian hcA) hQ_rot_int hrew
    _ = 2 * ∫ uv, cA.sup' hcA (fun A ↦ |⟪uv.1, (A * Aᵀ).toEuclideanLin uv.2⟫|)
          ∂((γ.prod γ).map rot) := by
        rw [integral_const_mul, hmap_eq]
    _ = 2 * correlatedQuadSup cAs := by rw [hrot_map, hswap_int]

/-- **Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:main}`) for finite matrix families.**
For every nonempty finite family `cA` of real `m × d` matrices,
`W(cA) ≤ matrixMainConst * (H(cA) + B(cA) + √(D(cA) * S(cA)))`. -/
theorem matrix_family_main_bound_finset {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) :
    matrixGaussianWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) ≤
      matrixMainConst *
        (ProbabilityTheory.matrixFrobRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
          fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
          Real.sqrt
            (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
              decoupledChaosSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let cAs : Set (Matrix (Fin m) (Fin d) ℝ) := cA
  have hbdd : Bornology.IsBounded cAs := cA.finite_toSet.isBounded
  set W := matrixGaussianWidth cAs
  set S := decoupledChaosSup cAs
  set B := fixedInputWidth cAs
  set H := ProbabilityTheory.matrixFrobRadius cAs
  set D := ProbabilityTheory.matrixOpRadius cAs
  set Q := correlatedQuadSup cAs
  have hW_nn : 0 ≤ W := matrixGaussianWidth_nonneg cAs
  have hS_nn : 0 ≤ S := decoupledChaosSup_nonneg cAs
  have hB_nn : 0 ≤ B := fixedInputWidth_nonneg cAs
  have hH_nn : 0 ≤ H := ProbabilityTheory.matrixFrobRadius_nonneg cAs
  have hD_nn : 0 ≤ D := ProbabilityTheory.matrixOpRadius_nonneg cAs
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦ cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖)
  have hf_nn : ∀ g, 0 ≤ f g := fun g ↦ by
    rcases hcA with ⟨A₀, hA₀⟩
    exact (norm_nonneg _).trans (Finset.le_sup' (fun A ↦ ‖Aᵀ.toEuclideanLin g‖) hA₀)
  have hf_eq : ∀ g,
      f g = sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' cAs) :=
    fun g ↦ Finset.sup'_eq_csSup_image cA hcA _
  have hf_int : Integrable f γ := by
    rw [funext hf_eq]; exact integrable_sSup_norm_transpose_stdGaussian hbdd
  have hfsq_eq : ∀ g, f g ^ 2 = cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2) := fun g ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨A₀, hA₀, hmax⟩ := Finset.exists_mem_eq_sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖)
      dsimp [f]; rw [hmax]
      exact Finset.le_sup' (fun A ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2) hA₀
    · refine Finset.sup'_le hcA _ fun A hA ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' (fun C ↦ ‖Cᵀ.toEuclideanLin g‖) hA) 2
  have hfsq_int : Integrable (fun g ↦ f g ^ 2) γ := by
    have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin m) ↦ D ^ 2 * ‖g‖ ^ 2) γ :=
      (integrable_norm_sq_stdGaussian m).const_mul (D ^ 2)
    have hcont_f : Continuous f := by
      rw [funext hf_eq]
      refine continuous_sSup_of_abs_le cAs (fun A ↦ continuous_norm.comp
        (LinearMap.continuous_of_finiteDimensional Aᵀ.toEuclideanLin))
        (M := fun g₁ g₂ ↦ D * dist g₁ g₂)
        (fun _ ↦ by simp)
        (fun _ ↦ continuous_const.mul (continuous_const.dist continuous_id)) ?_
      intro g₁ g₂
      refine abs_sSup_image_sub_le_of_forall hcA (cA.finite_toSet.image _).bddAbove
        (cA.finite_toSet.image _).bddAbove fun A hA ↦ ?_
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub, dist_eq_norm]
      exact (norm_transpose_apply_le_opNorm A (g₁ - g₂)).trans
        (mul_le_mul_of_nonneg_right
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) (norm_nonneg _))
    have hcont : Continuous (fun g ↦ f g ^ 2) := hcont_f.pow 2
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfg : f g ≤ D * ‖g‖ := by
      refine Finset.sup'_le hcA _ fun A hA ↦ ?_
      exact (norm_transpose_apply_le_opNorm A g).trans
        (mul_le_mul_of_nonneg_right
          (ProbabilityTheory.l2_opNorm_le_matrixOpRadius hbdd hA) (norm_nonneg g))
    calc f g ^ 2 ≤ (D * ‖g‖) ^ 2 := pow_le_pow_left₀ (hf_nn g) hfg 2
      _ = D ^ 2 * ‖g‖ ^ 2 := by ring
  have hW_eq_f : W = ∫ g, f g ∂γ := matrixGaussianWidth_coe_finset_of_nonempty hcA
  have hW_sq_le : W ^ 2 ≤ ∫ g, f g ^ 2 ∂γ := by
    rw [hW_eq_f]
    set mW := ∫ x, f x ∂γ
    have hvar_nn : 0 ≤ ∫ g, (f g - mW) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ g, (f g - mW) ^ 2 = f g ^ 2 + (-2 * mW * f g + mW ^ 2) := fun _ ↦ by ring
    have hint_lin : Integrable (fun g ↦ -2 * mW * f g + mW ^ 2) γ :=
      (hf_int.const_mul (-2 * mW)).add (integrable_const (mW ^ 2))
    simp_rw [hexp] at hvar_nn
    rw [integral_add hfsq_int hint_lin,
      integral_add (hf_int.const_mul (-2 * mW)) (integrable_const (mW ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
    change 0 ≤ ∫ g, f g ^ 2 ∂γ + (-2 * mW * mW + mW ^ 2) at hvar_nn
    linarith
  have hsym_step : ∫ g, f g ^ 2 ∂γ ≤ H ^ 2 + 2 * Q := by
    have hpt1 : ∀ g, f g ^ 2 ≤
        H ^ 2 + cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2) :=
      fun g ↦ by
        rw [hfsq_eq g]
        refine Finset.sup'_le hcA _ fun A hA ↦ ?_
        have hA_le : Matrix.matrixFrobNorm A ^ 2 ≤ H ^ 2 :=
          pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg A)
            (ProbabilityTheory.matrixFrobNorm_le_matrixFrobRadius hbdd hA) 2
        have hsup : ‖Aᵀ.toEuclideanLin g‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2 ≤
            cA.sup' hcA (fun C ↦ ‖Cᵀ.toEuclideanLin g‖ ^ 2 - Matrix.matrixFrobNorm C ^ 2) :=
          Finset.le_sup' (fun C ↦ ‖Cᵀ.toEuclideanLin g‖ ^ 2 - Matrix.matrixFrobNorm C ^ 2) hA
        linarith
    have hint_sq_A : ∀ A : Matrix (Fin m) (Fin d) ℝ,
        Integrable (fun g' ↦ ‖Aᵀ.toEuclideanLin g'‖ ^ 2) γ := fun A ↦
      ((integrable_norm_sq_stdGaussian m).const_mul (‖A‖ ^ 2)).mono'
        ((continuous_norm.comp
          (LinearMap.continuous_of_finiteDimensional Aᵀ.toEuclideanLin)).pow 2).aestronglyMeasurable
        (ae_of_all _ fun g' ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc ‖Aᵀ.toEuclideanLin g'‖ ^ 2 ≤ (‖A‖ * ‖g'‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_transpose_apply_le_opNorm A g') 2
            _ = ‖A‖ ^ 2 * ‖g'‖ ^ 2 := by ring)
    have hpt2 : ∀ g,
        cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2) ≤
          ∫ g', cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2 - ‖Aᵀ.toEuclideanLin g'‖ ^ 2) ∂γ :=
      fun g ↦ by
        refine Finset.sup'_le hcA _ fun A hA ↦ ?_
        have hintA :
            Integrable (fun g' ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2 - ‖Aᵀ.toEuclideanLin g'‖ ^ 2) γ :=
          (integrable_const _).sub (hint_sq_A A)
        have hintSup : Integrable (fun g' ↦
            cA.sup' hcA (fun C ↦ ‖Cᵀ.toEuclideanLin g‖ ^ 2 - ‖Cᵀ.toEuclideanLin g'‖ ^ 2)) γ :=
          integrable_finset_sup'_stdGaussian' hcA fun C _ ↦ (integrable_const _).sub (hint_sq_A C)
        have hmeanA : ∫ g', (‖Aᵀ.toEuclideanLin g‖ ^ 2 - ‖Aᵀ.toEuclideanLin g'‖ ^ 2) ∂γ =
            ‖Aᵀ.toEuclideanLin g‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2 := by
          rw [integral_sub (integrable_const _) (hint_sq_A A), integral_const, probReal_univ,
            one_smul, integral_norm_sq_transpose_toEuclideanLin]
        rw [← hmeanA]
        exact integral_mono hintA hintSup fun g' ↦
          Finset.le_sup' (fun C ↦ ‖Cᵀ.toEuclideanLin g‖ ^ 2 - ‖Cᵀ.toEuclideanLin g'‖ ^ 2) hA
    have hprod_int := integrable_sup'_quad_diff_prod_stdGaussian hcA
    have hrot := integral_sup'_quad_diff_le_two_mul_correlatedQuadSup hcA
    calc ∫ g, f g ^ 2 ∂γ
        ≤ ∫ g, (H ^ 2 +
            ∫ g', cA.sup' hcA (fun A ↦ ‖Aᵀ.toEuclideanLin g‖ ^ 2 - ‖Aᵀ.toEuclideanLin g'‖ ^ 2) ∂γ)
            ∂γ :=
          integral_mono hfsq_int ((integrable_const _).add hprod_int.integral_prod_left)
            fun g ↦ by linarith [hpt1 g, hpt2 g]
      _ = H ^ 2 + ∫ gg, cA.sup' hcA
            (fun A ↦ ‖Aᵀ.toEuclideanLin gg.1‖ ^ 2 - ‖Aᵀ.toEuclideanLin gg.2‖ ^ 2) ∂(γ.prod γ) := by
          rw [integral_add (integrable_const _) hprod_int.integral_prod_left,
            integral_const, probReal_univ, one_smul, integral_prod _ hprod_int]
      _ ≤ H ^ 2 + 2 * Q := by linarith
  have hQ_bound : Q ≤ quadCompConst * (D * S + B * W) := correlated_quad_comparison hcA
  have hC_pos : 0 < quadCompConst := quadCompConst_pos
  have hW_quad : W ^ 2 ≤ H ^ 2 + 2 * quadCompConst * B * W + 2 * quadCompConst * D * S := by
    have hmul : 2 * (quadCompConst * (D * S + B * W)) =
        2 * quadCompConst * B * W + 2 * quadCompConst * D * S := by ring
    linarith [hW_sq_le, hsym_step, hQ_bound]
  have habsorb :
      2 * quadCompConst * B * W ≤ (1 / 2 : ℝ) * W ^ 2 + 2 * quadCompConst ^ 2 * B ^ 2 := by
    nlinarith [sq_nonneg (W - 2 * quadCompConst * B)]
  have hW_sq_rhs : W ^ 2 ≤
      (matrixMainConst * (H + B + Real.sqrt (D * S))) ^ 2 := by
    have h1 : W ^ 2 ≤ 2 * H ^ 2 + 4 * quadCompConst ^ 2 * B ^ 2 + 4 * quadCompConst * D * S := by
      linarith
    have hM1 : 2 ≤ matrixMainConst ^ 2 := by
      have hle : Real.sqrt 2 ≤ matrixMainConst := le_max_left _ _
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ ≤ matrixMainConst ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
    have hM2 : 2 * quadCompConst ≤ matrixMainConst := le_max_right _ _
    have hM2_sq : 4 * quadCompConst ^ 2 ≤ matrixMainConst ^ 2 := by
      calc 4 * quadCompConst ^ 2 = (2 * quadCompConst) ^ 2 := by ring
        _ ≤ matrixMainConst ^ 2 := pow_le_pow_left₀ (by positivity) hM2 2
    have hC_ge1 : 1 ≤ quadCompConst := by
      rw [quadCompConst_def, chainRuleConst_def, maurerChainConst_def]
      linarith [le_max_right (9 * Real.sqrt 2 * admissibleApproxConst + 18) 3]
    have hM2_lin : 4 * quadCompConst ≤ matrixMainConst ^ 2 := by
      nlinarith [sq_nonneg (quadCompConst - 1)]
    have hsqrt_sq : Real.sqrt (D * S) ^ 2 = D * S := Real.sq_sqrt (mul_nonneg hD_nn hS_nn)
    have hsqrt_nn : 0 ≤ Real.sqrt (D * S) := Real.sqrt_nonneg _
    have hH_term : 2 * H ^ 2 ≤ matrixMainConst ^ 2 * H ^ 2 :=
      mul_le_mul_of_nonneg_right hM1 (sq_nonneg H)
    have hB_term : 4 * quadCompConst ^ 2 * B ^ 2 ≤ matrixMainConst ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right hM2_sq (sq_nonneg B)
    have hDS_term : 4 * quadCompConst * D * S ≤ matrixMainConst ^ 2 * (D * S) := by
      rw [show 4 * quadCompConst * D * S = (4 * quadCompConst) * (D * S) by ring]
      exact mul_le_mul_of_nonneg_right hM2_lin (mul_nonneg hD_nn hS_nn)
    have hcross : 0 ≤ matrixMainConst ^ 2 *
        (2 * H * B + 2 * H * Real.sqrt (D * S) + 2 * B * Real.sqrt (D * S)) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have hexp_rhs : (matrixMainConst * (H + B + Real.sqrt (D * S))) ^ 2 =
        matrixMainConst ^ 2 * H ^ 2 + matrixMainConst ^ 2 * B ^ 2 +
          matrixMainConst ^ 2 * Real.sqrt (D * S) ^ 2 +
          matrixMainConst ^ 2 *
            (2 * H * B + 2 * H * Real.sqrt (D * S) + 2 * B * Real.sqrt (D * S)) := by ring
    rw [hexp_rhs, hsqrt_sq]
    linarith
  have hrhs_nn : 0 ≤ matrixMainConst * (H + B + Real.sqrt (D * S)) :=
    mul_nonneg matrixMainConst_pos.le
      (add_nonneg (add_nonneg hH_nn hB_nn) (Real.sqrt_nonneg _))
  nlinarith [sq_nonneg (W - matrixMainConst * (H + B + Real.sqrt (D * S)))]

/-- **Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:pbound}`) for finite matrix families.**
For every nonempty finite family `cA` and every `p ≥ 1`,
`W(cA) ≤ matrixMainConst * (S(cA) / √p + B(cA) + H(cA) + √p * D(cA))`. -/
theorem matrix_family_p_bound_finset {m d : ℕ}
    {cA : Finset (Matrix (Fin m) (Fin d) ℝ)} (hcA : cA.Nonempty) {p : ℝ} (hp : 1 ≤ p) :
    matrixGaussianWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) ≤
      matrixMainConst *
        (decoupledChaosSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) / Real.sqrt p +
          fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
          ProbabilityTheory.matrixFrobRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
          Real.sqrt p *
            ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ))) := by
  let cAs : Set (Matrix (Fin m) (Fin d) ℝ) := cA
  have hp_pos : 0 < p := by linarith
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsp_ge_one : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp
  have hS_nn : 0 ≤ decoupledChaosSup cAs := decoupledChaosSup_nonneg cAs
  have hD_nn : 0 ≤ ProbabilityTheory.matrixOpRadius cAs :=
    ProbabilityTheory.matrixOpRadius_nonneg cAs
  have hS_div_nn : 0 ≤ decoupledChaosSup cAs / Real.sqrt p := div_nonneg hS_nn hsp_pos.le
  have hD_le : ProbabilityTheory.matrixOpRadius cAs ≤
      Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs :=
    le_mul_of_one_le_left hD_nn hsp_ge_one
  have hamgm : Real.sqrt (ProbabilityTheory.matrixOpRadius cAs * decoupledChaosSup cAs) ≤
      (1 / 2 : ℝ) * (decoupledChaosSup cAs / Real.sqrt p +
        Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs) := by
    have hprod : ProbabilityTheory.matrixOpRadius cAs * decoupledChaosSup cAs =
        (decoupledChaosSup cAs / Real.sqrt p) *
          (Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs) := by
      field_simp [hsp_pos.ne']
    rw [hprod]
    have hb_nn : 0 ≤ Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs :=
      mul_nonneg hsp_pos.le hD_nn
    have hsq : Real.sqrt ((decoupledChaosSup cAs / Real.sqrt p) *
        (Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs)) ^ 2 ≤
        ((1 / 2 : ℝ) * (decoupledChaosSup cAs / Real.sqrt p +
          Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hS_div_nn hb_nn)]
      nlinarith [sq_nonneg (decoupledChaosSup cAs / Real.sqrt p -
        Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs)]
    nlinarith [Real.sqrt_nonneg ((decoupledChaosSup cAs / Real.sqrt p) *
      (Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs))]
  refine (matrix_family_main_bound_finset hcA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ matrixMainConst_pos.le
  change ProbabilityTheory.matrixFrobRadius cAs + fixedInputWidth cAs +
      Real.sqrt (ProbabilityTheory.matrixOpRadius cAs * decoupledChaosSup cAs) ≤
    decoupledChaosSup cAs / Real.sqrt p + fixedInputWidth cAs +
      ProbabilityTheory.matrixFrobRadius cAs +
      Real.sqrt p * ProbabilityTheory.matrixOpRadius cAs
  linarith

/-- Existential universal-constant formulation of Theorem 1.1. -/
theorem exists_matrix_family_main_bound_finset :
    ∃ C > (0 : ℝ), ∀ {m d : ℕ}
      (cA : Finset (Matrix (Fin m) (Fin d) ℝ)), cA.Nonempty →
      matrixGaussianWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) ≤
        C * (ProbabilityTheory.matrixFrobRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
              fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
              Real.sqrt
                (ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) *
                  decoupledChaosSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)))) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        matrixGaussianWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) ≤
          C * (decoupledChaosSup (cA : Set (Matrix (Fin m) (Fin d) ℝ)) / Real.sqrt p +
                fixedInputWidth (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
                ProbabilityTheory.matrixFrobRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ)) +
                Real.sqrt p *
                  ProbabilityTheory.matrixOpRadius (cA : Set (Matrix (Fin m) (Fin d) ℝ))) :=
  ⟨matrixMainConst, matrixMainConst_pos, fun _ hcA ↦
    ⟨matrix_family_main_bound_finset hcA, fun hp ↦ matrix_family_p_bound_finset hcA hp⟩⟩

end MainMatrixFamily

end Papers.arxiv_2609_23147

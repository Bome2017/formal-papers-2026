module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16113.Defs
public import Papers.arxiv_2607_16113.PlancherelChangeOfVars
public import Papers.arxiv_2607_16113.Whitney

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bilinear `(CM)` Extension Estimate on `[0, 1]³`

Bilinear `L²(ℝ⁵)` Fourier extension estimates on separated 3D dyadic boxes in `[0, 1]³` for all
five `(CM)` quadratic normal forms `(ξ₂² ± ξ₃², ξ₁² ± ξ₂²)` and `(ξ₂ ξ₃, ξ₁² + ξ₂² - ξ₃²)`.

## Main declarations

* `Papers.«arxiv-2607.16113».quadExtensionOp_eq_oscExtOp_of_support_subset`: bridges
  `quadExtensionOp A B K` to `oscExtOp (quadForm A) (quadForm B) τ` for functions supported in
  `τ ⊆ K`.
* `Papers.«arxiv-2607.16113».dyadicBox_eq_cylinder_zero`,
  `Papers.«arxiv-2607.16113».dyadicBox_eq_cylinder_one`,
  `Papers.«arxiv-2607.16113».dyadicBox_eq_cylinder_two`: coordinate-slice factorizations of
  `dyadicBox`.
* `Papers.«arxiv-2607.16113».fderiv_quadForm_apply_single`: directional derivative formula
  `fderiv ℝ (quadForm A) ξ (EuclideanSpace.single i 1) = 2 * (A *ᵥ ξ.ofLp) i` for symmetric `A`.
* `Papers.«arxiv-2607.16113».bilinearCM_diag`: bilinear `L²` estimate for
  `(cmDiagMatA s₁, cmDiagMatB s₂)` with `s₁, s₂ ∈ {-1, 1}`.
* `Papers.«arxiv-2607.16113».bilinearCM_cross`: bilinear `L²` estimate for
  `(cmCrossMatA, cmCrossMatB)`.
* `Papers.«arxiv-2607.16113».bilinearCM`: unified bilinear `(CM)` estimate across all five normal
  forms.

## Source correspondence

From `L4-estimates_archiv_submission.tex` (`arXiv:2607.16113v1`),
Section 3 (`\label{CMt}`):
* Proposition `\ref{bilinearCM}` (lines 680–684) and its proof (lines 728–814):
  `Papers.«arxiv-2607.16113».bilinearCM_diag`, `Papers.«arxiv-2607.16113».bilinearCM_cross`,
  `Papers.«arxiv-2607.16113».bilinearCM`.

## Formalization notes

* **Lines 809–811**: For the cross normal form `(ξ₂ ξ₃, ξ₁² + ξ₂² - ξ₃²)`, freezing the first
  coordinate `η₀` produces Jacobian determinant `-2 ((ξ₁ - η₁)² + (ξ₂ - η₂)²)` (in 0-indexed
  coordinates) rather than a difference of squares, so `frozenDiffPhaseMap` is globally injective
  on the separated product `joinFiveSet τ I_hat` without removing a quadratic hypersurface `Z₁`.
-/

@[expose] public section

namespace Papers.arxiv_2607_16113

open MeasureTheory

noncomputable section

open scoped ENNReal Matrix Real

section Helpers

/-- On functions supported in `τ ⊆ K`, `quadExtensionOp A B K f` agrees with
`oscExtOp (quadForm A) (quadForm B) τ f`. -/
theorem quadExtensionOp_eq_oscExtOp_of_support_subset (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {τ K : Set (EuclideanSpace ℝ (Fin 3))} (hτK : τ ⊆ K)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hsupp : Function.support f ⊆ τ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K f x = oscExtOp (quadForm A) (quadForm B) τ f x := by
  rw [quadExtensionOp_def, oscExtOp_def,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      simp [Function.notMem_support.1 fun h ↦ hξ (hτK (hsupp h))],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      simp [Function.notMem_support.1 fun h ↦ hξ (hsupp h)]]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [inner_quadSurfaceMap]

/-- Factorization of `dyadicBox j k ℓ n₁ n₂ n₃` along coordinate `0`. -/
theorem dyadicBox_eq_cylinder_zero (j k ℓ n₁ n₂ n₃ : ℕ) :
    dyadicBox j k ℓ n₁ n₂ n₃ =
      {η : EuclideanSpace ℝ (Fin 3) |
        η 0 ∈ dyadicIco j n₁ ∧
          dropCoord 0 η ∈
            {y : EuclideanSpace ℝ (Fin 2) |
              y 0 ∈ dyadicIco k n₂ ∧ y 1 ∈ dyadicIco ℓ n₃}} := by
  ext η; simp only [mem_dyadicBox, Set.mem_ofPred_eq, dropCoord_apply]; rfl

/-- Factorization of `dyadicBox j k ℓ n₁ n₂ n₃` along coordinate `1`. -/
theorem dyadicBox_eq_cylinder_one (j k ℓ n₁ n₂ n₃ : ℕ) :
    dyadicBox j k ℓ n₁ n₂ n₃ =
      {η : EuclideanSpace ℝ (Fin 3) |
        η 1 ∈ dyadicIco k n₂ ∧
          dropCoord 1 η ∈
            {y : EuclideanSpace ℝ (Fin 2) |
              y 0 ∈ dyadicIco j n₁ ∧ y 1 ∈ dyadicIco ℓ n₃}} := by
  ext η; simp only [mem_dyadicBox, Set.mem_ofPred_eq, dropCoord_apply]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h1, h0, h2⟩, fun ⟨h1, h0, h2⟩ ↦ ⟨h0, h1, h2⟩⟩

/-- Factorization of `dyadicBox j k ℓ n₁ n₂ n₃` along coordinate `2`. -/
theorem dyadicBox_eq_cylinder_two (j k ℓ n₁ n₂ n₃ : ℕ) :
    dyadicBox j k ℓ n₁ n₂ n₃ =
      {η : EuclideanSpace ℝ (Fin 3) |
        η 2 ∈ dyadicIco ℓ n₃ ∧
          dropCoord 2 η ∈
            {y : EuclideanSpace ℝ (Fin 2) |
              y 0 ∈ dyadicIco j n₁ ∧ y 1 ∈ dyadicIco k n₂}} := by
  ext η; simp only [mem_dyadicBox, Set.mem_ofPred_eq, dropCoord_apply]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h2, h0, h1⟩, fun ⟨h2, h0, h1⟩ ↦ ⟨h0, h1, h2⟩⟩

/-- Directional derivative of `quadForm A` along the `i`-th standard basis vector for symmetric
`A`. -/
theorem fderiv_quadForm_apply_single {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm A) ξ (EuclideanSpace.single i 1) = 2 * (A *ᵥ ξ.ofLp) i := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have h1 : HasDerivAt (fun t : ℝ ↦ quadForm A (ξ + t • v))
      (fderiv ℝ (quadForm A) ξ v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
    have hq : HasFDerivAt (quadForm A) (fderiv ℝ (quadForm A) ξ) (ξ + (0 : ℝ) • v) := by
      simpa using (differentiable_quadForm A ξ).hasFDerivAt
    exact hq.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (fun t : ℝ ↦ quadForm A (ξ + t • v))
      (2 * dotProduct v.ofLp (A *ᵥ ξ.ofLp)) 0 := by
    have heq : (fun t : ℝ ↦ quadForm A (ξ + t • v)) =
        fun t : ℝ ↦ quadForm A ξ + (2 * dotProduct v.ofLp (A *ᵥ ξ.ofLp)) * t +
          quadForm A v * t ^ 2 := by
      ext t; rw [quadForm_add_smul_of_isSymm hA]; ring
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ ↦ quadForm A ξ + (2 * dotProduct v.ofLp (A *ᵥ ξ.ofLp)) * t +
        quadForm A v * t ^ 2)
        (0 + (2 * dotProduct v.ofLp (A *ᵥ ξ.ofLp)) * 1 + quadForm A v * (2 * 0 ^ 1)) 0 :=
      ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul _)).add
        ((hasDerivAt_pow 2 0).const_mul _)
    simpa using hd
  have hdot : dotProduct v.ofLp (A *ᵥ ξ.ofLp) = (A *ᵥ ξ.ofLp) i := by simp [v, PiLp.ofLp_single]
  simpa [hdot] using h1.unique h2

private lemma fderiv_quadForm_apply_single_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm A) ξ (EuclideanSpace.single i 1) =
      quadForm A (ξ + EuclideanSpace.single i 1) -
        quadForm A ξ - quadForm A (EuclideanSpace.single i 1) := by
  rw [fderiv_quadForm_apply_single hA]
  have h := quadForm_add_smul_of_isSymm hA ξ (EuclideanSpace.single i 1) 1
  have hdot : dotProduct (EuclideanSpace.single i (1 : ℝ)).ofLp (A *ᵥ ξ.ofLp) =
      (A *ᵥ ξ.ofLp) i := by simp [PiLp.ofLp_single]
  rw [one_smul, one_pow, one_mul, mul_one, hdot] at h
  linarith

private lemma measurableSet_box2D (a b c d : ℕ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ dyadicIco a b ∧ y 1 ∈ dyadicIco c d} := by
  rw [show {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco a b ∧ y 1 ∈ dyadicIco c d} =
      ((EuclideanSpace.proj 0) ⁻¹' dyadicIco a b) ∩
        ((EuclideanSpace.proj 1) ⁻¹' dyadicIco c d) from by ext y; simp]
  exact ((measurableSet_dyadicIco a b).preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    ((measurableSet_dyadicIco c d).preimage (EuclideanSpace.proj 1).continuous.measurable)

private lemma isBounded_box2D {a b c d : ℕ} (hb : b < 2 ^ a) (hd : d < 2 ^ c) :
    Bornology.IsBounded {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ dyadicIco a b ∧ y 1 ∈ dyadicIco c d} := by
  refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)).subset
    fun y hy ↦ ?_
  have hy0 := dyadicIco_subset_Icc_zero_one hb hy.1
  have hy1 := dyadicIco_subset_Icc_zero_one hd hy.2
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg y) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : ‖y 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hy0.1, hy0.2]
  have h1 : ‖y 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hy1.1, hy1.2]
  linarith

private lemma eLpNorm_quadExtensionOp_mul_freeze
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3) {j k ℓ : ℕ}
    {p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)}
    {b m_idx a₀ n₀ a₁ n₁ : ℕ} (hn₀ : n₀ < 2 ^ a₀) (hn₁ : n₁ < 2 ^ a₁)
    (hτ' : dyadicBox j k ℓ q.1 q.2.1 q.2.2 =
      {η | η m ∈ dyadicIco b m_idx ∧
        dropCoord m η ∈ {y : EuclideanSpace ℝ (Fin 2) |
          y 0 ∈ dyadicIco a₀ n₀ ∧ y 1 ∈ dyadicIco a₁ n₁}})
    {c_J : ℝ} (hcJ : 0 < c_J)
    (hinj : ∀ t ∈ dyadicIco b m_idx,
      Set.InjOn (frozenDiffPhaseMap (quadForm A) (quadForm B) m t)
        (joinFiveSet (dyadicBox j k ℓ p.1 p.2.1 p.2.2)
          {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco a₀ n₀ ∧ y 1 ∈ dyadicIco a₁ n₁}))
    (hdet : ∀ t ∈ dyadicIco b m_idx,
      ∀ z ∈ joinFiveSet (dyadicBox j k ℓ p.1 p.2.1 p.2.2)
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ dyadicIco a₀ n₀ ∧ y 1 ∈ dyadicIco a₁ n₁},
        c_J ≤ |(fderiv ℝ (frozenDiffPhaseMap (quadForm A) (quadForm B) m t) z).det|)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp A B unitCube f x * quadExtensionOp A B unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ b).sqrt *
          c_J ^ (-(1 / 2 : ℝ))) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hp_sub : dyadicBox j k ℓ p.1 p.2.1 p.2.2 ⊆ unitCube :=
    dyadicBox_subset_unitCube p.1.isLt p.2.1.isLt p.2.2.isLt
  have hq_sub : dyadicBox j k ℓ q.1 q.2.1 q.2.2 ⊆ unitCube :=
    dyadicBox_subset_unitCube q.1.isLt q.2.1.isLt q.2.2.isLt
  have hIm_fin : volume (dyadicIco b m_idx) < ∞ := by
    rw [volume_dyadicIco]; exact ENNReal.ofReal_lt_top
  simp_rw [quadExtensionOp_eq_oscExtOp_of_support_subset A B hp_sub hfsupp,
    quadExtensionOp_eq_oscExtOp_of_support_subset A B hq_sub hgsupp]
  rw [← volume_real_dyadicIco b m_idx]
  refine (eLpNorm_oscExtOp_mul_le_of_frozen_jacobian
    (contDiff_quadForm A) (contDiff_quadForm B) m
    (isCompact_unitCube.isBounded.subset hp_sub) (measurableSet_dyadicBox _ _ _ _ _ _)
    (measurableSet_dyadicIco _ _) hIm_fin (isBounded_box2D hn₀ hn₁)
    (measurableSet_box2D _ _ _ _) hτ' hcJ hinj hdet (hf.restrict _) (hg.restrict _)).trans ?_
  gcongr <;> exact Measure.restrict_le_self

private lemma frozenDiffPhaseMap_eq_coords {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {m : Fin 3} {t : ℝ} {z z' : EuclideanSpace ℝ (Fin 5)}
    (h : frozenDiffPhaseMap Q₁ Q₂ m t z = frozenDiffPhaseMap Q₁ Q₂ m t z') :
    let ξ := (splitFive z).1; let ξ' := (splitFive z').1
    let η := insertCoord m t (splitFive z).2; let η' := insertCoord m t (splitFive z').2
    ξ 0 - η 0 = ξ' 0 - η' 0 ∧ ξ 1 - η 1 = ξ' 1 - η' 1 ∧ ξ 2 - η 2 = ξ' 2 - η' 2 ∧
      Q₁ ξ - Q₁ η = Q₁ ξ' - Q₁ η' ∧ Q₂ ξ - Q₂ η = Q₂ ξ' - Q₂ η' :=
  ⟨by simpa only [frozenDiffPhaseMap_apply_castAdd] using congrArg (fun u ↦ u (Fin.castAdd 2 0)) h,
   by simpa only [frozenDiffPhaseMap_apply_castAdd] using congrArg (fun u ↦ u (Fin.castAdd 2 1)) h,
   by simpa only [frozenDiffPhaseMap_apply_castAdd] using congrArg (fun u ↦ u (Fin.castAdd 2 2)) h,
   by simpa only [frozenDiffPhaseMap_apply_three] using congrArg (fun u ↦ u 3) h,
   by simpa only [frozenDiffPhaseMap_apply_four] using congrArg (fun u ↦ u 4) h⟩

private lemma eq_of_frozen_eta_eq {m : Fin 3} {t : ℝ} {z z' : EuclideanSpace ℝ (Fin 5)}
    (h0 : (splitFive z).1 0 - insertCoord m t (splitFive z).2 0 =
      (splitFive z').1 0 - insertCoord m t (splitFive z').2 0)
    (h1 : (splitFive z).1 1 - insertCoord m t (splitFive z).2 1 =
      (splitFive z').1 1 - insertCoord m t (splitFive z').2 1)
    (h2 : (splitFive z).1 2 - insertCoord m t (splitFive z).2 2 =
      (splitFive z').1 2 - insertCoord m t (splitFive z').2 2)
    (hη : insertCoord m t (splitFive z).2 = insertCoord m t (splitFive z').2) : z = z' := by
  have hy : (splitFive z).2 = (splitFive z').2 := by
    rw [← dropCoord_insertCoord m t (splitFive z).2, hη, dropCoord_insertCoord]
  have hξ : (splitFive z).1 = (splitFive z').1 := by
    ext i; fin_cases i <;> dsimp <;> linarith [congrArg (fun v ↦ v 0) hη,
      congrArg (fun v ↦ v 1) hη, congrArg (fun v ↦ v 2) hη]
  rw [← joinFive_splitFive z, ← joinFive_splitFive z', Prod.ext hξ hy]

private lemma sep_of_mem_joinFiveSet {j k ℓ : ℕ}
    {p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hpq : WhitneyPair3D j k ℓ p q)
    {m : Fin 3} {I_m : Set ℝ} {I_hat : Set (EuclideanSpace ℝ (Fin 2))}
    (hτ' : dyadicBox j k ℓ q.1 q.2.1 q.2.2 = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {t : ℝ} (ht : t ∈ I_m) {z : EuclideanSpace ℝ (Fin 5)}
    (hz : z ∈ joinFiveSet (dyadicBox j k ℓ p.1 p.2.1 p.2.2) I_hat) :
    (2 : ℝ)⁻¹ ^ j ≤ |(splitFive z).1 0 - insertCoord m t (splitFive z).2 0| ∧
      (2 : ℝ)⁻¹ ^ k ≤ |(splitFive z).1 1 - insertCoord m t (splitFive z).2 1| ∧
      (2 : ℝ)⁻¹ ^ ℓ ≤ |(splitFive z).1 2 - insertCoord m t (splitFive z).2 2| := by
  rw [mem_joinFiveSet_iff] at hz
  have hη : insertCoord m t (splitFive z).2 ∈ dyadicBox j k ℓ q.1 q.2.1 q.2.2 := by
    rw [hτ']; exact ⟨by simpa using ht, by simpa using hz.2⟩
  have hsep := (whitneyPair3D_sep hpq).1 _ hz.1 _ hη
  exact ⟨hsep.1.1, hsep.2.1.1, hsep.2.2.1⟩

private lemma abs_sub_ne_zero_of_pow_le {x y : ℝ} {n : ℕ}
    (h : (2 : ℝ)⁻¹ ^ n ≤ |x - y|) : x - y ≠ 0 := fun h0 ↦ by
  rw [h0, abs_zero] at h; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]

private lemma eq_of_sq_sub_sq_eq_of_sep {a b a' b' : ℝ} {n : ℕ} (hd : a - b = a' - b')
    (hsq : a ^ 2 - b ^ 2 = a' ^ 2 - b' ^ 2) (hsep : (2 : ℝ)⁻¹ ^ n ≤ |a - b|) : b = b' := by
  have h : 2 * (a - b) * (b - b') = 0 := by
    have ha : a = b + (a - b) := by ring
    have ha' : a' = b' + (a - b) := by linarith
    rw [ha, ha'] at hsq; linarith
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd (by linarith) (abs_sub_ne_zero_of_pow_le hsep)
  · linarith

private lemma inv_two_pow_eq_rpow (n : ℕ) : ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by positivity)]

private lemma diag_const_le (a b c j k ℓ : ℕ) (habc : a + b + c = j + k + ℓ)
    (ha : a ≤ c) (hb : b ≤ c) :
    (2 * Real.pi) ^ (5 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ c).sqrt *
        (4 * (2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) ^ (-(1 / 2 : ℝ)) ≤
      (2 * Real.pi) ^ (5 / 2 : ℝ) / 2 * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6) := by
  have hsqrt : ((2 : ℝ)⁻¹ ^ c).sqrt = (2 : ℝ) ^ (-(c : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, inv_two_pow_eq_rpow, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hcj : (4 * (2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) ^ (-(1 / 2 : ℝ)) =
      (1 / 2) * (2 : ℝ) ^ (((a : ℝ) + b) / 2) := by
    rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity), h4, inv_two_pow_eq_rpow,
      inv_two_pow_eq_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [hsqrt, hcj]
  have hexp : -(c : ℝ) / 2 + ((a : ℝ) + b) / 2 ≤ ((j + k + ℓ : ℕ) : ℝ) / 6 := by
    have habc' : (a : ℝ) + b + c = ((j + k + ℓ : ℕ) : ℝ) := by exact_mod_cast habc
    have ha' : (a : ℝ) ≤ c := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ c := by exact_mod_cast hb
    linarith
  calc (2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(c : ℝ) / 2) *
        (1 / 2 * (2 : ℝ) ^ (((a : ℝ) + b) / 2))
      = (2 * Real.pi) ^ (5 / 2 : ℝ) / 2 *
          ((2 : ℝ) ^ (-(c : ℝ) / 2) * (2 : ℝ) ^ (((a : ℝ) + b) / 2)) := by ring
    _ = (2 * Real.pi) ^ (5 / 2 : ℝ) / 2 * (2 : ℝ) ^ (-(c : ℝ) / 2 + ((a : ℝ) + b) / 2) := by
          rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2 * Real.pi) ^ (5 / 2 : ℝ) / 2 * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)

private lemma cross_const_le (a₁ a₂ b j k ℓ : ℕ)
    (hbound : ((a₁ : ℝ) + a₂ - b) / 2 ≤ ((j + k + ℓ : ℕ) : ℝ) / 6) :
    (2 * Real.pi) ^ (5 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ b).sqrt *
        (2 * (2 : ℝ)⁻¹ ^ a₁ * (2 : ℝ)⁻¹ ^ a₂) ^ (-(1 / 2 : ℝ)) ≤
      (2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6) := by
  have hsqrt : ((2 : ℝ)⁻¹ ^ b).sqrt = (2 : ℝ) ^ (-(b : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, inv_two_pow_eq_rpow, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
  have hcj : (2 * (2 : ℝ)⁻¹ ^ a₁ * (2 : ℝ)⁻¹ ^ a₂) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (((a₁ : ℝ) + a₂) / 2) := by
    rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity), h2, inv_two_pow_eq_rpow,
      inv_two_pow_eq_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [hsqrt, hcj]
  calc (2 * Real.pi) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 2) *
        ((Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (((a₁ : ℝ) + a₂) / 2))
      = (2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 *
          ((2 : ℝ) ^ (-(b : ℝ) / 2) * (2 : ℝ) ^ (((a₁ : ℝ) + a₂) / 2)) := by
          rw [div_eq_mul_inv]; ring
    _ = (2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 *
          (2 : ℝ) ^ (((a₁ : ℝ) + a₂ - b) / 2) := by
          rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    _ ≤ (2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound) (by positivity)

end Helpers

section DiagCase

private lemma fderiv_cmDiagMatA (s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm (cmDiagMatA s₁)) ξ (EuclideanSpace.single i 1) =
      ![0, 2 * ξ 1, 2 * s₁ * ξ 2] i := by
  rw [fderiv_quadForm_apply_single_eq (cmDiagMatA_isSymm s₁)]
  fin_cases i <;>
    simp only [quadForm_cmDiagMatA, PiLp.add_apply, PiLp.single_apply, Fin.isValue] <;>
    norm_num <;> ring

private lemma fderiv_cmDiagMatB (s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm (cmDiagMatB s₂)) ξ (EuclideanSpace.single i 1) =
      ![2 * ξ 0, 2 * s₂ * ξ 1, 0] i := by
  rw [fderiv_quadForm_apply_single_eq (cmDiagMatB_isSymm s₂)]
  fin_cases i <;>
    simp only [quadForm_cmDiagMatB, PiLp.add_apply, PiLp.single_apply, Fin.isValue] <;>
    norm_num <;> ring

private lemma abs_det_cmDiag_zero (s₁ s₂ t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap (quadForm (cmDiagMatA s₁))
        (quadForm (cmDiagMatB s₂)) 0 t) z).det| =
      4 * |s₁| * |s₂| * |(splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1| *
        |(splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2| := by
  rw [abs_det_fderiv_frozenDiffPhaseMap_zero
    (differentiable_quadForm _) (differentiable_quadForm _)]
  simp only [fderiv_cmDiagMatA, fderiv_cmDiagMatB, Matrix.cons_val]
  have h : (2 * (splitFive z).1 1 - 2 * insertCoord 0 t (splitFive z).2 1) * (0 - 0) -
      (2 * s₁ * (splitFive z).1 2 - 2 * s₁ * insertCoord 0 t (splitFive z).2 2) *
        (2 * s₂ * (splitFive z).1 1 - 2 * s₂ * insertCoord 0 t (splitFive z).2 1) =
      -(4 * s₁ * s₂ * ((splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1) *
        ((splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2)) := by ring
  rw [h, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul]; norm_num

private lemma abs_det_cmDiag_one (s₁ s₂ t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap (quadForm (cmDiagMatA s₁))
        (quadForm (cmDiagMatB s₂)) 1 t) z).det| =
      4 * |s₁| * |(splitFive z).1 0 - insertCoord 1 t (splitFive z).2 0| *
        |(splitFive z).1 2 - insertCoord 1 t (splitFive z).2 2| := by
  rw [abs_det_fderiv_frozenDiffPhaseMap_one
    (differentiable_quadForm _) (differentiable_quadForm _)]
  simp only [fderiv_cmDiagMatA, fderiv_cmDiagMatB, Matrix.cons_val_zero, Matrix.cons_val]
  have h : (0 - 0) * (0 - 0) -
      (2 * s₁ * (splitFive z).1 2 - 2 * s₁ * insertCoord 1 t (splitFive z).2 2) *
        (2 * (splitFive z).1 0 - 2 * insertCoord 1 t (splitFive z).2 0) =
      -(4 * s₁ * ((splitFive z).1 0 - insertCoord 1 t (splitFive z).2 0) *
        ((splitFive z).1 2 - insertCoord 1 t (splitFive z).2 2)) := by ring
  rw [h, abs_neg, abs_mul, abs_mul, abs_mul]; norm_num

private lemma abs_det_cmDiag_two (s₁ s₂ t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap (quadForm (cmDiagMatA s₁))
        (quadForm (cmDiagMatB s₂)) 2 t) z).det| =
      4 * |(splitFive z).1 0 - insertCoord 2 t (splitFive z).2 0| *
        |(splitFive z).1 1 - insertCoord 2 t (splitFive z).2 1| := by
  rw [abs_det_fderiv_frozenDiffPhaseMap_two
    (differentiable_quadForm _) (differentiable_quadForm _)]
  simp only [fderiv_cmDiagMatA, fderiv_cmDiagMatB, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : (0 - 0) * (2 * s₂ * (splitFive z).1 1 - 2 * s₂ * insertCoord 2 t (splitFive z).2 1) -
      (2 * (splitFive z).1 1 - 2 * insertCoord 2 t (splitFive z).2 1) *
        (2 * (splitFive z).1 0 - 2 * insertCoord 2 t (splitFive z).2 0) =
      -(4 * ((splitFive z).1 0 - insertCoord 2 t (splitFive z).2 0) *
        ((splitFive z).1 1 - insertCoord 2 t (splitFive z).2 1)) := by ring
  rw [h, abs_neg, abs_mul, abs_mul]; norm_num

private lemma bilinearCM_diag_freeze_zero {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ))
    (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ)) {j k ℓ : ℕ} (hkj : k ≤ j) (hℓj : ℓ ≤ j)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube f x *
          quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hτ' := dyadicBox_eq_cylinder_zero j k ℓ q.1 q.2.1 q.2.2
  refine (eLpNorm_quadExtensionOp_mul_freeze (cmDiagMatA s₁) (cmDiagMatB s₂) 0 q.2.1.isLt
    q.2.2.isLt hτ' (c_J := 4 * (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ ℓ) (by positivity)
    (fun t ht z hz z' hz' hEq ↦ ?_) (fun t ht z hz ↦ ?_) f g hf hg hfsupp hgsupp).trans
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (diag_const_le k ℓ j j k ℓ (by omega) hkj hℓj)) le_rfl) le_rfl)
  · obtain ⟨h0, h1, h2, hQ1, hQ2⟩ := frozenDiffPhaseMap_eq_coords hEq
    have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    have hη0 : insertCoord 0 t (splitFive z).2 0 = insertCoord 0 t (splitFive z').2 0 := by simp
    have hξ0 : (splitFive z).1 0 = (splitFive z').1 0 := by linarith
    have hη1 : insertCoord 0 t (splitFive z).2 1 = insertCoord 0 t (splitFive z').2 1 := by
      simp only [quadForm_cmDiagMatB] at hQ2
      refine eq_of_sq_sub_sq_eq_of_sep h1 (mul_left_cancel₀ hs₂_ne ?_) hsep.2.1
      rw [hξ0, hη0] at hQ2; linarith
    have hξ1 : (splitFive z).1 1 = (splitFive z').1 1 := by linarith
    have hη2 : insertCoord 0 t (splitFive z).2 2 = insertCoord 0 t (splitFive z').2 2 := by
      simp only [quadForm_cmDiagMatA] at hQ1
      refine eq_of_sq_sub_sq_eq_of_sep h2 (mul_left_cancel₀ hs₁_ne ?_) hsep.2.2
      rw [hξ1, hη1] at hQ1; linarith
    exact eq_of_frozen_eta_eq h0 h1 h2 (by ext i; fin_cases i <;> dsimp <;> assumption)
  · have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    rw [abs_det_cmDiag_zero, hs₁_abs, hs₂_abs, mul_one, mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsep.2.1 (by norm_num))
      hsep.2.2 (by positivity) (by positivity)

private lemma bilinearCM_diag_freeze_one {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ))
    {j k ℓ : ℕ} (hjk : j ≤ k) (hℓk : ℓ ≤ k)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube f x *
          quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hτ' := dyadicBox_eq_cylinder_one j k ℓ q.1 q.2.1 q.2.2
  refine (eLpNorm_quadExtensionOp_mul_freeze (cmDiagMatA s₁) (cmDiagMatB s₂) 1 q.1.isLt
    q.2.2.isLt hτ' (c_J := 4 * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ ℓ) (by positivity)
    (fun t ht z hz z' hz' hEq ↦ ?_) (fun t ht z hz ↦ ?_) f g hf hg hfsupp hgsupp).trans
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (diag_const_le j ℓ k j k ℓ (by omega) hjk hℓk)) le_rfl) le_rfl)
  · obtain ⟨h0, h1, h2, hQ1, hQ2⟩ := frozenDiffPhaseMap_eq_coords hEq
    have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    have hη1 : insertCoord 1 t (splitFive z).2 1 = insertCoord 1 t (splitFive z').2 1 := by simp
    have hξ1 : (splitFive z).1 1 = (splitFive z').1 1 := by linarith
    have hη2 : insertCoord 1 t (splitFive z).2 2 = insertCoord 1 t (splitFive z').2 2 := by
      simp only [quadForm_cmDiagMatA] at hQ1
      refine eq_of_sq_sub_sq_eq_of_sep h2 (mul_left_cancel₀ hs₁_ne ?_) hsep.2.2
      rw [hξ1, hη1] at hQ1; linarith
    have hη0 : insertCoord 1 t (splitFive z).2 0 = insertCoord 1 t (splitFive z').2 0 := by
      simp only [quadForm_cmDiagMatB] at hQ2
      refine eq_of_sq_sub_sq_eq_of_sep h0 ?_ hsep.1
      rw [hξ1, hη1] at hQ2; linarith
    exact eq_of_frozen_eta_eq h0 h1 h2 (by ext i; fin_cases i <;> dsimp <;> assumption)
  · have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    rw [abs_det_cmDiag_one, hs₁_abs, mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsep.1 (by norm_num))
      hsep.2.2 (by positivity) (by positivity)

private lemma bilinearCM_diag_freeze_two (s₁ s₂ : ℝ) {j k ℓ : ℕ}
    (hjℓ : j ≤ ℓ) (hkℓ : k ≤ ℓ)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube f x *
          quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hτ' := dyadicBox_eq_cylinder_two j k ℓ q.1 q.2.1 q.2.2
  refine (eLpNorm_quadExtensionOp_mul_freeze (cmDiagMatA s₁) (cmDiagMatB s₂) 2 q.1.isLt
    q.2.1.isLt hτ' (c_J := 4 * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ k) (by positivity)
    (fun t ht z hz z' hz' hEq ↦ ?_) (fun t ht z hz ↦ ?_) f g hf hg hfsupp hgsupp).trans
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (diag_const_le j k ℓ j k ℓ rfl hjℓ hkℓ)) le_rfl) le_rfl)
  · obtain ⟨h0, h1, h2, hQ1, hQ2⟩ := frozenDiffPhaseMap_eq_coords hEq
    have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    have hη2 : insertCoord 2 t (splitFive z).2 2 = insertCoord 2 t (splitFive z').2 2 := by simp
    have hξ2 : (splitFive z).1 2 = (splitFive z').1 2 := by linarith
    have hη1 : insertCoord 2 t (splitFive z).2 1 = insertCoord 2 t (splitFive z').2 1 := by
      simp only [quadForm_cmDiagMatA] at hQ1
      refine eq_of_sq_sub_sq_eq_of_sep h1 ?_ hsep.2.1
      rw [hξ2, hη2] at hQ1; linarith
    have hξ1 : (splitFive z).1 1 = (splitFive z').1 1 := by linarith
    have hη0 : insertCoord 2 t (splitFive z).2 0 = insertCoord 2 t (splitFive z').2 0 := by
      simp only [quadForm_cmDiagMatB] at hQ2
      refine eq_of_sq_sub_sq_eq_of_sep h0 ?_ hsep.1
      rw [hξ1, hη1] at hQ2; linarith
    exact eq_of_frozen_eta_eq h0 h1 h2 (by ext i; fin_cases i <;> dsimp <;> assumption)
  · have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    rw [abs_det_cmDiag_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsep.1 (by norm_num))
      hsep.2.1 (by positivity) (by positivity)

private lemma bilinearCM_diag_le {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ))
    (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ)) (j k ℓ : ℕ)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube f x *
          quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  rcases le_total k j with hkj | hjk
  · rcases le_total ℓ j with hℓj | hjℓ
    · exact bilinearCM_diag_freeze_zero hs₁ hs₂ hkj hℓj p q hpq f g hf hg hfsupp hgsupp
    · exact bilinearCM_diag_freeze_two s₁ s₂ hjℓ (hkj.trans hjℓ) p q hpq f g hf hg hfsupp hgsupp
  · rcases le_total ℓ k with hℓk | hkℓ
    · exact bilinearCM_diag_freeze_one hs₁ hjk hℓk p q hpq f g hf hg hfsupp hgsupp
    · exact bilinearCM_diag_freeze_two s₁ s₂ (hjk.trans hkℓ) hkℓ p q hpq f g hf hg hfsupp hgsupp

/-- Bilinear `L²` restriction estimate for the four diagonal `(CM)` normal forms
`(cmDiagMatA s₁, cmDiagMatB s₂)` (`s₁, s₂ ∈ {-1, 1}`) on separated 3D dyadic boxes in
`[0, 1]³`, with a universal constant independent of `s₁, s₂`, the dyadic scales, the boxes,
and the functions. -/
theorem bilinearCM_diag :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s₁ s₂ : ℝ}, s₁ ∈ ({-1, 1} : Set ℝ) → s₂ ∈ ({-1, 1} : Set ℝ) →
        ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
          WhitneyPair3D j k ℓ m n →
          ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
            MemLp f 2 volume → MemLp g 2 volume →
            Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
            Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
            eLpNorm (fun x ↦
                quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube f x *
                  quadExtensionOp (cmDiagMatA s₁) (cmDiagMatB s₂) unitCube g x) 2 volume ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
                eLpNorm f 2 volume * eLpNorm g 2 volume :=
  ⟨(2 * Real.pi) ^ (5 / 2 : ℝ) / 2, by positivity,
    fun hs₁ hs₂ j k ℓ m n hmn f g hf hg hfsupp hgsupp ↦
      bilinearCM_diag_le hs₁ hs₂ j k ℓ m n hmn f g hf hg hfsupp hgsupp⟩

end DiagCase

section CrossCase

private lemma fderiv_cmCrossMatA (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm cmCrossMatA) ξ (EuclideanSpace.single i 1) =
      ![0, ξ 2, ξ 1] i := by
  rw [fderiv_quadForm_apply_single_eq cmCrossMatA_isSymm]
  fin_cases i <;>
    simp only [quadForm_cmCrossMatA, PiLp.add_apply, PiLp.single_apply, Fin.isValue] <;>
    norm_num <;> ring

private lemma fderiv_cmCrossMatB (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (quadForm cmCrossMatB) ξ (EuclideanSpace.single i 1) =
      ![2 * ξ 0, 2 * ξ 1, -2 * ξ 2] i := by
  rw [fderiv_quadForm_apply_single_eq cmCrossMatB_isSymm]
  fin_cases i <;>
    simp only [quadForm_cmCrossMatB, PiLp.add_apply, PiLp.single_apply, Fin.isValue] <;>
    norm_num <;> ring

private lemma abs_det_cmCross_two (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap (quadForm cmCrossMatA)
        (quadForm cmCrossMatB) 2 t) z).det| =
      2 * |(splitFive z).1 0 - insertCoord 2 t (splitFive z).2 0| *
        |(splitFive z).1 2 - insertCoord 2 t (splitFive z).2 2| := by
  rw [abs_det_fderiv_frozenDiffPhaseMap_two
    (differentiable_quadForm _) (differentiable_quadForm _)]
  simp only [fderiv_cmCrossMatA, fderiv_cmCrossMatB, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : (0 - 0) * (2 * (splitFive z).1 1 - 2 * insertCoord 2 t (splitFive z).2 1) -
      ((splitFive z).1 2 - insertCoord 2 t (splitFive z).2 2) *
        (2 * (splitFive z).1 0 - 2 * insertCoord 2 t (splitFive z).2 0) =
      -(2 * ((splitFive z).1 0 - insertCoord 2 t (splitFive z).2 0) *
        ((splitFive z).1 2 - insertCoord 2 t (splitFive z).2 2)) := by ring
  rw [h, abs_neg, abs_mul, abs_mul]; norm_num

private lemma abs_det_cmCross_zero (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap (quadForm cmCrossMatA)
        (quadForm cmCrossMatB) 0 t) z).det| =
      2 * (((splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1) ^ 2 +
        ((splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2) ^ 2) := by
  rw [abs_det_fderiv_frozenDiffPhaseMap_zero
    (differentiable_quadForm _) (differentiable_quadForm _)]
  simp only [fderiv_cmCrossMatA, fderiv_cmCrossMatB, Matrix.cons_val_one, Matrix.cons_val]
  have h : ((splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2) *
        (-2 * (splitFive z).1 2 - -2 * insertCoord 0 t (splitFive z).2 2) -
      ((splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1) *
        (2 * (splitFive z).1 1 - 2 * insertCoord 0 t (splitFive z).2 1) =
      -(2 * (((splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1) ^ 2 +
        ((splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2) ^ 2)) := by ring
  rw [h, abs_neg, abs_of_nonneg (by positivity)]

private lemma bilinearCM_cross_freeze_two {j k ℓ : ℕ} (hjk : j ≤ k) (hjℓ : j ≤ ℓ)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp cmCrossMatA cmCrossMatB unitCube f x *
          quadExtensionOp cmCrossMatA cmCrossMatB unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hτ' := dyadicBox_eq_cylinder_two j k ℓ q.1 q.2.1 q.2.2
  have hbound : ((j : ℝ) + ℓ - ℓ) / 2 ≤ ((j + k + ℓ : ℕ) : ℝ) / 6 := by
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hjℓ' : (j : ℝ) ≤ ℓ := by exact_mod_cast hjℓ
    push_cast; linarith
  refine (eLpNorm_quadExtensionOp_mul_freeze cmCrossMatA cmCrossMatB 2 q.1.isLt q.2.1.isLt
    hτ' (c_J := 2 * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ ℓ) (by positivity)
    (fun t ht z hz z' hz' hEq ↦ ?_) (fun t ht z hz ↦ ?_) f g hf hg hfsupp hgsupp).trans
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (cross_const_le j ℓ ℓ j k ℓ hbound)) le_rfl) le_rfl)
  · obtain ⟨h0, h1, h2, hQ1, hQ2⟩ := frozenDiffPhaseMap_eq_coords hEq
    have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    have hη2 : insertCoord 2 t (splitFive z).2 2 = insertCoord 2 t (splitFive z').2 2 := by simp
    have hξ2 : (splitFive z).1 2 = (splitFive z').1 2 := by linarith
    have ht1 : insertCoord 2 t (splitFive z).2 2 = t := by simp
    have hne2 := abs_sub_ne_zero_of_pow_le (ht1 ▸ hsep.2.2)
    have hη1 : insertCoord 2 t (splitFive z).2 1 = insertCoord 2 t (splitFive z').2 1 := by
      simp only [quadForm_cmCrossMatA] at hQ1
      have ht2 : insertCoord 2 t (splitFive z').2 2 = t := by simp
      have hmul : ((splitFive z).1 2 - t) *
          (insertCoord 2 t (splitFive z).2 1 - insertCoord 2 t (splitFive z').2 1) = 0 := by
        have hξ1' : (splitFive z').1 1 = insertCoord 2 t (splitFive z').2 1 +
            ((splitFive z).1 1 - insertCoord 2 t (splitFive z).2 1) := by linarith
        rw [ht1, ht2, ← hξ2, hξ1'] at hQ1; linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hne2
      · linarith
    have hξ1 : (splitFive z).1 1 = (splitFive z').1 1 := by linarith
    have hη0 : insertCoord 2 t (splitFive z).2 0 = insertCoord 2 t (splitFive z').2 0 := by
      simp only [quadForm_cmCrossMatB] at hQ2
      refine eq_of_sq_sub_sq_eq_of_sep h0 ?_ hsep.1
      rw [hξ1, hη1, hξ2, hη2] at hQ2; linarith
    exact eq_of_frozen_eta_eq h0 h1 h2 (by ext i; fin_cases i <;> dsimp <;> assumption)
  · have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    rw [abs_det_cmCross_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsep.1 (by norm_num))
      hsep.2.2 (by positivity) (by positivity)

private lemma bilinearCM_cross_freeze_zero {j k ℓ : ℕ} (hkj_or : k ≤ j ∨ ℓ ≤ j)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp cmCrossMatA cmCrossMatB unitCube f x *
          quadExtensionOp cmCrossMatA cmCrossMatB unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  let r := min k ℓ
  have hrj' : (r : ℝ) ≤ j := by exact_mod_cast min_le_iff.mpr hkj_or
  have hrk' : (r : ℝ) ≤ k := by exact_mod_cast min_le_left k ℓ
  have hrℓ' : (r : ℝ) ≤ ℓ := by exact_mod_cast min_le_right k ℓ
  have hbound : ((r : ℝ) + r - j) / 2 ≤ ((j + k + ℓ : ℕ) : ℝ) / 6 := by push_cast; linarith
  have hτ' := dyadicBox_eq_cylinder_zero j k ℓ q.1 q.2.1 q.2.2
  refine (eLpNorm_quadExtensionOp_mul_freeze cmCrossMatA cmCrossMatB 0 q.2.1.isLt q.2.2.isLt
    hτ' (c_J := 2 * (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ r) (by positivity)
    (fun t ht z hz z' hz' hEq ↦ ?_) (fun t ht z hz ↦ ?_) f g hf hg hfsupp hgsupp).trans
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (cross_const_le r r j j k ℓ hbound)) le_rfl) le_rfl)
  · obtain ⟨h0, h1, h2, hQ1, hQ2⟩ := frozenDiffPhaseMap_eq_coords hEq
    have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    have hη0 : insertCoord 0 t (splitFive z).2 0 = insertCoord 0 t (splitFive z').2 0 := by simp
    have hξ0 : (splitFive z).1 0 = (splitFive z').1 0 := by linarith
    set δ₁ := (splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1
    set δ₂ := (splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2
    have hδ1_ne : δ₁ ≠ 0 := abs_sub_ne_zero_of_pow_le hsep.2.1
    have hδpos : 0 < δ₁ ^ 2 + δ₂ ^ 2 := by positivity
    set a := insertCoord 0 t (splitFive z).2 1 - insertCoord 0 t (splitFive z').2 1
    set b := insertCoord 0 t (splitFive z).2 2 - insertCoord 0 t (splitFive z').2 2
    have hξ1 : (splitFive z).1 1 = insertCoord 0 t (splitFive z).2 1 + δ₁ := by dsimp [δ₁]; ring
    have hξ2 : (splitFive z).1 2 = insertCoord 0 t (splitFive z).2 2 + δ₂ := by dsimp [δ₂]; ring
    have hξ1' : (splitFive z').1 1 = insertCoord 0 t (splitFive z').2 1 + δ₁ := by
      dsimp [δ₁]; linarith
    have hξ2' : (splitFive z').1 2 = insertCoord 0 t (splitFive z').2 2 + δ₂ := by
      dsimp [δ₂]; linarith
    have hlin1 : δ₂ * a + δ₁ * b = 0 := by
      simp only [quadForm_cmCrossMatA] at hQ1; rw [hξ1, hξ2, hξ1', hξ2'] at hQ1
      dsimp [a, b]; linarith
    have hlin2 : δ₁ * a - δ₂ * b = 0 := by
      simp only [quadForm_cmCrossMatB] at hQ2
      rw [hξ0, hη0, hξ1, hξ2, hξ1', hξ2'] at hQ2
      dsimp [a, b]; linarith
    have ha0 : a = 0 := (mul_eq_zero.mp (by
      calc (δ₁ ^ 2 + δ₂ ^ 2) * a = δ₂ * (δ₂ * a + δ₁ * b) + δ₁ * (δ₁ * a - δ₂ * b) := by ring
        _ = 0 := by rw [hlin1, hlin2]; ring)).resolve_left hδpos.ne'
    have hb0 : b = 0 := (mul_eq_zero.mp (by
      calc (δ₁ ^ 2 + δ₂ ^ 2) * b = δ₁ * (δ₂ * a + δ₁ * b) - δ₂ * (δ₁ * a - δ₂ * b) := by ring
        _ = 0 := by rw [hlin1, hlin2]; ring)).resolve_left hδpos.ne'
    exact eq_of_frozen_eta_eq h0 h1 h2 (by
      ext i; fin_cases i <;> dsimp <;> first | exact hη0 | linarith)
  · have hsep := sep_of_mem_joinFiveSet hpq hτ' ht hz
    rw [abs_det_cmCross_zero]
    have hsq_le : (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ r ≤
        ((splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1) ^ 2 +
          ((splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2) ^ 2 := by
      rcases le_total k ℓ with hkl | hlk
      · dsimp [r]
        rw [min_eq_left hkl, ← sq, ← sq_abs ((splitFive z).1 1 - insertCoord 0 t (splitFive z).2 1)]
        exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) hsep.2.1 2) (sq_nonneg _)
      · dsimp [r]
        rw [min_eq_right hlk, ← sq,
          ← sq_abs ((splitFive z).1 2 - insertCoord 0 t (splitFive z).2 2)]
        exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hsep.2.2 2)
    linarith

private lemma bilinearCM_cross_le (j k ℓ : ℕ)
    (p q : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) (hpq : WhitneyPair3D j k ℓ p q)
    (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfsupp : Function.support f ⊆ dyadicBox j k ℓ p.1 p.2.1 p.2.2)
    (hgsupp : Function.support g ⊆ dyadicBox j k ℓ q.1 q.2.1 q.2.2) :
    eLpNorm (fun x ↦
        quadExtensionOp cmCrossMatA cmCrossMatB unitCube f x *
          quadExtensionOp cmCrossMatA cmCrossMatB unitCube g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 *
          (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  by_cases hmin : j ≤ k ∧ j ≤ ℓ
  · exact bilinearCM_cross_freeze_two hmin.1 hmin.2 p q hpq f g hf hg hfsupp hgsupp
  · exact bilinearCM_cross_freeze_zero (by omega) p q hpq f g hf hg hfsupp hgsupp

/-- Bilinear `L²` restriction estimate for the cross `(CM)` normal form
`(cmCrossMatA, cmCrossMatB)` on separated 3D dyadic boxes in `[0, 1]³`, with a universal
constant independent of the dyadic scales, the boxes, and the functions. -/
theorem bilinearCM_cross :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
        WhitneyPair3D j k ℓ m n →
        ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
          MemLp f 2 volume → MemLp g 2 volume →
          Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
          Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
          eLpNorm (fun x ↦
              quadExtensionOp cmCrossMatA cmCrossMatB unitCube f x *
                quadExtensionOp cmCrossMatA cmCrossMatB unitCube g x) 2 volume ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
              eLpNorm f 2 volume * eLpNorm g 2 volume :=
  ⟨(2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2, by positivity,
    fun j k ℓ m n hmn f g hf hg hfsupp hgsupp ↦
      bilinearCM_cross_le j k ℓ m n hmn f g hf hg hfsupp hgsupp⟩

end CrossCase

section MainTheorem

/-- Unified bilinear `L²` restriction estimate across all five `(CM)` normal forms on separated 3D
dyadic boxes in `[0, 1]³` with one universal constant. -/
theorem bilinearCM :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ),
        ((∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ),
            A = cmDiagMatA s₁ ∧ B = cmDiagMatB s₂) ∨
          (A = cmCrossMatA ∧ B = cmCrossMatB)) →
        ∀ (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)),
          WhitneyPair3D j k ℓ m n →
          ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ},
            MemLp f 2 volume → MemLp g 2 volume →
            Function.support f ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2 →
            Function.support g ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2 →
            eLpNorm (fun x ↦
                quadExtensionOp A B unitCube f x * quadExtensionOp A B unitCube g x) 2 volume ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ (((j + k + ℓ : ℕ) : ℝ) / 6)) *
                eLpNorm f 2 volume * eLpNorm g 2 volume := by
  refine ⟨(2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2, by positivity, ?_⟩
  rintro A B (⟨s₁, hs₁, s₂, hs₂, rfl, rfl⟩ | ⟨rfl, rfl⟩) j k ℓ m n hmn f g hf hg hfsupp hgsupp
  · refine (bilinearCM_diag_le hs₁ hs₂ j k ℓ m n hmn f g hf hg hfsupp hgsupp).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hinv : (2 : ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
    have hC : (2 * Real.pi) ^ (5 / 2 : ℝ) / 2 ≤ (2 * Real.pi) ^ (5 / 2 : ℝ) / Real.sqrt 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  · exact bilinearCM_cross_le j k ℓ m n hmn f g hf hg hfsupp hgsupp

end MainTheorem

end

end Papers.arxiv_2607_16113

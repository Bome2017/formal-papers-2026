module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11369.Defs
public import Papers.arxiv_2610_11369.EnergyVanishing
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2610_11369.CutoffPhi
import Papers.arxiv_2610_11369.LevelSetVanishing
import TauCeti.Analysis.Calculus.Gradient

/-!
# Affine Rigidity, the Liouville Property, and Giaquinta's Example

This module establishes affine rigidity under critical asymptotic growth, the Liouville theorem for
bounded entire solutions in low dimensions, the specialization to Giaquinta's functional, and the
comparison with the nondegenerate ellipticity setting, together with non-vacuity checks.

## Main declarations

* `Papers.«arxiv-2610.11369».isAffine_of_criticalGrowth`: affine rigidity of entire solutions under
  asymptotic growth `|u(x)| = O(|x|^β)` with `β = (p_min + 2 - n) / p_min`.
* `Papers.«arxiv-2610.11369».criticalGrowthExp_dim_two` and
  `Papers.«arxiv-2610.11369».isAffine_of_dim_two_linearGrowth`: the 2D linear-growth affine
  rigidity corollary.
* `Papers.«arxiv-2610.11369».liouville_of_le_two_add_pMin` and
  `Papers.«arxiv-2610.11369».liouville_of_le_two_add_pMin_abs`: the Liouville property for bounded
  entire solutions when `n ≤ 2 + p_min`.
* `Papers.«arxiv-2610.11369».giaquintaComponent_isAnisotropicElliptic`,
  `Papers.«arxiv-2610.11369».giaquintaExponent_pMin`,
  `Papers.«arxiv-2610.11369».giaquinta_threshold_iff`, and
  `Papers.«arxiv-2610.11369».giaquinta_liouville_of_le_four`: Giaquinta's example with exponents
  `(2, ..., 2, 4)` satisfies the Liouville property for `2 ≤ n ≤ 4`.
* `Papers.«arxiv-2610.11369».not_isAnisotropicElliptic1D_of_isNondegenerateElliptic1D` and
  `Papers.«arxiv-2610.11369».nondegenerateCriticalExp_eq`: comparison with the nondegenerate
  setting and critical exponent `(1 / 2) * (4 - n)`.
* `Papers.«arxiv-2610.11369».nonvacuity_remark13_giaquinta2`,
  `Papers.«arxiv-2610.11369».nonvacuity_thm11_giaquinta4`, and
  `Papers.«arxiv-2610.11369».nonvacuity_nondegenerateElliptic1D`: joint non-vacuity checks.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:65-75`): Theorem 1.1 (`liouville_of_le_two_add_pMin`,
  `liouville_of_le_two_add_pMin_abs`).
* `arXiv:2610.11369` (`Giaquinta.tex:50-51, 77-81`): Remark 1.2
  (`giaquintaComponent_isAnisotropicElliptic`, `giaquintaExponent_pMin`, `giaquinta_threshold_iff`,
  `giaquinta_liouville_of_le_four`).
* `arXiv:2610.11369` (`Giaquinta.tex:83-100, 153-282`): Remark 1.3 and Section 2 dimension
  reduction (`isAffine_of_criticalGrowth`, `criticalGrowthExp_dim_two`,
  `isAffine_of_dim_two_linearGrowth`).
* `arXiv:2610.11369` (`Giaquinta.tex:102-108`): Remark 1.4
  (`not_isAnisotropicElliptic1D_of_isNondegenerateElliptic1D`, `nondegenerateCriticalExp_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

section DimensionReductionAndRemark13

private def embedInit (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ y i) (0 : ℝ))

private def projInit (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ x i.castSucc)

private lemma embedInit_castSucc (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    embedInit m y i.castSucc = y i := by
  simp [embedInit]

private lemma embedInit_last (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    embedInit m y (Fin.last m) = 0 := by
  simp [embedInit]

private lemma projInit_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    projInit m x i = x i.castSucc := rfl

private lemma embedInit_projInit_add_last (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    embedInit m (projInit m x) + x (Fin.last m) • EuclideanSpace.single (Fin.last m) 1 = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [embedInit_last, EuclideanSpace.single]
  · simp [embedInit_castSucc, projInit_apply, EuclideanSpace.single, Fin.castSucc_ne_last i]

private lemma norm_embedInit (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖embedInit m y‖ = ‖y‖ := by
  have hsq : ‖embedInit m y‖ ^ 2 = ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_castSucc]
    simp [embedInit_castSucc, embedInit_last]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def embedInitCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ({ toFun := embedInit m
     map_add' := fun y₁ y₂ ↦ by
       ext j
       refine Fin.lastCases ?_ (fun i ↦ ?_) j
       · simp [embedInit_last]
       · simp [embedInit_castSucc]
     map_smul' := fun c y ↦ by
       ext j
       refine Fin.lastCases ?_ (fun i ↦ ?_) j
       · simp [embedInit_last]
       · simp [embedInit_castSucc] } :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))).toContinuousLinearMap

private lemma embedInit_single (m : ℕ) (i : Fin m) :
    embedInit m (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i.castSucc (1 : ℝ) := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [embedInit_last, EuclideanSpace.single, Fin.castSucc_ne_last i]
  · by_cases hk : k = i
    · subst hk
      simp [embedInit_castSucc, EuclideanSpace.single]
    · have hk' : k.castSucc ≠ i.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
      simp [embedInit_castSucc, EuclideanSpace.single, hk, hk']

private lemma partialDeriv_comp_embedInit {m : ℕ} {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hw : DifferentiableAt ℝ w (embedInit m y)) (i : Fin m) :
    partialDeriv m i (fun z ↦ w (embedInit m z)) y =
      partialDeriv (m + 1) i.castSucc w (embedInit m y) := by
  rw [partialDeriv_def, partialDeriv_def]
  have hd : HasFDerivAt (fun z ↦ w (embedInit m z))
      ((fderiv ℝ w (embedInit m y)).comp (embedInitCLM m)) y :=
    (hw.hasFDerivAt).comp y (embedInitCLM m).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ w (embedInit m y) (embedInit m (EuclideanSpace.single i 1)) = _
  rw [embedInit_single]

private lemma partialDeriv_last_const_of_energy_zero {n : ℕ} (hn2 : 2 ≤ n)
    {p lam Lam : Fin n → ℝ} (hp_mono : Monotone p)
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n (by omega) p)) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      partialDeriv n ⟨n - 1, by omega⟩ u x = c := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (p lastIdx / p ⟨0, by omega⟩)
  have hp0_pos : 0 < p ⟨0, by omega⟩ := by
    have h2 : 2 ≤ p ⟨0, by omega⟩ := ((isAnisotropicElliptic1D_iff _ _ _ _).mp
      ((isAnisotropicElliptic_iff n p lam Lam f).mp hf _)).2.1
    linarith
  have hm_bound : p lastIdx ≤ ((M : ℝ) + 1) * p ⟨0, by omega⟩ := by
    have h1 : p lastIdx ≤ (M : ℝ) * p ⟨0, by omega⟩ := (div_le_iff₀ hp0_pos).mp hM
    nlinarith
  let Φ := cutoffPowPhi M
  have hΦ : IsCutoffPowPhi M Φ := isCutoffPowPhi_cutoffPowPhi M
  have henergy : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
        (partialDeriv n i (partialDeriv n lastIdx u) x) ^ 2) *
        Φ (partialDeriv n lastIdx u x) = 0 :=
    weightedHessianEnergy_eq_zero_of_monotone hn2 hp_mono hf hu hgrowth hm_bound hΦ
  have hgrad0 := partialDeriv_last_gradient_eq_zero_of_energy_zero (by omega : 1 ≤ n) hf
    ((isEntireSeparableSolution_iff n f u).mp hu).1 hΦ henergy
  have hfderiv0 : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ (partialDeriv n lastIdx u) x = 0 :=
    fun x ↦ TauCeti.gradient_eq_zero_iff.mp (hgrad0 x)
  have hdiff : Differentiable ℝ (partialDeriv n lastIdx u) :=
    fun x ↦ differentiableAt_partialDeriv n lastIdx
      ((isEntireSeparableSolution_iff n f u).mp hu).1
  refine ⟨partialDeriv n lastIdx u 0, fun x ↦ is_const_of_fderiv_eq_zero hdiff hfderiv0 x 0⟩

private lemma isAffine_of_criticalGrowth_of_monotone :
    ∀ {n : ℕ} (hn : 1 ≤ n) {p lam Lam : Fin n → ℝ},
      Monotone p →
      ∀ {f : Fin n → ℝ → ℝ},
      IsAnisotropicElliptic n p lam Lam f →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
      IsEntireSeparableSolution n f u →
      HasGrowthAtInfty n u (criticalGrowthExp n hn p) →
      IsAffineOnEuclidean n u
  | 0, hn, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _, _, hf, _, hu, _ => isAffine_of_dim_one hf hu
  | m + 2, _, p, lam, Lam, hp_mono, f, hf, u, hu, hgrowth => by
    let n := m + 2
    have hn2 : 2 ≤ n := by omega
    obtain ⟨c_last, hc_last⟩ :=
      partialDeriv_last_const_of_energy_zero hn2 hp_mono hf hu hgrowth
    have hlast_eq : (⟨n - 1, by omega⟩ : Fin n) = Fin.last (m + 1) := by
      ext; simp [n]
    have hc_last' : ∀ x : EuclideanSpace ℝ (Fin (m + 2)),
        partialDeriv (m + 2) (Fin.last (m + 1)) u x = c_last := by
      intro x
      rw [← hlast_eq]
      exact hc_last x
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ u (embedInit (m + 1) y)
    have hu_cd2 : ContDiff ℝ 2 u := ((isEntireSeparableSolution_iff _ f u).mp hu).1
    have hv_cd2 : ContDiff ℝ 2 v := hu_cd2.comp (embedInitCLM (m + 1)).contDiff
    have hfi : ∀ j : Fin (m + 2), IsAnisotropicElliptic1D (p j) (lam j) (Lam j) (f j) :=
      (isAnisotropicElliptic_iff _ p lam Lam f).mp hf
    have hp'_mono : Monotone (p ∘ Fin.castSucc) :=
      fun _ _ hij ↦ hp_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hf' : IsAnisotropicElliptic (m + 1) (p ∘ Fin.castSucc) (lam ∘ Fin.castSucc)
        (Lam ∘ Fin.castSucc) (f ∘ Fin.castSucc) := by
      rw [isAnisotropicElliptic_iff]
      exact fun i ↦ hfi i.castSucc
    have hv_sol : IsEntireSeparableSolution (m + 1) (f ∘ Fin.castSucc) v := by
      rw [isEntireSeparableSolution_iff]
      refine ⟨hv_cd2, fun y ↦ ?_⟩
      have hsol_pt := ((isEntireSeparableSolution_iff _ f u).mp hu).2 (embedInit (m + 1) y)
      rw [Fin.sum_univ_castSucc] at hsol_pt
      have hlast_term : partialDeriv (m + 2) (Fin.last (m + 1))
          (fun x ↦ deriv (f (Fin.last (m + 1)))
            (partialDeriv (m + 2) (Fin.last (m + 1)) u x)) (embedInit (m + 1) y) = 0 := by
        have hconst_fn : (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦
            deriv (f (Fin.last (m + 1))) (partialDeriv (m + 2) (Fin.last (m + 1)) u x)) =
            fun _ ↦ deriv (f (Fin.last (m + 1))) c_last := by
          ext x
          rw [hc_last' x]
        rw [partialDeriv_def, hconst_fn,
          (hasFDerivAt_const (deriv (f (Fin.last (m + 1))) c_last) _).fderiv]
        simp
      have hinit_term : ∀ i : Fin (m + 1),
          partialDeriv (m + 1) i
            (fun z ↦ deriv ((f ∘ Fin.castSucc) i) (partialDeriv (m + 1) i v z)) y =
          partialDeriv (m + 2) i.castSucc
            (fun x ↦ deriv (f i.castSucc) (partialDeriv (m + 2) i.castSucc u x))
            (embedInit (m + 1) y) := by
        intro i
        have hw_cd1 : ContDiff ℝ 1 (fun x ↦
            deriv (f i.castSucc) (partialDeriv (m + 2) i.castSucc u x)) := by
          have hf_cd2 : ContDiff ℝ 2 (f i.castSucc) :=
            ((isAnisotropicElliptic1D_iff _ _ _ _).mp (hfi i.castSucc)).1
          exact ((contDiff_succ_iff_deriv (n := 1)).mp hf_cd2).2.2.comp
            (contDiff_partialDeriv (m + 2) i.castSucc (m := 1) hu_cd2)
        have hinner : (fun z ↦ deriv ((f ∘ Fin.castSucc) i) (partialDeriv (m + 1) i v z)) =
            fun z ↦ (fun x ↦ deriv (f i.castSucc) (partialDeriv (m + 2) i.castSucc u x))
              (embedInit (m + 1) z) := by
          ext z
          simp only [Function.comp_apply]
          rw [partialDeriv_comp_embedInit (hu_cd2.differentiable two_ne_zero _) i]
        rw [hinner]
        exact partialDeriv_comp_embedInit ((hw_cd1.differentiable one_ne_zero) _) i
      simp_rw [hinit_term]
      linarith
    have hpmin_eq : pMin (m + 1) (by omega) (p ∘ Fin.castSucc) = pMin (m + 2) (by omega) p := by
      have hp0_small : pMin (m + 2) (by omega) p = p ⟨0, by omega⟩ := by
        apply le_antisymm (pMin_le (m + 2) (by omega) p ⟨0, by omega⟩)
        rw [le_pMin_iff]
        intro j
        exact hp_mono (by simp)
      have hp0_small' : pMin (m + 1) (by omega) (p ∘ Fin.castSucc) = p ⟨0, by omega⟩ := by
        apply le_antisymm
          (pMin_le (m + 1) (by omega) (p ∘ Fin.castSucc) ⟨0, by omega⟩)
        rw [le_pMin_iff]
        intro j
        exact hp'_mono (by simp)
      rw [hp0_small, hp0_small']
    have hv_growth : HasGrowthAtInfty (m + 1) v
        (criticalGrowthExp (m + 1) (by omega) (p ∘ Fin.castSucc)) := by
      rw [hasGrowthAtInfty_iff, hasGrowthBound_cocompact_iff] at hgrowth ⊢
      obtain ⟨R, hR, C, hC, hbd⟩ := hgrowth
      refine ⟨max R 1, by positivity, C, hC, fun y hy ↦ ?_⟩
      have hR_le : R ≤ ‖embedInit (m + 1) y‖ := by
        rw [norm_embedInit]
        exact (le_max_left R 1).trans hy
      have hy_ge1 : 1 ≤ ‖y‖ := (le_max_right R 1).trans hy
      have hβ_le : criticalGrowthExp (m + 2) (by omega) p ≤
          criticalGrowthExp (m + 1) (by omega) (p ∘ Fin.castSucc) := by
        rw [criticalGrowthExp_def, criticalGrowthExp_def, hpmin_eq]
        have hpmin_pos : 0 < pMin (m + 2) (by omega) p := by
          have h2 : 2 ≤ pMin (m + 2) (by omega) p :=
            (le_pMin_iff _ _ _ 2).mpr fun j ↦
              ((isAnisotropicElliptic1D_iff _ _ _ _).mp (hfi j)).2.1
          linarith
        refine div_le_div_of_nonneg_right ?_ hpmin_pos.le
        push_cast
        linarith
      calc |v y| = |u (embedInit (m + 1) y)| := rfl
        _ ≤ C * ‖embedInit (m + 1) y‖ ^ criticalGrowthExp (m + 2) (by omega) p :=
            hbd (embedInit (m + 1) y) hR_le
        _ = C * ‖y‖ ^ criticalGrowthExp (m + 2) (by omega) p := by rw [norm_embedInit]
        _ ≤ C * ‖y‖ ^ criticalGrowthExp (m + 1) (by omega) (p ∘ Fin.castSucc) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy_ge1 hβ_le) hC
    obtain ⟨c₀, c, hc⟩ :=
      (isAffineOnEuclidean_iff _ _).mp (isAffine_of_criticalGrowth_of_monotone
        (by omega : 1 ≤ m + 1) hp'_mono hf' hv_sol hv_growth)
    have hslice : ∀ x : EuclideanSpace ℝ (Fin (m + 2)),
        u x = v (projInit (m + 1) x) + c_last * x (Fin.last (m + 1)) := by
      intro x
      let x₀ : EuclideanSpace ℝ (Fin (m + 2)) := embedInit (m + 1) (projInit (m + 1) x)
      let eLast : EuclideanSpace ℝ (Fin (m + 2)) := EuclideanSpace.single (Fin.last (m + 1)) 1
      let γ : ℝ → ℝ := fun t ↦ u (x₀ + t • eLast)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ γ s - c_last * s) 0 t := by
        intro t
        have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • eLast) eLast t := by
          simpa using ((hasDerivAt_id t).smul_const eLast).const_add x₀
        have hu_d :=
          ((hu_cd2.differentiable two_ne_zero (x₀ + t • eLast)).hasFDerivAt).comp_hasDerivAt
            t hline
        have hder_eq : fderiv ℝ u (x₀ + t • eLast) eLast = c_last := by
          rw [← partialDeriv_def]
          exact hc_last' (x₀ + t • eLast)
        rw [hder_eq] at hu_d
        have hlin : HasDerivAt (fun s : ℝ ↦ c_last * s) c_last t := by
          simpa using (hasDerivAt_id t).const_mul c_last
        have hu_d' : HasDerivAt γ c_last t := hu_d
        have hsub : HasDerivAt (fun s ↦ γ s - c_last * s) (c_last - c_last) t :=
          hu_d'.sub hlin
        rwa [sub_self] at hsub
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hγ_deriv s).differentiableAt)
        (fun s ↦ (hγ_deriv s).deriv) (x (Fin.last (m + 1))) 0
      have hx_eq : x₀ + x (Fin.last (m + 1)) • eLast = x :=
        embedInit_projInit_add_last (m + 1) x
      have h0 : γ 0 = v (projInit (m + 1) x) := by simp [γ, x₀, v]
      have h1 : γ (x (Fin.last (m + 1))) = u x := by simp [γ, hx_eq]
      linarith [hconst]
    rw [isAffineOnEuclidean_iff]
    refine ⟨c₀, Fin.snoc c c_last, fun x ↦ ?_⟩
    rw [hslice x, hc (projInit (m + 1) x)]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, projInit_apply]
    ring

/-- Affine rigidity under critical growth: every entire `C²` solution `u` of the
separated-variable divergence equation under anisotropic ellipticity and asymptotic growth
`limsup_{|x| → ∞} |u(x)| / |x|^β < ∞` with `β = (p_min + 2 - n) / p_min` is an affine function on
`ℝⁿ`. -/
theorem isAffine_of_criticalGrowth {n : ℕ} (hn : 1 ≤ n) {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n hn p)) :
    IsAffineOnEuclidean n u := by
  obtain ⟨σ, hp_mono⟩ := exists_perm_monotone p
  have hf_perm := isAnisotropicElliptic_comp_perm hf σ
  have hu_perm : IsEntireSeparableSolution n (f ∘ σ) (fun x ↦ u (permutePoint n σ.symm x)) := by
    simpa [Function.comp_def] using isEntireSeparableSolution_permute hu σ.symm
  have hgrowth_perm : HasGrowthAtInfty n (fun x ↦ u (permutePoint n σ.symm x))
      (criticalGrowthExp n hn (p ∘ σ)) := by
    rw [criticalGrowthExp_def, pMin_comp_perm hn p σ, ← criticalGrowthExp_def]
    exact hasGrowthAtInfty_permute hgrowth σ.symm
  have haff_perm : IsAffineOnEuclidean n (fun x ↦ u (permutePoint n σ.symm x)) :=
    isAffine_of_criticalGrowth_of_monotone hn hp_mono hf_perm hu_perm hgrowth_perm
  have haff := isAffineOnEuclidean_permute haff_perm σ
  simpa [permutePoint_symm_permutePoint] using haff

/-- In dimension `n = 2`, the critical growth exponent equals `β = 1`. -/
theorem criticalGrowthExp_dim_two {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, 2 ≤ p i) :
    criticalGrowthExp 2 (by norm_num) p = 1 := by
  rw [criticalGrowthExp_def]
  have hpmin : 2 ≤ pMin 2 (by norm_num) p := (le_pMin_iff 2 (by norm_num) p 2).mpr hp
  have hpmin_ne : pMin 2 (by norm_num) p ≠ 0 := by linarith
  push_cast
  have hadd : pMin 2 (by norm_num) p + 2 - 2 = pMin 2 (by norm_num) p := by ring
  rw [hadd, div_self hpmin_ne]

/-- In dimension `n = 2`, every entire `C²` solution of the separated-variable divergence equation
under anisotropic ellipticity with at most linear growth `limsup_{|x| → ∞} |u(x)| / |x| < ∞` is
affine. -/
theorem isAffine_of_dim_two_linearGrowth {p lam Lam : Fin 2 → ℝ} {f : Fin 2 → ℝ → ℝ}
    (hf : IsAnisotropicElliptic 2 p lam Lam f)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsEntireSeparableSolution 2 f u)
    (hgrowth : HasGrowthAtInfty 2 u 1) :
    IsAffineOnEuclidean 2 u := by
  have hp : ∀ i : Fin 2, 2 ≤ p i := fun i ↦
    ((isAnisotropicElliptic1D_iff _ _ _ _).mp
      ((isAnisotropicElliptic_iff 2 p lam Lam f).mp hf i)).2.1
  rw [← criticalGrowthExp_dim_two hp] at hgrowth
  exact isAffine_of_criticalGrowth (by norm_num) hf hu hgrowth

end DimensionReductionAndRemark13

section Theorem11

/-- Liouville property (uniform-bound form): under anisotropic ellipticity and the dimensional
threshold `n ≤ 2 + p_min`, any entire solution `u` with `∀ x, |u(x)| ≤ M` is constant. -/
theorem liouville_of_le_two_add_pMin_abs {n : ℕ} (hn : 1 ≤ n)
    {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hdim : (n : ℝ) ≤ 2 + pMin n hn p)
    (hbd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u x| ≤ M) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c := by
  obtain ⟨M, hM⟩ := hbd
  have hp : ∀ i : Fin n, 2 ≤ p i := fun i ↦
    ((isAnisotropicElliptic1D_iff _ _ _ _).mp
      ((isAnisotropicElliptic_iff n p lam Lam f).mp hf i)).2.1
  have hβ_nn : 0 ≤ criticalGrowthExp n hn p := criticalGrowthExp_nonneg_of_le n hn hp hdim
  have hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n hn p) := by
    rw [hasGrowthAtInfty_iff, hasGrowthBound_cocompact_iff]
    refine ⟨1, zero_lt_one, max M 0, le_max_right M 0, fun x hx ↦ ?_⟩
    have hpow : 1 ≤ ‖x‖ ^ criticalGrowthExp n hn p := Real.one_le_rpow hx hβ_nn
    calc |u x| ≤ M := hM x
      _ ≤ max M 0 := le_max_left M 0
      _ = (max M 0) * 1 := (mul_one _).symm
      _ ≤ (max M 0) * ‖x‖ ^ criticalGrowthExp n hn p :=
          mul_le_mul_of_nonneg_left hpow (le_max_right M 0)
  obtain ⟨c₀, c, hc⟩ :=
    (isAffineOnEuclidean_iff n u).mp (isAffine_of_criticalGrowth hn hf hu hgrowth)
  have hc_zero : ∀ i : Fin n, c i = 0 := by
    intro i
    by_contra hci
    let t : ℝ := (|M| + |c₀| + 1) / c i
    let x : EuclideanSpace ℝ (Fin n) := t • EuclideanSpace.single i 1
    have hux : u x = c i * t + c₀ := by
      rw [hc x]
      have hterm : ∀ j : Fin n, c j * x j = if j = i then c i * t else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [x, EuclideanSpace.single]
        · simp [x, EuclideanSpace.single, hj]
      simp [hterm]
    have hct : c i * t = |M| + |c₀| + 1 := by
      dsimp [t]
      field_simp
    have hlow : |M| + 1 ≤ |u x| := by
      rw [hux, hct]
      have htri : |M| + |c₀| + 1 - |c₀| ≤ |(|M| + |c₀| + 1) + c₀| := by
        have h1 := abs_add_le (|M| + |c₀| + 1 + c₀) (-c₀)
        have h2 : |M| + |c₀| + 1 + c₀ + (-c₀) = |M| + |c₀| + 1 := by ring
        rw [h2, abs_neg, abs_of_nonneg (by positivity)] at h1
        linarith
      linarith
    linarith [hM x, le_abs_self M]
  refine ⟨c₀, fun x ↦ ?_⟩
  rw [hc x]
  simp [hc_zero]

/-- Liouville property: under anisotropic ellipticity and `n ≤ 2 + p_min`, every bounded entire
`C²` solution of the separated-variable divergence equation is constant. -/
theorem liouville_of_le_two_add_pMin {n : ℕ} (hn : 1 ≤ n)
    {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hdim : (n : ℝ) ≤ 2 + pMin n hn p)
    (hb : Bornology.IsBounded (Set.range u)) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
  refine liouville_of_le_two_add_pMin_abs hn hf hu hdim ⟨M, fun x ↦ ?_⟩
  have hx := hM (Set.mem_range_self x)
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx

end Theorem11

section Remark12And14

/-- The component densities `t²` (`i < n`) and `(1 / 2) t⁴` (`i = n`) of Giaquinta's functional
satisfy anisotropic ellipticity with exponents `(2, ..., 2, 4)` and constants `(2, ..., 2, 6)`. -/
theorem giaquintaComponent_isAnisotropicElliptic (n : ℕ) :
    IsAnisotropicElliptic n (giaquintaExponent n)
      (fun i ↦ if i.val + 1 < n then 2 else 6)
      (fun i ↦ if i.val + 1 < n then 2 else 6)
      (giaquintaComponent n) := by
  rw [isAnisotropicElliptic_iff]
  intro i
  rw [isAnisotropicElliptic1D_iff]
  by_cases h : i.val + 1 < n
  · have hfn : giaquintaComponent n i = fun t : ℝ ↦ t ^ 2 := by
      ext t; simp [giaquintaComponent_def, h]
    have hderiv1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
      ext t; simp
    have hderiv2 : ∀ t : ℝ, deriv (deriv (fun t : ℝ ↦ t ^ 2)) t = 2 := by
      intro t
      rw [hderiv1]
      simp
    rw [hfn]
    refine ⟨contDiff_id.pow 2, ?_, ?_, ?_, ?_, fun t ↦ ?_⟩
    · simp [giaquintaExponent_def, h]
    · simp [h]
    · simp [h]
    · rw [hderiv1]; norm_num
    · simp only [giaquintaExponent_def, h, ↓reduceIte, sub_self, Real.rpow_zero, mul_one,
        hderiv2 t, le_refl, and_self]
  · have hfn : giaquintaComponent n i = fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4 := by
      ext t; simp [giaquintaComponent_def, h]
    have hderiv1 : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4) = fun t ↦ 2 * t ^ 3 := by
      ext t
      have hd := (hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ)
      convert hd.deriv using 1
      ring
    have hderiv2 : ∀ t : ℝ,
        deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4)) t = 6 * t ^ 2 := by
      intro t
      rw [hderiv1]
      have hd := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
      convert hd.deriv using 1
      ring
    rw [hfn]
    refine ⟨contDiff_const.mul (contDiff_id.pow 4), ?_, ?_, ?_, ?_, fun t ↦ ?_⟩
    · simp [giaquintaExponent_def, h]; norm_num
    · simp [h]
    · simp [h]
    · rw [hderiv1]; norm_num
    · simp only [giaquintaExponent_def, h, ↓reduceIte, hderiv2 t]
      have hexp : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_two, sq_abs]
      exact ⟨le_rfl, le_rfl⟩

/-- For `n ≥ 2`, the minimum exponent of Giaquinta's example is `2`. -/
theorem giaquintaExponent_pMin {n : ℕ} (hn : 2 ≤ n) :
    pMin n (by omega) (giaquintaExponent n) = 2 := by
  apply le_antisymm
  · have h0 : giaquintaExponent n ⟨0, by omega⟩ = 2 := by
      simp [giaquintaExponent_def, show (0 : ℕ) + 1 < n by omega]
    rw [← h0]
    exact pMin_le n (by omega) (giaquintaExponent n) ⟨0, by omega⟩
  · rw [le_pMin_iff]
    intro i
    rw [giaquintaExponent_def]
    split_ifs <;> norm_num

/-- For `n ≥ 2`, the low-dimensional condition `n ≤ 2 + p_min` for Giaquinta's exponents is
equivalent to `n ≤ 4`. -/
theorem giaquinta_threshold_iff {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ≤ 2 + pMin n (by omega) (giaquintaExponent n) ↔ n ≤ 4 := by
  rw [giaquintaExponent_pMin hn]
  norm_cast

/-- For `2 ≤ n ≤ 4`, every bounded entire `C²` solution of Giaquinta's equation is constant. -/
theorem giaquinta_liouville_of_le_four {n : ℕ} (hn : 2 ≤ n) (hn4 : n ≤ 4)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireSeparableSolution n (giaquintaComponent n) u)
    (hb : Bornology.IsBounded (Set.range u)) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c :=
  liouville_of_le_two_add_pMin (by omega) (giaquintaComponent_isAnisotropicElliptic n) hu
    ((giaquinta_threshold_iff hn).mpr hn4) hb

/-- When `p > 2`, nondegenerate ellipticity
`λ (1 + t²)^{(p-2)/2} ≤ g''(t) ≤ Λ (1 + t²)^{(p-2)/2}` is incompatible with degenerate
anisotropic ellipticity `λ' |t|^{p'-2} ≤ g''(t) ≤ Λ' |t|^{p'-2}` for any exponent `p'`. -/
theorem not_isAnisotropicElliptic1D_of_isNondegenerateElliptic1D
    {p lam Lam p' lam' Lam' : ℝ} {g : ℝ → ℝ} (hp : 2 < p)
    (hg : IsNondegenerateElliptic1D p lam Lam g) :
    ¬ IsAnisotropicElliptic1D p' lam' Lam' g := by
  intro hg'
  obtain ⟨_, _, hlam_pos, _, _, hbd⟩ := (isNondegenerateElliptic1D_iff p lam Lam g).mp hg
  obtain ⟨_, hp', hlam'_pos, hlam'_Lam', _, hbd'⟩ :=
    (isAnisotropicElliptic1D_iff p' lam' Lam' g).mp hg'
  have hLam'_pos : 0 < Lam' := lt_of_lt_of_le hlam'_pos hlam'_Lam'
  rcases eq_or_lt_of_le hp' with rfl | hp'_gt
  · have hp2_pos : 0 < p - 2 := by linarith
    set t : ℝ := ((Lam' + 1) / lam) ^ (1 / (p - 2))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos (by linarith) hlam_pos) _
    have ht_pow : t ^ (p - 2) = (Lam' + 1) / lam := by
      dsimp [t]
      rw [← Real.rpow_mul (div_pos (by linarith) hlam_pos).le, one_div_mul_cancel hp2_pos.ne',
        Real.rpow_one]
    have hlow_t : lam * (1 + t ^ 2) ^ ((p - 2) / 2) ≤ deriv (deriv g) t := (hbd t).1
    have hup_t : deriv (deriv g) t ≤ Lam' * |t| ^ ((2 : ℝ) - 2) := (hbd' t).2
    simp only [sub_self, Real.rpow_zero, mul_one] at hup_t
    have hsq_le : t ^ 2 ≤ 1 + t ^ 2 := le_add_of_nonneg_left zero_le_one
    have hpow_le : t ^ (p - 2) ≤ (1 + t ^ 2) ^ ((p - 2) / 2) := by
      have h1 : (t ^ 2) ^ ((p - 2) / 2) ≤ (1 + t ^ 2) ^ ((p - 2) / 2) :=
        Real.rpow_le_rpow (sq_nonneg t) hsq_le (by positivity)
      have h2 : (t ^ 2) ^ ((p - 2) / 2) = t ^ (p - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        congr 1
        norm_num
        ring
      rwa [h2] at h1
    have hlam_mul : Lam' + 1 ≤ lam * (1 + t ^ 2) ^ ((p - 2) / 2) := by
      calc Lam' + 1 = lam * ((Lam' + 1) / lam) := by field_simp
        _ = lam * t ^ (p - 2) := by rw [ht_pow]
        _ ≤ lam * (1 + t ^ 2) ^ ((p - 2) / 2) := mul_le_mul_of_nonneg_left hpow_le hlam_pos.le
    linarith
  · have hlow0 : lam * (1 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2) ≤ deriv (deriv g) 0 := (hbd 0).1
    have hup0 : deriv (deriv g) 0 ≤ Lam' * |(0 : ℝ)| ^ (p' - 2) := (hbd' 0).2
    have h1 : lam ≤ lam * (1 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2) := by norm_num
    have h0 : |(0 : ℝ)| ^ (p' - 2) = 0 := by
      rw [abs_zero, Real.zero_rpow (by linarith)]
    rw [h0, mul_zero] at hup0
    linarith

/-- In the nondegenerate setting, the critical exponent `(1 / 2) * (4 - n)` coincides with
`criticalGrowthExp n hn (fun _ ↦ 2)` and is nonnegative if and only if `n ≤ 4`. -/
theorem nondegenerateCriticalExp_eq (n : ℕ) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (4 - (n : ℝ)) = criticalGrowthExp n hn (fun _ ↦ 2) ∧
      (0 ≤ (1 / 2 : ℝ) * (4 - (n : ℝ)) ↔ n ≤ 4) := by
  have hpmin : pMin n hn (fun _ : Fin n ↦ (2 : ℝ)) = 2 :=
    le_antisymm (pMin_le n hn (fun _ ↦ 2) ⟨0, hn⟩)
      ((le_pMin_iff n hn (fun _ ↦ 2) 2).mpr fun _ ↦ le_rfl)
  constructor
  · rw [criticalGrowthExp_def, hpmin]
    ring
  · constructor
    · intro h
      have hreal : (n : ℝ) ≤ 4 := by linarith
      exact_mod_cast hreal
    · intro h
      have hreal : (n : ℝ) ≤ 4 := by exact_mod_cast h
      linarith

end Remark12And14

section NonVacuity

private lemma partialDeriv_const_eq_zero {n : ℕ} (i : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i (fun _ ↦ c) x = 0 := by
  rw [partialDeriv_def, (hasFDerivAt_const c x).fderiv]
  simp

/-- Non-vacuity check in dimension `n = 2`: the non-constant affine function `u(x) = x_0 + x_1` is
an entire solution of Giaquinta's equation with critical linear growth. -/
theorem nonvacuity_remark13_giaquinta2 :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + x 1
    IsAnisotropicElliptic 2 (giaquintaExponent 2)
      (fun i ↦ if i.val + 1 < 2 then 2 else 6)
      (fun i ↦ if i.val + 1 < 2 then 2 else 6) (giaquintaComponent 2) ∧
    IsEntireSeparableSolution 2 (giaquintaComponent 2) u ∧
    HasGrowthAtInfty 2 u (criticalGrowthExp 2 (by norm_num) (giaquintaExponent 2)) ∧
    IsAffineOnEuclidean 2 u ∧
    ¬ (∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), u x = c) := by
  intro u
  have hf := giaquintaComponent_isAnisotropicElliptic 2
  have hu_cd2 : ContDiff ℝ 2 u := by
    change ContDiff ℝ 2 (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    exact ContinuousLinearMap.contDiff _
  have hu_pd : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)), partialDeriv 2 i u y = 1 := by
    intro i y
    rw [partialDeriv_def]
    have hfd : fderiv ℝ u y =
        (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      change fderiv ℝ (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y = _
      exact ContinuousLinearMap.fderiv _
    rw [hfd]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hu_sol : IsEntireSeparableSolution 2 (giaquintaComponent 2) u := by
    rw [isEntireSeparableSolution_iff]
    refine ⟨hu_cd2, fun x ↦ ?_⟩
    have hterm : ∀ i : Fin 2,
        partialDeriv 2 i (fun y ↦ deriv (giaquintaComponent 2 i) (partialDeriv 2 i u y)) x =
          0 := by
      intro i
      have hconst : (fun y ↦ deriv (giaquintaComponent 2 i) (partialDeriv 2 i u y)) =
          fun _ ↦ deriv (giaquintaComponent 2 i) 1 := by
        ext y
        rw [hu_pd i y]
      rw [hconst, partialDeriv_const_eq_zero]
    simp [hterm]
  have hgrowth :
      HasGrowthAtInfty 2 u (criticalGrowthExp 2 (by norm_num) (giaquintaExponent 2)) := by
    have hp2 : ∀ i : Fin 2, 2 ≤ giaquintaExponent 2 i := fun i ↦
      ((isAnisotropicElliptic1D_iff _ _ _ _).mp
        ((isAnisotropicElliptic_iff _ _ _ _ _).mp hf i)).2.1
    rw [criticalGrowthExp_dim_two hp2, hasGrowthAtInfty_iff, hasGrowthBound_cocompact_iff]
    refine ⟨1, zero_lt_one, 2, by norm_num, fun x _ ↦ ?_⟩
    have h0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have h1 : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
    rw [Real.rpow_one]
    calc |u x| = |x 0 + x 1| := rfl
      _ ≤ |x 0| + |x 1| := abs_add_le (x 0) (x 1)
      _ ≤ ‖x‖ + ‖x‖ := add_le_add h0 h1
      _ = 2 * ‖x‖ := by ring
  have haff : IsAffineOnEuclidean 2 u := by
    rw [isAffineOnEuclidean_iff]
    refine ⟨0, fun _ ↦ 1, fun x ↦ ?_⟩
    simp [u, Fin.sum_univ_two]
  have hnot_const : ¬ (∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), u x = c) := by
    rintro ⟨c, hc⟩
    have h0 : u 0 = c := hc 0
    have h1 : u (EuclideanSpace.single 0 1) = c := hc (EuclideanSpace.single 0 1)
    have h0' : u 0 = 0 := by simp [u]
    have h1' : u (EuclideanSpace.single 0 1) = 1 := by simp [u, EuclideanSpace.single]
    linarith
  exact ⟨hf, hu_sol, hgrowth, haff, hnot_const⟩

/-- Non-vacuity check in critical dimension `n = 4`: constant solutions inhabit all hypotheses of
the low-dimensional Liouville theorem on Giaquinta's functional. -/
theorem nonvacuity_thm11_giaquinta4 :
    let u : EuclideanSpace ℝ (Fin 4) → ℝ := fun _ ↦ 1
    IsAnisotropicElliptic 4 (giaquintaExponent 4)
      (fun i ↦ if i.val + 1 < 4 then 2 else 6)
      (fun i ↦ if i.val + 1 < 4 then 2 else 6) (giaquintaComponent 4) ∧
    IsEntireSeparableSolution 4 (giaquintaComponent 4) u ∧
    (4 : ℝ) ≤ 2 + pMin 4 (by norm_num) (giaquintaExponent 4) ∧
    Bornology.IsBounded (Set.range u) := by
  intro u
  have hf := giaquintaComponent_isAnisotropicElliptic 4
  have hu_sol : IsEntireSeparableSolution 4 (giaquintaComponent 4) u := by
    rw [isEntireSeparableSolution_iff]
    refine ⟨contDiff_const, fun x ↦ ?_⟩
    have hpd0 : ∀ i : Fin 4, ∀ y, partialDeriv 4 i u y = 0 :=
      fun i y ↦ partialDeriv_const_eq_zero i 1 y
    have hterm : ∀ i : Fin 4,
        partialDeriv 4 i (fun y ↦ deriv (giaquintaComponent 4 i) (partialDeriv 4 i u y)) x =
          0 := by
      intro i
      have hconst : (fun y ↦ deriv (giaquintaComponent 4 i) (partialDeriv 4 i u y)) =
          fun _ ↦ deriv (giaquintaComponent 4 i) 0 := by
        ext y
        rw [hpd0 i y]
      rw [hconst, partialDeriv_const_eq_zero]
    simp [hterm]
  have hdim : (4 : ℝ) ≤ 2 + pMin 4 (by norm_num) (giaquintaExponent 4) :=
    (giaquinta_threshold_iff (by norm_num : 2 ≤ 4)).mpr le_rfl
  have hbd : Bornology.IsBounded (Set.range u) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr
      ⟨1, by rintro y ⟨_, rfl⟩; simp [u]⟩
  exact ⟨hf, hu_sol, hdim, hbd⟩

/-- Joint non-vacuity witness for nondegenerate ellipticity with exponent `4 > 2` on
`g(t) = (1 / 2) t² + (1 / 12) t⁴`, whose second derivative `1 + t²` satisfies
`IsNondegenerateElliptic1D 4 1 1 g` and excludes degenerate anisotropic ellipticity. -/
theorem nonvacuity_nondegenerateElliptic1D :
    let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 12 : ℝ) * t ^ 4
    (2 : ℝ) < 4 ∧
    IsNondegenerateElliptic1D 4 1 1 g ∧
    ∀ p' lam' Lam' : ℝ, ¬ IsAnisotropicElliptic1D p' lam' Lam' g := by
  intro g
  have hg_cd2 : ContDiff ℝ 2 g :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  have hg_deriv1 : deriv g = fun t ↦ t + (1 / 3 : ℝ) * t ^ 3 := by
    ext t
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      have h := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      convert h using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 12 : ℝ) * s ^ 4) ((1 / 3 : ℝ) * t ^ 3) t := by
      have h := (hasDerivAt_pow 4 t).const_mul (1 / 12 : ℝ)
      convert h using 1
      ring
    exact (hd1.add hd2).deriv
  have hg_deriv2 : ∀ t : ℝ, deriv (deriv g) t = 1 + t ^ 2 := by
    intro t
    rw [hg_deriv1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3) (t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ)
      convert h using 1
      ring
    exact (hd1.add hd2).deriv
  have hnd : IsNondegenerateElliptic1D 4 1 1 g := by
    rw [isNondegenerateElliptic1D_iff]
    refine ⟨hg_cd2, by norm_num, zero_lt_one, le_rfl, ?_, fun t ↦ ?_⟩
    · rw [hg_deriv1]; norm_num
    · have hexp : ((4 : ℝ) - 2) / 2 = 1 := by norm_num
      rw [hg_deriv2 t, hexp, Real.rpow_one, one_mul]
      exact ⟨le_rfl, le_rfl⟩
  exact ⟨by norm_num, hnd, fun _ _ _ ↦
    not_isAnisotropicElliptic1D_of_isNondegenerateElliptic1D (by norm_num : (2 : ℝ) < 4) hnd⟩

end NonVacuity

end Papers.arxiv_2610_11369

end

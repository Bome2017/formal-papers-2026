module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.Adjoint
public import Papers.arxiv_2605_15973.DominantEigenvalue
public import Papers.arxiv_2605_15973.EqualVelocitiesSemigroup
public import Papers.arxiv_2605_15973.ModalSystem
public import Papers.arxiv_2605_15973.Sensitivity

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Positivity

/-!
# Large-Time Behavior, Optimal Decay Rate, and Asymptotic Profile Conjecture

Main theorem on the large-time behavior of solutions of the True Moving Bed (TMB) chromatography
system (`Theorem 1.2`), accompanying remarks on dominant eigenvalues, optimality of the decay rate
`λ₀`, pointwise zone bounds for classical trajectories in `D(A)`, and the coarse bound `-R < λ₀`,
and the asymptotic profile conjecture (`\eqref{conj}`) (`arXiv:2605.15973`, Sections 1.2 and 4).

## Main declarations

* **Dominant eigenvalue and Theorem 1.2(i)**:
  `IsDominantEigenvalue`, `IsDominantEigenvalue.isGreatest`, `IsDominantEigenvalue.unique`,
  `large_time_behavior_part_i`.
* **Optimal comparison constant and Theorem 1.2(ii)**:
  `comparisonConstantSet`, `optimalDecayConstant`, `isClosed_comparisonConstantSet`,
  `isLeast_optimalDecayConstant`, `memLp_top_of_piecewiseH1SubmoduleReal`,
  `memLp_top_of_mem_tmbDomainReal`, `large_time_behavior_part_ii`,
  `large_time_behavior_part_ii_complex`, `optimal_decay_rate_attained`,
  `large_time_behavior_pointwise_of_mem_domain`.
* **Equal-velocity limit Theorem 1.2(iii)**: `large_time_behavior_part_iii`.
* **Asymptotic profile conjecture `\eqref{conj}`**: `TendstoDominantProfile`,
  `tendstoDominantProfile_iff_isLittleO`, `tendstoDominantProfile_of_eigenpair`,
  `tendstoDominantProfile_add`, `tendstoDominantProfile_smul`,
  `tendstoDominantProfile_of_decomp`.

## Source correspondence

* Section 1.2, Theorem 1.2 (`\label{thfa}`, `\eqref{eps0}`, `\eqref{final}`, lines 244–261):
  `large_time_behavior_part_i`, `large_time_behavior_part_ii`,
  `large_time_behavior_part_ii_complex`, `large_time_behavior_part_iii`.
* Section 1.2, Remarks (lines 262–273): `IsDominantEigenvalue`, `optimal_decay_rate_attained`,
  `large_time_behavior_pointwise_of_mem_domain`.
* Section 1.2, Conjecture `\eqref{conj}` (lines 281–289): `TendstoDominantProfile`,
  `tendstoDominantProfile_iff_isLittleO`, `tendstoDominantProfile_of_decomp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Asymptotics Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### 1. Dominant Eigenvalue and Theorem 1.2(i) -/

/-- A real number `lam₀` is the dominant eigenvalue of `(tmbOperatorReal v R P,
tmbOperatorComplex v R P)` if `lam₀` is a real eigenvalue of `tmbOperatorReal v R P` and
`Re(λ) ≤ lam₀` for every complex eigenvalue `λ` of `tmbOperatorComplex v R P` (Remark on line
263; note that `tmbOperatorComplex` has compact resolvent when `v_i > 0`, `R > 0`, and
`IsNonStrictDissipative v`, so its spectrum is purely point spectrum). -/
def IsDominantEigenvalue (v : Fin 4 → ℝ) (R P lam₀ : ℝ) : Prop :=
  (∃ u : (tmbOperatorReal v R P).domain,
    (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = lam₀ • (u : TMBRealSpace)) ∧
  ∀ lam : ℂ,
    (∃ w : (tmbOperatorComplex v R P).domain,
      (w : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) →
    lam.re ≤ lam₀

theorem isDominantEigenvalue_def (v : Fin 4 → ℝ) (R P lam₀ : ℝ) :
    IsDominantEigenvalue v R P lam₀ =
      ((∃ u : (tmbOperatorReal v R P).domain,
          (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = lam₀ • (u : TMBRealSpace)) ∧
        ∀ lam : ℂ,
          (∃ w : (tmbOperatorComplex v R P).domain,
            (w : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) →
          lam.re ≤ lam₀) := rfl

theorem isDominantEigenvalue_iff {v : Fin 4 → ℝ} {R P lam₀ : ℝ} :
    IsDominantEigenvalue v R P lam₀ ↔
      (∃ u : (tmbOperatorReal v R P).domain,
        (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = lam₀ • (u : TMBRealSpace)) ∧
      ∀ lam : ℂ,
        (∃ w : (tmbOperatorComplex v R P).domain,
          (w : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) →
        lam.re ≤ lam₀ := Iff.rfl

/-- Every real eigenpair of `tmbOperatorReal v R P` lifts via `ofRealDomain` to a complex eigenpair
of `tmbOperatorComplex v R P` with the same scalar eigenvalue `(μ : ℂ)`. -/
theorem complex_eigenpair_of_real_eigenpair {v : Fin 4 → ℝ} {R P μ : ℝ}
    {u : (tmbOperatorReal v R P).domain}
    (hu_ne : (u : TMBRealSpace) ≠ 0)
    (heig : tmbOperatorReal v R P u = μ • (u : TMBRealSpace)) :
    ∃ w : (tmbOperatorComplex v R P).domain,
      (w : TMBComplexSpace) ≠ 0 ∧
      tmbOperatorComplex v R P w = (μ : ℂ) • (w : TMBComplexSpace) := by
  let uR : tmbDomainReal v := u
  let w : (tmbOperatorComplex v R P).domain := ofRealDomain v uR
  have hw_coe : (w : TMBComplexSpace) =
      WithLp.toLp 2 (ofRealLpCLM (u : TMBRealSpace).fst, ofRealLpCLM (u : TMBRealSpace).snd) :=
    ofRealDomain_apply_coe v uR
  have hw_eq : (w : TMBComplexSpace) =
      tmbComplexifyEquiv (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u : TMBRealSpace))) := by
    rw [hw_coe]
    apply WithLp.ofLp_injective 2
    ext1 <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
  refine ⟨w, fun hw0 ↦ hu_ne ?_, ?_⟩
  · have h0 := tmbComplexifyEquiv.injective (hw_eq.symm.trans (hw0.trans (map_zero _).symm))
    have h1 := congrArg (fun z ↦ z.ofLp.re) h0
    simpa [TauCeti.Complexification.ofReal_re] using h1
  · change tmbOperatorComplex v R P (ofRealDomain v u) = (μ : ℂ) • (w : TMBComplexSpace)
    rw [tmbOperatorComplex_ofRealDomain, heig, hw_eq, ← tmbComplexifyEquiv.map_smul]
    congr 1
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;>
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]

/-- Every dominant eigenvalue is the greatest real eigenvalue of `tmbOperatorReal v R P`. -/
theorem IsDominantEigenvalue.isGreatest {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (h : IsDominantEigenvalue v R P lam₀) :
    IsGreatest
      {μ : ℝ | ∃ u : (tmbOperatorReal v R P).domain,
        (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = μ • (u : TMBRealSpace)} lam₀ := by
  refine ⟨h.1, fun μ ⟨u, hu_ne, heig⟩ ↦ ?_⟩
  simpa using h.2 (μ : ℂ) (complex_eigenpair_of_real_eigenpair hu_ne heig)

/-- Uniqueness of the dominant eigenvalue of `tmbOperatorReal v R P`. -/
theorem IsDominantEigenvalue.unique {v : Fin 4 → ℝ} {R P lam₁ lam₂ : ℝ}
    (h₁ : IsDominantEigenvalue v R P lam₁) (h₂ : IsDominantEigenvalue v R P lam₂) :
    lam₁ = lam₂ :=
  h₁.isGreatest.unique h₂.isGreatest

/-- **Theorem 1.2(i) (`\label{thfa}`, `\eqref{eps0}`, and Remark on line 272)**: under positive
velocities `v_i > 0`, `R > 0`, `P > 0`, and strict port dissipativity `IsAnyStrictDissipative v`
(in particular under `\eqref{ineq}` `IsStrictDissipative v`), there exists a unique dominant
eigenvalue `λ₀` of `A`, which is the largest real eigenvalue of `tmbOperatorReal v R P`, satisfies
`-R < -M₀ v R P < λ₀ < 0` (hence `-M₀ v R P ≤ λ₀ < 0` and `-R < λ₀ < 0` with `0 < M₀ v R P`), and
admits a strictly positive eigenfunction `(c₀, q₀)` on all four closed zones `I_i = [x_i, x_{i+1}]`.
-/
theorem large_time_behavior_part_i {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v) :
    0 < M₀ v R P ∧
    (∃! lam₀ : ℝ, IsDominantEigenvalue v R P lam₀) ∧
    ∃ (lam₀ : ℝ) (u₀ : (tmbOperatorReal v R P).domain),
      IsDominantEigenvalue v R P lam₀ ∧
      IsGreatest
        {μ : ℝ | ∃ u : (tmbOperatorReal v R P).domain,
          (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = μ • (u : TMBRealSpace)} lam₀ ∧
      -R < -M₀ v R P ∧ -M₀ v R P < lam₀ ∧ -M₀ v R P ≤ lam₀ ∧ lam₀ < 0 ∧ -R < lam₀ ∧
      (u₀ : TMBRealSpace) ∈ tmbNonnegCone ∧
      (u₀ : TMBRealSpace) ≠ 0 ∧
      tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace) ∧
      (let uR : tmbDomainReal v := u₀
       ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) ∧
      (let uR : tmbDomainReal v := u₀
       ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) := by
  obtain ⟨lam₀, u₀, hgr, _, hRM0, hM0lt, hneg, _, hdom, hcone, hne, heig, hpos, hmin⟩ :=
    exists_dominant_eigenpair hv_pos hR hP hsd
  have hisDom : IsDominantEigenvalue v R P lam₀ := ⟨⟨u₀, hne, heig⟩, hdom⟩
  refine ⟨M₀_pos hv_pos hR hP, ⟨lam₀, hisDom, fun μ hμ ↦ hμ.unique hisDom⟩,
    lam₀, u₀, hisDom, hgr, hRM0, hM0lt, hM0lt.le, hneg, hRM0.trans hM0lt, hcone, hne, heig,
    hpos, hmin⟩

/-! ### 2. Optimal Comparison Constant `K` and Theorem 1.2(ii) (`\eqref{final}`) -/

/-- Set of nonnegative comparison constants `K` bounding an initial state `w` between `-K • u₀` and
`K • u₀` in the cone ordering on `TMBRealSpace`. -/
def comparisonConstantSet (u₀ w : TMBRealSpace) : Set ℝ :=
  {K : ℝ | 0 ≤ K ∧ K • u₀ - w ∈ tmbNonnegCone ∧ K • u₀ + w ∈ tmbNonnegCone}

theorem comparisonConstantSet_def (u₀ w : TMBRealSpace) :
    comparisonConstantSet u₀ w =
      {K : ℝ | 0 ≤ K ∧ K • u₀ - w ∈ tmbNonnegCone ∧ K • u₀ + w ∈ tmbNonnegCone} := rfl

@[simp, grind =]
theorem mem_comparisonConstantSet_iff {u₀ w : TMBRealSpace} {K : ℝ} :
    K ∈ comparisonConstantSet u₀ w ↔
      0 ≤ K ∧ K • u₀ - w ∈ tmbNonnegCone ∧ K • u₀ + w ∈ tmbNonnegCone := Iff.rfl

/-- Smallest comparison constant `K = inf (comparisonConstantSet u₀ w)` for which `\eqref{final}`
holds at `t = 0` (`MenachoPellicerSolaM_submission.tex`, line 257). -/
noncomputable def optimalDecayConstant (u₀ w : TMBRealSpace) : ℝ :=
  sInf (comparisonConstantSet u₀ w)

theorem optimalDecayConstant_def (u₀ w : TMBRealSpace) :
    optimalDecayConstant u₀ w = sInf (comparisonConstantSet u₀ w) := rfl

theorem bddBelow_comparisonConstantSet (u₀ w : TMBRealSpace) :
    BddBelow (comparisonConstantSet u₀ w) :=
  ⟨0, fun _ hK ↦ hK.1⟩

theorem isClosed_comparisonConstantSet (u₀ w : TMBRealSpace) :
    IsClosed (comparisonConstantSet u₀ w) := by
  have heq : comparisonConstantSet u₀ w =
      Set.Ici 0 ∩ (((fun K : ℝ ↦ K • u₀ - w) ⁻¹' tmbNonnegCone) ∩
        ((fun K : ℝ ↦ K • u₀ + w) ⁻¹' tmbNonnegCone)) := by
    ext K; rfl
  rw [heq]
  exact isClosed_Ici.inter
    ((isClosed_tmbNonnegCone.preimage
        ((continuous_id.smul continuous_const).sub continuous_const)).inter
      (isClosed_tmbNonnegCone.preimage
        ((continuous_id.smul continuous_const).add continuous_const)))

/-- Whenever `comparisonConstantSet u₀ w` is nonempty, `optimalDecayConstant u₀ w` is its least
element. -/
theorem isLeast_optimalDecayConstant {u₀ w : TMBRealSpace}
    (hne : (comparisonConstantSet u₀ w).Nonempty) :
    IsLeast (comparisonConstantSet u₀ w) (optimalDecayConstant u₀ w) := by
  rw [optimalDecayConstant_def]
  exact ⟨(isClosed_comparisonConstantSet u₀ w).csInf_mem hne
    (bddBelow_comparisonConstantSet u₀ w),
    fun K hK ↦ csInf_le (bddBelow_comparisonConstantSet u₀ w) hK⟩

private lemma exists_ae_norm_le_of_memLp_top {𝕜 : Type*} [RCLike 𝕜]
    {f : Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))}
    (hf : MemLp f ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ∃ B ≥ 0, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), ‖f x‖ ≤ B := by
  have hlt : eLpNormEssSup f (volume.restrict (Set.Ioo (-2 : ℝ) 2)) < ⊤ := by
    rwa [memLp_iff, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hf
  let B : ℝ≥0 := (eLpNormEssSup f (volume.restrict (Set.Ioo (-2 : ℝ) 2))).toNNReal
  refine ⟨(B : ℝ), B.coe_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))]
    with x hx
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_le_coe] at hx
  exact NNReal.coe_le_coe.mpr hx

private lemma memLp_top_of_ae_norm_le {𝕜 : Type*} [RCLike 𝕜]
    {f : Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))} {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), ‖f x‖ ≤ B) :
    MemLp f ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
  (memLp_top_const (max B 0)).of_le (Lp.aestronglyMeasurable f) <|
    hB.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (le_max_right B 0)]
      exact hx.trans (le_max_left B 0)

/-- Equivalence between `L^∞` membership of `w.fst`, `w.snd` and a.e. essential boundedness on
`(-2, 2)`. -/
theorem memLp_top_pair_iff_exists_ae_abs_le (w : TMBRealSpace) :
    (MemLp w.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp w.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) ↔
    ∃ B : ℝ,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), |w.fst x| ≤ B) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), |w.snd x| ≤ B) := by
  constructor
  · rintro ⟨hf1, hf2⟩
    obtain ⟨B₁, _, hB₁⟩ := exists_ae_norm_le_of_memLp_top hf1
    obtain ⟨B₂, _, hB₂⟩ := exists_ae_norm_le_of_memLp_top hf2
    refine ⟨max B₁ B₂, ?_, ?_⟩
    · exact hB₁.mono fun x hx ↦ (Real.norm_eq_abs _ ▸ hx).trans (le_max_left B₁ B₂)
    · exact hB₂.mono fun x hx ↦ (Real.norm_eq_abs _ ▸ hx).trans (le_max_right B₁ B₂)
  · rintro ⟨B, h1, h2⟩
    exact ⟨memLp_top_of_ae_norm_le (h1.mono fun x hx ↦ by rwa [Real.norm_eq_abs]),
      memLp_top_of_ae_norm_le (h2.mono fun x hx ↦ by rwa [Real.norm_eq_abs])⟩

/-- Every element of `piecewiseH1SubmoduleReal` is essentially bounded on `(-2, 2)`. -/
theorem memLp_top_of_piecewiseH1SubmoduleReal
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))}
    (hf : f ∈ piecewiseH1SubmoduleReal) :
    MemLp f ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := by
  let g : piecewiseH1SubmoduleReal := ⟨f, hf⟩
  let F : ∀ i : Fin 4, C(Set.Icc (zoneLeft i) (zoneRight i), ℝ) := fun i ↦
    TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i) (zonePieceReal g i)
  have hmaxF : ∀ i : Fin 4, ∃ M ≥ 0,
      ∀ y : Set.Icc (zoneLeft i) (zoneRight i), |F i y| ≤ M := fun i ↦ by
    have : Nonempty (Set.Icc (zoneLeft i) (zoneRight i)) :=
      ⟨⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩⟩
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (F i).continuous.abs.continuousOn
    exact ⟨|F i y|, abs_nonneg _, fun z ↦ hy (Set.mem_univ z)⟩
  choose MF _ hMF using hmaxF
  let B := Finset.univ.sup' Finset.univ_nonempty MF
  have hz : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → ‖f x‖ ≤ B := fun i ↦ by
    have hae := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal g i)).symm.trans (zonePieceReal_ae g i)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    refine ae_restrict_of_ae (hae.mono fun x hx hxi ↦ ?_)
    have hx' := hx hxi
    rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le (Set.Ioo_subset_Icc_self hxi)] at hx'
    rw [Real.norm_eq_abs, ← hx']
    exact (hMF i ⟨x, Set.Ioo_subset_Icc_self hxi⟩).trans (Finset.le_sup' MF (Finset.mem_univ i))
  refine memLp_top_of_ae_norm_le (B := B) ?_
  filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hz] with x ⟨i, hi⟩ hx
  exact hx i hi

/-- Every element of `tmbDomainReal v` has essentially bounded `(c, q)` components on `(-2, 2)`. -/
theorem memLp_top_of_mem_tmbDomainReal {v : Fin 4 → ℝ} {w : TMBRealSpace}
    (hw : w ∈ tmbDomainReal v) :
    MemLp w.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
    MemLp w.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
  ⟨memLp_top_of_piecewiseH1SubmoduleReal (mem_tmbDomainReal_iff.mp hw).1,
   memLp_top_of_piecewiseH1SubmoduleReal (mem_tmbDomainReal_iff.mp hw).2.1⟩

private lemma ae_lower_bound_of_zone_min {v : Fin 4 → ℝ} {uR : tmbDomainReal v} {m : ℝ}
    (hm_le : ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
      m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal (cPieceReal uR) i) y ∧
      m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal (qPieceReal uR) i) y) :
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), m ≤ (uR : TMBRealSpace).fst x) ∧
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), m ≤ (uR : TMBRealSpace).snd x) := by
  have hfst_z : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → m ≤ (uR : TMBRealSpace).fst x := fun i ↦ by
    have hae := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (cPieceReal uR) i)).symm.trans (zonePieceReal_ae (cPieceReal uR) i)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    refine ae_restrict_of_ae (hae.mono fun x hx hxi ↦ ?_)
    have hx' := hx hxi
    rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le (Set.Ioo_subset_Icc_self hxi),
      cPieceReal_coe] at hx'
    rw [← hx']; exact (hm_le i ⟨x, Set.Ioo_subset_Icc_self hxi⟩).1
  have hsnd_z : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → m ≤ (uR : TMBRealSpace).snd x := fun i ↦ by
    have hae := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (qPieceReal uR) i)).symm.trans (zonePieceReal_ae (qPieceReal uR) i)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    refine ae_restrict_of_ae (hae.mono fun x hx hxi ↦ ?_)
    have hx' := hx hxi
    rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le (Set.Ioo_subset_Icc_self hxi),
      qPieceReal_coe] at hx'
    rw [← hx']; exact (hm_le i ⟨x, Set.Ioo_subset_Icc_self hxi⟩).2
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hfst_z] with x ⟨i, hi⟩ hx
    exact hx i hi
  · filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hsnd_z] with x ⟨i, hi⟩ hx
    exact hx i hi

private lemma cone_sandwich_iff_ae {u₀ z : TMBRealSpace} (hu₀ : u₀ ∈ tmbNonnegCone)
    {C : ℝ} (hC : 0 ≤ C) :
    (C • u₀ - z ∈ tmbNonnegCone ∧ C • u₀ + z ∈ tmbNonnegCone) ↔
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -C * |u₀.fst x| ≤ z.fst x ∧ z.fst x ≤ C * |u₀.fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -C * |u₀.snd x| ≤ z.snd x ∧ z.snd x ≤ C * |u₀.snd x|) := by
  rw [mem_tmbNonnegCone_iff] at hu₀
  rw [mem_tmbNonnegCone_iff, mem_tmbNonnegCone_iff]
  have hf_sub := Lp.coeFn_sub (C • u₀.fst) z.fst
  have hf_add := Lp.coeFn_add (C • u₀.fst) z.fst
  have hf_smul := Lp.coeFn_smul C u₀.fst
  have hs_sub := Lp.coeFn_sub (C • u₀.snd) z.snd
  have hs_add := Lp.coeFn_add (C • u₀.snd) z.snd
  have hs_smul := Lp.coeFn_smul C u₀.snd
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hu₀.1, h1, h3, hf_sub, hf_add, hf_smul] with x hnn hm hp es ea esm
      change 0 ≤ (C • u₀.fst - z.fst) x at hm
      change 0 ≤ (C • u₀.fst + z.fst) x at hp
      rw [es, Pi.sub_apply, esm, Pi.smul_apply, smul_eq_mul] at hm
      rw [ea, Pi.add_apply, esm, Pi.smul_apply, smul_eq_mul] at hp
      rw [abs_of_nonneg hnn]
      exact ⟨by linarith, by linarith⟩
    · filter_upwards [hu₀.2, h2, h4, hs_sub, hs_add, hs_smul] with x hnn hm hp es ea esm
      change 0 ≤ (C • u₀.snd - z.snd) x at hm
      change 0 ≤ (C • u₀.snd + z.snd) x at hp
      rw [es, Pi.sub_apply, esm, Pi.smul_apply, smul_eq_mul] at hm
      rw [ea, Pi.add_apply, esm, Pi.smul_apply, smul_eq_mul] at hp
      rw [abs_of_nonneg hnn]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hf, hs⟩
    have _ := hC
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · filter_upwards [hu₀.1, hf, hf_sub, hf_smul] with x hnn hbd es esm
      change 0 ≤ (C • u₀.fst - z.fst) x
      rw [es, Pi.sub_apply, esm, Pi.smul_apply, smul_eq_mul]
      rw [abs_of_nonneg hnn] at hbd; linarith
    · filter_upwards [hu₀.2, hs, hs_sub, hs_smul] with x hnn hbd es esm
      change 0 ≤ (C • u₀.snd - z.snd) x
      rw [es, Pi.sub_apply, esm, Pi.smul_apply, smul_eq_mul]
      rw [abs_of_nonneg hnn] at hbd; linarith
    · filter_upwards [hu₀.1, hf, hf_add, hf_smul] with x hnn hbd ea esm
      change 0 ≤ (C • u₀.fst + z.fst) x
      rw [ea, Pi.add_apply, esm, Pi.smul_apply, smul_eq_mul]
      rw [abs_of_nonneg hnn] at hbd; linarith
    · filter_upwards [hu₀.2, hs, hs_add, hs_smul] with x hnn hbd ea esm
      change 0 ≤ (C • u₀.snd + z.snd) x
      rw [ea, Pi.add_apply, esm, Pi.smul_apply, smul_eq_mul]
      rw [abs_of_nonneg hnn] at hbd; linarith

/-- When `u₀` has a strictly positive a.e. lower bound `m > 0` on `(-2, 2)`, membership
`K ∈ comparisonConstantSet u₀ w` is equivalent to the `t = 0` inequality `\eqref{final}` without
assuming `0 ≤ K` separately. -/
theorem mem_comparisonConstantSet_iff_ae_of_lower_bound {u₀ w : TMBRealSpace} {m : ℝ}
    (hm_pos : 0 < m)
    (hm_fst : ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), m ≤ u₀.fst x)
    (hm_snd : ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), m ≤ u₀.snd x) (K : ℝ) :
    K ∈ comparisonConstantSet u₀ w ↔
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * |u₀.fst x| ≤ w.fst x ∧ w.fst x ≤ K * |u₀.fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * |u₀.snd x| ≤ w.snd x ∧ w.snd x ≤ K * |u₀.snd x|) := by
  have hu₀_cone : u₀ ∈ tmbNonnegCone := by
    rw [mem_tmbNonnegCone_iff]
    exact ⟨hm_fst.mono fun _ hx ↦ hm_pos.le.trans hx, hm_snd.mono fun _ hx ↦ hm_pos.le.trans hx⟩
  constructor
  · rintro ⟨hK0, h1, h2⟩
    exact (cone_sandwich_iff_ae hu₀_cone hK0).mp ⟨h1, h2⟩
  · rintro ⟨hf, hs⟩
    have hK0 : 0 ≤ K := by
      have hae_K : ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ K := by
        filter_upwards [hm_fst, hf] with x hmx hfx
        have habs_pos : 0 < |u₀.fst x| :=
          hm_pos.trans_le (hmx.trans (le_abs_self _))
        have h2K : 0 ≤ 2 * K * |u₀.fst x| := by linarith [hfx.1, hfx.2]
        have hK_mul : 0 ≤ K * (2 * |u₀.fst x|) := by linarith
        exact nonneg_of_mul_nonneg_left hK_mul (by positivity)
      by_contra hneg
      have hmeas_zero : (volume.restrict (Set.Ioo (-2 : ℝ) 2)) Set.univ = 0 := by
        rw [ae_iff] at hae_K
        simpa [hneg] using hae_K
      rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hmeas_zero
      norm_num at hmeas_zero
    exact ⟨hK0, (cone_sandwich_iff_ae hu₀_cone hK0).mpr ⟨hf, hs⟩⟩

/-- **Theorem 1.2(ii) (`\label{thfa}`, `\eqref{final}`)**: for any eigenpair `(lam₀, u₀)` of
`tmbOperatorReal v R P` in `tmbNonnegCone` with uniform positive zone lower bound `m > 0` (such as
the dominant eigenpair of Theorem 1.2(i)) and any a.e. bounded initial state `w : TMBRealSpace`,
`K₀ = optimalDecayConstant (u₀ : TMBRealSpace) w` is the smallest real number satisfying
`\eqref{final}` at `t = 0` (`0 < K₀` whenever `w ≠ 0`), `\eqref{final}` holds with `K = K₀` for
all `t ≥ 0` and a.e. `x ∈ (-2, 2)`, and there also exists `K > 0` depending only on `(u₀, w)` for
which `\eqref{final}` holds for all `t ≥ 0` and a.e. `x ∈ (-2, 2)`. -/
theorem large_time_behavior_part_ii {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    {u₀ : (tmbOperatorReal v R P).domain}
    (hu₀_cone : (u₀ : TMBRealSpace) ∈ tmbNonnegCone)
    (hu₀_eig : tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace))
    (hu₀_min : let uR : tmbDomainReal v := u₀
      ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (cPieceReal uR) i) y ∧
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (qPieceReal uR) i) y)
    {w : TMBRealSpace}
    (hw : MemLp w.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp w.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    let K₀ := optimalDecayConstant (u₀ : TMBRealSpace) w
    IsLeast
      {K : ℝ |
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
          -K * |(u₀ : TMBRealSpace).fst x| ≤ w.fst x ∧
          w.fst x ≤ K * |(u₀ : TMBRealSpace).fst x|) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
          -K * |(u₀ : TMBRealSpace).snd x| ≤ w.snd x ∧
          w.snd x ≤ K * |(u₀ : TMBRealSpace).snd x|)} K₀ ∧
    (w ≠ 0 → 0 < K₀) ∧
    (∀ t : ℝ≥0,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K₀ * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x| ≤
          (tmbSemigroup v R P hv_pos hR hv t w).fst x ∧
        (tmbSemigroup v R P hv_pos hR hv t w).fst x ≤
          K₀ * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K₀ * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x| ≤
          (tmbSemigroup v R P hv_pos hR hv t w).snd x ∧
        (tmbSemigroup v R P hv_pos hR hv t w).snd x ≤
          K₀ * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x|)) ∧
    ∃ K > 0, ∀ t : ℝ≥0,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x| ≤
          (tmbSemigroup v R P hv_pos hR hv t w).fst x ∧
        (tmbSemigroup v R P hv_pos hR hv t w).fst x ≤
          K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x| ≤
          (tmbSemigroup v R P hv_pos hR hv t w).snd x ∧
        (tmbSemigroup v R P hv_pos hR hv t w).snd x ≤
          K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x|) := by
  intro K₀
  obtain ⟨m, hm_pos, hm_le⟩ := hu₀_min
  obtain ⟨hm_fst, hm_snd⟩ := ae_lower_bound_of_zone_min (uR := u₀) hm_le
  obtain ⟨B, hB_fst, hB_snd⟩ := (memLp_top_pair_iff_exists_ae_abs_le w).mp hw
  have hset_eq : {K : ℝ |
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * |(u₀ : TMBRealSpace).fst x| ≤ w.fst x ∧
        w.fst x ≤ K * |(u₀ : TMBRealSpace).fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * |(u₀ : TMBRealSpace).snd x| ≤ w.snd x ∧
        w.snd x ≤ K * |(u₀ : TMBRealSpace).snd x|)} =
      comparisonConstantSet (u₀ : TMBRealSpace) w := by
    ext K
    exact (mem_comparisonConstantSet_iff_ae_of_lower_bound hm_pos hm_fst hm_snd K).symm
  have hne : (comparisonConstantSet (u₀ : TMBRealSpace) w).Nonempty := by
    let K₁ := max 0 (B / m)
    refine ⟨K₁, (mem_comparisonConstantSet_iff_ae_of_lower_bound hm_pos hm_fst hm_snd K₁).mpr ?_⟩
    have hK₁0 : 0 ≤ K₁ := le_max_left 0 (B / m)
    have hBm : B ≤ K₁ * m := by
      have h1 : B / m ≤ K₁ := le_max_right 0 (B / m)
      exact (div_le_iff₀ hm_pos).mp h1
    refine ⟨?_, ?_⟩
    · filter_upwards [hm_fst, hB_fst] with x hmx hwx
      have hle : K₁ * m ≤ K₁ * |(u₀ : TMBRealSpace).fst x| :=
        mul_le_mul_of_nonneg_left (hmx.trans (le_abs_self _)) hK₁0
      have hw_abs := abs_le.mp (hwx.trans (hBm.trans hle))
      exact ⟨by linarith [hw_abs.1], hw_abs.2⟩
    · filter_upwards [hm_snd, hB_snd] with x hmx hwx
      have hle : K₁ * m ≤ K₁ * |(u₀ : TMBRealSpace).snd x| :=
        mul_le_mul_of_nonneg_left (hmx.trans (le_abs_self _)) hK₁0
      have hw_abs := abs_le.mp (hwx.trans (hBm.trans hle))
      exact ⟨by linarith [hw_abs.1], hw_abs.2⟩
  have hleast : IsLeast (comparisonConstantSet (u₀ : TMBRealSpace) w) K₀ :=
    isLeast_optimalDecayConstant hne
  have hprop : ∀ K ∈ comparisonConstantSet (u₀ : TMBRealSpace) w, ∀ t : ℝ≥0,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x| ≤
          (tmbSemigroup v R P hv_pos hR hv t w).fst x ∧
        (tmbSemigroup v R P hv_pos hR hv t w).fst x ≤
          K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x| ≤
          (tmbSemigroup v R P hv_pos hR hv t w).snd x ∧
        (tmbSemigroup v R P hv_pos hR hv t w).snd x ≤
          K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x|) := by
    rintro K ⟨hK0, hsub, hadd⟩ t
    let S := tmbSemigroup v R P hv_pos hR hv t
    have hS_u0 : S (u₀ : TMBRealSpace) = Real.exp ((t : ℝ) * lam₀) • (u₀ : TMBRealSpace) :=
      tmbSemigroup_apply_of_eigenvalue hv_pos hR hv hu₀_eig t
    have hS_sub : (K * Real.exp ((t : ℝ) * lam₀)) • (u₀ : TMBRealSpace) - S w ∈ tmbNonnegCone := by
      have h1 := mapsTo_tmbSemigroup_tmbNonnegCone hv_pos hR hP hv t hsub
      rwa [map_sub, map_smul, hS_u0, smul_smul] at h1
    have hS_add : (K * Real.exp ((t : ℝ) * lam₀)) • (u₀ : TMBRealSpace) + S w ∈ tmbNonnegCone := by
      have h1 := mapsTo_tmbSemigroup_tmbNonnegCone hv_pos hR hP hv t hadd
      rwa [map_add, map_smul, hS_u0, smul_smul] at h1
    have hKE0 : 0 ≤ K * Real.exp ((t : ℝ) * lam₀) := mul_nonneg hK0 (Real.exp_pos _).le
    have hsand := (cone_sandwich_iff_ae hu₀_cone hKE0).mp ⟨hS_sub, hS_add⟩
    refine ⟨hsand.1.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩,
      hsand.2.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩⟩
  have hK₀_pos : w ≠ 0 → 0 < K₀ := by
    intro hw_ne
    obtain ⟨hK₀0, hsub0, hadd0⟩ := hleast.1
    rcases eq_or_lt_of_le hK₀0 with h0 | hpos
    · exfalso; apply hw_ne
      rw [← h0, zero_smul, zero_sub] at hsub0
      rw [← h0, zero_smul, zero_add] at hadd0
      rw [mem_tmbNonnegCone_iff_le] at hsub0 hadd0
      exact WithLp.ofLp_injective 2
        (Prod.ext (le_antisymm (neg_nonneg.mp hsub0.1) hadd0.1)
          (le_antisymm (neg_nonneg.mp hsub0.2) hadd0.2))
    · exact hpos
  let K_pos := max K₀ 1
  have hK_pos_gt : 0 < K_pos := zero_lt_one.trans_le (le_max_right K₀ 1)
  have hK_pos_mem : K_pos ∈ comparisonConstantSet (u₀ : TMBRealSpace) w := by
    obtain ⟨hK₀0, hsub0, hadd0⟩ := hleast.1
    have hcone := isTotalCone_tmbNonnegCone.isProperConvexCone
    have hdiff_nn : 0 ≤ K_pos - K₀ := sub_nonneg.mpr (le_max_left K₀ 1)
    have hextra : (K_pos - K₀) • (u₀ : TMBRealSpace) ∈ tmbNonnegCone :=
      hcone.smul_mem hdiff_nn hu₀_cone
    refine ⟨hK_pos_gt.le, ?_, ?_⟩
    · have heq : K_pos • (u₀ : TMBRealSpace) - w =
          (K_pos - K₀) • (u₀ : TMBRealSpace) + (K₀ • (u₀ : TMBRealSpace) - w) := by
        rw [sub_smul]; abel
      rw [heq]; exact hcone.add_mem hextra hsub0
    · have heq : K_pos • (u₀ : TMBRealSpace) + w =
          (K_pos - K₀) • (u₀ : TMBRealSpace) + (K₀ • (u₀ : TMBRealSpace) + w) := by
        rw [sub_smul]; abel
      rw [heq]; exact hcone.add_mem hextra hadd0
  rw [hset_eq]
  exact ⟨hleast, hK₀_pos, hprop K₀ hleast.1, K_pos, hK_pos_gt, hprop K_pos hK_pos_mem⟩

/-- **Complex-solution clause of Theorem 1.2(ii) (`\eqref{final}`, line 257)**: for any complex
initial state `wC : TMBComplexSpace` with a.e. bounded components on `(-2, 2)`, there exists `K > 0`
depending only on `(u₀, wC)` such that both the real and imaginary parts of
`tmbSemigroupComplex v R P hv_pos hR hv t wC` satisfy `\eqref{final}` for all `t ≥ 0` and a.e.
`x ∈ (-2, 2)`. -/
theorem large_time_behavior_part_ii_complex {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    {u₀ : (tmbOperatorReal v R P).domain}
    (hu₀_cone : (u₀ : TMBRealSpace) ∈ tmbNonnegCone)
    (hu₀_eig : tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace))
    (hu₀_min : let uR : tmbDomainReal v := u₀
      ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (cPieceReal uR) i) y ∧
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (qPieceReal uR) i) y)
    {wC : TMBComplexSpace}
    (hwC : MemLp wC.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp wC.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ∃ K > 0, ∀ t : ℝ≥0,
      let zt := tmbSemigroupComplex v R P hv_pos hR hv t wC
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x| ≤ (zt.fst x).re ∧
        (zt.fst x).re ≤ K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x| ∧
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x| ≤ (zt.fst x).im ∧
        (zt.fst x).im ≤ K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x|) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x| ≤ (zt.snd x).re ∧
        (zt.snd x).re ≤ K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x| ∧
        -K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x| ≤ (zt.snd x).im ∧
        (zt.snd x).im ≤ K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x|) := by
  obtain ⟨B₁, _, hB₁⟩ := exists_ae_norm_le_of_memLp_top hwC.1
  obtain ⟨B₂, _, hB₂⟩ := exists_ae_norm_le_of_memLp_top hwC.2
  let wRe := (tmbComplexifyEquiv.symm wC).ofLp.re
  let wIm := (tmbComplexifyEquiv.symm wC).ofLp.im
  have hwRe_mem : MemLp wRe.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp wRe.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := by
    refine (memLp_top_pair_iff_exists_ae_abs_le wRe).mpr ⟨max B₁ B₂, ?_, ?_⟩
    · filter_upwards [reLpCLM_ae wC.fst, hB₁] with x hx hb
      change |(reLpCLM wC.fst) x| ≤ max B₁ B₂
      rw [hx]
      exact (Complex.abs_re_le_norm (wC.fst x)).trans (hb.trans (le_max_left B₁ B₂))
    · filter_upwards [reLpCLM_ae wC.snd, hB₂] with x hx hb
      change |(reLpCLM wC.snd) x| ≤ max B₁ B₂
      rw [hx]
      exact (Complex.abs_re_le_norm (wC.snd x)).trans (hb.trans (le_max_right B₁ B₂))
  have hwIm_mem : MemLp wIm.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp wIm.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := by
    refine (memLp_top_pair_iff_exists_ae_abs_le wIm).mpr ⟨max B₁ B₂, ?_, ?_⟩
    · filter_upwards [imLpCLM_ae wC.fst, hB₁] with x hx hb
      change |(imLpCLM wC.fst) x| ≤ max B₁ B₂
      rw [hx]
      exact (Complex.abs_im_le_norm (wC.fst x)).trans (hb.trans (le_max_left B₁ B₂))
    · filter_upwards [imLpCLM_ae wC.snd, hB₂] with x hx hb
      change |(imLpCLM wC.snd) x| ≤ max B₁ B₂
      rw [hx]
      exact (Complex.abs_im_le_norm (wC.snd x)).trans (hb.trans (le_max_right B₁ B₂))
  obtain ⟨_, _, _, Kre, hKre_pos, hKre⟩ :=
    large_time_behavior_part_ii hv_pos hR hP hv hu₀_cone hu₀_eig hu₀_min hwRe_mem
  obtain ⟨_, _, _, Kim, hKim_pos, hKim⟩ :=
    large_time_behavior_part_ii hv_pos hR hP hv hu₀_cone hu₀_eig hu₀_min hwIm_mem
  let K := max Kre Kim
  refine ⟨K, hKre_pos.trans_le (le_max_left Kre Kim), fun t ↦ ?_⟩
  intro zt
  obtain ⟨hre_eq, him_eq⟩ := tmbSemigroupComplex_re_im (P := P) hv_pos hR hv t wC
  have hre_fst : reLpCLM zt.fst = (tmbSemigroup v R P hv_pos hR hv t wRe).fst :=
    congrArg WithLp.fst hre_eq
  have hre_snd : reLpCLM zt.snd = (tmbSemigroup v R P hv_pos hR hv t wRe).snd :=
    congrArg WithLp.snd hre_eq
  have him_fst : imLpCLM zt.fst = (tmbSemigroup v R P hv_pos hR hv t wIm).fst :=
    congrArg WithLp.fst him_eq
  have him_snd : imLpCLM zt.snd = (tmbSemigroup v R P hv_pos hR hv t wIm).snd :=
    congrArg WithLp.snd him_eq
  have hKre_le : ∀ a : ℝ, 0 ≤ a →
      Kre * Real.exp ((t : ℝ) * lam₀) * a ≤ K * Real.exp ((t : ℝ) * lam₀) * a := fun a ha ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Kre Kim) (Real.exp_pos _).le) ha
  have hKim_le : ∀ a : ℝ, 0 ≤ a →
      Kim * Real.exp ((t : ℝ) * lam₀) * a ≤ K * Real.exp ((t : ℝ) * lam₀) * a := fun a ha ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Kre Kim) (Real.exp_pos _).le) ha
  refine ⟨?_, ?_⟩
  · filter_upwards [reLpCLM_ae zt.fst, imLpCLM_ae zt.fst, (hKre t).1, (hKim t).1]
      with x hrx hix hbr hbi
    rw [← hrx, hre_fst]
    rw [← hix, him_fst]
    have h1 := hKre_le |(u₀ : TMBRealSpace).fst x| (abs_nonneg _)
    have h2 := hKim_le |(u₀ : TMBRealSpace).fst x| (abs_nonneg _)
    exact ⟨by linarith [hbr.1], hbr.2.trans h1, by linarith [hbi.1], hbi.2.trans h2⟩
  · filter_upwards [reLpCLM_ae zt.snd, imLpCLM_ae zt.snd, (hKre t).2, (hKim t).2]
      with x hrx hix hbr hbi
    rw [← hrx, hre_snd]
    rw [← hix, him_snd]
    have h1 := hKre_le |(u₀ : TMBRealSpace).snd x| (abs_nonneg _)
    have h2 := hKim_le |(u₀ : TMBRealSpace).snd x| (abs_nonneg _)
    exact ⟨by linarith [hbr.1], hbr.2.trans h1, by linarith [hbi.1], hbi.2.trans h2⟩

/-- **Remark on optimality of the decay rate `λ₀` (line 266)**: along the bounded initial condition
`w = (u₀ : TMBRealSpace)`, `‖e^{tA} u₀‖ = e^{t λ₀} ‖u₀‖ > 0` for all `t ≥ 0`, so no strictly faster
exponential rate `μ < λ₀` can bound the decay of all bounded initial conditions. -/
theorem optimal_decay_rate_attained {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {u₀ : (tmbOperatorReal v R P).domain}
    (hu₀_ne : (u₀ : TMBRealSpace) ≠ 0)
    (hu₀_eig : tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace)) :
    (MemLp (u₀ : TMBRealSpace).fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp (u₀ : TMBRealSpace).snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) ∧
    (∀ t : ℝ≥0,
      ‖tmbSemigroup v R P hv_pos hR hv t (u₀ : TMBRealSpace)‖ =
        Real.exp ((t : ℝ) * lam₀) * ‖(u₀ : TMBRealSpace)‖) ∧
    ∀ μ < lam₀, ¬ ∃ C : ℝ, ∀ t : ℝ≥0,
      ‖tmbSemigroup v R P hv_pos hR hv t (u₀ : TMBRealSpace)‖ ≤ C * Real.exp ((t : ℝ) * μ) := by
  have hnorm_eq : ∀ t : ℝ≥0,
      ‖tmbSemigroup v R P hv_pos hR hv t (u₀ : TMBRealSpace)‖ =
        Real.exp ((t : ℝ) * lam₀) * ‖(u₀ : TMBRealSpace)‖ := fun t ↦ by
    rw [tmbSemigroup_apply_of_eigenvalue hv_pos hR hv hu₀_eig t, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  refine ⟨memLp_top_of_mem_tmbDomainReal u₀.2, hnorm_eq, fun μ hμ ⟨C, hC⟩ ↦ ?_⟩
  have hn_pos : 0 < ‖(u₀ : TMBRealSpace)‖ := norm_pos_iff.mpr hu₀_ne
  have hd_pos : 0 < lam₀ - μ := sub_pos.mpr hμ
  let B := max (C / ‖(u₀ : TMBRealSpace)‖) 1
  have hB1 : 1 ≤ B := le_max_right (C / ‖(u₀ : TMBRealSpace)‖) 1
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let t₀ : ℝ := (Real.log B + 1) / (lam₀ - μ)
  have ht₀_pos : 0 < t₀ := div_pos (by linarith [Real.log_nonneg hB1]) hd_pos
  let tNN : ℝ≥0 := ⟨t₀, ht₀_pos.le⟩
  have hbd := hC tNN
  rw [hnorm_eq tNN] at hbd
  have hexp_div : Real.exp (t₀ * (lam₀ - μ)) ≤ C / ‖(u₀ : TMBRealSpace)‖ := by
    rw [le_div_iff₀ hn_pos]
    have heq : Real.exp (t₀ * (lam₀ - μ)) * ‖(u₀ : TMBRealSpace)‖ =
        (Real.exp (t₀ * lam₀) * ‖(u₀ : TMBRealSpace)‖) * Real.exp (-(t₀ * μ)) := by
      rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
    have hmul := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-(t₀ * μ))).le
    have hrhs : C * Real.exp (t₀ * μ) * Real.exp (-(t₀ * μ)) = C := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    change Real.exp (t₀ * (lam₀ - μ)) * ‖(u₀ : TMBRealSpace)‖ ≤ C
    rw [heq, ← hrhs]
    exact hmul
  have hexp_gt : B < Real.exp (t₀ * (lam₀ - μ)) := by
    have hmul : t₀ * (lam₀ - μ) = Real.log B + 1 := div_mul_cancel₀ _ hd_pos.ne'
    rw [hmul, Real.exp_add, Real.exp_log hB_pos]
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    nlinarith
  have : C / ‖(u₀ : TMBRealSpace)‖ ≤ B := le_max_left _ _
  linarith

private lemma le_on_Icc_of_ae_Ioo {a b : ℝ} (hab : a < b) (f g : C(Set.Icc a b, ℝ))
    (hae : ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
      (f : Set.Icc a b → ℝ) (Set.projIcc a b hab.le x) ≤
        (g : Set.Icc a b → ℝ) (Set.projIcc a b hab.le x)) :
    ∀ y : Set.Icc a b, f y ≤ g y := by
  intro y
  by_contra hlt
  push Not at hlt
  let h : ℝ → ℝ := fun x ↦ f (Set.projIcc a b hab.le x) - g (Set.projIcc a b hab.le x)
  have hh_cont : Continuous h :=
    (f.continuous.comp continuous_projIcc).sub (g.continuous.comp continuous_projIcc)
  have hy_pos : 0 < h y.1 := by
    dsimp only [h]; rw [Set.projIcc_of_mem hab.le y.2]; linarith
  have hopen : IsOpen {x : ℝ | 0 < h x} := isOpen_lt continuous_const hh_cont
  have hy_cl : y.1 ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]; exact y.2
  obtain ⟨z, hz_pos, hz_Ioo⟩ := mem_closure_iff.mp hy_cl {x : ℝ | 0 < h x} hopen hy_pos
  have hmeas_pos : volume ({x : ℝ | 0 < h x} ∩ Set.Ioo a b) ≠ 0 :=
    (hopen.inter isOpen_Ioo).measure_ne_zero volume ⟨z, hz_pos, hz_Ioo⟩
  have hmeas_zero : volume ({x : ℝ | 0 < h x} ∩ Set.Ioo a b) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae
    have hsub : {x : ℝ | 0 < h x} ∩ Set.Ioo a b ⊆
        {x : ℝ | ¬ (x ∈ Set.Ioo a b →
          f (Set.projIcc a b hab.le x) ≤ g (Set.projIcc a b hab.le x))} := by
      rintro x ⟨hx1, hx2⟩ hle
      change 0 < f (Set.projIcc a b hab.le x) - g (Set.projIcc a b hab.le x) at hx1
      linarith [hle hx2]
    exact measure_mono_null hsub hae
  exact hmeas_pos hmeas_zero

/-- **Remark on classical trajectories in `D(A)` without a.e. caveats (line 269)**: if
`w ∈ tmbDomainReal v`, then `t ↦ e^{tA} w` is continuous in `TMBRealSpace`, remains in
`tmbDomainReal v` for every `t : ℝ≥0`, and its continuous zone representatives satisfy
`\eqref{final}` pointwise at every `y ∈ [x_i, x_{i+1}]` on all four zones `i : Fin 4` (with no a.e.
exception). -/
theorem large_time_behavior_pointwise_of_mem_domain {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    {u₀ : (tmbOperatorReal v R P).domain}
    (hu₀_cone : (u₀ : TMBRealSpace) ∈ tmbNonnegCone)
    (hu₀_eig : tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace))
    (hu₀_min : let uR : tmbDomainReal v := u₀
      ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (cPieceReal uR) i) y ∧
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (qPieceReal uR) i) y)
    (w : tmbDomainReal v) :
    let K₀ := optimalDecayConstant (u₀ : TMBRealSpace) (w : TMBRealSpace)
    let uR₀ : tmbDomainReal v := u₀
    Continuous (fun t : ℝ≥0 ↦ tmbSemigroup v R P hv_pos hR hv t (w : TMBRealSpace)) ∧
    ∀ t : ℝ≥0, ∃ ht : tmbSemigroup v R P hv_pos hR hv t (w : TMBRealSpace) ∈ tmbDomainReal v,
      let wt : tmbDomainReal v := ⟨tmbSemigroup v R P hv_pos hR hv t (w : TMBRealSpace), ht⟩
      ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
        -K₀ * Real.exp ((t : ℝ) * lam₀) *
            TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (cPieceReal uR₀) i) y ≤
          TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal (cPieceReal wt) i) y ∧
        TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal (cPieceReal wt) i) y ≤
          K₀ * Real.exp ((t : ℝ) * lam₀) *
            TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (cPieceReal uR₀) i) y ∧
        -K₀ * Real.exp ((t : ℝ) * lam₀) *
            TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (qPieceReal uR₀) i) y ≤
          TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal (qPieceReal wt) i) y ∧
        TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal (qPieceReal wt) i) y ≤
          K₀ * Real.exp ((t : ℝ) * lam₀) *
            TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (qPieceReal uR₀) i) y := by
  intro K₀ uR₀
  have hcl := isClassicalSolution_tmbSemigroup (P := P) hv_pos hR hv w
  have hcont : Continuous (fun t : ℝ≥0 ↦
      tmbSemigroup v R P hv_pos hR hv t (w : TMBRealSpace)) := by
    have h1 : Continuous (fun t : ℝ≥0 ↦
        (tmbSemigroup v R P hv_pos hR hv).toStronglyContinuousSemigroup.realOperator (t : ℝ)
          (w : TMBRealSpace)) :=
      hcl.continuousOn.comp_continuous continuous_subtype_val (fun s ↦ s.coe_nonneg)
    exact h1.congr fun s ↦ by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe]; rfl
  obtain ⟨_, _, hbd, _⟩ := large_time_behavior_part_ii hv_pos hR hP hv hu₀_cone hu₀_eig hu₀_min
    (memLp_top_of_mem_tmbDomainReal w.2)
  obtain ⟨m, hm_pos, hm_le⟩ := hu₀_min
  refine ⟨hcont, fun t ↦ ?_⟩
  have ht_dom : tmbSemigroup v R P hv_pos hR hv t (w : TMBRealSpace) ∈ tmbDomainReal v := by
    have h := hcl.mem_domain t.coe_nonneg
    rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe,
      tmbOperatorReal_domain] at h
  refine ⟨ht_dom, ?_⟩
  intro wt i
  have hab := zoneLeft_lt_zoneRight i
  let C₀ : C(Set.Icc (zoneLeft i) (zoneRight i), ℝ) :=
    TauCeti.W1p.intervalRepresentativeL hab (zonePieceReal (cPieceReal uR₀) i)
  let Q₀_rep : C(Set.Icc (zoneLeft i) (zoneRight i), ℝ) :=
    TauCeti.W1p.intervalRepresentativeL hab (zonePieceReal (qPieceReal uR₀) i)
  let Ct : C(Set.Icc (zoneLeft i) (zoneRight i), ℝ) :=
    TauCeti.W1p.intervalRepresentativeL hab (zonePieceReal (cPieceReal wt) i)
  let Qt : C(Set.Icc (zoneLeft i) (zoneRight i), ℝ) :=
    TauCeti.W1p.intervalRepresentativeL hab (zonePieceReal (qPieceReal wt) i)
  let α := K₀ * Real.exp ((t : ℝ) * lam₀)
  have hae_c₀ := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
    (zonePieceReal (cPieceReal uR₀) i)).symm.trans (zonePieceReal_ae (cPieceReal uR₀) i)
  have hae_ct := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
    (zonePieceReal (cPieceReal wt) i)).symm.trans (zonePieceReal_ae (cPieceReal wt) i)
  have hae_q₀ := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
    (zonePieceReal (qPieceReal uR₀) i)).symm.trans (zonePieceReal_ae (qPieceReal uR₀) i)
  have hae_qt := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
    (zonePieceReal (qPieceReal wt) i)).symm.trans (zonePieceReal_ae (qPieceReal wt) i)
  have hc_low : ∀ y, (-α • C₀) y ≤ Ct y := by
    refine le_on_Icc_of_ae_Ioo hab (-α • C₀) Ct ?_
    filter_upwards [hae_c₀, hae_ct,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (hbd t).1]
      with x h0 h1 hb
    have h0_nn : 0 ≤ (u₀ : TMBRealSpace).fst x := by
      have hc₀_pos : 0 ≤ C₀ (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) :=
        hm_pos.le.trans (hm_le i _).1
      dsimp only [C₀] at hc₀_pos
      rwa [h0, cPieceReal_coe] at hc₀_pos
    change -α * C₀ (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) ≤
      Ct (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x)
    dsimp only [C₀, Ct]
    rw [h0, h1, cPieceReal_coe, cPieceReal_coe]
    rw [abs_of_nonneg h0_nn] at hb
    dsimp only [α, wt] at hb ⊢
    linarith [hb.1]
  have hc_high : ∀ y, Ct y ≤ (α • C₀) y := by
    refine le_on_Icc_of_ae_Ioo hab Ct (α • C₀) ?_
    filter_upwards [hae_c₀, hae_ct,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (hbd t).1]
      with x h0 h1 hb
    have h0_nn : 0 ≤ (u₀ : TMBRealSpace).fst x := by
      have hc₀_pos : 0 ≤ C₀ (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) :=
        hm_pos.le.trans (hm_le i _).1
      dsimp only [C₀] at hc₀_pos
      rwa [h0, cPieceReal_coe] at hc₀_pos
    change Ct (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) ≤
      α * C₀ (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x)
    dsimp only [C₀, Ct]
    rw [h0, h1, cPieceReal_coe, cPieceReal_coe]
    rw [abs_of_nonneg h0_nn] at hb
    exact hb.2
  have hq_low : ∀ y, (-α • Q₀_rep) y ≤ Qt y := by
    refine le_on_Icc_of_ae_Ioo hab (-α • Q₀_rep) Qt ?_
    filter_upwards [hae_q₀, hae_qt,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (hbd t).2]
      with x h0 h1 hb
    have h0_nn : 0 ≤ (u₀ : TMBRealSpace).snd x := by
      have hq₀_pos : 0 ≤ Q₀_rep (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) :=
        hm_pos.le.trans (hm_le i _).2
      dsimp only [Q₀_rep] at hq₀_pos
      rwa [h0, qPieceReal_coe] at hq₀_pos
    change -α * Q₀_rep (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) ≤
      Qt (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x)
    dsimp only [Q₀_rep, Qt]
    rw [h0, h1, qPieceReal_coe, qPieceReal_coe]
    rw [abs_of_nonneg h0_nn] at hb
    dsimp only [α, wt] at hb ⊢
    linarith [hb.1]
  have hq_high : ∀ y, Qt y ≤ (α • Q₀_rep) y := by
    refine le_on_Icc_of_ae_Ioo hab Qt (α • Q₀_rep) ?_
    filter_upwards [hae_q₀, hae_qt,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (hbd t).2]
      with x h0 h1 hb
    have h0_nn : 0 ≤ (u₀ : TMBRealSpace).snd x := by
      have hq₀_pos : 0 ≤ Q₀_rep (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) :=
        hm_pos.le.trans (hm_le i _).2
      dsimp only [Q₀_rep] at hq₀_pos
      rwa [h0, qPieceReal_coe] at hq₀_pos
    change Qt (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) ≤
      α * Q₀_rep (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x)
    dsimp only [Q₀_rep, Qt]
    rw [h0, h1, qPieceReal_coe, qPieceReal_coe]
    rw [abs_of_nonneg h0_nn] at hb
    exact hb.2
  intro y
  exact ⟨by simpa [α] using hc_low y, hc_high y, by simpa [α] using hq_low y, hq_high y⟩

/-! ### 3. Equal-Velocity Limit Theorem 1.2(iii) -/

/-- **Theorem 1.2(iii) (`\label{thfa}`, line 259)**: in the limit case `v₂ = v₁` and `v₄ = v₃`
(`v 1 = v 0` and `v 3 = v 2` under `IsNonStrictDissipative v`), all four zone velocities coincide
(`IsEqualVelocity v`), the dominant and largest real eigenvalue of `tmbOperatorReal v R P` is
`λ₀ = 0` with constant equilibrium eigenfunction `(1, P)`, and every a.e. bounded initial state `w`
satisfies `\eqref{final}` with `λ₀ = 0`. -/
theorem large_time_behavior_part_iii {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    (h10 : v 1 = v 0) (h32 : v 3 = v 2) :
    IsEqualVelocity v ∧
    IsDominantEigenvalue v R P 0 ∧
    IsGreatest
      {μ : ℝ | ∃ u : (tmbOperatorReal v R P).domain,
        (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = μ • (u : TMBRealSpace)} 0 ∧
    ∃ u₀ : (tmbOperatorReal v R P).domain,
      (u₀ : TMBRealSpace) ∈ tmbNonnegCone ∧
      (u₀ : TMBRealSpace) ≠ 0 ∧
      ((u₀ : TMBRealSpace).fst : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] (fun _ ↦ 1) ∧
      ((u₀ : TMBRealSpace).snd : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] (fun _ ↦ P) ∧
      tmbOperatorReal v R P u₀ = 0 ∧
      ∀ {w : TMBRealSpace},
        (MemLp w.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
          MemLp w.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) →
        let K₀ := optimalDecayConstant (u₀ : TMBRealSpace) w
        IsLeast
          {K : ℝ |
            (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
              -K * |(u₀ : TMBRealSpace).fst x| ≤ w.fst x ∧
              w.fst x ≤ K * |(u₀ : TMBRealSpace).fst x|) ∧
            (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
              -K * |(u₀ : TMBRealSpace).snd x| ≤ w.snd x ∧
              w.snd x ≤ K * |(u₀ : TMBRealSpace).snd x|)} K₀ ∧
        (∀ t : ℝ≥0,
          (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            -K₀ * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).fst x| ≤
              (tmbSemigroup v R P hv_pos hR hv t w).fst x ∧
            (tmbSemigroup v R P hv_pos hR hv t w).fst x ≤
              K₀ * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).fst x|) ∧
          (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            -K₀ * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).snd x| ≤
              (tmbSemigroup v R P hv_pos hR hv t w).snd x ∧
            (tmbSemigroup v R P hv_pos hR hv t w).snd x ≤
              K₀ * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).snd x|)) ∧
        ∃ K > 0, ∀ t : ℝ≥0,
          (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            -K * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).fst x| ≤
              (tmbSemigroup v R P hv_pos hR hv t w).fst x ∧
            (tmbSemigroup v R P hv_pos hR hv t w).fst x ≤
              K * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).fst x|) ∧
          (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            -K * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).snd x| ≤
              (tmbSemigroup v R P hv_pos hR hv t w).snd x ∧
            (tmbSemigroup v R P hv_pos hR hv t w).snd x ≤
              K * Real.exp ((t : ℝ) * 0) * |(u₀ : TMBRealSpace).snd x|) := by
  have heq_vel : IsEqualVelocity v :=
    isEqualVelocity_of_isNonStrictDissipative_of_eq hv_pos hv h10 h32
  obtain ⟨v₀, hv₀_pos, hv_eq⟩ := heq_vel
  have hv_fun : v = fun _ : Fin 4 ↦ v₀ := funext hv_eq
  subst hv_fun
  obtain ⟨lam₀, _, hgr, _, _, _, hlam₀_le, _, hdom, _⟩ :=
    exists_dominant_eigenpair_nonStrict hv_pos hR hP hv
  obtain ⟨u₀, hu₀_ne, hfst_ae, hsnd_ae, hu₀_zero⟩ :=
    constant_eigenpair_zero_equalVelocity v₀ R P
  have hu₀_eig : tmbOperatorReal (fun _ : Fin 4 ↦ v₀) R P u₀ =
      (0 : ℝ) • (u₀ : TMBRealSpace) := by
    rw [zero_smul]; exact hu₀_zero
  have h0_le : 0 ≤ lam₀ := hgr.2 ⟨u₀, hu₀_ne, hu₀_eig⟩
  have hlam₀_eq : lam₀ = 0 := le_antisymm hlam₀_le h0_le
  subst hlam₀_eq
  have hisDom : IsDominantEigenvalue (fun _ : Fin 4 ↦ v₀) R P 0 := ⟨⟨u₀, hu₀_ne, hu₀_eig⟩, hdom⟩
  have hu₀_cone : (u₀ : TMBRealSpace) ∈ tmbNonnegCone := by
    rw [mem_tmbNonnegCone_iff]
    exact ⟨hfst_ae.mono fun _ hx ↦ by linarith, hsnd_ae.mono fun _ hx ↦ by linarith⟩
  have hu₀_min : let uR : tmbDomainReal (fun _ : Fin 4 ↦ v₀) := u₀
      ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (cPieceReal uR) i) y ∧
        m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
              (zonePieceReal (qPieceReal uR) i) y := by
    obtain ⟨_, _, hmin⟩ := cone_eigenfunction_strict_pos hv_pos hR hP hu₀_cone hu₀_ne hu₀_eig
    exact hmin
  refine ⟨⟨v₀, hv₀_pos, fun _ ↦ rfl⟩, hisDom, hgr, u₀, hu₀_cone, hu₀_ne, hfst_ae, hsnd_ae,
    hu₀_zero, fun hw ↦ ?_⟩
  obtain ⟨hleast, _, hK₀_bd, K, hK_pos, hK_bd⟩ :=
    large_time_behavior_part_ii hv_pos hR hP hv hu₀_cone hu₀_eig hu₀_min hw
  exact ⟨hleast, hK₀_bd, K, hK_pos, hK_bd⟩

/-! ### 4. Asymptotic Profile Conjecture `\eqref{conj}` -/

/-- Formal predicate for Conjecture `\eqref{conj}` (`MenachoPellicerSolaM_submission.tex`, lines
281–289): `e^{-t λ₀} • e^{tA} w → ⟪w, u₀*⟫_ℝ • u₀` in `TMBRealSpace` as `t → ∞`, i.e.,
`e^{tA} w = ⟪w, u₀*⟫_ℝ e^{t λ₀} u₀ + o(e^{t λ₀})` in `TMBRealSpace`. -/
def TendstoDominantProfile (v : Fin 4 → ℝ) (R P : ℝ)
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (lam₀ : ℝ) (u₀ u₀star w : TMBRealSpace) : Prop :=
  Tendsto
    (fun t : ℝ≥0 ↦
      Real.exp (-((t : ℝ) * lam₀)) • tmbSemigroup v R P hv_pos hR hv t w -
        ⟪w, u₀star⟫_ℝ • u₀)
    atTop (𝓝 0)

theorem tendstoDominantProfile_def (v : Fin 4 → ℝ) (R P : ℝ)
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (lam₀ : ℝ) (u₀ u₀star w : TMBRealSpace) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star w =
      Tendsto
        (fun t : ℝ≥0 ↦
          Real.exp (-((t : ℝ) * lam₀)) • tmbSemigroup v R P hv_pos hR hv t w -
            ⟪w, u₀star⟫_ℝ • u₀)
        atTop (𝓝 0) := rfl

@[simp, grind =]
theorem tendstoDominantProfile_iff {v : Fin 4 → ℝ} {R P : ℝ}
    {hv_pos : ∀ i, 0 < v i} {hR : 0 < R} {hv : IsNonStrictDissipative v}
    {lam₀ : ℝ} {u₀ u₀star w : TMBRealSpace} :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star w ↔
      Tendsto
        (fun t : ℝ≥0 ↦
          Real.exp (-((t : ℝ) * lam₀)) • tmbSemigroup v R P hv_pos hR hv t w -
            ⟪w, u₀star⟫_ℝ • u₀)
        atTop (𝓝 0) := Iff.rfl

/-- Equivalence between `TendstoDominantProfile` and the Landau `o(e^{t λ₀})` formulation
`(e^{tA} w - (⟪w, u₀*⟫_ℝ * e^{t λ₀}) • u₀) = o(e^{t λ₀})` as `t → ∞` in `TMBRealSpace`. -/
theorem tendstoDominantProfile_iff_isLittleO {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (lam₀ : ℝ) (u₀ u₀star w : TMBRealSpace) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star w ↔
      (fun t : ℝ≥0 ↦
        tmbSemigroup v R P hv_pos hR hv t w -
          (⟪w, u₀star⟫_ℝ * Real.exp ((t : ℝ) * lam₀)) • u₀) =o[atTop]
        (fun t : ℝ≥0 ↦ Real.exp ((t : ℝ) * lam₀)) := by
  rw [tendstoDominantProfile_iff, ← Asymptotics.isLittleO_one_iff (F := ℝ)]
  simp only [Asymptotics.isLittleO_iff, norm_one, mul_one]
  refine forall₂_congr fun c _ ↦ Filter.eventually_congr (Eventually.of_forall fun t ↦ ?_)
  have hexp_pos : 0 < Real.exp ((t : ℝ) * lam₀) := Real.exp_pos _
  have hrel : tmbSemigroup v R P hv_pos hR hv t w -
        (⟪w, u₀star⟫_ℝ * Real.exp ((t : ℝ) * lam₀)) • u₀ =
      Real.exp ((t : ℝ) * lam₀) •
        (Real.exp (-((t : ℝ) * lam₀)) • tmbSemigroup v R P hv_pos hR hv t w -
          ⟪w, u₀star⟫_ℝ • u₀) := by
    rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
      smul_smul, mul_comm]
  rw [hrel, norm_smul, Real.norm_of_nonneg hexp_pos.le, mul_comm (Real.exp ((t : ℝ) * lam₀))]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_right h hexp_pos.le,
    fun h ↦ le_of_mul_le_mul_right h hexp_pos⟩

theorem tendstoDominantProfile_zero {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (lam₀ : ℝ) (u₀ u₀star : TMBRealSpace) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star 0 := by
  rw [tendstoDominantProfile_iff]
  simp only [map_zero, smul_zero, inner_zero_left, zero_smul, sub_zero]
  exact tendsto_const_nhds

theorem tendstoDominantProfile_add {v : Fin 4 → ℝ} {R P : ℝ}
    {hv_pos : ∀ i, 0 < v i} {hR : 0 < R} {hv : IsNonStrictDissipative v}
    {lam₀ : ℝ} {u₀ u₀star w₁ w₂ : TMBRealSpace}
    (h₁ : TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star w₁)
    (h₂ : TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star w₂) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star (w₁ + w₂) := by
  rw [tendstoDominantProfile_iff] at h₁ h₂ ⊢
  simpa [map_add, smul_add, inner_add_left, add_smul, add_sub_add_comm] using h₁.add h₂

theorem tendstoDominantProfile_smul {v : Fin 4 → ℝ} {R P : ℝ}
    {hv_pos : ∀ i, 0 < v i} {hR : 0 < R} {hv : IsNonStrictDissipative v}
    {lam₀ : ℝ} {u₀ u₀star w : TMBRealSpace} (c : ℝ)
    (h : TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star w) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ u₀ u₀star (c • w) := by
  rw [tendstoDominantProfile_iff] at h ⊢
  have h1 := h.const_smul c
  rw [smul_zero] at h1
  refine h1.congr fun t ↦ ?_
  rw [smul_sub, map_smul, smul_comm, real_inner_smul_left, mul_smul]

/-- Under the biorthonormal normalization `⟪u₀, u₀*⟫_ℝ = 1`, `TendstoDominantProfile` holds along
the dominant eigenfunction `u₀`. -/
theorem tendstoDominantProfile_of_eigenpair {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {u₀ : (tmbOperatorReal v R P).domain} {u₀star : TMBRealSpace}
    (hu₀_eig : tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace))
    (hnorm : ⟪(u₀ : TMBRealSpace), u₀star⟫_ℝ = 1) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ (u₀ : TMBRealSpace) u₀star
      (u₀ : TMBRealSpace) := by
  rw [tendstoDominantProfile_iff]
  refine tendsto_const_nhds.congr fun t ↦ ?_
  rw [tmbSemigroup_apply_of_eigenvalue hv_pos hR hv hu₀_eig t, smul_smul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, hnorm, one_smul, sub_self]

/-- On any state decomposing as `w = c • u₀ + z` with `⟪z, u₀*⟫_ℝ = 0` and
`e^{-t λ₀} • e^{tA} z → 0` as `t → ∞`, Conjecture `\eqref{conj}` holds under `⟪u₀, u₀*⟫_ℝ = 1`. -/
theorem tendstoDominantProfile_of_decomp {v : Fin 4 → ℝ} {R P lam₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {u₀ : (tmbOperatorReal v R P).domain} {u₀star z : TMBRealSpace} (c : ℝ)
    (hu₀_eig : tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace))
    (hnorm : ⟪(u₀ : TMBRealSpace), u₀star⟫_ℝ = 1)
    (horth : ⟪z, u₀star⟫_ℝ = 0)
    (hz : Tendsto
      (fun t : ℝ≥0 ↦ Real.exp (-((t : ℝ) * lam₀)) • tmbSemigroup v R P hv_pos hR hv t z)
      atTop (𝓝 0)) :
    TendstoDominantProfile v R P hv_pos hR hv lam₀ (u₀ : TMBRealSpace) u₀star
      (c • (u₀ : TMBRealSpace) + z) := by
  refine tendstoDominantProfile_add
    (tendstoDominantProfile_smul c
      (tendstoDominantProfile_of_eigenpair hv_pos hR hv hu₀_eig hnorm)) ?_
  rw [tendstoDominantProfile_iff, horth, zero_smul]
  simpa using hz

end Papers.arxiv_2605_15973

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.ForwardProblem
public import Papers.arxiv_2602_01656.SobolevGradient

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import all TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Concrete Non-Vacuity Witnesses on `B(0, 1) ⊂ ℝ²` for `arxiv-2602.01656`

This module formalizes concrete intended-domain non-vacuity witnesses on the open unit disk
`unitDisk2D = B(0, 1) ⊂ ℝ²` for Nainggolan, Rabago, and Notsu, *Numerical methods for diffusion
coefficient recovery* (`arXiv:2602.01656v1`), under standard Lean axioms:

* Concrete 2D bounded Lipschitz domain data simultaneously satisfying Assumption 2.2
  (`CoeffAssumption`), Assumption 2.9 (`IsAdmissibleSubset`) with a non-singleton closed convex
  finite-dimensional subset `unitDiskConstAdmissibleSet`, and Assumption 3.1 (exact Cauchy data
  `(Q, f, g)` with a unique exact diffusion coefficient `α† ∈ unitDiskConstAdmissibleSet`
  satisfying `(forwardMap ... α†).im = 0`).
* A Section 4 strong-monotonicity and projected linear convergence witness on `unitDisk2D`
  simultaneously instantiating Proposition 4.4 and Remark 4.3 on `counterexampleSet`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses on `B(0, 1) ⊂ ℝ²` -/

section UnitDiskWitnesses

/-- The open unit disk `unitDisk2D = B(0, 1) ⊂ ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitDisk2D :
    IsBoundedLipschitzDomain (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  MeasureTheory.isBoundedLipschitzDomain_ball_fin_two

private lemma isFiniteMeasure_unitDisk2D :
    IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using volume_unitDisk2D_lt_top⟩

/-- Concrete constant diffusion coefficient `γ` on `unitDisk2D`. -/
def unitDiskConstCoeff (γ : ℝ) : LInftyDomain unitDisk2D :=
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  Lp.const ∞ (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) γ

/-- Pointwise a.e. characterization of `unitDiskConstCoeff`. -/
theorem unitDiskConstCoeff_ae_eq (γ : ℝ) :
    (unitDiskConstCoeff γ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ γ := by
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  exact Lp.coeFn_const ∞ (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) γ

/-- Concrete reaction coefficient `c ≡ 1` on `unitDisk2D` (`main.tex:2069`). -/
def unitDiskReactionCoeff : LInftyDomain unitDisk2D :=
  unitDiskConstCoeff 1

/-- Pointwise a.e. characterization of `unitDiskReactionCoeff`. -/
theorem unitDiskReactionCoeff_ae_eq :
    (unitDiskReactionCoeff : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) :=
  unitDiskConstCoeff_ae_eq 1

private lemma unitDiskConstCoeff_eq_smul (γ : ℝ) :
    unitDiskConstCoeff γ = γ • unitDiskConstCoeff 1 := by
  apply Lp.ext
  filter_upwards [unitDiskConstCoeff_ae_eq γ, unitDiskConstCoeff_ae_eq 1,
    Lp.coeFn_smul γ (unitDiskConstCoeff 1)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, mul_one]

/-- **Concrete Assumption 2.2 (`CoeffAssumption`) on `unitDisk2D`**: with `αMin = 1/4`, zero
convection `b = 0`, and unit reaction `c = 1` (`main.tex:2069`), `(A1)`–`(A3)` hold on
`B(0, 1)`. -/
theorem coeffAssumption_unitDisk2D :
    CoeffAssumption Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      (1 / 4 : ℝ) (0 : W1InftyVec unitDisk2D) unitDiskReactionCoeff := by
  let μΩ := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  let μΓ := TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μΩ := isFiniteMeasure_unitDisk2D
  refine ⟨by norm_num, ?_, ?_⟩
  · have htr0 : ∀ i : Fin 2, ∀ᵐ y ∂μΓ,
        convectionTrace Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
          (0 : W1InftyVec unitDisk2D) y i = 0 := fun i ↦ by
      have h0 : TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤)
          ((0 : W1InftyVec unitDisk2D) i) = 0 :=
        TauCeti.W1p.ofExponentLE_zero (le_top : (2 : ℝ≥0∞) ≤ ⊤)
      have hf0 : TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
          isBoundedLipschitzDomain_unitDisk2D
          (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤)
            ((0 : W1InftyVec unitDisk2D) i)) = 0 := by rw [h0, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μΓ] with y hy
      rw [convectionTrace_apply_coord, hf0, hy, Pi.zero_apply]
    filter_upwards [ae_all_iff.mpr htr0] with y hy
    have hb0 : convectionTrace Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        (0 : W1InftyVec unitDisk2D) y = 0 := PiLp.ext hy
    rw [hb0, inner_zero_left]
  · have hdiv0 : ∀ᵐ x ∂μΩ, convectionDiv (0 : W1InftyVec unitDisk2D) x = 0 := by
      have hae : ∀ i : Fin 2, ∀ᵐ x ∂μΩ,
          TauCeti.W1p.gradient ((0 : W1InftyVec unitDisk2D) i) x = 0 := fun i ↦ by
        have hg0 : TauCeti.W1p.gradient ((0 : W1InftyVec unitDisk2D) i) = 0 := by
          change TauCeti.W1p.gradient (0 : TauCeti.W1p volume unitDisk2D ⊤) = 0
          rw [← TauCeti.W1p.gradientL_apply, map_zero]
        rw [hg0]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤ μΩ
      filter_upwards [ae_all_iff.mpr hae] with x hx
      rw [convectionDiv_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hx i, PiLp.zero_apply]
    filter_upwards [hdiv0, unitDiskReactionCoeff_ae_eq] with x hd1 hc1
    rw [hc1, hd1]; norm_num

/-- Non-singleton closed convex 1D admissible subset `𝒦_const ⊂ 𝒜(1/4, 2)` of constant diffusion
coefficients on `unitDisk2D` taking values in `[1/2, 3/2]`. -/
@[expose] def unitDiskConstAdmissibleSet : Set (LInftyDomain unitDisk2D) :=
  { α | ∃ γ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), α = unitDiskConstCoeff γ }

/-- Every member of `unitDiskConstAdmissibleSet` lies strictly inside
`admissibleSet unitDisk2D (1/4) 2`. -/
theorem unitDiskConstAdmissibleSet_subset_admissibleSet :
    unitDiskConstAdmissibleSet ⊆ admissibleSet unitDisk2D (1 / 4) 2 := by
  rintro α ⟨γ, hγ, rfl⟩
  filter_upwards [unitDiskConstCoeff_ae_eq γ] with x hx
  rw [hx]; exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

/-- `unitDiskConstAdmissibleSet` contains at least two distinct elements (`1/2` and `3/2`), as
well as the exact target `1`. -/
theorem unitDiskConstAdmissibleSet_nontrivial :
    unitDiskConstCoeff (1 / 2) ∈ unitDiskConstAdmissibleSet ∧
    unitDiskConstCoeff (3 / 2) ∈ unitDiskConstAdmissibleSet ∧
    unitDiskConstCoeff 1 ∈ unitDiskConstAdmissibleSet ∧
    unitDiskConstCoeff (1 / 2) ≠ unitDiskConstCoeff (3 / 2) := by
  let μΩ := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
    ⟨3 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
    ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩, fun heq ↦ ?_⟩
  have hfalse : ∀ᵐ _x ∂μΩ, False := by
    filter_upwards [Lp.ext_iff.mp heq, unitDiskConstCoeff_ae_eq (1 / 2),
      unitDiskConstCoeff_ae_eq (3 / 2)] with x h1 h2 h3
    rw [h2, h3] at h1; norm_num at h1
  have hμ0 : μΩ Set.univ = 0 := by rwa [ae_iff, not_false_eq_true] at hfalse
  rw [Measure.restrict_apply_univ, volume_unitDisk2D] at hμ0
  exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hμ0

/-- **Concrete Assumption 2.9 (`IsAdmissibleSubset`) on `unitDisk2D`**:
`unitDiskConstAdmissibleSet` is nonempty, closed, convex, finite-dimensional, and contained in
`𝒜̄(1/4, 2)`. -/
theorem isAdmissibleSubset_unitDiskConstAdmissibleSet :
    IsAdmissibleSubset unitDisk2D (1 / 4) 2 unitDiskConstAdmissibleSet := by
  let c1 : LInftyDomain unitDisk2D := unitDiskConstCoeff 1
  refine isAdmissibleSubset_of_subset_admissibleSet unitDisk2D
    ⟨c1, 1, ⟨by norm_num, by norm_num⟩, rfl⟩
    unitDiskConstAdmissibleSet_subset_admissibleSet ?_ ?_ ?_
  · have himg : unitDiskConstAdmissibleSet =
        (fun γ : ℝ ↦ γ • c1) '' Set.Icc (1 / 2 : ℝ) (3 / 2) := by
      ext α; simp only [unitDiskConstAdmissibleSet, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by rw [h, unitDiskConstCoeff_eq_smul]⟩,
        fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by rw [← h, unitDiskConstCoeff_eq_smul]⟩⟩
    rw [himg]
    exact (isCompact_Icc.image (continuous_id.smul continuous_const)).isClosed
  · rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩ a b ha hb hab
    refine ⟨a * γ₁ + b * γ₂, ⟨by nlinarith [hγ₁.1, hγ₂.1], by nlinarith [hγ₁.2, hγ₂.2]⟩, ?_⟩
    rw [unitDiskConstCoeff_eq_smul γ₁, unitDiskConstCoeff_eq_smul γ₂,
      unitDiskConstCoeff_eq_smul (a * γ₁ + b * γ₂), add_smul, mul_smul, mul_smul]
  · have hsub : Submodule.span ℝ unitDiskConstAdmissibleSet ≤
        Submodule.span ℝ ({c1} : Set (LInftyDomain unitDisk2D)) := by
      rw [Submodule.span_le]
      rintro α ⟨γ, _, rfl⟩
      rw [unitDiskConstCoeff_eq_smul γ]
      exact Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c1))
    have : FiniteDimensional ℝ (Submodule.span ℝ ({c1} : Set (LInftyDomain unitDisk2D))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton c1)
    exact Submodule.finiteDimensional_of_le hsub

private lemma bilin_polarize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    B (x + y) (x + y) - B (x - y) (x - y) = 2 * B x y + 2 * B y x := by
  have h1 : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, FunLike.coe_add, Pi.add_apply]; ring
  have h2 : B (x - y) (x - y) = B x x - B x y - B y x + B y y := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; ring
  linarith

private def unitDiskUnitVecX : W1InftyVec unitDisk2D :=
  fun i ↦ if i = 0 then
    have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_unitDisk2D
    TauCeti.W1p.const 1
  else 0

private def unitDiskConstOneH1 : RealH1 unitDisk2D :=
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  TauCeti.W1p.const 1

private lemma frontierTraceEuclidL_add {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : RealH1 Ω) :
    TauCeti.PDE.frontierTraceEuclidL hd hΩ (u + v) =
      TauCeti.PDE.frontierTraceEuclidL hd hΩ u + TauCeti.PDE.frontierTraceEuclidL hd hΩ v :=
  map_add (TauCeti.PDE.frontierTraceEuclidL hd hΩ) u v

private lemma frontierTraceEuclidL_sub {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : RealH1 Ω) :
    TauCeti.PDE.frontierTraceEuclidL hd hΩ (u - v) =
      TauCeti.PDE.frontierTraceEuclidL hd hΩ u - TauCeti.PDE.frontierTraceEuclidL hd hΩ v :=
  map_sub (TauCeti.PDE.frontierTraceEuclidL hd hΩ) u v

private lemma ellipticRealForm_sub_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (u v φ : RealH1 Ω) :
    ellipticRealForm b c α (u - v) φ = ellipticRealForm b c α u φ - ellipticRealForm b c α v φ :=
  congrArg (fun f : RealH1 Ω →L[ℝ] ℝ ↦ f φ) (map_sub (ellipticRealForm b c α) u v)

private lemma unitDiskUnitVecX_val0 :
    ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (unitDiskUnitVecX 0) x = 1 := by
  let μΩ := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μΩ := isFiniteMeasure_unitDisk2D
  have hv : TauCeti.W1p.value (unitDiskUnitVecX 0) = Lp.const ⊤ μΩ (1 : ℝ) := by
    simp only [unitDiskUnitVecX, ↓reduceIte]
    exact TauCeti.W1p.value_const (mu := volume) (Omega := unitDisk2D) (p := ⊤) 1
  rw [hv]; exact Lp.coeFn_const ⊤ μΩ (1 : ℝ)

private lemma unitDiskUnitVecX_val1 :
    ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (unitDiskUnitVecX 1) x = 0 := by
  have hv : TauCeti.W1p.value (unitDiskUnitVecX 1) = 0 := by
    have h1 : unitDiskUnitVecX 1 = 0 := by simp [unitDiskUnitVecX]
    rw [h1, ← TauCeti.W1p.valueL_apply, map_zero]
  rw [hv]; exact Lp.coeFn_zero ℝ ⊤ _

private lemma unitDiskUnitVecX_div_ae :
    ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      convectionDiv unitDiskUnitVecX x = 0 := by
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  have hg0 : TauCeti.W1p.gradient (unitDiskUnitVecX 0) = 0 := by
    simp only [unitDiskUnitVecX, ↓reduceIte]
    exact TauCeti.W1p.gradient_const (mu := volume) (Omega := unitDisk2D) (p := ⊤) 1
  have hg1 : TauCeti.W1p.gradient (unitDiskUnitVecX 1) = 0 := by
    have h1 : unitDiskUnitVecX 1 = 0 := by simp [unitDiskUnitVecX]
    rw [h1, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hae0 : ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient (unitDiskUnitVecX 0) x = 0 := by
    rw [hg0]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤ _
  have hae1 : ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient (unitDiskUnitVecX 1) x = 0 := by
    rw [hg1]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤ _
  filter_upwards [hae0, hae1] with x h0 h1
  rw [convectionDiv_apply, Fin.sum_univ_two, h0, h1, PiLp.zero_apply, PiLp.zero_apply, add_zero]

private lemma unitDiskUnitVecX_bn_ae :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪convectionTrace Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D unitDiskUnitVecX y,
        outwardNormal unitDisk2D y⟫_ℝ = outwardNormal unitDisk2D y 0 := by
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  let μΓ := TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  have htr0 : ∀ᵐ y ∂μΓ,
      convectionTrace Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        unitDiskUnitVecX y 0 = 1 := by
    have hve : TauCeti.W1p.value
        (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) (unitDiskUnitVecX 0)) =ᵐ[
          volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ (1 : ℝ) :=
      Filter.EventuallyEq.trans
        (Filter.EventuallyEq.trans (TauCeti.W1p.value_apply_ae _)
          (Filter.EventuallyEq.symm (TauCeti.W1p.value_apply_ae (unitDiskUnitVecX 0))))
        unitDiskUnitVecX_val0
    filter_upwards [TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn Nat.zero_lt_two
      isBoundedLipschitzDomain_unitDisk2D continuousOn_const hve] with y hy
    rw [convectionTrace_apply_coord]; exact hy
  have htr1 : ∀ᵐ y ∂μΓ,
      convectionTrace Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        unitDiskUnitVecX y 1 = 0 := by
    have h1 : unitDiskUnitVecX 1 = 0 := by simp [unitDiskUnitVecX]
    have hf0 : TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
        isBoundedLipschitzDomain_unitDisk2D
        (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) (unitDiskUnitVecX 1)) = 0 := by
      rw [h1, TauCeti.W1p.ofExponentLE_zero, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μΓ] with y hy
    rw [convectionTrace_apply_coord, hf0, hy, Pi.zero_apply]
  filter_upwards [htr0, htr1] with y h0 h1
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
    conj_trivial, conj_trivial, h0, h1]; ring

private lemma ccbmForm_re_mk_zero {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (w : RealH1 Ω) :
    (ccbmForm hd hΩ b c α (TauCeti.W12Complex.mk w 0) (TauCeti.W12Complex.mk w 0)).re =
      ellipticRealForm b c α w w := by
  rw [ccbmForm_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    sesqOfRealBilin_re, sesqOfRealBilin_im, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk,
    map_zero, FunLike.coe_zero, Pi.zero_apply, zero_mul, one_mul, add_zero, sub_zero]

private lemma unitDiskUnitVecX_ibp (u : RealH1 unitDisk2D) :
    convectionRealForm unitDiskUnitVecX u u =
      (1 / 2 : ℝ) * ∫ y, outwardNormal unitDisk2D y 0 *
        (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
          isBoundedLipschitzDomain_unitDisk2D u y) ^ 2
        ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [convectionRealForm_self_eq Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
    unitDiskUnitVecX u]
  have h0 : ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      convectionDiv unitDiskUnitVecX x * (TauCeti.W1p.value u x) ^ 2 = 0 :=
    integral_eq_zero_of_ae (unitDiskUnitVecX_div_ae.mono fun x hx ↦ by simp [hx])
  have hb :
      ∫ y, ⟪convectionTrace Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
          unitDiskUnitVecX y, outwardNormal unitDisk2D y⟫_ℝ *
        (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
          isBoundedLipschitzDomain_unitDisk2D u y) ^ 2
        ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ y, outwardNormal unitDisk2D y 0 *
        (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
          isBoundedLipschitzDomain_unitDisk2D u y) ^ 2
        ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    integral_congr_ae (unitDiskUnitVecX_bn_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [h0, hb]; ring

private lemma unitDisk_trace_constOne_ae :
    TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      unitDiskConstOneH1 =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ (1 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  have hvc : TauCeti.W1p.value unitDiskConstOneH1 =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) := by
    rw [show TauCeti.W1p.value unitDiskConstOneH1 = Lp.const 2 _ (1 : ℝ) from
      TauCeti.W1p.value_const (mu := volume) (Omega := unitDisk2D) (p := 2) 1]
    exact Lp.coeFn_const 2 _ (1 : ℝ)
  exact TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn Nat.zero_lt_two
    isBoundedLipschitzDomain_unitDisk2D continuousOn_const hvc

private lemma unitDisk_integrable_normal_trace_sq (u : RealH1 unitDisk2D) :
    Integrable (fun y ↦ outwardNormal unitDisk2D y 0 *
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
        isBoundedLipschitzDomain_unitDisk2D u y) ^ 2)
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ outwardNormal unitDisk2D y 0)
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [outwardNormal_def]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp
      TauCeti.measurable_outerNormalBorel).aestronglyMeasurable
  have hsq := (Lp.memLp (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
    isBoundedLipschitzDomain_unitDisk2D u)).integrable_sq
  refine hsq.norm.mono' (hmeas.mul hsq.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_outwardNormal_apply_le_one unitDisk2D y 0)
    (abs_nonneg _)).trans_eq (one_mul _)

private lemma unitDisk_setIntegral_gradient_zero_eq_surfaceIntegral (φ : RealH1 unitDisk2D) :
    ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.gradient φ x) 0 =
      ∫ y, TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
          isBoundedLipschitzDomain_unitDisk2D φ y * outwardNormal unitDisk2D y 0
        ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_unitDisk2D
  have hc1_grad : convectionRealForm unitDiskUnitVecX unitDiskConstOneH1 φ = 0 := by
    rw [convectionRealForm_apply]
    have hg : TauCeti.W1p.gradient unitDiskConstOneH1 = 0 :=
      TauCeti.W1p.gradient_const (mu := volume) (Omega := unitDisk2D) (p := 2) 1
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 _] with x hx
    rw [hg, hx, Pi.zero_apply]; simp
  have hφ_c1 : convectionRealForm unitDiskUnitVecX φ unitDiskConstOneH1 =
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.gradient φ x) 0 := by
    rw [convectionRealForm_apply]
    have hvc : TauCeti.W1p.value unitDiskConstOneH1 = Lp.const 2 _ (1 : ℝ) :=
      TauCeti.W1p.value_const (mu := volume) (Omega := unitDisk2D) (p := 2) 1
    refine integral_congr_ae ?_
    filter_upwards [unitDiskUnitVecX_val0, unitDiskUnitVecX_val1, Lp.coeFn_const 2 _ (1 : ℝ)]
      with x h0 h1 hc
    rw [Fin.sum_univ_two, h0, h1, hvc, hc, Function.const_apply]; ring
  have hlhs :
      convectionRealForm unitDiskUnitVecX (φ + unitDiskConstOneH1) (φ + unitDiskConstOneH1) -
        convectionRealForm unitDiskUnitVecX (φ - unitDiskConstOneH1) (φ - unitDiskConstOneH1) =
      2 * ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.gradient φ x) 0 := by
    rw [bilin_polarize (convectionRealForm unitDiskUnitVecX) φ unitDiskConstOneH1,
      hc1_grad, hφ_c1]
    ring
  have htr_add :
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        (φ + unitDiskConstOneH1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
        isBoundedLipschitzDomain_unitDisk2D φ y + 1 := by
    rw [frontierTraceEuclidL_add]
    filter_upwards [Lp.coeFn_add
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D φ)
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        unitDiskConstOneH1), unitDisk_trace_constOne_ae] with y ha hc
    exact ha.trans (congrArg (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
      isBoundedLipschitzDomain_unitDisk2D φ y + ·) hc)
  have htr_sub :
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        (φ - unitDiskConstOneH1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
        isBoundedLipschitzDomain_unitDisk2D φ y - 1 := by
    rw [frontierTraceEuclidL_sub]
    filter_upwards [Lp.coeFn_sub
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D φ)
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        unitDiskConstOneH1), unitDisk_trace_constOne_ae] with y hs hc
    exact hs.trans (congrArg (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
      isBoundedLipschitzDomain_unitDisk2D φ y - ·) hc)
  have hdiff :
      (∫ y, outwardNormal unitDisk2D y 0 *
          (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
            isBoundedLipschitzDomain_unitDisk2D (φ + unitDiskConstOneH1) y) ^ 2
          ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) -
        (∫ y, outwardNormal unitDisk2D y 0 *
          (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
            isBoundedLipschitzDomain_unitDisk2D (φ - unitDiskConstOneH1) y) ^ 2
          ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) =
      4 * ∫ y, TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
          isBoundedLipschitzDomain_unitDisk2D φ y * outwardNormal unitDisk2D y 0
          ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← integral_sub (unitDisk_integrable_normal_trace_sq (φ + unitDiskConstOneH1))
        (unitDisk_integrable_normal_trace_sq (φ - unitDiskConstOneH1)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [htr_add, htr_sub] with y ha hs; rw [ha, hs]; ring
  have h1 := unitDiskUnitVecX_ibp (φ + unitDiskConstOneH1)
  have h2 := unitDiskUnitVecX_ibp (φ - unitDiskConstOneH1)
  linarith

private lemma exists_coordState_unitDisk2D :
    ∃ u : RealH1 unitDisk2D,
      (TauCeti.W1p.value u =ᵐ[volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ x 0) ∧
      (TauCeti.W1p.gradient u =ᵐ[volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  obtain ⟨u, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2)
    (isBounded_of_isBoundedLipschitzDomain isBoundedLipschitzDomain_unitDisk2D) ℓ
  refine ⟨u, hval, ?_⟩
  filter_upwards [hgrad] with x hx
  rw [hx]; ext i
  have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ i =
      ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ,
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  rw [h1, InnerProductSpace.toDual_symm_apply]; simp [ℓ, EuclideanSpace.single, eq_comm]

/-- Smooth exact state `u†(x) = x₀` in `H¹(B(0, 1))` for the concrete Cauchy witness. -/
def unitDiskExactState : RealH1 unitDisk2D :=
  exists_coordState_unitDisk2D.choose

private lemma gradient_unitDiskExactState_ae :
    TauCeti.W1p.gradient unitDiskExactState =ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ) :=
  exists_coordState_unitDisk2D.choose_spec.2

/-- Exact interior source `Q† = u† ∈ L²(B(0, 1))` (`Q†(x) = x₀`). -/
def unitDiskExactSource : L2Domain unitDisk2D :=
  TauCeti.W1p.value unitDiskExactState

/-- Exact Dirichlet boundary data `f† = γ(u†) ∈ H^{-1/2}(∂B(0, 1))`. -/
def unitDiskExactDirichletData : HNegHalfBoundary unitDisk2D :=
  l2BoundaryToHNegHalfL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
    (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      unitDiskExactState)

private lemma unitDiskExactDirichletData_eq :
    l2BoundaryToHNegHalfL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        unitDiskExactState) = unitDiskExactDirichletData :=
  rfl

private lemma memLp_outwardNormal_zero_unitDisk2D :
    MemLp (fun y ↦ outwardNormal unitDisk2D y 0) 2
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure isBoundedLipschitzDomain_unitDisk2D
  have hf_meas : AEStronglyMeasurable (fun y ↦ outwardNormal unitDisk2D y 0)
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [outwardNormal_def]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp
      TauCeti.measurable_outerNormalBorel).aestronglyMeasurable
  exact MemLp.of_bound hf_meas 1 (Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs]; exact abs_outwardNormal_apply_le_one unitDisk2D y 0)

/-- Exact Neumann boundary flux `g† = n₀ ∈ H^{-1/2}(∂B(0, 1))` corresponding to `α† ≡ 1` and
`u†(x) = x₀`. -/
def unitDiskExactNeumannData : HNegHalfBoundary unitDisk2D :=
  l2BoundaryToHNegHalfL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
    (memLp_outwardNormal_zero_unitDisk2D.toLp _)

private lemma unitDiskExactNeumannData_apply (φ : RealH1 unitDisk2D) :
    unitDiskExactNeumannData (TauCeti.PDE.boundaryTraceQuotL unitDisk2D φ) =
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.gradient φ x) 0 := by
  rw [unitDiskExactNeumannData, l2BoundaryToHNegHalfL_apply_quot, L2.inner_def,
    unitDisk_setIntegral_gradient_zero_eq_surfaceIntegral φ]
  refine integral_congr_ae ?_
  filter_upwards [memLp_outwardNormal_zero_unitDisk2D.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma diffusionRealForm_unitDiskExactState (γ : ℝ) (φ : RealH1 unitDisk2D) :
    diffusionRealForm (unitDiskConstCoeff γ) unitDiskExactState φ =
      γ * ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.gradient φ x) 0 := by
  rw [diffusionRealForm_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [unitDiskConstCoeff_ae_eq γ, gradient_unitDiskExactState_ae] with x hc hg
  rw [hc, hg, EuclideanSpace.inner_single_left]; simp

private lemma convectionRealForm_zero_unitDisk (u φ : RealH1 unitDisk2D) :
    convectionRealForm (0 : W1InftyVec unitDisk2D) u φ = 0 := by
  rw [convectionRealForm_apply]
  have hae : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value ((0 : W1InftyVec unitDisk2D) i) x = 0 := fun i ↦ by
    have hv0 : TauCeti.W1p.value ((0 : W1InftyVec unitDisk2D) i) = 0 := by
      change TauCeti.W1p.value (0 : TauCeti.W1p volume unitDisk2D ⊤) = 0
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [hv0]; exact Lp.coeFn_zero ℝ ⊤ _
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_all_iff.mpr hae] with x hx
  have hs : ∑ i : Fin 2, TauCeti.W1p.value ((0 : W1InftyVec unitDisk2D) i) x *
      TauCeti.W1p.gradient u x i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hx i, zero_mul]
  rw [hs, zero_mul]; rfl

private lemma reactionRealForm_unitDiskExactState (φ : RealH1 unitDisk2D) :
    reactionRealForm unitDiskReactionCoeff unitDiskExactState φ =
      sourceRealFunctional unitDiskExactSource φ := by
  rw [reactionRealForm_apply, sourceRealFunctional_apply, unitDiskExactSource, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [unitDiskReactionCoeff_ae_eq] with x hc
  rw [hc, RCLike.inner_apply, conj_trivial]; ring

private lemma unitDisk_integral_gradient_exactState_pos :
    0 < ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.W1p.gradient unitDiskExactState x) 0 := by
  have heq :
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
          (TauCeti.W1p.gradient unitDiskExactState x) 0 =
        ∫ _ in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_unitDiskExactState_ae] with x hx
    rw [hx]; simp [EuclideanSpace.single]
  rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitDisk2D,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  exact Real.pi_pos

private lemma unitDisk_isCauchySolution_one :
    IsCauchySolution Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      0 unitDiskReactionCoeff (unitDiskConstCoeff 1) unitDiskExactSource
      unitDiskExactDirichletData unitDiskExactNeumannData unitDiskExactState := by
  refine ⟨fun φ ↦ ?_, unitDiskExactDirichletData_eq⟩
  rw [ellipticRealForm_apply, diffusionRealForm_unitDiskExactState 1 φ, one_mul,
    convectionRealForm_zero_unitDisk, reactionRealForm_unitDiskExactState φ,
    unitDiskExactNeumannData_apply φ]
  ring

private lemma unitDisk_cauchy_eq_exactState {γ : ℝ} (hγ : 0 < γ) {u : RealH1 unitDisk2D}
    (hu : IsCauchySolution Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      0 unitDiskReactionCoeff (unitDiskConstCoeff γ) unitDiskExactSource
      unitDiskExactDirichletData unitDiskExactNeumannData u) :
    u = unitDiskExactState := by
  obtain ⟨hweak_u, htr_u⟩ := hu
  have htr_w :
      TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        (u - unitDiskExactState) = 0 := by
    have hlin : l2BoundaryToHNegHalfL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
          (u - unitDiskExactState)) = 0 := by
      rw [frontierTraceEuclidL_sub, map_sub, htr_u, unitDiskExactDirichletData_eq, sub_self]
    have hnsq : ‖TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two
        isBoundedLipschitzDomain_unitDisk2D (u - unitDiskExactState)‖ ^ 2 = 0 := by
      have happ : l2BoundaryToHNegHalfL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
          (TauCeti.PDE.frontierTraceEuclidL Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
            (u - unitDiskExactState))
          (TauCeti.PDE.boundaryTraceQuotL unitDisk2D (u - unitDiskExactState)) = 0 :=
        congrArg (fun f : HNegHalfBoundary unitDisk2D ↦
          f (TauCeti.PDE.boundaryTraceQuotL unitDisk2D (u - unitDiskExactState))) hlin
      rw [← real_inner_self_eq_norm_sq, ← l2BoundaryToHNegHalfL_apply_quot, happ]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  have hw_mem0 : (u - unitDiskExactState) ∈ TauCeti.w1p0Submodule volume unitDisk2D 2 :=
    (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero
      Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D (u - unitDiskExactState)).mpr htr_w
  have hint_gw :
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.W1p.gradient (u - unitDiskExactState) x) 0 = 0 := by
    have h0 := TauCeti.W1p0.setIntegral_inner_gradient_eq_zero
      (isBounded_of_isBoundedLipschitzDomain isBoundedLipschitzDomain_unitDisk2D)
      (⟨u - unitDiskExactState, hw_mem0⟩ : TauCeti.W1p0 volume unitDisk2D 2)
      (EuclideanSpace.single 0 (1 : ℝ))
    refine Eq.trans ?_ h0
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  have hdiff_w : ellipticRealForm 0 unitDiskReactionCoeff (unitDiskConstCoeff γ)
      (u - unitDiskExactState) (u - unitDiskExactState) = 0 := by
    have hlin := ellipticRealForm_sub_left 0 unitDiskReactionCoeff (unitDiskConstCoeff γ)
      u unitDiskExactState (u - unitDiskExactState)
    have huw := hweak_u (u - unitDiskExactState)
    have hex1 := ellipticRealForm_apply (0 : W1InftyVec unitDisk2D) unitDiskReactionCoeff
      (unitDiskConstCoeff γ) unitDiskExactState (u - unitDiskExactState)
    have hex2 := diffusionRealForm_unitDiskExactState γ (u - unitDiskExactState)
    have hex3 := convectionRealForm_zero_unitDisk unitDiskExactState (u - unitDiskExactState)
    have hex4 := reactionRealForm_unitDiskExactState (u - unitDiskExactState)
    have hneumw := unitDiskExactNeumannData_apply (u - unitDiskExactState)
    rw [hint_gw, mul_zero] at hex2
    rw [hint_gw] at hneumw
    linarith
  have hcoer := ccbmForm_re_self_ge_min Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
    coeffAssumption_unitDisk2D ((unitDiskConstCoeff_ae_eq γ).mono fun _ hx ↦ by rw [hx])
    (TauCeti.W12Complex.mk (u - unitDiskExactState) 0)
  rw [ccbmForm_re_mk_zero, hdiff_w] at hcoer
  have hnsq : ‖TauCeti.W12Complex.mk (u - unitDiskExactState) 0‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hcoer (lt_min (by norm_num) hγ)
  have hz : TauCeti.W12Complex.mk (u - unitDiskExactState) 0 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _)))
  exact sub_eq_zero.mp (by simpa using congrArg TauCeti.W12Complex.re hz)

/-- **Concrete Assumption 3.1 exactness & uniqueness on `unitDisk2D`**: for the concrete Cauchy
data `(Q†, f†, g†)`, `α† ≡ 1` is the **unique** coefficient in `unitDiskConstAdmissibleSet`
satisfying `(forwardMap ... α).im = 0`. -/
theorem existsUnique_unitDisk_exact_cauchy :
    ∃! α ∈ unitDiskConstAdmissibleSet,
      (forwardMap Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        coeffAssumption_unitDisk2D unitDiskExactSource unitDiskExactDirichletData
        unitDiskExactNeumannData α).im = 0 := by
  let αStar : LInftyDomain unitDisk2D := unitDiskConstCoeff 1
  have hαStar_mem : αStar ∈ unitDiskConstAdmissibleSet := ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hposStar : IsPosCoeff unitDisk2D αStar :=
    ⟨1, one_pos, (unitDiskConstCoeff_ae_eq 1).mono fun _ hx ↦ by rw [hx]⟩
  refine ⟨αStar, ⟨hαStar_mem, ((isCauchySolution_iff_forwardMap_im_eq_zero
      Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D coeffAssumption_unitDisk2D
      hposStar unitDiskExactState).mp unitDisk_isCauchySolution_one).2⟩, ?_⟩
  rintro α ⟨⟨γ, hγ, rfl⟩, him0⟩
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hposα : IsPosCoeff unitDisk2D (unitDiskConstCoeff γ) :=
    ⟨γ, hγ_pos, (unitDiskConstCoeff_ae_eq γ).mono fun _ hx ↦ by rw [hx]⟩
  set u : RealH1 unitDisk2D :=
    (forwardMap Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      coeffAssumption_unitDisk2D unitDiskExactSource unitDiskExactDirichletData
      unitDiskExactNeumannData (unitDiskConstCoeff γ)).re
  have hcauchy : IsCauchySolution Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      0 unitDiskReactionCoeff (unitDiskConstCoeff γ) unitDiskExactSource
      unitDiskExactDirichletData unitDiskExactNeumannData u :=
    (isCauchySolution_iff_forwardMap_im_eq_zero Nat.zero_lt_two
      isBoundedLipschitzDomain_unitDisk2D coeffAssumption_unitDisk2D hposα u).mpr ⟨rfl, him0⟩
  have hu_eq : u = unitDiskExactState := unitDisk_cauchy_eq_exactState hγ_pos hcauchy
  have htest := hcauchy.1 unitDiskExactState
  rw [hu_eq, ellipticRealForm_apply, diffusionRealForm_unitDiskExactState γ unitDiskExactState,
    convectionRealForm_zero_unitDisk, reactionRealForm_unitDiskExactState unitDiskExactState,
    unitDiskExactNeumannData_apply unitDiskExactState] at htest
  have hmul : (γ - 1) *
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.W1p.gradient unitDiskExactState x) 0 = 0 := by linarith
  have hγ1 : γ = 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp hmul).resolve_right unitDisk_integral_gradient_exactState_pos.ne')
  rw [hγ1]

/-- **Intended-domain joint non-vacuity theorem on `unitDisk2D = B(0, 1) ⊂ ℝ²`**: on the same
bounded Lipschitz domain `Ω = B(0, 1) ⊂ ℝ²`, Assumption 2.2 (`CoeffAssumption`), Assumption 2.9
(`IsAdmissibleSubset` with non-singleton closed convex finite-dimensional
`unitDiskConstAdmissibleSet`), and Assumption 3.1 (`∃! α ∈ 𝒦, (forwardMap ... α).im = 0`) hold
**simultaneously**. -/
theorem unitDisk2D_joint_nonvacuity_witness :
    0 < (2 : ℕ) ∧
    IsBoundedLipschitzDomain (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) ∧
    CoeffAssumption Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
      (1 / 4 : ℝ) (0 : W1InftyVec unitDisk2D) unitDiskReactionCoeff ∧
    IsAdmissibleSubset unitDisk2D (1 / 4) 2 unitDiskConstAdmissibleSet ∧
    (∃ α₁ ∈ unitDiskConstAdmissibleSet, ∃ α₂ ∈ unitDiskConstAdmissibleSet, α₁ ≠ α₂) ∧
    (∃! α ∈ unitDiskConstAdmissibleSet,
      (forwardMap Nat.zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        coeffAssumption_unitDisk2D unitDiskExactSource unitDiskExactDirichletData
        unitDiskExactNeumannData α).im = 0) := by
  obtain ⟨h1, h2, _, hne⟩ := unitDiskConstAdmissibleSet_nontrivial
  exact ⟨Nat.zero_lt_two, isBoundedLipschitzDomain_unitDisk2D, coeffAssumption_unitDisk2D,
    isAdmissibleSubset_unitDiskConstAdmissibleSet, ⟨_, h1, _, h2, hne⟩,
    existsUnique_unitDisk_exact_cauchy⟩

/-- Quadratic `H¹`-functional `J(α) = (1/2) ‖α - 1‖_{1,Ω}²` on `RealH1 unitDisk2D`, simultaneously
satisfying Proposition 4.4 (`L²`-strong monotonicity on finite-dimensional `counterexampleSet`)
and Remark 4.3 (global `H¹`-strong monotonicity and Lipschitz gradient on `counterexampleSet`). -/
@[expose] def unitDiskH1QuadraticFunctional (α : RealH1 unitDisk2D) : ℝ :=
  (1 / 2 : ℝ) * ‖α - oneUnitDisk‖ ^ 2

private theorem hasFDerivAt_unitDiskH1QuadraticFunctional (α : RealH1 unitDisk2D) :
    HasFDerivAt unitDiskH1QuadraticFunctional (innerSL ℝ (α - oneUnitDisk)) α := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hdiff : unitDiskH1QuadraticFunctional (α + h) - unitDiskH1QuadraticFunctional α -
      innerSL ℝ (α - oneUnitDisk) h = (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    simp only [unitDiskH1QuadraticFunctional, innerSL_apply_apply]
    have hrew : α + h - oneUnitDisk = (α - oneUnitDisk) + h := by abel
    rw [hrew, norm_add_sq_real]; ring
  rw [hdiff, Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg h]

private theorem sobolevGrad_unitDiskH1QuadraticFunctional (α : RealH1 unitDisk2D) :
    sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional α) = α - oneUnitDisk := by
  symm
  refine sobolevGrad_unique one_pos (fderiv ℝ unitDiskH1QuadraticFunctional α) fun φ ↦ ?_
  rw [weightedH1Form_one_eq_inner, (hasFDerivAt_unitDiskH1QuadraticFunctional α).fderiv,
    innerSL_apply_apply]

/-- `counterexampleSet` is nonempty. -/
theorem counterexampleSet_nonempty : counterexampleSet.Nonempty :=
  proposition_4_1_unsquared_counterexample.1

/-- `counterexampleSet` is closed in `RealH1 unitDisk2D`. -/
theorem isClosed_counterexampleSet : IsClosed counterexampleSet :=
  proposition_4_1_unsquared_counterexample.2.1

/-- `counterexampleSet` is convex in `RealH1 unitDisk2D`. -/
theorem convex_counterexampleSet : Convex ℝ counterexampleSet :=
  proposition_4_1_unsquared_counterexample.2.2.1

/-- **Section 4 joint non-vacuity witness on `unitDisk2D`**: `unitDiskH1QuadraticFunctional`
simultaneously satisfies all hypotheses of Proposition 4.4 (`proposition_4_4_strong_monotonicity`)
and Remark 4.3 (`remark_4_3_projected_linear_convergence`) on `counterexampleSet`, with linear
convergence rate `(1 / 2)^k` at step size `t = 1 / 2`. -/
theorem unitDisk2D_section4_strongMonotone_witness :
    (∃ C_K : ℝ, 0 < C_K ∧ ∀ α₁ ∈ counterexampleSet, ∀ α₂ ∈ counterexampleSet,
      (1 / C_K) * ‖α₁ - α₂‖ ^ 2 ≤
        weightedH1Form 1
          (sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional α₁) -
            sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional α₂)) (α₁ - α₂)) ∧
    (∀ α₀ : RealH1 unitDisk2D,
      ∃! αStar : RealH1 unitDisk2D,
        αStar ∈ counterexampleSet ∧
        (∀ α ∈ counterexampleSet,
          unitDiskH1QuadraticFunctional αStar ≤ unitDiskH1QuadraticFunctional α) ∧
        ∀ k : ℕ,
          ‖projectedSobolevGradIter counterexampleSet_nonempty isClosed_counterexampleSet
            convex_counterexampleSet one_pos unitDiskH1QuadraticFunctional
            (fun _ ↦ (1 / 2 : ℝ)) α₀ k - αStar‖ ≤
            (1 - (1 / 2 : ℝ) * 1) ^ k * ‖α₀ - αStar‖) := by
  have hKfin : FiniteDimensional ℝ (Submodule.span ℝ counterexampleSet) :=
    proposition_4_1_unsquared_counterexample.2.2.2.1
  have hdiff : Differentiable ℝ unitDiskH1QuadraticFunctional := fun α ↦
    (hasFDerivAt_unitDiskH1QuadraticFunctional α).differentiableAt
  have hmono_l2 : ∀ α₁ ∈ counterexampleSet, ∀ α₂ ∈ counterexampleSet,
      (1 : ℝ) * ‖TauCeti.W1p.value (α₁ - α₂)‖ ^ 2 ≤
        fderiv ℝ unitDiskH1QuadraticFunctional α₁ (α₁ - α₂) -
          fderiv ℝ unitDiskH1QuadraticFunctional α₂ (α₁ - α₂) := fun α₁ _ α₂ _ ↦ by
    rw [(hasFDerivAt_unitDiskH1QuadraticFunctional α₁).fderiv,
      (hasFDerivAt_unitDiskH1QuadraticFunctional α₂).fderiv,
      innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left]
    have hsub : (α₁ - oneUnitDisk) - (α₂ - oneUnitDisk) = α₁ - α₂ := by abel
    rw [hsub, real_inner_self_eq_norm_sq, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le (α₁ - α₂)) 2
  obtain ⟨C_K, hCKpos, hprop44⟩ := proposition_4_4_strong_monotonicity hKfin
  have hmono_global : ∀ u v : RealH1 unitDisk2D,
      (1 : ℝ) * ‖u - v‖ ^ 2 ≤
        ⟪sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional u) -
          sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional v), u - v⟫_ℝ := fun u v ↦ by
    rw [sobolevGrad_unitDiskH1QuadraticFunctional, sobolevGrad_unitDiskH1QuadraticFunctional]
    have hsub : (u - oneUnitDisk) - (v - oneUnitDisk) = u - v := by abel
    rw [hsub, real_inner_self_eq_norm_sq, one_mul]
  have hlip_global : ∀ u v : RealH1 unitDisk2D,
      ‖sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional u) -
        sobolevGrad one_pos (fderiv ℝ unitDiskH1QuadraticFunctional v)‖ ≤
        (1 : ℝ) * ‖u - v‖ := fun u v ↦ by
    rw [sobolevGrad_unitDiskH1QuadraticFunctional, sobolevGrad_unitDiskH1QuadraticFunctional]
    have hsub : (u - oneUnitDisk) - (v - oneUnitDisk) = u - v := by abel
    rw [hsub, one_mul]
  refine ⟨⟨C_K, hCKpos, fun α₁ hα₁ α₂ hα₂ ↦
    (hprop44 one_pos zero_lt_one (fun α _ ↦ hdiff α) hmono_l2 α₁ hα₁ α₂ hα₂).1⟩, fun α₀ ↦ ?_⟩
  exact remark_4_3_projected_linear_convergence counterexampleSet_nonempty
    isClosed_counterexampleSet convex_counterexampleSet hdiff one_pos one_pos
    (by norm_num) (by norm_num) hmono_global hlip_global α₀

end UnitDiskWitnesses

end Papers.arxiv_2602_01656

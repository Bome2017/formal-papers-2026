module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.TemperedPointSupport
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2610_36957.TemperedScalarConv

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Auxiliary Lemmas for the Alesker–Artstein-Avidan–Milman Characterization

This module provides distributional support, Schwartz bump, tempered-convolution, and
multi-index lexicographic-order lemmas used in `CitedAleskerCore.lean` and `CitedClassical.lean`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.schwartz_coe_injective`,
  `Papers.arxiv_2610_36957.delta_injective`: injectivity of `𝓢(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)` and `delta`.
* `Papers.arxiv_2610_36957.ballBumpSchwartz`,
  `Papers.arxiv_2610_36957.ballBumpSchwartz_apply`: smooth Schwartz ball bump functions.
* `Papers.arxiv_2610_36957.eq_zero_of_forall_smulLeftCLM_eq_zero`,
  `Papers.arxiv_2610_36957.eq_zero_of_forall_temperedConv_eq_zero`: annihilator principles.
* `Papers.arxiv_2610_36957.temperedConv_delta_eq`,
  `Papers.arxiv_2610_36957.temperedConv_oneDist`,
  `Papers.arxiv_2610_36957.temperedConv_multiIndexDeriv_delta`: convolutions with `delta`,
  the Lebesgue constant distribution, and derivatives of `delta`.
* `Papers.arxiv_2610_36957.lexLe`, `lexLe_iff`, `lexLe_*`, `exists_lexMax`: lexicographic order
  on multi-indices `Fin n → ℕ`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1): Section 1, supporting
  lemmas for `th: 1.2` (`L62-68`) and `th: alesker` (`L53-60`).
-/

public section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Convolution FourierTransform RealInnerProductSpace SchwartzMap
  Topology

namespace Papers.arxiv_2610_36957

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section AleskerLemmas

/-- Injectivity of the canonical embedding `𝓢(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)`. -/
theorem schwartz_coe_injective {n : ℕ} :
    Function.Injective
      (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
  intro f g hfg
  have hsub : (((f - g : 𝓢(Euc n, ℂ)) : Lp ℂ 2 (volume : Measure (Euc n))) : 𝓢'(Euc n, ℂ)) =
      0 := by
    rw [MeasureTheory.Lp.toTemperedDistribution_toLp_eq]
    change ((f - g : 𝓢(Euc n, ℂ)) : 𝓢'(Euc n, ℂ)) = 0
    rw [map_sub]; exact sub_eq_zero.mpr hfg
  have hlp0 : ((f - g : 𝓢(Euc n, ℂ)) : Lp ℂ 2 (volume : Measure (Euc n))) = 0 := by
    have hmem : ((f - g : 𝓢(Euc n, ℂ)) : Lp ℂ 2 (volume : Measure (Euc n))) ∈
        LinearMap.ker (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2).toLinearMap := hsub
    rwa [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot] at hmem
  have hae : ((f - g : 𝓢(Euc n, ℂ)) : Euc n → ℂ) =ᵐ[volume] 0 :=
    (SchwartzMap.coeFn_toLp (f - g) 2 volume).symm.trans (hlp0 ▸ Lp.coeFn_zero ℂ 2 volume)
  ext x
  exact sub_eq_zero.mp (congrFun ((Continuous.ae_eq_iff_eq volume (f - g).continuous
    continuous_zero).mp hae) x)

/-- Injectivity of the Dirac delta distribution map `x ↦ TemperedDistribution.delta x`. -/
theorem delta_injective {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : TemperedDistribution.delta x = TemperedDistribution.delta y) : x = y := by
  have hs := congrArg (fun u : 𝓢'(Euc n, ℂ) ↦ Distribution.dsupport u) h
  simp only [Distribution.TemperedDistribution.dsupport_delta] at hs
  exact Set.singleton_eq_singleton_iff.mp hs

/-- Smooth Schwartz bump function centered at `c` equal to `1` on `closedBall c r` and supported
in `ball c R`. -/
noncomputable def ballBumpSchwartz {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let b : ContDiffBump c := ⟨r, R, hr, hrR⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    ((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp b.contDiff)

/-- Pointwise evaluation of `ballBumpSchwartz`. -/
@[simp, grind =]
theorem ballBumpSchwartz_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r R : ℝ)
    {hr : 0 < r} {hrR : r < R} (x : EuclideanSpace ℝ (Fin n)) :
    ballBumpSchwartz c r R hr hrR x = ((⟨r, R, hr, hrR⟩ : ContDiffBump c) x : ℂ) := by
  rfl

/-- A tempered distribution annihilated by pointwise multiplication with every Schwartz function is
zero. -/
theorem eq_zero_of_forall_smulLeftCLM_eq_zero {n : ℕ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      TemperedDistribution.smulLeftCLM ℂ (g : EuclideanSpace ℝ (Fin n) → ℂ) u = 0) :
    u = 0 := by
  ext φ
  let b : ContDiffBump (0 : Euc n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have htend := (u.continuous.tendsto φ).comp
    (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow b φ)
  have hev : ∀ N : ℕ, u (SchwartzMap.smulLeftCLM ℂ
      (fun ξ ↦ (b (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) φ) = 0 := by
    intro N
    let gN_fun : Euc n → ℂ := fun ξ ↦ (b (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)
    have hc : (((2 : ℝ) ^ N)⁻¹ : ℝ) ≠ 0 := by positivity
    have hsupp : HasCompactSupport gN_fun :=
      (b.hasCompactSupport.comp_left Complex.ofReal_zero).comp_smul hc
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) gN_fun :=
      ((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp b.contDiff).comp
        (contDiff_id.const_smul (((2 : ℝ) ^ N)⁻¹))
    let gN : 𝓢(Euc n, ℂ) := hsupp.toSchwartzMap hsmooth
    have h0 := congrArg (fun v : 𝓢'(Euc n, ℂ) ↦ v φ) (hu gN)
    rw [TemperedDistribution.smulLeftCLM_apply_apply] at h0
    exact h0
  have htend0 : Tendsto (fun N : ℕ ↦ u (SchwartzMap.smulLeftCLM ℂ
      (fun ξ ↦ (b (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) φ)) atTop (𝓝 0) := by
    simp [hev]
  exact tendsto_nhds_unique htend htend0

/-- A tempered distribution annihilated by convolution with every Schwartz function is zero. -/
theorem eq_zero_of_forall_temperedConv_eq_zero {n : ℕ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), temperedConv u g = 0) : u = 0 := by
  have h𝓕u : (𝓕 u : 𝓢'(Euc n, ℂ)) = 0 := by
    refine eq_zero_of_forall_smulLeftCLM_eq_zero fun k ↦ ?_
    have hk : k = (𝓕 (𝓕⁻ k : 𝓢(Euc n, ℂ)) : 𝓢(Euc n, ℂ)) :=
      (FourierTransform.fourier_fourierInv_eq k).symm
    rw [hk, ← fourier_temperedConv, hu (𝓕⁻ k), FourierTransform.fourier_zero]
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢'(Euc n, ℂ)) u, h𝓕u,
    FourierTransform.fourierInv_zero]

/-- Convolution of a Dirac delta distribution at `a` with a Schwartz function `g` gives the
translated Schwartz function `x ↦ g (x - a)`. -/
theorem temperedConv_delta_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv (TemperedDistribution.delta a) g = ((g.compSubConstCLM ℂ a) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  ext φ
  rw [temperedConv_apply, TemperedDistribution.delta_apply, SchwartzMap.convolution_apply,
    SchwartzMap.coe_apply]
  have hlhs : ((scalarReflect g : Euc n → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
      (φ : Euc n → ℂ)) a = ∫ y, g (-y) * φ (a - y) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [scalarReflect_apply])
  rw [hlhs, ← MeasureTheory.integral_sub_left_eq_self _ volume a]
  change (∫ x, g (-(a - x)) * φ (a - (a - x))) = ∫ x, φ x * g (x - a)
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [sub_sub_cancel, mul_comm])

/-- Convolution of the Lebesgue constant distribution with a Schwartz function `g` scales it by
`∫ u, g u`. -/
theorem temperedConv_oneDist {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv (volume : Measure (EuclideanSpace ℝ (Fin n))).toTemperedDistribution g =
      (∫ u : EuclideanSpace ℝ (Fin n), g u) •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toTemperedDistribution := by
  ext φ
  simp only [temperedConv_apply, MeasureTheory.Measure.toTemperedDistribution_apply, smul_apply]
  have hcongr : (∫ u : Euc n, SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (scalarReflect g) φ u) =
      ∫ u : Euc n, ((scalarReflect g : Euc n → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
        (φ : Euc n → ℂ)) u :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ SchwartzMap.convolution_apply _ _ _ u)
  rw [hcongr, MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (scalarReflect g).integrable φ.integrable,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 1
  have href : (∫ u : Euc n, (scalarReflect g : Euc n → ℂ) u) = ∫ u : Euc n, g (-u) :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ scalarReflect_apply g u)
  rw [href]
  exact MeasureTheory.integral_neg_eq_self (fun u : Euc n ↦ g u) volume

/-- Convolution of a multi-index derivative of `delta a` with a Schwartz function `g` yields the
translated multi-index derivative of `g`. -/
theorem temperedConv_multiIndexDeriv_delta {n : ℕ} (α : Fin n → ℕ)
    (a : EuclideanSpace ℝ (Fin n)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedConv (TemperedDistribution.multiIndexDeriv α (TemperedDistribution.delta a)) g =
      (((SchwartzMap.multiIndexDeriv α g).compSubConstCLM ℂ a) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  have hline : ∀ (m : Euc n) (u : 𝓢'(Euc n, ℂ)),
      temperedConv (∂_{m} u) g = ∂_{m} (temperedConv u g) := by
    intro m u
    have h := congrArg (fun w : 𝓢'(Euc n, ℂ) ↦ (𝓕⁻ w : 𝓢'(Euc n, ℂ))) (calc
      (𝓕 (temperedConv (∂_{m} u) g) : 𝓢'(Euc n, ℂ))
          = TemperedDistribution.smulLeftCLM ℂ ((𝓕 g : 𝓢(Euc n, ℂ)) : Euc n → ℂ)
              ((2 * Real.pi * Complex.I) •
                TemperedDistribution.smulLeftCLM ℂ (inner ℝ · m) (𝓕 u)) := by
            rw [fourier_temperedConv, TemperedDistribution.fourier_lineDerivOp_eq]
      _ = (2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (inner ℝ · m)
            (TemperedDistribution.smulLeftCLM ℂ ((𝓕 g : 𝓢(Euc n, ℂ)) : Euc n → ℂ) (𝓕 u)) := by
            rw [map_smul, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop)
              (𝓕 g : 𝓢(Euc n, ℂ)).hasTemperateGrowth,
              TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
                (𝓕 g : 𝓢(Euc n, ℂ)).hasTemperateGrowth (by fun_prop),
              mul_comm (fun x : Euc n ↦ ((⟪x, m⟫ : ℝ) : ℂ)) _]
      _ = 𝓕 (∂_{m} (temperedConv u g)) := by
            rw [← fourier_temperedConv, ← TemperedDistribution.fourier_lineDerivOp_eq])
    simpa [FourierTransform.fourierInv_fourier_eq] using h
  have hiter_conv : ∀ (m : Euc n) (k : ℕ) (u : 𝓢'(Euc n, ℂ)),
      temperedConv ((LineDeriv.lineDerivOp m)^[k] u) g =
        (LineDeriv.lineDerivOp m)^[k] (temperedConv u g) := by
    intro m k u
    induction k generalizing u with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hline, ih, Function.iterate_succ_apply']
  have hiter_coe : ∀ (m : Euc n) (k : ℕ) (h : 𝓢(Euc n, ℂ)),
      (LineDeriv.lineDerivOp m)^[k] (h : 𝓢'(Euc n, ℂ)) =
        (((LineDeriv.lineDerivOp m)^[k] h : 𝓢(Euc n, ℂ)) : 𝓢'(Euc n, ℂ)) := by
    intro m k h
    induction k generalizing h with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq _ m
  have hfold1 : ∀ (d : ℕ) (v : Fin d → Euc n) (β : Fin d → ℕ) (u : 𝓢'(Euc n, ℂ)),
      temperedConv (Fin.foldr d (fun j S ↦ (LineDeriv.lineDerivOp (v j))^[β j] S) u) g =
        Fin.foldr d (fun j S ↦ (LineDeriv.lineDerivOp (v j))^[β j] S) (temperedConv u g) := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro v β u; simp only [Fin.foldr_succ]
      rw [hiter_conv, ih (fun i ↦ v i.succ) (fun i ↦ β i.succ) u]
  have hfold2 : ∀ (d : ℕ) (v : Fin d → Euc n) (β : Fin d → ℕ) (h : 𝓢(Euc n, ℂ)),
      Fin.foldr d (fun j S ↦ (LineDeriv.lineDerivOp (v j))^[β j] S) (h : 𝓢'(Euc n, ℂ)) =
        ((Fin.foldr d (fun j S ↦ (LineDeriv.lineDerivOp (v j))^[β j] S) h : 𝓢(Euc n, ℂ)) :
          𝓢'(Euc n, ℂ)) := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro v β h; simp only [Fin.foldr_succ]
      rw [ih (fun i ↦ v i.succ) (fun i ↦ β i.succ) h, hiter_coe]
  rw [TemperedDistribution.multiIndexDeriv_apply, hfold1, temperedConv_delta_eq, hfold2,
    ← SchwartzMap.multiIndexDeriv_apply, SchwartzMap.multiIndexDeriv_compSubConstCLM]

/-- Lexicographic order `α ≤ β` on multi-indices `Fin n → ℕ`. -/
def lexLe {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  α = β ∨ ∃ j : Fin n, (∀ i : Fin n, i < j → α i = β i) ∧ α j < β j

/-- Definitional characterization of `lexLe`. -/
theorem lexLe_iff {n : ℕ} (α β : Fin n → ℕ) :
    lexLe α β ↔ α = β ∨ ∃ j : Fin n, (∀ i : Fin n, i < j → α i = β i) ∧ α j < β j := by
  rfl

/-- Antisymmetry of `lexLe`. -/
theorem lexLe_antisymm {n : ℕ} {α β : Fin n → ℕ} (h₁ : lexLe α β) (h₂ : lexLe β α) :
    α = β := by
  rcases h₁ with rfl | ⟨j₁, hj₁, hlt₁⟩
  · rfl
  · rcases h₂ with rfl | ⟨j₂, hj₂, hlt₂⟩
    · rfl
    · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact absurd (hj₂ j₁ hlt ▸ hlt₁) (lt_irrefl _)
      · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
      · exact absurd (hj₁ j₂ hgt ▸ hlt₂) (lt_irrefl _)

/-- Transitivity of `lexLe`. -/
theorem lexLe_trans {n : ℕ} {α β γ : Fin n → ℕ} (h₁ : lexLe α β) (h₂ : lexLe β γ) :
    lexLe α γ := by
  rcases h₁ with rfl | ⟨j₁, hj₁, hlt₁⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨j₂, hj₂, hlt₂⟩
    · exact Or.inr ⟨j₁, hj₁, hlt₁⟩
    · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact Or.inr ⟨j₁, fun i hi ↦ (hj₁ i hi).trans (hj₂ i (lt_trans hi hlt)),
          hj₂ j₁ hlt ▸ hlt₁⟩
      · exact Or.inr ⟨j₁, fun i hi ↦ (hj₁ i hi).trans (hj₂ i hi), lt_trans hlt₁ hlt₂⟩
      · exact Or.inr ⟨j₂, fun i hi ↦ (hj₁ i (lt_trans hi hgt)).trans (hj₂ i hi),
          (hj₁ j₂ hgt).symm ▸ hlt₂⟩

/-- Totality of `lexLe`. -/
theorem lexLe_total {n : ℕ} (α β : Fin n → ℕ) : lexLe α β ∨ lexLe β α := by
  classical
  by_cases h : α = β
  · exact Or.inl (Or.inl h)
  · have hne : (Finset.univ.filter fun j : Fin n ↦ α j ≠ β j).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply h; ext j
      by_contra hj
      exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    let j₀ := (Finset.univ.filter fun j : Fin n ↦ α j ≠ β j).min' hne
    have hj₀ : α j₀ ≠ β j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmin : ∀ i : Fin n, i < j₀ → α i = β i := fun i hi ↦ by
      by_contra hne_i
      exact not_le_of_gt hi
        (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩))
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact Or.inl (Or.inr ⟨j₀, hmin, hlt⟩)
    · exact Or.inr (Or.inr ⟨j₀, fun i hi ↦ (hmin i hi).symm, hgt⟩)

/-- Every nonempty finite set of multi-indices has a lexicographic maximum under `lexLe`. -/
theorem exists_lexMax {n : ℕ} {s : Finset (Fin n → ℕ)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ α ∈ s, lexLe α m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun α hα ↦
        (Finset.mem_singleton.mp hα) ▸ Or.inl rfl⟩
    · obtain ⟨m, hm, hmax⟩ := ih hne
      rcases lexLe_total a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun α hα ↦ ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hαt
        · exact ham
        · exact hmax _ hαt
      · refine ⟨a, Finset.mem_insert_self a t, fun α hα ↦ ?_⟩
        rcases Finset.mem_insert.mp hα with rfl | hαt
        · exact Or.inl rfl
        · exact lexLe_trans (hmax _ hαt) hma

/-- Additivity of `lexLe` and uniqueness of the maximal sum `α₀ + β₀`. -/
theorem lexLe_add {n : ℕ} {α α₀ β β₀ : Fin n → ℕ}
    (hα : lexLe α α₀) (hβ : lexLe β β₀) :
    lexLe (α + β) (α₀ + β₀) ∧ (α + β = α₀ + β₀ ↔ α = α₀ ∧ β = β₀) := by
  rcases hα with rfl | ⟨j₁, hj₁, hlt₁⟩
  · rcases hβ with rfl | ⟨j₂, hj₂, hlt₂⟩
    · exact ⟨Or.inl rfl, by simp⟩
    · refine ⟨Or.inr ⟨j₂, fun i hi ↦ by simp [hj₂ i hi], by simp [hlt₂]⟩,
        ⟨fun h ↦ ⟨rfl, add_left_cancel h⟩, fun ⟨_, rfl⟩ ↦ rfl⟩⟩
  · rcases hβ with rfl | ⟨j₂, hj₂, hlt₂⟩
    · refine ⟨Or.inr ⟨j₁, fun i hi ↦ by simp [hj₁ i hi], by simp [hlt₁]⟩,
        ⟨fun h ↦ ⟨add_right_cancel h, rfl⟩, fun ⟨rfl, _⟩ ↦ rfl⟩⟩
    · let jm := min j₁ j₂
      have hmin_eq : ∀ i : Fin n, i < jm → (α + β) i = (α₀ + β₀) i := fun i hi ↦ by
        simp [hj₁ i (lt_of_lt_of_le hi (min_le_left _ _)),
          hj₂ i (lt_of_lt_of_le hi (min_le_right _ _))]
      have hjm_lt : (α + β) jm < (α₀ + β₀) jm := by
        rcases lt_trichotomy j₁ j₂ with h₁₂ | rfl | h₂₁
        · rw [show jm = j₁ from min_eq_left h₁₂.le]
          have := hj₂ j₁ h₁₂; simp only [Pi.add_apply]; omega
        · rw [show jm = j₁ from min_self j₁]; simp only [Pi.add_apply]; omega
        · rw [show jm = j₂ from min_eq_right h₂₁.le]
          have := hj₁ j₂ h₂₁; simp only [Pi.add_apply]; omega
      refine ⟨Or.inr ⟨jm, hmin_eq, hjm_lt⟩, ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩⟩
      exact absurd (congrFun h jm) (ne_of_lt hjm_lt)

end AleskerLemmas

end Papers.arxiv_2610_36957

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

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Definitions, Canonical Carriers, Forms, and Assumptions for `arxiv-2602.01656`

This module sets up the canonical Sobolev, Lebesgue, and boundary trace spaces, admissible
coefficient sets, Assumption 2.2 (`ass:coefficients`), Assumption 2.9 (`ass:key_assumption`),
real and complex sesquilinear forms (`B`, `B*`), antilinear boundary/source functionals (`l`, `l*`),
weak formulations (Problems 1.1, 2.3, and 2.16), and the modified CCBM and Tikhonov functionals
for Nainggolan, Rabago, and Notsu, *Numerical methods for diffusion coefficient recovery*
(`arXiv:2602.01656v1`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### 1. Canonical Function Spaces and `L^p` Helpers -/

section Spaces

variable {d : ℕ}

/-- Real Hilbert Sobolev space `H¹(Ω; ℝ) := W^{1,2}(Ω)`. -/
abbrev RealH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  TauCeti.W1p volume Ω 2

/-- Complex Hilbert Sobolev space `H¹(Ω; ℂ) := W^{1,2}(Ω; ℂ)`. -/
abbrev ComplexH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  TauCeti.W12Complex volume Ω

/-- Real `L²(Ω)` space on the open domain `Ω`. -/
abbrev L2Domain (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Real `L^∞(Ω)` space on the open domain `Ω`. -/
abbrev LInftyDomain (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Real `L²(Γ)` boundary space with respect to `(d - 1)`-dimensional Euclidean surface measure. -/
abbrev L2Boundary (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Quotient boundary trace space `H^{1/2}(Γ) := W^{1,2}(Ω) ⧸ W^{1,2}_0(Ω)`. -/
abbrev HHalfBoundary (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  TauCeti.PDE.BoundaryTraceSpace Ω

/-- Dual boundary space `H^{-1/2}(Γ) := (H^{1/2}(Γ))^*`. -/
abbrev HNegHalfBoundary (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  StrongDual ℝ (HHalfBoundary Ω)

/-- Convection coefficient space `W^{1,∞}(Ω)^d`. -/
abbrev W1InftyVec (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Fin d → TauCeti.W1p volume Ω ⊤

/-- The Hilbert inner product on `RealH1 Ω` splits as value plus gradient `L²` inner products. -/
theorem inner_realH1_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u v : RealH1 Ω) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by
  change ⟪(u : TauCeti.Sobolev1JetLp volume Ω 2), (v : TauCeti.Sobolev1JetLp volume Ω 2)⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_apply_ae u, TauCeti.W1p.value_apply_ae v,
    TauCeti.W1p.gradient_apply_ae u, TauCeti.W1p.gradient_apply_ae v] with x huv hvv hug hvg
  rw [huv, hvv, hug, hvg, WithLp.prod_inner_apply]
  rfl

/-- Almost-everywhere pointwise norm bound for elements of `Lp E ∞ μ`. -/
theorem ae_norm_le_norm_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hlt : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    have h := Lp.eLpNorm_lt_top f
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at h
    exact h.ne
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  have hnorm : ‖f‖ = (eLpNormEssSup (f : α → E) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  rw [hnorm, ← ENNReal.ofReal_le_iff_le_toReal hlt, ofReal_norm]
  exact hx

/-- Almost-everywhere absolute value bound for real `L^∞` functions. -/
theorem ae_abs_le_norm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, |f x| ≤ ‖f‖ := by
  filter_upwards [ae_norm_le_norm_top f] with x hx
  simpa only [Real.norm_eq_abs] using hx

/-- Upper bound on `‖f‖_{L^∞}` from an a.e. absolute value bound. -/
theorem norm_top_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ ∞ μ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, |f x| ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  refine ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (C := C) ?_)
  filter_upwards [hf] with x hx
  simpa only [Real.norm_eq_abs] using hx

/-- Cauchy--Schwarz integral inequality `∫ ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖` for `L²` functions. -/
theorem integral_norm_mul_norm_le_mul_norm {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (f : Lp E 2 μ) (g : Lp F 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fn : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp _
  let gn : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp _
  have hcs := abs_real_inner_le_norm fn gn
  have hinner : ⟪fn, gn⟫_ℝ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hf hg
    change gn x * fn x = ‖f x‖ * ‖g x‖
    rw [hf, hg, mul_comm]
  have hfn : ‖fn‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]
  have hgn : ‖gn‖ = ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable g)]
  rw [hinner, hfn, hgn] at hcs
  exact (le_abs_self _).trans hcs

/-- Every bounded Lipschitz domain is bounded and has finite Lebesgue volume. -/
theorem isBounded_of_isBoundedLipschitzDomain {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsBoundedLipschitzDomain s) : IsBounded s :=
  (isBoundedLipschitzDomain_iff.mp hs).1

/-- Every bounded Lipschitz domain has finite Lebesgue volume. -/
theorem volume_lt_top_of_isBoundedLipschitzDomain {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsBoundedLipschitzDomain s) : volume s < ⊤ :=
  (isBounded_of_isBoundedLipschitzDomain hs).measure_lt_top

end Spaces

/-! ### 2. Continuous Embedding `L^∞(Ω) →L[ℝ] L²(Ω)` -/

section LInftyToL2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma lInftyToL2_norm_le (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (α : LInftyDomain Ω) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
    ‖(⟨α.1, Lp.antitone (le_top : (2 : ℝ≥0∞) ≤ ⊤) α.2⟩ : L2Domain Ω)‖ ≤
      Real.sqrt (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖α‖ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  let α2 : L2Domain Ω := ⟨α.1, Lp.antitone (le_top : (2 : ℝ≥0∞) ≤ ⊤) α.2⟩
  have hsq : ‖α2‖ ^ 2 ≤
      (Real.sqrt (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖α‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq α2, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hle : (fun x ↦ ‖α2 x‖ ^ 2)
        ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ ‖α‖ ^ 2 := by
      filter_upwards [ae_norm_le_norm_top α] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    calc
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖α2 x‖ ^ 2
        ≤ ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖α‖ ^ 2 :=
          integral_mono_ae ((Lp.memLp α2).norm.integrable_sq) (integrable_const _) hle
      _ = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖α‖ ^ 2 := by simp [Measure.real]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- On a domain of finite Lebesgue measure, `L^∞(Ω)` embeds continuously into `L²(Ω)` with
`‖α‖_{0,Ω} ≤ |Ω|^{1/2} ‖α‖_{∞,Ω}` (`main.tex:652`). -/
def lInftyToL2L (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    LInftyDomain Ω →L[ℝ] L2Domain Ω :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  LinearMap.mkContinuous
    { toFun := fun α ↦ ⟨α.1, Lp.antitone (le_top : (2 : ℝ≥0∞) ≤ ⊤) α.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal)
    (lInftyToL2_norm_le hfin)

/-- `lInftyToL2L` preserves the underlying a.e.-equivalence class. -/
theorem lInftyToL2L_ae_eq (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (α : LInftyDomain Ω) :
    (lInftyToL2L hfin α : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] α :=
  Filter.EventuallyEq.rfl

/-- `lInftyToL2L` is injective. -/
theorem lInftyToL2L_injective (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    Function.Injective (lInftyToL2L hfin) := fun _ _ h ↦
  Lp.ext ((lInftyToL2L_ae_eq hfin _).symm.trans
    ((Lp.ext_iff.mp h).trans (lInftyToL2L_ae_eq hfin _)))

/-- Quantitative norm bound `‖lInftyToL2L hfin α‖ ≤ |Ω|^{1/2} ‖α‖`. -/
theorem norm_lInftyToL2L_le (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (α : LInftyDomain Ω) :
    ‖lInftyToL2L hfin α‖ ≤
      Real.sqrt (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖α‖ :=
  lInftyToL2_norm_le hfin α

end LInftyToL2

/-! ### 3. Admissible Sets `𝒜`, `𝒜̄`, Positive Cone, and Assumption 2.9 -/

section AdmissibleSets

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- The open-box admissible diffusion set
`𝒜 := {α ∈ L^∞(Ω) | αMin < α(x) < αMax a.e. in Ω}` (`main.tex:196`). -/
@[expose] def admissibleSet (αMin αMax : ℝ) : Set (LInftyDomain Ω) :=
  {α | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin < α x ∧ α x < αMax}

/-- The `L^∞(Ω)`-closure `𝒜̄ := closure 𝒜` (`main.tex:198`). -/
@[expose] def admissibleClosure (αMin αMax : ℝ) : Set (LInftyDomain Ω) :=
  closure (admissibleSet Ω αMin αMax)

/-- The closed box `{α ∈ L^∞(Ω) | αMin ≤ α(x) ≤ αMax a.e. in Ω}`. -/
@[expose] def admissibleBox (αMin αMax : ℝ) : Set (LInftyDomain Ω) :=
  {α | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x ∧ α x ≤ αMax}

/-- The closed box `admissibleBox Ω αMin αMax` is closed in `L^∞(Ω)`. -/
theorem isClosed_admissibleBox (αMin αMax : ℝ) :
    IsClosed (admissibleBox Ω αMin αMax) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u α hu hlim
  rw [Metric.tendsto_atTop] at hlim
  have hstep : ∀ n : ℕ, ∃ k : ℕ, ‖u k - α‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨N, hN⟩ := hlim (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨N, by simpa only [dist_eq_norm] using hN N le_rfl⟩
  choose k hk using hstep
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ n : ℕ, (αMin ≤ u (k n) x ∧ u (k n) x ≤ αMax) ∧
        |u (k n) x - α x| ≤ 1 / ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hu (k n), ae_abs_le_norm_top (u (k n) - α),
      Lp.coeFn_sub (u (k n)) α] with x hx hnorm hsub
    refine ⟨hx, ?_⟩
    rw [hsub, Pi.sub_apply] at hnorm
    exact hnorm.trans (hk n).le
  filter_upwards [hall] with x hx
  have hconv : Tendsto (fun n : ℕ ↦ u (k n) x) atTop (𝓝 (α x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact ((hx n).2.trans h1).trans_lt hN
  exact ⟨ge_of_tendsto hconv (Eventually.of_forall fun n ↦ (hx n).1.1),
    le_of_tendsto hconv (Eventually.of_forall fun n ↦ (hx n).1.2)⟩

/-- Whenever `αMin < αMax` and `Ω` has finite volume, the `L^∞`-closure `𝒜̄` equals the closed box
`{α ∈ L^∞(Ω) | αMin ≤ α(x) ≤ αMax a.e. in Ω}`. -/
theorem admissibleClosure_eq_admissibleBox {αMin αMax : ℝ} (hα : αMin < αMax)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    admissibleClosure Ω αMin αMax = admissibleBox Ω αMin αMax := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  apply Set.Subset.antisymm
  · refine closure_minimal (fun α h ↦ ?_) (isClosed_admissibleBox Ω αMin αMax)
    change ∀ᵐ x ∂μ, αMin < α x ∧ α x < αMax at h
    filter_upwards [h] with x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · intro α hαbox
    rw [admissibleClosure, Metric.mem_closure_iff]
    intro ε hε
    let m : ℝ := (αMin + αMax) / 2
    let θ : ℝ := min (1 / 2) (ε / (2 * (αMax - αMin)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let cm : LInftyDomain Ω := Lp.const ∞ μ m
    let β : LInftyDomain Ω := (1 - θ) • α + θ • cm
    refine ⟨β, ?_, ?_⟩
    · filter_upwards [hαbox, Lp.coeFn_add ((1 - θ) • α) (θ • cm),
        Lp.coeFn_smul (1 - θ) α, Lp.coeFn_smul θ cm, Lp.coeFn_const ∞ μ m]
        with x hx hadd hs1 hs2 hc
      dsimp only [β]
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hcx : cm x = m := hc
      rw [hcx]
      constructor <;> dsimp only [m] <;> nlinarith [hx.1, hx.2]
    · rw [dist_eq_norm]
      have hsub : α - β = θ • (α - cm) := by
        dsimp only [β]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hbound : ‖α - cm‖ ≤ αMax - αMin := by
        refine norm_top_le_of_ae_abs_le (by linarith) ?_
        filter_upwards [hαbox, Lp.coeFn_sub α cm, Lp.coeFn_const ∞ μ m] with x hx hs hc
        have hcx : cm x = m := hc
        rw [hs, Pi.sub_apply, hcx, abs_le]
        dsimp only [m]
        constructor <;> linarith [hx.1, hx.2]
      have hθ_le : θ ≤ ε / (2 * (αMax - αMin)) := min_le_right _ _
      calc
        θ * ‖α - cm‖ ≤ (ε / (2 * (αMax - αMin))) * (αMax - αMin) :=
          mul_le_mul hθ_le hbound (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

/-- Membership characterization of `admissibleClosure Ω αMin αMax`. -/
theorem mem_admissibleClosure_iff {αMin αMax : ℝ} (hα : αMin < αMax)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (α : LInftyDomain Ω) :
    α ∈ admissibleClosure Ω αMin αMax ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        αMin ≤ α x ∧ α x ≤ αMax := by
  rw [admissibleClosure_eq_admissibleBox Ω hα hfin]; rfl

/-- `𝒜 ⊆ 𝒜̄`. -/
theorem admissibleSet_subset_admissibleClosure (αMin αMax : ℝ) :
    admissibleSet Ω αMin αMax ⊆ admissibleClosure Ω αMin αMax :=
  subset_closure

/-- Uniformly strictly positive `L^∞(Ω)` diffusion coefficients (the open cone containing `𝒜̄`). -/
@[expose] def IsPosCoeff (α : LInftyDomain Ω) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x

/-- The uniformly positive cone `{α ∈ L^∞(Ω) | ∃ δ > 0, α ≥ δ a.e.}` is open in `L^∞(Ω)`. -/
theorem isOpen_setOf_isPosCoeff : IsOpen {α : LInftyDomain Ω | IsPosCoeff Ω α} := by
  rw [Metric.isOpen_iff]
  rintro α ⟨δ, hδ, hα⟩
  refine ⟨δ / 2, half_pos hδ, fun β hβ ↦ ⟨δ / 2, half_pos hδ, ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hβ
  filter_upwards [hα, ae_abs_le_norm_top (β - α), Lp.coeFn_sub β α] with x hx hnorm hsub
  rw [hsub, Pi.sub_apply, abs_le] at hnorm
  linarith [hnorm.1, hβ]

/-- Every element of `𝒜̄` with `0 < αMin < αMax` satisfies `IsPosCoeff`. -/
theorem isPosCoeff_of_mem_admissibleClosure {αMin αMax : ℝ} (hαMin : 0 < αMin) (hα : αMin < αMax)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {α : LInftyDomain Ω}
    (hmem : α ∈ admissibleClosure Ω αMin αMax) : IsPosCoeff Ω α :=
  ⟨αMin, hαMin, ((mem_admissibleClosure_iff Ω hα hfin α).mp hmem).mono fun _ h ↦ h.1⟩

/-- Every element of `𝒜̄` has `‖α‖ ≤ max |αMin| |αMax|`. -/
theorem norm_le_of_mem_admissibleClosure {αMin αMax : ℝ} (hα : αMin < αMax)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {α : LInftyDomain Ω}
    (hmem : α ∈ admissibleClosure Ω αMin αMax) :
    ‖α‖ ≤ max |αMin| |αMax| := by
  refine norm_top_le_of_ae_abs_le (le_max_of_le_left (abs_nonneg _)) ?_
  filter_upwards [(mem_admissibleClosure_iff Ω hα hfin α).mp hmem] with x hx
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le αMin, le_max_left |αMin| |αMax|, hx.1],
    by linarith [le_abs_self αMax, le_max_right |αMin| |αMax|, hx.2]⟩

/-- **Assumption 2.9 (`ass:key_assumption`)**: `𝒦 ⊆ 𝒜̄` is nonempty, closed, convex, and
finite-dimensional (contained in a finite-dimensional real subspace of `L^∞(Ω)`). -/
@[expose] def IsAdmissibleSubset (αMin αMax : ℝ) (K : Set (LInftyDomain Ω)) : Prop :=
  K.Nonempty ∧ K ⊆ admissibleClosure Ω αMin αMax ∧ IsClosed K ∧ Convex ℝ K ∧
    FiniteDimensional ℝ (Submodule.span ℝ K)

/-- Any nonempty closed convex finite-dimensional subset of `𝒜` satisfies `IsAdmissibleSubset`. -/
theorem isAdmissibleSubset_of_subset_admissibleSet {αMin αMax : ℝ} {K : Set (LInftyDomain Ω)}
    (hne : K.Nonempty) (hsub : K ⊆ admissibleSet Ω αMin αMax) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hfin : FiniteDimensional ℝ (Submodule.span ℝ K)) :
    IsAdmissibleSubset Ω αMin αMax K :=
  ⟨hne, hsub.trans (admissibleSet_subset_admissibleClosure Ω αMin αMax), hclosed, hconv, hfin⟩

/-- Any admissible subset `𝒦 ⊆ 𝒜̄` is bounded in `L^∞(Ω)`. -/
theorem IsAdmissibleSubset.isBounded {αMin αMax : ℝ} {K : Set (LInftyDomain Ω)}
    (hα : αMin < αMax) (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hK : IsAdmissibleSubset Ω αMin αMax K) : IsBounded K := by
  rw [isBounded_iff_forall_norm_le]
  exact ⟨max |αMin| |αMax|, fun α hαK ↦
    norm_le_of_mem_admissibleClosure Ω hα hfin (hK.2.1 hαK)⟩

/-- Any admissible subset `𝒦` is compact in `L^∞(Ω)` (`main.tex:1155`). -/
theorem IsAdmissibleSubset.isCompact {αMin αMax : ℝ} {K : Set (LInftyDomain Ω)}
    (hα : αMin < αMax) (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hK : IsAdmissibleSubset Ω αMin αMax K) : IsCompact K := by
  have : FiniteDimensional ℝ (Submodule.span ℝ K) := hK.2.2.2.2
  let S := Submodule.span ℝ K
  let K' : Set S := ((↑) : S → LInftyDomain Ω) ⁻¹' K
  have hK'closed : IsClosed K' := hK.2.2.1.preimage continuous_subtype_val
  have hK'bdd : IsBounded K' := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨max |αMin| |αMax|, fun α hαK ↦
      norm_le_of_mem_admissibleClosure Ω hα hfin (hK.2.1 hαK)⟩
  have hK'cpt : IsCompact K' := isCompact_of_isClosed_isBounded hK'closed hK'bdd
  have himg : ((↑) : S → LInftyDomain Ω) '' K' = K := by
    ext α
    constructor
    · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
    · intro hαK; exact ⟨⟨α, Submodule.subset_span hαK⟩, hαK, rfl⟩
  rw [← himg]
  exact hK'cpt.image continuous_subtype_val

/-- **Finite-dimensional norm equivalence (`main.tex:883`)**: on `span ℝ 𝒦`, there exists `K₀ > 0`
such that `K₀ * ‖β‖_{L^∞} ≤ ‖β‖_{L²}` for all `β ∈ span ℝ 𝒦`. -/
theorem IsAdmissibleSubset.exists_norm_l2_ge_mul_lInfty {αMin αMax : ℝ} {K : Set (LInftyDomain Ω)}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hK : IsAdmissibleSubset Ω αMin αMax K) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ β ∈ Submodule.span ℝ K,
      K₀ * ‖β‖ ≤ ‖lInftyToL2L hfin β‖ := by
  have : FiniteDimensional ℝ (Submodule.span ℝ K) := hK.2.2.2.2
  let f : Submodule.span ℝ K →ₗ[ℝ] L2Domain Ω :=
    (lInftyToL2L hfin).toLinearMap.comp (Submodule.span ℝ K).subtype
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact Subtype.ext (lInftyToL2L_injective hfin hxy)
  obtain ⟨C, hCpos, hanti⟩ := f.exists_antilipschitzWith hker
  have hC : (0 : ℝ) < (C : ℝ) := NNReal.coe_pos.mpr hCpos
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hC, fun β hβ ↦ ?_⟩
  have hdist := hanti.le_mul_dist ⟨β, hβ⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hdist
  rw [inv_mul_le_iff₀ hC]
  exact hdist

end AdmissibleSets

/-! ### 4. Boundary Trace Quotient, Dual Embedding, and Assumption 2.2 -/

section BoundaryAndCoefficients

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Continuous linear injection `H^{1/2}(Γ) →L[ℝ] L²(Γ)` factoring `frontierTraceEuclidL`
through the quotient `BoundaryTraceSpace Ω`. -/
def traceQuotToL2L : HHalfBoundary Ω →L[ℝ] L2Boundary Ω :=
  (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.liftQL
    (TauCeti.PDE.frontierTraceEuclidL hd hΩ)
    (by
      intro u hu
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ u).mp hu)

/-- Evaluation of `traceQuotToL2L` on a quotient trace class. -/
@[simp]
theorem traceQuotToL2L_apply_quot (u : RealH1 Ω) :
    traceQuotToL2L hd hΩ (TauCeti.PDE.boundaryTraceQuotL Ω u) =
      TauCeti.PDE.frontierTraceEuclidL hd hΩ u := by
  simp [traceQuotToL2L, TauCeti.PDE.boundaryTraceQuotL_apply]

/-- Continuous linear Gelfand-triple embedding `L²(Γ) →L[ℝ] H^{-1/2}(Γ)` sending `h ∈ L²(Γ)` to
`φ ↦ ⟪h, traceQuotToL2L φ⟫_{L²(Γ)}` (`main.tex:328-330`). -/
def l2BoundaryToHNegHalfL : L2Boundary Ω →L[ℝ] HNegHalfBoundary Ω :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (innerSL ℝ h).comp (traceQuotToL2L hd hΩ)
      map_add' := fun h₁ h₂ ↦ by
        ext q
        simp
      map_smul' := fun r h ↦ by
        ext q
        simp }
    ‖traceQuotToL2L hd hΩ‖
    (fun h ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun q ↦ ?_
      change |⟪h, traceQuotToL2L hd hΩ q⟫_ℝ| ≤ ‖traceQuotToL2L hd hΩ‖ * ‖h‖ * ‖q‖
      calc
        |⟪h, traceQuotToL2L hd hΩ q⟫_ℝ|
          ≤ ‖h‖ * ‖traceQuotToL2L hd hΩ q‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * (‖traceQuotToL2L hd hΩ‖ * ‖q‖) :=
            mul_le_mul_of_nonneg_left ((traceQuotToL2L hd hΩ).le_opNorm q) (norm_nonneg _)
        _ = ‖traceQuotToL2L hd hΩ‖ * ‖h‖ * ‖q‖ := by ring)

/-- On a trace `boundaryTraceQuotL Ω v`, the Gelfand-triple pairing coincides with the `L²(Γ)`
inner product. -/
@[simp]
theorem l2BoundaryToHNegHalfL_apply_quot (h : L2Boundary Ω) (v : RealH1 Ω) :
    l2BoundaryToHNegHalfL hd hΩ h (TauCeti.PDE.boundaryTraceQuotL Ω v) =
      ⟪h, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ := by
  simp only [l2BoundaryToHNegHalfL, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, innerSL_apply_apply, traceQuotToL2L_apply_quot]

/-- Boundedness of the Gelfand-triple embedding `L²(Γ) →L[ℝ] H^{-1/2}(Γ)`. -/
theorem norm_l2BoundaryToHNegHalfL_apply_le (h : L2Boundary Ω) :
    ‖l2BoundaryToHNegHalfL hd hΩ h‖ ≤ ‖traceQuotToL2L hd hΩ‖ * ‖h‖ := by
  have hop : ‖l2BoundaryToHNegHalfL hd hΩ‖ ≤ ‖traceQuotToL2L hd hΩ‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  exact ((l2BoundaryToHNegHalfL hd hΩ).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg h))

/-- Weak divergence `∇ · b` of a convection vector field `b ∈ W^{1,∞}(Ω)^d`. -/
def convectionDiv (b : W1InftyVec Ω) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ ∑ i : Fin d, TauCeti.W1p.gradient (b i) x i

/-- Pointwise evaluation formula for `convectionDiv`. -/
theorem convectionDiv_apply (b : W1InftyVec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    convectionDiv b x = ∑ i : Fin d, TauCeti.W1p.gradient (b i) x i := by
  rw [convectionDiv]

/-- Boundary trace `b|_Γ` of a convection vector field `b ∈ W^{1,∞}(Ω)^d`. -/
def convectionTrace (b : W1InftyVec Ω) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦
    TauCeti.PDE.frontierTraceEuclidL hd hΩ
      (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) (b i)) x)

/-- Coordinate evaluation formula for `convectionTrace`. -/
theorem convectionTrace_apply_coord (b : W1InftyVec Ω) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
    convectionTrace hd hΩ b x i =
      TauCeti.PDE.frontierTraceEuclidL hd hΩ
        (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) (b i)) x := by
  rw [convectionTrace]

/-- Borel outward unit normal `n` on `∂Ω` (equal to the De Giorgi outer normal on `∂*Ω`). -/
def outwardNormal (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional formula for `outwardNormal`. -/
theorem outwardNormal_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    outwardNormal Ω =
      TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [outwardNormal]

/-- **Assumption 2.2 (`ass:coefficients`)**:
`(A1)` is encoded by `Q ∈ L²(Ω)`, `b ∈ W^{1,∞}(Ω)^d`, `c ∈ L^∞(Ω)`;
`(A2)` `b · n ≥ 0` a.e. on `Γ`;
`(A3)` `c - (1/2) ∇ · b ≥ αMin > 0` a.e. in `Ω`. -/
@[expose] def CoeffAssumption (αMin : ℝ) (b : W1InftyVec Ω) (c : LInftyDomain Ω) : Prop :=
  0 < αMin ∧
  (∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
    0 ≤ ⟪convectionTrace hd hΩ b x, outwardNormal Ω x⟫_ℝ) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    αMin ≤ c x - (1 / 2 : ℝ) * convectionDiv b x)

end BoundaryAndCoefficients

/-! ### 5. Sesquilinear and Conjugate-Linear Lifting Helpers -/

section ComplexLifting

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma norm_sesq_complex_le (A u1 u2 v1 v2 x1 x2 x3 x4 : ℝ)
    (hx1 : |x1| ≤ A * u1 * v1) (hx2 : |x2| ≤ A * u2 * v2)
    (hx3 : |x3| ≤ A * u2 * v1) (hx4 : |x4| ≤ A * u1 * v2) :
    (x1 + x2) ^ 2 + (x3 - x4) ^ 2 ≤
      2 * A ^ 2 * (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
  have sq_le : ∀ x u v : ℝ, |x| ≤ A * u * v → x ^ 2 ≤ A ^ 2 * u ^ 2 * v ^ 2 := fun x u v hx ↦ by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h
    linarith [show (A * u * v) ^ 2 = A ^ 2 * u ^ 2 * v ^ 2 by ring]
  have hs1 := sq_le x1 u1 v1 hx1
  have hs2 := sq_le x2 u2 v2 hx2
  have hs3 := sq_le x3 u2 v1 hx3
  have hs4 := sq_le x4 u1 v2 hx4
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x3 + x4)]

private def sesqOfRealBilinInner (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) (u : ComplexH1 Ω) :
    ComplexH1 Ω →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨a u.re v.re + a u.im v.im, a u.im v.re - a u.re v.im⟩
      map_add' := fun v₁ v₂ ↦ by
        apply Complex.ext <;> simp only [TauCeti.W12Complex.re_add, TauCeti.W12Complex.im_add,
          map_add, Complex.add_re, Complex.add_im] <;> ring
      map_smul' := fun c v ↦ by
        apply Complex.ext <;>
          simp only [TauCeti.W12Complex.re_smul, TauCeti.W12Complex.im_smul, map_sub, map_add,
            map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im] <;> ring }
    (Real.sqrt 2 * ‖a‖ * ‖u‖)
    (fun v ↦ by
      have h1 : |a u.re v.re| ≤ ‖a‖ * ‖u.re‖ * ‖v.re‖ := by
        simpa only [Real.norm_eq_abs] using a.le_opNorm₂ u.re v.re
      have h2 : |a u.im v.im| ≤ ‖a‖ * ‖u.im‖ * ‖v.im‖ := by
        simpa only [Real.norm_eq_abs] using a.le_opNorm₂ u.im v.im
      have h3 : |a u.im v.re| ≤ ‖a‖ * ‖u.im‖ * ‖v.re‖ := by
        simpa only [Real.norm_eq_abs] using a.le_opNorm₂ u.im v.re
      have h4 : |a u.re v.im| ≤ ‖a‖ * ‖u.re‖ * ‖v.im‖ := by
        simpa only [Real.norm_eq_abs] using a.le_opNorm₂ u.re v.im
      have hsq : ‖(⟨a u.re v.re + a u.im v.im, a u.im v.re - a u.re v.im⟩ : ℂ)‖ ^ 2 ≤
          (Real.sqrt 2 * ‖a‖ * ‖u‖ * ‖v‖) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hstep := norm_sesq_complex_le ‖a‖ ‖u.re‖ ‖u.im‖ ‖v.re‖ ‖v.im‖
          (a u.re v.re) (a u.im v.im) (a u.im v.re) (a u.re v.im) h1 h2 h3 h4
        have hrhs : (Real.sqrt 2 * ‖a‖ * ‖u‖ * ‖v‖) ^ 2 =
            2 * ‖a‖ ^ 2 * (‖u.re‖ ^ 2 + ‖u.im‖ ^ 2) * (‖v.re‖ ^ 2 + ‖v.im‖ ^ 2) := by
          rw [← TauCeti.W12Complex.norm_sq_eq u, ← TauCeti.W12Complex.norm_sq_eq v]
          have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          calc
            (Real.sqrt 2 * ‖a‖ * ‖u‖ * ‖v‖) ^ 2
              = Real.sqrt 2 ^ 2 * ‖a‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
            _ = 2 * ‖a‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [h2sq]
        rw [hrhs]
        simpa only [sq] using hstep
      exact le_of_sq_le_sq hsq (by positivity))

private theorem norm_sesqOfRealBilinInner_le (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ)
    (u : ComplexH1 Ω) :
    ‖sesqOfRealBilinInner a u‖ ≤ Real.sqrt 2 * ‖a‖ * ‖u‖ := by
  unfold sesqOfRealBilinInner
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Complex sesquilinear extension of a continuous real bilinear form
`a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ`, linear in the first slot and conjugate-linear in the
second: `B(u, v) = (a u_r v_r + a u_i v_i) + i (a u_i v_r - a u_r v_i)`. -/
@[irreducible]
def sesqOfRealBilin (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) :
    ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := sesqOfRealBilinInner a
      map_add' := fun u₁ u₂ ↦ by
        refine ContinuousLinearMap.ext fun v ↦ Complex.ext ?_ ?_ <;>
          simp only [sesqOfRealBilinInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk, TauCeti.W12Complex.re_add, TauCeti.W12Complex.im_add, map_add,
            FunLike.coe_add, Pi.add_apply, Complex.add_re, Complex.add_im] <;> ring
      map_smul' := fun c u ↦ by
        refine ContinuousLinearMap.ext fun v ↦ Complex.ext ?_ ?_ <;>
          simp only [sesqOfRealBilinInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk, TauCeti.W12Complex.re_smul, TauCeti.W12Complex.im_smul, map_sub,
            map_add, map_smul, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Complex.mul_re, Complex.mul_im] <;> ring }
    (Real.sqrt 2 * ‖a‖)
    (fun u ↦ norm_sesqOfRealBilinInner_le a u)

@[simp]
theorem sesqOfRealBilin_re (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) (u v : ComplexH1 Ω) :
    (sesqOfRealBilin a u v).re = a u.re v.re + a u.im v.im := by
  unfold sesqOfRealBilin; simp [sesqOfRealBilinInner]

@[simp]
theorem sesqOfRealBilin_im (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) (u v : ComplexH1 Ω) :
    (sesqOfRealBilin a u v).im = a u.im v.re - a u.re v.im := by
  unfold sesqOfRealBilin; simp [sesqOfRealBilinInner]

/-- Complex conjugation swaps arguments of `sesqOfRealBilin a` into `sesqOfRealBilin a.flip`. -/
theorem star_sesqOfRealBilin (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) (u v : ComplexH1 Ω) :
    star (sesqOfRealBilin a u v) = sesqOfRealBilin a.flip v u := by
  apply Complex.ext <;> simp

/-- Norm bound `‖sesqOfRealBilin a‖ ≤ √2 * ‖a‖`. -/
theorem norm_sesqOfRealBilin_le (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) :
    ‖sesqOfRealBilin a‖ ≤ Real.sqrt 2 * ‖a‖ := by
  unfold sesqOfRealBilin
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Conjugate-linear extension of a continuous real functional `ℓ : RealH1 Ω →L[ℝ] ℝ` to
`ComplexH1 Ω →L⋆[ℂ] ℂ`, defined by `v ↦ ℓ v_r - i ℓ v_i`. -/
def conjLinearOfReal (ℓ : RealH1 Ω →L[ℝ] ℝ) : ComplexH1 Ω →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨ℓ v.re, -ℓ v.im⟩
      map_add' := fun v₁ v₂ ↦ by
        apply Complex.ext
        · simp only [TauCeti.W12Complex.re_add, map_add, Complex.add_re]
        · simp only [TauCeti.W12Complex.im_add, map_add, Complex.add_im]; ring
      map_smul' := fun c v ↦ by
        apply Complex.ext <;>
          simp only [TauCeti.W12Complex.re_smul, TauCeti.W12Complex.im_smul, map_sub, map_add,
            map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im] <;> ring }
    ‖ℓ‖
    (fun v ↦ by
      have hsq : ‖(⟨ℓ v.re, -ℓ v.im⟩ : ℂ)‖ ^ 2 ≤ (‖ℓ‖ * ‖v‖) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, TauCeti.W12Complex.norm_sq_eq]
        dsimp only
        have h1 : ℓ v.re ^ 2 ≤ (‖ℓ‖ * ‖v.re‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm v.re) 2
        have h2 : ℓ v.im ^ 2 ≤ (‖ℓ‖ * ‖v.im‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm v.im) 2
        nlinarith
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

@[simp]
theorem conjLinearOfReal_re (ℓ : RealH1 Ω →L[ℝ] ℝ) (v : ComplexH1 Ω) :
    (conjLinearOfReal ℓ v).re = ℓ v.re := by
  simp [conjLinearOfReal]

@[simp]
theorem conjLinearOfReal_im (ℓ : RealH1 Ω →L[ℝ] ℝ) (v : ComplexH1 Ω) :
    (conjLinearOfReal ℓ v).im = -ℓ v.im := by
  simp [conjLinearOfReal]

/-- `conjLinearOfReal` preserves the operator norm bound `‖conjLinearOfReal ℓ‖ ≤ ‖ℓ‖`. -/
theorem norm_conjLinearOfReal_le (ℓ : RealH1 Ω →L[ℝ] ℝ) :
    ‖conjLinearOfReal ℓ‖ ≤ ‖ℓ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end ComplexLifting

/-! ### 6. PDE Bilinear Forms, Sesquilinear Forms `B`, `B*`, and Functionals `l`, `l*` -/

section PDEForms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem gradient_smul_eq (r : ℝ) (u : RealH1 Ω) :
    TauCeti.W1p.gradient (r • u) = r • TauCeti.W1p.gradient u := by
  simpa only [TauCeti.W1p.gradientL_apply] using map_smul TauCeti.W1p.gradientL r u

private theorem integrable_diffusion_term (α : LInftyDomain Ω) (u v : RealH1 Ω) :
    Integrable (fun x ↦ α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hin : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    L2.integrable_inner (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
  refine (hin.norm.const_mul ‖α‖).mono'
    ((Lp.aestronglyMeasurable α).mul hin.aestronglyMeasurable) ?_
  filter_upwards [ae_abs_le_norm_top α] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem abs_integral_diffusion_le (α : LInftyDomain Ω) (u v : RealH1 Ω) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ| ≤
      ‖α‖ * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient v‖ := by
  have hle : (fun x ↦ ‖α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ‖)
      ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖α‖ * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
    filter_upwards [ae_abs_le_norm_top α] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) (norm_nonneg α)
  have hprod : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient v)).norm
  calc
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ|
      ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖α‖ * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) :=
        integral_mono_ae (integrable_diffusion_term α u v).norm (hprod.const_mul ‖α‖) hle
    _ = ‖α‖ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖ :=
        integral_const_mul _ _
    _ ≤ ‖α‖ * (‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient v‖) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_mul_norm_le_mul_norm (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v))
          (norm_nonneg α)
    _ = ‖α‖ * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient v‖ := by ring

private def diffusionRealFormInner (α : LInftyDomain Ω) (u : RealH1 Ω) : RealH1 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_diffusion_term α u v₁)
          (integrable_diffusion_term α u v₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient v₁) (TauCeti.W1p.gradient v₂)]
          with x hx
        rw [TauCeti.W1p.gradient_add, hx, Pi.add_apply, inner_add_right, mul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r (TauCeti.W1p.gradient v)] with x hx
        rw [gradient_smul_eq, hx, Pi.smul_apply, real_inner_smul_right]; ring }
    (‖α‖ * ‖TauCeti.W1p.gradient u‖)
    (fun v ↦ (abs_integral_diffusion_le α u v).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v)
        (mul_nonneg (norm_nonneg α) (norm_nonneg _))))

private theorem norm_diffusionRealFormInner_le (α : LInftyDomain Ω) (u : RealH1 Ω) :
    ‖diffusionRealFormInner α u‖ ≤ ‖α‖ * ‖TauCeti.W1p.gradient u‖ := by
  unfold diffusionRealFormInner
  exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg α) (norm_nonneg _)) _

/-- Diffusion bilinear form `(α ∇u, ∇v)_{0,Ω}` on `RealH1 Ω`. -/
def diffusionRealForm (α : LInftyDomain Ω) : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := diffusionRealFormInner α
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [diffusionRealFormInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_add, Pi.add_apply]
        rw [← integral_add (integrable_diffusion_term α u₁ v)
          (integrable_diffusion_term α u₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u₁) (TauCeti.W1p.gradient u₂)]
          with x hx
        rw [TauCeti.W1p.gradient_add, hx, Pi.add_apply, inner_add_left, mul_add]
      map_smul' := fun r u ↦ by
        ext v
        simp only [diffusionRealFormInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r (TauCeti.W1p.gradient u)] with x hx
        rw [gradient_smul_eq, hx, Pi.smul_apply, real_inner_smul_left]; ring }
    ‖α‖
    (fun u ↦
      (norm_diffusionRealFormInner_le α u).trans
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u) (norm_nonneg α)))

/-- Operator norm bound `‖diffusionRealForm α‖ ≤ ‖α‖`. -/
theorem norm_diffusionRealForm_le (α : LInftyDomain Ω) : ‖diffusionRealForm α‖ ≤ ‖α‖ := by
  unfold diffusionRealForm
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg α) _

@[simp]
theorem diffusionRealForm_apply (α : LInftyDomain Ω) (u v : RealH1 Ω) :
    diffusionRealForm α u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        α x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ := by
  simp [diffusionRealForm, diffusionRealFormInner]

/-- Symmetry of the diffusion bilinear form. -/
theorem diffusionRealForm_symm (α : LInftyDomain Ω) (u v : RealH1 Ω) :
    diffusionRealForm α u v = diffusionRealForm α v u := by
  simp only [diffusionRealForm_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- Additivity of `diffusionRealForm` in the coefficient `α`. -/
theorem diffusionRealForm_add (α₁ α₂ : LInftyDomain Ω) (u v : RealH1 Ω) :
    diffusionRealForm (α₁ + α₂) u v =
      diffusionRealForm α₁ u v + diffusionRealForm α₂ u v := by
  simp only [diffusionRealForm_apply]
  rw [← integral_add (integrable_diffusion_term α₁ u v) (integrable_diffusion_term α₂ u v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add α₁ α₂] with x hx
  rw [hx, Pi.add_apply, add_mul]

/-- Subtractivity of `diffusionRealForm` in the coefficient `α`. -/
theorem diffusionRealForm_sub (α₁ α₂ : LInftyDomain Ω) (u v : RealH1 Ω) :
    diffusionRealForm (α₁ - α₂) u v =
      diffusionRealForm α₁ u v - diffusionRealForm α₂ u v := by
  simp only [diffusionRealForm_apply]
  rw [← integral_sub (integrable_diffusion_term α₁ u v) (integrable_diffusion_term α₂ u v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub α₁ α₂] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- Scalar homogeneity of `diffusionRealForm` in `α`. -/
theorem diffusionRealForm_smul (r : ℝ) (α : LInftyDomain Ω) (u v : RealH1 Ω) :
    diffusionRealForm (r • α) u v = r * diffusionRealForm α u v := by
  simp only [diffusionRealForm_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r α] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Sharp gradient-norm bound on `diffusionRealForm`. -/
theorem abs_diffusionRealForm_le (α : LInftyDomain Ω) (u v : RealH1 Ω) :
    |diffusionRealForm α u v| ≤ ‖α‖ * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient v‖ := by
  rw [diffusionRealForm_apply]
  exact abs_integral_diffusion_le α u v

private lemma integrable_convection_comp (b : W1InftyVec Ω) (i : Fin d) (u v : RealH1 Ω) :
    Integrable (fun x ↦ TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i *
        TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hgu : MemLp (fun x ↦ TauCeti.W1p.gradient u x i) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (Lp.memLp (TauCeti.W1p.gradient u)).norm.mono'
      ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)))
      (Eventually.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u x) i
  have hprod : Integrable (fun x ↦ TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hgu.integrable_mul (Lp.memLp (TauCeti.W1p.value v))
  refine (hprod.norm.const_mul ‖TauCeti.W1p.value (b i)‖).mono'
    (((Lp.aestronglyMeasurable (TauCeti.W1p.value (b i))).mul hgu.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.value v))) ?_
  filter_upwards [ae_abs_le_norm_top (TauCeti.W1p.value (b i))] with x hx
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma integrable_convection_term (b : W1InftyVec Ω) (u v : RealH1 Ω) :
    Integrable (fun x ↦ (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
        TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have heq : (fun x ↦ (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
      TauCeti.W1p.value v x) =
      fun x ↦ ∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i *
        TauCeti.W1p.value v x := by funext x; rw [Finset.sum_mul]
  rw [heq]
  have hfin : ∀ s : Finset (Fin d),
      Integrable (fun x ↦ ∑ i ∈ s, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i *
          TauCeti.W1p.value v x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      have hadd : (fun x ↦ ∑ i ∈ insert a t,
          TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x) =
          (fun x ↦ TauCeti.W1p.value (b a) x * TauCeti.W1p.gradient u x a * TauCeti.W1p.value v x) +
            fun x ↦ ∑ i ∈ t,
              TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x := by
        funext x; exact Finset.sum_insert hat
      rw [hadd]
      exact (integrable_convection_comp b a u v).add ih
  exact hfin Finset.univ

private lemma abs_integral_convection_le (b : W1InftyVec Ω) (u v : RealH1 Ω) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
          TauCeti.W1p.value v x| ≤
      (∑ i : Fin d, ‖TauCeti.W1p.value (b i)‖) *
        ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by
  set M : ℝ := ∑ i : Fin d, ‖TauCeti.W1p.value (b i)‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hle : (fun x ↦ ‖(∑ i : Fin d, TauCeti.W1p.value (b i) x *
        TauCeti.W1p.gradient u x i) * TauCeti.W1p.value v x‖)
      ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ M * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖) := by
    have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ i : Fin d, |TauCeti.W1p.value (b i) x| ≤ ‖TauCeti.W1p.value (b i)‖ :=
      ae_all_iff.mpr fun i ↦ ae_abs_le_norm_top (TauCeti.W1p.value (b i))
    filter_upwards [hall] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hsum : |∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i| ≤
        M * ‖TauCeti.W1p.gradient u x‖ := by
      calc
        |∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i|
          ≤ ∑ i : Fin d, |TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ‖TauCeti.W1p.value (b i)‖ * ‖TauCeti.W1p.gradient u x‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hcoord : |TauCeti.W1p.gradient u x i| ≤ ‖TauCeti.W1p.gradient u x‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u x) i
            exact mul_le_mul (hx i) hcoord (abs_nonneg _) (norm_nonneg _)
        _ = M * ‖TauCeti.W1p.gradient u x‖ := (Finset.sum_mul _ _ _).symm
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hprod : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.value v)).norm
  calc
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
          TauCeti.W1p.value v x|
      ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖(∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
            TauCeti.W1p.value v x‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          M * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖) :=
        integral_mono_ae (integrable_convection_term b u v).norm (hprod.const_mul M) hle
    _ = M * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖ :=
        integral_const_mul _ _
    _ ≤ M * (‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_mul_norm_le_mul_norm (TauCeti.W1p.gradient u) (TauCeti.W1p.value v)) hM
    _ = M * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by ring

private def convectionRealFormInner (b : W1InftyVec Ω) (u : RealH1 Ω) : RealH1 Ω →L[ℝ] ℝ :=
  let M : ℝ := ∑ i : Fin d, ‖TauCeti.W1p.value (b i)‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
            TauCeti.W1p.value v x
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_convection_term b u v₁)
          (integrable_convection_term b u v₂)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_smul_ae r v] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    (M * ‖TauCeti.W1p.gradient u‖)
    (fun v ↦ (abs_integral_convection_le b u v).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v)
        (mul_nonneg hM (norm_nonneg _))))

private theorem norm_convectionRealFormInner_le (b : W1InftyVec Ω) (u : RealH1 Ω) :
    ‖convectionRealFormInner b u‖ ≤
      (∑ i : Fin d, ‖TauCeti.W1p.value (b i)‖) * ‖TauCeti.W1p.gradient u‖ := by
  unfold convectionRealFormInner
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (norm_nonneg _)) _

/-- Convection bilinear form `(b · ∇u, v)_{0,Ω}` on `RealH1 Ω`. -/
def convectionRealForm (b : W1InftyVec Ω) : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  let M : ℝ := ∑ i : Fin d, ‖TauCeti.W1p.value (b i)‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  LinearMap.mkContinuous
    { toFun := convectionRealFormInner b
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [convectionRealFormInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_add, Pi.add_apply]
        rw [← integral_add (integrable_convection_term b u₁ v)
          (integrable_convection_term b u₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u₁) (TauCeti.W1p.gradient u₂)]
          with x hx
        rw [TauCeti.W1p.gradient_add, hx, Pi.add_apply]
        have hsum : ∑ i : Fin d, TauCeti.W1p.value (b i) x *
              (TauCeti.W1p.gradient u₁ x + TauCeti.W1p.gradient u₂ x) i =
            (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u₁ x i) +
            (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u₂ x i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change TauCeti.W1p.value (b i) x *
            (TauCeti.W1p.gradient u₁ x i + TauCeti.W1p.gradient u₂ x i) = _
          ring
        rw [hsum, add_mul]
      map_smul' := fun r u ↦ by
        ext v
        simp only [convectionRealFormInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r (TauCeti.W1p.gradient u)] with x hx
        rw [gradient_smul_eq, hx, Pi.smul_apply]
        have hsum : ∑ i : Fin d, TauCeti.W1p.value (b i) x *
              (r • TauCeti.W1p.gradient u x) i =
            r * ∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change TauCeti.W1p.value (b i) x * (r * TauCeti.W1p.gradient u x i) = _
          ring
        rw [hsum]; ring }
    M
    (fun u ↦
      (norm_convectionRealFormInner_le b u).trans
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u) hM))

@[simp]
theorem convectionRealForm_apply (b : W1InftyVec Ω) (u v : RealH1 Ω) :
    convectionRealForm b u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient u x i) *
          TauCeti.W1p.value v x := by
  simp [convectionRealForm, convectionRealFormInner]

private lemma integrable_reaction_term (c : LInftyDomain Ω) (u v : RealH1 Ω) :
    Integrable (fun x ↦ c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hprod : Integrable (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.value v))
  refine (hprod.norm.const_mul ‖c‖).mono'
    (((Lp.aestronglyMeasurable c).mul (Lp.aestronglyMeasurable (TauCeti.W1p.value u))).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.value v))) ?_
  filter_upwards [ae_abs_le_norm_top c] with x hx
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma abs_integral_reaction_le (c : LInftyDomain Ω) (u v : RealH1 Ω) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x| ≤
      ‖c‖ * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖ := by
  have hle : (fun x ↦ ‖c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x‖)
      ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖c‖ * (‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.value v x‖) := by
    filter_upwards [ae_abs_le_norm_top c] with x hx
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hprod : Integrable (fun x ↦ ‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.value v x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.value v)).norm
  calc
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x|
      ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖c‖ * (‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.value v x‖) :=
        integral_mono_ae (integrable_reaction_term c u v).norm (hprod.const_mul ‖c‖) hle
    _ = ‖c‖ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.value v x‖ :=
        integral_const_mul _ _
    _ ≤ ‖c‖ * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_mul_norm_le_mul_norm (TauCeti.W1p.value u) (TauCeti.W1p.value v))
          (norm_nonneg c)
    _ = ‖c‖ * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖ := by ring

private def reactionRealFormInner (c : LInftyDomain Ω) (u : RealH1 Ω) : RealH1 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_reaction_term c u v₁)
          (integrable_reaction_term c u v₂)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_smul_ae r v] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    (‖c‖ * ‖TauCeti.W1p.value u‖)
    (fun v ↦ (abs_integral_reaction_le c u v).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v)
        (mul_nonneg (norm_nonneg c) (norm_nonneg _))))

private theorem norm_reactionRealFormInner_le (c : LInftyDomain Ω) (u : RealH1 Ω) :
    ‖reactionRealFormInner c u‖ ≤ ‖c‖ * ‖TauCeti.W1p.value u‖ := by
  unfold reactionRealFormInner
  exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg c) (norm_nonneg _)) _

/-- Reaction bilinear form `(c u, v)_{0,Ω}` on `RealH1 Ω`. -/
def reactionRealForm (c : LInftyDomain Ω) : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := reactionRealFormInner c
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [reactionRealFormInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_add, Pi.add_apply]
        rw [← integral_add (integrable_reaction_term c u₁ v) (integrable_reaction_term c u₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_add_ae u₁ u₂] with x hx
        rw [hx, Pi.add_apply]; ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [reactionRealFormInner, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_smul_ae r u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    ‖c‖
    (fun u ↦
      (norm_reactionRealFormInner_le c u).trans
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) (norm_nonneg c)))

@[simp]
theorem reactionRealForm_apply (c : LInftyDomain Ω) (u v : RealH1 Ω) :
    reactionRealForm c u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
  simp [reactionRealForm, reactionRealFormInner]

/-- Symmetry of the reaction bilinear form. -/
theorem reactionRealForm_symm (c : LInftyDomain Ω) (u v : RealH1 Ω) :
    reactionRealForm c u v = reactionRealForm c v u := by
  simp only [reactionRealForm_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

/-- Boundary trace bilinear form `⟨u, v⟩_Γ = ⟪γ u, γ v⟫_{L²(Γ)}` on `RealH1 Ω`. -/
def boundaryRealForm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (TauCeti.PDE.frontierTraceEuclidL hd hΩ)
    (TauCeti.PDE.frontierTraceEuclidL hd hΩ)

@[simp]
theorem boundaryRealForm_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u v : RealH1 Ω) :
    boundaryRealForm hd hΩ u v =
      ⟪TauCeti.PDE.frontierTraceEuclidL hd hΩ u,
        TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ := by
  simp [boundaryRealForm]

/-- Real elliptic bilinear form `(α ∇u, ∇v) + (b · ∇u, v) + (c u, v)` for eq. (1.1). -/
def ellipticRealForm (b : W1InftyVec Ω) (c α : LInftyDomain Ω) :
    RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  diffusionRealForm α + convectionRealForm b + reactionRealForm c

/-- Evaluation formula for `ellipticRealForm`. -/
theorem ellipticRealForm_apply (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (u v : RealH1 Ω) :
    ellipticRealForm b c α u v =
      diffusionRealForm α u v + convectionRealForm b u v + reactionRealForm c u v := by
  rw [ellipticRealForm]; rfl

/-- CCBM sesquilinear form `B(u, v; α)` (`eq:sesquilinear_form`, `main.tex:362-370`). -/
def ccbmForm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) :
    ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ :=
  sesqOfRealBilin (ellipticRealForm b c α) +
    Complex.I • sesqOfRealBilin (boundaryRealForm hd hΩ)

/-- Real adjoint elliptic bilinear form `(α ∇p, ∇v) + (p, b · ∇v) + (c p, v)`. -/
def adjointEllipticRealForm (b : W1InftyVec Ω) (c α : LInftyDomain Ω) :
    RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ :=
  diffusionRealForm α + (convectionRealForm b).flip + reactionRealForm c

/-- CCBM adjoint sesquilinear form `B*(p, v; α)` (`eq:adjoint_sesquilinear_form`,
`main.tex:968-971`). -/
def ccbmAdjointForm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) :
    ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ :=
  sesqOfRealBilin (adjointEllipticRealForm b c α) -
    Complex.I • sesqOfRealBilin (boundaryRealForm hd hΩ)

/-- Evaluation formula for `ccbmForm`. -/
theorem ccbmForm_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α u v =
      sesqOfRealBilin (ellipticRealForm b c α) u v +
        Complex.I * sesqOfRealBilin (boundaryRealForm hd hΩ) u v := by
  rfl

/-- Evaluation formula for `ccbmAdjointForm`. -/
theorem ccbmAdjointForm_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (p v : ComplexH1 Ω) :
    ccbmAdjointForm hd hΩ b c α p v =
      sesqOfRealBilin (adjointEllipticRealForm b c α) p v -
        Complex.I * sesqOfRealBilin (boundaryRealForm hd hΩ) p v := by
  rfl

private lemma star_sub_I_mul_eq_add_I_mul {z₁ z₂ w₁ w₂ : ℂ}
    (h1r : z₁.re = w₁.re) (h1i : -z₁.im = w₁.im)
    (h2r : z₂.re = w₂.re) (h2i : -z₂.im = w₂.im) :
    star (z₁ - Complex.I * z₂) = w₁ + Complex.I * w₂ := by
  apply Complex.ext <;> simp [h1r, h1i, h2r, h2i]

private lemma sesqOfRealBilin_re_eq_of_swap {a₁ a₂ : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ}
    (h : ∀ x y, a₁ x y = a₂ y x) (p v : ComplexH1 Ω) :
    (sesqOfRealBilin a₁ p v).re = (sesqOfRealBilin a₂ v p).re := by
  rw [sesqOfRealBilin_re, sesqOfRealBilin_re, h p.re v.re, h p.im v.im]

private lemma neg_sesqOfRealBilin_im_eq_of_swap {a₁ a₂ : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ}
    (h : ∀ x y, a₁ x y = a₂ y x) (p v : ComplexH1 Ω) :
    -(sesqOfRealBilin a₁ p v).im = (sesqOfRealBilin a₂ v p).im := by
  rw [sesqOfRealBilin_im, sesqOfRealBilin_im, h p.im v.re, h p.re v.im]; ring

/-- Symmetry of the boundary trace bilinear form. -/
theorem boundaryRealForm_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (x y : RealH1 Ω) :
    boundaryRealForm hd hΩ x y = boundaryRealForm hd hΩ y x := by
  rw [boundaryRealForm_apply, boundaryRealForm_apply, real_inner_comm]

/-- Adjoint swap identity for the real elliptic bilinear form. -/
theorem adjointEllipticRealForm_apply_eq (b : W1InftyVec Ω) (c α : LInftyDomain Ω)
    (x y : RealH1 Ω) :
    adjointEllipticRealForm b c α x y = ellipticRealForm b c α y x := by
  simp only [adjointEllipticRealForm, ellipticRealForm, ContinuousLinearMap.flip_apply,
    FunLike.coe_add, Pi.add_apply, diffusionRealForm_symm, reactionRealForm_symm]

/-- Exact Hermitian-adjoint identity `overline(B*(p, v; α)) = B(v, p; α)` (`main.tex:1002`). -/
theorem star_ccbmAdjointForm_eq_ccbmForm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (p v : ComplexH1 Ω) :
    star (ccbmAdjointForm hd hΩ b c α p v) = ccbmForm hd hΩ b c α v p := by
  rw [ccbmAdjointForm_apply, ccbmForm_apply]
  exact star_sub_I_mul_eq_add_I_mul
    (sesqOfRealBilin_re_eq_of_swap (adjointEllipticRealForm_apply_eq b c α) p v)
    (neg_sesqOfRealBilin_im_eq_of_swap (adjointEllipticRealForm_apply_eq b c α) p v)
    (sesqOfRealBilin_re_eq_of_swap (boundaryRealForm_symm hd hΩ) p v)
    (neg_sesqOfRealBilin_im_eq_of_swap (boundaryRealForm_symm hd hΩ) p v)

/-- Difference of `ccbmForm` at two diffusion coefficients `α₁, α₂`:
`B(u, v; α₁) - B(u, v; α₂) = ((α₁ - α₂) ∇u, ∇v)_{0,Ω}`. -/
theorem ccbmForm_sub_coeff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α₁ α₂ : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α₁ u v - ccbmForm hd hΩ b c α₂ u v =
      sesqOfRealBilin (diffusionRealForm (α₁ - α₂)) u v := by
  rw [ccbmForm_apply, ccbmForm_apply]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, sesqOfRealBilin_re, ellipticRealForm,
      FunLike.coe_add, Pi.add_apply, diffusionRealForm_sub]
    ring
  · simp only [Complex.sub_im, Complex.add_im, sesqOfRealBilin_im, ellipticRealForm,
      FunLike.coe_add, Pi.add_apply, diffusionRealForm_sub]
    ring

/-- Real source functional `v ↦ (Q, v)_{0,Ω}` on `RealH1 Ω`. -/
def sourceRealFunctional (Q : L2Domain Ω) : RealH1 Ω →L[ℝ] ℝ :=
  (innerSL ℝ Q).comp TauCeti.W1p.valueL

@[simp]
theorem sourceRealFunctional_apply (Q : L2Domain Ω) (v : RealH1 Ω) :
    sourceRealFunctional Q v = ⟪Q, TauCeti.W1p.value v⟫_ℝ := by
  simp [sourceRealFunctional]

/-- Norm bound `‖sourceRealFunctional Q‖ ≤ ‖Q‖`. -/
theorem norm_sourceRealFunctional_le (Q : L2Domain Ω) :
    ‖sourceRealFunctional Q‖ ≤ ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun v ↦ ?_
  rw [sourceRealFunctional_apply, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm Q (TauCeti.W1p.value v)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v) (norm_nonneg Q))

/-- CCBM antilinear forcing functional `l(v) = (Q, v)_{0,Ω} + ⟨g, v⟩_Γ + i ⟨f, v⟩_Γ`
(`eq:linear_form`, `main.tex:372-378`). -/
def ccbmRhs (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) : ComplexH1 Ω →L⋆[ℂ] ℂ :=
  conjLinearOfReal (sourceRealFunctional Q) +
    conjLinearOfReal (g.comp (TauCeti.PDE.boundaryTraceQuotL Ω)) +
    Complex.I • conjLinearOfReal (f.comp (TauCeti.PDE.boundaryTraceQuotL Ω))

/-- Evaluation formula for `ccbmRhs`. -/
theorem ccbmRhs_apply (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) (v : ComplexH1 Ω) :
    ccbmRhs Q f g v =
      conjLinearOfReal (sourceRealFunctional Q) v +
        conjLinearOfReal (g.comp (TauCeti.PDE.boundaryTraceQuotL Ω)) v +
        Complex.I * conjLinearOfReal (f.comp (TauCeti.PDE.boundaryTraceQuotL Ω)) v := by
  rw [ccbmRhs]; rfl

/-- Norm bound `‖boundaryTraceQuotL Ω‖ ≤ 1`. -/
theorem norm_boundaryTraceQuotL_le : ‖TauCeti.PDE.boundaryTraceQuotL Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, TauCeti.PDE.boundaryTraceQuotL_apply]
  exact Submodule.Quotient.norm_mk_le _ v

/-- Norm bound `‖ccbmRhs Q f g‖ ≤ ‖Q‖ + ‖f‖ + ‖g‖`. -/
theorem norm_ccbmRhs_le (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ‖ccbmRhs Q f g‖ ≤ ‖Q‖ + ‖f‖ + ‖g‖ := by
  rw [ccbmRhs]
  have hquot : ‖TauCeti.PDE.boundaryTraceQuotL Ω‖ ≤ 1 := norm_boundaryTraceQuotL_le
  have h1 : ‖conjLinearOfReal (sourceRealFunctional Q)‖ ≤ ‖Q‖ :=
    (norm_conjLinearOfReal_le _).trans (norm_sourceRealFunctional_le Q)
  have h2 : ‖conjLinearOfReal (g.comp (TauCeti.PDE.boundaryTraceQuotL Ω))‖ ≤ ‖g‖ :=
    (norm_conjLinearOfReal_le _).trans ((g.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left hquot (norm_nonneg g)).trans_eq (mul_one _)))
  have h3 : ‖Complex.I • conjLinearOfReal (f.comp (TauCeti.PDE.boundaryTraceQuotL Ω))‖ ≤ ‖f‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_conjLinearOfReal_le _).trans ((f.opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left hquot (norm_nonneg f)).trans_eq (mul_one _)))
  have htri := (norm_add_le
      (conjLinearOfReal (sourceRealFunctional Q) +
        conjLinearOfReal (g.comp (TauCeti.PDE.boundaryTraceQuotL Ω)))
      (Complex.I • conjLinearOfReal (f.comp (TauCeti.PDE.boundaryTraceQuotL Ω)))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Perturbation of `ccbmRhs` in the Neumann data `g`:
`ccbmRhs Q f g₁ - ccbmRhs Q f g₂ = conjLinearOfReal ((g₁ - g₂) ∘ γ)`. -/
theorem ccbmRhs_sub_neumann (Q : L2Domain Ω) (f g₁ g₂ : HNegHalfBoundary Ω) :
    ccbmRhs Q f g₁ - ccbmRhs Q f g₂ =
      conjLinearOfReal ((g₁ - g₂).comp (TauCeti.PDE.boundaryTraceQuotL Ω)) := by
  ext v
  have hsub : (ccbmRhs Q f g₁ - ccbmRhs Q f g₂) v = ccbmRhs Q f g₁ v - ccbmRhs Q f g₂ v := rfl
  rw [hsub, ccbmRhs_apply, ccbmRhs_apply]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, conjLinearOfReal_re,
      ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply]; ring
  · simp only [Complex.sub_im, Complex.add_im, conjLinearOfReal_im,
      ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply]; ring

/-- Adjoint antilinear forcing functional `l*(v) = w₀ (u_i, v)_{0,Ω} + w₁ (∇u_i, ∇v)_{0,Ω}`
(`eq:adjoint_linear_form`, `main.tex:974-977`). -/
def adjointRhs (w₀ w₁ : ℝ) (u : ComplexH1 Ω) : ComplexH1 Ω →L⋆[ℂ] ℂ :=
  conjLinearOfReal (w₀ • (innerSL ℝ (TauCeti.W1p.value u.im)).comp TauCeti.W1p.valueL +
    w₁ • (innerSL ℝ (TauCeti.W1p.gradient u.im)).comp TauCeti.W1p.gradientL)

/-- Definitional formula for `adjointRhs`. -/
theorem adjointRhs_def (w₀ w₁ : ℝ) (u : ComplexH1 Ω) :
    adjointRhs w₀ w₁ u =
      conjLinearOfReal (w₀ • (innerSL ℝ (TauCeti.W1p.value u.im)).comp TauCeti.W1p.valueL +
        w₁ • (innerSL ℝ (TauCeti.W1p.gradient u.im)).comp TauCeti.W1p.gradientL) := by
  rw [adjointRhs]

/-- Right-hand side `v ↦ -(β ∇u, ∇v)_{0,Ω}` of the linearized state problem (eq. (2.11)). -/
def diffusionPerturbRhs (β : LInftyDomain Ω) (u : ComplexH1 Ω) : ComplexH1 Ω →L⋆[ℂ] ℂ :=
  -(sesqOfRealBilin (diffusionRealForm β) u)

/-- Definitional formula for `diffusionPerturbRhs`. -/
theorem diffusionPerturbRhs_def (β : LInftyDomain Ω) (u : ComplexH1 Ω) :
    diffusionPerturbRhs β u = -(sesqOfRealBilin (diffusionRealForm β) u) := by
  rw [diffusionPerturbRhs]

/-- Norm bound `‖diffusionPerturbRhs β u‖ ≤ √2 * ‖β‖ * ‖u‖`. -/
theorem norm_diffusionPerturbRhs_le (β : LInftyDomain Ω) (u : ComplexH1 Ω) :
    ‖diffusionPerturbRhs β u‖ ≤ Real.sqrt 2 * ‖β‖ * ‖u‖ := by
  rw [diffusionPerturbRhs, norm_neg]
  exact ((sesqOfRealBilin (diffusionRealForm β)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((norm_sesqOfRealBilin_le _).trans
      (mul_le_mul_of_nonneg_left (norm_diffusionRealForm_le β) (Real.sqrt_nonneg 2)))
      (norm_nonneg u))

end PDEForms

/-! ### 7. Weak Problems and Cost Functionals -/

section ProblemsAndFunctionals

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Problem 2.3 (`prob:weak_form`)**: `u ∈ H¹(Ω; ℂ)` solves `B(u, v; α) = l(v)` for all
`v ∈ H¹(Ω; ℂ)`. -/
@[expose] def IsWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (Q : L2Domain Ω)
    (f g : HNegHalfBoundary Ω) (u : ComplexH1 Ω) : Prop :=
  ∀ v : ComplexH1 Ω, ccbmForm hd hΩ b c α u v = ccbmRhs Q f g v

/-- **Problem 1.1 (`prob:inverse_problem`, weak Cauchy formulation)**: `u_r ∈ H¹(Ω; ℝ)` satisfies
the real elliptic Neumann weak form with flux `g` and has Dirichlet trace equal to `f` in
`H^{-1/2}(Γ)`. -/
@[expose] def IsCauchySolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (Q : L2Domain Ω)
    (f g : HNegHalfBoundary Ω) (u_r : RealH1 Ω) : Prop :=
  (∀ φ : RealH1 Ω,
    ellipticRealForm b c α u_r φ =
      sourceRealFunctional Q φ + g (TauCeti.PDE.boundaryTraceQuotL Ω φ)) ∧
  l2BoundaryToHNegHalfL hd hΩ (TauCeti.PDE.frontierTraceEuclidL hd hΩ u_r) = f

/-- **Problem 2.16 (`prob:adjoint_weak_form`)**: `p ∈ H¹(Ω; ℂ)` solves `B*(p, v; α) = l*(v)` for
all `v ∈ H¹(Ω; ℂ)`. -/
@[expose] def IsAdjointSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (w₀ w₁ : ℝ)
    (u p : ComplexH1 Ω) : Prop :=
  ∀ v : ComplexH1 Ω, ccbmAdjointForm hd hΩ b c α p v = adjointRhs w₀ w₁ u v

/-- Modified CCBM state misfit functional
`(1/2)(w₀ ‖u_i‖_{0,Ω}² + w₁ ‖∇u_i‖_{0,Ω}²)` (`eq:modified_CCBM_cost_functional`,
`main.tex:664-671`). -/
def modifiedCCBMFunctional (w₀ w₁ : ℝ) (u : ComplexH1 Ω) : ℝ :=
  (1 / 2 : ℝ) * (w₀ * ‖TauCeti.W1p.value u.im‖ ^ 2 + w₁ * ‖TauCeti.W1p.gradient u.im‖ ^ 2)

/-- Definitional formula for `modifiedCCBMFunctional`. -/
theorem modifiedCCBMFunctional_def (w₀ w₁ : ℝ) (u : ComplexH1 Ω) :
    modifiedCCBMFunctional w₀ w₁ u =
      (1 / 2 : ℝ) * (w₀ * ‖TauCeti.W1p.value u.im‖ ^ 2 + w₁ * ‖TauCeti.W1p.gradient u.im‖ ^ 2) := by
  rw [modifiedCCBMFunctional]

/-- Tikhonov `L²` regularization term `(1/2) ρ ‖α‖_{0,Ω}²` (`eq:Tikhonov_regularization_term`,
`main.tex:655-658`). -/
def tikhonovRegu (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ρ : ℝ) (α : LInftyDomain Ω) : ℝ :=
  (1 / 2 : ℝ) * ρ * ‖lInftyToL2L hfin α‖ ^ 2

/-- Definitional formula for `tikhonovRegu`. -/
theorem tikhonovRegu_def (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ρ : ℝ) (α : LInftyDomain Ω) :
    tikhonovRegu hfin ρ α = (1 / 2 : ℝ) * ρ * ‖lInftyToL2L hfin α‖ ^ 2 := by
  rw [tikhonovRegu]

/-- `H¹`-coercivity lower bound for the modified CCBM misfit (`main.tex:680`):
`modifiedCCBMFunctional w₀ w₁ u ≥ (min w₀ w₁ / 2) * ‖u.im‖_{1,Ω}²`. -/
theorem modifiedCCBMFunctional_ge_min_mul_norm_sq {w₀ w₁ : ℝ} (u : ComplexH1 Ω) :
    (min w₀ w₁ / 2) * ‖u.im‖ ^ 2 ≤ modifiedCCBMFunctional w₀ w₁ u := by
  rw [modifiedCCBMFunctional, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [min_le_left w₀ w₁, min_le_right w₀ w₁,
    sq_nonneg ‖TauCeti.W1p.value u.im‖, sq_nonneg ‖TauCeti.W1p.gradient u.im‖]

/-- Nonnegativity of `modifiedCCBMFunctional` for `w₀, w₁ ≥ 0`. -/
theorem modifiedCCBMFunctional_nonneg {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (u : ComplexH1 Ω) : 0 ≤ modifiedCCBMFunctional w₀ w₁ u := by
  unfold modifiedCCBMFunctional; positivity

/-- Vanishing characterization of `modifiedCCBMFunctional` for `w₀, w₁ > 0`. -/
theorem modifiedCCBMFunctional_eq_zero_iff {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (u : ComplexH1 Ω) : modifiedCCBMFunctional w₀ w₁ u = 0 ↔ u.im = 0 := by
  constructor
  · intro h
    have hlow := modifiedCCBMFunctional_ge_min_mul_norm_sq (w₀ := w₀) (w₁ := w₁) u
    rw [h] at hlow
    have hsq : ‖u.im‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlow (half_pos (lt_min hw₀ hw₁))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · intro h
    rw [modifiedCCBMFunctional, h, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply,
      map_zero, map_zero]
    simp

end ProblemsAndFunctionals

end Papers.arxiv_2602_01656

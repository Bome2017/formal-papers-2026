module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.ConvexExhaustion
public import Papers.arxiv_2609_22460.KernelLowerBounds
public import Papers.arxiv_2609_22460.ModifiedDoubleLayerTheorem

import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy

/-!
# Smooth Convex Domains, Concentric Annuli, and Two-Disk Intersections as $2$-Spectral Sets

This module formalizes the Section 2 Remark (line 223), Crouzeix's numerical range $2$-spectral
set theorem (Section 1, line 80; Section 2, line 223), and Section 4.1 (lines 263–312) of Michel
Crouzeix and Anne Greenbaum, *Update to: Spectral sets: Numerical range and beyond*
(`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.Complex.SmoothConvexBoundary.`
  `isKSpectralSet_closure_two_of_numericalRange_subset`: every smooth convex domain containing
  $\overline{W(A)}$ has $\overline{\Omega}$ as a $2$-spectral set for $A$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two`:
  $\overline{W(A)}$ is a $2$-spectral set for every bounded Hilbert-space operator $A$.
- `Papers.arxiv_2609_22460.Complex.concentricAnnulus`,
  `Papers.arxiv_2609_22460.Complex.closedConcentricAnnulus`, and
  `Papers.arxiv_2609_22460.Complex.rectifiableBoundaryDomain_concentricAnnulus`:
  open and closed concentric annuli $\{z : R^{-1} < |z| < R\}$ and $\{z : R^{-1} \le |z| \le R\}$
  ($R > 1$) and the $2$-component positively oriented boundary parameterization of $\mathcal{A}_R$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two_of_lt`
  and `isKSpectralSet_closedConcentricAnnulus_two`: $\overline{\mathcal{A}_R}$ is a $2$-spectral
  set for $A$ whenever $\|A\| \le R$ and $\|(A - 0 I)^{-1}\| \le R$ ($R > 1$).

## Source correspondence

- `CR_GR_n5more.tex`, Section 1 (line 80) & Section 2 Remark (line 223):
  - `Complex.SmoothConvexBoundary.isKSpectralSet_closure_two_of_numericalRange_subset`,
  - `ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two`.
- `CR_GR_n5more.tex`, Section 4.1 (lines 263–300, equation `\label{Pforannulus}`):
  - `Complex.concentricAnnulus`, `Complex.closedConcentricAnnulus`,
    `Complex.closure_concentricAnnulus_eq`,
    `Complex.rectifiableBoundaryDomain_concentricAnnulus`,
  - `ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two_of_lt`,
    `ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section ConvexAndNumericalRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 2 Remark (lines 223–224)**: if $\overline{W(A)} \subseteq \Omega$ for a smooth
convex domain $\Omega$, then choosing $\lambda(s) \equiv 0$ yields
$N(s) = \mu(\sigma(s), A) \succeq 0$ and $\rho = 2$, so $\overline{\Omega}$ is a $2$-spectral set
for $A$. -/
theorem Complex.SmoothConvexBoundary.isKSpectralSet_closure_two_of_numericalRange_subset
    {Ω : Set ℂ} (B : SmoothConvexBoundary Ω) {A : H →L[ℂ] H}
    (hW : closure A.numericalRange ⊆ Ω) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω) 2 := by
  let D := Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain B
  have hA : spectrum ℂ A ⊆ Ω := A.spectrum_subset_closure_numericalRange.trans hW
  have hM : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)).IsPositive := by
    refine ae_of_all _ fun s ↦ ?_
    dsimp only [D]
    rw [Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain_param,
      Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain_outwardNormal,
      B.outwardNormal_def]
    have hσ_fr : B.param s ∈ frontier Ω := B.param_mem_frontier s
    have hσ_not_Ω : B.param s ∉ Ω := by
      rw [B.isOpen_domain.frontier_eq] at hσ_fr
      exact hσ_fr.2
    have hσ_not_sp : B.param s ∉ spectrum ℂ A :=
      fun hsp ↦ hσ_not_Ω (hA hsp)
    have hW_hp : A.numericalRange ⊆ Complex.outwardHalfPlane (B.param s) (deriv B.param s) := by
      intro z hz
      have hzΩ : z ∈ Ω := hW (subset_closure hz)
      have hz_tan : z ∈ Complex.tangentHalfPlane (B.param s) (B.outwardNormal s) :=
        B.mem_tangentHalfPlane_of_mem hzΩ s
      exact Complex.tangentHalfPlane_subset_outwardHalfPlane _ _ hz_tan
    exact ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset
      A hσ_not_sp hW_hp
  exact D.isKSpectralSet_closure_two_of_doubleLayerKernel_isPositive hA hM

/-- **Crouzeix's Conjecture (Section 1, line 80; Section 2 Remark, lines 223–224)**: for every
bounded linear operator $A$ on a complex Hilbert space $H$, the closure of the numerical range
$\overline{W(A)}$ is a $2$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two
    (A : H →L[ℂ] H) :
    ContinuousLinearMap.IsKSpectralSet A (closure A.numericalRange) 2 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [ContinuousLinearMap.isKSpectralSet_def]
    refine ⟨isClosed_closure, A.spectrum_subset_closure_numericalRange, fun p q _ _ ↦ ?_⟩
    rw [show ContinuousLinearMap.ratEval A p q = 0 from Subsingleton.elim _ _, norm_zero]
    exact mul_nonneg (by norm_num) (Complex.uniformNormOn_nonneg _ _)
  · let X : Set ℂ := closure A.numericalRange
    have hX_closed : IsClosed X := isClosed_closure
    have hX_bdd : Bornology.IsBounded X := A.isBounded_numericalRange.closure
    have hX_compact : IsCompact X := Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd
    have hX_ne : X.Nonempty := A.numericalRange_nonempty.closure
    have hX_convex : Convex ℝ X := A.convex_numericalRange.closure
    rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact hX_compact]
    refine ⟨A.spectrum_subset_closure_numericalRange, fun p q hq ↦ ?_⟩
    let f : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
    let U₀ : Set ℂ := {z : ℂ | q.eval z ≠ 0}
    have hU₀ : IsOpen U₀ := isOpen_ne.preimage q.continuous
    have hf_cont : ContinuousOn f U₀ :=
      p.continuous.continuousOn.div q.continuous.continuousOn fun _ hz ↦ hz
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M : ℝ := Complex.uniformNormOn f X + ε / 2
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Complex.uniformNormOn_nonneg f X) (half_pos hε)
    let V : Set ℂ := U₀ ∩ ((fun z ↦ ‖f z‖) ⁻¹' Iio M)
    have hV_open : IsOpen V := hf_cont.norm.isOpen_inter_preimage hU₀ isOpen_Iio
    have hXV : X ⊆ V := by
      intro x hx
      refine ⟨hq x hx, ?_⟩
      rw [mem_preimage, mem_Iio]
      have hle := Complex.norm_le_uniformNormOn_of_isCompact hX_compact (hf_cont.mono hq) hx
      dsimp only [M]
      linarith
    obtain ⟨Ω, B, hXΩ, hΩV⟩ :=
      Complex.exists_smoothConvexBoundary_between hX_ne hX_compact hX_convex hV_open hXV
    have hspec_Ω : ContinuousLinearMap.IsKSpectralSet A (closure Ω) 2 :=
      Complex.SmoothConvexBoundary.isKSpectralSet_closure_two_of_numericalRange_subset B hXΩ
    have hq_cl : ∀ z ∈ closure Ω, q.eval z ≠ 0 := fun z hz ↦ (hΩV hz).1
    have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
      (B.isBounded_domain.isCompact_closure.image_of_continuousOn
        ((hf_cont.mono fun z (hz : z ∈ V) ↦ hz.1).mono hΩV).norm).bddAbove
    have hnorm_Ω : ‖ContinuousLinearMap.ratEval A p q‖ ≤
        2 * Complex.uniformNormOn f (closure Ω) :=
      hspec_Ω.norm_ratEval_le hq_cl hbdd_cl
    have hsup_le : Complex.uniformNormOn f (closure Ω) ≤ M := by
      refine Complex.uniformNormOn_le_of_forall_le hM_pos.le fun z hz ↦ ?_
      exact (hΩV hz).2.le
    dsimp only [M] at hsup_le
    linarith

end ConvexAndNumericalRange

section ConcentricAnnulus

/-- Open concentric annulus $\mathcal{A}_R = \{z \in \mathbb{C} : R^{-1} < |z| < R\}$
(Section 4.1, line 264). -/
def Complex.concentricAnnulus (R : ℝ) : Set ℂ :=
  {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ < R}

/-- Definitional expansion of `Complex.concentricAnnulus`. -/
theorem Complex.concentricAnnulus_def (R : ℝ) :
    Complex.concentricAnnulus R = {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ < R} := by rfl

@[simp, grind =]
theorem Complex.mem_concentricAnnulus_iff {R : ℝ} {z : ℂ} :
    z ∈ Complex.concentricAnnulus R ↔ R⁻¹ < ‖z‖ ∧ ‖z‖ < R := by rfl

/-- Closed concentric annulus
$\overline{\mathcal{A}_R} = \{z \in \mathbb{C} : R^{-1} \le |z| \le R\}$ for $R > 1$. -/
def Complex.closedConcentricAnnulus (R : ℝ) : Set ℂ :=
  {z : ℂ | R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- Definitional expansion of `Complex.closedConcentricAnnulus`. -/
theorem Complex.closedConcentricAnnulus_def (R : ℝ) :
    Complex.closedConcentricAnnulus R = {z : ℂ | R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by rfl

@[simp, grind =]
theorem Complex.mem_closedConcentricAnnulus_iff {R : ℝ} {z : ℂ} :
    z ∈ Complex.closedConcentricAnnulus R ↔ R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R := by rfl

/-- Openness of `Complex.concentricAnnulus R`. -/
theorem Complex.isOpen_concentricAnnulus (R : ℝ) : IsOpen (Complex.concentricAnnulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Closedness of `Complex.closedConcentricAnnulus R`. -/
theorem Complex.isClosed_closedConcentricAnnulus (R : ℝ) :
    IsClosed (Complex.closedConcentricAnnulus R) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- Boundedness of `Complex.closedConcentricAnnulus R`. -/
theorem Complex.isBounded_closedConcentricAnnulus (R : ℝ) :
    Bornology.IsBounded (Complex.closedConcentricAnnulus R) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hz.2

/-- Compactness of `Complex.closedConcentricAnnulus R`. -/
theorem Complex.isCompact_closedConcentricAnnulus (R : ℝ) :
    IsCompact (Complex.closedConcentricAnnulus R) :=
  Metric.isCompact_of_isClosed_isBounded (Complex.isClosed_closedConcentricAnnulus R)
    (Complex.isBounded_closedConcentricAnnulus R)

/-- For $1 < R$, the closure of the open concentric annulus $\mathcal{A}_R$ equals
$\{z \in \mathbb{C} : R^{-1} \le |z| \le R\}$. -/
theorem Complex.closure_concentricAnnulus_eq {R : ℝ} (hR : 1 < R) :
    closure (Complex.concentricAnnulus R) = Complex.closedConcentricAnnulus R := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
      (Complex.isClosed_closedConcentricAnnulus R)
  · intro z hz
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
    have hRinv_lt1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have hz_pos : 0 < ‖z‖ := hRinv_pos.trans_le hz.1
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    let w : ℕ → ℂ := fun n ↦ (((1 - t n) + t n * ‖z‖⁻¹ : ℝ) : ℂ) * z
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
    have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦ by
      dsimp only [t]
      rw [inv_lt_one_iff₀]
      right
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_tendsto : Tendsto w atTop (𝓝 z) := by
      have ht0 : Tendsto t atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcoeff : Tendsto (fun n ↦ (((1 - t n) + t n * ‖z‖⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n ↦ (1 - t n) + t n * ‖z‖⁻¹) atTop (𝓝 ((1 - 0) + 0 * ‖z‖⁻¹)) :=
          (tendsto_const_nhds.sub ht0).add (ht0.mul tendsto_const_nhds)
        simp only [sub_zero, zero_mul, add_zero] at h1
        have h2 : Tendsto (fun n ↦ (((1 - t n) + t n * ‖z‖⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).comp h1
        simpa using h2
      simpa [w] using hcoeff.mul tendsto_const_nhds
    refine mem_closure_of_tendsto hw_tendsto (Eventually.of_forall fun n ↦ ?_)
    have hc_pos : 0 < (1 - t n) + t n * ‖z‖⁻¹ := by
      have h1 : 0 < 1 - t n := sub_pos.mpr (ht_lt1 n)
      have h2 : 0 ≤ t n * ‖z‖⁻¹ := mul_nonneg (ht_pos n).le (inv_nonneg.mpr hz_pos.le)
      linarith
    have hnorm_w : ‖w n‖ = (1 - t n) * ‖z‖ + t n := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, add_mul,
        mul_assoc, inv_mul_cancel₀ hz_pos.ne', mul_one]
    rw [Complex.mem_concentricAnnulus_iff, hnorm_w]
    refine ⟨?_, ?_⟩
    · have h1 : (1 - t n) * R⁻¹ ≤ (1 - t n) * ‖z‖ :=
        mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr (ht_lt1 n).le)
      have h2 : t n * R⁻¹ < t n * 1 := mul_lt_mul_of_pos_left hRinv_lt1 (ht_pos n)
      linarith
    · have h1 : (1 - t n) * ‖z‖ ≤ (1 - t n) * R :=
        mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr (ht_lt1 n).le)
      have h2 : t n * 1 < t n * R := mul_lt_mul_of_pos_left hR (ht_pos n)
      linarith

/-- Frontier of `Complex.concentricAnnulus R` for $1 < R$. -/
theorem Complex.frontier_concentricAnnulus_eq {R : ℝ} (hR : 1 < R) :
    frontier (Complex.concentricAnnulus R) =
      Metric.sphere (0 : ℂ) R ∪ Metric.sphere (0 : ℂ) R⁻¹ := by
  rw [(Complex.isOpen_concentricAnnulus R).frontier_eq, Complex.closure_concentricAnnulus_eq hR]
  ext z
  simp only [Set.mem_sdiff, Complex.mem_closedConcentricAnnulus_iff, mem_union, Metric.mem_sphere,
    dist_zero_right]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnot⟩
    by_cases heq : ‖z‖ = R
    · exact Or.inl heq
    · right
      have hlt : ‖z‖ < R := lt_of_le_of_ne hhi heq
      by_contra hne_lo
      exact hnot ⟨lt_of_le_of_ne hlo (Ne.symm hne_lo), hlt⟩
  · rintro (h1 | h2)
    · refine ⟨⟨?_, h1.le⟩, fun h ↦ h.2.ne h1⟩
      have hR_pos : 0 < R := zero_lt_one.trans hR
      linarith [inv_lt_one_of_one_lt₀ hR]
    · refine ⟨⟨h2.ge, ?_⟩, fun h ↦ h.1.ne' h2⟩
      have hR_pos : 0 < R := zero_lt_one.trans hR
      linarith [inv_lt_one_of_one_lt₀ hR]

/-- Counterclockwise outer boundary parameterization $\sigma(s) = R e^{i s / R}$ on
$[0, 2\pi R]$ for $\mathcal{A}_R$ (Section 4.1, line 284). -/
noncomputable def Complex.annulusOuterParam (R s : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))

/-- Definitional expansion of `Complex.annulusOuterParam`. -/
theorem Complex.annulusOuterParam_def (R s : ℝ) :
    Complex.annulusOuterParam R s =
      (R : ℂ) * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := by rfl

/-- Clockwise inner boundary parameterization $\sigma(s) = R^{-1} e^{-i(s - (2\pi R + 1)) R}$
on $[2\pi R + 1, 2\pi R + 1 + 2\pi R^{-1}]$ for $\mathcal{A}_R$ (Section 4.1, line 288). -/
noncomputable def Complex.annulusInnerParam (R s : ℝ) : ℂ :=
  (R⁻¹ : ℂ) * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))

/-- Definitional expansion of `Complex.annulusInnerParam`. -/
theorem Complex.annulusInnerParam_def (R s : ℝ) :
    Complex.annulusInnerParam R s =
      (R⁻¹ : ℂ) * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) := by
  rfl

/-- Two-component arclength boundary parameterization of $\mathcal{A}_R$. -/
noncomputable def Complex.annulusParam (R s : ℝ) : ℂ :=
  if s < 2 * Real.pi * R + 1 / 2 then Complex.annulusOuterParam R s
  else Complex.annulusInnerParam R s

/-- Definitional expansion of `Complex.annulusParam`. -/
theorem Complex.annulusParam_def (R s : ℝ) :
    Complex.annulusParam R s =
      if s < 2 * Real.pi * R + 1 / 2 then Complex.annulusOuterParam R s
      else Complex.annulusInnerParam R s := by rfl

private theorem hasDerivAt_annulusOuterParam {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (Complex.annulusOuterParam R)
      (Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t / R : ℝ)) (R⁻¹ : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const R⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ ((t / R : ℝ) : ℂ)) ((R⁻¹ : ℝ) : ℂ) s :=
    HasDerivAt.ofReal_comp h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t / R : ℝ) : ℂ))
      (Complex.I * ((R⁻¹ : ℝ) : ℂ)) s := h2.const_mul Complex.I
  have h4 := (Complex.hasDerivAt_exp _).comp s h3
  have h5 := h4.const_mul (R : ℂ)
  have hfun : (fun y : ℝ ↦ (R : ℂ) * (Complex.exp ∘ fun t : ℝ ↦ Complex.I * ((t / R : ℝ) : ℂ)) y) =
      Complex.annulusOuterParam R := rfl
  rw [hfun] at h5
  have hval : (R : ℂ) *
      (Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) * (Complex.I * ((R⁻¹ : ℝ) : ℂ))) =
      Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast
    field_simp [hR0]
  rwa [hval] at h5

private theorem deriv_annulusOuterParam {R : ℝ} (hR : 0 < R) (s : ℝ) :
    deriv (Complex.annulusOuterParam R) s =
      Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) :=
  (hasDerivAt_annulusOuterParam hR s).deriv

private theorem hasDerivAt_annulusInnerParam {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (Complex.annulusInnerParam R)
      (-Complex.I * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - (2 * Real.pi * R + 1)) * R) R s := by
    simpa using ((hasDerivAt_id s).sub_const (2 * Real.pi * R + 1)).mul_const R
  have h2 : HasDerivAt (fun t : ℝ ↦ (((t - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) (R : ℂ) s :=
    HasDerivAt.ofReal_comp h1
  have h3 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (((t - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))
      (-Complex.I * (R : ℂ)) s := h2.const_mul (-Complex.I)
  have h4 := (Complex.hasDerivAt_exp _).comp s h3
  have h5 := h4.const_mul (R⁻¹ : ℂ)
  have hfun : (fun y : ℝ ↦ (R⁻¹ : ℂ) *
      (Complex.exp ∘ fun t : ℝ ↦ -Complex.I * (((t - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) y) =
      Complex.annulusInnerParam R := rfl
  rw [hfun] at h5
  have hval : (R⁻¹ : ℂ) *
      (Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) *
        (-Complex.I * (R : ℂ))) =
      -Complex.I * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR0]
  rwa [hval] at h5

private theorem deriv_annulusInnerParam {R : ℝ} (hR : 0 < R) (s : ℝ) :
    deriv (Complex.annulusInnerParam R) s =
      -Complex.I * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) :=
  (hasDerivAt_annulusInnerParam hR s).deriv

private theorem annulusParam_eventuallyEq_outer {R s : ℝ} (hs : s < 2 * Real.pi * R + 1 / 2) :
    Complex.annulusParam R =ᶠ[𝓝 s] Complex.annulusOuterParam R := by
  filter_upwards [Iio_mem_nhds hs] with t ht
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

private theorem annulusParam_eventuallyEq_inner {R s : ℝ} (hs : 2 * Real.pi * R + 1 / 2 < s) :
    Complex.annulusParam R =ᶠ[𝓝 s] Complex.annulusInnerParam R := by
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr ht.le hlt)

private theorem image_annulusOuterParam_Icc {R : ℝ} (hR : 0 < R) :
    Complex.annulusOuterParam R '' Icc 0 (2 * Real.pi * R) = Metric.sphere (0 : ℂ) R := by
  ext z
  simp only [mem_image, mem_Icc, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨s, _, rfl⟩
    dsimp only [Complex.annulusOuterParam]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · intro hz
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; linarith
    let θ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hθ_lo : 0 ≤ θ := by
      dsimp only [θ]
      split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    have hθ_hi : θ ≤ 2 * Real.pi := by
      dsimp only [θ]
      split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · linarith [not_le.mp h]
    refine ⟨θ * R, ⟨mul_nonneg hθ_lo hR.le, mul_le_mul_of_nonneg_right hθ_hi hR.le⟩, ?_⟩
    dsimp only [Complex.annulusOuterParam]
    rw [mul_div_cancel_right₀ _ hR.ne']
    have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      dsimp only [θ]
      split_ifs with harg
      · ring_nf
      · push_cast
        rw [mul_add, Complex.exp_add,
          show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
        ring_nf
    rw [hexp_θ]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    exact h

private theorem image_annulusInnerParam_Icc {R : ℝ} (hR : 0 < R) :
    Complex.annulusInnerParam R ''
      Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹) =
      Metric.sphere (0 : ℂ) R⁻¹ := by
  let s₁ : ℝ := 2 * Real.pi * R + 1
  ext z
  simp only [mem_image, mem_Icc, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨s, _, rfl⟩
    dsimp only [Complex.annulusInnerParam]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      show -Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ) =
        ((-( (s - (2 * Real.pi * R + 1)) * R) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · intro hz
    have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; linarith
    let θ : ℝ := if 0 ≤ -Complex.arg z then -Complex.arg z else -Complex.arg z + 2 * Real.pi
    have hθ_lo : 0 ≤ θ := by
      dsimp only [θ]
      split_ifs with h
      · exact h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
    have hθ_hi : θ ≤ 2 * Real.pi := by
      dsimp only [θ]
      split_ifs with h
      · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · linarith [not_le.mp h]
    refine ⟨s₁ + θ * R⁻¹, ⟨by dsimp only [s₁]; linarith [mul_nonneg hθ_lo hRinv_pos.le],
      by dsimp only [s₁]; linarith [mul_le_mul_of_nonneg_right hθ_hi hRinv_pos.le]⟩, ?_⟩
    dsimp only [Complex.annulusInnerParam, s₁]
    have hsub : (2 * Real.pi * R + 1 + θ * R⁻¹ - (2 * Real.pi * R + 1)) * R = θ := by
      field_simp [hR.ne']; ring
    rw [hsub]
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
        Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      dsimp only [θ]
      split_ifs with harg
      · push_cast; ring_nf
      · push_cast
        have h1 : -Complex.I * (-(Complex.arg z : ℂ) + 2 * (Real.pi : ℂ)) =
            (Complex.arg z : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by ring
        rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    rw [hexp]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_inv] at h
    exact h

private theorem intervalIntegral_annulusOuterParam {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi * R),
      deriv (Complex.annulusOuterParam R) s • g (Complex.annulusOuterParam R s)) =
      TauCeti.Contour.Cycle.integral g (TauCeti.Contour.circleCycle 0 R) := by
  rw [TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral]
  have hsub := intervalIntegral.integral_comp_mul_right
    (fun s : ℝ ↦ (deriv (Complex.annulusOuterParam R) s •
      g (Complex.annulusOuterParam R s)) * (R : ℂ))
    hR.ne' (a := 0) (b := 2 * Real.pi)
  rw [zero_mul] at hsub
  have h1 : (∫ s in (0 : ℝ)..(2 * Real.pi * R),
      deriv (Complex.annulusOuterParam R) s • g (Complex.annulusOuterParam R s)) =
      R⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi * R),
        (deriv (Complex.annulusOuterParam R) s • g (Complex.annulusOuterParam R s)) * (R : ℂ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Complex.real_smul, smul_eq_mul]
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast
    field_simp [hR0]
  rw [h1, ← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_annulusOuterParam hR, deriv_circleMap]
  dsimp only [Complex.annulusOuterParam, circleMap]
  rw [mul_div_cancel_right₀ _ hR.ne', zero_add, smul_eq_mul, smul_eq_mul,
    mul_comm Complex.I (θ : ℂ)]
  ring

private theorem intervalIntegral_annulusInnerParam {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    (∫ s in (2 * Real.pi * R + 1)..(2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹),
      deriv (Complex.annulusInnerParam R) s • g (Complex.annulusInnerParam R s)) =
      TauCeti.Contour.Cycle.integral g (-TauCeti.Contour.circleCycle 0 R⁻¹) := by
  rw [map_neg, TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral]
  let s₁ : ℝ := 2 * Real.pi * R + 1
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s : ℝ ↦ deriv (Complex.annulusInnerParam R) s • g (Complex.annulusInnerParam R s))
    s₁ (a := 0) (b := 2 * Real.pi * R⁻¹)
  rw [add_zero] at hshift
  have hscale := intervalIntegral.integral_comp_mul_right
    (fun u : ℝ ↦ (deriv (Complex.annulusInnerParam R) (s₁ + u) •
      g (Complex.annulusInnerParam R (s₁ + u))) * ((R⁻¹ : ℝ) : ℂ))
    (inv_ne_zero hR.ne') (a := 0) (b := 2 * Real.pi)
  rw [zero_mul] at hscale
  have h1 : (∫ u in (0 : ℝ)..(2 * Real.pi * R⁻¹),
      deriv (Complex.annulusInnerParam R) (s₁ + u) •
        g (Complex.annulusInnerParam R (s₁ + u))) =
      R⁻¹⁻¹ • ∫ u in (0 : ℝ)..(2 * Real.pi * R⁻¹),
        (deriv (Complex.annulusInnerParam R) (s₁ + u) •
          g (Complex.annulusInnerParam R (s₁ + u))) * ((R⁻¹ : ℝ) : ℂ) := by
    rw [inv_inv, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Complex.real_smul, smul_eq_mul]
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast
    field_simp [hR0]
  rw [← hshift, h1, ← hscale]
  have hrefl := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (deriv (Complex.annulusInnerParam R) (s₁ + θ * R⁻¹) •
      g (Complex.annulusInnerParam R (s₁ + θ * R⁻¹))) * ((R⁻¹ : ℝ) : ℂ))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hrefl
  rw [← hrefl]
  simp only [intervalIntegral.integral_symm (a := 2 * Real.pi) (b := 0), neg_neg]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (E := ℂ) (μ := volume) fun φ _ ↦ ?_
  rw [deriv_annulusInnerParam hR, deriv_circleMap]
  dsimp only [Complex.annulusInnerParam, circleMap, s₁]
  have hsub : (2 * Real.pi * R + 1 + (2 * Real.pi - φ) * R⁻¹ - (2 * Real.pi * R + 1)) * R =
      2 * Real.pi - φ := by
    field_simp [hR.ne']; ring
  rw [hsub, smul_eq_mul, smul_eq_mul]
  have hexp : Complex.exp (-Complex.I * ((2 * Real.pi - φ : ℝ) : ℂ)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    push_cast
    have h2 : -Complex.I * (2 * (Real.pi : ℂ) - (φ : ℂ)) =
        (φ : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by ring
    rw [h2, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  rw [hexp, Complex.ofReal_inv]
  simp only [zero_add]
  ring

/-- **Two-Component Rectifiable Boundary Domain on $\mathcal{A}_R$** (Section 4.1, lines 265–268):
for $R > 1$, $\mathcal{A}_R = \{z : R^{-1} < |z| < R\}$ has outer boundary $\Gamma_R$ oriented
counterclockwise on $[0, 2\pi R]$ and inner boundary $\Gamma_r$ ($r = R^{-1}$) oriented clockwise
on $[2\pi R + 1, 2\pi R + 1 + 2\pi R^{-1}]$. -/
noncomputable def Complex.rectifiableBoundaryDomain_concentricAnnulus {R : ℝ} (hR : 1 < R) :
    Complex.RectifiableBoundaryDomain (Complex.concentricAnnulus R) where
  isOpen_domain := Complex.isOpen_concentricAnnulus R
  isBounded_domain :=
    (Complex.isBounded_closedConcentricAnnulus R).subset fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
  numComponents := 2
  leftEnd := ![0, 2 * Real.pi * R + 1]
  rightEnd := ![2 * Real.pi * R, 2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹]
  leftEnd_lt_rightEnd j := by
    fin_cases j
    · dsimp; positivity
    · dsimp
      have : 0 < 2 * Real.pi * R⁻¹ := by positivity
      linarith
  pairwise_disjoint_Icc i j hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      dsimp at hx1 hx2
      linarith [hx1.2, hx2.1]
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      dsimp at hx1 hx2
      linarith [hx1.1, hx2.2]
    · exact False.elim (hij rfl)
  param := Complex.annulusParam R
  continuousOn_param_Icc j := by
    fin_cases j
    · intro s hs
      dsimp at hs
      have hlt : s < 2 * Real.pi * R + 1 / 2 := by linarith [hs.2]
      exact ((hasDerivAt_annulusOuterParam (zero_lt_one.trans hR) s).continuousAt
        |>.continuousWithinAt).congr_of_eventuallyEq
        ((annulusParam_eventuallyEq_outer (R := R) (s := s) hlt).filter_mono nhdsWithin_le_nhds)
        ((annulusParam_eventuallyEq_outer (R := R) (s := s) hlt).eq_of_nhds)
    · intro s hs
      dsimp at hs
      have hgt : 2 * Real.pi * R + 1 / 2 < s := by linarith [hs.1]
      exact ((hasDerivAt_annulusInnerParam (zero_lt_one.trans hR) s).continuousAt
        |>.continuousWithinAt).congr_of_eventuallyEq
        ((annulusParam_eventuallyEq_inner (R := R) (s := s) hgt).filter_mono nhdsWithin_le_nhds)
        ((annulusParam_eventuallyEq_inner (R := R) (s := s) hgt).eq_of_nhds)
  injOn_param := by
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hRne : R ≠ R⁻¹ := ne_of_gt (lt_trans (inv_lt_one_of_one_lt₀ hR) hR)
    let s₁ : ℝ := 2 * Real.pi * R + 1
    have hval0 : ∀ s ∈ Ico 0 (2 * Real.pi * R),
        Complex.annulusParam R s = Complex.annulusOuterParam R s ∧
          ‖Complex.annulusParam R s‖ = R := by
      intro s hs
      have h1 :=
        (annulusParam_eventuallyEq_outer (R := R) (s := s) (by linarith [hs.2])).eq_of_nhds
      refine ⟨h1, ?_⟩
      rw [h1]; dsimp only [Complex.annulusOuterParam]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hval1 : ∀ s ∈ Ico s₁ (s₁ + 2 * Real.pi * R⁻¹),
        Complex.annulusParam R s = Complex.annulusInnerParam R s ∧
          ‖Complex.annulusParam R s‖ = R⁻¹ := by
      intro s hs
      have h1 :=
        (annulusParam_eventuallyEq_inner (R := R) (s := s) (by linarith [hs.1])).eq_of_nhds
      refine ⟨h1, ?_⟩
      rw [h1]; dsimp only [Complex.annulusInnerParam]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
        show -Complex.I * (((s - s₁) * R : ℝ) : ℂ) =
          ((-((s - s₁) * R) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    intro s hs t ht heq
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hs ht
    rcases hs with hs0 | hs1 <;> rcases ht with ht0 | ht1
    · rw [(hval0 s hs0).1, (hval0 t ht0).1] at heq
      dsimp only [Complex.annulusOuterParam] at heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne') heq)
      rw [mul_comm Complex.I ((s / R : ℝ) : ℂ), mul_comm Complex.I ((t / R : ℝ) : ℂ),
        show (k : ℂ) * (2 * Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← add_mul, ← Complex.ofReal_add] at hk
      have him := congrArg Complex.im hk
      simp only [Complex.mul_I_im, Complex.ofReal_re] at him
      have hs_lo : 0 ≤ s / R := div_nonneg hs0.1 hR_pos.le
      have hs_hi : s / R < 2 * Real.pi := (div_lt_iff₀ hR_pos).mpr hs0.2
      have ht_lo : 0 ≤ t / R := div_nonneg ht0.1 hR_pos.le
      have ht_hi : t / R < 2 * Real.pi := (div_lt_iff₀ hR_pos).mpr ht0.2
      have hk_int : (-1 : ℤ) < k ∧ k < 1 := by
        exact_mod_cast (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
          (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
      exact (div_left_inj₀ hR_pos.ne').mp him
    · have hnorm := congrArg norm heq
      rw [(hval0 s hs0).2, (hval1 t ht1).2] at hnorm
      exact False.elim (hRne hnorm)
    · have hnorm := congrArg norm heq
      rw [(hval1 s hs1).2, (hval0 t ht0).2] at hnorm
      exact False.elim (hRne.symm hnorm)
    · rw [(hval1 s hs1).1, (hval1 t ht1).1] at heq
      dsimp only [Complex.annulusInnerParam] at heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')) heq)
      have hre_I : ∀ u : ℝ, -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := fun u ↦ by
        push_cast; ring
      rw [hre_I ((s - (2 * Real.pi * R + 1)) * R), hre_I ((t - (2 * Real.pi * R + 1)) * R),
        show (k : ℂ) * (2 * Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← add_mul, ← Complex.ofReal_add] at hk
      have him := congrArg Complex.im hk
      simp only [Complex.mul_I_im, Complex.ofReal_re] at him
      have hs_lo : 0 ≤ (s - s₁) * R := mul_nonneg (sub_nonneg.mpr hs1.1) hR_pos.le
      have hs_hi : (s - s₁) * R < 2 * Real.pi := by
        calc (s - s₁) * R < (2 * Real.pi * R⁻¹) * R :=
            mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr hs1.2) hR_pos
          _ = 2 * Real.pi := by field_simp [hR_pos.ne']
      have ht_lo : 0 ≤ (t - s₁) * R := mul_nonneg (sub_nonneg.mpr ht1.1) hR_pos.le
      have ht_hi : (t - s₁) * R < 2 * Real.pi := by
        calc (t - s₁) * R < (2 * Real.pi * R⁻¹) * R :=
            mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr ht1.2) hR_pos
          _ = 2 * Real.pi := by field_simp [hR_pos.ne']
      have hk_int : (-1 : ℤ) < k ∧ k < 1 := by
        exact_mod_cast (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
          (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
      have hneg : (s - s₁) * R = (t - s₁) * R := by dsimp only [s₁]; linarith
      have hsub := mul_right_cancel₀ hR_pos.ne' hneg
      linarith
  param_endpoints j := by
    have hR_pos : 0 < R := zero_lt_one.trans hR
    fin_cases j
    · dsimp
      have hpiR : 0 < 2 * Real.pi * R := by positivity
      have h0 : Complex.annulusParam R 0 = Complex.annulusOuterParam R 0 :=
        (annulusParam_eventuallyEq_outer (R := R) (s := 0) (by linarith)).eq_of_nhds
      have h1 : Complex.annulusParam R (2 * Real.pi * R) =
          Complex.annulusOuterParam R (2 * Real.pi * R) :=
        (annulusParam_eventuallyEq_outer (R := R) (s := 2 * Real.pi * R) (by linarith)).eq_of_nhds
      rw [h0, h1]
      dsimp only [Complex.annulusOuterParam]
      rw [zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        mul_div_cancel_right₀ _ hR_pos.ne']
      push_cast
      rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    · dsimp
      let s₁ : ℝ := 2 * Real.pi * R + 1
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      have h0 : Complex.annulusParam R s₁ = Complex.annulusInnerParam R s₁ :=
        (annulusParam_eventuallyEq_inner (R := R) (s := s₁)
          (by dsimp only [s₁]; linarith)).eq_of_nhds
      have h1 : Complex.annulusParam R (s₁ + 2 * Real.pi * R⁻¹) =
          Complex.annulusInnerParam R (s₁ + 2 * Real.pi * R⁻¹) :=
        (annulusParam_eventuallyEq_inner (R := R) (s := s₁ + 2 * Real.pi * R⁻¹)
          (by dsimp only [s₁]; linarith [mul_pos (by positivity : 0 < 2 * Real.pi) hRinv_pos]))
          |>.eq_of_nhds
      rw [h0, h1]
      dsimp only [Complex.annulusInnerParam, s₁]
      rw [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hsub : (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹ - (2 * Real.pi * R + 1)) * R =
          2 * Real.pi := by
        field_simp [hR_pos.ne']; ring
      rw [hsub]
      push_cast
      rw [show -Complex.I * (2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  frontier_eq_image := by
    have hR_pos : 0 < R := zero_lt_one.trans hR
    rw [Complex.frontier_concentricAnnulus_eq hR]
    have hunion : (⋃ j : Fin 2,
        Icc ((![0, 2 * Real.pi * R + 1] : Fin 2 → ℝ) j)
          ((![2 * Real.pi * R, 2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹] : Fin 2 → ℝ) j)) =
        Icc 0 (2 * Real.pi * R) ∪
          Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹) := by
      ext x; simp [Fin.exists_fin_two]
    rw [hunion, image_union]
    have himg0 : Complex.annulusParam R '' Icc 0 (2 * Real.pi * R) =
        Complex.annulusOuterParam R '' Icc 0 (2 * Real.pi * R) :=
      image_congr fun s hs ↦
        (annulusParam_eventuallyEq_outer (R := R) (s := s) (by linarith [hs.2])).eq_of_nhds
    have himg1 : Complex.annulusParam R ''
        Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹) =
        Complex.annulusInnerParam R ''
          Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹) :=
      image_congr fun s hs ↦
        (annulusParam_eventuallyEq_inner (R := R) (s := s) (by linarith [hs.1])).eq_of_nhds
    rw [himg0, himg1, image_annulusOuterParam_Icc hR_pos, image_annulusInnerParam_Icc hR_pos]
  ae_differentiableAt_and_norm_deriv := by
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hmeas : MeasurableSet (⋃ j : Fin 2,
        Icc ((![0, 2 * Real.pi * R + 1] : Fin 2 → ℝ) j)
          ((![2 * Real.pi * R, 2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹] : Fin 2 → ℝ) j)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with s hs
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mem_Icc] at hs
    rcases hs with hs0 | hs1
    · have hlt : s < 2 * Real.pi * R + 1 / 2 := by linarith [hs0.2]
      have heq := annulusParam_eventuallyEq_outer (R := R) (s := s) hlt
      refine ⟨(hasDerivAt_annulusOuterParam hR_pos s).differentiableAt.congr_of_eventuallyEq heq,
        ?_⟩
      rw [heq.deriv_eq, deriv_annulusOuterParam hR_pos s, norm_mul, Complex.norm_I, one_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · have hgt : 2 * Real.pi * R + 1 / 2 < s := by linarith [hs1.1]
      have heq := annulusParam_eventuallyEq_inner (R := R) (s := s) hgt
      refine ⟨(hasDerivAt_annulusInnerParam hR_pos s).differentiableAt.congr_of_eventuallyEq heq,
        ?_⟩
      rw [heq.deriv_eq, deriv_annulusInnerParam hR_pos s, norm_mul, norm_neg, Complex.norm_I,
        one_mul, show -Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ) =
          ((-( (s - (2 * Real.pi * R + 1)) * R) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  scalar_cauchy {U} hU hU_sub {f} hf z hz := by
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
    rw [Complex.mem_concentricAnnulus_iff] at hz
    let g : ℂ → ℂ := fun w ↦ f w * (w - z)⁻¹
    let C_ann : TauCeti.Contour.Cycle :=
      TauCeti.Contour.circleCycle 0 R - TauCeti.Contour.circleCycle 0 R⁻¹
    have hdisj : Disjoint (Icc (0 : ℝ) (2 * Real.pi * R))
        (Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have hint_outer : IntegrableOn
        (fun s ↦ f (Complex.annulusParam R s) *
          ((Complex.annulusParam R s - z)⁻¹ * deriv (Complex.annulusParam R) s))
        (Icc 0 (2 * Real.pi * R)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      have hcont_p : ContinuousOn (Complex.annulusParam R) (Icc 0 (2 * Real.pi * R)) := by
        intro s hs
        have hlt : s < 2 * Real.pi * R + 1 / 2 := by linarith [hs.2]
        exact ((hasDerivAt_annulusOuterParam hR_pos s).continuousAt
          |>.continuousWithinAt).congr_of_eventuallyEq
          ((annulusParam_eventuallyEq_outer (R := R) (s := s) hlt).filter_mono nhdsWithin_le_nhds)
          ((annulusParam_eventuallyEq_outer (R := R) (s := s) hlt).eq_of_nhds)
      have hcont_d : ContinuousOn (deriv (Complex.annulusParam R)) (Icc 0 (2 * Real.pi * R)) := by
        have hc : Continuous (fun s : ℝ ↦
            Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))) := by fun_prop
        refine hc.continuousOn.congr fun s hs ↦ ?_
        have hlt : s < 2 * Real.pi * R + 1 / 2 := by linarith [hs.2]
        rw [(annulusParam_eventuallyEq_outer (R := R) (s := s) hlt).deriv_eq,
          deriv_annulusOuterParam hR_pos s]
      have hmemU : ∀ s ∈ Icc 0 (2 * Real.pi * R), Complex.annulusParam R s ∈ U := by
        intro s hs
        have heq :=
          (annulusParam_eventuallyEq_outer (R := R) (s := s) (by linarith [hs.2])).eq_of_nhds
        rw [heq]
        refine hU_sub ?_
        rw [Complex.closure_concentricAnnulus_eq hR, Complex.mem_closedConcentricAnnulus_iff]
        have hnorm : ‖Complex.annulusOuterParam R s‖ = R := by
          dsimp only [Complex.annulusOuterParam]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm]
        exact ⟨(inv_lt_one_of_one_lt₀ hR).le.trans hR.le, le_rfl⟩
      have hne_z : ∀ s ∈ Icc 0 (2 * Real.pi * R), Complex.annulusParam R s - z ≠ 0 := by
        intro s hs
        have heq :=
          (annulusParam_eventuallyEq_outer (R := R) (s := s) (by linarith [hs.2])).eq_of_nhds
        rw [heq, sub_ne_zero]
        intro h0
        have hnorm : ‖Complex.annulusOuterParam R s‖ = R := by
          dsimp only [Complex.annulusOuterParam]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith [h0 ▸ hnorm, hz.2]
      exact (hf.continuousOn.comp hcont_p hmemU).mul
        (((hcont_p.sub continuousOn_const).inv₀ hne_z).mul hcont_d)
    have hint_inner : IntegrableOn
        (fun s ↦ f (Complex.annulusParam R s) *
          ((Complex.annulusParam R s - z)⁻¹ * deriv (Complex.annulusParam R) s))
        (Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      have hcont_p : ContinuousOn (Complex.annulusParam R)
          (Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹)) := by
        intro s hs
        have hgt : 2 * Real.pi * R + 1 / 2 < s := by linarith [hs.1]
        exact ((hasDerivAt_annulusInnerParam hR_pos s).continuousAt
          |>.continuousWithinAt).congr_of_eventuallyEq
          ((annulusParam_eventuallyEq_inner (R := R) (s := s) hgt).filter_mono nhdsWithin_le_nhds)
          ((annulusParam_eventuallyEq_inner (R := R) (s := s) hgt).eq_of_nhds)
      have hcont_d : ContinuousOn (deriv (Complex.annulusParam R))
          (Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹)) := by
        have hc : Continuous (fun s : ℝ ↦
            -Complex.I *
              Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))) := by
          fun_prop
        refine hc.continuousOn.congr fun s hs ↦ ?_
        have hgt : 2 * Real.pi * R + 1 / 2 < s := by linarith [hs.1]
        rw [(annulusParam_eventuallyEq_inner (R := R) (s := s) hgt).deriv_eq,
          deriv_annulusInnerParam hR_pos s]
      have hmemU : ∀ s ∈ Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹),
          Complex.annulusParam R s ∈ U := by
        intro s hs
        have heq :=
          (annulusParam_eventuallyEq_inner (R := R) (s := s) (by linarith [hs.1])).eq_of_nhds
        rw [heq]
        refine hU_sub ?_
        rw [Complex.closure_concentricAnnulus_eq hR, Complex.mem_closedConcentricAnnulus_iff]
        have hnorm : ‖Complex.annulusInnerParam R s‖ = R⁻¹ := by
          dsimp only [Complex.annulusInnerParam]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
            show -Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ) =
              ((-( (s - (2 * Real.pi * R + 1)) * R) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm]
        exact ⟨le_rfl, (inv_lt_one_of_one_lt₀ hR).le.trans hR.le⟩
      have hne_z : ∀ s ∈ Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹),
          Complex.annulusParam R s - z ≠ 0 := by
        intro s hs
        have heq :=
          (annulusParam_eventuallyEq_inner (R := R) (s := s) (by linarith [hs.1])).eq_of_nhds
        rw [heq, sub_ne_zero]
        intro h0
        have hnorm : ‖Complex.annulusInnerParam R s‖ = R⁻¹ := by
          dsimp only [Complex.annulusInnerParam]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
            show -Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ) =
              ((-( (s - (2 * Real.pi * R + 1)) * R) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith [h0 ▸ hnorm, hz.1]
      exact (hf.continuousOn.comp hcont_p hmemU).mul
        (((hcont_p.sub continuousOn_const).inv₀ hne_z).mul hcont_d)
    have hunion : (⋃ j : Fin 2,
        Icc ((![0, 2 * Real.pi * R + 1] : Fin 2 → ℝ) j)
          ((![2 * Real.pi * R, 2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹] : Fin 2 → ℝ) j)) =
        Icc 0 (2 * Real.pi * R) ∪
          Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹) := by
      ext x; simp [Fin.exists_fin_two]
    have hsplit : (∫ s in (⋃ j : Fin 2,
        Icc ((![0, 2 * Real.pi * R + 1] : Fin 2 → ℝ) j)
          ((![2 * Real.pi * R, 2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹] : Fin 2 → ℝ) j)),
        f (Complex.annulusParam R s) *
          ((Complex.annulusParam R s - z)⁻¹ * deriv (Complex.annulusParam R) s)) =
        TauCeti.Contour.Cycle.integral g C_ann := by
      rw [hunion, setIntegral_union hdisj measurableSet_Icc hint_outer hint_inner,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity))]
      have hI1 : (∫ s in (0 : ℝ)..(2 * Real.pi * R),
          f (Complex.annulusParam R s) *
            ((Complex.annulusParam R s - z)⁻¹ * deriv (Complex.annulusParam R) s)) =
          ∫ s in (0 : ℝ)..(2 * Real.pi * R),
            deriv (Complex.annulusOuterParam R) s • g (Complex.annulusOuterParam R s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by positivity)] at hs
        have heq := annulusParam_eventuallyEq_outer (R := R) (s := s) (by linarith [hs.2])
        rw [heq.eq_of_nhds, heq.deriv_eq, smul_eq_mul]
        dsimp only [g]; ring
      have hI2 : (∫ s in (2 * Real.pi * R + 1)..(2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹),
          f (Complex.annulusParam R s) *
            ((Complex.annulusParam R s - z)⁻¹ * deriv (Complex.annulusParam R) s)) =
          ∫ s in (2 * Real.pi * R + 1)..(2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹),
            deriv (Complex.annulusInnerParam R) s • g (Complex.annulusInnerParam R s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (le_add_of_nonneg_right (by positivity))] at hs
        have heq := annulusParam_eventuallyEq_inner (R := R) (s := s) (by linarith [hs.1])
        rw [heq.eq_of_nhds, heq.deriv_eq, smul_eq_mul]
        dsimp only [g]; ring
      rw [hI1, hI2, intervalIntegral_annulusOuterParam hR_pos g,
        intervalIntegral_annulusInnerParam hR_pos g, ← map_add, ← sub_eq_add_neg]
    let δ : ℝ := min ((‖z‖ - R⁻¹) / 2) ((R - ‖z‖) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hz.1)) (half_pos (sub_pos.mpr hz.2))
    have hδ_lo : δ < ‖z‖ - R⁻¹ := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hz.1))
    have hδ_hi : δ < R - ‖z‖ := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hz.2))
    have hball_ann : Metric.closedBall z δ ⊆ Complex.concentricAnnulus R := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [Complex.mem_concentricAnnulus_iff]
      refine ⟨?_, ?_⟩
      · have h1 : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by
          have := norm_sub_norm_le z w
          rw [norm_sub_rev] at this
          linarith
        linarith
      · have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - z) z
        linarith
    let C_z : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle z δ
    have hg_diff : DifferentiableOn ℂ g (U \ {z}) :=
      (hf.mono sdiff_subset).mul
        ((differentiableOn_id.sub (differentiableOn_const z)).inv
          fun _ hw ↦ sub_ne_zero.mpr hw.2)
    have hC_in : TauCeti.Contour.Cycle.IsIn C_ann (U \ {z}) := by
      rw [TauCeti.Contour.Cycle.isIn_iff]
      intro w hw
      have hsub : TauCeti.Contour.Cycle.trace C_ann ⊆
          frontier (Complex.concentricAnnulus R) := by
        rw [Complex.frontier_concentricAnnulus_eq hR]
        dsimp only [C_ann]
        rw [sub_eq_add_neg]
        refine (TauCeti.Contour.Cycle.trace_add_subset _ _).trans ?_
        rw [TauCeti.Contour.Cycle.trace_neg, TauCeti.Contour.Cycle.trace_circleCycle,
          TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR_pos, abs_of_pos hRinv_pos]
      have hw_fr := hsub hw
      rw [(Complex.isOpen_concentricAnnulus R).frontier_eq] at hw_fr
      refine ⟨hU_sub hw_fr.1, fun hwz ↦ hw_fr.2 (hwz ▸ ?_)⟩
      rw [Complex.mem_concentricAnnulus_iff]
      exact hz
    have hD_in : TauCeti.Contour.Cycle.IsIn C_z (U \ {z}) := by
      rw [TauCeti.Contour.Cycle.isIn_iff]
      intro w hw
      dsimp only [C_z] at hw
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hδ_pos] at hw
      have hw_ann : w ∈ Complex.concentricAnnulus R :=
        hball_ann (Metric.sphere_subset_closedBall hw)
      refine ⟨hU_sub (subset_closure hw_ann), fun hwz ↦ ?_⟩
      rw [Metric.mem_sphere, hwz, dist_self] at hw
      linarith
    have hCU : TauCeti.Contour.Cycle.IsNullHomologous C_ann U := by
      rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
      intro w hwU
      have hw_not_ann : w ∉ Complex.closedConcentricAnnulus R := fun hw ↦
        hwU (hU_sub ((Complex.closure_concentricAnnulus_eq hR).symm ▸ hw))
      rw [Complex.mem_closedConcentricAnnulus_iff, not_and_or] at hw_not_ann
      dsimp only [C_ann]
      rw [map_sub]
      rcases hw_not_ann with hlo | hhi
      · push Not at hlo
        have hw1 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R) = 1 :=
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (by rw [dist_zero_right]; exact hlo.trans ((inv_lt_one_of_one_lt₀ hR).trans hR))
        have hw2 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R⁻¹) = 1 :=
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (by rw [dist_zero_right]; exact hlo)
        rw [hw1, hw2, sub_self]
      · push Not at hhi
        have hw1 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R) = 0 :=
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR_pos.le
            (by rw [dist_zero_right]; exact hhi)
        have hw2 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R⁻¹) = 0 :=
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hRinv_pos.le
            (by rw [dist_zero_right]; exact ((inv_lt_one_of_one_lt₀ hR).trans hR).trans hhi)
        rw [hw1, hw2, sub_self]
    have hDU : TauCeti.Contour.Cycle.IsNullHomologous C_z U := by
      rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
      intro w hwU
      have hw_not_ball : w ∉ Metric.closedBall z δ :=
        fun hw ↦ hwU (hU_sub (subset_closure (hball_ann hw)))
      rw [Metric.mem_closedBall, not_le] at hw_not_ball
      exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hδ_pos.le
        hw_not_ball
    have hCD : ∀ w ∈ ({z} : Set ℂ),
        TauCeti.Contour.Cycle.windingNumber w C_ann =
          TauCeti.Contour.Cycle.windingNumber w C_z := by
      intro w hw
      rw [mem_singleton_iff] at hw
      subst hw
      dsimp only [C_ann, C_z]
      rw [map_sub]
      have hw1 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R) = 1 :=
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_zero_right]; exact hz.2)
      have hw2 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle 0 R⁻¹) = 0 :=
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hRinv_pos.le
          (by rw [dist_zero_right]; exact hz.1)
      have hw3 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle w δ) = 1 :=
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_self]; exact hδ_pos)
      rw [hw1, hw2, hw3, sub_zero]
    have heq_cyc := TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq
      hU isClosed_singleton hg_diff hC_in hD_in hCU hDU hCD
    rw [hsplit, heq_cyc]
    dsimp only [C_z]
    rw [TauCeti.Contour.Cycle.integral_circleCycle]
    have hcirc : (∮ w in C(z, δ), (w - z)⁻¹ • f w) =
        (2 * (Real.pi : ℂ) * Complex.I) • f z :=
      (hf.mono (hball_ann.trans (subset_closure.trans hU_sub))).circleIntegral_sub_inv_smul
        (Metric.mem_ball_self hδ_pos)
    have hcongr_circ : (∮ w in C(z, δ), g w) = ∮ w in C(z, δ), (w - z)⁻¹ • f w := by
      refine circleIntegral.integral_congr hδ_pos.le fun w _ ↦ ?_
      dsimp only [g]
      rw [smul_eq_mul, mul_comm]
    rw [hcongr_circ, hcirc, smul_eq_mul]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2piI]

@[simp, grind =]
theorem Complex.rectifiableBoundaryDomain_concentricAnnulus_param {R : ℝ} (hR : 1 < R) :
    (Complex.rectifiableBoundaryDomain_concentricAnnulus hR).param =
      Complex.annulusParam R := by rfl

@[simp, grind =]
theorem Complex.rectifiableBoundaryDomain_concentricAnnulus_paramDomain {R : ℝ} (hR : 1 < R) :
    (Complex.rectifiableBoundaryDomain_concentricAnnulus hR).paramDomain =
      Icc 0 (2 * Real.pi * R) ∪
        Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹) := by
  ext s
  simp [Complex.RectifiableBoundaryDomain.paramDomain_def,
    Complex.rectifiableBoundaryDomain_concentricAnnulus, Fin.exists_fin_two]

section ConcentricAnnulusSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem spectrum_subset_concentricAnnulus_of_lt
    [Nontrivial H] {A : H →L[ℂ] H} {R : ℝ} (hR : 1 < R) (hA_norm : ‖A‖ < R)
    (h0_res : (0 : ℂ) ∈ resolventSet ℂ A) (hAinv_norm : ‖resolvent A (0 : ℂ)‖ < R) :
    spectrum ℂ A ⊆ Complex.concentricAnnulus R := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  intro z hz
  rw [Complex.mem_concentricAnnulus_iff]
  refine ⟨?_, (spectrum.norm_le_norm_of_mem hz).trans_lt hA_norm⟩
  have hu0 : IsUnit (algebraMap ℂ (H →L[ℂ] H) 0 - A) :=
    spectrum.mem_resolventSet_iff.mp h0_res
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact spectrum.mem_iff.mp hz hu0
  have hinv_A : resolvent A (0 : ℂ) * (-A) = 1 := by
    have h := Ring.inverse_mul_cancel (algebraMap ℂ (H →L[ℂ] H) 0 - A) hu0
    simpa [resolvent, Algebra.algebraMap_eq_smul_one] using h
  have hA_inv : (-A) * resolvent A (0 : ℂ) = 1 := by
    have h := Ring.mul_inverse_cancel (algebraMap ℂ (H →L[ℂ] H) 0 - A) hu0
    simpa [resolvent, Algebra.algebraMap_eq_smul_one] using h
  have hsp_inv : (-z)⁻¹ ∈ spectrum ℂ (resolvent A (0 : ℂ)) := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    apply spectrum.mem_iff.mp hz
    let v : H →L[ℂ] H := (-z)⁻¹ • (resolvent A (0 : ℂ) * (u⁻¹ : (H →L[ℂ] H)ˣ))
    have hfac : algebraMap ℂ (H →L[ℂ] H) z - A =
        (-z) • ((algebraMap ℂ (H →L[ℂ] H) (-z)⁻¹ - resolvent A (0 : ℂ)) * (-A)) := by
      simp only [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, hinv_A,
        smul_sub, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hz0), one_smul]
      module
    refine ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - A, v, ?_, ?_⟩, rfl⟩
    · calc (algebraMap ℂ (H →L[ℂ] H) z - A) * v
          = (-z) • (((algebraMap ℂ (H →L[ℂ] H) (-z)⁻¹ - resolvent A (0 : ℂ)) * (-A)) *
              ((-z)⁻¹ • (resolvent A (0 : ℂ) * (u⁻¹ : (H →L[ℂ] H)ˣ)))) := by
            rw [hfac, smul_mul_assoc]
        _ = ((-z) * (-z)⁻¹) • ((↑u : H →L[ℂ] H) *
              (((-A) * resolvent A (0 : ℂ)) * (u⁻¹ : (H →L[ℂ] H)ˣ))) := by
            rw [hu, mul_smul_comm, smul_smul, mul_assoc, mul_assoc]
        _ = 1 := by
            rw [mul_inv_cancel₀ (neg_ne_zero.mpr hz0), one_smul, hA_inv, one_mul, Units.mul_inv]
    · calc v * (algebraMap ℂ (H →L[ℂ] H) z - A)
          = ((-z)⁻¹ • (resolvent A (0 : ℂ) * (u⁻¹ : (H →L[ℂ] H)ˣ))) *
              ((-z) • ((algebraMap ℂ (H →L[ℂ] H) (-z)⁻¹ - resolvent A (0 : ℂ)) * (-A))) := by
            rw [hfac]
        _ = ((-z)⁻¹ * (-z)) • (resolvent A (0 : ℂ) *
              (((u⁻¹ : (H →L[ℂ] H)ˣ) * (↑u : H →L[ℂ] H)) * (-A))) := by
            rw [hu, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_assoc]
        _ = 1 := by
            rw [inv_mul_cancel₀ (neg_ne_zero.mpr hz0), one_smul, Units.inv_mul, one_mul, hinv_A]
  have hnorm_inv := (spectrum.norm_le_norm_of_mem hsp_inv).trans_lt hAinv_norm
  rw [norm_inv, norm_neg] at hnorm_inv
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact (inv_lt_comm₀ hz_pos hR_pos).mp hnorm_inv

/-- **Concentric Annulus $2$-Spectral Set Theorem (Strict Bounds, Section 4.1, lines 264–300)**:
for $1 < R$, $\|A\| < R$, $0 \in \rho(A)$, and $\|(A - 0 I)^{-1}\| < R$, the closed concentric
annulus $\overline{\mathcal{A}_R} = \{z \in \mathbb{C} : R^{-1} \le |z| \le R\}$ is a
$2$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two_of_lt
    (A : H →L[ℂ] H) {R : ℝ} (hR : 1 < R) (hA_norm : ‖A‖ < R)
    (h0_res : (0 : ℂ) ∈ resolventSet ℂ A) (hAinv_norm : ‖resolvent A (0 : ℂ)‖ < R) :
    ContinuousLinearMap.IsKSpectralSet A (Complex.closedConcentricAnnulus R) 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact
      (Complex.isCompact_closedConcentricAnnulus R)]
    refine ⟨fun z hz ↦ False.elim (spectrum.mem_iff.mp hz
      ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - A, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩),
      fun p q _ ↦ ?_⟩
    have h0 : ContinuousLinearMap.ratEval A p q = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact mul_nonneg (by norm_num) (Complex.uniformNormOn_nonneg _ _)
  · let D := Complex.rectifiableBoundaryDomain_concentricAnnulus hR
    have hsp : spectrum ℂ A ⊆ Complex.concentricAnnulus R :=
      spectrum_subset_concentricAnnulus_of_lt hR hA_norm h0_res hAinv_norm
    let lam : ℝ → ℝ := fun s ↦
      if s < 2 * Real.pi * R + 1 / 2 then (2 * Real.pi * R)⁻¹ else -(R / (2 * Real.pi))
    have hlam_meas : AEStronglyMeasurable lam (volume.restrict D.paramDomain) := by
      refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hlam_bdd : ∃ M : ℝ, ∀ s ∈ D.paramDomain, |lam s| ≤ M := by
      refine ⟨max (2 * Real.pi * R)⁻¹ (R / (2 * Real.pi)), fun s _ ↦ ?_⟩
      dsimp only [lam]
      split_ifs
      · rw [abs_of_pos (by positivity)]
        exact le_max_left _ _
      · rw [abs_neg, abs_of_pos (by positivity)]
        exact le_max_right _ _
    have hN : ∀ᵐ s ∂volume.restrict D.paramDomain,
        (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
      filter_upwards [ae_restrict_mem D.measurableSet_paramDomain] with s hs
      have hσ_not_sp : D.param s ∉ spectrum ℂ A :=
        fun hmem ↦ D.param_notMem_domain hs (hsp hmem)
      rw [Complex.RectifiableBoundaryDomain.paramDomain_def, mem_iUnion] at hs
      obtain ⟨⟨idx, hidx⟩, hsj⟩ := hs
      rw [Complex.RectifiableBoundaryDomain.modifiedDoubleLayerKernel_def,
        Complex.RectifiableBoundaryDomain.outwardNormal_def]
      rcases idx with _ | _ | idx
      · dsimp [D, Complex.rectifiableBoundaryDomain_concentricAnnulus] at hsj ⊢
        have hlt : s < 2 * Real.pi * R + 1 / 2 := by linarith [hsj.2]
        have heq := annulusParam_eventuallyEq_outer (R := R) (s := s) hlt
        have hlam_eq : lam s = (2 * Real.pi * R)⁻¹ :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
        have hσ_out_not_sp : Complex.annulusOuterParam R s ∉ spectrum ℂ A := by
          rwa [← heq.eq_of_nhds]
        rw [heq.eq_of_nhds, heq.deriv_eq, deriv_annulusOuterParam hR_pos s, hlam_eq]
        let u : ℂ := Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        have hσ₀' : ‖Complex.I * u‖ = 1 := by
          rw [norm_mul, Complex.norm_I, hu_norm, mul_one]
        have hR_eq : ‖Complex.annulusOuterParam R s - 0‖ = R := by
          dsimp only [Complex.annulusOuterParam]
          rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
            hu_norm, mul_one]
        have hdisk : Metric.closedBall (0 : ℂ) R ⊆
            Complex.outwardHalfPlane (Complex.annulusOuterParam R s) (Complex.I * u) := by
          intro z hz
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          rw [Complex.mem_outwardHalfPlane_iff_re_outwardNormal,
            mul_div_cancel_left₀ _ Complex.I_ne_zero]
          dsimp only [Complex.annulusOuterParam]
          rw [star_sub, mul_sub, sub_re]
          have huu : u * star u = 1 := by
            rw [Complex.star_def, mul_comm, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
          have h1 : (u * star ((R : ℂ) * u)).re = R := by
            have hm : u * star ((R : ℂ) * u) = (R : ℂ) := by
              rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← mul_assoc,
                huu, one_mul]
            rw [hm, Complex.ofReal_re]
          have h2 : (u * star z).re ≤ ‖u * star z‖ := Complex.re_le_norm _
          rw [norm_mul, hu_norm, one_mul, norm_star] at h2
          linarith
        exact (ContinuousLinearMap.doubleLayerKernel_sub_inv_two_pi_mul_isPositive A
          hσ_out_not_sp hσ₀' hR_eq hdisk (by simpa using hA_norm.le)).2
      · dsimp [D, Complex.rectifiableBoundaryDomain_concentricAnnulus] at hsj ⊢
        have hgt : 2 * Real.pi * R + 1 / 2 < s := by linarith [hsj.1]
        have heq := annulusParam_eventuallyEq_inner (R := R) (s := s) hgt
        have hlam_eq : lam s = -(R / (2 * Real.pi)) :=
          ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr hgt.le hlt)
        have hσ_in_not_sp : Complex.annulusInnerParam R s ∉ spectrum ℂ A := by
          rwa [← heq.eq_of_nhds]
        rw [heq.eq_of_nhds, heq.deriv_eq, deriv_annulusInnerParam hR_pos s, hlam_eq]
        have hcoef : (-(R / (2 * Real.pi)) : ℝ) • (1 : H →L[ℂ] H) =
            (-(((2 * Real.pi * R⁻¹)⁻¹ : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          congr 1
          simp only [Complex.coe_algebraMap]
          push_cast
          field_simp [Real.pi_ne_zero, hR_pos.ne']
        rw [hcoef, neg_smul, sub_neg_eq_add]
        let u : ℂ := Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [show -Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ) =
              ((-( (s - (2 * Real.pi * R + 1)) * R) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hσ₀' : ‖-Complex.I * u‖ = 1 := by
          rw [norm_mul, norm_neg, Complex.norm_I, hu_norm, mul_one]
        have hdir : Complex.annulusInnerParam R s - 0 =
            Complex.I * ((R⁻¹ : ℝ) : ℂ) * (-Complex.I * u) := by
          dsimp only [Complex.annulusInnerParam]
          rw [sub_zero]
          calc (R⁻¹ : ℂ) * u = (-(Complex.I ^ 2)) * ((R⁻¹ : ℂ) * u) := by simp [Complex.I_sq]
            _ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * (-Complex.I * u) := by push_cast; ring
        have hnorm_res : R⁻¹ * ‖resolvent A (0 : ℂ)‖ ≤ 1 := by
          rw [inv_mul_le_iff₀ hR_pos, mul_one]
          exact (hAinv_norm : ‖resolvent A (0 : ℂ)‖ < R).le
        exact ContinuousLinearMap.doubleLayerKernel_add_inv_two_pi_mul_isPositive A
          hσ_in_not_sp hσ₀' h0_res hdir hRinv_pos hnorm_res
      · dsimp [D, Complex.rectifiableBoundaryDomain_concentricAnnulus] at hidx
        omega
    have hlam_int : IntegrableOn lam D.paramDomain volume :=
      D.integrableOn_of_bounded hlam_meas hlam_bdd
    have hint_lam : ∫ s in D.paramDomain, lam s = 0 := by
      rw [D.integral_paramDomain_eq_sum hlam_int]
      change (∑ j : Fin 2, _) = 0
      rw [Fin.sum_univ_two]
      dsimp [D, Complex.rectifiableBoundaryDomain_concentricAnnulus]
      have hI0 : (∫ s in (0 : ℝ)..(2 * Real.pi * R), lam s) =
          ∫ _ in (0 : ℝ)..(2 * Real.pi * R), (2 * Real.pi * R)⁻¹ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by positivity)] at hs
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by linarith [hs.2]))
      have hI1 : (∫ s in (2 * Real.pi * R + 1)..(2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹), lam s) =
          ∫ _ in (2 * Real.pi * R + 1)..(2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹),
            -(R / (2 * Real.pi)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (le_add_of_nonneg_right (by positivity))] at hs
        exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr (by linarith [hs.1]) hlt)
      rw [hI0, hI1, intervalIntegral.integral_const, intervalIntegral.integral_const,
        smul_eq_mul, smul_eq_mul, sub_zero, add_sub_cancel_left]
      field_simp [Real.pi_ne_zero, hR_pos.ne']
      ring
    have hth := D.isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive
      hsp hlam_meas hlam_bdd hN
    have hK : max (2 - ∫ s in D.paramDomain, lam s)
        (1 + Real.sqrt ((2 - ∫ s in D.paramDomain, lam s) / 2)) = 2 := by
      rw [hint_lam, sub_zero, div_self (two_ne_zero (α := ℝ)), Real.sqrt_one]
      norm_num
    rw [hK, Complex.closure_concentricAnnulus_eq hR] at hth
    exact hth

/-- **Concentric Annulus $2$-Spectral Set Theorem (Closed Bounds, Section 4.1, lines 264–300)**:
for $1 < R$, $\|A\| \le R$, $0 \in \rho(A)$, and $\|(A - 0 I)^{-1}\| \le R$, the closed concentric
annulus $\overline{\mathcal{A}_R} = \{z \in \mathbb{C} : R^{-1} \le |z| \le R\}$ is a
$2$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two
    (A : H →L[ℂ] H) {R : ℝ} (hR : 1 < R) (hA_norm : ‖A‖ ≤ R)
    (h0_res : (0 : ℂ) ∈ resolventSet ℂ A) (hAinv_norm : ‖resolvent A (0 : ℂ)‖ ≤ R) :
    ContinuousLinearMap.IsKSpectralSet A (Complex.closedConcentricAnnulus R) 2 := by
  let X : Set ℂ := Complex.closedConcentricAnnulus R
  have hX_compact : IsCompact X := Complex.isCompact_closedConcentricAnnulus R
  rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact hX_compact]
  have hsp_X : spectrum ℂ A ⊆ X := by
    intro z hz
    have h1 : ∀ ε : ℝ, 0 < ε → z ∈ Complex.closedConcentricAnnulus (R + ε) := fun ε hε ↦
      (ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two_of_lt A
        (by linarith) (by linarith) h0_res (by linarith)).spectrum_subset hz
    rw [Complex.mem_closedConcentricAnnulus_iff]
    refine ⟨?_, ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlo := (h1 ε hε).1
      have hR_pos : 0 < R := zero_lt_one.trans hR
      have hinv_le : R⁻¹ ≤ (R + ε)⁻¹ + ε := by
        have hdiff : R⁻¹ - (R + ε)⁻¹ = ε / (R * (R + ε)) := by
          field_simp [hR_pos.ne', (show R + ε ≠ 0 by linarith)]; ring
        have hden : 1 ≤ R * (R + ε) := by nlinarith
        have hdiv : ε / (R * (R + ε)) ≤ ε := div_le_self hε.le hden
        linarith
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ (h1 ε hε).2
  refine ⟨hsp_X, fun p q hq ↦ ?_⟩
  let f : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
  let U₀ : Set ℂ := {z : ℂ | q.eval z ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage q.continuous
  have hf_cont : ContinuousOn f U₀ :=
    p.continuous.continuousOn.div q.continuous.continuousOn fun _ hz ↦ hz
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let M : ℝ := Complex.uniformNormOn f X + δ / 2
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Complex.uniformNormOn_nonneg f X) (half_pos hδ)
  let V : Set ℂ := U₀ ∩ ((fun z ↦ ‖f z‖) ⁻¹' Iio M)
  have hV_open : IsOpen V := hf_cont.norm.isOpen_inter_preimage hU₀ isOpen_Iio
  have hXV : X ⊆ V := by
    intro x hx
    refine ⟨hq x hx, ?_⟩
    rw [mem_preimage, mem_Iio]
    have hle := Complex.norm_le_uniformNormOn_of_isCompact hX_compact (hf_cont.mono hq) hx
    dsimp only [M]
    linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := hX_compact.exists_thickening_subset_open hV_open hXV
  let ε : ℝ := min (r / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) zero_lt_one
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  let R' : ℝ := R + ε
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hR'_pos : 0 < R' := by dsimp only [R']; linarith
  have hR'inv_pos : 0 < R'⁻¹ := inv_pos.mpr hR'_pos
  have hsub_V : Complex.closedConcentricAnnulus R' ⊆ V := by
    refine Subset.trans ?_ hr_sub
    intro z hz
    rw [Complex.mem_closedConcentricAnnulus_iff] at hz
    have hz_pos : 0 < ‖z‖ := hR'inv_pos.trans_le hz.1
    let ρ : ℝ := max R⁻¹ (min R ‖z‖)
    have hρ_lo : R⁻¹ ≤ ρ := le_max_left _ _
    have hρ_hi : ρ ≤ R := max_le ((inv_lt_one_of_one_lt₀ hR).le.trans hR.le) (min_le_left _ _)
    have hρ_pos : 0 < ρ := (inv_pos.mpr hR_pos).trans_le hρ_lo
    let w : ℂ := ((‖z‖⁻¹ * ρ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = ρ := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr hz_pos) hρ_pos)]
      calc ‖z‖⁻¹ * ρ * ‖z‖ = ρ * (‖z‖⁻¹ * ‖z‖) := by ring
        _ = ρ := by rw [inv_mul_cancel₀ hz_pos.ne', mul_one]
    have hw_X : w ∈ X := by
      rw [Complex.mem_closedConcentricAnnulus_iff, hw_norm]
      exact ⟨hρ_lo, hρ_hi⟩
    have hdist : dist z w = |‖z‖ - ρ| := by
      rw [dist_eq_norm]
      have hzw : z - w = ((1 - ‖z‖⁻¹ * ρ : ℝ) : ℂ) * z := by
        dsimp only [w]; push_cast; ring
      rw [hzw, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hz_pos, ← abs_mul,
        abs_of_pos hz_pos]
      field_simp [hz_pos.ne']
    have hdist_lt : dist z w < r := by
      rw [hdist]
      rcases lt_trichotomy ‖z‖ R⁻¹ with h1 | h1 | h1
      · have hρ_eq : ρ = R⁻¹ := max_eq_left ((min_le_right _ _).trans h1.le)
        rw [hρ_eq, abs_of_neg (sub_neg.mpr h1), neg_sub]
        have hdiff : R⁻¹ - R'⁻¹ = ε / (R * R') := by
          dsimp only [R']
          field_simp [hR_pos.ne', hR'_pos.ne']; ring
        have hden : 1 ≤ R * R' := by dsimp only [R']; nlinarith
        have hdiv : ε / (R * R') ≤ ε := div_le_self hε_pos.le hden
        linarith [hz.1]
      · have hρ_eq : ρ = R⁻¹ := by
          dsimp only [ρ]
          rw [h1, min_eq_right ((inv_lt_one_of_one_lt₀ hR).le.trans hR.le), max_self]
        rw [h1, hρ_eq, sub_self, abs_zero]
        exact hr_pos
      · rcases le_or_gt ‖z‖ R with h2 | h2
        · have hρ_eq : ρ = ‖z‖ := by
            dsimp only [ρ]; rw [min_eq_right h2, max_eq_right h1.le]
          rw [hρ_eq, sub_self, abs_zero]
          exact hr_pos
        · have hρ_eq : ρ = R := by
            dsimp only [ρ]
            rw [min_eq_left h2.le, max_eq_right ((inv_lt_one_of_one_lt₀ hR).le.trans hR.le)]
          rw [hρ_eq, abs_of_pos (sub_pos.mpr h2)]
          dsimp only [R'] at hz
          linarith [hz.2]
    exact Metric.mem_thickening_iff.mpr ⟨w, hw_X, hdist_lt⟩
  have hspec_R' : ContinuousLinearMap.IsKSpectralSet A (Complex.closedConcentricAnnulus R') 2 :=
    ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two_of_lt A
      (by dsimp only [R']; linarith) (by dsimp only [R']; linarith) h0_res
      (by dsimp only [R']; linarith)
  have hq_R' : ∀ z ∈ Complex.closedConcentricAnnulus R', q.eval z ≠ 0 :=
    fun _ hz ↦ (hsub_V hz).1
  have hbdd_R' : BddAbove ((fun z ↦ ‖f z‖) '' Complex.closedConcentricAnnulus R') :=
    ((Complex.isCompact_closedConcentricAnnulus R').image_of_continuousOn
      ((hf_cont.mono fun z (hz : z ∈ V) ↦ hz.1).mono hsub_V).norm).bddAbove
  have hnorm_R' : ‖ContinuousLinearMap.ratEval A p q‖ ≤
      2 * Complex.uniformNormOn f (Complex.closedConcentricAnnulus R') :=
    hspec_R'.norm_ratEval_le hq_R' hbdd_R'
  have hsup_le : Complex.uniformNormOn f (Complex.closedConcentricAnnulus R') ≤ M := by
    refine Complex.uniformNormOn_le_of_forall_le hM_pos.le fun z hz ↦ ?_
    exact (hsub_V hz).2.le
  dsimp only [M] at hsup_le
  linarith

end ConcentricAnnulusSpectral

end ConcentricAnnulus

end Papers.arxiv_2609_22460

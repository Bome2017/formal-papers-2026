module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24624.AreaInvariant
public import Papers.arxiv_2608_24624.FormalSeries

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Normalizing Homotopy and Canonical Odd Coordinate

This module formalizes Section 5 of Treschev (*Isonormal potentials in one degree of freedom*,
`arXiv:2608.24624v1`): the formal construction of the canonical odd coordinate `\hat v`, the even
auxiliary series `\vartheta` and `\varphi`, and the real-analytic normalizing homotopy
`v(x, \delta)` connecting any normalized coordinate `v_0` at `\delta = 0` to its canonical odd
coordinate `\hat v` at `\delta = 1`.

## Main declarations

* `Papers.arxiv_2608_24624.IsRealSeries`, `exists_realAnalyticAt_of_isRealSeries`:
  real-coefficient formal series in `ℂ⟦X⟧`, closure under ring/substitution/inversion operations,
  and realization as real-analytic germs at `0`.
* `Papers.arxiv_2608_24624.hatCoord`, `idSubInvCoord`, `thetaSeries`, `phiSeries`: the formal
  canonical odd coordinate `\hat v = \psi_{v_0}^{-1} \circ (2 \mathrm{id})`, the auxiliary series
  `\vartheta = \frac{1}{2}\mathrm{id} - (\mathrm{id} - h)^{-1}` and
  `\varphi = \vartheta \circ \psi_{v_0}`, evenness of `\vartheta` and `\varphi` via Treschev's
  involution identity chain, and `\hat v = v_0 \circ (\mathrm{id} - \varphi \circ \hat v)`.
* `Papers.arxiv_2608_24624.canonicalOddCoord`,
  `Papers.arxiv_2608_24624.exists_realAnalytic_potentialEvolution`: the real-analytic canonical
  odd coordinate `\hat v` and the real-analytic evolution family `v(x, \delta)` solving
  `v(x, \delta) = v_0(x - \delta g(v(x, \delta)^2))` and
  `\partial_\delta v = -g(v^2) \partial_x v` with `v(\cdot, 0) = v_0` and `v(\cdot, 1) = \hat v`.

## Source correspondence

* `isonormal_01.tex`, Section 5, L477–532 (`\eqref{implicit}`,
  `\eqref{hatv}`, `\eqref{thet}`, `\eqref{thet-id}`).

## Formalization Notes

None in Section 5.
-/

public section

open Filter Metric PowerSeries Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24624

section RealPowerSeries

open TauCeti

/-- A complex formal power series `f ∈ ℂ⟦X⟧` has real coefficients when `(coeff n f).im = 0` for
every `n : ℕ`. -/
def IsRealSeries (f : ℂ⟦X⟧) : Prop :=
  ∀ n : ℕ, (coeff n f).im = 0

theorem isRealSeries_def (f : ℂ⟦X⟧) :
    IsRealSeries f ↔ ∀ n : ℕ, (coeff n f).im = 0 := by
  rfl

/-- Real part of a complex formal power series, extracted coefficientwise. -/
private noncomputable def realPartSeries (f : ℂ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (coeff n f).re

private lemma coeff_realPartSeries (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (realPartSeries f) = (coeff n f).re := by
  simp [realPartSeries]

private lemma map_realPartSeries {f : ℂ⟦X⟧} (hf : IsRealSeries f) :
    PowerSeries.map (algebraMap ℝ ℂ) (realPartSeries f) = f := by
  ext n
  rw [PowerSeries.coeff_map, coeff_realPartSeries]
  exact Complex.ext rfl (by simp [hf n])

/-- A complex power series has real coefficients iff it is the image of a real power series under
`PowerSeries.map (algebraMap ℝ ℂ)`. -/
theorem isRealSeries_iff_exists_map (f : ℂ⟦X⟧) :
    IsRealSeries f ↔ ∃ g : ℝ⟦X⟧, PowerSeries.map (algebraMap ℝ ℂ) g = f := by
  refine ⟨fun hf ↦ ⟨realPartSeries f, map_realPartSeries hf⟩, ?_⟩
  rintro ⟨g, rfl⟩ n
  simp [PowerSeries.coeff_map]

@[simp]
theorem isRealSeries_zero : IsRealSeries (0 : ℂ⟦X⟧) := fun n ↦ by simp

@[simp]
theorem isRealSeries_one : IsRealSeries (1 : ℂ⟦X⟧) := by
  intro n
  rcases n with _ | n <;> simp

@[simp]
theorem isRealSeries_X : IsRealSeries (X : ℂ⟦X⟧) := by
  intro n
  rw [coeff_X]
  split_ifs <;> simp

@[simp]
theorem isRealSeries_C_ofReal (r : ℝ) : IsRealSeries (C (r : ℂ)) := by
  intro n
  rcases n with _ | n <;> simp

theorem IsRealSeries.add {f g : ℂ⟦X⟧} (hf : IsRealSeries f) (hg : IsRealSeries g) :
    IsRealSeries (f + g) := fun n ↦ by
  simp [hf n, hg n]

theorem IsRealSeries.neg {f : ℂ⟦X⟧} (hf : IsRealSeries f) :
    IsRealSeries (-f) := fun n ↦ by
  simp [hf n]

theorem IsRealSeries.sub {f g : ℂ⟦X⟧} (hf : IsRealSeries f) (hg : IsRealSeries g) :
    IsRealSeries (f - g) := fun n ↦ by
  simp [hf n, hg n]

theorem IsRealSeries.mul {f g : ℂ⟦X⟧} (hf : IsRealSeries f) (hg : IsRealSeries g) :
    IsRealSeries (f * g) := by
  rw [isRealSeries_iff_exists_map] at hf hg ⊢
  rcases hf with ⟨fR, rfl⟩
  rcases hg with ⟨gR, rfl⟩
  exact ⟨fR * gR, by rw [map_mul]⟩

theorem IsRealSeries.smul_real (r : ℝ) {f : ℂ⟦X⟧} (hf : IsRealSeries f) :
    IsRealSeries (r • f) := fun n ↦ by
  rw [coeff_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hf n]
  ring

theorem IsRealSeries.smul_ofReal (r : ℝ) {f : ℂ⟦X⟧} (hf : IsRealSeries f) :
    IsRealSeries ((r : ℂ) • f) := fun n ↦ by
  rw [coeff_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hf n]
  ring

theorem IsRealSeries.subst {f g : ℂ⟦X⟧} (hf : IsRealSeries f) (hg : IsRealSeries g)
    (hg0 : constantCoeff g = 0) :
    IsRealSeries (f.subst g) := by
  have hfg := map_realPartSeries hf
  have hgg := map_realPartSeries hg
  have hgR0 : constantCoeff (realPartSeries g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_realPartSeries,
      coeff_zero_eq_constantCoeff_apply, hg0, Complex.zero_re]
  have hsub : PowerSeries.HasSubst (realPartSeries g) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hgR0
  rw [isRealSeries_iff_exists_map]
  refine ⟨(realPartSeries f).subst (realPartSeries g), ?_⟩
  have hms := PowerSeries.map_subst hsub (h := algebraMap ℝ ℂ) (realPartSeries f)
  change PowerSeries.map (algebraMap ℝ ℂ) ((realPartSeries f).subst (realPartSeries g)) =
    (PowerSeries.map (algebraMap ℝ ℂ) (realPartSeries f)).subst
      (PowerSeries.map (algebraMap ℝ ℂ) (realPartSeries g)) at hms
  rw [hfg, hgg] at hms
  exact hms

theorem IsRealSeries.substInvOfIsUnit {f : ℂ⟦X⟧} (hf : IsRealSeries f)
    (hf1 : IsUnit (coeff 1 f)) :
    IsRealSeries (f.substInvOfIsUnit hf1) := by
  have hmap : PowerSeries.map (algebraMap ℝ ℂ) (realPartSeries f) = f := map_realPartSeries hf
  have h1 : coeff 1 (realPartSeries f) ≠ 0 := by
    intro h0
    apply hf1.ne_zero
    have hc := congrArg (coeff 1) hmap
    rw [PowerSeries.coeff_map, h0, map_zero] at hc
    exact hc.symm
  have h1u : IsUnit (coeff 1 (realPartSeries f)) := h1.isUnit
  have hinv := PowerSeries.map_substInvOfIsUnit (algebraMap ℝ ℂ) h1u
  rw [isRealSeries_iff_exists_map]
  refine ⟨(realPartSeries f).substInvOfIsUnit h1u, ?_⟩
  rw [hinv]
  congr 1

theorem isRealSeries_inv_coord {v : FormalCoordinate ℂ} (hv : IsRealSeries v.toPowerSeries) :
    IsRealSeries v⁻¹.toPowerSeries := by
  rw [FormalCoordinate.toPowerSeries_inv]
  exact hv.substInvOfIsUnit v.isUnit_coeff_one

theorem isRealSeries_oddInversePart {v : FormalCoordinate ℂ} (hv : IsRealSeries v.toPowerSeries) :
    IsRealSeries (oddInversePart v) := by
  rw [oddInversePart_def]
  have hinv := isRealSeries_inv_coord hv
  exact hinv.sub (hinv.subst isRealSeries_X.neg (by simp))

theorem isRealSeries_coordInvolution {v : FormalCoordinate ℂ} (hv : IsRealSeries v.toPowerSeries) :
    IsRealSeries (coordInvolution v).toPowerSeries := by
  rw [coordInvolution_def, FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_mul,
    FormalCoordinate.toPowerSeries_homothety]
  have hneg : IsRealSeries (((-1 : ℂˣ) : ℂ) • (X : ℂ⟦X⟧)) := by
    simpa using isRealSeries_X.neg
  exact ((isRealSeries_inv_coord hv).subst hneg (by simp)).subst hv v.constantCoeff_toPowerSeries

theorem isRealSeries_complexCoordOfNormalized (v : ℝ → ℝ) (hv : IsNormalizedCoord v) :
    IsRealSeries (complexCoordOfNormalized v hv).toPowerSeries := by
  rw [toPowerSeries_complexCoordOfNormalized, isRealSeries_iff_exists_map]
  exact ⟨taylorSeries v 0, rfl⟩

private lemma radius_realPartSeries {f : ℂ⟦X⟧} (hf : IsRealSeries f) :
    (realPartSeries f).radius = f.radius := by
  have h := PowerSeries.radius_map (f := realPartSeries f) (algebraMap ℝ ℂ)
    (fun r ↦ by simp)
  rw [map_realPartSeries hf] at h
  exact h.symm

private lemma analyticAt_evalAt_real {f : ℝ⟦X⟧} (hf : 0 < f.radius) :
    AnalyticAt ℝ (fun x : ℝ ↦ f.evalAt x) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n f
  have hpr : 0 < p.radius := by rwa [← radius_eq_radius_ofScalars ℝ f]
  have hp : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hpr
  have hsum : p.sum = fun x : ℝ ↦ f.evalAt x :=
    funext fun x ↦ (evalAt_eq_ofScalarsSum f x).symm
  rw [hsum] at hp
  exact hp.analyticAt

private lemma taylorSeries_evalAt_real {f : ℝ⟦X⟧} (hf : 0 < f.radius) :
    taylorSeries (fun x : ℝ ↦ f.evalAt x) 0 = f := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n f
  have hpr : 0 < p.radius := by rwa [← radius_eq_radius_ofScalars ℝ f]
  have hp : HasFPowerSeriesOnBall (fun x : ℝ ↦ f.evalAt x) p 0 p.radius := by
    have h0 := p.hasFPowerSeriesOnBall hpr
    rwa [show p.sum = fun x : ℝ ↦ f.evalAt x from
      funext fun x ↦ (evalAt_eq_ofScalarsSum f x).symm] at h0
  ext n
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries]
  simp [p, FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma ofReal_evalAt_realPartSeries {f : ℂ⟦X⟧} (hf : IsRealSeries f) (x : ℝ) :
    (((realPartSeries f).evalAt x : ℝ) : ℂ) = f.evalAt (x : ℂ) := by
  conv_rhs => rw [← map_realPartSeries hf, PowerSeries.evalAt_map_algebraMap]
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def, Complex.ofReal_tsum]
  congr 1
  ext n
  simp [Algebra.smul_def]

/-- Any convergent real-coefficient complex formal series is the complexified Taylor series of a
real-analytic germ `g : ℝ → ℝ` at `0` whose values match `f.evalAt` on real inputs near `0`. -/
theorem exists_realAnalyticAt_of_isRealSeries {f : ℂ⟦X⟧} (hf : 0 < f.radius)
    (hreal : IsRealSeries f) :
    ∃ g : ℝ → ℝ,
      AnalyticAt ℝ g 0 ∧
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries g 0) = f ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), (g x : ℂ) = f.evalAt (x : ℂ) := by
  have hrad : 0 < (realPartSeries f).radius := by rwa [radius_realPartSeries hreal]
  refine ⟨fun x : ℝ ↦ (realPartSeries f).evalAt x, analyticAt_evalAt_real hrad, ?_, ?_⟩
  · rw [taylorSeries_evalAt_real hrad, map_realPartSeries hreal]
  · exact Eventually.of_forall fun x ↦ ofReal_evalAt_realPartSeries hreal x

end RealPowerSeries

section SectionFiveFormal

open TauCeti

private noncomputable def twoUnit : ℂˣ :=
  Units.mk0 (2 : ℂ) (by norm_num)

private lemma toPowerSeries_homothety_two :
    (FormalCoordinate.homothety twoUnit).toPowerSeries = (2 : ℂ) • (X : ℂ⟦X⟧) := by
  simp [twoUnit]

private lemma toPowerSeries_homothety_two_inv :
    (FormalCoordinate.homothety twoUnit⁻¹).toPowerSeries = (2⁻¹ : ℂ) • (X : ℂ⟦X⟧) := by
  rw [FormalCoordinate.toPowerSeries_homothety]
  simp [twoUnit]

private lemma toPowerSeries_homothety_neg_one :
    (FormalCoordinate.homothety (-1 : ℂˣ)).toPowerSeries = (-X : ℂ⟦X⟧) := by
  simp

private lemma radius_smul_X_pos (c : ℂ) : 0 < (c • (X : ℂ⟦X⟧)).radius := by
  have hp : ((Polynomial.C c * Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = c • (X : ℂ⟦X⟧) := by
    ext n
    rcases n with _ | _ | n <;> simp [coeff_X]
  rw [← hp, radius_coe]
  exact ENNReal.zero_lt_top

private lemma radius_neg_eq (f : ℂ⟦X⟧) : (-f).radius = f.radius :=
  le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
    (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)

private lemma radius_sub_pos {f g : ℂ⟦X⟧} (hf : 0 < f.radius) (hg : 0 < g.radius) :
    0 < (f - g).radius := by
  rw [sub_eq_add_neg]
  exact (lt_min hf (by rwa [radius_neg_eq])).trans_le (min_radius_le_radius_add _ _)

/-- The canonical odd formal coordinate `\hat v = \psi_{v_0}^{-1} \circ (2 \mathrm{id})` from
Section 5 of Treschev (`\eqref{hatv}`). -/
noncomputable def hatCoord (v₀ : FormalCoordinate ℂ) : FormalCoordinate ℂ :=
  (oddInversePartCoord v₀)⁻¹ * FormalCoordinate.homothety (Units.mk0 (2 : ℂ) (by norm_num))

theorem hatCoord_def (v₀ : FormalCoordinate ℂ) :
    hatCoord v₀ =
      (oddInversePartCoord v₀)⁻¹ * FormalCoordinate.homothety (Units.mk0 (2 : ℂ) (by norm_num)) :=
  by rfl

private lemma inv_hatCoord_toPowerSeries (v₀ : FormalCoordinate ℂ) :
    (hatCoord v₀)⁻¹.toPowerSeries = (2⁻¹ : ℂ) • oddInversePart v₀ := by
  have hinv : (hatCoord v₀)⁻¹ =
      FormalCoordinate.homothety twoUnit⁻¹ * oddInversePartCoord v₀ := by
    rw [hatCoord_def, mul_inv_rev, inv_inv, ← map_inv]
    rfl
  rw [hinv, FormalCoordinate.toPowerSeries_mul, toPowerSeries_homothety_two_inv,
    subst_smul (oddInversePartCoord v₀).hasSubst, subst_X (oddInversePartCoord v₀).hasSubst,
    toPowerSeries_oddInversePartCoord]

/-- `\psi_{v_0} \circ \hat v = 2 \mathrm{id}` from Section 5 (L499). -/
theorem oddInversePart_subst_hatCoord (v₀ : FormalCoordinate ℂ) :
    (oddInversePart v₀).subst (hatCoord v₀).toPowerSeries = (2 : ℂ) • (X : ℂ⟦X⟧) := by
  have hmul : oddInversePartCoord v₀ * hatCoord v₀ = FormalCoordinate.homothety twoUnit := by
    rw [hatCoord_def, ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  have hts := congrArg FormalCoordinate.toPowerSeries hmul
  rwa [FormalCoordinate.toPowerSeries_mul, toPowerSeries_oddInversePartCoord,
    toPowerSeries_homothety_two] at hts

/-- The canonical coordinate `\hat v` is an odd formal series. -/
theorem hatCoord_isOdd (v₀ : FormalCoordinate ℂ) :
    IsOddSeries (hatCoord v₀).toPowerSeries := by
  rw [hatCoord_def, FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_homothety]
  have hinv_odd : IsOddSeries (oddInversePartCoord v₀)⁻¹.toPowerSeries := by
    rw [FormalCoordinate.toPowerSeries_inv]
    exact (oddInversePart_isOdd v₀).substInv (oddInversePart_constantCoeff v₀)
      (isUnit_coeff_one_oddInversePart v₀)
  have htwo_odd : IsOddSeries (((Units.mk0 (2 : ℂ) (by norm_num) : ℂˣ) : ℂ) • (X : ℂ⟦X⟧)) :=
    isOddSeries_X.smul _
  exact hinv_odd.subst_odd htwo_odd (by simp)

/-- The canonical coordinate `\hat v` preserves the odd inverse part:
`\psi_{\hat v} = \psi_{v_0}`. -/
theorem oddInversePart_hatCoord (v₀ : FormalCoordinate ℂ) :
    oddInversePart (hatCoord v₀) = oddInversePart v₀ := by
  have hneg : PowerSeries.HasSubst (-X : ℂ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [oddInversePart_def, inv_hatCoord_toPowerSeries, subst_smul hneg,
    (isOddSeries_def _).mp (oddInversePart_isOdd v₀), smul_neg, sub_neg_eq_add, ← add_smul]
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  rw [hhalf, one_smul]

/-- The involution of the canonical odd coordinate is `-\mathrm{id}`:
`h_{\hat v} = -\mathrm{id}`. -/
theorem coordInvolution_hatCoord (v₀ : FormalCoordinate ℂ) :
    coordInvolution (hatCoord v₀) = FormalCoordinate.homothety (-1 : ℂˣ) := by
  have hcomm : FormalCoordinate.homothety (-1 : ℂˣ) * hatCoord v₀ =
      hatCoord v₀ * FormalCoordinate.homothety (-1 : ℂˣ) := by
    apply FormalCoordinate.ext
    rw [FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_mul,
      toPowerSeries_homothety_neg_one]
    have hneg_subst :
        (-X : ℂ⟦X⟧).subst (hatCoord v₀).toPowerSeries = -(hatCoord v₀).toPowerSeries := by
      rw [← neg_one_smul ℂ (X : ℂ⟦X⟧), subst_smul (hatCoord v₀).hasSubst,
        subst_X (hatCoord v₀).hasSubst, neg_one_smul]
    rw [hneg_subst, (isOddSeries_def _).mp (hatCoord_isOdd v₀)]
  rw [coordInvolution_def, mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem isConvergent_hatCoord {v₀ : FormalCoordinate ℂ} (hv₀ : IsConvergentCoord v₀) :
    IsConvergentCoord (hatCoord v₀) := by
  rw [isConvergentCoord_def, hatCoord_def, FormalCoordinate.toPowerSeries_mul,
    FormalCoordinate.toPowerSeries_homothety]
  have hψ_rad : 0 < (oddInversePartCoord v₀).toPowerSeries.radius :=
    (isConvergentCoord_def _).mp (isConvergent_oddInversePartCoord hv₀)
  have hψ_inv_rad : 0 < (oddInversePartCoord v₀)⁻¹.toPowerSeries.radius := by
    rw [FormalCoordinate.toPowerSeries_inv]
    exact radius_pos_substInvOfIsUnit (oddInversePartCoord v₀).constantCoeff_toPowerSeries
      (oddInversePartCoord v₀).isUnit_coeff_one hψ_rad
  exact radius_pos_subst hψ_inv_rad (radius_smul_X_pos _) (by simp)

theorem coeff_one_hatCoord {v₀ : FormalCoordinate ℂ} (hv₀ : coeff 1 v₀.toPowerSeries = 1) :
    coeff 1 (hatCoord v₀).toPowerSeries = 1 := by
  have hψ1 : FormalCoordinate.linearCoeff (oddInversePartCoord v₀) = twoUnit := by
    ext
    rw [FormalCoordinate.val_linearCoeff, toPowerSeries_oddInversePartCoord,
      oddInversePart_coeff_one, hv₀]
    simp [twoUnit]
  have hlin : FormalCoordinate.linearCoeff (hatCoord v₀) = 1 := by
    rw [hatCoord_def, map_mul, map_inv, hψ1, FormalCoordinate.linearCoeff_homothety]
    exact inv_mul_cancel twoUnit
  have hval := congrArg Units.val hlin
  simpa [FormalCoordinate.val_linearCoeff] using hval

theorem isRealSeries_hatCoord {v₀ : FormalCoordinate ℂ} (hv₀ : IsRealSeries v₀.toPowerSeries) :
    IsRealSeries (hatCoord v₀).toPowerSeries := by
  rw [hatCoord_def, FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_homothety]
  have hinv : IsRealSeries (oddInversePartCoord v₀)⁻¹.toPowerSeries :=
    isRealSeries_inv_coord (isRealSeries_oddInversePart hv₀)
  have h2 : IsRealSeries (((Units.mk0 (2 : ℂ) (by norm_num) : ℂˣ) : ℂ) • (X : ℂ⟦X⟧)) := by
    simpa using isRealSeries_X.smul_ofReal 2
  exact hinv.subst h2 (by simp)

/-- The formal coordinate `\mathrm{id} - h` associated to an involution `h ∈ ℱ_inv`. -/
noncomputable def idSubInvCoord (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    FormalCoordinate ℂ where
  toPowerSeries := X - h.toPowerSeries
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim),
      ((isInvolution_def h).mp hh).1, sub_neg_eq_add, one_add_one_eq_two]
    norm_num

@[simp]
theorem toPowerSeries_idSubInvCoord (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    (idSubInvCoord h hh).toPowerSeries = X - h.toPowerSeries := by
  rfl

/-- Auxiliary formal series `\vartheta = \frac{1}{2}\mathrm{id} - (\mathrm{id} - h)^{-1}` from
Section 5 (`\eqref{thet}`). -/
noncomputable def thetaSeries (h : FormalCoordinate ℂ) (hh : IsInvolution h) : ℂ⟦X⟧ :=
  (2⁻¹ : ℂ) • X - (idSubInvCoord h hh)⁻¹.toPowerSeries

theorem thetaSeries_def (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    thetaSeries h hh = (2⁻¹ : ℂ) • X - (idSubInvCoord h hh)⁻¹.toPowerSeries := by
  rfl

/-- Section 5 equation `\eqref{thet-id}`:
`\vartheta \circ (-\mathrm{id}) =`
`-\frac{1}{2}\mathrm{id} - (\mathrm{id} - h)^{-1} \circ (-\mathrm{id})`. -/
theorem thetaSeries_subst_neg_X (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    (thetaSeries h hh).subst (-X : ℂ⟦X⟧) =
      -(2⁻¹ : ℂ) • X - ((idSubInvCoord h hh)⁻¹.toPowerSeries).subst (-X : ℂ⟦X⟧) := by
  have hneg : PowerSeries.HasSubst (-X : ℂ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [thetaSeries_def, subst_sub hneg, subst_smul hneg, subst_X hneg, smul_neg, ← neg_smul]

/-- Section 5 algebraic chain (L518–528): using `h \circ h = \mathrm{id}`,
`\vartheta = -\frac{1}{2}\mathrm{id} - (\mathrm{id} - h)^{-1} \circ (-\mathrm{id})`. -/
theorem thetaSeries_eq_neg_half_sub_inv_subst_neg_X (h : FormalCoordinate ℂ)
    (hh : IsInvolution h) :
    thetaSeries h hh =
      -(2⁻¹ : ℂ) • X - ((idSubInvCoord h hh)⁻¹.toPowerSeries).subst (-X : ℂ⟦X⟧) := by
  set d := idSubInvCoord h hh
  set e := FormalCoordinate.homothety (-1 : ℂˣ) * d
  have he_ts : e.toPowerSeries = h.toPowerSeries - X := by
    rw [show e = FormalCoordinate.homothety (-1 : ℂˣ) * d from rfl,
      FormalCoordinate.toPowerSeries_mul, toPowerSeries_homothety_neg_one,
      ← neg_one_smul ℂ (X : ℂ⟦X⟧), subst_smul d.hasSubst, subst_X d.hasSubst, neg_one_smul,
      toPowerSeries_idSubInvCoord, neg_sub]
  have hd_eq : d = e * h := by
    apply FormalCoordinate.ext
    rw [FormalCoordinate.toPowerSeries_mul, he_ts, subst_sub h.hasSubst, subst_X h.hasSubst,
      ← FormalCoordinate.toPowerSeries_mul, ((isInvolution_def h).mp hh).2,
      FormalCoordinate.toPowerSeries_one, toPowerSeries_idSubInvCoord]
  have hh_inv : h⁻¹ = h := inv_eq_of_mul_eq_one_left ((isInvolution_def h).mp hh).2
  have hd_inv : d⁻¹ = h * e⁻¹ := by
    rw [hd_eq, mul_inv_rev, hh_inv]
  have hd_inv_ts : d⁻¹.toPowerSeries = X + e⁻¹.toPowerSeries := by
    have hh_split : h.toPowerSeries = e.toPowerSeries + X := by
      rw [he_ts, sub_add_cancel]
    rw [hd_inv, FormalCoordinate.toPowerSeries_mul, hh_split, subst_add e⁻¹.hasSubst,
      subst_X e⁻¹.hasSubst, ← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
      FormalCoordinate.toPowerSeries_one]
  have he_inv : e⁻¹ = d⁻¹ * FormalCoordinate.homothety (-1 : ℂˣ) := by
    have hneg_inv : (-1 : ℂˣ)⁻¹ = (-1 : ℂˣ) := by ext; simp
    rw [show e = FormalCoordinate.homothety (-1 : ℂˣ) * d from rfl, mul_inv_rev, ← map_inv,
      hneg_inv]
  have he_inv_ts : e⁻¹.toPowerSeries = d⁻¹.toPowerSeries.subst (-X : ℂ⟦X⟧) := by
    rw [he_inv, FormalCoordinate.toPowerSeries_mul, toPowerSeries_homothety_neg_one]
  have hcoeff : (2⁻¹ : ℂ) • (X : ℂ⟦X⟧) - X = -(2⁻¹ : ℂ) • (X : ℂ⟦X⟧) := by
    have h1 : (X : ℂ⟦X⟧) = (1 : ℂ) • X := (one_smul ℂ X).symm
    conv_lhs => rhs; rw [h1]
    rw [← sub_smul, show (2⁻¹ : ℂ) - 1 = -(2⁻¹ : ℂ) by norm_num]
  calc
    thetaSeries h hh = (2⁻¹ : ℂ) • X - d⁻¹.toPowerSeries := thetaSeries_def h hh
    _ = (2⁻¹ : ℂ) • X - (X + e⁻¹.toPowerSeries) := by rw [hd_inv_ts]
    _ = (2⁻¹ : ℂ) • X - (X + d⁻¹.toPowerSeries.subst (-X : ℂ⟦X⟧)) := by rw [he_inv_ts]
    _ = ((2⁻¹ : ℂ) • X - X) - d⁻¹.toPowerSeries.subst (-X : ℂ⟦X⟧) := by abel
    _ = -(2⁻¹ : ℂ) • X - d⁻¹.toPowerSeries.subst (-X : ℂ⟦X⟧) := by rw [hcoeff]

/-- Section 5: `\vartheta \in \mathcal{F}_{\mathrm{even}}`. -/
theorem thetaSeries_isEven (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    IsEvenSeries (thetaSeries h hh) := by
  rw [isEvenSeries_def, thetaSeries_subst_neg_X, thetaSeries_eq_neg_half_sub_inv_subst_neg_X]

theorem constantCoeff_thetaSeries (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    constantCoeff (thetaSeries h hh) = 0 := by
  simp [thetaSeries_def]

theorem coeff_one_thetaSeries (h : FormalCoordinate ℂ) (hh : IsInvolution h) :
    coeff 1 (thetaSeries h hh) = 0 :=
  (thetaSeries_isEven h hh).coeff_odd_eq_zero 0

theorem radius_pos_thetaSeries {h : FormalCoordinate ℂ} (hh : IsInvolution h)
    (hhc : IsConvergentCoord h) :
    0 < (thetaSeries h hh).radius := by
  have hd_rad : 0 < (idSubInvCoord h hh).toPowerSeries.radius := by
    rw [toPowerSeries_idSubInvCoord]
    exact radius_sub_pos (by simpa using radius_smul_X_pos 1) ((isConvergentCoord_def h).mp hhc)
  have hd_inv : 0 < (idSubInvCoord h hh)⁻¹.toPowerSeries.radius := by
    rw [FormalCoordinate.toPowerSeries_inv]
    exact radius_pos_substInvOfIsUnit (idSubInvCoord h hh).constantCoeff_toPowerSeries
      (idSubInvCoord h hh).isUnit_coeff_one hd_rad
  rw [thetaSeries_def]
  exact radius_sub_pos (radius_smul_X_pos (2⁻¹ : ℂ)) hd_inv

theorem isRealSeries_thetaSeries {h : FormalCoordinate ℂ} (hh : IsInvolution h)
    (hreal : IsRealSeries h.toPowerSeries) :
    IsRealSeries (thetaSeries h hh) := by
  rw [thetaSeries_def]
  have hd : IsRealSeries (idSubInvCoord h hh).toPowerSeries := by
    rw [toPowerSeries_idSubInvCoord]
    exact isRealSeries_X.sub hreal
  have hhalf : IsRealSeries ((2⁻¹ : ℂ) • (X : ℂ⟦X⟧)) := by
    simpa using isRealSeries_X.smul_ofReal (2⁻¹ : ℝ)
  exact hhalf.sub (isRealSeries_inv_coord hd)

/-- Section 5 auxiliary function `\varphi = \vartheta \circ \psi_{v_0}`. -/
noncomputable def phiSeries (v₀ : FormalCoordinate ℂ) : ℂ⟦X⟧ :=
  (thetaSeries (coordInvolution v₀) (coordInvolution_isInvolution v₀)).subst (oddInversePart v₀)

theorem phiSeries_def (v₀ : FormalCoordinate ℂ) :
    phiSeries v₀ =
      (thetaSeries (coordInvolution v₀) (coordInvolution_isInvolution v₀)).subst
        (oddInversePart v₀) := by
  rfl

/-- Section 5: `\varphi \in \mathcal{F}_{\mathrm{even}}`. -/
theorem phiSeries_isEven (v₀ : FormalCoordinate ℂ) :
    IsEvenSeries (phiSeries v₀) := by
  rw [phiSeries_def]
  exact (thetaSeries_isEven _ _).subst_odd (oddInversePart_isOdd v₀)
    (oddInversePart_constantCoeff v₀)

theorem constantCoeff_phiSeries (v₀ : FormalCoordinate ℂ) :
    constantCoeff (phiSeries v₀) = 0 := by
  rw [phiSeries_def, PowerSeries.constantCoeff_eq]
  exact constantCoeff_subst_eq_zero
    (by rw [← PowerSeries.constantCoeff_eq]; exact oddInversePart_constantCoeff v₀) _
    (constantCoeff_thetaSeries _ _)

theorem coeff_one_phiSeries (v₀ : FormalCoordinate ℂ) :
    coeff 1 (phiSeries v₀) = 0 :=
  (phiSeries_isEven v₀).coeff_odd_eq_zero 0

theorem radius_pos_phiSeries {v₀ : FormalCoordinate ℂ} (hv₀ : IsConvergentCoord v₀) :
    0 < (phiSeries v₀).radius := by
  rw [phiSeries_def]
  exact radius_pos_subst
    (radius_pos_thetaSeries (coordInvolution_isInvolution v₀) (isConvergent_coordInvolution hv₀))
    (isConvergent_oddInversePart hv₀) (oddInversePart_constantCoeff v₀)

theorem isRealSeries_phiSeries {v₀ : FormalCoordinate ℂ} (hv₀ : IsRealSeries v₀.toPowerSeries) :
    IsRealSeries (phiSeries v₀) := by
  rw [phiSeries_def]
  exact (isRealSeries_thetaSeries (coordInvolution_isInvolution v₀)
    (isRealSeries_coordInvolution hv₀)).subst (isRealSeries_oddInversePart hv₀)
    (oddInversePart_constantCoeff v₀)

/-- Additive inverse identity `v_0^{-1} + \varphi = \hat v^{-1}` linking `phiSeries` to
`hatCoord`. -/
theorem inv_add_phiSeries_eq_inv_hatCoord (v₀ : FormalCoordinate ℂ) :
    v₀⁻¹.toPowerSeries + phiSeries v₀ = (hatCoord v₀)⁻¹.toPowerSeries := by
  set h := coordInvolution v₀
  set hh := coordInvolution_isInvolution v₀
  set d := idSubInvCoord h hh
  have hd_eq : d = oddInversePartCoord v₀ * v₀ := by
    apply FormalCoordinate.ext
    rw [toPowerSeries_idSubInvCoord, FormalCoordinate.toPowerSeries_mul,
      toPowerSeries_oddInversePartCoord]
    exact sub_coordInvolution_eq_oddInversePart_subst v₀
  have hd_inv_mul : d⁻¹ * oddInversePartCoord v₀ = v₀⁻¹ := by
    rw [hd_eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hphi : phiSeries v₀ = (hatCoord v₀)⁻¹.toPowerSeries - v₀⁻¹.toPowerSeries := by
    rw [phiSeries_def, thetaSeries_def, ← toPowerSeries_oddInversePartCoord v₀,
      subst_sub (oddInversePartCoord v₀).hasSubst,
      subst_smul (oddInversePartCoord v₀).hasSubst,
      subst_X (oddInversePartCoord v₀).hasSubst,
      toPowerSeries_oddInversePartCoord v₀, ← inv_hatCoord_toPowerSeries v₀,
      ← toPowerSeries_oddInversePartCoord v₀, ← FormalCoordinate.toPowerSeries_mul, hd_inv_mul]
  rw [hphi, add_sub_cancel]

/-- Section 5 equation `\eqref{hatv}`:
`\hat v = v_0 \circ (\mathrm{id} - \varphi \circ \hat v)`. -/
theorem hatCoord_eq_subst_sub_phiSeries (v₀ : FormalCoordinate ℂ) :
    (hatCoord v₀).toPowerSeries =
      v₀.toPowerSeries.subst (X - (phiSeries v₀).subst (hatCoord v₀).toPowerSeries) := by
  have hsum := congrArg (PowerSeries.subst (hatCoord v₀).toPowerSeries)
    (inv_add_phiSeries_eq_inv_hatCoord v₀)
  rw [subst_add (hatCoord v₀).hasSubst] at hsum
  conv_rhs at hsum =>
    rw [← FormalCoordinate.toPowerSeries_mul, inv_mul_cancel, FormalCoordinate.toPowerSeries_one]
  have hsub : v₀⁻¹.toPowerSeries.subst (hatCoord v₀).toPowerSeries =
      X - (phiSeries v₀).subst (hatCoord v₀).toPowerSeries :=
    eq_sub_of_add_eq hsum
  rw [← hsub, ← subst_comp_subst_apply v₀⁻¹.hasSubst (hatCoord v₀).hasSubst v₀.toPowerSeries,
    ← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel, FormalCoordinate.toPowerSeries_one,
    subst_X (hatCoord v₀).hasSubst]

end SectionFiveFormal

section RealAnalyticHomotopy

open TauCeti

private lemma evalAt_realPartSeries_neg_of_isOdd {f : ℂ⟦X⟧} (hodd : IsOddSeries f) (x : ℝ) :
    (realPartSeries f).evalAt (-x) = -(realPartSeries f).evalAt x := by
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def, ← tsum_neg]
  congr 1
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hc : coeff (k + k) f = 0 := by
      simpa [two_mul] using hodd.coeff_even_eq_zero k
    simp [coeff_realPartSeries, hc]
  · simp only [coeff_realPartSeries, smul_eq_mul, Odd.neg_pow ⟨k, rfl⟩, mul_neg]

private lemma evalAt_realPartSeries_neg_of_isEven {f : ℂ⟦X⟧} (heven : IsEvenSeries f) (x : ℝ) :
    (realPartSeries f).evalAt (-x) = (realPartSeries f).evalAt x := by
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def]
  congr 1
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [coeff_realPartSeries, smul_eq_mul, Even.neg_pow ⟨k, rfl⟩]
  · have hc : coeff (2 * k + 1) f = 0 := heven.coeff_odd_eq_zero k
    simp [coeff_realPartSeries, hc]

/-- Canonical odd real-analytic coordinate `\hat v : ℝ → ℝ` associated to `IsNormalizedCoord v₀`,
symmetrized so that `\hat v(-x) = -\hat v(x)` holds for all `x : ℝ`. -/
noncomputable def canonicalOddCoord (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) (x : ℝ) : ℝ :=
  let raw := fun t : ℝ ↦
    (PowerSeries.mk fun n ↦
      (coeff n (hatCoord (complexCoordOfNormalized v₀ hv₀)).toPowerSeries).re).evalAt t
  (raw x - raw (-x)) / 2

theorem canonicalOddCoord_def (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) :
    canonicalOddCoord v₀ hv₀ = fun x : ℝ ↦
      let raw := fun t : ℝ ↦
        (PowerSeries.mk fun n ↦
          (coeff n (hatCoord (complexCoordOfNormalized v₀ hv₀)).toPowerSeries).re).evalAt t
      (raw x - raw (-x)) / 2 := by
  rfl

/-- `canonicalOddCoord` is globally odd on `ℝ`. -/
theorem canonicalOddCoord_neg (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) (x : ℝ) :
    canonicalOddCoord v₀ hv₀ (-x) = -canonicalOddCoord v₀ hv₀ x := by
  simp only [canonicalOddCoord, neg_neg]
  ring

private lemma canonicalOddCoord_eq_evalAt (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) :
    canonicalOddCoord v₀ hv₀ =
      fun x : ℝ ↦
        (realPartSeries (hatCoord (complexCoordOfNormalized v₀ hv₀)).toPowerSeries).evalAt x := by
  ext x
  have hneg :=
    evalAt_realPartSeries_neg_of_isOdd (hatCoord_isOdd (complexCoordOfNormalized v₀ hv₀)) x
  simp only [canonicalOddCoord, realPartSeries] at hneg ⊢
  rw [hneg]
  ring

private lemma coeff_one_complexCoordOfNormalized (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) :
    coeff 1 (complexCoordOfNormalized v₀ hv₀).toPowerSeries = 1 := by
  rw [toPowerSeries_complexCoordOfNormalized, PowerSeries.coeff_map, coeff_taylorSeries,
    Function.iterate_one]
  dsimp [Function.swap]
  rw [dslope_same, ((isNormalizedCoord_def v₀).mp hv₀).2.2]
  simp

/-- `canonicalOddCoord v₀ hv₀` is a normalized real-analytic coordinate at `0`. -/
theorem isNormalizedCoord_canonicalOddCoord (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) :
    IsNormalizedCoord (canonicalOddCoord v₀ hv₀) := by
  set vc := complexCoordOfNormalized v₀ hv₀
  set vh := hatCoord vc
  have hreal : IsRealSeries vh.toPowerSeries :=
    isRealSeries_hatCoord (isRealSeries_complexCoordOfNormalized v₀ hv₀)
  have hrad : 0 < (realPartSeries vh.toPowerSeries).radius := by
    rw [radius_realPartSeries hreal]
    exact (isConvergentCoord_def _).mp
      (isConvergent_hatCoord (isConvergentCoord_complexCoordOfNormalized v₀ hv₀))
  rw [isNormalizedCoord_def, canonicalOddCoord_eq_evalAt]
  have han : AnalyticAt ℝ (fun x : ℝ ↦ (realPartSeries vh.toPowerSeries).evalAt x) 0 :=
    analyticAt_evalAt_real hrad
  have hts : taylorSeries (fun x : ℝ ↦ (realPartSeries vh.toPowerSeries).evalAt x) 0 =
      realPartSeries vh.toPowerSeries :=
    taylorSeries_evalAt_real hrad
  refine ⟨han, ?_, ?_⟩
  · dsimp only
    rw [PowerSeries.evalAt_at_zero, Algebra.algebraMap_self_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_realPartSeries,
      coeff_zero_eq_constantCoeff_apply, vh.constantCoeff_toPowerSeries, Complex.zero_re]
  · have h1 := congrArg (coeff 1) hts
    rw [coeff_taylorSeries, Function.iterate_one] at h1
    dsimp [Function.swap] at h1
    rw [dslope_same, coeff_realPartSeries,
      coeff_one_hatCoord (coeff_one_complexCoordOfNormalized v₀ hv₀), Complex.one_re] at h1
    exact h1

/-- The complexified Taylor coordinate of `canonicalOddCoord v₀ hv₀` is `hatCoord`. -/
theorem complexCoord_canonicalOddCoord (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) :
    complexCoordOfNormalized (canonicalOddCoord v₀ hv₀)
        (isNormalizedCoord_canonicalOddCoord v₀ hv₀) =
      hatCoord (complexCoordOfNormalized v₀ hv₀) := by
  set vc := complexCoordOfNormalized v₀ hv₀
  set vh := hatCoord vc
  have hreal : IsRealSeries vh.toPowerSeries :=
    isRealSeries_hatCoord (isRealSeries_complexCoordOfNormalized v₀ hv₀)
  have hrad : 0 < (realPartSeries vh.toPowerSeries).radius := by
    rw [radius_realPartSeries hreal]
    exact (isConvergentCoord_def _).mp
      (isConvergent_hatCoord (isConvergentCoord_complexCoordOfNormalized v₀ hv₀))
  apply FormalCoordinate.ext
  rw [toPowerSeries_complexCoordOfNormalized, canonicalOddCoord_eq_evalAt,
    taylorSeries_evalAt_real hrad, map_realPartSeries hreal]

/-- `canonicalOddCoord v₀ hv₀` has the same odd inverse part as `v₀`. -/
theorem oddInversePart_canonicalOddCoord (v₀ : ℝ → ℝ) (hv₀ : IsNormalizedCoord v₀) :
    oddInversePart
        (complexCoordOfNormalized (canonicalOddCoord v₀ hv₀)
          (isNormalizedCoord_canonicalOddCoord v₀ hv₀)) =
      oddInversePart (complexCoordOfNormalized v₀ hv₀) := by
  rw [complexCoord_canonicalOddCoord, oddInversePart_hatCoord]

private lemma exists_g_of_phiSeries {v₀ : ℝ → ℝ} (hv₀ : IsNormalizedCoord v₀) :
    ∃ (φ_real g : ℝ → ℝ),
      AnalyticAt ℝ φ_real 0 ∧
      AnalyticAt ℝ g 0 ∧
      g 0 = 0 ∧
      PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries φ_real 0) =
        phiSeries (complexCoordOfNormalized v₀ hv₀) ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), φ_real u = g (u ^ 2) := by
  set vc := complexCoordOfNormalized v₀ hv₀
  set φs := phiSeries vc
  have hreal : IsRealSeries φs :=
    isRealSeries_phiSeries (isRealSeries_complexCoordOfNormalized v₀ hv₀)
  have hrad : 0 < (realPartSeries φs).radius := by
    rw [radius_realPartSeries hreal]
    exact radius_pos_phiSeries (isConvergentCoord_complexCoordOfNormalized v₀ hv₀)
  let φ_real : ℝ → ℝ := fun u ↦ (realPartSeries φs).evalAt u
  have hφ_an : AnalyticAt ℝ φ_real 0 := analyticAt_evalAt_real hrad
  have hφ_ts : PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries φ_real 0) = φs := by
    rw [taylorSeries_evalAt_real hrad, map_realPartSeries hreal]
  have hφ_even : (fun u : ℝ ↦ φ_real (2 * 0 - u)) =ᶠ[𝓝 (0 : ℝ)] φ_real :=
    Eventually.of_forall fun u ↦ by
      simpa [φ_real] using evalAt_realPartSeries_neg_of_isEven (phiSeries_isEven vc) u
  obtain ⟨g, hg_an, hφg⟩ :=
    (hφ_an.eventually_comp_two_mul_sub_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hφ_even
  have hφg' : ∀ᶠ u in 𝓝 (0 : ℝ), φ_real u = g (u ^ 2) :=
    hφg.mono fun u hu ↦ by simpa using hu
  have hg0 : g 0 = 0 := by
    have h0 : φ_real 0 = g (0 ^ 2) := hφg'.self_of_nhds
    have hφ0 : φ_real 0 = 0 := by
      dsimp only [φ_real]
      rw [PowerSeries.evalAt_at_zero, Algebra.algebraMap_self_apply,
        ← coeff_zero_eq_constantCoeff_apply, coeff_realPartSeries,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_phiSeries, Complex.zero_re]
    simpa [hφ0] using h0.symm
  exact ⟨φ_real, g, hφ_an, hg_an, hg0, hφ_ts, hφg'⟩

/-- **Section 5 real-analytic normalizing homotopy (`\eqref{implicit}`, `\eqref{hatv}`)**:
for any normalized coordinate `v₀`, there exist a real-analytic function `g` with `g(0) = 0` and a
real-analytic family `v(x, \delta)` on `ball 0 r₀ ×ˢ Ioo (-ε₀) (1 + ε₀)` such that:
- `v(0, \delta) = 0` and `\partial_x v(0, \delta) = 1` for all `\delta`,
- `v(\cdot, 0) = v_0` and `v(\cdot, 1) = \hat v` near `0`,
- `v(x, \delta) = v_0(x - \delta g(v(x, \delta)^2))` (`\eqref{implicit}`),
- `\partial_\delta v(x, \delta) = -g(v(x, \delta)^2) \partial_x v(x, \delta)` (`\eqref{pde}`). -/
theorem exists_realAnalytic_potentialEvolution {v₀ : ℝ → ℝ} (hv₀ : IsNormalizedCoord v₀) :
    ∃ (g : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (r₀ ε₀ : ℝ),
      0 < r₀ ∧ 0 < ε₀ ∧
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      AnalyticOnNhd ℝ (Function.uncurry v) (ball 0 r₀ ×ˢ Ioo (-ε₀) (1 + ε₀)) ∧
      (∀ δ ∈ Ioo (-ε₀) (1 + ε₀), v 0 δ = 0 ∧ deriv (fun x ↦ v x δ) 0 = 1) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), v x 0 = v₀ x) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), v x 1 = canonicalOddCoord v₀ hv₀ x) ∧
      (∀ x ∈ ball 0 r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀), v x δ = v₀ (x - δ * g (v x δ ^ 2))) ∧
      (∀ x ∈ ball 0 r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
        deriv (fun t ↦ v x t) δ = -g (v x δ ^ 2) * deriv (fun ξ ↦ v ξ δ) x) := by
  obtain ⟨φ_real, g, hφ_an, hg_an, hg0, hφ_ts, hφg⟩ := exists_g_of_phiSeries hv₀
  obtain ⟨Θ₀, hΘ₀_coe, h0_src, h0_tgt, hw₀0, -, hΘ₀_symm_an, hw₀d0, -, -⟩ :=
    hv₀.exists_local_inverse
  let w₀ : ℝ → ℝ := Θ₀.symm
  let gs : ℝ → ℝ := fun u ↦ g (u ^ 2)
  have hgs_an : AnalyticAt ℝ gs 0 := hg_an.comp_of_eq (analyticAt_id.pow 2) (by norm_num)
  have hgs0 : gs 0 = 0 := by simp [gs, hg0]
  have hgs_deriv0 : deriv gs 0 = 0 := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    change deriv (g ∘ fun u : ℝ ↦ u ^ 2) 0 = 0
    rw [deriv_comp (0 : ℝ) (by simpa using hg_an.differentiableAt) hsq.differentiableAt,
      hsq.deriv, mul_zero]
  have hw₀_an : AnalyticAt ℝ w₀ 0 := hΘ₀_symm_an 0 h0_tgt
  have hnhds : ∀ᶠ u in 𝓝 (0 : ℝ),
      u ∈ Θ₀.target ∧ AnalyticAt ℝ gs u ∧ (3 / 4 : ℝ) ≤ deriv w₀ u ∧ |deriv gs u| ≤ 1 / 8 := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Θ₀.target := Θ₀.open_target.mem_nhds h0_tgt
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), AnalyticAt ℝ gs u := hgs_an.eventually_analyticAt
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), (3 / 4 : ℝ) < deriv w₀ u :=
      hw₀_an.deriv.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (by linarith : (3 / 4 : ℝ) < deriv w₀ 0))
    have h4 : ∀ᶠ u in 𝓝 (0 : ℝ), |deriv gs u| < 1 / 8 := by
      have hcont : ContinuousAt (fun u ↦ |deriv gs u|) 0 :=
        continuous_abs.continuousAt.comp hgs_an.deriv.continuousAt
      exact hcont.tendsto.eventually (Iio_mem_nhds (by simp [hgs_deriv0]))
    filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
    exact ⟨hu1, hu2, le_of_lt hu3, le_of_lt hu4⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let r₀ : ℝ := r₁ / 4
  let ε₀ : ℝ := 1 / 2
  have hr₀_eq : r₀ = r₁ / 4 := rfl
  have hr₀_pos : 0 < r₀ := by positivity
  have hε₀_pos : 0 < ε₀ := by norm_num
  have hδ_in : ∀ δ ∈ Ioo (-ε₀) (1 + ε₀), δ ∈ Ioo (-2 : ℝ) 2 := by
    intro δ hδ
    rw [Set.mem_Ioo] at hδ ⊢
    dsimp only [ε₀] at hδ
    constructor <;> linarith
  have hΦ_deriv : ∀ δ ∈ Ioo (-2 : ℝ) 2, ∀ u ∈ ball (0 : ℝ) r₁,
      HasDerivAt (fun t ↦ w₀ t + δ * gs t) (deriv w₀ u + δ * deriv gs u) u ∧
      (1 / 2 : ℝ) ≤ deriv w₀ u + δ * deriv gs u := by
    intro δ hδ u hu
    have hw_d : HasDerivAt w₀ (deriv w₀ u) u :=
      (hΘ₀_symm_an u (hr₁_sub hu).1).differentiableAt.hasDerivAt
    have hg_d : HasDerivAt gs (deriv gs u) u := (hr₁_sub hu).2.1.differentiableAt.hasDerivAt
    refine ⟨hw_d.add (hg_d.const_mul δ), ?_⟩
    have habs_δ : |δ| ≤ 2 := abs_le.mpr ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩
    have habs_g : |deriv gs u| ≤ 1 / 8 := (hr₁_sub hu).2.2.2
    have hprod : |δ * deriv gs u| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |δ| * |deriv gs u| ≤ 2 * (1 / 8) :=
            mul_le_mul habs_δ habs_g (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hmul_lo : -(1 / 4 : ℝ) ≤ δ * deriv gs u := (abs_le.mp hprod).1
    linarith [(hr₁_sub hu).2.2.1]
  have hΦ_strictMono : ∀ δ ∈ Ioo (-2 : ℝ) 2,
      StrictMonoOn (fun t ↦ w₀ t + δ * gs t) (ball (0 : ℝ) r₁) := by
    intro δ hδ
    refine strictMonoOn_of_deriv_pos (convex_ball (0 : ℝ) r₁) ?_ ?_
    · intro u hu
      exact (hΦ_deriv δ hδ u hu).1.continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ ball (0 : ℝ) r₁ := interior_subset hu
      have hd := hΦ_deriv δ hδ u hu'
      rw [hd.1.deriv]
      linarith [hd.2]
  have hIcc_sub : Icc (-(r₁ / 2)) (r₁ / 2) ⊆ ball (0 : ℝ) r₁ := by
    intro u hu
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hexists_u : ∀ x ∈ ball (0 : ℝ) r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      ∃ u ∈ ball (0 : ℝ) r₁, w₀ u + δ * gs u = x := by
    intro x hx δ hδ
    have hδ2 : δ ∈ Ioo (-2 : ℝ) 2 := hδ_in δ hδ
    let φδ : ℝ → ℝ := fun t ↦ w₀ t + δ * gs t
    have hφδ_cont : ContinuousOn φδ (Icc (-(r₁ / 2)) (r₁ / 2)) := fun u hu ↦
      (hΦ_deriv δ hδ2 u (hIcc_sub hu)).1.continuousAt.continuousWithinAt
    have hφδ_0 : φδ 0 = 0 := by simp [φδ, w₀, hw₀0, hgs0]
    have hupper : r₀ ≤ φδ (r₁ / 2) := by
      have hcont_r : ContinuousOn φδ (Icc 0 (r₁ / 2)) :=
        hφδ_cont.mono fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
      have hdiff_r : DifferentiableOn ℝ φδ (Ioo 0 (r₁ / 2)) := fun u hu ↦
        (hΦ_deriv δ hδ2 u (hIcc_sub ⟨by linarith [hu.1], le_of_lt hu.2⟩)).1
          |>.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hderiv_c⟩ :=
        exists_deriv_eq_slope φδ (by positivity : (0 : ℝ) < r₁ / 2) hcont_r hdiff_r
      have hc_ball : c ∈ ball (0 : ℝ) r₁ := hIcc_sub ⟨by linarith [hc.1], le_of_lt hc.2⟩
      have hd_c := hΦ_deriv δ hδ2 c hc_ball
      rw [hd_c.1.deriv] at hderiv_c
      have hslope : (1 / 2 : ℝ) ≤ (φδ (r₁ / 2) - φδ 0) / (r₁ / 2 - 0) :=
        hderiv_c ▸ hd_c.2
      rw [hφδ_0, sub_zero, sub_zero, le_div_iff₀ (by positivity : (0 : ℝ) < r₁ / 2)] at hslope
      linarith [hr₀_eq]
    have hlower : φδ (-(r₁ / 2)) ≤ -r₀ := by
      have hcont_l : ContinuousOn φδ (Icc (-(r₁ / 2)) 0) :=
        hφδ_cont.mono fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
      have hdiff_l : DifferentiableOn ℝ φδ (Ioo (-(r₁ / 2)) 0) := fun u hu ↦
        (hΦ_deriv δ hδ2 u (hIcc_sub ⟨le_of_lt hu.1, by linarith [hu.2]⟩)).1
          |>.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hderiv_c⟩ :=
        exists_deriv_eq_slope φδ (by linarith : -(r₁ / 2) < (0 : ℝ)) hcont_l hdiff_l
      have hc_ball : c ∈ ball (0 : ℝ) r₁ := hIcc_sub ⟨le_of_lt hc.1, by linarith [hc.2]⟩
      have hd_c := hΦ_deriv δ hδ2 c hc_ball
      rw [hd_c.1.deriv] at hderiv_c
      have hslope : (1 / 2 : ℝ) ≤ (φδ 0 - φδ (-(r₁ / 2))) / (0 - -(r₁ / 2)) :=
        hderiv_c ▸ hd_c.2
      rw [hφδ_0, zero_sub, sub_neg_eq_add, zero_add,
        le_div_iff₀ (by positivity : (0 : ℝ) < r₁ / 2)] at hslope
      linarith [hr₀_eq]
    have hx_abs : |x| < r₀ := by simpa [mem_ball_zero_iff] using hx
    have hx_mem : x ∈ Icc (φδ (-(r₁ / 2))) (φδ (r₁ / 2)) :=
      ⟨by linarith [(abs_lt.mp hx_abs).1], by linarith [(abs_lt.mp hx_abs).2]⟩
    obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc (by linarith : -(r₁ / 2) ≤ r₁ / 2)
      hφδ_cont hx_mem
    exact ⟨u, hIcc_sub hu_icc, hu_eq⟩
  classical
  let v : ℝ → ℝ → ℝ := fun x δ ↦
    if h : ∃ u ∈ ball (0 : ℝ) r₁, w₀ u + δ * gs u = x then h.choose else 0
  have hv_spec : ∀ x ∈ ball (0 : ℝ) r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      v x δ ∈ ball (0 : ℝ) r₁ ∧ w₀ (v x δ) + δ * gs (v x δ) = x := by
    intro x hx δ hδ
    have h := hexists_u x hx δ hδ
    have hv_eq : v x δ = h.choose := by
      simp only [v, h, ↓reduceDIte]
    rw [hv_eq]
    exact h.choose_spec
  have hv_unique : ∀ x ∈ ball (0 : ℝ) r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      ∀ u ∈ ball (0 : ℝ) r₁, w₀ u + δ * gs u = x → u = v x δ := by
    intro x hx δ hδ u hu heq
    have hδ2 : δ ∈ Ioo (-2 : ℝ) 2 := hδ_in δ hδ
    have hsp := hv_spec x hx δ hδ
    exact (hΦ_strictMono δ hδ2).injOn hu hsp.1 (heq.trans hsp.2.symm)
  have hv_an : AnalyticOnNhd ℝ (Function.uncurry v) (ball 0 r₀ ×ˢ Ioo (-ε₀) (1 + ε₀)) := by
    rintro ⟨x, δ⟩ ⟨hx, hδ⟩
    have hδ2 : δ ∈ Ioo (-2 : ℝ) 2 := hδ_in δ hδ
    have hsp := hv_spec x hx δ hδ
    set u := v x δ
    let H : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ w₀ p.2 + p.1.2 * gs p.2 - p.1.1
    have hH_an : AnalyticAt ℝ H ((x, δ), u) := by
      have hw_u : AnalyticAt ℝ w₀ u := hΘ₀_symm_an u (hr₁_sub hsp.1).1
      have hgs_u : AnalyticAt ℝ gs u := (hr₁_sub hsp.1).2.1
      have hp1 : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ((x, δ), u) :=
        analyticAt_fst.comp analyticAt_fst
      have hp2 : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) ((x, δ), u) :=
        analyticAt_snd.comp analyticAt_fst
      exact ((hw_u.comp analyticAt_snd).add (hp2.mul (hgs_u.comp analyticAt_snd))).sub hp1
    have hH0 : H ((x, δ), u) = 0 := sub_eq_zero.mpr hsp.2
    have hH_deriv_ne : deriv (fun z ↦ H ((x, δ), z)) u ≠ 0 := by
      have hd := hΦ_deriv δ hδ2 u hsp.1
      have hd' : HasDerivAt (fun z ↦ H ((x, δ), z)) (deriv w₀ u + δ * deriv gs u) u := by
        simpa [H] using hd.1.sub_const x
      rw [hd'.deriv]
      linarith [hd.2]
    obtain ⟨v_loc, hv_loc_an, hv_loc_0, hv_loc_eq, -⟩ :=
      hH_an.exists_analyticAt_eventually_eq_zero_iff hH0 hH_deriv_ne
    have hdom_open : IsOpen (ball (0 : ℝ) r₀ ×ˢ Ioo (-ε₀) (1 + ε₀)) :=
      isOpen_ball.prod isOpen_Ioo
    have hv_loc_ball : ∀ᶠ p in 𝓝 (x, δ), v_loc p ∈ ball (0 : ℝ) r₁ :=
      hv_loc_an.continuousAt.tendsto.eventually
        (hv_loc_0.symm ▸ isOpen_ball.mem_nhds hsp.1)
    have hagree : v_loc =ᶠ[𝓝 (x, δ)] Function.uncurry v := by
      filter_upwards [hdom_open.mem_nhds ⟨hx, hδ⟩, hv_loc_ball, hv_loc_eq] with p hp hpb hpeq
      exact hv_unique p.1 hp.1 p.2 hp.2 (v_loc p) hpb (sub_eq_zero.mp hpeq)
    exact hv_loc_an.congr hagree
  have hv_implicit : ∀ x ∈ ball 0 r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      v x δ = v₀ (x - δ * g (v x δ ^ 2)) := by
    intro x hx δ hδ
    have hsp := hv_spec x hx δ hδ
    have hsub : x - δ * g (v x δ ^ 2) = w₀ (v x δ) := by
      linarith [hsp.2]
    rw [hsub]
    have hrt := Θ₀.right_inv (hr₁_sub hsp.1).1
    simpa [hΘ₀_coe, w₀] using hrt.symm
  have hv_pde : ∀ x ∈ ball 0 r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      deriv (fun t ↦ v x t) δ = -g (v x δ ^ 2) * deriv (fun ξ ↦ v ξ δ) x := by
    intro x hx δ hδ
    have hδ2 : δ ∈ Ioo (-2 : ℝ) 2 := hδ_in δ hδ
    have hsp := hv_spec x hx δ hδ
    set u := v x δ
    have hA_info := hΦ_deriv δ hδ2 u hsp.1
    set A := deriv w₀ u + δ * deriv gs u
    have hA_ne : A ≠ 0 := by linarith [hA_info.2]
    have hvx_an : AnalyticAt ℝ (fun ξ ↦ v ξ δ) x :=
      (hv_an (x, δ) ⟨hx, hδ⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hvt_an : AnalyticAt ℝ (fun t ↦ v x t) δ :=
      (hv_an (x, δ) ⟨hx, hδ⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hdx_eq : (fun ξ ↦ w₀ (v ξ δ) + δ * gs (v ξ δ)) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx] with ξ hξ
      exact (hv_spec ξ hξ δ hδ).2
    have hdx_deriv : A * deriv (fun ξ ↦ v ξ δ) x = 1 := by
      have hcomp := hA_info.1.comp x hvx_an.differentiableAt.hasDerivAt
      have h1 : deriv (fun ξ ↦ w₀ (v ξ δ) + δ * gs (v ξ δ)) x = 1 := by
        rw [hdx_eq.deriv_eq]; simp
      rw [← hcomp.deriv]
      exact h1
    have hdt_eq : (fun t ↦ w₀ (v x t) + t * gs (v x t)) =ᶠ[𝓝 δ] fun _ ↦ x := by
      filter_upwards [isOpen_Ioo.mem_nhds hδ] with t ht
      exact (hv_spec x hx t ht).2
    have hdt_deriv : A * deriv (fun t ↦ v x t) δ + gs u = 0 := by
      have hw_d : HasDerivAt w₀ (deriv w₀ u) u :=
        (hΘ₀_symm_an u (hr₁_sub hsp.1).1).differentiableAt.hasDerivAt
      have hgs_d : HasDerivAt gs (deriv gs u) u :=
        (hr₁_sub hsp.1).2.1.differentiableAt.hasDerivAt
      have hvt_d : HasDerivAt (fun t ↦ v x t) (deriv (fun t ↦ v x t) δ) δ :=
        hvt_an.differentiableAt.hasDerivAt
      have hterm1 := hw_d.comp δ hvt_d
      have hterm2 := (hasDerivAt_id δ).mul (hgs_d.comp δ hvt_d)
      have hsum := hterm1.add hterm2
      have hzero : deriv (fun t ↦ w₀ (v x t) + t * gs (v x t)) δ = 0 := by
        rw [hdt_eq.deriv_eq]; simp
      have hval := hsum.deriv.symm.trans hzero
      simp only [Function.comp_apply, id_eq, one_mul] at hval
      dsimp only [A, u] at *
      linarith
    apply mul_left_cancel₀ hA_ne
    calc
      A * deriv (fun t ↦ v x t) δ = -gs u := by linarith
      _ = -gs u * (A * deriv (fun ξ ↦ v ξ δ) x) := by rw [hdx_deriv, mul_one]
      _ = A * (-g (v x δ ^ 2) * deriv (fun ξ ↦ v ξ δ) x) := by simp only [gs, u]; ring
  have hv_origin : ∀ δ ∈ Ioo (-ε₀) (1 + ε₀), v 0 δ = 0 ∧ deriv (fun x ↦ v x δ) 0 = 1 := by
    intro δ hδ
    have h0_r0 : (0 : ℝ) ∈ ball (0 : ℝ) r₀ := mem_ball_self hr₀_pos
    have h0_r1 : (0 : ℝ) ∈ ball (0 : ℝ) r₁ := mem_ball_self hr₁_pos
    have hv0δ : v 0 δ = 0 :=
      (hv_unique 0 h0_r0 δ hδ 0 h0_r1 (by simp [w₀, hw₀0, hgs0])).symm
    refine ⟨hv0δ, ?_⟩
    have hδ2 : δ ∈ Ioo (-2 : ℝ) 2 := hδ_in δ hδ
    have hA_info := hΦ_deriv δ hδ2 0 h0_r1
    have hvx_an : AnalyticAt ℝ (fun ξ ↦ v ξ δ) 0 :=
      (hv_an (0, δ) ⟨h0_r0, hδ⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hdx_eq : (fun ξ ↦ w₀ (v ξ δ) + δ * gs (v ξ δ)) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [isOpen_ball.mem_nhds h0_r0] with ξ hξ
      exact (hv_spec ξ hξ δ hδ).2
    have h1_at : HasDerivAt (fun t ↦ w₀ t + δ * gs t)
        (deriv w₀ (v 0 δ) + δ * deriv gs (v 0 δ)) (v 0 δ) := by
      simpa [hv0δ] using hA_info.1
    have hcomp := h1_at.comp (0 : ℝ) hvx_an.differentiableAt.hasDerivAt
    have h1 : deriv (fun ξ ↦ w₀ (v ξ δ) + δ * gs (v ξ δ)) 0 = 1 := by
      rw [hdx_eq.deriv_eq]; simp
    have hmul :
        (deriv w₀ (v 0 δ) + δ * deriv gs (v 0 δ)) * deriv (fun ξ ↦ v ξ δ) 0 = 1 :=
      hcomp.deriv.symm.trans h1
    simpa [hv0δ, w₀, hw₀d0, hgs_deriv0] using hmul
  have hv_at_zero : ∀ᶠ x in 𝓝 (0 : ℝ), v x 0 = v₀ x := by
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-ε₀) (1 + ε₀) := ⟨by linarith, by linarith⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) hr₀_pos] with x hx
    simpa using hv_implicit x hx 0 h0_Ioo
  have hv_at_one : ∀ᶠ x in 𝓝 (0 : ℝ), v x 1 = canonicalOddCoord v₀ hv₀ x := by
    have h1_Ioo : (1 : ℝ) ∈ Ioo (-ε₀) (1 + ε₀) := ⟨by linarith, by linarith⟩
    have h0_r0 : (0 : ℝ) ∈ ball (0 : ℝ) r₀ := mem_ball_self hr₀_pos
    let v₁ : ℝ → ℝ := fun x ↦ v x 1
    have hv₁_an : AnalyticAt ℝ v₁ 0 :=
      (hv_an (0, 1) ⟨h0_r0, h1_Ioo⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hv₁_0 : v₁ 0 = 0 := (hv_origin 1 h1_Ioo).1
    let hfun : ℝ → ℝ := fun u ↦ w₀ u + φ_real u
    have hφ_d0 : deriv φ_real 0 = 0 := by
      have h1 := congrArg (coeff 1) hφ_ts
      rw [PowerSeries.coeff_map, coeff_taylorSeries, Function.iterate_one] at h1
      dsimp [Function.swap] at h1
      rw [dslope_same, coeff_one_phiSeries] at h1
      exact Complex.ofReal_eq_zero.mp h1
    have hφ_0 : φ_real 0 = 0 := by
      have h0 := congrArg constantCoeff hφ_ts
      rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_taylorSeries,
        Function.iterate_zero_apply, constantCoeff_phiSeries] at h0
      exact Complex.ofReal_eq_zero.mp h0
    have hh_norm : IsNormalizedCoord hfun := by
      rw [isNormalizedCoord_def]
      refine ⟨hw₀_an.add hφ_an, by simp [hfun, w₀, hw₀0, hφ_0], ?_⟩
      have hd : HasDerivAt hfun (deriv w₀ 0 + deriv φ_real 0) 0 :=
        hw₀_an.differentiableAt.hasDerivAt.add hφ_an.differentiableAt.hasDerivAt
      rw [hd.deriv, hw₀d0, hφ_d0, add_zero]
    have hvw₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (w₀ z) = z := by
      filter_upwards [Θ₀.open_target.mem_nhds h0_tgt] with z hz
      simpa [hΘ₀_coe, w₀] using Θ₀.right_inv hz
    have hh_coord : complexCoordOfNormalized hfun hh_norm =
        (hatCoord (complexCoordOfNormalized v₀ hv₀))⁻¹ := by
      apply FormalCoordinate.ext
      rw [toPowerSeries_complexCoordOfNormalized,
        show taylorSeries hfun 0 = taylorSeries w₀ 0 + taylorSeries φ_real 0 from
          taylorSeries_add hw₀_an hφ_an,
        map_add, ← toPowerSeries_inv_complexCoordOfNormalized hv₀ hw₀_an hw₀0 hvw₀, hφ_ts,
        inv_add_phiSeries_eq_inv_hatCoord]
    have hh_comp_v₁ : ∀ᶠ x in 𝓝 (0 : ℝ), hfun (v₁ x) = x := by
      have hv₁_tend : Tendsto v₁ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [hv₁_0] using hv₁_an.continuousAt.tendsto
      filter_upwards [ball_mem_nhds (0 : ℝ) hr₀_pos, hv₁_tend.eventually hφg] with x hx hφx
      have hsp := hv_spec x hx 1 h1_Ioo
      have hgsx : φ_real (v₁ x) = gs (v₁ x) := hφx
      simpa [hfun, v₁, hgsx] using hsp.2
    have hv₁_ts : PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries v₁ 0) =
        (hatCoord (complexCoordOfNormalized v₀ hv₀)).toPowerSeries := by
      have hinv := toPowerSeries_inv_complexCoordOfNormalized hh_norm hv₁_an hv₁_0 hh_comp_v₁
      rw [hh_coord, inv_inv] at hinv
      exact hinv.symm
    have hvhat_ts :
        PowerSeries.map (algebraMap ℝ ℂ) (taylorSeries (canonicalOddCoord v₀ hv₀) 0) =
          (hatCoord (complexCoordOfNormalized v₀ hv₀)).toPowerSeries := by
      have hc := congrArg FormalCoordinate.toPowerSeries (complexCoord_canonicalOddCoord v₀ hv₀)
      simpa [toPowerSeries_complexCoordOfNormalized] using hc
    have hts_eq : taylorSeries v₁ 0 = taylorSeries (canonicalOddCoord v₀ hv₀) 0 := by
      ext n
      have hn := congrArg (coeff n) (hv₁_ts.trans hvhat_ts.symm)
      simp only [PowerSeries.coeff_map] at hn
      exact Complex.ofReal_injective hn
    exact (hv₁_an.taylorSeries_eq_taylorSeries_iff
      ((isNormalizedCoord_def _).mp (isNormalizedCoord_canonicalOddCoord v₀ hv₀)).1).mp hts_eq
  exact ⟨g, v, r₀, ε₀, hr₀_pos, hε₀_pos, hg_an, hg0, hv_an, hv_origin, hv_at_zero, hv_at_one,
    hv_implicit, hv_pde⟩

end RealAnalyticHomotopy

end Papers.arxiv_2608_24624

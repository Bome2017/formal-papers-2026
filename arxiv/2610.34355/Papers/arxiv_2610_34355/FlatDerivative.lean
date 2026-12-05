module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34355.BidiscDefs

import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Complex.Sqrt

/-!
# Derivative Rigidity for Left Inverses of the Normalized Flat Geodesic

Polydisc Schwarz–Pick slice estimates along $(0, -\mu^2)$, the radial-conjugate estimate
$\lvert \partial_s G(0, \zeta) + \zeta \overline{\partial_s G(0, \zeta)} \rvert \le
(1 - \lvert \zeta \rvert^2) / 2$, and Cauchy/Fourier coefficient vanishing proving
$\partial_s G(0, \lambda) = c - \overline{c} \lambda$ with $c = \partial_s G(0, 0)$ and
$\lvert c \rvert \le 1 / 2$ for every holomorphic left inverse $G$ of the normalized flat
geodesic $f_0(\lambda) = (0, \lambda)$. Formalizes Lemma 3.1 of Naveen Gupta, *Lempert left
inverses of the Royal and Flat geodesics of the symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.norm_partialS_flatGeodesicZero_sub_add_le`: polydisc Schwarz–Pick
  inequality along $(0, -\mu^2)$.
* `Papers.arxiv_2610_34355.norm_partialS_flatGeodesicZero_add_mul_conj_le`: sharp estimate
  $\lvert \partial_s G(0, \zeta) + \zeta \overline{\partial_s G(0, \zeta)} \rvert \le
  (1 - \lvert \zeta \rvert^2) / 2$.
* `Papers.arxiv_2610_34355.norm_partialS_flatGeodesicZero_zero_le`: origin bound
  $\lvert \partial_s G(0, 0) \rvert \le 1 / 2$.
* `Papers.arxiv_2610_34355.partialS_flatGeodesicZero_eq`,
  `Papers.arxiv_2610_34355.existsUnique_norm_le_half_partialS_flatGeodesicZero`: affine
  rigidity $\partial_s G(0, \lambda) = c - \overline{c} \lambda$ with $c = \partial_s G(0, 0)$
  and $\lvert c \rvert \le 1 / 2$.

## Source correspondence

* Lemma 3.1 (`\label{lem:flat_main}`, `arXiv:2610.34355v1`, lines 297–324):
  `norm_partialS_flatGeodesicZero_sub_add_le`, `norm_partialS_flatGeodesicZero_add_mul_conj_le`,
  `norm_partialS_flatGeodesicZero_zero_le`, `partialS_flatGeodesicZero_eq`,
  `existsUnique_norm_le_half_partialS_flatGeodesicZero`.

## Formalization Notes

* In Lemma 3.1 (`\label{eq:lem_flat}`, line 314), Eq. (3.1) is printed with a minus sign
  $\lvert f(\zeta) - \zeta \overline{f(\zeta)} \rvert \le (1 - \lvert \zeta \rvert^2) / 2$,
  whereas squaring the preceding inequality gives the plus sign formalized in
  `norm_partialS_flatGeodesicZero_add_mul_conj_le`. Lines 321–322 also omit the conjugation bar on
  $\overline{f(0)}$ on the right-hand side.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped Complex.UnitDisc

section LemmaFlatMain

private lemma exists_circle_mul_eq_norm (z : ℂ) :
    ∃ u : Circle, (u : ℂ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz; exact ⟨1, by simp⟩
  · refine ⟨⟨starRingEnd ℂ z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]
    · change (starRingEnd ℂ z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma hasDerivAt_moebius_neg_mul_circle (a : 𝔻) (u : Circle) :
    HasDerivAt
      (fun ξ : ℂ ↦ ((u : ℂ) * ξ - -(a : ℂ)) / (1 - starRingEnd ℂ (-(a : ℂ)) * ((u : ℂ) * ξ)))
      ((u : ℂ) * (1 - (‖(a : ℂ)‖ ^ 2 : ℂ))) 0 := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (w - -(a : ℂ)) / (1 - starRingEnd ℂ (-(a : ℂ)) * w))
      (1 - (‖(a : ℂ)‖ ^ 2 : ℂ)) ((u : ℂ) * 0) := by
    have h0 := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-(a : ℂ)) 0 (by simp)
    have hval : (1 - starRingEnd ℂ (-(a : ℂ)) * -(a : ℂ)) /
        (1 - starRingEnd ℂ (-(a : ℂ)) * 0) ^ 2 = 1 - (‖(a : ℂ)‖ ^ 2 : ℂ) := by
      simp only [mul_zero, sub_zero, one_pow, div_one, map_neg, neg_mul_neg, Complex.conj_mul']
    rw [hval] at h0
    simpa only [mul_zero] using h0
  have h2 : HasDerivAt (fun ξ : ℂ ↦ (u : ℂ) * ξ) (u : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (u : ℂ)
  simpa only [Function.comp_def] using (h1.comp (0 : ℂ) h2).congr_deriv (mul_comm _ (u : ℂ))

private lemma norm_partialS_flatGeodesicZero_sub_add_aux {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) (μ : 𝔻) (u₁ u₂ : Circle) :
    ‖(u₁ : ℂ) * (partialS G (flatGeodesicZero (-(μ * μ))) - (μ : ℂ)) +
        (u₂ : ℂ) * (partialS G (flatGeodesicZero (-(μ * μ))) + (μ : ℂ))‖ ≤
      1 + ‖(μ : ℂ)‖ ^ 2 := by
  rcases isHolomorphicOnDomain_iff.mp (isHolomorphicToDisc_iff.mp hG.isHolomorphicToDisc) with
    ⟨g, hgd, hGg⟩
  let ψ₁ : ℂ → ℂ := fun ξ ↦
    ((u₁ : ℂ) * ξ - -(μ : ℂ)) / (1 - starRingEnd ℂ (-(μ : ℂ)) * ((u₁ : ℂ) * ξ))
  let ψ₂ : ℂ → ℂ := fun ξ ↦
    ((u₂ : ℂ) * ξ - (μ : ℂ)) / (1 - starRingEnd ℂ (μ : ℂ) * ((u₂ : ℂ) * ξ))
  let γ : ℂ → ℂ × ℂ := fun ξ ↦ (ψ₁ ξ + ψ₂ ξ, ψ₁ ξ * ψ₂ ξ)
  let h : ℂ → ℂ := g ∘ γ
  have hrot (u : Circle) : MapsTo (fun ξ : ℂ ↦ (u : ℂ) * ξ) (ball 0 1) (ball 0 1) :=
    fun ξ hξ ↦ by rw [mem_ball_zero_iff] at hξ ⊢; simpa [norm_mul, Circle.norm_coe] using hξ
  have hψ₁_maps : MapsTo ψ₁ (ball 0 1) (ball 0 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -(μ : ℂ))
      (by simpa using μ.norm_lt_one)).comp (hrot u₁)
  have hψ₂_maps : MapsTo ψ₂ (ball 0 1) (ball 0 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := (μ : ℂ))
      μ.norm_lt_one).comp (hrot u₂)
  have hψ₁_diff : DifferentiableOn ℂ ψ₁ (ball 0 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -(μ : ℂ))
      (by simpa using μ.norm_lt_one)).comp
      ((differentiable_const (u₁ : ℂ) |>.mul differentiable_id).differentiableOn) (hrot u₁)
  have hψ₂_diff : DifferentiableOn ℂ ψ₂ (ball 0 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := (μ : ℂ))
      μ.norm_lt_one).comp
      ((differentiable_const (u₂ : ℂ) |>.mul differentiable_id).differentiableOn) (hrot u₂)
  have hγ_maps : MapsTo γ (ball 0 1) symmetrizedBidisc := fun ξ hξ ↦
    symmetrization_mem_symmetrizedBidisc (.mk _ (mem_ball_zero_iff.mp (hψ₁_maps hξ)))
      (.mk _ (mem_ball_zero_iff.mp (hψ₂_maps hξ)))
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    hgd.comp ((hψ₁_diff.add hψ₂_diff).prodMk (hψ₁_diff.mul hψ₂_diff)) hγ_maps
  have hh_maps : MapsTo h (ball 0 1) (ball 0 1) := fun ξ hξ ↦ by
    change g (γ ξ) ∈ ball 0 1
    rw [hGg ⟨γ ξ, hγ_maps hξ⟩, mem_ball_zero_iff]
    exact (G ⟨γ ξ, hγ_maps hξ⟩).norm_lt_one
  let ζ : 𝔻 := -(μ * μ)
  have hγ0 : γ 0 = (flatGeodesicZero ζ : ℂ × ℂ) := by
    simp only [γ, ψ₁, ψ₂, mul_zero, zero_sub, sub_zero, div_one, neg_neg,
      coe_flatGeodesicZero, Prod.mk.injEq, ζ, UnitDisc.coe_neg, UnitDisc.coe_mul]
    exact ⟨add_neg_cancel _, by ring⟩
  have hh0 : h 0 = -((μ : ℂ) ^ 2) := by
    change g (γ 0) = -((μ : ℂ) ^ 2)
    rw [hγ0, hGg (flatGeodesicZero ζ)]
    rw [hG.left_inv ζ]
    simp [ζ, sq]
  have hdψ₁ : HasDerivAt ψ₁ ((u₁ : ℂ) * (1 - (‖(μ : ℂ)‖ ^ 2 : ℂ))) 0 :=
    hasDerivAt_moebius_neg_mul_circle μ u₁
  have hdψ₂ : HasDerivAt ψ₂ ((u₂ : ℂ) * (1 - (‖(μ : ℂ)‖ ^ 2 : ℂ))) 0 := by
    simpa [ψ₂, norm_neg] using hasDerivAt_moebius_neg_mul_circle (-μ) u₂
  have hdγ : HasDerivAt γ
      (((1 - (‖(μ : ℂ)‖ ^ 2 : ℂ)) * ((u₁ : ℂ) + (u₂ : ℂ))),
        ((1 - (‖(μ : ℂ)‖ ^ 2 : ℂ)) * ((u₂ : ℂ) * (μ : ℂ) - (u₁ : ℂ) * (μ : ℂ)))) 0 := by
    have hsum := hdψ₁.add hdψ₂
    have hprod := hdψ₁.mul hdψ₂
    have hψ₁0 : ψ₁ 0 = (μ : ℂ) := by simp [ψ₁]
    have hψ₂0 : ψ₂ 0 = -(μ : ℂ) := by simp [ψ₂]
    rw [hψ₁0, hψ₂0] at hprod
    refine (hsum.congr_deriv ?_).prodMk (hprod.congr_deriv ?_) <;> ring
  have hgF : HasFDerivAt g (domainFDeriv (fun r : symmetrizedBidisc ↦ (G r : ℂ))
      (flatGeodesicZero ζ)) (γ 0) := by
    rw [hγ0, domainFDeriv_eq_fderiv isOpen_symmetrizedBidisc hGg (flatGeodesicZero ζ)]
    exact (hgd.differentiableAt
      (isOpen_symmetrizedBidisc.mem_nhds (flatGeodesicZero ζ).2)).hasFDerivAt
  have hdh : HasDerivAt h
      ((1 - (‖(μ : ℂ)‖ ^ 2 : ℂ)) *
        ((u₁ : ℂ) * (partialS G (flatGeodesicZero ζ) - (μ : ℂ)) +
          (u₂ : ℂ) * (partialS G (flatGeodesicZero ζ) + (μ : ℂ)))) 0 := by
    have hcomp := hgF.comp_hasDerivAt 0 hdγ
    rw [domainFDeriv_symmetrizedBidisc_apply, partialP_flatGeodesicZero_eq_one hG ζ] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hh_diff hh_maps (mem_ball_self zero_lt_one)
  simp only [hdh.deriv, hh0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, div_one] at hsp
  have h1m : 0 < 1 - ‖(μ : ℂ)‖ ^ 2 := sub_pos.mpr μ.sq_norm_lt_one
  have hden : 0 < 1 - ‖-((μ : ℂ) ^ 2)‖ ^ 2 := by
    rw [norm_neg, norm_pow, ← pow_mul]
    have h4 : (‖(μ : ℂ)‖ ^ 2) ^ 2 < 1 :=
      pow_lt_one₀ (sq_nonneg _) μ.sq_norm_lt_one two_ne_zero
    linarith [show ‖(μ : ℂ)‖ ^ (2 * 2) = (‖(μ : ℂ)‖ ^ 2) ^ 2 by ring]
  rw [div_le_one hden] at hsp
  have hnorm_id : ‖(1 - (‖(μ : ℂ)‖ ^ 2 : ℂ)) *
      ((u₁ : ℂ) * (partialS G (flatGeodesicZero ζ) - (μ : ℂ)) +
        (u₂ : ℂ) * (partialS G (flatGeodesicZero ζ) + (μ : ℂ)))‖ =
      (1 - ‖(μ : ℂ)‖ ^ 2) * ‖(u₁ : ℂ) * (partialS G (flatGeodesicZero ζ) - (μ : ℂ)) +
        (u₂ : ℂ) * (partialS G (flatGeodesicZero ζ) + (μ : ℂ))‖ := by
    rw [norm_mul, show (1 - (‖(μ : ℂ)‖ ^ 2 : ℂ)) = ((1 - ‖(μ : ℂ)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1m.le]
  have hrhs : 1 - ‖-((μ : ℂ) ^ 2)‖ ^ 2 = (1 - ‖(μ : ℂ)‖ ^ 2) * (1 + ‖(μ : ℂ)‖ ^ 2) := by
    rw [norm_neg, norm_pow]; ring
  rw [hnorm_id, hrhs] at hsp
  exact le_of_mul_le_mul_left hsp h1m

/-- **Polydisc Schwarz--Pick inequality along $(0, -\mu^2)$**: for any holomorphic left inverse
`G` of `flatGeodesicZero` and any `μ : 𝔻`,
`‖∂_s G(0, -μ^2) - μ‖ + ‖∂_s G(0, -μ^2) + μ‖ ≤ 1 + ‖μ‖^2`. -/
theorem norm_partialS_flatGeodesicZero_sub_add_le {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) (μ : 𝔻) :
    ‖partialS G (flatGeodesicZero (-(μ * μ))) - (μ : ℂ)‖ +
        ‖partialS G (flatGeodesicZero (-(μ * μ))) + (μ : ℂ)‖ ≤
      1 + ‖(μ : ℂ)‖ ^ 2 := by
  obtain ⟨u₁, hu₁⟩ := exists_circle_mul_eq_norm
    (partialS G (flatGeodesicZero (-(μ * μ))) - (μ : ℂ))
  obtain ⟨u₂, hu₂⟩ := exists_circle_mul_eq_norm
    (partialS G (flatGeodesicZero (-(μ * μ))) + (μ : ℂ))
  have hle := norm_partialS_flatGeodesicZero_sub_add_aux hG μ u₁ u₂
  rw [hu₁, hu₂, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hle
  exact hle

private lemma norm_sq_add_mul_conj_identity (w ζ : ℂ) :
    ‖w + ζ * starRingEnd ℂ w‖ ^ 2 =
      ‖w‖ ^ 2 * (1 + ‖ζ‖ ^ 2) + (‖w ^ 2 + ζ‖ ^ 2 - ‖w‖ ^ 4 - ‖ζ‖ ^ 2) := by
  rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, sq w]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma parallelogram_norm_sq_sub_add (w μ : ℂ) :
    ‖w - μ‖ ^ 2 + ‖w + μ‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  ring

/-- **Radial-conjugate Schwarz--Pick estimate**: for any holomorphic left inverse `G` of
`flatGeodesicZero` and any `ζ : 𝔻`,
`‖∂_s G(0, ζ) + ζ * conj (∂_s G(0, ζ))‖ ≤ (1 - ‖ζ‖^2) / 2`. -/
theorem norm_partialS_flatGeodesicZero_add_mul_conj_le {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) (ζ : 𝔻) :
    ‖partialS G (flatGeodesicZero ζ) +
        (ζ : ℂ) * starRingEnd ℂ (partialS G (flatGeodesicZero ζ))‖ ≤
      (1 - ‖(ζ : ℂ)‖ ^ 2) / 2 := by
  let μc : ℂ := Complex.sqrt (-(ζ : ℂ))
  have hμc_sq : μc ^ 2 = -(ζ : ℂ) := Complex.sq_sqrt _
  have hμc_norm_sq : ‖μc‖ ^ 2 = ‖(ζ : ℂ)‖ := by rw [← norm_pow, hμc_sq, norm_neg]
  have hμc_lt : ‖μc‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg μc), hμc_norm_sq]; exact ζ.norm_lt_one
  let μ : 𝔻 := UnitDisc.mk μc hμc_lt
  have hζ_eq : -(μ * μ) = ζ := by
    ext; simp only [UnitDisc.coe_neg, UnitDisc.coe_mul, μ, UnitDisc.coe_mk, ← sq, hμc_sq, neg_neg]
  have h1 := norm_partialS_flatGeodesicZero_sub_add_le hG μ
  rw [hζ_eq, UnitDisc.coe_mk, hμc_norm_sq] at h1
  set w : ℂ := partialS G (flatGeodesicZero ζ)
  have hsq1 : (‖w - μc‖ + ‖w + μc‖) ^ 2 ≤ (1 + ‖(ζ : ℂ)‖) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) h1 2
  have hprod : ‖w - μc‖ * ‖w + μc‖ = ‖w ^ 2 + (ζ : ℂ)‖ := by
    rw [← norm_mul, show (w - μc) * (w + μc) = w ^ 2 - μc ^ 2 by ring, hμc_sq, sub_neg_eq_add]
  have hpar := parallelogram_norm_sq_sub_add w μc
  rw [hμc_norm_sq] at hpar
  have hmid : ‖w ^ 2 + (ζ : ℂ)‖ ≤ (1 + ‖(ζ : ℂ)‖ ^ 2) / 2 - ‖w‖ ^ 2 := by
    linarith [show (‖w - μc‖ + ‖w + μc‖) ^ 2 =
      ‖w - μc‖ ^ 2 + ‖w + μc‖ ^ 2 + 2 * (‖w - μc‖ * ‖w + μc‖) by ring]
  have hsq2 : ‖w ^ 2 + (ζ : ℂ)‖ ^ 2 ≤ ((1 + ‖(ζ : ℂ)‖ ^ 2) / 2 - ‖w‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmid 2
  have hbound_sq : ‖w + (ζ : ℂ) * starRingEnd ℂ w‖ ^ 2 ≤ ((1 - ‖(ζ : ℂ)‖ ^ 2) / 2) ^ 2 := by
    rw [norm_sq_add_mul_conj_identity]
    linarith [hsq2, show ((1 + ‖(ζ : ℂ)‖ ^ 2) / 2 - ‖w‖ ^ 2) ^ 2 +
        (‖w‖ ^ 2 * (1 + ‖(ζ : ℂ)‖ ^ 2) - ‖w‖ ^ 4 - ‖(ζ : ℂ)‖ ^ 2) =
      ((1 - ‖(ζ : ℂ)‖ ^ 2) / 2) ^ 2 by ring]
  have hpos_rhs : 0 ≤ (1 - ‖(ζ : ℂ)‖ ^ 2) / 2 :=
    div_nonneg (sub_nonneg.mpr ζ.sq_norm_lt_one.le) zero_le_two
  exact (abs_le_of_sq_le_sq' hbound_sq hpos_rhs).2

/-- **Bound at the origin for $\partial_s G$**: for any holomorphic left inverse `G` of
`flatGeodesicZero`, `‖∂_s G(0, 0)‖ ≤ 1 / 2`. -/
theorem norm_partialS_flatGeodesicZero_zero_le {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) :
    ‖partialS G (flatGeodesicZero 0)‖ ≤ 1 / 2 := by
  simpa using norm_partialS_flatGeodesicZero_add_mul_conj_le hG 0

private lemma integral_circleMap_zpow_neg_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (2 * π : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (-(k : ℤ))) =
      (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  have hcif :=
    (hf.mono (closedBall_subset_ball hr1)).circleIntegral_one_div_sub_center_pow_smul hr0 k
  have hsub := TauCeti.circleIntegral_sub_zpow_sub_one_smul f 0 hr0.ne' (-(k : ℤ))
  have hring : (∮ z in C(0, r), (z - 0) ^ (-(k : ℤ) - 1) • f z) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; linarith
    rw [sub_zero, one_div, smul_eq_mul, smul_eq_mul, zpow_sub_one₀ hz0, zpow_neg, zpow_natCast,
      ← inv_pow, ← pow_succ, inv_pow]
  rw [hring, hcif] at hsub
  have hint_eq : (∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (-(k : ℤ))) =
      (r : ℂ) ^ k *
        (∫ θ in (0 : ℝ)..2 * π, circleMap 0 r θ ^ (-(k : ℤ)) • f (circleMap 0 r θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    rw [smul_eq_mul, hcm, mul_zpow]
    have hk : (r : ℂ) ^ k * (r : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hrc)]
    calc
      f ((r : ℂ) * circleMap 0 1 θ) * circleMap 0 1 θ ^ (-(k : ℤ))
          = (1 * circleMap 0 1 θ ^ (-(k : ℤ))) * f ((r : ℂ) * circleMap 0 1 θ) := by ring
      _ = ((r : ℂ) ^ k * (r : ℂ) ^ (-(k : ℤ)) * circleMap 0 1 θ ^ (-(k : ℤ))) *
            f ((r : ℂ) * circleMap 0 1 θ) := by rw [hk]
      _ = (r : ℂ) ^ k * ((r : ℂ) ^ (-(k : ℤ)) * circleMap 0 1 θ ^ (-(k : ℤ)) *
            f ((r : ℂ) * circleMap 0 1 θ)) := by ring
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hci_val :
      (∫ θ in (0 : ℝ)..2 * π, circleMap 0 r θ ^ (-(k : ℤ)) • f (circleMap 0 r θ)) =
        (2 * π : ℂ) * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [← smul_eq_mul, ← hsub, smul_eq_mul]
    ring
  rw [hint_eq, hci_val]
  field_simp [h2pi]

private lemma integral_circleMap_conj_part_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * π : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * π,
          circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
            (circleMap 0 1 θ) ^ (-(0 : ℕ) : ℤ)) =
      (r : ℂ) ^ 2 * starRingEnd ℂ (deriv f 0) := by
  have h1 := integral_circleMap_zpow_neg_eq hf hr0 hr1 1
  simp only [Nat.cast_one, pow_one, iteratedDeriv_one, Nat.factorial_one, div_one] at h1
  have hconj : starRingEnd ℂ ((2 * π : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * π,
        circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
          (circleMap 0 1 θ) ^ (-(0 : ℕ) : ℤ))) =
      (r : ℂ) ^ 2 * deriv f 0 := by
    rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal]
    simp only [map_ofNat, ← intervalIntegral.intervalIntegral_conj]
    have hint : (∫ θ in (0 : ℝ)..2 * π,
        starRingEnd ℂ (circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
          (circleMap 0 1 θ) ^ (-(0 : ℕ) : ℤ))) =
        (r : ℂ) * (∫ θ in (0 : ℝ)..2 * π,
          f (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (-1 : ℤ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, map_mul, starRingEnd_self_apply,
        _root_.conj_circleMap_zero, zpow_neg_one]
      have hinv : circleMap 0 r (-θ) = (r : ℂ) * (circleMap 0 1 θ)⁻¹ := by
        simp [circleMap, Complex.exp_neg]
      rw [hinv]
      ring
    rw [hint, ← mul_assoc, mul_comm ((2 * π : ℂ)⁻¹) (r : ℂ), mul_assoc, h1]
    ring
  simpa [sq, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hconj

private lemma integral_circleMap_conj_part_ge_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    (2 * π : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * π,
          circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
            (circleMap 0 1 θ) ^ (-((m + 2 : ℕ) : ℤ))) = 0 := by
  have hdcc : DiffContOnCl ℂ f (ball 0 r) :=
    ⟨hf.mono (ball_subset_ball hr1.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr1))⟩
  have hzero := hdcc.intervalIntegral_circleMap_zpow_smul_eq_zero hr0 (m := (m + 1 : ℤ)) (by omega)
  have hconj : starRingEnd ℂ ((2 * π : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * π,
        circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
          (circleMap 0 1 θ) ^ (-((m + 2 : ℕ) : ℤ)))) = 0 := by
    rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal]
    simp only [map_ofNat, ← intervalIntegral.intervalIntegral_conj]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hint : (∫ θ in (0 : ℝ)..2 * π,
        starRingEnd ℂ (circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
          (circleMap 0 1 θ) ^ (-((m + 2 : ℕ) : ℤ)))) =
        (r : ℂ) ^ (-(m : ℤ)) *
          (∫ θ in (0 : ℝ)..2 * π, circleMap 0 r θ ^ (m + 1 : ℤ) • f (circleMap 0 r θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [map_mul, map_zpow₀, starRingEnd_self_apply, _root_.conj_circleMap_zero,
        smul_eq_mul]
      have h1 : circleMap 0 1 (-θ) = (circleMap 0 1 θ)⁻¹ := by simp [circleMap, Complex.exp_neg]
      have hr1_eq : circleMap 0 r (-θ) = (r : ℂ) * (circleMap 0 1 θ)⁻¹ := by
        simp [circleMap, Complex.exp_neg]
      have hcm : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap]
      rw [h1, hr1_eq, hcm, mul_zpow, inv_zpow, zpow_neg, inv_inv]
      have hm1 : (r : ℂ) ^ (-(m : ℤ)) * (r : ℂ) ^ ((m : ℤ) + 1) = (r : ℂ) := by
        rw [zpow_add₀ hrc, zpow_one, ← mul_assoc, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hrc),
          one_mul]
      have hpow : (circleMap 0 1 θ)⁻¹ * (circleMap 0 1 θ) ^ ((m + 2 : ℕ) : ℤ) =
          (circleMap 0 1 θ) ^ ((m : ℤ) + 1) := by
        rw [← zpow_neg_one, ← zpow_add₀ (circleMap_ne_center one_ne_zero)]
        congr 1; push_cast; ring
      calc
        (r : ℂ) * (circleMap 0 1 θ)⁻¹ * f ((r : ℂ) * circleMap 0 1 θ) *
            (circleMap 0 1 θ) ^ ((m + 2 : ℕ) : ℤ)
            = (r : ℂ) * ((circleMap 0 1 θ)⁻¹ * (circleMap 0 1 θ) ^ ((m + 2 : ℕ) : ℤ)) *
                f ((r : ℂ) * circleMap 0 1 θ) := by ring
        _ = (r : ℂ) * (circleMap 0 1 θ) ^ ((m : ℤ) + 1) *
              f ((r : ℂ) * circleMap 0 1 θ) := by rw [hpow]
        _ = ((r : ℂ) ^ (-(m : ℤ)) * (r : ℂ) ^ ((m : ℤ) + 1)) *
              (circleMap 0 1 θ) ^ ((m : ℤ) + 1) * f ((r : ℂ) * circleMap 0 1 θ) := by rw [hm1]
        _ = (r : ℂ) ^ (-(m : ℤ)) *
              ((r : ℂ) ^ ((m : ℤ) + 1) * (circleMap 0 1 θ) ^ ((m : ℤ) + 1) *
                f ((r : ℂ) * circleMap 0 1 θ)) := by ring
    rw [hint, hzero, mul_zero, mul_zero]
  exact star_eq_zero.mp hconj

private lemma norm_fourier_sum_integral_le {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) {f : ℂ → ℂ}
    (hf_eq : ∀ z : 𝔻, f (z : ℂ) = partialS G (flatGeodesicZero z))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    ‖(2 * π : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * π,
          (f (circleMap 0 r θ) +
              circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ))) *
            (circleMap 0 1 θ) ^ (-(k : ℤ)))‖ ≤
      (1 - r ^ 2) / 2 := by
  have hint_le : ‖∫ θ in (0 : ℝ)..2 * π,
      (f (circleMap 0 r θ) + circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ))) *
        (circleMap 0 1 θ) ^ (-(k : ℤ))‖ ≤ ((1 - r ^ 2) / 2) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    have hcm_norm : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr0]
    let ζ : 𝔻 := UnitDisc.mk (circleMap 0 r θ) (hcm_norm.symm ▸ hr1)
    have hbd := norm_partialS_flatGeodesicZero_add_mul_conj_le hG ζ
    rw [← hf_eq ζ] at hbd
    rw [norm_mul, show ‖(circleMap 0 1 θ) ^ (-(k : ℤ))‖ = 1 by simp, mul_one]
    simpa [ζ, hcm_norm] using hbd
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [sub_zero, abs_of_pos h2pi] at hint_le
  calc
    (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * π,
        (f (circleMap 0 r θ) + circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ))) *
          (circleMap 0 1 θ) ^ (-(k : ℤ))‖
        ≤ (2 * π)⁻¹ * (((1 - r ^ 2) / 2) * (2 * π)) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi.le)
    _ = (1 - r ^ 2) / 2 := by field_simp [h2pi.ne']

private lemma fourier_integral_split {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (2 * π : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * π,
          (f (circleMap 0 r θ) + circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ))) *
            (circleMap 0 1 θ) ^ (-(k : ℤ))) =
      (2 * π : ℂ)⁻¹ *
          (∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (-(k : ℤ))) +
        (2 * π : ℂ)⁻¹ *
          (∫ θ in (0 : ℝ)..2 * π,
            circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
              (circleMap 0 1 θ) ^ (-(k : ℤ))) := by
  have hf_cont : Continuous fun θ : ℝ ↦ f (circleMap 0 r θ) :=
    (hf.continuousOn.mono (closedBall_subset_ball hr1)).comp_continuous (continuous_circleMap 0 r)
      fun θ ↦ circleMap_mem_closedBall 0 hr0.le θ
  have hc_cont : Continuous fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-(k : ℤ)) :=
    (continuous_circleMap 0 1).zpow₀ _ fun θ ↦ Or.inl (circleMap_ne_center one_ne_zero)
  have hi1 : IntervalIntegrable
      (fun θ ↦ f (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (-(k : ℤ))) volume 0 (2 * π) :=
    (hf_cont.mul hc_cont).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable
      (fun θ ↦ circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
        (circleMap 0 1 θ) ^ (-(k : ℤ))) volume 0 (2 * π) :=
    (((continuous_circleMap 0 r).mul (Complex.continuous_conj.comp hf_cont)).mul
      hc_cont).intervalIntegrable 0 (2 * π)
  have hcongr : (∫ θ in (0 : ℝ)..2 * π,
      (f (circleMap 0 r θ) + circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ))) *
        (circleMap 0 1 θ) ^ (-(k : ℤ))) =
      ∫ θ in (0 : ℝ)..2 * π,
        (f (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (-(k : ℤ)) +
          circleMap 0 r θ * starRingEnd ℂ (f (circleMap 0 r θ)) *
            (circleMap 0 1 θ) ^ (-(k : ℤ))) :=
    intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, mul_add]

/-- **Affine formula for $\partial_s G(0, z)$**: for any holomorphic left inverse `G`
of `flatGeodesicZero` and any `z : 𝔻`,
`∂_s G(0, z) = ∂_s G(0, 0) - conj (∂_s G(0, 0)) * z`. -/
theorem partialS_flatGeodesicZero_eq {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) (z : 𝔻) :
    partialS G (flatGeodesicZero z) =
      partialS G (flatGeodesicZero 0) -
        starRingEnd ℂ (partialS G (flatGeodesicZero 0)) * (z : ℂ) := by
  have hhol : Disc.IsHolomorphic (fun w : 𝔻 ↦ partialS G (flatGeodesicZero w)) :=
    (hG.isHolomorphicToDisc.isHolomorphicOnDomain_partialS).comp_unitDisc
      (isHolomorphicDisc_iff.mp isHolomorphicDisc_flatGeodesicZero)
  rcases Disc.isHolomorphic_iff.mp hhol with ⟨f, hf, hfeq⟩
  have hr_lim_zero : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) / 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ (1 - r ^ 2) / 2 := by fun_prop
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hderiv0 : deriv f 0 = -starRingEnd ℂ (f 0) := by
    have hev : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        ‖f 0 + (r : ℂ) ^ 2 * starRingEnd ℂ (deriv f 0)‖ ≤ (1 - r ^ 2) / 2 := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have hsp := fourier_integral_split hf hr0 hr1 0
      rw [integral_circleMap_zpow_neg_eq hf hr0 hr1 0,
        integral_circleMap_conj_part_zero hf hr0 hr1] at hsp
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
        one_mul] at hsp
      have hbd := norm_fourier_sum_integral_le hG hfeq hr0 hr1 0
      rwa [hsp] at hbd
    have hlim : Tendsto (fun r : ℝ ↦ ‖f 0 + (r : ℂ) ^ 2 * starRingEnd ℂ (deriv f 0)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖f 0 + starRingEnd ℂ (deriv f 0)‖) := by
      have hcont : Continuous fun r : ℝ ↦ ‖f 0 + (r : ℂ) ^ 2 * starRingEnd ℂ (deriv f 0)‖ := by
        fun_prop
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have h0 : f 0 + starRingEnd ℂ (deriv f 0) = 0 :=
      norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hlim hr_lim_zero hev)
    have hconj := congrArg (starRingEnd ℂ) h0
    simp only [map_add, starRingEnd_self_apply, map_zero] at hconj
    exact eq_neg_of_add_eq_zero_right hconj
  have hiter_ge2 : ∀ m : ℕ, iteratedDeriv (m + 2) f 0 = 0 := fun m ↦ by
    have hev : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        ‖(r : ℂ) ^ (m + 2) * (iteratedDeriv (m + 2) f 0 / ((m + 2).factorial : ℂ))‖ ≤
          (1 - r ^ 2) / 2 := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have hsp := fourier_integral_split hf hr0 hr1 (m + 2)
      rw [integral_circleMap_zpow_neg_eq hf hr0 hr1 (m + 2),
        integral_circleMap_conj_part_ge_two hf hr0 hr1 m, add_zero] at hsp
      have hbd := norm_fourier_sum_integral_le hG hfeq hr0 hr1 (m + 2)
      rwa [hsp] at hbd
    have hlim : Tendsto
        (fun r : ℝ ↦ ‖(r : ℂ) ^ (m + 2) * (iteratedDeriv (m + 2) f 0 / ((m + 2).factorial : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖iteratedDeriv (m + 2) f 0 / ((m + 2).factorial : ℂ)‖) := by
      have hcont : Continuous fun r : ℝ ↦
          ‖(r : ℂ) ^ (m + 2) * (iteratedDeriv (m + 2) f 0 / ((m + 2).factorial : ℂ))‖ := by
        fun_prop
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have hdiv0 : iteratedDeriv (m + 2) f 0 / ((m + 2).factorial : ℂ) = 0 :=
      norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hlim hr_lim_zero hev)
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  let g : ℂ → ℂ := fun w ↦ f w - (f 0 - starRingEnd ℂ (f 0) * w)
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) :=
    (hf.analyticOnNhd isOpen_ball).sub (analyticOnNhd_const.sub (analyticOnNhd_const.mul
      analyticOnNhd_id))
  have hg0 : AnalyticAt ℂ g 0 := hg_an 0 (mem_ball_self zero_lt_one)
  have hg_iter : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n ↦ by
    have haff : Differentiable ℂ (fun w : ℂ ↦ f 0 - starRingEnd ℂ (f 0) * w) := by fun_prop
    have hf_cd : ContDiffAt ℂ n f 0 :=
      (hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt
    rw [iteratedDeriv_fun_sub hf_cd (haff.analyticAt 0).contDiffAt]
    rcases n with _ | _ | m
    · simp
    · simp [hderiv0]
    · have hconst_d : deriv (fun w : ℂ ↦ f 0 - starRingEnd ℂ (f 0) * w) =
          fun _ ↦ -starRingEnd ℂ (f 0) := funext fun _ ↦ by simp
      have haff_2 : iteratedDeriv (m + 2) (fun w : ℂ ↦ f 0 - starRingEnd ℂ (f 0) * w) 0 = 0 := by
        rw [iteratedDeriv_succ', hconst_d, iteratedDeriv_succ', deriv_const', iteratedDeriv_const]
        simp
      rw [hiter_ge2 m, haff_2, sub_zero]
  have hord : analyticOrderAt g 0 = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := n + 1) hg0).mpr
      (fun i _ ↦ hg_iter i)
    rw [← hn] at hle
    exact absurd (by exact_mod_cast hle : n + 1 ≤ n) (by omega)
  have hgz : g (z : ℂ) = 0 :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self zero_lt_one) (analyticOrderAt_eq_top.mp hord)
      (mem_ball_zero_iff.mpr z.norm_lt_one)
  have hf_at_z := hfeq z
  have hf_at_0 := hfeq 0
  rw [UnitDisc.coe_zero] at hf_at_0
  rw [sub_eq_zero] at hgz
  simpa [g, hf_at_z, hf_at_0] using hgz

/-- **Normalized flat-geodesic derivative classification**: for any holomorphic left inverse `G`
of `flatGeodesicZero`, there exists a unique constant `c : ℂ` with `‖c‖ ≤ 1 / 2` such that
`c = ∂_s G(0, 0)`, `∂_s G(0, z) = c - conj c * z`, and `∂_p G(0, z) = 1` for all `z : 𝔻`. -/
theorem existsUnique_norm_le_half_partialS_flatGeodesicZero {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse flatGeodesicZero G) :
    ∃! c : ℂ, ‖c‖ ≤ 1 / 2 ∧
      c = partialS G (flatGeodesicZero 0) ∧
      (∀ z : 𝔻, partialS G (flatGeodesicZero z) = c - starRingEnd ℂ c * (z : ℂ)) ∧
      (∀ z : 𝔻, partialP G (flatGeodesicZero z) = 1) := by
  refine ⟨partialS G (flatGeodesicZero 0), ⟨norm_partialS_flatGeodesicZero_zero_le hG, rfl,
    fun z ↦ partialS_flatGeodesicZero_eq hG z, fun z ↦ partialP_flatGeodesicZero_eq_one hG z⟩,
    ?_⟩
  rintro c' ⟨_, -, hS', _⟩
  have h0 := hS' 0
  simp only [UnitDisc.coe_zero, mul_zero, sub_zero] at h0
  exact h0.symm

end LemmaFlatMain

end Papers.arxiv_2610_34355

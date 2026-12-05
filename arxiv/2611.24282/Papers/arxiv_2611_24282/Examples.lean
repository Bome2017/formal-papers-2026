module

/- Source paper attribution (adapted work):
Author: Abhishek Pandey
Title: A complete classification of isometries of quasihyperbolic domains
Source: arXiv:2611.24282 (v1), https://arxiv.org/abs/2611.24282v1
Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
License: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Provided as-is without warranties (CC BY 4.0 Sec. 5); no author endorsement is implied.
-/

public import Papers.arxiv_2611_24282.Consequences

/-!
# Explicit Spiral-Sector Example of a Non-Möbius Quasihyperbolic Isometry

This module formalizes the explicit spiral-sector example (`ex:spiral`) from
`arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `Arxiv261124282.spiralExDomain`, `Arxiv261124282.spiralExMap`,
  `Arxiv261124282.spiralExSelfMap`: the logarithmic spiral sector
  $\Omega = D_{1,0,\pi} = \exp(\{s + i t : 0 < t - s < \pi\})$, the holomorphic map
  $f(z) = \exp(i L_{1,0,\pi}(z))$, and the anticonformal involutive self-isometry
  $g(z) = \overline{f(z)}$.
- `Arxiv261124282.isQuasihyperbolicIsometry_spiralExMap`, `Arxiv261124282.hasDerivAt_spiralExMap`,
  `Arxiv261124282.boundaryDist_spiralExMap`: conformal quasihyperbolic isometry onto
  $\Omega^*$ and explicit boundary-distance scaling (`eq:explicit-spiral-density`).
- `Arxiv261124282.schwarzian_spiralExMap`, `Arxiv261124282.schwarzian_spiralExMap_ne_zero`,
  `Arxiv261124282.not_isMobiusMapOn_spiralExMap`: nonzero Schwarzian derivative
  $S_f(z) = 1 / z^2$ (`eq:explicit-schwarzian`) and non-Möbius conclusion.
- `Arxiv261124282.isQuasihyperbolicIsometry_spiralExSelfMap`,
  `Arxiv261124282.spiralLog_spiralExSelfMap`, `Arxiv261124282.spiralExSelfMap_involutive`,
  `Arxiv261124282.not_isMobiusMapOn_spiralExSelfMap`, `Arxiv261124282.inradius_spiralExDomain`:
  involutive anticonformal self-isometry failing Möbius rigidity (`eq:spiral-involution`), and
  infinite inradius of $\Omega$ and $\Omega^*$.

## Main declarations

- `Arxiv261124282.spiralExDomain`, `Arxiv261124282.spiralExMap`,
  `Arxiv261124282.spiralExSelfMap`, `Arxiv261124282.spiralParam_one`
- `Arxiv261124282.isQuasihyperbolicIsometry_spiralExMap`, `Arxiv261124282.hasDerivAt_spiralExMap`,
  `Arxiv261124282.boundaryDist_spiralExMap`
- `Arxiv261124282.schwarzian_spiralExMap`, `Arxiv261124282.schwarzian_spiralExMap_ne_zero`,
  `Arxiv261124282.not_isMobiusMapOn_spiralExMap`
- `Arxiv261124282.isQuasihyperbolicIsometry_spiralExSelfMap`,
  `Arxiv261124282.spiralLog_spiralExSelfMap`, `Arxiv261124282.spiralExSelfMap_involutive`,
  `Arxiv261124282.not_isMobiusMapOn_spiralExSelfMap`, `Arxiv261124282.inradius_spiralExDomain`

## Source correspondence

Read against `arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `\label{ex:spiral}`, `\label{eq:spiral-involution}`:
  `Arxiv261124282.spiralExDomain`, `Arxiv261124282.spiralExMap`,
  `Arxiv261124282.spiralExSelfMap`, `Arxiv261124282.hasDerivAt_spiralExMap`,
  `Arxiv261124282.boundaryDist_spiralExMap`, `Arxiv261124282.isQuasihyperbolicIsometry_spiralExMap`,
  `Arxiv261124282.schwarzian_spiralExMap`, `Arxiv261124282.not_isMobiusMapOn_spiralExMap`,
  `Arxiv261124282.isQuasihyperbolicIsometry_spiralExSelfMap`,
  `Arxiv261124282.spiralLog_spiralExSelfMap`, `Arxiv261124282.spiralExSelfMap_involutive`,
  `Arxiv261124282.not_isMobiusMapOn_spiralExSelfMap`, `Arxiv261124282.inradius_spiralExDomain`.

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open Complex Metric Set

/-! ### Explicit spiral-sector example (`ex:spiral`) -/

section SpiralExample

/-- The spiral-sector domain $\Omega = \exp(\{s + i t : 0 < t - s < \pi\})$ of `ex:spiral`
(`eq:spiral-example`). -/
noncomputable def spiralExDomain : Set ℂ :=
  spiralDomain 1 0 Real.pi

/-- Definitional unfolding of `spiralExDomain`. -/
lemma spiralExDomain_def : spiralExDomain = spiralDomain 1 0 Real.pi :=
  rfl

/-- The explicit non-Möbius quasihyperbolic isometry $f(z) = \exp(i L(z))$ on `spiralExDomain`
(`eq:spiral-example`). -/
noncomputable def spiralExMap : ℂ → ℂ :=
  spiralPower 1 0 Real.pi

/-- Definitional unfolding of `spiralExMap`. -/
lemma spiralExMap_def : spiralExMap = spiralPower 1 0 Real.pi :=
  rfl

/-- The anticonformal involutive self-isometry $g(z) = \overline{f(z)}$ of `spiralExDomain`
(`eq:spiral-involution`). -/
noncomputable def spiralExSelfMap : ℂ → ℂ :=
  fun z ↦ star (spiralExMap z)

/-- Definitional unfolding of `spiralExSelfMap`. -/
lemma spiralExSelfMap_def : spiralExSelfMap = fun z ↦ star (spiralExMap z) :=
  rfl

/-- For $\sigma = 1$, the spiral exponent satisfies $\lambda_1 = i$. -/
@[simp]
theorem spiralParam_one : spiralParam 1 = Complex.I := by
  rw [spiralParam_def]
  have hden : (1 + Complex.I * (1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff hden]
  simp only [Complex.ofReal_one, mul_one]
  rw [show Complex.I * (1 + Complex.I) = Complex.I + Complex.I ^ 2 by ring, Complex.I_sq]
  ring

/-- `spiralExMap` is a surjective quasihyperbolic isometry from `spiralExDomain` onto its
conjugate reflection `domainConj spiralExDomain` (`ex:spiral`). -/
theorem isQuasihyperbolicIsometry_spiralExMap :
    IsQuasihyperbolicIsometry spiralExDomain (domainConj spiralExDomain) spiralExMap := by
  have hbase := isQuasihyperbolicIsometry_spiralPower one_ne_zero 0 0 Real.pi_pos
    (by linarith [Real.pi_pos]) (σ := 1) (θ := 0)
  have hdom : (0 + ·) '' spiralDomain 1 0 Real.pi = spiralExDomain := by
    simp [spiralExDomain]
  have himg : (fun w ↦ 1 * w + 0) '' domainConj (spiralDomain 1 0 Real.pi) =
      domainConj spiralExDomain := by
    simp [spiralExDomain]
  rw [hdom, himg] at hbase
  exact hbase.congr fun z _ ↦ by simp [spiralExMap]

/-- The Schwarzian derivative of `spiralExMap` on `spiralExDomain` is $S_f(z) = 1 / z^2$
(`eq:explicit-schwarzian`). -/
theorem schwarzian_spiralExMap {z : ℂ} (hz : z ∈ spiralExDomain) :
    TauCeti.schwarzian spiralExMap z = 1 / z ^ 2 := by
  have h := schwarzian_spiralPower one_ne_zero 0 0 Real.pi_pos
    (by linarith [Real.pi_pos]) (σ := 1) (θ := 0) (z := z) (by simpa [spiralExDomain] using hz)
  have heq : (fun w ↦ 0 + 1 * spiralPower 1 0 Real.pi (w - 0)) = spiralExMap := by
    ext w; simp [spiralExMap]
  rw [heq, spiralParam_one, sub_zero] at h
  rw [h, Complex.I_sq]
  ring

/-- On `spiralExDomain`, `TauCeti.schwarzian spiralExMap z ≠ 0` (`eq:explicit-schwarzian`). -/
theorem schwarzian_spiralExMap_ne_zero {z : ℂ} (hz : z ∈ spiralExDomain) :
    TauCeti.schwarzian spiralExMap z ≠ 0 := by
  rw [schwarzian_spiralExMap hz]
  have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain 1 0 Real.pi (h0 ▸ hz)
  exact div_ne_zero one_ne_zero (pow_ne_zero 2 hz0)

/-- `spiralExMap` is not the restriction of any Möbius or anti-Möbius map on `spiralExDomain`
(`ex:spiral`). -/
theorem not_isMobiusMapOn_spiralExMap : ¬ IsMobiusMapOn spiralExMap spiralExDomain := by
  have h := not_isMobiusMapOn_spiralPower one_ne_zero 0 0 one_ne_zero Real.pi_pos
    (by linarith [Real.pi_pos]) (σ := 1) (θ := 0)
  have hdom : (0 + ·) '' spiralDomain 1 0 Real.pi = spiralExDomain := by
    simp [spiralExDomain]
  have heq : (fun w ↦ 0 + 1 * spiralPower 1 0 Real.pi (w - 0)) = spiralExMap := by
    ext w; simp [spiralExMap]
  rwa [hdom, heq] at h

/-- `spiralExSelfMap` is a surjective quasihyperbolic self-isometry of `spiralExDomain`
(`ex:spiral`). -/
theorem isQuasihyperbolicIsometry_spiralExSelfMap :
    IsQuasihyperbolicIsometry spiralExDomain spiralExDomain spiralExSelfMap := by
  have himg : domainConj (domainConj spiralExDomain) = spiralExDomain := by
    ext z; simp
  nth_rw 2 [← himg]
  exact isQuasihyperbolicIsometry_spiralExMap.comp_star

/-- Logarithm formula (`eq:spiral-involution`): for $z \in \Omega$,
$L(g(z)) = -i \overline{L(z)}$. -/
theorem spiralLog_spiralExSelfMap {z : ℂ} (hz : z ∈ spiralExDomain) :
    spiralLog 1 0 Real.pi (spiralExSelfMap z) = -Complex.I * star (spiralLog 1 0 Real.pi z) := by
  have hmem_strip : -Complex.I * star (spiralLog 1 0 Real.pi z) ∈ spiralStrip 1 0 Real.pi := by
    have hL := spiralLog_mem_spiralStrip hz
    simp only [mem_spiralStrip, one_mul, zero_add] at hL ⊢
    have hre : (-Complex.I * star (spiralLog 1 0 Real.pi z)).re =
        -(spiralLog 1 0 Real.pi z).im := by simp [Complex.mul_re]
    have him : (-Complex.I * star (spiralLog 1 0 Real.pi z)).im =
        -(spiralLog 1 0 Real.pi z).re := by simp [Complex.mul_im]
    rw [hre, him]
    exact ⟨by linarith [hL.1], by linarith [hL.2]⟩
  have hexp : spiralExSelfMap z = Complex.exp (-Complex.I * star (spiralLog 1 0 Real.pi z)) := by
    simp only [spiralExSelfMap, spiralExMap, spiralPower_def, spiralParam_one, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_I]
  rw [hexp]
  exact spiralLog_exp Real.pi_pos (by linarith [Real.pi_pos]) hmem_strip

/-- `spiralExSelfMap` is an involution on `spiralExDomain` (`eq:spiral-involution`):
$g(g(z)) = z$ for all $z \in \Omega$. -/
theorem spiralExSelfMap_involutive {z : ℂ} (hz : z ∈ spiralExDomain) :
    spiralExSelfMap (spiralExSelfMap z) = z := by
  have h1 : spiralExMap (spiralExSelfMap z) = star z := by
    simp only [spiralExMap, spiralPower_def, spiralParam_one, spiralLog_spiralExSelfMap hz]
    have hmul : Complex.I * (-Complex.I * star (spiralLog 1 0 Real.pi z)) =
        star (spiralLog 1 0 Real.pi z) := by
      calc Complex.I * (-Complex.I * star (spiralLog 1 0 Real.pi z))
          = -(Complex.I * Complex.I) * star (spiralLog 1 0 Real.pi z) := by ring
        _ = star (spiralLog 1 0 Real.pi z) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    rw [hmul, Complex.star_def, Complex.exp_conj, ← Complex.star_def, exp_spiralLog hz]
  change star (spiralExMap (spiralExSelfMap z)) = z
  rw [h1, star_star]

/-- `spiralExSelfMap` is not the restriction of any Möbius or anti-Möbius map on `spiralExDomain`
(`ex:spiral`). -/
theorem not_isMobiusMapOn_spiralExSelfMap : ¬ IsMobiusMapOn spiralExSelfMap spiralExDomain := by
  intro hmob
  have hcomp : star ∘ spiralExSelfMap = spiralExMap := by
    ext z; simp [spiralExSelfMap]
  have hmob' := isMobiusMapOn_comp_star_iff.mpr hmob
  rw [hcomp] at hmob'
  exact not_isMobiusMapOn_spiralExMap hmob'

/-- Derivative formula (`eq:explicit-spiral-density`): for $z \in \Omega$,
$f'(z) = i f(z) / z$. -/
theorem hasDerivAt_spiralExMap {z : ℂ} (hz : z ∈ spiralExDomain) :
    HasDerivAt spiralExMap (Complex.I * spiralExMap z / z) z := by
  simpa [spiralExMap, spiralParam_one] using
    hasDerivAt_spiralPower Real.pi_pos (by linarith [Real.pi_pos]) hz

/-- Boundary-distance scaling (`eq:explicit-spiral-density`): for $z \in \Omega$,
$\delta_{\Omega^*}(f(z)) = |f'(z)| \, \delta_\Omega(z)$. -/
theorem boundaryDist_spiralExMap {z : ℂ} (hz : z ∈ spiralExDomain) :
    Metric.boundaryDist (domainConj spiralExDomain) (spiralExMap z) =
      ‖deriv spiralExMap z‖ * Metric.boundaryDist spiralExDomain z := by
  simpa [spiralExDomain, spiralExMap] using
    boundaryDist_spiralPower Real.pi_pos (by linarith [Real.pi_pos]) hz

/-- Both `spiralExDomain` and its reflection `domainConj spiralExDomain` have infinite inradius
(`ex:spiral`). -/
theorem inradius_spiralExDomain :
    Metric.inradius spiralExDomain = ⊤ ∧ Metric.inradius (domainConj spiralExDomain) = ⊤ := by
  have h1 : Metric.inradius spiralExDomain = ⊤ := inradius_spiralDomain Real.pi_pos
  have h2 : Metric.inradius (domainConj spiralExDomain) = ⊤ := by
    have himg : domainConj spiralExDomain = Complex.conjLIE '' spiralExDomain := rfl
    rw [himg, Metric.inradius_linearIsometry, h1]
  exact ⟨h1, h2⟩

end SpiralExample

end

end Arxiv261124282

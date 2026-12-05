module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Hazel Diken, "A generalisation
   of g-rectifying and g-normal curves in Lorentzian n-space", arXiv:2603.28779,
   https://arxiv.org/abs/2603.28779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28779.SpacelikeRectifying
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh

import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic-Space Characterization of Spacelike $g$-Rectifying Curves

This module formalizes Section 3, Theorem 2 (equations `(3.14)`–`(3.23)`) of Almaz and Diken
(*A Generalization of $g$-rectifying curves and $g$-normal curves in Lorentzian $n$-Space*,
`arXiv:2603.28779`), proved under standard Lean axioms.

For a unit-speed spacelike $g$-rectifying curve $\xi : I \to L^{r+2}$ whose $g$-position vector
field $\xi_g$ is future-pointing timelike (equivalently, the constant normal-component square
norm is $-c^2 < 0$ and $|G(s)| < c$, so $\langle \xi_g(s), \xi_g(s) \rangle = G(s)^2 - c^2 < 0$),
the normalized curve $\zeta_0(s) = (c^2 - G(s)^2)^{-1/2}\,\xi_g(s)$ lies on the hyperbolic space
$H^{r+1}(-1)$ (`TauCeti.hyperboloid`) and satisfies the repaired hyperbolic parametrization
$$
  \xi_g(s) = \frac{c}{\cosh(t(s) + \alpha_0)}\,\zeta_0(s), \qquad
  t(s) = \mathrm{artanh}\!\left(\frac{G(s)}{c}\right) - \alpha_0, \qquad
  t'(s) = \frac{c\,g(s)}{c^2 - G(s)^2},
$$
with $\langle \zeta_0'(s), \zeta_0'(s) \rangle = (t'(s))^2$. Conversely, any curve of this form
on `TauCeti.hyperboloid` gives a spacelike $g$-rectifying curve, and if $\zeta$ is differentiable
it is automatically unit-speed in $H^{r+1}(-1)$.

## Main declarations

* `Papers.arxiv_2603_28779.hyperboloid_hasDerivAt_ortho`
* `Papers.arxiv_2603_28779.theorem2_spacelike_gRectifying_hyperboloid`
* `Papers.arxiv_2603_28779.theorem2_hyperboloid_reparam_unitSpeed`
* `Papers.arxiv_2603_28779.theorem2_hyperboloid_converse`
* `Papers.arxiv_2603_28779.theorem2_hyperboloid_converse_unitSpeed`

## Source correspondence

* Section 3, `(3.15)` differentiated: `hyperboloid_hasDerivAt_ortho`.
* Section 3, Theorem 2 & `(3.14)`–`(3.23)` (repaired hyperbolic parametrization):
  `theorem2_spacelike_gRectifying_hyperboloid`, `theorem2_hyperboloid_reparam_unitSpeed`,
  `theorem2_hyperboloid_converse`, `theorem2_hyperboloid_converse_unitSpeed`.
-/

public section

open Set

namespace Papers.arxiv_2603_28779

section Theorem2

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- Differentiating equation `(3.15)`: any differentiable curve $\zeta$ lying in the unit
hyperbolic space $H^{r+1}(-1)$ (`TauCeti.hyperboloid`) satisfies
$\langle \zeta'(u_0), \zeta(u_0) \rangle = 0$. -/
theorem hyperboloid_hasDerivAt_ortho
    {ζ : ℝ → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (r + 1)))}
    {ζ' : LorentzSpace (r + 1)} {u₀ : ℝ}
    (hζ : HasDerivAt (fun u ↦ (ζ u : LorentzSpace (r + 1))) ζ' u₀) :
    TauCeti.lorentzForm ζ' (ζ u₀ : LorentzSpace (r + 1)) = 0 := by
  have hd1 := hasDerivAt_lorentzSqNorm hζ
  have hconst : (fun u ↦ TauCeti.lorentzForm (ζ u : LorentzSpace (r + 1))
      (ζ u : LorentzSpace (r + 1))) = fun _ ↦ (-1 : ℝ) :=
    funext fun u ↦ TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (ζ u)
  have hd2 : HasDerivAt (fun u ↦ TauCeti.lorentzForm (ζ u : LorentzSpace (r + 1))
      (ζ u : LorentzSpace (r + 1))) 0 u₀ := by
    rw [hconst]
    exact hasDerivAt_const u₀ (-1 : ℝ)
  have heq : 2 * TauCeti.lorentzForm ζ' (ζ u₀ : LorentzSpace (r + 1)) = 0 := hd1.unique hd2
  linarith

/-- **Theorem 2 (Forward direction, Almaz–Diken `arXiv:2603.28779`, Section 3)**:
Let $\xi : I \to L^{r+2}$ be a unit-speed spacelike $g$-rectifying curve on an open convex
interval $I$ with $s_0 \in I$, primitive $G$ of $g$ normalized by
$G(s_0) = \langle \xi_g(s_0), T_\xi(s_0) \rangle$, timelike normal-component square norm
$\langle \xi_g^{rN}(s_0), \xi_g^{rN}(s_0) \rangle = -c^2$ ($c > 0$), $|G(s)| < c$, and
future-pointing time coordinate $(\xi_g(s))_0 > 0$.
Then by Theorem 1, $\langle \xi_g(s), \xi_g(s) \rangle = G(s)^2 - c^2 < 0$, the normalized curve
$\zeta_0(s) = (c^2 - G(s)^2)^{-1/2}\,\xi_g(s)$ lies on $H^{r+1}(-1)$ (`TauCeti.hyperboloid`),
and with $t(s) = \mathrm{artanh}(G(s)/c) - \alpha_0$ ($\alpha_0 = \mathrm{artanh}(G(s_0)/c)$):
1. $t'(s) = \frac{c\,g(s)}{c^2 - G(s)^2}$,
2. $\zeta_0$ is differentiable at $s$ with $\langle \zeta_0'(s), \zeta_0(s) \rangle = 0$ and
   $\langle \zeta_0'(s), \zeta_0'(s) \rangle = (t'(s))^2$,
3. $\xi_g(s) = \frac{c}{\cosh(t(s) + \alpha_0)}\,\zeta_0(s)$ (`(3.16)`–`(3.23)` repaired). -/
theorem theorem2_spacelike_gRectifying_hyperboloid (F : SpacelikeFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {c : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hG₀ : G s₀ = TauCeti.lorentzForm (ξg s₀) (F.T s₀))
    (hc : 0 < c)
    (hnorm0 :
      TauCeti.lorentzForm (spacelikeNormalPart F ξg s₀) (spacelikeNormalPart F ξg s₀) = -(c ^ 2))
    (hbound : ∀ s ∈ I, |G s| < c)
    (htime : ∀ s ∈ I, 0 < (ξg s).1) :
    let α₀ : ℝ := Real.artanh (G s₀ / c)
    let t : ℝ → ℝ := fun s ↦ Real.artanh (G s / c) - α₀
    let ζ₀ : ℝ → LorentzSpace (r + 1) :=
      fun s ↦ (1 / Real.sqrt (c ^ 2 - G s ^ 2)) • ξg s
    ∀ s ∈ I,
      ζ₀ s ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (r + 1))) ∧
      HasDerivAt t (c * g s / (c ^ 2 - G s ^ 2)) s ∧
      (∃ ζ' : LorentzSpace (r + 1),
        HasDerivAt ζ₀ ζ' s ∧
        TauCeti.lorentzForm ζ' (ζ₀ s) = 0 ∧
        TauCeti.lorentzForm ζ' ζ' = (c * g s / (c ^ 2 - G s ^ 2)) ^ 2) ∧
      ξg s = (c / Real.cosh (t s + α₀)) • ζ₀ s := by
  obtain ⟨C, hC⟩ := theorem1_spacelike_gRectifying F hI_open hI_conv hg hrect hG hs₀ hG₀
  have hC_eq : C = -(c ^ 2) := ((hC s₀ hs₀).2.2.1).symm.trans hnorm0
  have hsq : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) = G s ^ 2 - c ^ 2 := by
    intro s hs
    have h1 := (hC s hs).1
    rw [hC_eq] at h1
    linarith
  have htang : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = G s :=
    fun s hs ↦ (hC s hs).2.1
  intro α₀ t ζ₀ s hs
  have hGc : G s / c ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ hc, div_lt_iff₀ hc]
    have hab := abs_lt.mp (hbound s hs)
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hpos : 0 < c ^ 2 - G s ^ 2 := by
    have hab := abs_lt.mp (hbound s hs)
    nlinarith [hab.1, hab.2]
  have hl_pos : 0 < Real.sqrt (c ^ 2 - G s ^ 2) := Real.sqrt_pos.mpr hpos
  have hl_ne : Real.sqrt (c ^ 2 - G s ^ 2) ≠ 0 := hl_pos.ne'
  have hl_sq : Real.sqrt (c ^ 2 - G s ^ 2) ^ 2 = c ^ 2 - G s ^ 2 := Real.sq_sqrt hpos.le
  have hmem_hyp : ζ₀ s ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (r + 1))) := by
    rw [TauCeti.mem_hyperboloid]
    refine ⟨?_, ?_⟩
    · dsimp only [ζ₀, Prod.smul_fst, smul_eq_mul]
      exact mul_pos (one_div_pos.mpr hl_pos) (htime s hs)
    · have hself : TauCeti.lorentzForm (ζ₀ s) (ζ₀ s) = -1 := by
        dsimp only [ζ₀]
        simp only [map_smul, smul_apply, smul_eq_mul, hsq s hs]
        field_simp [hl_ne]
        linarith [hl_sq]
      have hmink := TauCeti.lorentzForm_self (ζ₀ s)
      linarith
  have ht_deriv : HasDerivAt t (c * g s / (c ^ 2 - G s ^ 2)) s := by
    have hdiv : HasDerivAt (fun u ↦ G u / c) (g s / c) s := (hG s hs).div_const c
    have hart : HasDerivAt (fun u ↦ Real.artanh (G u / c) - α₀)
        ((1 - (G s / c) ^ 2)⁻¹ * (g s / c)) s :=
      (hdiv.artanh hGc).sub_const α₀
    refine hart.congr_deriv ?_
    have hc_ne : c ≠ 0 := hc.ne'
    have hden_ne : c ^ 2 - G s ^ 2 ≠ 0 := hpos.ne'
    field_simp [hc_ne, hden_ne]
  have hl_deriv : HasDerivAt (fun u ↦ Real.sqrt (c ^ 2 - G u ^ 2))
      ((-2 * G s * g s) / (2 * Real.sqrt (c ^ 2 - G s ^ 2))) s := by
    have hinner : HasDerivAt (fun u ↦ c ^ 2 - G u ^ 2) (-2 * G s * g s) s := by
      have hp := ((hG s hs).pow 2).const_sub (c ^ 2)
      refine hp.congr_deriv ?_
      ring
    exact hinner.sqrt hpos.ne'
  have hinv_deriv : HasDerivAt (fun u ↦ (Real.sqrt (c ^ 2 - G u ^ 2))⁻¹)
      (G s * g s / (Real.sqrt (c ^ 2 - G s ^ 2) * (c ^ 2 - G s ^ 2))) s := by
    have hinv := hl_deriv.inv hl_ne
    refine hinv.congr_deriv ?_
    have hden_ne : c ^ 2 - G s ^ 2 ≠ 0 := hpos.ne'
    calc -((-2 * G s * g s) / (2 * Real.sqrt (c ^ 2 - G s ^ 2))) /
            Real.sqrt (c ^ 2 - G s ^ 2) ^ 2
        = (G s * g s) / (Real.sqrt (c ^ 2 - G s ^ 2) *
            Real.sqrt (c ^ 2 - G s ^ 2) ^ 2) := by field_simp [hl_ne]
      _ = G s * g s / (Real.sqrt (c ^ 2 - G s ^ 2) * (c ^ 2 - G s ^ 2)) := by rw [hl_sq]
  have hζ_deriv : ∃ ζ' : LorentzSpace (r + 1),
      HasDerivAt ζ₀ ζ' s ∧
      TauCeti.lorentzForm ζ' (ζ₀ s) = 0 ∧
      TauCeti.lorentzForm ζ' ζ' = (c * g s / (c ^ 2 - G s ^ 2)) ^ 2 := by
    have hζ_eq : ζ₀ = fun u ↦ (Real.sqrt (c ^ 2 - G u ^ 2))⁻¹ • ξg u := by
      ext u <;> simp only [ζ₀, one_div]
    rw [hζ_eq]
    have hd := hinv_deriv.smul (gPositionField_hasDerivAt_T F hg hs)
    refine ⟨_, hd, ?_, ?_⟩
    · set L := Real.sqrt (c ^ 2 - G s ^ 2)
      have hden_ne : c ^ 2 - G s ^ 2 ≠ 0 := hpos.ne'
      have hL2 : L ^ 2 = c ^ 2 - G s ^ 2 := hl_sq
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        TauCeti.lorentzForm_comm (F.T s) (ξg s), hsq s hs, htang s hs]
      field_simp [hl_ne, hden_ne]
      nlinarith [hL2]
    · set L := Real.sqrt (c ^ 2 - G s ^ 2)
      have hden_ne : c ^ 2 - G s ^ 2 ≠ 0 := hpos.ne'
      have hL2 : L ^ 2 = c ^ 2 - G s ^ 2 := hl_sq
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        TauCeti.lorentzForm_comm (F.T s) (ξg s), hsq s hs, htang s hs, (F.unit_speed s hs).2]
      field_simp [hl_ne, hden_ne]
      rw [hL2]
      ring
  have hcosh_eq : Real.cosh (t s + α₀) = c / Real.sqrt (c ^ 2 - G s ^ 2) := by
    have hsub : t s + α₀ = Real.artanh (G s / c) := by
      dsimp only [t]
      exact sub_add_cancel _ _
    rw [hsub, Real.cosh_artanh hGc]
    have hc_ne : c ≠ 0 := hc.ne'
    have hsqrt_div : Real.sqrt (1 - (G s / c) ^ 2) = Real.sqrt (c ^ 2 - G s ^ 2) / c := by
      have h1 : 1 - (G s / c) ^ 2 = (c ^ 2 - G s ^ 2) / c ^ 2 := by field_simp [hc_ne]
      rw [h1, Real.sqrt_div hpos.le, Real.sqrt_sq hc.le]
    rw [hsqrt_div, one_div_div]
  have hrepr : ξg s = (c / Real.cosh (t s + α₀)) • ζ₀ s := by
    rw [hcosh_eq]
    dsimp only [ζ₀]
    rw [smul_smul]
    have hc_ne : c ≠ 0 := hc.ne'
    have hfac :
        (c / (c / Real.sqrt (c ^ 2 - G s ^ 2))) * (1 / Real.sqrt (c ^ 2 - G s ^ 2)) = 1 := by
      field_simp [hc_ne, hl_ne]
    rw [hfac, one_smul]
  exact ⟨hmem_hyp, ht_deriv, hζ_deriv, hrepr⟩

/-- Unit-speed property of the reparametrized hyperboloid curve in Theorem 2: if
$\zeta : \mathbb{R} \to H^{r+1}(-1)$ satisfies $\zeta(t(u)) = \zeta_0(u)$ on an open interval $I$
where $t'(s) = \frac{c\,g(s)}{c^2 - G(s)^2}$ with $g(s) \neq 0$ and $\zeta$ has derivative
$\zeta'$ at $t(s)$, then $\langle \zeta', \zeta' \rangle = 1$. -/
theorem theorem2_hyperboloid_reparam_unitSpeed (F : SpacelikeFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    {ζ : ℝ → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (r + 1)))}
    {ζ' : LorentzSpace (r + 1)} {c : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I)
    (hG₀ : G s₀ = TauCeti.lorentzForm (ξg s₀) (F.T s₀))
    (hc : 0 < c)
    (hnorm0 :
      TauCeti.lorentzForm (spacelikeNormalPart F ξg s₀) (spacelikeNormalPart F ξg s₀) = -(c ^ 2))
    (hbound : ∀ u ∈ I, |G u| < c)
    (htime : ∀ u ∈ I, 0 < (ξg u).1)
    (hgs : g s ≠ 0)
    (hreparam : ∀ u ∈ I,
      (ζ (Real.artanh (G u / c) - Real.artanh (G s₀ / c)) : LorentzSpace (r + 1)) =
        (1 / Real.sqrt (c ^ 2 - G u ^ 2)) • ξg u)
    (hζ_deriv : HasDerivAt (fun v ↦ (ζ v : LorentzSpace (r + 1))) ζ'
      (Real.artanh (G s / c) - Real.artanh (G s₀ / c))) :
    TauCeti.lorentzForm ζ' ζ' = 1 := by
  have hthm := theorem2_spacelike_gRectifying_hyperboloid F hI_open hI_conv hg hrect hG hs₀ hG₀
    hc hnorm0 hbound htime s hs
  obtain ⟨_, ht_deriv, ⟨ζ₀', hζ₀_deriv, _, hζ₀_sq⟩, _⟩ := hthm
  have hcomp := hζ_deriv.scomp s ht_deriv
  have hcomp_eq : HasDerivAt (fun u ↦ (1 / Real.sqrt (c ^ 2 - G u ^ 2)) • ξg u)
      ((c * g s / (c ^ 2 - G s ^ 2)) • ζ') s :=
    hcomp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun u hu ↦ (hreparam u hu).symm)
  have hvel : ζ₀' = (c * g s / (c ^ 2 - G s ^ 2)) • ζ' := hζ₀_deriv.unique hcomp_eq
  rw [hvel] at hζ₀_sq
  simp only [map_smul, smul_apply, smul_eq_mul] at hζ₀_sq
  have hpos : 0 < c ^ 2 - G s ^ 2 := by
    have hab := abs_lt.mp (hbound s hs)
    nlinarith [hab.1, hab.2]
  have ht'_ne : c * g s / (c ^ 2 - G s ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero hc.ne' hgs) hpos.ne'
  have hsq_ne : (c * g s / (c ^ 2 - G s ^ 2)) ^ 2 ≠ 0 := pow_ne_zero 2 ht'_ne
  have hmul : (c * g s / (c ^ 2 - G s ^ 2)) ^ 2 * TauCeti.lorentzForm ζ' ζ' =
      (c * g s / (c ^ 2 - G s ^ 2)) ^ 2 * 1 := by
    linarith
  exact mul_left_cancel₀ hsq_ne hmul

/-- **Theorem 2 (Converse direction, Almaz–Diken `arXiv:2603.28779`, Section 3)**:
Conversely, if $\zeta : \mathbb{R} \to H^{r+1}(-1)$ (`TauCeti.hyperboloid`), $c > 0$,
$\alpha_0 \in \mathbb{R}$, $t : \mathbb{R} \to \mathbb{R}$ satisfies
$t'(s) = \frac{c\,g(s)}{c^2 - (c \tanh(t(s) + \alpha_0))^2}$ with $g(s) \neq 0$, and
$\xi_g(s) = \frac{c}{\cosh(t(s) + \alpha_0)}\,\zeta(t(s))$ is a $g$-position vector field
of $\xi$ on an open interval $I$, then $\xi$ is a spacelike $g$-rectifying curve. -/
theorem theorem2_hyperboloid_converse (F : SpacelikeFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    {ζ : ℝ → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (r + 1)))}
    {t : ℝ → ℝ} {c α₀ : ℝ}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hg_ne : ∀ s ∈ I, g s ≠ 0)
    (hc : 0 < c)
    (ht : ∀ s ∈ I,
      HasDerivAt t (c * g s / (c ^ 2 - (c * Real.tanh (t s + α₀)) ^ 2)) s)
    (hrepr : ∀ s ∈ I,
      ξg s = (c / Real.cosh (t s + α₀)) • (ζ (t s) : LorentzSpace (r + 1))) :
    IsSpacelikeGRectifying F ξg := by
  let G : ℝ → ℝ := fun s ↦ c * Real.tanh (t s + α₀)
  have hG_deriv : ∀ s ∈ I, HasDerivAt G (g s) s := by
    intro s hs
    have hch_ne : Real.cosh (t s + α₀) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : HasDerivAt (fun u ↦ t u + α₀)
        (c * g s / (c ^ 2 - (c * Real.tanh (t s + α₀)) ^ 2)) s := (ht s hs).add_const α₀
    have htanh := (Real.hasDerivAt_tanh (t s + α₀)).comp s h1
    have hmul : HasDerivAt G
        (c * (1 / Real.cosh (t s + α₀) ^ 2 *
          (c * g s / (c ^ 2 - (c * Real.tanh (t s + α₀)) ^ 2)))) s :=
      htanh.const_mul c
    refine hmul.congr_deriv ?_
    have hG_id : c ^ 2 - (c * Real.tanh (t s + α₀)) ^ 2 = c ^ 2 / Real.cosh (t s + α₀) ^ 2 := by
      have hG_eq : c ^ 2 - (c * Real.tanh (t s + α₀)) ^ 2 =
          c ^ 2 * (1 - Real.tanh (t s + α₀) ^ 2) := by ring
      rw [hG_eq, Real.one_sub_tanh_sq]
      ring
    rw [hG_id]
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp [hc_ne, hch_ne]
  have hsq : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) = G s ^ 2 - c ^ 2 := by
    intro s hs
    rw [hrepr s hs]
    have hlor : TauCeti.lorentzForm (ζ (t s) : LorentzSpace (r + 1))
        (ζ (t s) : LorentzSpace (r + 1)) = -1 :=
      TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (ζ (t s))
    simp only [map_smul, smul_apply, smul_eq_mul, hlor]
    have hch_ne : Real.cosh (t s + α₀) ≠ 0 := (Real.cosh_pos _).ne'
    have hth : Real.tanh (t s + α₀) = Real.sinh (t s + α₀) / Real.cosh (t s + α₀) :=
      Real.tanh_eq_sinh_div_cosh _
    have hch2 : Real.cosh (t s + α₀) ^ 2 - Real.sinh (t s + α₀) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    dsimp only [G]
    rw [hth]
    field_simp [hch_ne]
    nlinarith [hch2]
  exact theorem1_converse_of_sqNorm F hI_open hg hg_ne hG_deriv hsq

/-- **Theorem 2 (Converse unit-speed derivation)**: under the hypotheses of
`theorem2_hyperboloid_converse`, if $\zeta : \mathbb{R} \to H^{r+1}(-1)$ has derivative $\zeta'$
at $t(s)$ for $s \in I$, then $\zeta$ is automatically unit-speed at $t(s)$, i.e.,
$\langle \zeta', \zeta' \rangle = 1$. -/
theorem theorem2_hyperboloid_converse_unitSpeed (F : SpacelikeFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    {ζ : ℝ → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (r + 1)))}
    {t : ℝ → ℝ} {c α₀ : ℝ} {s : ℝ} {ζ' : LorentzSpace (r + 1)}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hgs : g s ≠ 0) (hs : s ∈ I)
    (hc : 0 < c)
    (ht : HasDerivAt t (c * g s / (c ^ 2 - (c * Real.tanh (t s + α₀)) ^ 2)) s)
    (hζ : HasDerivAt (fun v ↦ (ζ v : LorentzSpace (r + 1))) ζ' (t s))
    (hrepr : ∀ u ∈ I,
      ξg u = (c / Real.cosh (t u + α₀)) • (ζ (t u) : LorentzSpace (r + 1))) :
    TauCeti.lorentzForm ζ' ζ' = 1 := by
  set θ := t s + α₀
  have hch_ne : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have ht'_simp : c * g s / (c ^ 2 - (c * Real.tanh θ) ^ 2) = g s * Real.cosh θ ^ 2 / c := by
    have hG_id : c ^ 2 - (c * Real.tanh θ) ^ 2 = c ^ 2 / Real.cosh θ ^ 2 := by
      have hG_eq : c ^ 2 - (c * Real.tanh θ) ^ 2 = c ^ 2 * (1 - Real.tanh θ ^ 2) := by ring
      rw [hG_eq, Real.one_sub_tanh_sq]
      ring
    rw [hG_id]
    field_simp [hc_ne, hch_ne]
  have ht' : HasDerivAt t (g s * Real.cosh θ ^ 2 / c) s := ht.congr_deriv ht'_simp
  have hscal : HasDerivAt (fun u ↦ c / Real.cosh (t u + α₀))
      (-(g s * Real.sinh θ)) s := by
    have h1 : HasDerivAt (fun u ↦ t u + α₀) (g s * Real.cosh θ ^ 2 / c) s :=
      ht'.add_const α₀
    have hinv := (Real.hasDerivAt_inv_cosh θ).comp s h1
    have hmul := hinv.const_mul c
    have heq : (fun u ↦ c / Real.cosh (t u + α₀)) =
        fun u ↦ c * ((Real.cosh (t u + α₀))⁻¹) :=
      funext fun u ↦ div_eq_mul_inv _ _
    rw [heq]
    refine hmul.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_ne, hch_ne]
  have hcomp : HasDerivAt (fun u ↦ (ζ (t u) : LorentzSpace (r + 1)))
      ((g s * Real.cosh θ ^ 2 / c) • ζ') s :=
    hζ.scomp s ht'
  have hprod := hscal.smul hcomp
  have hderiv_repr : HasDerivAt ξg
      ((c / Real.cosh θ) • ((g s * Real.cosh θ ^ 2 / c) • ζ') +
        (-(g s * Real.sinh θ)) • (ζ (t s) : LorentzSpace (r + 1))) s :=
    hprod.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun u hu ↦ hrepr u hu)
  have hvel : g s • F.T s =
      (c / Real.cosh θ) • ((g s * Real.cosh θ ^ 2 / c) • ζ') +
        (-(g s * Real.sinh θ)) • (ζ (t s) : LorentzSpace (r + 1)) :=
    (gPositionField_hasDerivAt_T F hg hs).unique hderiv_repr
  have hsq_eq : TauCeti.lorentzForm (g s • F.T s) (g s • F.T s) =
      TauCeti.lorentzForm
        ((c / Real.cosh θ) • ((g s * Real.cosh θ ^ 2 / c) • ζ') +
          (-(g s * Real.sinh θ)) • (ζ (t s) : LorentzSpace (r + 1)))
        ((c / Real.cosh θ) • ((g s * Real.cosh θ ^ 2 / c) • ζ') +
          (-(g s * Real.sinh θ)) • (ζ (t s) : LorentzSpace (r + 1))) := by
    rw [hvel]
  have hortho : TauCeti.lorentzForm ζ' (ζ (t s) : LorentzSpace (r + 1)) = 0 :=
    hyperboloid_hasDerivAt_ortho hζ
  have hlor : TauCeti.lorentzForm (ζ (t s) : LorentzSpace (r + 1))
      (ζ (t s) : LorentzSpace (r + 1)) = -1 :=
    TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (ζ (t s))
  simp only [smul_smul, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    (F.unit_speed s hs).2, hortho, hlor,
    TauCeti.lorentzForm_comm (ζ (t s) : LorentzSpace (r + 1)) ζ'] at hsq_eq
  have hfac : (c / Real.cosh θ) * (g s * Real.cosh θ ^ 2 / c) = g s * Real.cosh θ := by
    field_simp [hc_ne, hch_ne]
  rw [hfac] at hsq_eq
  have hch2 : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hmul_eq : (g s * Real.cosh θ) ^ 2 * TauCeti.lorentzForm ζ' ζ' =
      (g s * Real.cosh θ) ^ 2 * 1 := by
    nlinarith [hsq_eq, hch2]
  exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hgs hch_ne)) hmul_eq

end Theorem2

end Papers.arxiv_2603_28779

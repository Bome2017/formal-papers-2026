module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import Papers.arxiv_2601_20603.MultivariableMarty

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Kobayashi Infinitesimal Metric Comparisons and Normal Holomorphic Functions on Domains

This module formalizes Section 4 (`Main Result`) of Peter V. Dovbush and Steven G. Krantz,
*A Canonical Characterization of Normal Functions* (`arXiv:2601.20603`,
`separate-normality.tex`) on top of the canonical
infinitesimal Kobayashi–Royden metric `Complex.kobayashiMetric`
(`PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric`),
`Complex.caratheodoryReiffenOn` (`PaperLib.Geometry.Complex.CaratheodoryMetric`), and
`Complex.re_leviForm_log_one_add_norm_sq_self` / `Complex.sphericalDeriv`
(`PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative`):

1. **Unit-ball comparisons and `Aut(𝔹)`-invariant metric uniqueness**: identifies
   `Complex.kobayashiMetric (Metric.ball 0 1)` with `Real.sqrt (TauCeti.leviForm
   Complex.unitBallPotential z v v).re`, `Complex.caratheodoryReiffenOn (Metric.ball 0 1)`, and
   `Real.sqrt (Complex.bergmanInner z v v / (n + 1))`; proves unitary transitivity on unit vectors
   (`exists_linearIsometryEquiv_unit_apply`) and uniqueness up to a scalar constant of
   `Aut(𝔹)`-invariant complex-homogeneous metrics on the unit ball
   (`exists_eq_mul_kobayashiMetric_of_isBiholomorphicOn_invariant`).
2. **Normal holomorphic functions on general domains (`IsNormalOnDomain`)**: defines normality of
   `f : E → ℂ` on `Ω` by a uniform Levi-form bound against `Complex.kobayashiMetric Ω z v ^ 2`
   and proves equivalence with `IsNormalOnUnitBall` on the Euclidean unit ball.
3. **Analytic-disc characterization (`isNormalOnDomain_iff_isMontelNormalOn_comp_disc`)**:
   a holomorphic function `f` on an open set `Ω` in a finite-dimensional complex normed space is
   normal on `Ω` if and only if the family `{ f ∘ φ | φ : Metric.ball 0 1 → Ω holomorphic }` is
   Montel normal on the unit disc `Metric.ball (0 : ℂ) 1`.
4. **Concrete witnesses and separation examples**: verifies normality and analytic-disc Montel
   normality for `z ↦ z 0` on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`, non-normality of
   `z ↦ Complex.exp (Complex.I / (1 - z 0))` on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`, and
   non-normality of `id : ℂ → ℂ` on `Set.univ : Set ℂ` where `Complex.kobayashiMetric` vanishes
   identically.

## Main declarations

* `kobayashiMetric_unitBall`, `kobayashiMetric_unitBall_eq_caratheodoryReiffenOn`,
  `kobayashiMetric_sq_eq_bergmanInner_div`, `exists_linearIsometryEquiv_unit_apply`,
  `exists_eq_mul_kobayashiMetric_of_isBiholomorphicOn_invariant`
* `IsNormalOnDomain`, `isNormalOnDomain_def`, `isNormalOnDomain_iff`,
  `isNormalOnDomain_unitBall_iff_isNormalOnUnitBall`
* `isNormalOnDomain_iff_isMontelNormalOn_comp_disc`
* `isNormalOnDomain_proj_zero_fin_two`,
  `not_isNormalOnDomain_exp_inv_fin_two`,
  `not_isNormalOnDomain_id_univ`

## Source correspondence

Corresponds to Section 4 (`lines 464–547`) of
`separate-normality.tex` (`arXiv:2601.20603v2`):

* Definition 4.1 (`lines 468–473`, Kobayashi infinitesimal pseudometric $F_K$): uses
  `Complex.kobayashiMetric`, `Complex.kobayashiMetric_nonneg`, `Complex.kobayashiMetric_zero`,
  `Complex.kobayashiMetric_smul`, `Complex.kobayashiMetric_comp_le`,
  `Complex.kobayashiMetric_biholomorph_eq`, `Complex.kobayashiMetric_ball_zero_one_complex`,
  and `Complex.kobayashiMetric_ball_zero_one` from
  `PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric`, plus `kobayashiMetric_unitBall`.
* `line 475` (comparison of the Bergman and Kobayashi metrics on the unit ball and uniqueness up
  to constant multiple of `Aut(𝔹)`-invariant metrics): `exists_linearIsometryEquiv_unit_apply`,
  `exists_eq_mul_kobayashiMetric_of_isBiholomorphicOn_invariant`,
  `kobayashiMetric_sq_eq_bergmanInner_div`.
* Definition 4.2 (, `lines 477–484`): `IsNormalOnDomain`,
  `isNormalOnDomain_def`, `isNormalOnDomain_iff`,
  `isNormalOnDomain_unitBall_iff_isNormalOnUnitBall`.
* Theorem 4.3 (`lines 486–547`, analytic-disc characterization of normal holomorphic functions):
  `isNormalOnDomain_iff_isMontelNormalOn_comp_disc`.

## Formalization notes

In Theorem 4.3 (`lines 486–547`), the paper assumes the infinitesimal Kobayashi metric $F_K$ is
nondegenerate (`line 487`) when choosing $\varphi \in \Omega(\mathbb{D})$ with
$\alpha < F_K(z, v) + \epsilon$ (`lines 526–538`). Taking `sInf` directly over all admissible
$\alpha > 0$ in `isNormalOnDomain_iff_isMontelNormalOn_comp_disc` establishes the equivalence
unconditionally on every open subset $\Omega \subset E$, including domains such as
$\Omega = \mathbb{C}^n$ where $F_K(z, v) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

open Complex
open PaperLib.Complex

/-! ### Part 1: Unit Ball Evaluation, Bergman Comparison, and Unitary Transitivity -/

section KobayashiMetricUnitBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Kobayashi metric of the complex Hilbert unit ball**: on `Metric.ball (0 : E) 1`,
`Complex.kobayashiMetric` equals `Real.sqrt (TauCeti.leviForm Complex.unitBallPotential z v v).re`.
-/
theorem kobayashiMetric_unitBall {z : E} (hz : z ∈ Metric.ball (0 : E) 1) (v : E) :
    Complex.kobayashiMetric (Metric.ball (0 : E) 1) z v =
      Real.sqrt (TauCeti.leviForm unitBallPotential z v v).re := by
  rw [mem_ball_zero_iff] at hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Complex.kobayashiMetric_ball_zero_one (mem_ball_zero_iff.mpr hz) v,
    re_leviForm_unitBallPotential_eq (mem_ball_zero_iff.mpr hz) v]
  have hrad :
      ‖v‖ ^ 2 / (1 - ‖z‖ ^ 2) + ‖⟪z, v⟫_ℂ‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 =
        ((1 - ‖z‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪z, v⟫_ℂ‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
    field_simp [hden.ne']
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le]

/-- Coincidence of the Kobayashi and Carathéodory–Reiffen infinitesimal metrics on the complex
Hilbert unit ball `Metric.ball (0 : E) 1`. -/
theorem kobayashiMetric_unitBall_eq_caratheodoryReiffenOn {z : E}
    (hz : z ∈ Metric.ball (0 : E) 1) (v : E) :
    Complex.kobayashiMetric (Metric.ball (0 : E) 1) z v =
      caratheodoryReiffenOn (Metric.ball (0 : E) 1) z v := by
  rw [kobayashiMetric_unitBall hz v, caratheodoryReiffenOn_unitBall hz v]

/-- On `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`, the squared Kobayashi metric equals
`bergmanInner z v v / (n + 1)`. -/
theorem kobayashiMetric_sq_eq_bergmanInner_div {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (v : EuclideanSpace ℂ (Fin n)) :
    Complex.kobayashiMetric (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) z v ^ 2 =
      bergmanInner z v v / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hberg_eq := bergmanInner_eq_leviForm hz v v
  have hnn : 0 ≤ (TauCeti.leviForm unitBallPotential z v v).re := by
    have hbn := bergmanInner_self_nonneg hz v
    rw [hberg_eq] at hbn
    exact nonneg_of_mul_nonneg_right hbn hn_pos
  rw [kobayashiMetric_unitBall hz v, Real.sq_sqrt hnn, hberg_eq,
    mul_div_cancel_left₀ _ hn_pos.ne']

private noncomputable def phaseLinearIsometryEquiv {α : ℂ} (hα : ‖α‖ = 1) : E ≃ₗᵢ[ℂ] E :=
  have hα_ne : α ≠ 0 := by rw [← norm_ne_zero_iff, hα]; exact one_ne_zero
  { toFun := fun x ↦ α • x
    invFun := fun x ↦ α⁻¹ • x
    map_add' := fun x y ↦ smul_add α x y
    map_smul' := fun c x ↦ smul_comm α c x
    left_inv := fun x ↦ inv_smul_smul₀ hα_ne x
    right_inv := fun x ↦ smul_inv_smul₀ hα_ne x
    norm_map' := fun x ↦ by change ‖α • x‖ = ‖x‖; rw [norm_smul, hα, one_mul] }

private noncomputable def householderLinearIsometryEquiv {w : E} (hw : w ≠ 0) : E ≃ₗᵢ[ℂ] E :=
  let k : ℝ := 2 / ‖w‖ ^ 2
  let R : E →ₗ[ℂ] E :=
    LinearMap.id - ((k : ℂ) • (LinearMap.toSpanSingleton ℂ E w).comp (innerₛₗ ℂ w))
  have hww_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hk_mul : k * ‖w‖ ^ 2 = 2 := div_mul_cancel₀ 2 hww_pos.ne'
  have hR_apply : ∀ x : E, R x = x - ((k : ℂ) * inner ℂ w x) • w := fun x ↦ by
    change x - (k : ℂ) • (inner ℂ w x • w) = x - ((k : ℂ) * inner ℂ w x) • w
    rw [smul_smul]
  have hR_inv : Function.Involutive R := fun x ↦ by
    rw [hR_apply, hR_apply]
    have hinner : inner ℂ w (x - ((k : ℂ) * inner ℂ w x) • w) = -inner ℂ w x := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
      have hkC : (k : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hk_mul
      calc
        inner ℂ w x - (k : ℂ) * inner ℂ w x * ((‖w‖ ^ 2 : ℝ) : ℂ)
          = inner ℂ w x * (1 - (k : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by ring
        _ = inner ℂ w x * (1 - 2) := by rw [hkC]
        _ = -inner ℂ w x := by ring
    rw [hinner, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hR_norm : ∀ x : E, ‖R x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hR_apply, @norm_sub_sq ℂ, RCLike.re_eq_complex_re]
      have hre : (inner ℂ x (((k : ℂ) * inner ℂ w x) • w)).re = k * ‖inner ℂ w x‖ ^ 2 := by
        rw [inner_smul_right, mul_assoc, ← inner_conj_symm x w,
          mul_conj, normSq_eq_norm_sq, ← ofReal_mul, ofReal_re]
      have hn : ‖((k : ℂ) * inner ℂ w x) • w‖ ^ 2 = 2 * k * ‖inner ℂ w x‖ ^ 2 := by
        rw [norm_smul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ k),
          mul_pow, mul_pow]
        calc
          k ^ 2 * ‖inner ℂ w x‖ ^ 2 * ‖w‖ ^ 2
            = k * (k * ‖w‖ ^ 2) * ‖inner ℂ w x‖ ^ 2 := by ring
          _ = 2 * k * ‖inner ℂ w x‖ ^ 2 := by rw [hk_mul]; ring
      rw [hre, hn]
      ring
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  { LinearEquiv.ofInvolutive R hR_inv with norm_map' := hR_norm }

private lemma householderLinearIsometryEquiv_apply {w : E} (hw : w ≠ 0) (x : E) :
    householderLinearIsometryEquiv hw x =
      x - (((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * inner ℂ w x) • w := by
  change x - ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • (inner ℂ w x • w) =
    x - (((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * inner ℂ w x) • w
  rw [smul_smul]

/-- **Unitary transitivity on unit vectors**: for any two unit vectors `u, v : E` (`‖u‖ = 1`,
`‖v‖ = 1`) in a complex inner product space, there exists a complex linear isometric equivalence
`U : E ≃ₗᵢ[ℂ] E` such that `U u = v`. -/
theorem exists_linearIsometryEquiv_unit_apply {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U u = v := by
  classical
  let c : ℂ := inner ℂ u v
  let α : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with hc
    · exact norm_one
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [norm_div, norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
  let P : E ≃ₗᵢ[ℂ] E := phaseLinearIsometryEquiv hα_norm
  let u' : E := P u
  have hu'_norm : ‖u'‖ = 1 := by rw [P.norm_map, hu]
  have hu'v_eq : inner ℂ u' v = (‖c‖ : ℂ) := by
    change inner ℂ (α • u) v = (‖c‖ : ℂ)
    rw [inner_smul_left]
    change conj α * c = (‖c‖ : ℂ)
    dsimp only [α]
    split_ifs with hc
    · simp [hc]
    · have hc_ne : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [map_div₀, conj_ofReal, div_mul_eq_mul_div, conj_mul', ← ofReal_pow, sq,
        ofReal_mul, mul_div_cancel_right₀ _ hc_ne]
  by_cases hw : u' - v = 0
  · exact ⟨P, sub_eq_zero.mp hw⟩
  · let H : E ≃ₗᵢ[ℂ] E := householderLinearIsometryEquiv hw
    refine ⟨P.trans H, ?_⟩
    let w : E := u' - v
    have hwu' : inner ℂ w u' = ((1 - ‖c‖ : ℝ) : ℂ) := by
      dsimp only [w]
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu'_norm, ← inner_conj_symm v u',
        hu'v_eq, conj_ofReal]
      simp
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ‖c‖) := by
      dsimp only [w]
      rw [@norm_sub_sq ℂ, hu'_norm, hv, hu'v_eq, RCLike.re_eq_complex_re, ofReal_re]
      ring
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have h1mc_ne : 1 - ‖c‖ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hw_sq
      exact hw_pos.ne' hw_sq
    have hcoef : ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * inner ℂ w u' = 1 := by
      rw [hw_sq, hwu']
      push_cast
      have h1mc_C : (1 - (‖c‖ : ℂ)) ≠ 0 := by exact_mod_cast h1mc_ne
      field_simp [h1mc_C]
    change H u' = v
    rw [householderLinearIsometryEquiv_apply, hcoef, one_smul]
    abel

/-- **Uniqueness up to a constant multiple of `Aut(𝔹)`-invariant Finsler pseudometrics on the
complex unit ball**: any complex-homogeneous function `F : E → E → ℝ` on `Metric.ball (0 : E) 1`
invariant under all biholomorphic self-maps of `Metric.ball (0 : E) 1` is a constant multiple of
`Complex.kobayashiMetric (Metric.ball 0 1)`. -/
theorem exists_eq_mul_kobayashiMetric_of_isBiholomorphicOn_invariant {F : E → E → ℝ}
    (hsmul : ∀ z ∈ Metric.ball (0 : E) 1, ∀ (c : ℂ) (v : E), F z (c • v) = ‖c‖ * F z v)
    (hinv : ∀ γ : E → E, IsBiholomorphicOn γ (Metric.ball 0 1) (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : E) 1, ∀ v : E, F (γ z) (fderiv ℂ γ z v) = F z v) :
    ∃ k : ℝ, ∀ z ∈ Metric.ball (0 : E) 1, ∀ v : E,
      F z v = k * Complex.kobayashiMetric (Metric.ball (0 : E) 1) z v := by
  have h0_ball : (0 : E) ∈ Metric.ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hF_zero : ∀ z ∈ Metric.ball (0 : E) 1, F z 0 = 0 := fun z hz ↦ by
    simpa using hsmul z hz 0 0
  by_cases htriv : ∀ x : E, x = 0
  · refine ⟨0, fun z hz v ↦ ?_⟩
    rw [htriv v, hF_zero z hz, zero_mul]
  · push Not at htriv
    obtain ⟨e₀, he₀⟩ := htriv
    have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
    let u₀ : E := ((‖e₀‖ : ℂ)⁻¹) • e₀
    have hu₀ : ‖u₀‖ = 1 := by
      dsimp only [u₀]
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg he₀_pos.le,
        inv_mul_cancel₀ he₀_pos.ne']
    let k : ℝ := F 0 u₀
    have h_origin : ∀ w : E, F 0 w = k * ‖w‖ := fun w ↦ by
      by_cases hw : w = 0
      · subst hw
        simp [hF_zero 0 h0_ball]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : E := ((‖w‖ : ℂ)⁻¹) • w
        have hu : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hw_pos.le,
            inv_mul_cancel₀ hw_pos.ne']
        obtain ⟨U, hUu₀⟩ := exists_linearIsometryEquiv_unit_apply hu₀ hu
        let L : E →L[ℂ] E := U.toLinearIsometry.toContinuousLinearMap
        let Linv : E →L[ℂ] E := U.symm.toLinearIsometry.toContinuousLinearMap
        have hU_bih : IsBiholomorphicOn L (Metric.ball 0 1) (Metric.ball 0 1) :=
          IsBiholomorphicOn.of_inv L.differentiable.differentiableOn
            Linv.differentiable.differentiableOn
            (fun x hx ↦ by simpa [L, mem_ball_zero_iff] using hx)
            (fun x hx ↦ by simpa [Linv, mem_ball_zero_iff] using hx)
            (fun x _ ↦ U.symm_apply_apply x) (fun x _ ↦ U.apply_symm_apply x)
        have hFu : F 0 u = k := by
          have h := hinv L hU_bih 0 h0_ball u₀
          rwa [map_zero, L.fderiv, show L u₀ = u from hUu₀] at h
        have hw_eq : w = (‖w‖ : ℂ) • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
        conv_lhs => rw [hw_eq]
        rw [hsmul 0 h0_ball (‖w‖ : ℂ) u, norm_real, Real.norm_of_nonneg hw_pos.le, hFu, mul_comm]
    refine ⟨k, fun z hz v ↦ ?_⟩
    have hmob_bih : IsBiholomorphicOn (unitBallMobius z) (Metric.ball 0 1) (Metric.ball 0 1) :=
      isBiholomorphicOn_unitBallMobius hz
    have h1 := hinv (unitBallMobius z) hmob_bih z hz v
    obtain ⟨hmd, hmbij, Ψ, hΨd, hleft, -⟩ := isBiholomorphicOn_iff.mp hmob_bih
    have hΨm : MapsTo Ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := hmbij.surjOn hw
      exact (hleft hx).symm ▸ hx
    have h2 := Complex.kobayashiMetric_biholomorph_eq isOpen_ball isOpen_ball hz
      hmd hmbij.mapsTo hΨd hΨm hleft v
    rw [unitBallMobius_self, h_origin] at h1
    rw [unitBallMobius_self, Complex.kobayashiMetric_ball_zero_one h0_ball] at h2
    have hk0 :
        Real.sqrt ((1 - ‖(0 : E)‖ ^ 2) * ‖fderiv ℂ (unitBallMobius z) z v‖ ^ 2 +
            ‖⟪(0 : E), fderiv ℂ (unitBallMobius z) z v⟫_ℂ‖ ^ 2) / (1 - ‖(0 : E)‖ ^ 2) =
          ‖fderiv ℂ (unitBallMobius z) z v‖ := by
      simp [Real.sqrt_sq (norm_nonneg _)]
    rw [hk0] at h2
    rw [← h1, h2]

end KobayashiMetricUnitBall

/-! ### Part 2: Normal Holomorphic Functions on General Domains -/

section NormalOnDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function `f : E → ℂ` is **normal** on `Ω ⊆ E` if there exists `C : ℝ` such that
`(TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
  C * Complex.kobayashiMetric Ω z v ^ 2` for all `z ∈ Ω` and `v : E`. -/
def IsNormalOnDomain (f : E → ℂ) (Ω : Set E) : Prop :=
  ∃ C : ℝ, ∀ z ∈ Ω, ∀ v : E,
    (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
      C * Complex.kobayashiMetric Ω z v ^ 2

/-- Definitional unfolding of `IsNormalOnDomain`. -/
theorem isNormalOnDomain_def (f : E → ℂ) (Ω : Set E) :
    IsNormalOnDomain f Ω =
      ∃ C : ℝ, ∀ z ∈ Ω, ∀ v : E,
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
          C * Complex.kobayashiMetric Ω z v ^ 2 :=
  rfl

/-- Characterization of `IsNormalOnDomain`. -/
@[simp, grind =]
theorem isNormalOnDomain_iff {f : E → ℂ} {Ω : Set E} :
    IsNormalOnDomain f Ω ↔
      ∃ C : ℝ, ∀ z ∈ Ω, ∀ v : E,
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
          C * Complex.kobayashiMetric Ω z v ^ 2 :=
  Iff.rfl

end NormalOnDomain

section UnitBallBridge

/-- On `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`, Kobayashi-metric normality
`IsNormalOnDomain` of a holomorphic function `f` is equivalent to `Aut(𝔹)`-translate
normality `IsNormalOnUnitBall`. -/
theorem isNormalOnDomain_unitBall_iff_isNormalOnUnitBall {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsNormalOnDomain f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) ↔ IsNormalOnUnitBall f := by
  rw [isNormalOnDomain_iff, isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner hf]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / ((n : ℝ) + 1), fun z hz v ↦ ?_⟩
    have hle := hC z hz v
    rw [kobayashiMetric_sq_eq_bergmanInner_div hz v] at hle
    exact hle.trans_eq (by ring)
  · rintro ⟨C, hC⟩
    refine ⟨C * ((n : ℝ) + 1), fun z hz v ↦ ?_⟩
    have hle := hC z hz v
    rw [kobayashiMetric_sq_eq_bergmanInner_div hz v]
    exact hle.trans_eq (by field_simp [hn_pos.ne'])

end UnitBallBridge

/-! ### Part 3: Analytic-Disc Pullback Characterization of Normal Functions -/

section AnalyticDiscCharacterization

/-- **Characterization of normal holomorphic functions via analytic discs**: for a holomorphic
function `f : E → ℂ` on an open subset `Ω` of a finite-dimensional complex normed space `E`,
`IsNormalOnDomain f Ω` holds if and only if the pullback family
`{ f ∘ φ | φ : Metric.ball 0 1 → Ω holomorphic }` is Montel normal on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalOnDomain_iff_isMontelNormalOn_comp_disc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    IsNormalOnDomain f Ω ↔
      IsMontelNormalOn
        { g : ℂ → ℂ | ∃ φ : ℂ → E, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
          Set.MapsTo φ (Metric.ball 0 1) Ω ∧ g = f ∘ φ }
        (Metric.ball (0 : ℂ) 1) := by
  let ℱ : Set (ℂ → ℂ) := { g : ℂ → ℂ | ∃ φ : ℂ → E, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    Set.MapsTo φ (Metric.ball 0 1) Ω ∧ g = f ∘ φ }
  have hℱ_diff : ∀ g ∈ ℱ, DifferentiableOn ℂ g (Metric.ball 0 1) := by
    rintro _ ⟨φ, hφ, hmaps, rfl⟩
    exact hf.comp hφ hmaps
  rw [isNormalOnDomain_iff,
    isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hℱ_diff]
  constructor
  · rintro ⟨C₀, hC₀⟩ K hK_ball hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ _ hz ↦ False.elim hz⟩
    obtain ⟨ζ₀, hζ₀K, hζ₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    let r : ℝ := ‖ζ₀‖
    have hr_lt : r < 1 := mem_ball_zero_iff.mp (hK_ball hζ₀K)
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg ζ₀]
    let C : ℝ := max C₀ 0
    have hC_nn : 0 ≤ C := le_max_right C₀ 0
    refine ⟨Real.sqrt C / (1 - r ^ 2), ?_⟩
    rintro _ ⟨φ, hφ, hmaps, rfl⟩ ζ hζK
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := hK_ball hζK
    have h1ζ_pos : 0 < 1 - ‖ζ‖ ^ 2 := by
      rw [mem_ball_zero_iff] at hζ_ball
      nlinarith [norm_nonneg ζ]
    have h1ζ_ge : 1 - r ^ 2 ≤ 1 - ‖ζ‖ ^ 2 := by
      have hle : ‖ζ‖ ≤ r := hζ₀_max hζK
      nlinarith [norm_nonneg ζ]
    have hf_at : AnalyticAt ℂ f (φ ζ) :=
      hf.analyticAt_of_finiteDimensional (hΩ.mem_nhds (hmaps hζ_ball))
    have hφ_at : HasDerivAt φ (deriv φ ζ) ζ :=
      (hφ.differentiableAt (isOpen_ball.mem_nhds hζ_ball)).hasDerivAt
    have hd_comp : deriv (f ∘ φ) ζ = fderiv ℂ f (φ ζ) (deriv φ ζ) :=
      (hf_at.differentiableAt.hasFDerivAt.comp_hasDerivAt ζ hφ_at).deriv
    have hsph_sq : Complex.sphericalDeriv (f ∘ φ) ζ ^ 2 =
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) (φ ζ)
          (deriv φ ζ) (deriv φ ζ)).re := by
      rw [Complex.sphericalDeriv_complex_eq, div_pow, hd_comp,
        Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt (deriv φ ζ)]
      rfl
    have hkob_le : Complex.kobayashiMetric Ω (φ ζ) (deriv φ ζ) ≤ 1 / (1 - ‖ζ‖ ^ 2) := by
      have hmap := Complex.kobayashiMetric_comp_le isOpen_ball hζ_ball hφ hmaps (1 : ℂ)
      have hfd1 : fderiv ℂ φ ζ (1 : ℂ) = deriv φ ζ := by
        rw [hφ_at.hasFDerivAt.fderiv]
        simp
      rw [hfd1, Complex.kobayashiMetric_ball_zero_one_complex hζ_ball (1 : ℂ), norm_one] at hmap
      exact hmap
    have hsq_le : Complex.sphericalDeriv (f ∘ φ) ζ ^ 2 ≤ (Real.sqrt C / (1 - ‖ζ‖ ^ 2)) ^ 2 := by
      rw [hsph_sq]
      calc
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) (φ ζ)
            (deriv φ ζ) (deriv φ ζ)).re
          ≤ C₀ * Complex.kobayashiMetric Ω (φ ζ) (deriv φ ζ) ^ 2 :=
            hC₀ (φ ζ) (hmaps hζ_ball) (deriv φ ζ)
        _ ≤ C * Complex.kobayashiMetric Ω (φ ζ) (deriv φ ζ) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (sq_nonneg _)
        _ ≤ C * (1 / (1 - ‖ζ‖ ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Complex.kobayashiMetric_nonneg _ _ _) hkob_le 2) hC_nn
        _ = (Real.sqrt C / (1 - ‖ζ‖ ^ 2)) ^ 2 := by
            rw [div_pow, div_pow, one_pow, Real.sq_sqrt hC_nn, mul_one_div]
    have hpt_le : Complex.sphericalDeriv (f ∘ φ) ζ ≤ Real.sqrt C / (1 - ‖ζ‖ ^ 2) :=
      le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg (Real.sqrt_nonneg C) h1ζ_pos.le) hsq_le
    exact hpt_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg C) h1r_pos h1ζ_ge)
  · intro hbound
    obtain ⟨M₀, hM₀⟩ := hbound {0}
      (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)) isCompact_singleton
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    refine ⟨M ^ 2, fun z hz v ↦ ?_⟩
    have hf_at : AnalyticAt ℂ f z := hf.analyticAt_of_finiteDimensional (hΩ.mem_nhds hz)
    let A : ℝ := ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2)
    have hA_nn : 0 ≤ A := by positivity
    have hdiv_le : A / M ≤ Complex.kobayashiMetric Ω z v := by
      rw [Complex.kobayashiMetric_def]
      refine le_csInf (Complex.kobayashiMetric_admissible_nonempty (hΩ.mem_nhds hz) v) ?_
      rintro α ⟨hα, φ, hφ, hmaps, hφ0, hdφ0⟩
      have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hg_mem : f ∘ φ ∈ ℱ := ⟨φ, hφ, hmaps, rfl⟩
      have hg_le : Complex.sphericalDeriv (f ∘ φ) 0 ≤ M :=
        (hM₀ (f ∘ φ) hg_mem 0 (mem_singleton 0)).trans (le_max_left M₀ 1)
      have hφ_at : HasDerivAt φ (deriv φ 0) 0 :=
        (hφ.differentiableAt (isOpen_ball.mem_nhds h0_ball)).hasDerivAt
      have hf_φ0 : HasFDerivAt f (fderiv ℂ f z) (φ 0) := by
        rw [hφ0]
        exact hf_at.differentiableAt.hasFDerivAt
      have hd_comp : deriv (f ∘ φ) 0 = α⁻¹ • fderiv ℂ f z v := by
        rw [(hf_φ0.comp_hasDerivAt 0 hφ_at).deriv, hdφ0, (fderiv ℂ f z).map_smul_of_tower]
      have hsph_eq : Complex.sphericalDeriv (f ∘ φ) 0 = α⁻¹ * A := by
        rw [Complex.sphericalDeriv_complex_eq, hd_comp, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hα.le), Function.comp_apply, hφ0, mul_div_assoc]
      rw [hsph_eq] at hg_le
      have hA_le : A ≤ α * M := by
        have hmul := mul_le_mul_of_nonneg_left hg_le hα.le
        rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
      exact (div_le_iff₀ hM_pos).mpr hA_le
    have hA_le_M : A ≤ M * Complex.kobayashiMetric Ω z v := by
      rw [mul_comm]
      exact (div_le_iff₀ hM_pos).mp hdiv_le
    rw [Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt v, ← div_pow]
    calc
      A ^ 2 ≤ (M * Complex.kobayashiMetric Ω z v) ^ 2 := pow_le_pow_left₀ hA_nn hA_le_M 2
      _ = M ^ 2 * Complex.kobayashiMetric Ω z v ^ 2 := mul_pow M _ 2

end AnalyticDiscCharacterization

/-! ### Part 4: Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive `n = 2` non-vacuity witness on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`:
the coordinate projection `z ↦ z 0` satisfies `IsNormalOnDomain` and its family of
analytic-disc pullbacks is Montel normal on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalOnDomain_proj_zero_fin_two :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0
    IsNormalOnDomain f Ω ∧
      IsMontelNormalOn
        { g : ℂ → ℂ | ∃ φ : ℂ → EuclideanSpace ℂ (Fin 2),
          DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.MapsTo φ (Metric.ball 0 1) Ω ∧ g = f ∘ φ }
        (Metric.ball (0 : ℂ) 1) := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hf_diff : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) (Metric.ball 0 1) :=
    L.differentiable.differentiableOn
  have hdom : IsNormalOnDomain (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) (Metric.ball 0 1) :=
    (isNormalOnDomain_unitBall_iff_isNormalOnUnitBall hf_diff).mpr
      isNormalOnUnitBall_proj_zero_fin_two.2
  exact ⟨hdom, (isNormalOnDomain_iff_isMontelNormalOn_comp_disc isOpen_ball hf_diff).mp hdom⟩

/-- Negative `n = 2` separation witness on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`:
`z ↦ Complex.exp (Complex.I / (1 - z 0))` is holomorphic on `Metric.ball 0 1` yet fails
`IsNormalOnDomain` and its analytic-disc pullback family fails Montel normality. -/
theorem not_isNormalOnDomain_exp_inv_fin_two :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (Complex.I / (1 - z 0))
    DifferentiableOn ℂ f Ω ∧ ¬ IsNormalOnDomain f Ω ∧
      ¬ IsMontelNormalOn
        { g : ℂ → ℂ | ∃ φ : ℂ → EuclideanSpace ℂ (Fin 2),
          DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.MapsTo φ (Metric.ball 0 1) Ω ∧ g = f ∘ φ }
        (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨hf_diff, hnot_ball, -⟩ := not_isNormalOnUnitBall_exp_inv_fin_two
  have hnot_dom : ¬ IsNormalOnDomain
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (Complex.I / (1 - z 0)))
      (Metric.ball 0 1) :=
    fun h ↦ hnot_ball ((isNormalOnDomain_unitBall_iff_isNormalOnUnitBall hf_diff).mp h)
  refine ⟨hf_diff, hnot_dom, fun hmontel ↦ hnot_dom ?_⟩
  exact (isNormalOnDomain_iff_isMontelNormalOn_comp_disc isOpen_ball hf_diff).mpr hmontel

/-- Liouville degeneracy witness on `Set.univ : Set ℂ`:
`Complex.kobayashiMetric Set.univ z v = 0` for all `z, v : ℂ`, while `id : ℂ → ℂ` fails
`IsNormalOnDomain` (and the family of all holomorphic discs `Metric.ball (0 : ℂ) 1 → ℂ` is not
Montel normal). -/
theorem not_isNormalOnDomain_id_univ :
    (∀ z v : ℂ, Complex.kobayashiMetric (Set.univ : Set ℂ) z v = 0) ∧
      ¬ IsNormalOnDomain (id : ℂ → ℂ) (Set.univ : Set ℂ) ∧
      ¬ IsMontelNormalOn
        { g : ℂ → ℂ | ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
          Set.MapsTo φ (Metric.ball 0 1) Set.univ ∧ g = id ∘ φ }
        (Metric.ball (0 : ℂ) 1) := by
  have hnot : ¬ IsNormalOnDomain (id : ℂ → ℂ) (Set.univ : Set ℂ) := by
    rintro ⟨C, hC⟩
    have hle := hC 0 (mem_univ 0) 1
    rw [Complex.kobayashiMetric_univ, zero_pow two_ne_zero, mul_zero,
      Complex.re_leviForm_log_one_add_norm_sq_self (analyticAt_id.contDiffAt) (1 : ℂ), fderiv_id,
      ContinuousLinearMap.id_apply] at hle
    norm_num at hle
  refine ⟨Complex.kobayashiMetric_univ, hnot, fun hmontel ↦ hnot ?_⟩
  exact (isNormalOnDomain_iff_isMontelNormalOn_comp_disc isOpen_univ differentiableOn_id).mpr
    hmontel

end Witnesses

end Papers.arxiv_2601_20603

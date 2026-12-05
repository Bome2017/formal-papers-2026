module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
   Wang, S. Y. Lou, "Painleve solitons of AKNS system and irrational algebraic solitons of NLS
   equations", arXiv:2602.04498 (v3), https://arxiv.org/abs/2602.04498. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04498.EllipticSolitons
public import Papers.arxiv_2602_04498.EllipticWaves
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Permissibility of Elliptic Functions for the AKNS System and NLS Equation
Formalizes Section 3.1 (`v3`) (`arXiv:2602.04498v3`, `NLSE.tex:195–199`), standard Lean axioms
only: refutes impermissibility of `℘` and `sn` for `IsNLSSolutionAt 1`, and gives `b = ±1` AKNS
witnesses for `cn` and `dn`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Filter Topology TauCeti.Real

/-! ### Part 0: General Quartic Matching and Möbius Reduction Helpers -/

private abbrev toC (f : ℝ → ℝ) : ℝ → ℂ := fun u ↦ (f u : ℂ)
private abbrev toIC (f : ℝ → ℝ) : ℝ → ℂ := fun u ↦ I * (f u : ℂ)
private noncomputable abbrev mobQ (a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ H : ℝ) : ℝ := (c₄ * (a₀ - a₂ * H) ^
  4 + c₃ * (a₀ - a₂ * H) ^ 3 * (a₃ * H - a₁) + c₂ * (a₀ - a₂ * H) ^ 2 * (a₃ * H - a₁) ^ 2 +
  c₁ * (a₀ - a₂ * H) * (a₃ * H - a₁) ^ 3 + c₀ * (a₃ * H - a₁) ^ 4) / rcDelta a₀ a₁ a₂ a₃ ^ 2
private noncomputable abbrev mobQ' (a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ H : ℝ) : ℝ := (2 * c₄ * (-a₂) *
  (a₀ - a₂ * H) ^ 3 + c₃ * (3 * (-a₂) * (a₀ - a₂ * H) ^ 2 * (a₃ * H - a₁) + (a₀ - a₂ * H) ^ 3 *
  a₃) / 2 + c₂ * ((-a₂) * (a₀ - a₂ * H) * (a₃ * H - a₁) ^ 2 + (a₀ - a₂ * H) ^ 2 * a₃ *
  (a₃ * H - a₁)) + c₁ * ((-a₂) * (a₃ * H - a₁) ^ 3 + 3 * (a₀ - a₂ * H) * a₃ *
  (a₃ * H - a₁) ^ 2) / 2 + 2 * c₀ * a₃ * (a₃ * H - a₁) ^ 3) / rcDelta a₀ a₁ a₂ a₃ ^ 2

private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (toC f) (f' : ℂ) ξ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hf

private theorem hasDerivAt_scale {f : ℝ → ℝ} {f' d u : ℝ} (hf : HasDerivAt f f' (d * u)) :
    HasDerivAt (fun v ↦ f (d * v)) (d * f') u :=
  (hf.comp u (by simpa only [mul_one] using (hasDerivAt_id' u).const_mul d)).congr_deriv
    (mul_comm _ _)

private theorem hasDerivAt_integral_on {s : Set ℝ} {u₀ : ℝ} (hs : IsOpen s) (ho : s.OrdConnected)
    (hu₀ : u₀ ∈ s) {g : ℝ → ℝ} (hg : ContinuousOn g s) : ∀ ξ ∈ s,
    HasDerivAt (fun x ↦ ∫ u in u₀..x, g u) (g ξ) ξ := fun ξ hξ ↦
  intervalIntegral.integral_hasDerivAt_right (hg.mono (ho.uIcc_subset hu₀ hξ)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter hs ξ hξ) ((hg ξ hξ).continuousAt (hs.mem_nhds hξ))

private theorem akns_real_coeffs_match {b x₀ q₂ q₁ : ℝ} (hb : b ^ 2 = 1) (hx₀ : x₀ ≠ 0) :
    let lam_r : ℝ := b * (8 * x₀ ^ 2 - q₁) / (16 * x₀)
    let phi₀_im : ℝ := -(q₂ / 4 - 6 * b * x₀ * lam_r + 6 * lam_r ^ 2 + x₀ ^ 2) * b
    4 * (6 * (b : ℂ) * (x₀ : ℂ) * (lam_r : ℂ) + I * (b : ℂ) * (I * (phi₀_im : ℂ)) -
      6 * (lam_r : ℂ) ^ 2 - (x₀ : ℂ) ^ 2) = (q₂ : ℂ) ∧
    8 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * (b : ℂ) * (lam_r : ℂ)) = (q₁ : ℂ) := by
  intro lam_r phi₀_im; have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  refine ⟨?_, by exact_mod_cast (by
    rw [show 8 * x₀ * (x₀ - 2 * b * lam_r) = 8 * x₀ ^ 2 - b ^ 2 * (8 * x₀ ^ 2 - q₁) by
      dsimp only [lam_r]; field_simp [hx₀]; ring, hb]; ring : 8 * x₀ * (x₀ - 2 * b * lam_r) = q₁)⟩
  rw [show I * (b : ℂ) * (I * (phi₀_im : ℂ)) = -(I ^ 2 * (b : ℂ) ^ 2) * ((q₂ : ℂ) / 4 -
    6 * (b : ℂ) * x₀ * lam_r + 6 * lam_r ^ 2 + x₀ ^ 2) by dsimp only [phi₀_im]; push_cast; ring,
    I_sq, hbC]; ring

private theorem mobius_quartic_and_halfDeriv {a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ J J' : ℝ}
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hD : a₃ * J + a₂ ≠ 0)
    (hJ2 : J' ^ 2 = c₄ * J ^ 4 + c₃ * J ^ 3 + c₂ * J ^ 2 + c₁ * J + c₀) :
    let H := (a₁ * J + a₀) / (a₃ * J + a₂)
    (-rcDelta a₀ a₁ a₂ a₃ * J' / (a₃ * J + a₂) ^ 2) ^ 2 = mobQ a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ H ∧
    ∀ J'' : ℝ, J'' = 2 * c₄ * J ^ 3 + (3 / 2 : ℝ) * c₃ * J ^ 2 + c₂ * J + (1 / 2 : ℝ) * c₁ →
      -rcDelta a₀ a₁ a₂ a₃ * (J'' * (a₃ * J + a₂) - 2 * a₃ * J' ^ 2) / (a₃ * J + a₂) ^ 3 =
        mobQ' a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ H := by
  intro H; have hmul : H * (a₃ * J + a₂) = a₁ * J + a₀ := div_mul_cancel₀ _ hD
  have ⟨h1, h2⟩ : a₀ - a₂ * H = rcDelta a₀ a₁ a₂ a₃ * J / (a₃ * J + a₂) ∧
      a₃ * H - a₁ = rcDelta a₀ a₁ a₂ a₃ / (a₃ * J + a₂) := by
    constructor <;> (rw [eq_div_iff hD, sub_mul, mul_assoc, hmul, rcDelta_def]; ring)
  refine ⟨?_, fun J'' hJ'' ↦ ?_⟩
  · dsimp only [mobQ]; rw [eq_div_iff (pow_ne_zero 2 hΔ), h1, h2, div_pow, mul_pow, neg_sq, hJ2]
    field_simp [hD]
  · dsimp only [mobQ']; rw [eq_div_iff (pow_ne_zero 2 hΔ), h1, h2, hJ2, hJ'']
    field_simp [hD]; ring

private theorem hasDerivAt_mobius {a₀ a₁ a₂ a₃ ξ J' : ℝ} {J : ℝ → ℝ} (hJ : HasDerivAt J J' ξ)
    (hden : a₃ * J ξ + a₂ ≠ 0) : HasDerivAt (fun u ↦ (a₁ * J u + a₀) / (a₃ * J u + a₂))
    (-rcDelta a₀ a₁ a₂ a₃ * J' / (a₃ * J ξ + a₂) ^ 2) ξ := by
  convert ((hJ.const_mul a₁).add_const a₀).fun_div ((hJ.const_mul a₃).add_const a₂) hden using 1
  rw [rcDelta_def]; ring

private theorem hasDerivAt_deriv_mobius (a₀ a₁ a₂ a₃ : ℝ) {ξ J'' : ℝ} {J J' : ℝ → ℝ}
    (hJ : ∀ᶠ u in nhds ξ, HasDerivAt J (J' u) u) (hJ' : HasDerivAt J' J'' ξ)
    (hden : ∀ᶠ u in nhds ξ, a₃ * J u + a₂ ≠ 0) : HasDerivAt (deriv fun u ↦ (a₁ * J u + a₀) /
    (a₃ * J u + a₂)) (-rcDelta a₀ a₁ a₂ a₃ * (J'' * (a₃ * J ξ + a₂) - 2 * a₃ * J' ξ ^ 2) /
      (a₃ * J ξ + a₂) ^ 3) ξ := by
  have hD2 : HasDerivAt (fun u ↦ (a₃ * J u + a₂) ^ 2) (2 * (a₃ * J ξ + a₂) * (a₃ * J' ξ)) ξ := by
    convert ((hJ.self_of_nhds.const_mul a₃).add_const a₂).fun_pow 2 using 1; ring
  convert ((hJ'.const_mul (-rcDelta a₀ a₁ a₂ a₃)).fun_div hD2
    (pow_ne_zero 2 hden.self_of_nhds)).congr_of_eventuallyEq (by
      filter_upwards [hJ, hden] with u hu hdu using (hasDerivAt_mobius hu hdu).deriv) using 1
  field_simp [hden.self_of_nhds]; ring

private theorem mobius_quartic_derivs {s : Set ℝ} (hs_open : IsOpen s)
    {a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ q₄ q₃ q₂ q₁ q₀ : ℝ} (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0)
    (hq : ∀ H : ℝ, mobQ a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ H =
      q₄ * H ^ 4 + q₃ * H ^ 3 + q₂ * H ^ 2 + q₁ * H + q₀)
    (hq' : ∀ H : ℝ, mobQ' a₀ a₁ a₂ a₃ c₄ c₃ c₂ c₁ c₀ H =
      2 * q₄ * H ^ 3 + (3 / 2 : ℝ) * q₃ * H ^ 2 + q₂ * H + (1 / 2 : ℝ) * q₁) {J J' H : ℝ → ℝ}
    (hH_eq : ∀ u, H u = (a₁ * J u + a₀) / (a₃ * J u + a₂)) (hJ_d : ∀ u ∈ s, HasDerivAt J (J' u) u)
    (hJ_ode : ∀ u ∈ s, J' u ^ 2 = c₄ * J u ^ 4 + c₃ * J u ^ 3 + c₂ * J u ^ 2 + c₁ * J u + c₀)
    (hJ'_d : ∀ u ∈ s, HasDerivAt J' (2 * c₄ * J u ^ 3 + (3 / 2 : ℝ) * c₃ * J u ^ 2 + c₂ * J u +
      (1 / 2 : ℝ) * c₁) u) (hden : ∀ u ∈ s, a₃ * J u + a₂ ≠ 0) :
    (∀ u ∈ s, DifferentiableAt ℝ H u) ∧ (∀ u ∈ s, deriv H u ^ 2 = q₄ * H u ^ 4 + q₃ * H u ^ 3 +
      q₂ * H u ^ 2 + q₁ * H u + q₀) ∧ (∀ u ∈ s, HasDerivAt (deriv H) (2 * q₄ * H u ^ 3 +
      (3 / 2 : ℝ) * q₃ * H u ^ 2 + q₂ * H u + (1 / 2 : ℝ) * q₁) u) := by
  have hHfun : H = fun u ↦ (a₁ * J u + a₀) / (a₃ * J u + a₂) := funext hH_eq
  have hHd (u) (hu : u ∈ s) := hHfun ▸ hasDerivAt_mobius (hJ_d u hu) (hden u hu)
  refine ⟨fun u hu ↦ (hHd u hu).differentiableAt, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [(hHd u hu).deriv, (mobius_quartic_and_halfDeriv hΔ (hden u hu) (hJ_ode u hu)).1,
      ← hH_eq u, hq (H u)]
  · have hd2 := hasDerivAt_deriv_mobius a₀ a₁ a₂ a₃ (Filter.eventually_of_mem (hs_open.mem_nhds hu)
      hJ_d) (hJ'_d u hu) (Filter.eventually_of_mem (hs_open.mem_nhds hu) hden)
    rwa [← hHfun, (mobius_quartic_and_halfDeriv hΔ (hden u hu) (hJ_ode u hu)).2 _ rfl,
      ← hH_eq u, hq' (H u)] at hd2

private theorem ellipticSoliton_of_quartic {s : Set ℝ} {u₀ : ℝ} (hs_open : IsOpen s)
    (hs_ord : s.OrdConnected) (hu₀ : u₀ ∈ s) {b : ℝ} (hb : b ^ 2 = 1) {q₄ q₃ q₂ q₁ q₀ x₀ : ℝ}
    {A c₁ lam phi₀ m : ℂ} {lam_r : ℝ} (hx₀ : x₀ ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hlam : lam = (lam_r : ℂ)) (h4 : 4 * A ^ 2 = (q₄ : ℂ)) (h3 : c₁ = (q₃ : ℂ))
    (h2 : 4 * (6 * (b : ℂ) * (x₀ : ℂ) * lam + I * (b : ℂ) * phi₀ - 6 * lam ^ 2 - (x₀ : ℂ) ^ 2) =
      (q₂ : ℂ)) (h1 : 8 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * (b : ℂ) * lam) = (q₁ : ℂ))
    (h0 : -4 * (x₀ : ℂ) ^ 2 = (q₀ : ℂ)) {H_r : ℝ → ℝ} (hHne : ∀ ξ ∈ s, H_r ξ ≠ 0)
    (hHdiff : ∀ ξ ∈ s, DifferentiableAt ℝ H_r ξ) (hHode : ∀ ξ ∈ s, deriv H_r ξ ^ 2 = q₄ *
      H_r ξ ^ 4 + q₃ * H_r ξ ^ 3 + q₂ * H_r ξ ^ 2 + q₁ * H_r ξ + q₀) (hH'' : ∀ ξ ∈ s, HasDerivAt
      (deriv H_r) (2 * q₄ * H_r ξ ^ 3 + (3 / 2 : ℝ) * q₃ * H_r ξ ^ 2 + q₂ * H_r ξ + (1 / 2 : ℝ) *
      q₁) ξ) : ∃ F_r K_im : ℝ → ℝ, F_r u₀ = 0 ∧ (∀ ξ ∈ s, HasDerivAt F_r (H_r ξ) ξ) ∧
      (∀ ξ ∈ s, IsEllipticReductionAt (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀ (toC F_r) (toIC K_im)
        (toC H_r) ξ) ∧ (∀ ξ ∈ s, HasDerivAt (deriv (toC H_r))
        (ellipticQuarticHalfDeriv (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀ (H_r ξ : ℂ)) ξ) ∧
      (∀ x t : ℝ, x + x₀ * t ∈ s → Complex.cosh (A * ((F_r (x + x₀ * t) : ℂ) - (x₀ : ℂ) * t)) ≠
        0 → IsAKNSSolutionAt (b : ℂ) (ellipticP (b : ℂ) x₀ A lam phi₀ m (toC F_r) (toIC K_im)
        (toC H_r)) (ellipticQ (b : ℂ) x₀ A lam phi₀ m (toC F_r) (toIC K_im) (toC H_r)) x t) := by
  let F_r : ℝ → ℝ := fun ξ ↦ ∫ u in u₀..ξ, H_r u
  let K_im : ℝ → ℝ := fun ξ ↦ ∫ u in u₀..ξ, (2 * (lam_r - b * x₀) + 2 * b * x₀ / H_r u)
  have hHc : ContinuousOn H_r s := fun ξ hξ ↦ (hHdiff ξ hξ).continuousAt.continuousWithinAt
  have hFd := hasDerivAt_integral_on hs_open hs_ord hu₀ hHc
  have hKd := hasDerivAt_integral_on hs_open hs_ord hu₀ (g := fun u ↦ 2 * (lam_r - b * x₀) +
    2 * b * x₀ / H_r u) (continuousOn_const.add (continuousOn_const.div hHc hHne))
  have hred (ξ) (hξ : ξ ∈ s) : IsEllipticReductionAt (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀ (toC F_r)
      (toIC K_im) (toC H_r) ξ := by
    rw [isEllipticReductionAt_def]
    refine ⟨ofReal_ne_zero.mpr (hHne ξ hξ), ((deriv H_r ξ : ℝ) : ℂ),
      hasDerivAt_ofReal_comp (hFd ξ hξ), ?_, hasDerivAt_ofReal_comp (hHdiff ξ hξ).hasDerivAt, ?_⟩
    · convert (hasDerivAt_ofReal_comp (hKd ξ hξ)).const_mul I using 1; rw [hlam]; push_cast; ring
    · have hC : ((deriv H_r ξ : ℝ) : ℂ) ^ 2 = ((q₄ * H_r ξ ^ 4 + q₃ * H_r ξ ^ 3 + q₂ * H_r ξ ^ 2 +
          q₁ * H_r ξ + q₀ : ℝ) : ℂ) := mod_cast hHode ξ hξ
      push_cast at hC; rw [h4, h3, h2, h1]; linear_combination hC - h0
  have hH''C (ξ) (hξ : ξ ∈ s) : HasDerivAt (deriv (toC H_r))
      (ellipticQuarticHalfDeriv (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀ (H_r ξ : ℂ)) ξ := by
    refine ((hasDerivAt_ofReal_comp (hH'' ξ hξ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (hs_open.mem_nhds hξ) fun v hv ↦
        (hasDerivAt_ofReal_comp (hHdiff v hv).hasDerivAt).deriv)).congr_deriv ?_
    rw [ellipticQuarticHalfDeriv_def]; push_cast; rw [← h4, ← h3, ← h2, ← h1]; ring
  exact ⟨F_r, K_im, intervalIntegral.integral_same, hFd, hred, hH''C, fun x t hxt hcosh ↦
    ellipticSoliton_isAKNSSolutionAt (by exact_mod_cast hb) (ofReal_ne_zero.mpr hx₀) hA hm
      (Filter.eventually_of_mem (hs_open.mem_nhds hxt) hred)
      (Filter.eventually_of_mem (hs_open.mem_nhds hxt) hH''C) hcosh⟩

private theorem ellipticSoliton_nls_of_real {s : Set ℝ} {u₀ : ℝ} (hs_open : IsOpen s)
    (hs_ord : s.OrdConnected) (hu₀ : u₀ ∈ s) {q₄ q₃ q₂ q₁ q₀ x₀ A c₁ m lam phi₀_im : ℝ}
    (hx₀ : x₀ ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0) (hreal : A ^ 4 * x₀ ^ 2 = m ^ 2)
    (h4 : 4 * A ^ 2 = q₄) (h3 : c₁ = q₃) (h2 : 4 * (6 * x₀ * lam - phi₀_im - 6 * lam ^ 2 -
      x₀ ^ 2) = q₂) (h1 : 8 * x₀ * (x₀ - 2 * lam) = q₁) (h0 : -4 * x₀ ^ 2 = q₀) {H_r : ℝ → ℝ}
    (hHne : ∀ ξ ∈ s, H_r ξ ≠ 0) (hHdiff : ∀ ξ ∈ s, DifferentiableAt ℝ H_r ξ) (hHode : ∀ ξ ∈ s,
      deriv H_r ξ ^ 2 = q₄ * H_r ξ ^ 4 + q₃ * H_r ξ ^ 3 + q₂ * H_r ξ ^ 2 + q₁ * H_r ξ + q₀)
    (hH'' : ∀ ξ ∈ s, HasDerivAt (deriv H_r) (2 * q₄ * H_r ξ ^ 3 + (3 / 2 : ℝ) * q₃ * H_r ξ ^ 2 +
      q₂ * H_r ξ + (1 / 2 : ℝ) * q₁) ξ) : ∃ F_r K_im : ℝ → ℝ, (∀ ξ ∈ s, HasDerivAt F_r (H_r ξ) ξ) ∧
      (∀ ξ ∈ s, IsEllipticReductionAt 1 (x₀ : ℂ) (A : ℂ) (c₁ : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
        (toC F_r) (toIC K_im) (toC H_r) ξ) ∧ (∀ x t : ℝ, x + x₀ * t ∈ s → IsAKNSSolutionAt 1
        (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (toC F_r) (toIC K_im)
        (toC H_r)) (ellipticQ 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (toC F_r)
        (toIC K_im) (toC H_r)) x t) ∧ (∀ x t : ℝ, x + x₀ * t ∈ s → IsNLSSolutionAt 1 (ellipticP 1
        x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (toC F_r) (toIC K_im) (toC H_r)) x t) := by
  rcases ellipticSoliton_of_quartic hs_open hs_ord hu₀ (b := 1) (by norm_num) (q₄ := q₄) (q₃ := q₃)
      (q₂ := q₂) (q₁ := q₁) (q₀ := q₀) (x₀ := x₀) (A := (A : ℂ)) (c₁ := (c₁ : ℂ))
      (lam := (lam : ℂ)) (phi₀ := I * (phi₀_im : ℂ)) (m := (m : ℂ)) (lam_r := lam) hx₀
      (ofReal_ne_zero.mpr hA) (ofReal_ne_zero.mpr hm) rfl (by exact_mod_cast h4)
      (by exact_mod_cast h3) (by
        rw [← show ((4 * (6 * x₀ * lam - phi₀_im - 6 * lam ^ 2 - x₀ ^ 2) : ℝ) : ℂ) = (q₂ : ℂ) from
          by exact_mod_cast h2]; push_cast; linear_combination 4 * (phi₀_im : ℂ) * I_sq) (by
        rw [← (mod_cast h1 : ((8 * x₀ * (x₀ - 2 * lam) : ℝ) : ℂ) = q₁)]; push_cast; ring)
      (by exact_mod_cast h0) hHne hHdiff hHode hH'' with ⟨F_r, K_im, -, hF, hred, hH''C, hakns⟩
  refine ⟨F_r, K_im, hF, by simpa using hred, fun x t hxt ↦ by simpa using hakns x t hxt (by
    rw [← ofReal_mul, ← ofReal_sub, ← ofReal_mul, ← ofReal_cosh]
    exact ofReal_ne_zero.mpr (Real.cosh_pos _).ne'), fun x t hxt ↦ ellipticSoliton_isNLSSolutionAt
      hx₀ hA hm hreal (Filter.eventually_of_mem (hs_open.mem_nhds hxt) (by simpa using hred))
      (Filter.eventually_of_mem (hs_open.mem_nhds hxt) (by simpa using hH''C))⟩

/-! ### Part 1: Focusing NLS and AKNS Counterexamples via `J = jacobiSn` -/

/-- Explicit Jacobi `sn` Möbius wave `H(ξ) = (a₁ sn(d ξ, k) + a₀) / (a₃ sn(d ξ, k) + a₂)`. -/
noncomputable def jacobiSnWaveH (a₀ a₁ a₂ a₃ d k : ℝ) (ξ : ℝ) : ℝ :=
  (a₁ * jacobiSn k (d * ξ) + a₀) / (a₃ * jacobiSn k (d * ξ) + a₂)
theorem jacobiSnWaveH_def (a₀ a₁ a₂ a₃ d k ξ : ℝ) : jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ =
    (a₁ * jacobiSn k (d * ξ) + a₀) / (a₃ * jacobiSn k (d * ξ) + a₂) := by rfl

/-- Explicit derivative of the Jacobi `sn` elliptic wave `jacobiSnWaveH`. -/
theorem hasDerivAt_jacobiSnWaveH {a₀ a₁ a₂ a₃ d k ξ : ℝ} (hk : k ^ 2 < 1)
    (hden : a₃ * jacobiSn k (d * ξ) + a₂ ≠ 0) : HasDerivAt (jacobiSnWaveH a₀ a₁ a₂ a₃ d k)
    (-d * rcDelta a₀ a₁ a₂ a₃ * jacobiCn k (d * ξ) * jacobiDn k (d * ξ) /
      (a₃ * jacobiSn k (d * ξ) + a₂) ^ 2) ξ := by
  convert hasDerivAt_mobius (hasDerivAt_scale (hasDerivAt_jacobiSn hk (d * ξ))) hden using 1
  · exact funext fun u ↦ (jacobiSnWaveH_def a₀ a₁ a₂ a₃ d k u).symm
  · ring

private theorem jacobiSn_abs_le_one (k u : ℝ) : |jacobiSn k u| ≤ 1 := abs_le.mpr (by
  have := jacobiSn_sq_add_jacobiCn_sq k u; constructor <;> nlinarith [sq_nonneg (jacobiCn k u)])

private theorem jacobiSn_ode_setup (d k u : ℝ) (hk : k ^ 2 < 1) :
    HasDerivAt (fun v ↦ jacobiSn k (d * v)) (d * jacobiCn k (d * u) * jacobiDn k (d * u)) u ∧
    (d * jacobiCn k (d * u) * jacobiDn k (d * u)) ^ 2 = d ^ 2 * k ^ 2 * jacobiSn k (d * u) ^ 4 +
      0 * jacobiSn k (d * u) ^ 3 + (-d ^ 2 * (1 + k ^ 2)) * jacobiSn k (d * u) ^ 2 +
      0 * jacobiSn k (d * u) + d ^ 2 ∧
    HasDerivAt (fun v ↦ d * jacobiCn k (d * v) * jacobiDn k (d * v)) (2 * (d ^ 2 * k ^ 2) *
      jacobiSn k (d * u) ^ 3 + (3 / 2 : ℝ) * 0 * jacobiSn k (d * u) ^ 2 + (-d ^ 2 * (1 + k ^ 2)) *
      jacobiSn k (d * u) + (1 / 2 : ℝ) * 0) u := by
  have hcn2 : jacobiCn k (d * u) ^ 2 = 1 - jacobiSn k (d * u) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (d * u)]
  have hdn2 := jacobiDn_sq (le_of_lt hk) (d * u)
  refine ⟨(hasDerivAt_scale (hasDerivAt_jacobiSn hk (d * u))).congr_deriv (by ring),
    by rw [mul_pow, mul_pow, hcn2, hdn2]; ring, (((hasDerivAt_scale (hasDerivAt_jacobiCn hk
      (d * u))).const_mul d).mul (hasDerivAt_scale (hasDerivAt_jacobiDn hk
      (d * u)))).congr_deriv (by
      linear_combination -d ^ 2 * jacobiSn k (d * u) * (hdn2 + k ^ 2 * hcn2))⟩

/-- The Jacobi `sn` Möbius wave satisfies the real quartic ODE `(H')² = Q(H)`. -/
theorem jacobiSnWaveH_satisfies_quartic {a₀ a₁ a₂ a₃ d k ξ : ℝ} (hk : k ^ 2 < 1)
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hden : a₃ * jacobiSn k (d * ξ) + a₂ ≠ 0) :
    let H := jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ
    deriv (jacobiSnWaveH a₀ a₁ a₂ a₃ d k) ξ ^ 2 = (d ^ 2 * k ^ 2 * (a₀ - a₂ * H) ^ 4 -
      d ^ 2 * (1 + k ^ 2) * (a₀ - a₂ * H) ^ 2 * (a₃ * H - a₁) ^ 2 + d ^ 2 * (a₃ * H - a₁) ^ 4) /
      rcDelta a₀ a₁ a₂ a₃ ^ 2 := by
  rw [(hasDerivAt_jacobiSnWaveH (a₀ := a₀) (a₁ := a₁) hk hden).deriv]
  have hq := (mobius_quartic_and_halfDeriv (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
    hΔ hden (jacobiSn_ode_setup d k ξ hk).2.1).1
  dsimp only [mobQ] at hq; rw [← jacobiSnWaveH_def] at hq
  rw [show -d * rcDelta a₀ a₁ a₂ a₃ * jacobiCn k (d * ξ) * jacobiDn k (d * ξ) =
    -rcDelta a₀ a₁ a₂ a₃ * (d * jacobiCn k (d * ξ) * jacobiDn k (d * ξ)) by ring, hq]; ring

/-- Second derivative of `jacobiSnWaveH` matches the half-derivative of the quartic ODE. -/
theorem hasDerivAt_jacobiSnWaveH_deriv {a₀ a₁ a₂ a₃ d k ξ : ℝ} (hk : k ^ 2 < 1)
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hden : a₃ * jacobiSn k (d * ξ) + a₂ ≠ 0) :
    let H := jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ
    HasDerivAt (deriv (jacobiSnWaveH a₀ a₁ a₂ a₃ d k)) ((-2 * d ^ 2 * k ^ 2 * a₂ *
      (a₀ - a₂ * H) ^ 3 + d ^ 2 * (1 + k ^ 2) * (a₂ * (a₀ - a₂ * H) * (a₃ * H - a₁) ^ 2 -
      a₃ * (a₀ - a₂ * H) ^ 2 * (a₃ * H - a₁)) + 2 * d ^ 2 * a₃ * (a₃ * H - a₁) ^ 3) /
      rcDelta a₀ a₁ a₂ a₃ ^ 2) ξ := by
  have hd2 := hasDerivAt_deriv_mobius a₀ a₁ a₂ a₃
    (Filter.Eventually.of_forall fun u ↦ (jacobiSn_ode_setup d k u hk).1)
    (jacobiSn_ode_setup d k ξ hk).2.2 (((continuous_const.mul ((continuous_jacobiSn k).comp
      (continuous_const.mul continuous_id))).add continuous_const).continuousAt.eventually_ne hden)
  rw [show (fun u ↦ (a₁ * jacobiSn k (d * u) + a₀) / (a₃ * jacobiSn k (d * u) + a₂)) =
    jacobiSnWaveH a₀ a₁ a₂ a₃ d k from funext fun u ↦ (jacobiSnWaveH_def _ _ _ _ _ _ u).symm]
    at hd2
  refine hd2.congr_deriv ?_
  have hq2 := (mobius_quartic_and_halfDeriv (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
    hΔ hden (jacobiSn_ode_setup d k ξ hk).2.1).2 _ rfl
  dsimp only [mobQ'] at hq2; rw [hq2, ← jacobiSnWaveH_def]; ring

/-- General focusing NLS soliton theorem for the Jacobi `sn` Möbius wave `jacobiSnWaveH`. -/
theorem jacobiSnWaveH_isNLSSolutionAt {a₀ a₁ a₂ a₃ d k x₀ A m : ℝ}
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hx₀ : x₀ ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hreal : A ^ 4 * x₀ ^ 2 = m ^ 2) (hk : k ^ 2 < 1) (h4 : 4 * A ^ 2 = (d ^ 2 * k ^ 2 * a₂ ^ 4 -
      d ^ 2 * (1 + k ^ 2) * a₂ ^ 2 * a₃ ^ 2 + d ^ 2 * a₃ ^ 4) / rcDelta a₀ a₁ a₂ a₃ ^ 2)
    (h0 : -4 * x₀ ^ 2 = (d ^ 2 * k ^ 2 * a₀ ^ 4 - d ^ 2 * (1 + k ^ 2) * a₀ ^ 2 * a₁ ^ 2 +
      d ^ 2 * a₁ ^ 4) / rcDelta a₀ a₁ a₂ a₃ ^ 2) (hden : ∀ ξ : ℝ, a₃ * jacobiSn k (d * ξ) + a₂ ≠ 0)
    (hHne : ∀ ξ : ℝ, jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ ≠ 0) :
    ∃ c₁ lam phi₀_im : ℝ, ∃ F_r K_im : ℝ → ℝ,
      (∀ ξ : ℝ, HasDerivAt F_r (jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ) ξ) ∧
      (∀ ξ : ℝ, IsEllipticReductionAt 1 (x₀ : ℂ) (A : ℂ) (c₁ : ℂ) (lam : ℂ)
        (I * (phi₀_im : ℂ)) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
        (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)) ξ) ∧
      (∀ x t : ℝ, IsAKNSSolutionAt 1 (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
          (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)))
        (ellipticQ 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (fun u ↦ (F_r u : ℂ))
          (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t) ∧
      (∀ x t : ℝ, IsNLSSolutionAt 1 (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
          (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t) := by
  let Δ := rcDelta a₀ a₁ a₂ a₃
  let q₃ := (-4 * d ^ 2 * k ^ 2 * a₀ * a₂ ^ 3 + 2 * d ^ 2 * (1 + k ^ 2) * (a₀ * a₂ * a₃ ^ 2 +
    a₁ * a₂ ^ 2 * a₃) - 4 * d ^ 2 * a₁ * a₃ ^ 3) / Δ ^ 2
  let q₂ := (6 * d ^ 2 * k ^ 2 * a₀ ^ 2 * a₂ ^ 2 - d ^ 2 * (1 + k ^ 2) * (a₀ ^ 2 * a₃ ^ 2 +
    4 * a₀ * a₁ * a₂ * a₃ + a₁ ^ 2 * a₂ ^ 2) + 6 * d ^ 2 * a₁ ^ 2 * a₃ ^ 2) / Δ ^ 2
  let q₁ := (-4 * d ^ 2 * k ^ 2 * a₀ ^ 3 * a₂ + 2 * d ^ 2 * (1 + k ^ 2) * (a₀ ^ 2 * a₁ * a₃ +
    a₀ * a₁ ^ 2 * a₂) - 4 * d ^ 2 * a₁ ^ 3 * a₃) / Δ ^ 2
  let lam := (8 * x₀ ^ 2 - q₁) / (16 * x₀)
  let phi₀_im := 6 * x₀ * lam - 6 * lam ^ 2 - x₀ ^ 2 - q₂ / 4
  rcases ellipticSoliton_nls_of_real isOpen_univ Set.ordConnected_univ (Set.mem_univ 0)
      (q₄ := 4 * A ^ 2) (q₃ := q₃) (q₂ := q₂) (q₁ := q₁) (q₀ := -4 * x₀ ^ 2) (x₀ := x₀) (A := A)
      (c₁ := q₃) (m := m) (lam := lam) (phi₀_im := phi₀_im) (H_r := jacobiSnWaveH a₀ a₁ a₂ a₃ d k)
      hx₀ hA hm hreal rfl rfl (by dsimp only [phi₀_im]; ring) (by
        dsimp only [lam]; field_simp [hx₀]; ring) rfl (fun ξ _ ↦ hHne ξ) (fun ξ _ ↦
          (hasDerivAt_jacobiSnWaveH hk (hden ξ)).differentiableAt) (fun ξ _ ↦ by
            rw [jacobiSnWaveH_satisfies_quartic hk hΔ (hden ξ), h4, h0]
            dsimp only [q₃, q₂, q₁, Δ]; ring) (fun ξ _ ↦ (hasDerivAt_jacobiSnWaveH_deriv hk hΔ
              (hden ξ)).congr_deriv (by rw [h4]; dsimp only [q₃, q₂, q₁, Δ]; ring)) with
    ⟨F_r, K_im, hF, hred, hakns, hnls⟩
  exact ⟨q₃, lam, phi₀_im, F_r, K_im, fun ξ ↦ hF ξ (Set.mem_univ _), fun ξ ↦ hred ξ
    (Set.mem_univ _), fun x t ↦ hakns x t (Set.mem_univ _), fun x t ↦ hnls x t (Set.mem_univ _)⟩

/-- Counterexample refuting the `NLSE.tex:198` claim that `J = sn(d ξ, k)` is not permissible
for the focusing NLS equation (`eq:nls`). -/
theorem ellipticWave_sn_nls_counterexample :
    let a₀ : ℝ := 17; let a₁ : ℝ := 5; let a₂ : ℝ := 26; let a₃ : ℝ := 1
    let d : ℝ := 23; let k : ℝ := 1 / 23; let A : ℝ := 315 / 226; let x₀ : ℝ := 924 / 113
    let m : ℝ := A ^ 2 * x₀; let n : ℝ := 2 * x₀ * A; let c₁ : ℝ := 2845572 / 12769
    let lam : ℝ := -2670 / 791; let phi₀_im : ℝ := -34563793 / 625681
    ∃ F_r K_im : ℝ → ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
      rcDelta a₀ a₁ a₂ a₃ ≠ 0 ∧ d ≠ 0 ∧ x₀ ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧
      A ^ 4 * x₀ ^ 2 - 1 * m ^ 2 = 0 ∧ (∀ ξ : ℝ, 0 < jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ) ∧
      jacobiSnWaveH a₀ a₁ a₂ a₃ d k 0 ≠ jacobiSnWaveH a₀ a₁ a₂ a₃ d k (legendreK k / d) ∧
      (∀ ξ : ℝ, HasDerivAt F_r (jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ) ξ) ∧
      (∀ ξ : ℝ, IsEllipticReductionAt 1 (x₀ : ℂ) (A : ℂ) (c₁ : ℂ) (lam : ℂ)
        (I * (phi₀_im : ℂ)) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
        (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)) ξ) ∧
      (∀ x t : ℝ, IsAKNSSolutionAt 1 (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
          (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)))
        (ellipticQ 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (fun u ↦ (F_r u : ℂ))
          (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t) ∧
      (∀ x t : ℝ, IsNLSSolutionAt 1 (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
          (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiSnWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t) := by
  intro a₀ a₁ a₂ a₃ d k A x₀ m n c₁ lam phi₀_im
  have hk : k ^ 2 < 1 := by dsimp only [k]; norm_num
  have hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0 := by rw [rcDelta_def]; norm_num
  have hden (ξ : ℝ) : a₃ * jacobiSn k (d * ξ) + a₂ ≠ 0 := by
    have := abs_le.mp (jacobiSn_abs_le_one k (d * ξ)); dsimp only [a₃, a₂]; linarith
  have hpos (ξ : ℝ) : 0 < jacobiSnWaveH a₀ a₁ a₂ a₃ d k ξ := by
    have := abs_le.mp (jacobiSn_abs_le_one k (d * ξ)); rw [jacobiSnWaveH_def]
    dsimp only [a₀, a₁, a₂, a₃]; exact div_pos (by linarith) (by linarith)
  rcases ellipticSoliton_nls_of_real isOpen_univ Set.ordConnected_univ (Set.mem_univ 0)
      (q₄ := 99225 / 12769) (q₃ := 2845572 / 12769) (q₂ := -12543836 / 12769)
      (q₁ := 12469248 / 12769) (q₀ := -3415104 / 12769) (x₀ := x₀) (A := A) (c₁ := c₁) (m := m)
      (lam := lam) (phi₀_im := phi₀_im) (H_r := jacobiSnWaveH a₀ a₁ a₂ a₃ d k) (by norm_num)
      (by norm_num) (by dsimp only [m, A, x₀]; norm_num) (by dsimp only [m, A, x₀]; ring)
      (by dsimp only [A]; norm_num) rfl (by dsimp only [x₀, lam, phi₀_im]; norm_num)
      (by dsimp only [x₀, lam]; norm_num) (by dsimp only [x₀]; norm_num) (fun ξ _ ↦ (hpos ξ).ne')
      (fun ξ _ ↦ (hasDerivAt_jacobiSnWaveH hk (hden ξ)).differentiableAt) (fun ξ _ ↦ by
        rw [jacobiSnWaveH_satisfies_quartic hk hΔ (hden ξ), rcDelta_def]
        dsimp only [a₀, a₁, a₂, a₃, d, k]; ring) (fun ξ _ ↦
          (hasDerivAt_jacobiSnWaveH_deriv hk hΔ (hden ξ)).congr_deriv (by
            rw [rcDelta_def]; dsimp only [a₀, a₁, a₂, a₃, d, k]; ring)) with
      ⟨F_r, K_im, hF, hred, hakns, hnls⟩
  refine ⟨F_r, K_im, by dsimp only [k]; norm_num, hk, by norm_num, by norm_num, by norm_num,
    by norm_num, hΔ, by norm_num, by norm_num, by norm_num, by dsimp only [m, A, x₀]; norm_num,
    by dsimp only [n, x₀, A]; norm_num, by dsimp only [m, A, x₀]; ring, hpos, ?_, fun ξ ↦ hF ξ
      (Set.mem_univ _), fun ξ ↦ hred ξ (Set.mem_univ _), fun x t ↦ hakns x t (Set.mem_univ _),
    fun x t ↦ hnls x t (Set.mem_univ _)⟩
  rw [jacobiSnWaveH_def, jacobiSnWaveH_def, mul_zero, jacobiSn_zero, mul_div_cancel₀ _
    (by dsimp only [d]; norm_num), jacobiSn_legendreK hk]; dsimp only [a₀, a₁, a₂, a₃]; norm_num

/-! ### Part 2: Focusing NLS Counterexample via `J = PeriodPair.weierstrassP` -/

/-- Explicit Weierstrass `℘` wave `H(ξ) = (a₁ Re(℘(d ξ; L)) + a₀) / (a₃ Re(℘(d ξ; L)) + a₂)`. -/
noncomputable def weierstrassWaveH (L : PeriodPair) (a₀ a₁ a₂ a₃ d : ℝ) (ξ : ℝ) : ℝ :=
  (a₁ * (L.weierstrassP ((d * ξ : ℝ) : ℂ)).re + a₀) /
    (a₃ * (L.weierstrassP ((d * ξ : ℝ) : ℂ)).re + a₂)
theorem weierstrassWaveH_def (L : PeriodPair) (a₀ a₁ a₂ a₃ d ξ : ℝ) :
    weierstrassWaveH L a₀ a₁ a₂ a₃ d ξ = (a₁ * (L.weierstrassP ((d * ξ : ℝ) : ℂ)).re + a₀) /
      (a₃ * (L.weierstrassP ((d * ξ : ℝ) : ℂ)).re + a₂) := by rfl

private theorem real_Ioo_notMem_lattice_I {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (u : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem; rcases PeriodPair.mem_lattice.mp hmem with ⟨m, n, hmn⟩
  rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_I,
    mul_one] at hmn
  have hm0 : m = 0 := by simpa using congrArg Complex.im hmn
  have hre : u = n := by simpa [hm0] using (congrArg Complex.re hmn).symm
  have : (0 : ℤ) < n := Int.cast_pos.mp (hre ▸ hu0)
  have : n < 1 := Int.cast_lt.mp (by exact_mod_cast hre ▸ hu1); omega

private theorem im_eq_zero_of_hasSum_conj {f : (Fin 2 → ℤ) → ℂ} {w : ℂ} (hs : HasSum f w)
    (hconj : ∀ y : Fin 2 → ℤ, f ![(-y 0), y 1] = starRingEnd ℂ (f y)) : w.im = 0 := by
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := ⟨fun y ↦ ![(-y 0), y 1], fun y ↦ ![(-y 0), y 1],
    fun y ↦ by ext i; fin_cases i <;> simp, fun y ↦ by ext i; fin_cases i <;> simp⟩
  have hs1 : HasSum (fun y ↦ (f y).im) w.im := Complex.imCLM.hasSum hs
  have hsum0 : HasSum (fun _ : Fin 2 → ℤ ↦ (0 : ℝ)) (w.im + w.im) := by
    convert hs1.add (e.hasSum_iff.mpr hs1) using 2 with y
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hconj y, Complex.conj_im]; ring
  linarith [hsum0.unique hasSum_zero]

private theorem weierstrassP_I_im_eq_zero (u : ℝ) :
    (UpperHalfPlane.I.periodPair.weierstrassP (u : ℂ)).im = 0 := by
  refine im_eq_zero_of_hasSum_conj (UpperHalfPlane.hasSum_weierstrassP_periodPair .I (u : ℂ))
    fun y ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, UpperHalfPlane.coe_I, map_sub, map_div₀,
    map_one, map_pow, map_add, map_mul, conj_ofReal, conj_I, Int.cast_neg, map_intCast]; ring

private theorem derivWeierstrassP_I_im_eq_zero (u : ℝ) :
    (UpperHalfPlane.I.periodPair.derivWeierstrassP (u : ℂ)).im = 0 := by
  refine im_eq_zero_of_hasSum_conj (UpperHalfPlane.hasSum_derivWeierstrassP_periodPair .I (u : ℂ))
    fun y ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, UpperHalfPlane.coe_I, map_div₀, map_neg,
    map_ofNat, map_pow, map_sub, map_add, map_mul, conj_ofReal, conj_I, Int.cast_neg,
    map_intCast]; ring

private theorem g3_I_eq_zero : UpperHalfPlane.I.periodPair.g₃ = 0 := by
  have hg := (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq
    UpperHalfPlane.lattice_I_smul_periodPair_I).2
  rw [PeriodPair.g₃_smul, show ((Units.mk0 Complex.I I_ne_zero : ℂˣ) : ℂ) ^ 6 = -1 by
    rw [Units.val_mk0, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, I_sq]; norm_num] at hg
  rw [div_neg, div_one] at hg; linear_combination -(1 / 2 : ℂ) * hg

private theorem exists_pos_Ioo_weierstrassP_re_gt (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u ∈ Set.Ioo (0 : ℝ) δ, M < (UpperHalfPlane.I.periodPair.weierstrassP (u : ℂ)).re := by
  let L := UpperHalfPlane.I.periodPair
  have hcont : ContinuousAt (fun u : ℝ ↦ (L.weierstrassPExcept 0 (u : ℂ)).re) 0 :=
    reCLM.continuous.continuousAt.comp ((L.analyticAt_weierstrassPExcept 0).continuousAt.comp_of_eq
      continuous_ofReal.continuousAt rfl)
  rcases Metric.eventually_nhds_iff.mp (hcont.eventually (Ioo_mem_nhds (by
    simp [L.weierstrassPExcept_zero] : (-1 : ℝ) < _) (by simp [L.weierstrassPExcept_zero] :
      _ < (1 : ℝ)))) with ⟨δ₀, hδ₀, hbd⟩
  let B := max M 0 + 2; have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨min (min δ₀ 1) (1 / Real.sqrt B), lt_min (lt_min hδ₀ one_pos)
    (div_pos one_pos (Real.sqrt_pos.mpr hB)), le_trans (min_le_left _ _) (min_le_right _ _),
    fun u ⟨hu0, huδ⟩ ↦ ?_⟩
  have h2 : u ^ 2 < 1 / B := by
    have := lt_of_lt_of_le huδ (min_le_right _ _)
    rw [← Real.sq_sqrt hB.le, ← one_pow 2, ← div_pow]; nlinarith
  have hinv : B < 1 / u ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hu0)).mpr
    (by simpa [mul_comm] using (lt_div_iff₀ hB).mp h2)
  have hre : (L.weierstrassP (u : ℂ)).re = (L.weierstrassPExcept 0 (u : ℂ)).re + 1 / u ^ 2 := by
    have hdef := L.weierstrassPExcept_def (0 : L.lattice) (u : ℂ)
    simp only [Submodule.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, sub_zero, zero_sub] at hdef
    rw [show L.weierstrassP (u : ℂ) = L.weierstrassPExcept 0 (u : ℂ) + 1 / (u : ℂ) ^ 2 by
      linear_combination -hdef, add_re]; simp [← ofReal_pow]
  have hdist : dist u 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact lt_of_lt_of_le huδ (le_trans (min_le_left _ _) (min_le_left _ _))
  linarith [(hbd hdist).1, le_max_left M 0]

private theorem g2_I_im_eq_zero_and_re_ne_zero :
    UpperHalfPlane.I.periodPair.g₂.im = 0 ∧ UpperHalfPlane.I.periodPair.g₂.re ≠ 0 := by
  let L := UpperHalfPlane.I.periodPair
  rcases exists_pos_Ioo_weierstrassP_re_gt 1 with ⟨δ, hδ, hδ1, hgt⟩
  have hsq := L.derivWeierstrassP_sq ((δ / 2 : ℝ) : ℂ)
    (real_Ioo_notMem_lattice_I (by linarith) (by linarith))
  set p := (L.weierstrassP ((δ / 2 : ℝ) : ℂ)).re
  rw [g3_I_eq_zero, sub_zero, (Complex.ext rfl (weierstrassP_I_im_eq_zero _) : L.weierstrassP _ =
    p), (Complex.ext rfl (derivWeierstrassP_I_im_eq_zero _) : L.derivWeierstrassP _ =
    ((L.derivWeierstrassP ((δ / 2 : ℝ) : ℂ)).re : ℂ))] at hsq
  have him := congrArg Complex.im hsq
  simp only [← ofReal_pow, sub_im, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
    zero_mul, add_zero, zero_sub] at him
  have him0 : L.g₂.im = 0 := (mul_eq_zero.mp (by linarith : L.g₂.im * p = 0)).resolve_right
    (by linarith [hgt (δ / 2) ⟨by linarith, by linarith⟩])
  refine ⟨him0, fun hre0 ↦ L.weierstrassCurve_Δ_ne_zero ?_⟩
  rw [L.weierstrassCurve_Δ, (Complex.ext hre0 him0 : L.g₂ = 0), g3_I_eq_zero]; norm_num

private theorem weierstrassP_I_ode {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let L := UpperHalfPlane.I.periodPair
    (L.derivWeierstrassP (u : ℂ)).re ^ 2 =
      4 * (L.weierstrassP (u : ℂ)).re ^ 3 - L.g₂.re * (L.weierstrassP (u : ℂ)).re := by
  intro L; have hsq := L.derivWeierstrassP_sq (u : ℂ) (real_Ioo_notMem_lattice_I hu0 hu1)
  rw [g3_I_eq_zero, sub_zero, (Complex.ext rfl g2_I_im_eq_zero_and_re_ne_zero.1 : L.g₂ =
    (L.g₂.re : ℂ)), (Complex.ext rfl (weierstrassP_I_im_eq_zero u) : L.weierstrassP (u : ℂ) =
    ((L.weierstrassP (u : ℂ)).re : ℂ)), (Complex.ext rfl (derivWeierstrassP_I_im_eq_zero u) :
    L.derivWeierstrassP (u : ℂ) = ((L.derivWeierstrassP (u : ℂ)).re : ℂ))] at hsq
  exact_mod_cast congrArg Complex.re hsq

private theorem hasDerivAt_weierstrassP_I_re {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun v : ℝ ↦ (UpperHalfPlane.I.periodPair.weierstrassP (v : ℂ)).re)
      (UpperHalfPlane.I.periodPair.derivWeierstrassP (u : ℂ)).re u := by
  let L := UpperHalfPlane.I.periodPair
  have hderiv : HasDerivAt L.weierstrassP (L.derivWeierstrassP (u : ℂ)) (u : ℂ) := by
    rw [← L.deriv_weierstrassP]; exact (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds (real_Ioo_notMem_lattice_I hu0 hu1))).hasDerivAt
  simpa only [Function.comp_def, reCLM_apply] using
    reCLM.hasFDerivAt.comp_hasDerivAt u hderiv.comp_ofReal

private theorem hasDerivAt_derivWeierstrassP_I_re {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hdp_ne : (UpperHalfPlane.I.periodPair.derivWeierstrassP (u : ℂ)).re ≠ 0) :
    let L := UpperHalfPlane.I.periodPair
    HasDerivAt (fun v : ℝ ↦ (L.derivWeierstrassP (v : ℂ)).re)
      (6 * (L.weierstrassP (u : ℂ)).re ^ 2 - L.g₂.re / 2) u := by
  intro L; let J : ℝ → ℝ := fun v ↦ (L.weierstrassP (v : ℂ)).re
  let J' : ℝ → ℝ := fun v ↦ (L.derivWeierstrassP (v : ℂ)).re
  have hJ'_diff : DifferentiableAt ℝ J' u := reCLM.differentiableAt.comp u
    (L.differentiableOn_derivWeierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds
      (real_Ioo_notMem_lattice_I hu0 hu1))).hasDerivAt.comp_ofReal.differentiableAt
  have hode : (fun v ↦ J' v ^ 2) =ᶠ[nhds u] (fun v ↦ 4 * J v ^ 3 - L.g₂.re * J v) := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv using weierstrassP_I_ode hv.1 hv.2
  have hJu := hasDerivAt_weierstrassP_I_re hu0 hu1
  have h_eq : 2 * J' u * deriv J' u = 2 * J' u * (6 * J u ^ 2 - L.g₂.re / 2) := by
    linear_combination (hJ'_diff.hasDerivAt.fun_pow 2).unique
      ((((hJu.fun_pow 3).const_mul 4).fun_sub (hJu.const_mul L.g₂.re)).congr_of_eventuallyEq
        hode)
  rw [← mul_left_cancel₀ (mul_ne_zero two_ne_zero hdp_ne) h_eq]; exact hJ'_diff.hasDerivAt

/-- Counterexample refuting the `NLSE.tex:198` claim that `J = ℘(d ξ; g₂, g₃)` is not
permissible for the focusing NLS equation (`eq:nls`). -/
theorem ellipticWave_weierstrassP_nls_counterexample :
    ∃ (L : PeriodPair) (a₀ a₁ a₂ a₃ d x₀ A c₁ m n lam phi₀_im ξ₁ ξ₂ : ℝ) (F_r K_im : ℝ → ℝ),
      ξ₁ < ξ₂ ∧ L.g₂.im = 0 ∧ L.g₃ = 0 ∧ a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
      rcDelta a₀ a₁ a₂ a₃ ≠ 0 ∧ d ≠ 0 ∧ x₀ ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧ n = 2 * x₀ * A ∧
      A ^ 4 * x₀ ^ 2 - 1 * m ^ 2 = 0 ∧
      (∀ ξ ∈ Set.Ioo ξ₁ ξ₂, ((d * ξ : ℝ) : ℂ) ∉ L.lattice ∧
        (L.weierstrassP ((d * ξ : ℝ) : ℂ)).im = 0 ∧
        0 < weierstrassWaveH L a₀ a₁ a₂ a₃ d ξ) ∧
      (∃ ξa ∈ Set.Ioo ξ₁ ξ₂, ∃ ξb ∈ Set.Ioo ξ₁ ξ₂,
        weierstrassWaveH L a₀ a₁ a₂ a₃ d ξa ≠ weierstrassWaveH L a₀ a₁ a₂ a₃ d ξb) ∧
      (∀ ξ ∈ Set.Ioo ξ₁ ξ₂, HasDerivAt F_r (weierstrassWaveH L a₀ a₁ a₂ a₃ d ξ) ξ) ∧
      (∀ ξ ∈ Set.Ioo ξ₁ ξ₂, IsEllipticReductionAt 1 (x₀ : ℂ) (A : ℂ) (c₁ : ℂ) (lam : ℂ)
        (I * (phi₀_im : ℂ)) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
        (fun u ↦ (weierstrassWaveH L a₀ a₁ a₂ a₃ d u : ℂ)) ξ) ∧
      (∃ x t : ℝ, x + x₀ * t ∈ Set.Ioo ξ₁ ξ₂) ∧
      (∀ x t : ℝ, x + x₀ * t ∈ Set.Ioo ξ₁ ξ₂ → IsAKNSSolutionAt 1 (ellipticP 1 x₀ (A : ℂ)
        (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
        (fun u ↦ (weierstrassWaveH L a₀ a₁ a₂ a₃ d u : ℂ))) (ellipticQ 1 x₀ (A : ℂ) (lam : ℂ)
        (I * (phi₀_im : ℂ)) (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
        (fun u ↦ (weierstrassWaveH L a₀ a₁ a₂ a₃ d u : ℂ))) x t) ∧
      (∀ x t : ℝ, x + x₀ * t ∈ Set.Ioo ξ₁ ξ₂ → IsNLSSolutionAt 1 (ellipticP 1 x₀ (A : ℂ)
        (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ) (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
        (fun u ↦ (weierstrassWaveH L a₀ a₁ a₂ a₃ d u : ℂ))) x t) := by
  let L := UpperHalfPlane.I.periodPair; let g₂ := L.g₂.re; let R := Real.sqrt (|g₂| + 1) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_sq : |g₂| + 1 < R ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ |g₂| + 1)
    have := Real.sqrt_nonneg (|g₂| + 1); dsimp only [R]; nlinarith
  rcases exists_pos_Ioo_weierstrassP_re_gt (2 * R) with ⟨δ, hδ, hδ1, hgt⟩
  let ξ₁ := δ / 4; let u₀ := δ / 2; let ξ₂ := 3 * δ / 4
  have hΔ : rcDelta R 1 (-R) 1 ≠ 0 := by rw [rcDelta_def]; linarith
  have hs_01 (u) (hu : u ∈ Set.Ioo ξ₁ ξ₂) : 0 < u ∧ u < δ ∧ u < 1 :=
    ⟨by dsimp only [ξ₁] at hu; linarith [hu.1], by dsimp only [ξ₂] at hu; linarith [hu.2],
      by dsimp only [ξ₂] at hu; linarith [hu.2, hδ1]⟩
  have hu₀_mem : u₀ ∈ Set.Ioo ξ₁ ξ₂ :=
    ⟨by dsimp only [ξ₁, u₀]; linarith, by dsimp only [u₀, ξ₂]; linarith⟩
  let q₄ := (4 * R ^ 2 - g₂) / (4 * R); let q₃ := (8 * R ^ 2 + 2 * g₂) / (4 * R)
  let q₁ := -q₃; let q₀ := -q₄
  have hq4_pos : 0 < q₄ :=
    div_pos (by linarith [hR_sq, le_abs_self g₂, abs_nonneg g₂]) (by positivity)
  let A := Real.sqrt (q₄ / 4); let x₀ := A; have hx₀_ne : x₀ ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hq4_pos (by norm_num))).ne'
  have hA_sq : 4 * A ^ 2 = q₄ := by
    rw [show A ^ 2 = q₄ / 4 from Real.sq_sqrt (div_pos hq4_pos (by norm_num)).le]; ring
  let lam := (8 * x₀ ^ 2 - q₁) / (16 * x₀); let phi₀_im := 6 * x₀ * lam - 6 * lam ^ 2 - x₀ ^ 2
  let J : ℝ → ℝ := fun u ↦ (L.weierstrassP (u : ℂ)).re
  let J' : ℝ → ℝ := fun u ↦ (L.derivWeierstrassP (u : ℂ)).re
  have hgt_u (u) (hu : u ∈ Set.Ioo ξ₁ ξ₂) := hgt u ⟨(hs_01 u hu).1, (hs_01 u hu).2.1⟩
  have hden (u) (hu : u ∈ Set.Ioo ξ₁ ξ₂) : 1 * J u + (-R) ≠ 0 := by have := hgt_u u hu; linarith
  have hpos (u) (hu : u ∈ Set.Ioo ξ₁ ξ₂) : 0 < weierstrassWaveH L R 1 (-R) 1 1 u := by
    have := hgt_u u hu; rw [weierstrassWaveH_def]; simp only [one_mul]
    exact div_pos (by linarith) (by linarith)
  have hJ'_ne (u) (hu : u ∈ Set.Ioo ξ₁ ξ₂) : J' u ≠ 0 := fun h0 ↦ by
    have hode : J' u ^ 2 = 4 * J u ^ 3 - g₂ * J u :=
      weierstrassP_I_ode (hs_01 u hu).1 (hs_01 u hu).2.2
    have := hgt_u u hu; have h2 := mul_pos (by linarith : 0 < J u)
      (by nlinarith [hR_sq, le_abs_self g₂] : 0 < 4 * J u ^ 2 - g₂)
    nlinarith
  have hd := mobius_quartic_derivs isOpen_Ioo (a₀ := R) (a₁ := 1) (a₂ := -R) (a₃ := 1) (c₄ := 0)
    (c₃ := 4) (c₂ := 0) (c₁ := -g₂) (c₀ := 0) (q₄ := q₄) (q₃ := q₃) (q₂ := 0) (q₁ := q₁)
    (q₀ := q₀) (J := J) (J' := J') (H := weierstrassWaveH L R 1 (-R) 1 1) hΔ (fun H ↦ by
      dsimp only [mobQ, q₄, q₃, q₁, q₀]; rw [rcDelta_def]; field_simp [hR_pos.ne']; ring)
    (fun H ↦ by dsimp only [mobQ', q₄, q₃, q₁]; rw [rcDelta_def]; field_simp [hR_pos.ne']; ring)
    (fun u ↦ by rw [weierstrassWaveH_def]; simp only [one_mul]; rfl) (fun u hu ↦
      hasDerivAt_weierstrassP_I_re (hs_01 u hu).1 (hs_01 u hu).2.2) (fun u hu ↦ (weierstrassP_I_ode
      (hs_01 u hu).1 (hs_01 u hu).2.2).trans (by dsimp only [J, g₂, L]; ring)) (fun u hu ↦
      (hasDerivAt_derivWeierstrassP_I_re (hs_01 u hu).1 (hs_01 u hu).2.2 (hJ'_ne u hu)).congr_deriv
        (by dsimp only [J, g₂, L]; ring)) hden
  rcases ellipticSoliton_nls_of_real isOpen_Ioo Set.ordConnected_Ioo hu₀_mem (q₄ := q₄) (q₃ := q₃)
      (q₂ := 0) (q₁ := q₁) (q₀ := q₀) (x₀ := x₀) (A := A) (c₁ := q₃) (m := A ^ 2 * x₀)
      (lam := lam) (phi₀_im := phi₀_im) (H_r := weierstrassWaveH L R 1 (-R) 1 1) hx₀_ne hx₀_ne
      (by dsimp only [x₀]; positivity) (by ring) hA_sq rfl (by dsimp only [phi₀_im]; ring)
      (by dsimp only [lam]; field_simp [hx₀_ne]; ring) (by dsimp only [x₀, q₀]; linarith [hA_sq])
      (fun u hu ↦ (hpos u hu).ne') hd.1 hd.2.1 hd.2.2 with ⟨F_r, K_im, hF, hred, hakns, hnls⟩
  have hnonconst : ∃ ξa ∈ Set.Ioo ξ₁ ξ₂, ∃ ξb ∈ Set.Ioo ξ₁ ξ₂,
      weierstrassWaveH L R 1 (-R) 1 1 ξa ≠ weierstrassWaveH L R 1 (-R) 1 1 ξb := by
    by_contra hcon; push Not at hcon
    have h0 : HasDerivAt (weierstrassWaveH L R 1 (-R) 1 1) 0 u₀ :=
      (hasDerivAt_const u₀ _).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds hu₀_mem.1 hu₀_mem.2) fun u hu ↦ hcon u hu u₀ hu₀_mem)
    have hHd : HasDerivAt (weierstrassWaveH L R 1 (-R) 1 1) (-rcDelta R 1 (-R) 1 * J' u₀ /
        (1 * J u₀ + (-R)) ^ 2) u₀ := (hasDerivAt_mobius (hasDerivAt_weierstrassP_I_re
      (hs_01 u₀ hu₀_mem).1 (hs_01 u₀ hu₀_mem).2.2) (hden u₀ hu₀_mem)).congr_of_eventuallyEq
      (.of_forall fun u ↦ by rw [weierstrassWaveH_def]; simp only [one_mul, L])
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (hHd.unique h0)).resolve_right (pow_ne_zero 2
      (hden u₀ hu₀_mem)))).elim (fun h ↦ hΔ (neg_eq_zero.mp h)) (hJ'_ne u₀ hu₀_mem)
  exact ⟨L, R, 1, -R, 1, 1, x₀, A, q₃, A ^ 2 * x₀, 2 * x₀ * A, lam, phi₀_im, ξ₁, ξ₂, F_r, K_im,
    by dsimp only [ξ₁, ξ₂]; linarith, g2_I_im_eq_zero_and_re_ne_zero.1, g3_I_eq_zero,
    hR_pos.ne', one_ne_zero, neg_ne_zero.mpr hR_pos.ne', one_ne_zero, hΔ, one_ne_zero, hx₀_ne,
    hx₀_ne, by dsimp only [x₀]; positivity, by dsimp only [x₀]; positivity, rfl, by ring,
    fun u hu ↦ ⟨by simpa using real_Ioo_notMem_lattice_I (hs_01 u hu).1 (hs_01 u hu).2.2,
      by simpa using weierstrassP_I_im_eq_zero u, hpos u hu⟩,
    hnonconst, hF, hred, ⟨u₀, 0, by simpa using hu₀_mem⟩, hakns, hnls⟩

/-! ### Part 3: AKNS `b = ±1` Witnesses for `J = jacobiCn` and `J = jacobiDn` -/

/-- Explicit Jacobi `cn` Möbius wave `H(ξ) = (a₁ cn(d ξ, k) + a₀) / (a₃ cn(d ξ, k) + a₂)`. -/
noncomputable def jacobiCnWaveH (a₀ a₁ a₂ a₃ d k : ℝ) (ξ : ℝ) : ℝ :=
  (a₁ * jacobiCn k (d * ξ) + a₀) / (a₃ * jacobiCn k (d * ξ) + a₂)
theorem jacobiCnWaveH_def (a₀ a₁ a₂ a₃ d k ξ : ℝ) : jacobiCnWaveH a₀ a₁ a₂ a₃ d k ξ =
    (a₁ * jacobiCn k (d * ξ) + a₀) / (a₃ * jacobiCn k (d * ξ) + a₂) := by rfl

/-- Explicit Jacobi `dn` Möbius wave `H(ξ) = (a₁ dn(d ξ, k) + a₀) / (a₃ dn(d ξ, k) + a₂)`. -/
noncomputable def jacobiDnWaveH (a₀ a₁ a₂ a₃ d k : ℝ) (ξ : ℝ) : ℝ :=
  (a₁ * jacobiDn k (d * ξ) + a₀) / (a₃ * jacobiDn k (d * ξ) + a₂)
theorem jacobiDnWaveH_def (a₀ a₁ a₂ a₃ d k ξ : ℝ) : jacobiDnWaveH a₀ a₁ a₂ a₃ d k ξ =
    (a₁ * jacobiDn k (d * ξ) + a₀) / (a₃ * jacobiDn k (d * ξ) + a₂) := by rfl

private theorem jacobi_akns_witness_aux {b : ℝ} (hb : b ^ 2 = 1)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {J J' : ℝ → ℝ} {c₄ c₂ c₀ q₃ q₂ q₁ x₀_sq A_im_sq : ℝ}
    (hW : ∀ u, W 2 1 3 1 1 (1 / 2) u = (1 * J u + 2) / (1 * J u + 3))
    (hpos : ∀ ξ : ℝ, 0 < W 2 1 3 1 1 (1 / 2) ξ)
    (hnonconst : W 2 1 3 1 1 (1 / 2) 0 ≠ W 2 1 3 1 1 (1 / 2) (legendreK (1 / 2) / 1))
    (hJ_d : ∀ u : ℝ, HasDerivAt J (J' u) u) (hJ_ode : ∀ u : ℝ, J' u ^ 2 = c₄ * J u ^ 4 +
      c₂ * J u ^ 2 + c₀) (hJ'_d : ∀ u : ℝ, HasDerivAt J' (2 * c₄ * J u ^ 3 + c₂ * J u) u)
    (hq : ∀ H : ℝ, c₄ * (2 - 3 * H) ^ 4 + c₂ * (2 - 3 * H) ^ 2 * (H - 1) ^ 2 +
      c₀ * (H - 1) ^ 4 = (-4 * A_im_sq) * H ^ 4 + q₃ * H ^ 3 + q₂ * H ^ 2 + q₁ * H +
      (-4 * x₀_sq)) (hq' : ∀ H : ℝ, 2 * c₄ * (-3) * (2 - 3 * H) ^ 3 + c₂ * ((-3) * (2 - 3 * H) *
        (H - 1) ^ 2 + (2 - 3 * H) ^ 2 * (H - 1)) + 2 * c₀ * (H - 1) ^ 3 = 2 * (-4 * A_im_sq) *
      H ^ 3 + (3 / 2 : ℝ) * q₃ * H ^ 2 + q₂ * H + (1 / 2 : ℝ) * q₁) (hx₀_pos : 0 < x₀_sq)
    (hA_pos : 0 < A_im_sq) : ∃ (a₀ a₁ a₂ a₃ d k x₀ : ℝ) (A c₁ lam phi₀ m : ℂ)
      (F_r K_im : ℝ → ℝ) (ε : ℝ), 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      a₃ ≠ 0 ∧ rcDelta a₀ a₁ a₂ a₃ ≠ 0 ∧ d ≠ 0 ∧ x₀ ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧ 0 < ε ∧
      (∀ ξ : ℝ, 0 < W a₀ a₁ a₂ a₃ d k ξ) ∧ W a₀ a₁ a₂ a₃ d k 0 ≠ W a₀ a₁ a₂ a₃ d k
        (legendreK k / d) ∧ (∀ ξ : ℝ, IsEllipticReductionAt (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀
        (toC F_r) (toIC K_im) (toC (W a₀ a₁ a₂ a₃ d k)) ξ) ∧ (∀ x t : ℝ, |x| < ε → |t| < ε →
        IsAKNSSolutionAt (b : ℂ) (ellipticP (b : ℂ) x₀ A lam phi₀ m (toC F_r) (toIC K_im)
          (toC (W a₀ a₁ a₂ a₃ d k))) (ellipticQ (b : ℂ) x₀ A lam phi₀ m (toC F_r) (toIC K_im)
          (toC (W a₀ a₁ a₂ a₃ d k))) x t) := by
  have hΔ : rcDelta 2 1 3 1 ≠ 0 := by rw [rcDelta_def]; norm_num
  have hΔ2 : rcDelta 2 1 3 1 ^ 2 = 1 := by rw [rcDelta_def]; norm_num
  let x₀ := Real.sqrt x₀_sq; let A : ℂ := I * (Real.sqrt A_im_sq : ℂ)
  have hx₀_ne : x₀ ≠ 0 := (Real.sqrt_pos.mpr hx₀_pos).ne'
  have hA_ne : A ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA_pos).ne')
  have h4 : 4 * A ^ 2 = ((-4 * A_im_sq : ℝ) : ℂ) := by
    dsimp only [A]; rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hA_pos.le]; push_cast; ring
  have h0C : -4 * (x₀ : ℂ) ^ 2 = ((-4 * x₀_sq : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hx₀_pos.le]; push_cast; ring
  have hmatch := akns_real_coeffs_match hb hx₀_ne (q₂ := q₂) (q₁ := q₁)
  have hd := mobius_quartic_derivs isOpen_univ (a₀ := 2) (a₁ := 1) (a₂ := 3) (a₃ := 1) (c₄ := c₄)
    (c₃ := 0) (c₂ := c₂) (c₁ := 0) (c₀ := c₀) (q₄ := -4 * A_im_sq) (q₃ := q₃) (q₂ := q₂)
    (q₁ := q₁) (q₀ := -4 * x₀_sq) (J := J) (J' := J') (H := W 2 1 3 1 1 (1 / 2)) hΔ
    (fun H ↦ by dsimp only [mobQ]; rw [hΔ2, div_one]; simpa using hq H)
    (fun H ↦ by dsimp only [mobQ']; rw [hΔ2, div_one]; simpa using hq' H) hW (fun u _ ↦ hJ_d u)
    (fun u _ ↦ (hJ_ode u).trans (by ring)) (fun u _ ↦ (hJ'_d u).congr_deriv (by ring))
    (fun ξ _ h0 ↦ by have := hpos ξ; rw [hW, h0, div_zero] at this; linarith)
  rcases ellipticSoliton_of_quartic isOpen_univ Set.ordConnected_univ (Set.mem_univ 0) hb hx₀_ne
      hA_ne one_ne_zero rfl h4 rfl hmatch.1 hmatch.2 h0C (fun ξ _ ↦ (hpos ξ).ne') hd.1 hd.2.1
      hd.2.2 with ⟨F_r, K_im, hF0, hF, hred, -, hakns⟩
  have hFc : Continuous F_r :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hF ξ (Set.mem_univ ξ)).continuousAt
  let g : ℝ × ℝ → ℂ := fun p ↦ cosh (A * ((F_r (p.1 + x₀ * p.2) : ℂ) - (x₀ : ℂ) * p.2))
  have hgc : Continuous g := by dsimp only [g]; fun_prop
  rcases Metric.eventually_nhds_iff.mp ((hgc.continuousAt (x := (0, 0))).eventually_ne
      (y := (0 : ℂ)) (by dsimp only [g]; simp [hF0])) with ⟨ε, hε, hball⟩
  refine ⟨2, 1, 3, 1, 1, 1 / 2, x₀, A, q₃, _, _, 1, F_r, K_im, ε, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hΔ, by norm_num, hx₀_ne, hA_ne,
    one_ne_zero, hε, hpos, hnonconst, fun ξ ↦ hred ξ (Set.mem_univ _), fun x t hx ht ↦ ?_⟩
  have hdist : dist (x, t) ((0 : ℝ), (0 : ℝ)) < ε := Prod.dist_eq.trans_lt
    (max_lt (by simpa [Real.dist_eq] using hx) (by simpa [Real.dist_eq] using ht))
  exact hakns x t (Set.mem_univ _) (by simpa only [g] using hball hdist)

/-- AKNS (`b = ±1`) witness for `J = jacobiCn` (`NLSE.tex:198`). -/
theorem jacobiCnWave_akns_witness (b : ℝ) (hb : b ^ 2 = 1) :
    ∃ (a₀ a₁ a₂ a₃ d k x₀ : ℝ) (A c₁ lam phi₀ m : ℂ) (F_r K_im : ℝ → ℝ) (ε : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧ rcDelta a₀ a₁ a₂ a₃ ≠ 0 ∧
      d ≠ 0 ∧ x₀ ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧ 0 < ε ∧ (∀ ξ : ℝ, 0 < jacobiCnWaveH a₀ a₁ a₂ a₃ d k ξ) ∧
      jacobiCnWaveH a₀ a₁ a₂ a₃ d k 0 ≠ jacobiCnWaveH a₀ a₁ a₂ a₃ d k (legendreK k / d) ∧
      (∀ ξ : ℝ, IsEllipticReductionAt (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀ (fun u ↦ (F_r u : ℂ))
        (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (jacobiCnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)) ξ) ∧
      (∀ x t : ℝ, |x| < ε → |t| < ε → IsAKNSSolutionAt (b : ℂ) (ellipticP (b : ℂ) x₀ A lam phi₀ m
          (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiCnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)))
        (ellipticQ (b : ℂ) x₀ A lam phi₀ m (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiCnWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t) := by
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsn2 (u) : jacobiSn (1 / 2) (1 * u) ^ 2 = 1 - jacobiCn (1 / 2) (1 * u) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (1 / 2) (1 * u)]
  have hdn2 (u) : jacobiDn (1 / 2) (1 * u) ^ 2 = 1 - (1 / 2) ^ 2 * jacobiSn (1 / 2) (1 * u) ^ 2 :=
    jacobiDn_sq hk.le (1 * u)
  exact jacobi_akns_witness_aux hb jacobiCnWaveH (J := fun u ↦ jacobiCn (1 / 2) (1 * u))
    (J' := fun u ↦ -jacobiSn (1 / 2) (1 * u) * jacobiDn (1 / 2) (1 * u)) (c₄ := -(1 / 4))
    (c₂ := -(1 / 2)) (c₀ := 3 / 4) (q₃ := 66) (q₂ := -68) (q₁ := 31) (x₀_sq := 21 / 16)
    (A_im_sq := 6) (fun u ↦ jacobiCnWaveH_def 2 1 3 1 1 (1 / 2) u) (fun ξ ↦ by
      have := jacobiSn_sq_add_jacobiCn_sq (1 / 2) (1 * ξ)
      have hcn : -1 ≤ jacobiCn (1 / 2) (1 * ξ) := by
        nlinarith [sq_nonneg (jacobiSn (1 / 2) (1 * ξ))]
      rw [jacobiCnWaveH_def]; exact div_pos (by linarith) (by linarith)) (by
      simp only [jacobiCnWaveH_def, mul_zero, jacobiCn_zero, div_one, one_mul,
        jacobiCn_legendreK hk]; norm_num)
    (fun u ↦ (hasDerivAt_scale (hasDerivAt_jacobiCn hk (1 * u))).congr_deriv (by ring))
    (fun u ↦ by rw [mul_pow, neg_sq, hdn2 u, hsn2 u]; ring)
    (fun u ↦ ((hasDerivAt_scale (hasDerivAt_jacobiSn hk (1 * u))).neg.mul
        (hasDerivAt_scale (hasDerivAt_jacobiDn hk (1 * u)))).congr_deriv (by
      dsimp only [Pi.neg_apply]; linear_combination -(jacobiCn (1 / 2) (1 * u)) * hdn2 u +
        (1 / 2 : ℝ) * jacobiCn (1 / 2) (1 * u) * hsn2 u))
    (fun H ↦ by ring) (fun H ↦ by ring) (by norm_num) (by norm_num)

/-- AKNS (`b = ±1`) witness for `J = jacobiDn` (`NLSE.tex:198`). -/
theorem jacobiDnWave_akns_witness (b : ℝ) (hb : b ^ 2 = 1) :
    ∃ (a₀ a₁ a₂ a₃ d k x₀ : ℝ) (A c₁ lam phi₀ m : ℂ) (F_r K_im : ℝ → ℝ) (ε : ℝ),
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧ rcDelta a₀ a₁ a₂ a₃ ≠ 0 ∧
      d ≠ 0 ∧ x₀ ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧ 0 < ε ∧ (∀ ξ : ℝ, 0 < jacobiDnWaveH a₀ a₁ a₂ a₃ d k ξ) ∧
      jacobiDnWaveH a₀ a₁ a₂ a₃ d k 0 ≠ jacobiDnWaveH a₀ a₁ a₂ a₃ d k (legendreK k / d) ∧
      (∀ ξ : ℝ, IsEllipticReductionAt (b : ℂ) (x₀ : ℂ) A c₁ lam phi₀ (fun u ↦ (F_r u : ℂ))
        (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (jacobiDnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)) ξ) ∧
      (∀ x t : ℝ, |x| < ε → |t| < ε → IsAKNSSolutionAt (b : ℂ) (ellipticP (b : ℂ) x₀ A lam phi₀ m
          (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiDnWaveH a₀ a₁ a₂ a₃ d k u : ℂ)))
        (ellipticQ (b : ℂ) x₀ A lam phi₀ m (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
          (fun u ↦ (jacobiDnWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t) := by
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hsn2 (u) : jacobiSn (1 / 2) (1 * u) ^ 2 = 4 * (1 - jacobiDn (1 / 2) (1 * u) ^ 2) := by
    linarith [jacobiDn_sq hk.le (1 * u)]
  have hcn2 (u) : jacobiCn (1 / 2) (1 * u) ^ 2 = 1 - jacobiSn (1 / 2) (1 * u) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (1 / 2) (1 * u)]
  exact jacobi_akns_witness_aux hb jacobiDnWaveH (J := fun u ↦ jacobiDn (1 / 2) (1 * u))
    (J' := fun u ↦ -(1 / 4 : ℝ) * jacobiSn (1 / 2) (1 * u) * jacobiCn (1 / 2) (1 * u))
    (c₄ := -1) (c₂ := 7 / 4) (c₀ := -(3 / 4)) (q₃ := 333 / 2) (q₂ := -(623 / 4)) (q₁ := 64)
    (x₀_sq := 39 / 16) (A_im_sq := 33 / 2) (fun u ↦ jacobiDnWaveH_def 2 1 3 1 1 (1 / 2) u)
    (fun ξ ↦ (jacobiDnWaveH_def 2 1 3 1 1 (1 / 2) ξ).symm ▸ div_pos (by
      linarith [jacobiDn_nonneg (1 / 2) (1 * ξ)]) (by linarith [jacobiDn_nonneg (1 / 2) (1 * ξ)]))
    (by simp only [jacobiDnWaveH_def, mul_zero, jacobiDn_zero, div_one, one_mul,
          jacobiDn_legendreK hk]
        have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2)
        intro heq; have := (div_eq_div_iff (by norm_num) (by positivity)).mp heq; nlinarith)
    (fun u ↦ (hasDerivAt_scale (hasDerivAt_jacobiDn hk (1 * u))).congr_deriv (by ring))
    (fun u ↦ by rw [mul_pow, mul_pow, hcn2 u, hsn2 u]; ring)
    (fun u ↦ (((hasDerivAt_scale (hasDerivAt_jacobiSn hk (1 * u))).const_mul (-(1 / 4 : ℝ))).mul
        (hasDerivAt_scale (hasDerivAt_jacobiCn hk (1 * u)))).congr_deriv (by
      linear_combination -(1 / 4 : ℝ) * jacobiDn (1 / 2) (1 * u) * hcn2 u +
        (1 / 2 : ℝ) * jacobiDn (1 / 2) (1 * u) * hsn2 u))
    (fun H ↦ by ring) (fun H ↦ by ring) (by norm_num) (by norm_num)

end Papers.arxiv_2602_04498

end

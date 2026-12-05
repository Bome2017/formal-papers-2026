module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FeynmanRulesCore

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2601_22140.FrequencyResidues

/-!
# Linearised Diffusion, GGL Regularisation, and Contour Vanishing

Formalizes the linearised diffusion equation and classical onshell retarded correlator
(Sec. 1.1, `eq (98–104)`), Gao–Glorioso–Liu (GGL) regularisation and propagator splitting
(Sec. 4.1, `eq (1502–1523)`), and genuine complex-analytic contour-closure vanishing theorems for
purely retarded and purely advanced one-loop frequency integrals in the formal $\hbar$-expansion
(Sec. 4.2, `main.tex:1612–1678`).

## Main declarations

* `diffusiveDenom_eq_zero_iff`, `linearised_diffusion_eom`, `linearised_fourier_onshell`:
  diffusive pole $\omega = -i D \mathbf{k}^2$, real-space linearised diffusion PDE
  $\partial_t \delta n = D \nabla^2 \delta n - \sigma \partial_i E^i$, and onshell Fourier
  response (`eq (98–104)`).
* `deltaGGL`, `deltaGGLC`, `kSqSigmaOverDeltaSymGGL`, `propRAGGL`, `propRRGGL`,
  `ggl_splitting_identity`, `propRRGGL_split`, `propRRGGL_zero_exp`:
  GGL-regularised denominators and KMS-consistent splitting (`eq (1502–1523)`).
* `integrable_of_uhp_bound`, `integral_eq_zero_of_uhp_holomorphic`,
  `integral_eq_zero_of_lhp_holomorphic`: general upper/lower half-plane Cauchy rectangle
  vanishing lemmas for $\mathcal{O}(|z|^{-2})$ holomorphic functions.
* `ggl_retarded_one_pole_integral_zero`, `ggl_advanced_one_pole_integral_zero`,
  `ggl_corr4_rr_poly_integral_zero`, `ggl_retarded_two_pole_integral_zero`: exact GGL contour
  vanishing of purely retarded/advanced 4-point tadpoles (`corr4-rr`, `corr4-ra`) and 3-point
  loops (`corr3x3-rara` and the $1/\Delta_{\mathrm{GGL}}(-p'')$ half of `corr3x3-rarr`).

## Source correspondence

* `main.tex`:
  - `Overview of results` (`eq (98–104)`, lines 98–105).
  - `\label{sec:Feynman-rules}` (`GGL regularisation`, `eq (1502–1523)`, lines 1501–1524).
  - `\label{sec:one-loop}` (lines 1610–1679).
-/

namespace Papers.arxiv_2601_22140

open Complex Filter MeasureTheory Set
open scoped Real Topology

@[expose] public section

/-- GGL-regularised retarded denominator $\Delta_{\mathrm{GGL}}(p) =
\Delta(p)(1 - i\omega/\Lambda_\omega)^N$ (`eq (1502–1506)`). -/
noncomputable def deltaGGL {d : ℕ} (D Λ : ℂ) (N : ℕ) (p : FourMomentum d) : ℂ :=
  diffusiveDenom D p * (1 - Complex.I * (p.1 : ℂ) / Λ) ^ N

/-- Complex-frequency analytic continuation of $\Delta_{\mathrm{GGL}}$ as a function of
$\omega' \in \mathbb{C}$ at spatial wavevector $\mathbf{k}$. -/
noncomputable def deltaGGLC {d : ℕ} (D Λ : ℂ) (N : ℕ)
    (k : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  (D * (‖k‖ ^ 2 : ℂ) - Complex.I * z) * (1 - Complex.I * z / Λ) ^ N

/-- GGL-regularised $\mathbf{k}^2 \sigma_0 / \Delta_{\mathrm{S},\mathrm{GGL}}(p)$ from
`eq (1511–1515)` for real parameters $(\chi_0, \sigma_0, D, \Lambda_\omega)$ and exponent `N`. -/
noncomputable def kSqSigmaOverDeltaSymGGL {d : ℕ} (χ₀ σ₀ D Λ : ℝ) (N : ℕ)
    (p : FourMomentum d) : ℂ :=
  let Z : ℂ := (1 - Complex.I * (p.1 : ℂ) / (Λ : ℂ)) ^ N
  (((‖p.2‖ ^ 2 * σ₀ * Z.re + p.1 * χ₀ * Z.im : ℝ) : ℂ)) /
    (((‖deltaGGL (D : ℂ) (Λ : ℂ) N p‖ ^ 2 : ℝ) : ℂ))

/-- GGL-regularised retarded propagator $G_{ra,\mathrm{GGL}}(p) =
1 / (\chi_0 \omega \Delta_{\mathrm{GGL}}(p))$. -/
noncomputable def propRAGGL {d : ℕ} (χ₀ D Λ : ℂ) (N : ℕ) (p : FourMomentum d) : ℂ :=
  1 / (χ₀ * (p.1 : ℂ) * deltaGGL D Λ N p)

/-- GGL-regularised symmetric propagator $G_{rr,\mathrm{GGL}}(p)$ matching `eq (1145–1150)`
under `eq (1511–1515)`. -/
noncomputable def propRRGGL {d : ℕ} (χ₀ σ₀ D Λ β hb : ℝ) (N : ℕ) (p : FourMomentum d) : ℂ :=
  2 * kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N p * freqD (hb : ℂ) (p.1 : ℂ) /
    ((χ₀ : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 * (β : ℂ))

end

public section

theorem deltaGGL_def {d : ℕ} (D Λ : ℂ) (N : ℕ) (p : FourMomentum d) :
    deltaGGL D Λ N p = diffusiveDenom D p * (1 - Complex.I * (p.1 : ℂ) / Λ) ^ N := rfl

theorem deltaGGLC_def {d : ℕ} (D Λ : ℂ) (N : ℕ) (k : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    deltaGGLC D Λ N k z = (D * (‖k‖ ^ 2 : ℂ) - Complex.I * z) * (1 - Complex.I * z / Λ) ^ N :=
  rfl

@[simp]
theorem deltaGGLC_ofReal {d : ℕ} (D Λ : ℂ) (N : ℕ) (ω : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    deltaGGLC D Λ N k (ω : ℂ) = deltaGGL D Λ N (ω, k) := rfl

theorem kSqSigmaOverDeltaSymGGL_def {d : ℕ} (χ₀ σ₀ D Λ : ℝ) (N : ℕ) (p : FourMomentum d) :
    kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N p =
      let Z : ℂ := (1 - Complex.I * (p.1 : ℂ) / (Λ : ℂ)) ^ N
      (((‖p.2‖ ^ 2 * σ₀ * Z.re + p.1 * χ₀ * Z.im : ℝ) : ℂ)) /
        (((‖deltaGGL (D : ℂ) (Λ : ℂ) N p‖ ^ 2 : ℝ) : ℂ)) := rfl

theorem propRAGGL_def {d : ℕ} (χ₀ D Λ : ℂ) (N : ℕ) (p : FourMomentum d) :
    propRAGGL χ₀ D Λ N p = 1 / (χ₀ * (p.1 : ℂ) * deltaGGL D Λ N p) := rfl

theorem propRRGGL_def {d : ℕ} (χ₀ σ₀ D Λ β hb : ℝ) (N : ℕ) (p : FourMomentum d) :
    propRRGGL χ₀ σ₀ D Λ β hb N p =
      2 * kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N p * freqD (hb : ℂ) (p.1 : ℂ) /
        ((χ₀ : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 * (β : ℂ)) := rfl

/-! ### 1. Linearised Diffusion Equation and Classical Onshell Response (`eq (98–104)`) -/

/-- Diffusive pole characterization: $\Delta(p) = 0 \iff \omega = -i D \mathbf{k}^2$
(`main.tex:98`). -/
theorem diffusiveDenom_eq_zero_iff {d : ℕ} (D : ℂ) (p : FourMomentum d) :
    diffusiveDenom D p = 0 ↔ (p.1 : ℂ) = -Complex.I * D * (‖p.2‖ ^ 2 : ℂ) := by
  rw [diffusiveDenom_def]
  constructor
  · intro h
    have hI := congrArg (Complex.I * ·) h
    simp only [mul_sub, mul_zero, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      sub_neg_eq_add] at hI
    linear_combination hI
  · intro h
    rw [h]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Real-space linearised diffusion PDE (`main.tex:98`): with $\delta n = \chi \delta\mu$,
$\delta J^i = -\sigma(\partial_i \delta\mu - E_i)$, and $D = \sigma / \chi$, conservation
$\partial_t \delta n + \partial_i \delta J^i = 0$ is equivalent to
$\partial_t \delta n = D \nabla^2 \delta n - \sigma \partial_i E^i$. -/
theorem linearised_diffusion_eom {d : ℕ} {χ σ D : ℂ} (_hχ : χ ≠ 0) (hD : σ = D * χ)
    (δμ δn : SmoothField d) (E : Fin d → SmoothField d) (hn : δn = χ • δμ) :
    dt δn + ∑ i : Fin d, di i (-(σ • (di i δμ - E i))) = 0 ↔
      dt δn = D • ∑ i : Fin d, di i (di i δn) - σ • ∑ i : Fin d, di i (E i) := by
  have hlap : D • ∑ i : Fin d, di i (di i δn) = σ • ∑ i : Fin d, di i (di i δμ) := by
    rw [hn]
    simp_rw [map_smul, ← Finset.smul_sum, smul_smul, hD]
  have hflux : ∑ i : Fin d, di i (-(σ • (di i δμ - E i))) =
      -(σ • ∑ i : Fin d, di i (di i δμ)) + σ • ∑ i : Fin d, di i (E i) := by
    simp only [map_smul, map_sub, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, neg_sub]
    abel
  rw [hflux, hlap]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- Fourier-space linearised density response (`eq (100–104)`): solving
$(D\mathbf{k}^2 - i\omega)\delta n = \sigma \mathbf{k}^2 A_t$ gives
$\delta n_{\mathrm{onshell}} = \frac{\sigma \mathbf{k}^2}{D\mathbf{k}^2 - i\omega} A_t$. -/
theorem linearised_fourier_onshell {d : ℕ} {σ D : ℂ} {p : FourMomentum d}
    (hΔ : diffusiveDenom D p ≠ 0) (δn At : ℂ) :
    diffusiveDenom D p * δn = (‖p.2‖ ^ 2 : ℂ) * σ * At ↔
      δn = ((‖p.2‖ ^ 2 : ℂ) * σ / diffusiveDenom D p) * At := by
  constructor
  · intro h
    rw [div_mul_eq_mul_div, eq_div_iff hΔ]
    linear_combination h
  · intro h
    rw [h, div_mul_eq_mul_div, mul_div_cancel₀ _ hΔ]

/-- Equivalence between `linearised_fourier_onshell` (at $A_t = 1$) and `treeRetardedNN`
(`eq (103, 1189)`). -/
theorem linearised_onshell_eq_treeRetardedNN {d : ℕ} {χ₀ σ₀ D : ℂ} {p : FourMomentum d}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hω : (p.1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0) :
    (‖p.2‖ ^ 2 : ℂ) * σ₀ / diffusiveDenom D p =
      sourceVEar χ₀ (-(p.1 : ℂ)) * propRA χ₀ D p * sourceVaEr χ₀ (p.1 : ℂ) + sourceVEaEr χ₀ :=
  (treeRetardedNN hσ hχ₀ hω hΔ).symm

/-! ### 2. GGL Regularisation Splitting Identity (`eq (1502–1523)`) -/

private lemma deltaGGL_conj_eq_neg {d : ℕ} (D Λ : ℝ) (N : ℕ) (p : FourMomentum d) :
    star (deltaGGL (D : ℂ) (Λ : ℂ) N p) = deltaGGL (D : ℂ) (Λ : ℂ) N (-p) := by
  rw [deltaGGL_def, deltaGGL_def, Complex.star_def, map_mul, diffusiveDenom_def,
    diffusiveDenom_def, map_pow]
  simp only [map_sub, map_div₀, map_one, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
    Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
  ring

private lemma deltaGGL_norm_sq_eq {d : ℕ} (D Λ : ℝ) (N : ℕ) (p : FourMomentum d) :
    ((‖deltaGGL (D : ℂ) (Λ : ℂ) N p‖ ^ 2 : ℝ) : ℂ) =
      deltaGGL (D : ℂ) (Λ : ℂ) N p * deltaGGL (D : ℂ) (Λ : ℂ) N (-p) := by
  rw [← deltaGGL_conj_eq_neg D Λ N p, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

private lemma kSqSigma_num_eq {d : ℕ} {χ₀ σ₀ D Λ : ℝ} (hσ : σ₀ = D * χ₀) (hΛ : Λ ≠ 0) (N : ℕ)
    (p : FourMomentum d) :
    let Z : ℂ := (1 - Complex.I * (p.1 : ℂ) / (Λ : ℂ)) ^ N
    2 * (((‖p.2‖ ^ 2 * σ₀ * Z.re + p.1 * χ₀ * Z.im : ℝ) : ℂ)) =
      (χ₀ : ℂ) * (deltaGGL (D : ℂ) (Λ : ℂ) N (-p) + deltaGGL (D : ℂ) (Λ : ℂ) N p) := by
  intro Z
  have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
  have hZstar : star Z = (1 - Complex.I * ((-p).1 : ℂ) / (Λ : ℂ)) ^ N := by
    dsimp only [Z]
    rw [Complex.star_def, map_pow, map_sub, map_one, map_div₀, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, Prod.fst_neg, Complex.ofReal_neg]
    congr 1
    apply mul_right_cancel₀ hΛC
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hΛC, div_mul_cancel₀ _ hΛC]
    ring
  let zr : ℝ := Z.re
  let zi : ℝ := Z.im
  have hZid : 2 * (‖p.2‖ ^ 2 : ℂ) * (D : ℂ) * (zr : ℂ) + 2 * (p.1 : ℂ) * (zi : ℂ) =
      deltaGGL (D : ℂ) (Λ : ℂ) N (-p) + deltaGGL (D : ℂ) (Λ : ℂ) N p := by
    rw [deltaGGL_def, deltaGGL_def, ← hZstar]
    change 2 * (‖p.2‖ ^ 2 : ℂ) * (D : ℂ) * (zr : ℂ) + 2 * (p.1 : ℂ) * (zi : ℂ) =
      diffusiveDenom (D : ℂ) (-p) * star Z + diffusiveDenom (D : ℂ) p * Z
    have hZeq : Z = (zr : ℂ) + (zi : ℂ) * Complex.I := (Complex.re_add_im Z).symm
    have hZceq : star Z = (zr : ℂ) - (zi : ℂ) * Complex.I := by
      rw [Complex.star_def]
      apply Complex.ext <;> simp [zr, zi]
    rw [hZceq, hZeq, diffusiveDenom_def, diffusiveDenom_def]
    simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hσC : (σ₀ : ℂ) = (D : ℂ) * (χ₀ : ℂ) := by exact_mod_cast hσ
  change 2 * (((‖p.2‖ ^ 2 * σ₀ * zr + p.1 * χ₀ * zi : ℝ) : ℂ)) = _
  rw [← hZid]
  push_cast
  rw [hσC]
  ring

/-- Exact KMS-consistent GGL splitting identity (`eq (1519–1521)`):
$\frac{2 \mathbf{k}^2 D}{\Delta_{\mathrm{S},\mathrm{GGL}}(p)} =
\frac{1}{\Delta_{\mathrm{GGL}}(p)} + \frac{1}{\Delta_{\mathrm{GGL}}(-p)}$. -/
theorem ggl_splitting_identity {d : ℕ} {χ₀ σ₀ D Λ : ℝ} (hσ : σ₀ = D * χ₀)
    (hχ₀ : χ₀ ≠ 0) (hD : D ≠ 0) (hΛ : Λ ≠ 0) {N : ℕ} (p : FourMomentum d) (hk : ‖p.2‖ ≠ 0)
    (hΔ : deltaGGL (D : ℂ) (Λ : ℂ) N p ≠ 0) :
    (2 * (‖p.2‖ ^ 2 : ℂ) * (D : ℂ)) *
        (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N p / ((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ))) =
      1 / deltaGGL (D : ℂ) (Λ : ℂ) N p + 1 / deltaGGL (D : ℂ) (Λ : ℂ) N (-p) := by
  have hΔneg : deltaGGL (D : ℂ) (Λ : ℂ) N (-p) ≠ 0 := by
    rw [← deltaGGL_conj_eq_neg]; exact star_ne_zero.mpr hΔ
  have hkC : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hχ₀C : (χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ₀
  have hσne : (σ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ ▸ mul_ne_zero hD hχ₀)
  have hσC : (σ₀ : ℂ) = (D : ℂ) * (χ₀ : ℂ) := by exact_mod_cast hσ
  have hnum := kSqSigma_num_eq hσ hΛ N p
  dsimp only at hnum
  let Z : ℂ := (1 - Complex.I * (p.1 : ℂ) / (Λ : ℂ)) ^ N
  calc
    (2 * (‖p.2‖ ^ 2 : ℂ) * (D : ℂ)) *
        (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N p / ((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ)))
      = ((D : ℂ) / (σ₀ : ℂ)) *
          (2 * (((‖p.2‖ ^ 2 * σ₀ * Z.re + p.1 * χ₀ * Z.im : ℝ) : ℂ)) /
            (deltaGGL (D : ℂ) (Λ : ℂ) N p * deltaGGL (D : ℂ) (Λ : ℂ) N (-p))) := by
        rw [kSqSigmaOverDeltaSymGGL_def, deltaGGL_norm_sq_eq D Λ N p]
        dsimp only [Z]
        field_simp [hkC, hσne, hΔ, hΔneg]
    _ = ((D : ℂ) / ((D : ℂ) * (χ₀ : ℂ))) *
          ((χ₀ : ℂ) * (deltaGGL (D : ℂ) (Λ : ℂ) N (-p) + deltaGGL (D : ℂ) (Λ : ℂ) N p) /
            (deltaGGL (D : ℂ) (Λ : ℂ) N p * deltaGGL (D : ℂ) (Λ : ℂ) N (-p))) := by
        rw [hnum, hσC]
    _ = 1 / deltaGGL (D : ℂ) (Λ : ℂ) N p + 1 / deltaGGL (D : ℂ) (Λ : ℂ) N (-p) := by
        field_simp [hDC, hχ₀C, hΔ, hΔneg]

/-- KMS-consistent partial-fraction splitting for the GGL-regularised symmetric propagator
(`eq (1152–1154)`, `eq (1511–1523)`), valid for all wavevectors including $\mathbf{k} = 0$. -/
theorem propRRGGL_split {d : ℕ} {χ₀ σ₀ D Λ β hb : ℝ} (hσ : σ₀ = D * χ₀)
    (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hΛ : Λ ≠ 0) {N : ℕ} (p : FourMomentum d) (hω : p.1 ≠ 0)
    (hΔ : deltaGGL (D : ℂ) (Λ : ℂ) N p ≠ 0) :
    propRRGGL χ₀ σ₀ D Λ β hb N p =
      (freqD (hb : ℂ) (p.1 : ℂ) / ((χ₀ : ℂ) * (p.1 : ℂ) ^ 2 * (β : ℂ))) *
        (1 / deltaGGL (D : ℂ) (Λ : ℂ) N p + 1 / deltaGGL (D : ℂ) (Λ : ℂ) N (-p)) := by
  have hΔneg : deltaGGL (D : ℂ) (Λ : ℂ) N (-p) ≠ 0 := by
    rw [← deltaGGL_conj_eq_neg]; exact star_ne_zero.mpr hΔ
  have hχ₀C : (χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ₀
  have hωC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hnum := kSqSigma_num_eq hσ hΛ N p
  dsimp only at hnum
  let Z : ℂ := (1 - Complex.I * (p.1 : ℂ) / (Λ : ℂ)) ^ N
  calc
    propRRGGL χ₀ σ₀ D Λ β hb N p
      = (freqD (hb : ℂ) (p.1 : ℂ) / ((χ₀ : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 * (β : ℂ))) *
          (2 * (((‖p.2‖ ^ 2 * σ₀ * Z.re + p.1 * χ₀ * Z.im : ℝ) : ℂ)) /
            (deltaGGL (D : ℂ) (Λ : ℂ) N p * deltaGGL (D : ℂ) (Λ : ℂ) N (-p))) := by
        rw [propRRGGL_def, kSqSigmaOverDeltaSymGGL_def, deltaGGL_norm_sq_eq D Λ N p]
        dsimp only [Z]
        field_simp [hχ₀C, hωC, hβC, hΔ, hΔneg]
    _ = (freqD (hb : ℂ) (p.1 : ℂ) / ((χ₀ : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 * (β : ℂ))) *
          ((χ₀ : ℂ) * (deltaGGL (D : ℂ) (Λ : ℂ) N (-p) + deltaGGL (D : ℂ) (Λ : ℂ) N p) /
            (deltaGGL (D : ℂ) (Λ : ℂ) N p * deltaGGL (D : ℂ) (Λ : ℂ) N (-p))) := by
        rw [hnum]
    _ = (freqD (hb : ℂ) (p.1 : ℂ) / ((χ₀ : ℂ) * (p.1 : ℂ) ^ 2 * (β : ℂ))) *
          (1 / deltaGGL (D : ℂ) (Λ : ℂ) N p + 1 / deltaGGL (D : ℂ) (Λ : ℂ) N (-p)) := by
        field_simp [hχ₀C, hωC, hβC, hΔ, hΔneg]

/-- Setting GGL exponent `N = 0` recovers the unregularised symmetric propagator `propRR`. -/
theorem propRRGGL_zero_exp {d : ℕ} (χ₀ σ₀ D Λ β hb : ℝ) (p : FourMomentum d) :
    propRRGGL χ₀ σ₀ D Λ β hb 0 p =
      propRR (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) (hb : ℂ) (D : ℂ) p := by
  rw [propRRGGL_def, kSqSigmaOverDeltaSymGGL_def, propRR_def, deltaGGL_def]
  dsimp only
  rw [pow_zero, mul_one, Complex.one_re, Complex.one_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, mul_comm (starRingEnd ℂ _),
    show starRingEnd ℂ (diffusiveDenom (D : ℂ) p) = diffusiveDenom (D : ℂ) (-p) by
      rw [diffusiveDenom_def, diffusiveDenom_def]
      simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
        Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]
      ring,
    diffusiveDenom_mul_neg]
  push_cast
  ring

/-! ### 3. Half-Plane Cauchy Contour Closure and GGL Loop Vanishing (`main.tex:1612–1678`) -/

/-- Any function continuous on the closed upper half-plane $\{\mathrm{Im}\;z \ge 0\}$ with
$\|F(z)\| \le C / \|z\|^2$ for $\|z\| \ge R_0 > 0$ is Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_of_uhp_bound {F : ℂ → ℂ} (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hbound : ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2) :
    Integrable (fun x : ℝ ↦ F (x : ℂ)) := by
  obtain ⟨C, R₀, hR₀, hC⟩ := hbound
  have hFx : Continuous fun x : ℝ ↦ F (x : ℂ) :=
    hcont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp
  let R₁ : ℝ := max R₀ 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image (continuous_norm.comp hFx)).bddAbove
  let M : ℝ := max M₀ 0
  let Cpos : ℝ := max C 0
  let K : ℝ := max (M * (1 + R₁ ^ 2)) (2 * Cpos)
  refine (integrable_inv_one_add_sq.const_mul K).mono' hFx.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rcases le_or_gt |x| R₁ with hx | hx
  · have hmem : ‖F (x : ℂ)‖ ∈ (fun t : ℝ ↦ ‖F (t : ℂ)‖) '' Icc (-R₁) R₁ :=
      ⟨x, abs_le.mp hx, rfl⟩
    have hxM : ‖F (x : ℂ)‖ ≤ M := (hM₀ hmem).trans (le_max_left _ _)
    have hx_sq : x ^ 2 ≤ R₁ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h1x_le : 1 + x ^ 2 ≤ 1 + R₁ ^ 2 := by linarith
    calc
      ‖F (x : ℂ)‖ ≤ M := hxM
      _ = (M * (1 + R₁ ^ 2)) * (1 + R₁ ^ 2)⁻¹ := by
        rw [mul_inv_cancel_right₀ (by positivity)]
      _ ≤ (M * (1 + R₁ ^ 2)) * (1 + x ^ 2)⁻¹ := by
        gcongr
      _ ≤ K * (1 + x ^ 2)⁻¹ := by
        gcongr; exact le_max_left _ _
  · have hxR₀ : R₀ ≤ ‖(x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (le_max_left R₀ 1).trans hx.le
    have hx1 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ ((le_max_right R₀ 1).trans hx.le)
    have hFbd := hC (x : ℂ) (by simp) hxR₀
    have hnormx : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnormx] at hFbd
    have h2x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by linarith
    have hCbd : C / x ^ 2 ≤ (2 * Cpos) * (1 + x ^ 2)⁻¹ := by
      calc
        C / x ^ 2 ≤ Cpos / x ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg x)
        _ = (2 * Cpos) * (2 * x ^ 2)⁻¹ := by
          rw [mul_inv, div_eq_mul_inv]; ring
        _ ≤ (2 * Cpos) * (1 + x ^ 2)⁻¹ := by gcongr
    exact hFbd.trans (hCbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Upper half-plane Cauchy contour closure vanishing: if `F` is continuous on
$\{\mathrm{Im}\;z \ge 0\}$, differentiable on $\{\mathrm{Im}\;z > 0\}$, and satisfies
$\|F(z)\| \le C / \|z\|^2$ for $\|z\| \ge R_0 > 0$, then $\int_{-\infty}^\infty F(x)\,dx = 0$. -/
theorem integral_eq_zero_of_uhp_holomorphic {F : ℂ → ℂ}
    (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2) :
    ∫ x : ℝ, F (x : ℂ) = 0 := by
  have hint := integrable_of_uhp_bound hcont hbound
  obtain ⟨C, R₀, hR₀, hC⟩ := hbound
  have hrect (L : ℝ) (hL : 0 < L) : rectIntegral F (-L) L 0 L = 0 := by
    have hbox_cont : ContinuousOn F (uIcc (-L) L ×ℂ uIcc 0 L) := by
      rw [uIcc_of_le hL.le]
      exact hcont.mono fun z hz ↦ hz.2.1
    have hbox_diff : ∀ z ∈
        (Ioo (min (-L) L) (max (-L) L) ×ℂ Ioo (min 0 L) (max 0 L)) \ (∅ : Set ℂ),
        DifferentiableAt ℂ F z := by
      rintro z ⟨hz, _⟩
      rw [min_eq_left hL.le, max_eq_right hL.le] at hz
      exact hdiff.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz.2.1)
    have hz0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      F ⟨-L, 0⟩ ⟨L, L⟩ ∅ countable_empty hbox_cont hbox_diff
    simpa [rectIntegral_def, smul_eq_mul] using hz0
  let C₀ : ℝ := max C 0
  have hC₀ (z : ℂ) (hz : 0 ≤ z.im) (hzR : R₀ ≤ ‖z‖) : ‖F z‖ ≤ C₀ / ‖z‖ ^ 2 :=
    (hC z hz hzR).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have htop : Tendsto (fun L : ℝ ↦ ∫ x : ℝ in (-L)..L, F ((x : ℂ) + (L : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using (tendsto_inv_atTop_zero.const_mul (2 * C₀))))
    filter_upwards [eventually_ge_atTop R₀] with L hL
    have hL_pos : 0 < L := lt_of_lt_of_le hR₀ hL
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L) (b := L)
      (f := fun x : ℝ ↦ F ((x : ℂ) + (L : ℂ) * Complex.I)) (C := C₀ / L ^ 2) fun x _ ↦ by
        have him : 0 ≤ ((x : ℂ) + (L : ℂ) * Complex.I).im := by simp [hL_pos.le]
        have hnz : L ≤ ‖(x : ℂ) + (L : ℂ) * Complex.I‖ := by
          have habs := Complex.abs_im_le_norm ((x : ℂ) + (L : ℂ) * Complex.I)
          simpa [abs_of_pos hL_pos] using habs
        exact (hC₀ _ him (hL.trans hnz)).trans
          (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
            (pow_le_pow_left₀ hL_pos.le hnz 2))
    rw [sub_neg_eq_add, show L + L = 2 * L by ring, abs_of_pos (by positivity)] at hbd
    exact hbd.trans_eq (by field_simp [hL_pos.ne'])
  have hside (s : ℝ) (hs : |s| = 1) :
      Tendsto (fun L : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..L, F (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using (tendsto_inv_atTop_zero.const_mul C₀)))
    filter_upwards [eventually_ge_atTop R₀] with L hL
    have hL_pos : 0 < L := lt_of_lt_of_le hR₀ hL
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun y : ℝ ↦ F (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (C := C₀ / L ^ 2)
      fun y hy ↦ by
        rw [uIoc_of_le hL_pos.le] at hy
        have him : 0 ≤ (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy.1.le]
        have hnz : L ≤ ‖((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
          have habs := abs_re_le_norm (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          simpa [abs_mul, hs, abs_of_pos hL_pos] using habs
        exact (hC₀ _ him (hL.trans hnz)).trans
          (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
            (pow_le_pow_left₀ hL_pos.le hnz 2))
    rw [sub_zero, abs_of_pos hL_pos] at hbd
    exact hbd.trans_eq (by field_simp [hL_pos.ne'])
  have hbot : Tendsto (fun L : ℝ ↦ ∫ x : ℝ in (-L)..L, F (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, F (x : ℂ))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hdiff_lim : Tendsto (fun L : ℝ ↦ rectIntegral F (-L) L 0 L +
      (∫ x : ℝ in (-L)..L, F ((x : ℂ) + (L : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..L, F (((1 * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..L, F (((-1 * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (∫ x : ℝ, F (x : ℂ))) := by
    refine hbot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    rw [rectIntegral_def]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, one_mul, Complex.ofReal_neg, neg_mul]
    ring
  have hzero_lim : Tendsto (fun L : ℝ ↦ rectIntegral F (-L) L 0 L +
      (∫ x : ℝ in (-L)..L, F ((x : ℂ) + (L : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..L, F (((1 * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..L, F (((-1 * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    have hrect_lim : Tendsto (fun L : ℝ ↦ rectIntegral F (-L) L 0 L) atTop (𝓝 0) :=
      tendsto_const_nhds.congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ (hrect L hL).symm)
    simpa using (((hrect_lim.add htop).sub ((hside 1 (by norm_num)).const_mul Complex.I)).add
      ((hside (-1) (by norm_num)).const_mul Complex.I))
  exact tendsto_nhds_unique hdiff_lim hzero_lim

/-- Lower half-plane Cauchy contour closure vanishing: if `F` is continuous on
$\{\mathrm{Im}\;z \le 0\}$, differentiable on $\{\mathrm{Im}\;z < 0\}$, and satisfies
$\|F(z)\| \le C / \|z\|^2$ for $\|z\| \ge R_0 > 0$, then $\int_{-\infty}^\infty F(x)\,dx = 0$. -/
theorem integral_eq_zero_of_lhp_holomorphic {F : ℂ → ℂ}
    (hcont : ContinuousOn F {z : ℂ | z.im ≤ 0})
    (hdiff : DifferentiableOn ℂ F {z : ℂ | z.im < 0})
    (hbound : ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, z.im ≤ 0 → R₀ ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2) :
    ∫ x : ℝ, F (x : ℂ) = 0 := by
  let G : ℂ → ℂ := fun z ↦ F (-z)
  have hGcont : ContinuousOn G {z : ℂ | 0 ≤ z.im} :=
    hcont.comp continuousOn_neg fun z hz ↦ by simpa using neg_nonpos.mpr hz
  have hGdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
    hdiff.comp differentiable_neg.differentiableOn fun z hz ↦ by simpa using neg_lt_zero.mpr hz
  obtain ⟨C, R₀, hR₀, hC⟩ := hbound
  have hGbd : ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → ‖G z‖ ≤ C / ‖z‖ ^ 2 :=
    ⟨C, R₀, hR₀, fun z hz hzR ↦ by
      simpa [G, norm_neg] using hC (-z) (by simpa using neg_nonpos.mpr hz) (by simpa using hzR)⟩
  have hG0 := integral_eq_zero_of_uhp_holomorphic hGcont hGdiff hGbd
  have hneg : (∫ x : ℝ, F (x : ℂ)) = ∫ x : ℝ, G (x : ℂ) := by
    rw [← integral_neg_eq_self (fun x : ℝ ↦ F (x : ℂ))]; congr 1; ext x; simp [G]
  rw [hneg, hG0]

private lemma polynomial_norm_le_deg {P : Polynomial ℂ} {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖P.eval z‖ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * ‖z‖ ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)

private lemma polynomial_continuous (P : Polynomial ℂ) : Continuous (fun z : ℂ ↦ P.eval z) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private lemma polynomial_differentiable (P : Polynomial ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private lemma norm_linear_factor_pow_ge {α β : ℂ} (hα : α ≠ 0) (m : ℕ) {z : ℂ}
    (hz : 2 * ‖β‖ / ‖α‖ ≤ ‖z‖) :
    (‖α‖ / 2) ^ m * ‖z‖ ^ m ≤ ‖(α * z + β) ^ m‖ := by
  have h1 : ‖α‖ / 2 * ‖z‖ ≤ ‖α * z + β‖ := by
    have hαz : 2 * ‖β‖ ≤ ‖α‖ * ‖z‖ := by
      simpa [mul_comm] using (div_le_iff₀ (norm_pos_iff.mpr hα)).mp hz
    have htri := norm_sub_norm_le (α * z) (-β)
    rw [sub_neg_eq_add, norm_neg, norm_mul] at htri
    linarith
  rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 m

private lemma ggl_factor_re_pos {a : ℂ} {Λ : ℝ} (ha : 0 < a.re) (hΛ : 0 < Λ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    a - Complex.I * z ≠ 0 ∧ 1 - Complex.I * z / (Λ : ℂ) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_sub, sub_neg_eq_add, Complex.zero_re] at hre
    linarith
  · have hre := congrArg Complex.re h
    rw [show 1 - Complex.I * z / (Λ : ℂ) = 1 - ((Λ⁻¹ : ℝ) : ℂ) * (Complex.I * z) by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hΛ.ne']] at hre
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.I_re, Complex.I_im, one_mul, zero_sub,
      Complex.zero_re] at hre
    linarith [mul_nonneg (inv_nonneg.mpr hΛ.le) hz]

/-- Purely retarded single-pole GGL vanishing (`main.tex:1657, 1678`): for any polynomial $P$,
$\mathrm{Re}(a) > 0$, $\Lambda > 0$, and GGL exponent $N \ge \deg P + 1$, the frequency integral
of $P(\omega') / \bigl((a - i\omega')(1 - i\omega'/\Lambda)^N\bigr)$ vanishes identically. -/
theorem ggl_retarded_one_pole_integral_zero {a : ℂ} {Λ : ℝ} (ha : 0 < a.re) (hΛ : 0 < Λ)
    {N : ℕ} (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ N) :
    ∫ ω' : ℝ, P.eval (ω' : ℂ) /
        ((a - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) = 0 := by
  let F : ℂ → ℂ := fun z ↦
    P.eval z / ((a - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N)
  have hne (z : ℂ) (hz : 0 ≤ z.im) :
      (a - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N ≠ 0 := by
    obtain ⟨h1, h2⟩ := ggl_factor_re_pos ha hΛ hz
    exact mul_ne_zero h1 (pow_ne_zero N h2)
  have hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im} := by
    have hden_cont : Continuous fun w : ℂ ↦
        (a - Complex.I * w) * (1 - Complex.I * w / (Λ : ℂ)) ^ N := by fun_prop
    intro z hz
    exact (ContinuousAt.div (polynomial_continuous P).continuousAt hden_cont.continuousAt
      (hne z hz)).continuousWithinAt
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    have hden_diff : Differentiable ℂ fun w : ℂ ↦
        (a - Complex.I * w) * (1 - Complex.I * w / (Λ : ℂ)) ^ N := by fun_prop
    intro z hz
    exact (DifferentiableAt.div (polynomial_differentiable P).differentiableAt
      hden_diff.differentiableAt (hne z hz.le)).differentiableWithinAt
  have hΛC : (-Complex.I / (Λ : ℂ)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hΛ.ne')
  have hnormI : 0 < ‖-Complex.I‖ := norm_pos_iff.mpr (neg_ne_zero.mpr Complex.I_ne_zero)
  let Cₚ : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  let R₀ : ℝ := max (max (2 * ‖a‖ / ‖-Complex.I‖) (2 * ‖(1 : ℂ)‖ / ‖-Complex.I / (Λ : ℂ)‖)) 1
  let cden : ℝ := (‖-Complex.I‖ / 2) ^ 1 * (‖-Complex.I / (Λ : ℂ)‖ / 2) ^ N
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcden_pos : 0 < cden := by positivity
  refine integral_eq_zero_of_uhp_holomorphic hcont hdiff ⟨Cₚ / cden, R₀, hR₀_pos, fun z _ hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hR1 : 2 * ‖a‖ / ‖-Complex.I‖ ≤ ‖z‖ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hz
  have hR2 : 2 * ‖(1 : ℂ)‖ / ‖-Complex.I / (Λ : ℂ)‖ ≤ ‖z‖ :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hz
  have hd1 := norm_linear_factor_pow_ge (neg_ne_zero.mpr Complex.I_ne_zero) 1 hR1
  have hd2 := norm_linear_factor_pow_ge hΛC N hR2
  rw [show (-Complex.I * z + a) ^ 1 = a - Complex.I * z by ring] at hd1
  rw [show (-Complex.I / (Λ : ℂ) * z + 1) ^ N = (1 - Complex.I * z / (Λ : ℂ)) ^ N by
    congr 1; ring] at hd2
  have hden : cden * ‖z‖ ^ (1 + N) ≤
      ‖(a - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N‖ := by
    rw [norm_mul, pow_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _))
    dsimp only [cden]; ring
  have hnum : ‖P.eval z‖ * ‖z‖ ^ 2 ≤ Cₚ * ‖z‖ ^ (1 + N) := by
    calc
      ‖P.eval z‖ * ‖z‖ ^ 2 ≤ (Cₚ * ‖z‖ ^ P.natDegree) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (polynomial_norm_le_deg hz1) (sq_nonneg _)
      _ = Cₚ * ‖z‖ ^ (P.natDegree + 2) := by rw [mul_assoc, ← pow_add]
      _ ≤ Cₚ * ‖z‖ ^ (1 + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (by positivity)
  rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
  calc
    ‖P.eval z‖ * ‖z‖ ^ 2 ≤ Cₚ * ‖z‖ ^ (1 + N) := hnum
    _ = (Cₚ / cden) * (cden * ‖z‖ ^ (1 + N)) := by field_simp [hcden_pos.ne']
    _ ≤ (Cₚ / cden) * ‖(a - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N‖ := by gcongr

/-- Purely advanced single-pole GGL vanishing (`main.tex:1678`): reflection of
`ggl_retarded_one_pole_integral_zero` via $\omega' \mapsto -\omega'$. -/
theorem ggl_advanced_one_pole_integral_zero {a : ℂ} {Λ : ℝ} (ha : 0 < a.re) (hΛ : 0 < Λ)
    {N : ℕ} (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ N) :
    ∫ ω' : ℝ, P.eval (ω' : ℂ) /
        ((a + Complex.I * (ω' : ℂ)) * (1 + Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) = 0 := by
  let Q : Polynomial ℂ := P.comp (-Polynomial.X)
  have hdegX : (-Polynomial.X : Polynomial ℂ).natDegree = 1 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hQ_le : Q.natDegree ≤ P.natDegree := by
    simpa [Q, hdegX] using (Polynomial.natDegree_comp_le (p := P) (q := -Polynomial.X))
  have hQ_deg : Q.natDegree + 1 ≤ N := (Nat.add_le_add_right hQ_le 1).trans hN
  rw [← integral_neg_eq_self]
  convert ggl_retarded_one_pole_integral_zero ha hΛ Q hQ_deg using 3 with ω'
  · simp only [Q, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Complex.ofReal_neg,
      mul_neg, neg_div]
    ring_nf

/-- Exact GGL vanishing of the 4-point symmetric tadpole `corr4-rr` (`eq (1652–1657)`) for any
polynomial truncation $P(\omega')$ of $\mathfrak{D}(\omega')$ with $\deg P + 1 \le N$. -/
theorem ggl_corr4_rr_poly_integral_zero {d : ℕ} {χ₀ σ₀ D Λ : ℝ}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ)
    {k' : EuclideanSpace ℝ (Fin d)} (hk' : k' ≠ 0) {N : ℕ}
    (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ N) :
    ∫ ω' : ℝ, P.eval (ω' : ℂ) * (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
        (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N (ω', k') / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ))) = 0 := by
  have hk_norm : ‖k'‖ ≠ 0 := norm_ne_zero_iff.mpr hk'
  have ha_pos : 0 < ((D : ℂ) * (‖k'‖ ^ 2 : ℂ)).re := by
    rw [show (D : ℂ) * (‖k'‖ ^ 2 : ℂ) = ((D * ‖k'‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact mul_pos hD (sq_pos_of_ne_zero hk_norm)
  have hcongr : ∀ ω' : ℝ,
      P.eval (ω' : ℂ) * (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
          (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N (ω', k') / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ))) =
        P.eval (ω' : ℂ) /
          (((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * (ω' : ℂ)) *
            (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) +
        P.eval (ω' : ℂ) /
          (((D : ℂ) * (‖k'‖ ^ 2 : ℂ) + Complex.I * (ω' : ℂ)) *
            (1 + Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) := fun ω' ↦ by
    obtain ⟨h1, h2⟩ := ggl_factor_re_pos ha_pos hΛ (show (0 : ℝ) ≤ (ω' : ℂ).im by simp)
    have hΔ : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k') ≠ 0 := by
      rw [deltaGGL_def, diffusiveDenom_def]
      exact mul_ne_zero h1 (pow_ne_zero N h2)
    have hsp := ggl_splitting_identity hσ hχ₀ hD.ne' hΛ.ne' (ω', k') hk_norm hΔ
    rw [mul_assoc, hsp, mul_add, mul_one_div, mul_one_div, deltaGGL_def, deltaGGL_def,
      diffusiveDenom_def, diffusiveDenom_def]
    simp only [Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg, mul_neg,
      sub_neg_eq_add, neg_div]
  simp_rw [hcongr]
  have hint1 : Integrable (fun ω' : ℝ ↦ P.eval (ω' : ℂ) /
      (((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * (ω' : ℂ)) *
        (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N)) := by
    have hne (z : ℂ) (hz : 0 ≤ z.im) :
        ((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N ≠ 0 := by
      obtain ⟨h1, h2⟩ := ggl_factor_re_pos ha_pos hΛ hz; exact mul_ne_zero h1 (pow_ne_zero N h2)
    have hden_cont : Continuous fun w : ℂ ↦
        ((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * w) * (1 - Complex.I * w / (Λ : ℂ)) ^ N := by
      fun_prop
    have hcont : ContinuousOn (fun z : ℂ ↦ P.eval z /
        (((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N))
        {z : ℂ | 0 ≤ z.im} := fun z hz ↦
      (ContinuousAt.div (polynomial_continuous P).continuousAt hden_cont.continuousAt
        (hne z hz)).continuousWithinAt
    let Cₚ : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
    let R₀ : ℝ := max (max (2 * ‖(D : ℂ) * (‖k'‖ ^ 2 : ℂ)‖ / ‖-Complex.I‖)
      (2 * ‖(1 : ℂ)‖ / ‖-Complex.I / (Λ : ℂ)‖)) 1
    let cden : ℝ := (‖-Complex.I‖ / 2) ^ 1 * (‖-Complex.I / (Λ : ℂ)‖ / 2) ^ N
    have hΛC : (-Complex.I / (Λ : ℂ)) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hΛ.ne')
    have hnormI : 0 < ‖-Complex.I‖ := norm_pos_iff.mpr (neg_ne_zero.mpr Complex.I_ne_zero)
    have hcden_pos : 0 < cden := by positivity
    refine integrable_of_uhp_bound hcont ⟨Cₚ / cden, R₀, lt_of_lt_of_le zero_lt_one
      (le_max_right _ _), fun z _ hz ↦ ?_⟩
    have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hd1 := norm_linear_factor_pow_ge (neg_ne_zero.mpr Complex.I_ne_zero) 1
      ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hz)
    have hd2 := norm_linear_factor_pow_ge hΛC N
      ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hz)
    rw [show (-Complex.I * z + (D : ℂ) * (‖k'‖ ^ 2 : ℂ)) ^ 1 =
        (D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z by ring] at hd1
    rw [show (-Complex.I / (Λ : ℂ) * z + 1) ^ N = (1 - Complex.I * z / (Λ : ℂ)) ^ N by
        congr 1; ring] at hd2
    have hden : cden * ‖z‖ ^ (1 + N) ≤
        ‖((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) *
          (1 - Complex.I * z / (Λ : ℂ)) ^ N‖ := by
      rw [norm_mul, pow_add]
      refine le_trans (le_of_eq ?_) (mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _))
      dsimp only [cden]; ring
    rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
    calc
      ‖P.eval z‖ * ‖z‖ ^ 2 ≤ (Cₚ * ‖z‖ ^ P.natDegree) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (polynomial_norm_le_deg hz1) (sq_nonneg _)
      _ = Cₚ * ‖z‖ ^ (P.natDegree + 2) := by rw [mul_assoc, ← pow_add]
      _ ≤ Cₚ * ‖z‖ ^ (1 + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (by positivity)
      _ = (Cₚ / cden) * (cden * ‖z‖ ^ (1 + N)) := by field_simp [hcden_pos.ne']
      _ ≤ (Cₚ / cden) * ‖((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) *
          (1 - Complex.I * z / (Λ : ℂ)) ^ N‖ := by gcongr
  have hint2 : Integrable (fun ω' : ℝ ↦ P.eval (ω' : ℂ) /
      (((D : ℂ) * (‖k'‖ ^ 2 : ℂ) + Complex.I * (ω' : ℂ)) *
        (1 + Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N)) := by
    let Q : Polynomial ℂ := P.comp (-Polynomial.X)
    have hdegX : (-Polynomial.X : Polynomial ℂ).natDegree = 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    have hQ_le : Q.natDegree ≤ P.natDegree := by
      simpa [Q, hdegX] using (Polynomial.natDegree_comp_le (p := P) (q := -Polynomial.X))
    have hQ_deg : Q.natDegree + 1 ≤ N := (Nat.add_le_add_right hQ_le 1).trans hN
    have hne (z : ℂ) (hz : 0 ≤ z.im) :
        ((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N ≠ 0 := by
      obtain ⟨h1, h2⟩ := ggl_factor_re_pos ha_pos hΛ hz; exact mul_ne_zero h1 (pow_ne_zero N h2)
    have hden_cont : Continuous fun w : ℂ ↦
        ((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * w) * (1 - Complex.I * w / (Λ : ℂ)) ^ N := by
      fun_prop
    have hcont : ContinuousOn (fun z : ℂ ↦ Q.eval z /
        (((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N))
        {z : ℂ | 0 ≤ z.im} := fun z hz ↦
      (ContinuousAt.div (polynomial_continuous Q).continuousAt hden_cont.continuousAt
        (hne z hz)).continuousWithinAt
    let Cq : ℝ := ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖
    let R₀ : ℝ := max (max (2 * ‖(D : ℂ) * (‖k'‖ ^ 2 : ℂ)‖ / ‖-Complex.I‖)
      (2 * ‖(1 : ℂ)‖ / ‖-Complex.I / (Λ : ℂ)‖)) 1
    let cden : ℝ := (‖-Complex.I‖ / 2) ^ 1 * (‖-Complex.I / (Λ : ℂ)‖ / 2) ^ N
    have hΛC : (-Complex.I / (Λ : ℂ)) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hΛ.ne')
    have hnormI : 0 < ‖-Complex.I‖ := norm_pos_iff.mpr (neg_ne_zero.mpr Complex.I_ne_zero)
    have hcden_pos : 0 < cden := by positivity
    have hintQ := integrable_of_uhp_bound hcont ⟨Cq / cden, R₀, lt_of_lt_of_le zero_lt_one
      (le_max_right _ _), fun z _ hz ↦ by
        have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
        have hd1 := norm_linear_factor_pow_ge (neg_ne_zero.mpr Complex.I_ne_zero) 1
          ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hz)
        have hd2 := norm_linear_factor_pow_ge hΛC N
          ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hz)
        rw [show (-Complex.I * z + (D : ℂ) * (‖k'‖ ^ 2 : ℂ)) ^ 1 =
            (D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z by ring] at hd1
        rw [show (-Complex.I / (Λ : ℂ) * z + 1) ^ N = (1 - Complex.I * z / (Λ : ℂ)) ^ N by
            congr 1; ring] at hd2
        have hden : cden * ‖z‖ ^ (1 + N) ≤
            ‖((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) *
              (1 - Complex.I * z / (Λ : ℂ)) ^ N‖ := by
          rw [norm_mul, pow_add]
          refine le_trans (le_of_eq ?_) (mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _))
          dsimp only [cden]; ring
        rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
        calc
          ‖Q.eval z‖ * ‖z‖ ^ 2 ≤ (Cq * ‖z‖ ^ Q.natDegree) * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (polynomial_norm_le_deg hz1) (sq_nonneg _)
          _ = Cq * ‖z‖ ^ (Q.natDegree + 2) := by rw [mul_assoc, ← pow_add]
          _ ≤ Cq * ‖z‖ ^ (1 + N) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (by positivity)
          _ = (Cq / cden) * (cden * ‖z‖ ^ (1 + N)) := by field_simp [hcden_pos.ne']
          _ ≤ (Cq / cden) * ‖((D : ℂ) * (‖k'‖ ^ 2 : ℂ) - Complex.I * z) *
              (1 - Complex.I * z / (Λ : ℂ)) ^ N‖ := by gcongr⟩
    convert hintQ.comp_neg using 1
    ext ω'
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Complex.ofReal_neg,
      mul_neg, neg_div]
    ring_nf
  rw [integral_add hint1 hint2, ggl_retarded_one_pole_integral_zero ha_pos hΛ P hN,
    ggl_advanced_one_pole_integral_zero ha_pos hΛ P hN, add_zero]

/-- Purely retarded two-pole GGL vanishing (`main.tex:1612–1633`): covers both `corr3x3-rara` /
`corr3x3-rara-nonunitary` and the $1/\Delta_{\mathrm{GGL}}(-p'')$ piece of `corr3x3-rarr` for any
polynomial truncation $P(\omega')$ with $\deg P \le 2N$. -/
theorem ggl_retarded_two_pole_integral_zero {a₁ a₂ : ℂ} {Λ : ℝ} (ha₁ : 0 < a₁.re)
    (ha₂ : 0 < a₂.re) (hΛ : 0 < Λ) (ω : ℝ) {N : ℕ} (P : Polynomial ℂ) (hN : P.natDegree ≤ 2 * N) :
    ∫ ω' : ℝ, P.eval (ω' : ℂ) /
        (((a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) *
          ((a₂ - Complex.I * ((ω' : ℂ) - (ω : ℂ))) *
            (1 - Complex.I * ((ω' : ℂ) - (ω : ℂ)) / (Λ : ℂ)) ^ N)) = 0 := by
  let den (z : ℂ) : ℂ :=
    ((a₁ - Complex.I * z) * (1 - Complex.I * z / (Λ : ℂ)) ^ N) *
      ((a₂ - Complex.I * (z - (ω : ℂ))) * (1 - Complex.I * (z - (ω : ℂ)) / (Λ : ℂ)) ^ N)
  let F : ℂ → ℂ := fun z ↦ P.eval z / den z
  have hne (z : ℂ) (hz : 0 ≤ z.im) : den z ≠ 0 := by
    obtain ⟨h1, h2⟩ := ggl_factor_re_pos ha₁ hΛ hz
    have hzω : 0 ≤ (z - (ω : ℂ)).im := by simpa using hz
    obtain ⟨h3, h4⟩ := ggl_factor_re_pos ha₂ hΛ hzω
    exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero N h2)) (mul_ne_zero h3 (pow_ne_zero N h4))
  have hden_cont : Continuous den := by fun_prop
  have hden_diff : Differentiable ℂ den := by fun_prop
  have hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im} := fun z hz ↦
    (ContinuousAt.div (polynomial_continuous P).continuousAt hden_cont.continuousAt
      (hne z hz)).continuousWithinAt
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := fun z hz ↦
    (DifferentiableAt.div (polynomial_differentiable P).differentiableAt
      hden_diff.differentiableAt (hne z hz.le)).differentiableWithinAt
  have hΛC : (-Complex.I / (Λ : ℂ)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hΛ.ne')
  have hnormI : 0 < ‖-Complex.I‖ := norm_pos_iff.mpr (neg_ne_zero.mpr Complex.I_ne_zero)
  let Cₚ : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  let b₂ : ℂ := a₂ + Complex.I * (ω : ℂ)
  let b₃ : ℂ := 1 + Complex.I * (ω : ℂ) / (Λ : ℂ)
  let R₀ : ℝ := max (max (max (2 * ‖a₁‖ / ‖-Complex.I‖) (2 * ‖(1 : ℂ)‖ / ‖-Complex.I / (Λ : ℂ)‖))
    (max (2 * ‖b₂‖ / ‖-Complex.I‖) (2 * ‖b₃‖ / ‖-Complex.I / (Λ : ℂ)‖))) 1
  let cden : ℝ :=
    (‖-Complex.I‖ / 2) ^ 1 * (‖-Complex.I / (Λ : ℂ)‖ / 2) ^ N *
      ((‖-Complex.I‖ / 2) ^ 1 * (‖-Complex.I / (Λ : ℂ)‖ / 2) ^ N)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcden_pos : 0 < cden := by positivity
  refine integral_eq_zero_of_uhp_holomorphic hcont hdiff ⟨Cₚ / cden, R₀, hR₀_pos, fun z _ hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hR1 : 2 * ‖a₁‖ / ‖-Complex.I‖ ≤ ‖z‖ :=
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)).trans hz
  have hR2 : 2 * ‖(1 : ℂ)‖ / ‖-Complex.I / (Λ : ℂ)‖ ≤ ‖z‖ :=
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)).trans hz
  have hR3 : 2 * ‖b₂‖ / ‖-Complex.I‖ ≤ ‖z‖ :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hz
  have hR4 : 2 * ‖b₃‖ / ‖-Complex.I / (Λ : ℂ)‖ ≤ ‖z‖ :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hz
  have hd1 := norm_linear_factor_pow_ge (neg_ne_zero.mpr Complex.I_ne_zero) 1 hR1
  have hd2 := norm_linear_factor_pow_ge hΛC N hR2
  have hd3 := norm_linear_factor_pow_ge (neg_ne_zero.mpr Complex.I_ne_zero) 1 hR3
  have hd4 := norm_linear_factor_pow_ge hΛC N hR4
  rw [show (-Complex.I * z + a₁) ^ 1 = a₁ - Complex.I * z by ring] at hd1
  rw [show (-Complex.I / (Λ : ℂ) * z + 1) ^ N = (1 - Complex.I * z / (Λ : ℂ)) ^ N by
    congr 1; ring] at hd2
  rw [show (-Complex.I * z + b₂) ^ 1 = a₂ - Complex.I * (z - (ω : ℂ)) by dsimp [b₂]; ring] at hd3
  rw [show (-Complex.I / (Λ : ℂ) * z + b₃) ^ N = (1 - Complex.I * (z - (ω : ℂ)) / (Λ : ℂ)) ^ N by
    dsimp [b₃]; congr 1; ring] at hd4
  have hden : cden * ‖z‖ ^ (2 * N + 2) ≤ ‖den z‖ := by
    have hA := mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _)
    have hB := mul_le_mul hd3 hd4 (by positivity) (norm_nonneg _)
    have hAB := mul_le_mul hA hB (by positivity) (by positivity)
    rw [norm_mul, norm_mul, norm_mul]
    refine le_trans (le_of_eq ?_) hAB
    dsimp only [cden]
    rw [show 2 * N + 2 = (1 + N) + (1 + N) by omega, pow_add, pow_add]
    ring
  rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
  calc
    ‖P.eval z‖ * ‖z‖ ^ 2 ≤ (Cₚ * ‖z‖ ^ P.natDegree) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (polynomial_norm_le_deg hz1) (sq_nonneg _)
    _ = Cₚ * ‖z‖ ^ (P.natDegree + 2) := by rw [mul_assoc, ← pow_add]
    _ ≤ Cₚ * ‖z‖ ^ (2 * N + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) (by positivity)
    _ = (Cₚ / cden) * (cden * ‖z‖ ^ (2 * N + 2)) := by field_simp [hcden_pos.ne']
    _ ≤ (Cₚ / cden) * ‖den z‖ := by gcongr

end

end Papers.arxiv_2601_22140

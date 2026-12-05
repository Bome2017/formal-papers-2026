module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Balk, "Extra Invariant in
   Magnetohydrodynamics of Planets and Stars", arXiv:2607.07654 (v1),
   https://arxiv.org/abs/2607.07654v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dispersion Relations, Parameters, and Spectral Integrals in MHD

This module formalizes the core definitions, physical length scales, dispersion polynomials,
Hide dispersion sign-erratum analysis, and wave frequency branches from Sections 1 and 2 of
Alexander M. Balk, *Extra Invariant in Magnetohydrodynamics of Planets and Stars*
(`arXiv:2607.07654v1`).

## Main declarations

- `isThreeWaveResonant`, `isThreeWaveInvariant`: three-wave resonance condition
  $\mathbf{k}_1 = \mathbf{k}_2 + \mathbf{k}_3$, $\omega_1 = \omega_2 + \omega_3$ and extra
  conservation law $\varphi_1 = \varphi_2 + \varphi_3$.
- `waveAction`, `zonalMomentum`, `meridionalMomentum`, `waveEnergy`, `extraInvariantIntegral`:
  wave action spectrum $N_{\mathbf{k}} = \varepsilon_{\mathbf{k}} / \omega(\mathbf{k})$ and the
  conserved momentum, energy, and extra-invariant integrals.
- `magRossbyRadius`, `anisotropyRatio`, `rossbyRadius`, `magRhinesLength`: dimensionless
  anisotropy parameter $\alpha = (A^2 + c^2)/c^2$ and length scales
  $\mathsf{m} = f A / (\beta c)$, $\mathsf{r} = c / f$, and $\ell = \sqrt{A / \beta}$.
- `smhdDispersionPoly`, `betaSmhdDispersionPoly`, `hideDispersionPoly`,
  `hideDispersionPolyRepaired`: constant-parameter SMHD, $\beta$-plane SMHD, Hide's printed
  2D Taylor–Proudman dispersion polynomial, and its sharp sign-repaired form.
- `leadingSlowFreq`, `secondOrderSlowFreq`, `padeSlowFreq`, `rossbyFreq`, `stdRossbyFreq`:
  slow magneto-Rossby asymptotic branches $O(k^3)$ and $O(k^5)$, the Padé approximant, the
  rescaled Rossby dispersion relation $\Omega(P, Q) = P (P^2 + Q^2) / (1 + P^2 + Q^2)$, and the
  standard Rossby dispersion relation $\Omega_{\mathrm{std}}(P, Q) = P / (1 + P^2 + Q^2)$.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{3w}`, `\label{I}` (Section 1)
  - `\label{rhoAlpha}` (Section 1)
  - `\label{SchecterL}`, `\label{Hide}` (Section 2)
  - `\label{0}`, `\label{Rossby}` (Section 2)

## Formalization Notes

- In `adiabatic3.tex:217`, Hide's 2D dispersion relation is written with
  $+ A^2 p^2 k^2$ (`k^2 \omega^2 - \beta p \omega + A^2 p^2 k^2 = 0`), whereas obtaining it
  from `\label{Zaqa}` via $f = 0$, opposite-sign $\beta \mapsto -\beta$ (`adiabatic3.tex:221`),
  and neglecting $\omega^4$ and $A^2 p^2$ yields $- A^2 p^2 k^2$
  (`hideDispersionPolyRepaired`). Counterexamples `hideDispersionPoly_beta_zero_no_real_root` and
  `hideDispersionPoly_opp_sign_root_opposite_sign` verify the discrepancy, while
  `betaSmhdDispersionPoly_eq_neg_hideRepaired_sub`,
  `hideDispersionPolyRepaired_beta_zero_alfven_root`, and
  `exists_hideRepaired_root_leading_asymptotic` establish the sharp repair.
-/

@[expose] public section

namespace Papers.arxiv_2607_07654

open scoped Topology
open Filter MeasureTheory

/-! ### Three-wave resonances and wave-spectrum integrals -/

/-- Three-wave resonance condition $\mathbf{k}_1 = \mathbf{k}_2 + \mathbf{k}_3$ and
$\omega(\mathbf{k}_1) = \omega(\mathbf{k}_2) + \omega(\mathbf{k}_3)$ for a dispersion relation
$\omega : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def isThreeWaveResonant (ω : ℝ × ℝ → ℝ) (k₁ k₂ k₃ : ℝ × ℝ) : Prop :=
  k₁ = k₂ + k₃ ∧ ω k₁ = ω k₂ + ω k₃

theorem isThreeWaveResonant_def (ω : ℝ × ℝ → ℝ) (k₁ k₂ k₃ : ℝ × ℝ) :
    isThreeWaveResonant ω k₁ k₂ k₃ ↔ k₁ = k₂ + k₃ ∧ ω k₁ = ω k₂ + ω k₃ :=
  Iff.rfl

/-- A kernel $\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is an extra three-wave
invariant for $\omega$ if $\varphi(\mathbf{k}_1) = \varphi(\mathbf{k}_2) + \varphi(\mathbf{k}_3)$
on every nonzero three-wave resonant triad. -/
def isThreeWaveInvariant (ω φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ k₁ k₂ k₃ : ℝ × ℝ, k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 →
    isThreeWaveResonant ω k₁ k₂ k₃ → φ k₁ = φ k₂ + φ k₃

theorem isThreeWaveInvariant_def (ω φ : ℝ × ℝ → ℝ) :
    isThreeWaveInvariant ω φ ↔
      ∀ k₁ k₂ k₃ : ℝ × ℝ, k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 →
        isThreeWaveResonant ω k₁ k₂ k₃ → φ k₁ = φ k₂ + φ k₃ :=
  Iff.rfl

/-- Any linear combination of three-wave invariants is again a three-wave invariant. -/
theorem isThreeWaveInvariant_linear_comb {ω φ ψ : ℝ × ℝ → ℝ} (a b : ℝ)
    (hφ : isThreeWaveInvariant ω φ) (hψ : isThreeWaveInvariant ω ψ) :
    isThreeWaveInvariant ω (fun k ↦ a * φ k + b * ψ k) := by
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  have h1 := hφ k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  have h2 := hψ k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  calc
    a * φ k₁ + b * ψ k₁ = a * (φ k₂ + φ k₃) + b * (ψ k₂ + ψ k₃) := by rw [h1, h2]
    _ = (a * φ k₂ + b * ψ k₂) + (a * φ k₃ + b * ψ k₃) := by ring

/-- Zonal wavevector component $p$ is conserved in three-wave interactions. -/
theorem fst_isThreeWaveInvariant (ω : ℝ × ℝ → ℝ) :
    isThreeWaveInvariant ω (fun k : ℝ × ℝ ↦ k.1) := by
  intro k₁ k₂ k₃ _ _ _ hres
  exact congrArg Prod.fst hres.1

/-- Meridional wavevector component $q$ is conserved in three-wave interactions. -/
theorem snd_isThreeWaveInvariant (ω : ℝ × ℝ → ℝ) :
    isThreeWaveInvariant ω (fun k : ℝ × ℝ ↦ k.2) := by
  intro k₁ k₂ k₃ _ _ _ hres
  exact congrArg Prod.snd hres.1

/-- Frequency $\omega(\mathbf{k})$ is conserved in three-wave interactions. -/
theorem freq_isThreeWaveInvariant (ω : ℝ × ℝ → ℝ) :
    isThreeWaveInvariant ω ω := by
  intro k₁ k₂ k₃ _ _ _ hres
  exact hres.2

/-- Wave action spectrum $N_{\mathbf{k}} = \varepsilon_{\mathbf{k}} / \omega(\mathbf{k})$
expressed in terms of the energy spectrum $\varepsilon_{\mathbf{k}}$ and dispersion $\omega$. -/
noncomputable def waveAction (ω ε : ℝ × ℝ → ℝ) (k : ℝ × ℝ) : ℝ :=
  ε k / ω k

@[simp]
theorem waveAction_apply (ω ε : ℝ × ℝ → ℝ) (k : ℝ × ℝ) :
    waveAction ω ε k = ε k / ω k :=
  rfl

/-- Zonal momentum integral $P = \int p\, N_{\mathbf{k}}\, d\mathbf{k}$. -/
noncomputable def zonalMomentum (N : ℝ × ℝ → ℝ) : ℝ :=
  ∫ k : ℝ × ℝ, k.1 * N k

theorem zonalMomentum_def (N : ℝ × ℝ → ℝ) :
    zonalMomentum N = ∫ k : ℝ × ℝ, k.1 * N k :=
  rfl

/-- Meridional momentum integral $Q = \int q\, N_{\mathbf{k}}\, d\mathbf{k}$. -/
noncomputable def meridionalMomentum (N : ℝ × ℝ → ℝ) : ℝ :=
  ∫ k : ℝ × ℝ, k.2 * N k

theorem meridionalMomentum_def (N : ℝ × ℝ → ℝ) :
    meridionalMomentum N = ∫ k : ℝ × ℝ, k.2 * N k :=
  rfl

/-- Wave energy integral $E = \int \omega(\mathbf{k})\, N_{\mathbf{k}}\, d\mathbf{k}$. -/
noncomputable def waveEnergy (ω N : ℝ × ℝ → ℝ) : ℝ :=
  ∫ k : ℝ × ℝ, ω k * N k

theorem waveEnergy_def (ω N : ℝ × ℝ → ℝ) :
    waveEnergy ω N = ∫ k : ℝ × ℝ, ω k * N k :=
  rfl

/-- Extra invariant integral $I = \int \varphi(\mathbf{k})\, N_{\mathbf{k}}\, d\mathbf{k}$. -/
noncomputable def extraInvariantIntegral (φ N : ℝ × ℝ → ℝ) : ℝ :=
  ∫ k : ℝ × ℝ, φ k * N k

theorem extraInvariantIntegral_def (φ N : ℝ × ℝ → ℝ) :
    extraInvariantIntegral φ N = ∫ k : ℝ × ℝ, φ k * N k :=
  rfl

/-- Linear combination identity for spectral integrals:
$a I[\varphi] + b I[\psi] = I[a\varphi + b\psi]$. -/
theorem extraInvariantIntegral_linear_comb {φ ψ N : ℝ × ℝ → ℝ} (a b : ℝ)
    (hφ : Integrable (fun k : ℝ × ℝ ↦ φ k * N k))
    (hψ : Integrable (fun k : ℝ × ℝ ↦ ψ k * N k)) :
    a * extraInvariantIntegral φ N + b * extraInvariantIntegral ψ N =
      extraInvariantIntegral (fun k ↦ a * φ k + b * ψ k) N := by
  simp only [extraInvariantIntegral_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hφ.const_mul a) (hψ.const_mul b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  ring

/-! ### Physical parameters and characteristic length scales -/

/-- Magnetic analog $\mathsf{m} = f A / (\beta c)$ of the Rossby deformation radius, where $f$ is
the Coriolis parameter, $\beta$ is its latitudinal derivative, $A$ is the Alfvén speed, and $c$ is
the gravity wave speed. -/
noncomputable def magRossbyRadius (f β A c : ℝ) : ℝ :=
  f * A / (β * c)

@[simp]
theorem magRossbyRadius_apply (f β A c : ℝ) :
    magRossbyRadius f β A c = f * A / (β * c) :=
  rfl

/-- Dimensionless magneto-gravity anisotropy ratio $\alpha = (A^2 + c^2) / c^2$. -/
noncomputable def anisotropyRatio (A c : ℝ) : ℝ :=
  (A ^ 2 + c ^ 2) / c ^ 2

@[simp]
theorem anisotropyRatio_apply (A c : ℝ) :
    anisotropyRatio A c = (A ^ 2 + c ^ 2) / c ^ 2 :=
  rfl

/-- Rossby radius of deformation $\mathsf{r} = c / f$. -/
noncomputable def rossbyRadius (f c : ℝ) : ℝ :=
  c / f

@[simp]
theorem rossbyRadius_apply (f c : ℝ) :
    rossbyRadius f c = c / f :=
  rfl

/-- Magnetic length scale $\ell = \sqrt{A / \beta}$ comparing the Alfvén frequency to the
$\beta$-effect. -/
noncomputable def magRhinesLength (β A : ℝ) : ℝ :=
  Real.sqrt (A / β)

@[simp]
theorem magRhinesLength_apply (β A : ℝ) :
    magRhinesLength β A = Real.sqrt (A / β) :=
  rfl

theorem anisotropyRatio_gt_one {A c : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) :
    1 < anisotropyRatio A c := by
  rw [anisotropyRatio_apply, one_lt_div (sq_pos_of_ne_zero hc)]
  linarith [sq_pos_of_ne_zero hA]

theorem anisotropyRatio_pos {A c : ℝ} (hc : c ≠ 0) :
    0 < anisotropyRatio A c := by
  rw [anisotropyRatio_apply]
  exact div_pos (by positivity) (sq_pos_of_ne_zero hc)

theorem magRossbyRadius_ne_zero {f β A c : ℝ} (hf : f ≠ 0) (hβ : β ≠ 0)
    (hA : A ≠ 0) (hc : c ≠ 0) :
    magRossbyRadius f β A c ≠ 0 := by
  rw [magRossbyRadius_apply]
  exact div_ne_zero (mul_ne_zero hf hA) (mul_ne_zero hβ hc)

theorem magRossbyRadius_pos {f β A c : ℝ} (hf : 0 < f) (hβ : 0 < β)
    (hA : 0 < A) (hc : 0 < c) :
    0 < magRossbyRadius f β A c := by
  rw [magRossbyRadius_apply]
  positivity

/-- Fundamental combination identity $c^2(p^2 + q^2) + A^2 p^2 = c^2(q^2 + \alpha p^2)$. -/
theorem c_sq_k_sq_add_A_sq_p_sq (A c p q : ℝ) (hc : c ≠ 0) :
    c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2 = c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
  rw [anisotropyRatio_apply]
  field_simp
  ring

/-- Relation $\ell = \sqrt{\mathsf{m}\,\mathsf{r}}$ between the magnetic length scale $\ell$,
the magnetic Rossby radius $\mathsf{m}$, and the Rossby radius $\mathsf{r}$. -/
theorem magRhinesLength_eq_sqrt_mul {f β A c : ℝ} (hf : f ≠ 0) (hc : c ≠ 0) :
    magRhinesLength β A = Real.sqrt (magRossbyRadius f β A c * rossbyRadius f c) := by
  rw [magRhinesLength_apply, magRossbyRadius_apply, rossbyRadius_apply]
  congr 1
  field_simp

/-! ### Dispersion polynomials and Hide sign-erratum analysis -/

/-- Constant-parameter shallow-water MHD dispersion polynomial
$\omega^4 - \omega^2(f^2 + c^2 k^2 + 2 A^2 p^2) + A^2 p^2 (c^2 k^2 + A^2 p^2)$,
where $k^2 = p^2 + q^2$. -/
def smhdDispersionPoly (f A c p q ω : ℝ) : ℝ :=
  ω ^ 4 - ω ^ 2 * (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
    A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2)

theorem smhdDispersionPoly_def (f A c p q ω : ℝ) :
    smhdDispersionPoly f A c p q ω =
      ω ^ 4 - ω ^ 2 * (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) +
        A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2) :=
  rfl

/-- Neglecting the $A^2 p^2 (c^2 k^2 + A^2 p^2)$ term yields $\omega = 0$ as a double root. -/
theorem smhdDispersionPoly_double_root_zero {f A c p q : ℝ} (hAp : A * p = 0) (ω : ℝ) :
    smhdDispersionPoly f A c p q ω = ω ^ 2 * (ω ^ 2 - (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2))) := by
  rw [smhdDispersionPoly_def]
  have h1 : A ^ 2 * p ^ 2 = 0 := by
    calc
      A ^ 2 * p ^ 2 = (A * p) ^ 2 := by ring
      _ = 0 := by rw [hAp]; ring
  rw [h1]
  linear_combination -2 * ω ^ 2 * h1

/-- $\beta$-plane shallow-water MHD dispersion polynomial
$\omega^4 - \omega^2(f^2 + c^2 k^2 + 2 A^2 p^2) - \omega c^2 \beta p +
A^2 p^2 (c^2 k^2 + A^2 p^2)$. -/
def betaSmhdDispersionPoly (f β A c p q ω : ℝ) : ℝ :=
  ω ^ 4 - ω ^ 2 * (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) -
    ω * c ^ 2 * β * p + A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2)

theorem betaSmhdDispersionPoly_def (f β A c p q ω : ℝ) :
    betaSmhdDispersionPoly f β A c p q ω =
      ω ^ 4 - ω ^ 2 * (f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2) -
        ω * c ^ 2 * β * p + A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2) :=
  rfl

/-- At $f = 0$ and $\beta = 0$, the $\beta$-plane SMHD dispersion polynomial admits the exact real
Alfvén wave roots $\omega = \pm A p$. -/
theorem betaSmhdDispersionPoly_beta_zero_alfven_root (A c p q : ℝ) :
    betaSmhdDispersionPoly 0 0 A c p q (A * p) = 0 ∧
      betaSmhdDispersionPoly 0 0 A c p q (-(A * p)) = 0 := by
  rw [betaSmhdDispersionPoly_def, betaSmhdDispersionPoly_def]
  constructor <;> ring

/-- Hide's 2D Taylor–Proudman dispersion polynomial as written in `\label{Hide}`
(`adiabatic3.tex:217`): $k^2 \omega^2 - \beta p \omega + A^2 p^2 k^2$, where $k^2 = p^2 + q^2$. -/
def hideDispersionPoly (β A p q ω : ℝ) : ℝ :=
  (p ^ 2 + q ^ 2) * ω ^ 2 - β * p * ω + A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2)

theorem hideDispersionPoly_def (β A p q ω : ℝ) :
    hideDispersionPoly β A p q ω =
      (p ^ 2 + q ^ 2) * ω ^ 2 - β * p * ω + A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2) :=
  rfl

/-- Algebraic comparison between the $\beta$-plane SMHD dispersion polynomial `\label{Zaqa}` (at
$f = 0$ with opposite-sign $\beta$) and Hide's polynomial as printed in `\label{Hide}`: besides
the neglected $\omega^4$ and $A^2 p^2$ corrections grouped into $(\omega^2 - A^2 p^2)^2$, the
$+A^2 p^2 k^2$ sign in `\label{Hide}` leaves a $2 c^2 A^2 p^2 (p^2 + q^2)$ discrepancy. -/
theorem betaSmhdDispersionPoly_eq_neg_hide_sub (β A c p q ω : ℝ) :
    betaSmhdDispersionPoly 0 (-β) A c p q ω =
      -c ^ 2 * hideDispersionPoly β A p q ω + (ω ^ 2 - A ^ 2 * p ^ 2) ^ 2 +
        2 * c ^ 2 * A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2) := by
  rw [betaSmhdDispersionPoly_def, hideDispersionPoly_def]
  ring

/-- Counterexample for `\label{Hide}` (`adiabatic3.tex:217`) at $\beta = 0$: for any nonzero
Alfvén speed $A \neq 0$ and zonal wavenumber $p \neq 0$, `hideDispersionPoly 0 A p q ω` is
strictly positive for every $\omega \in \mathbb{R}$ and has no real roots, whereas
`betaSmhdDispersionPoly 0 0 A c p q ω = 0` has the real Alfvén roots $\omega = \pm A p$. -/
theorem hideDispersionPoly_beta_zero_no_real_root {A p : ℝ} (hA : A ≠ 0) (hp : p ≠ 0)
    (q ω : ℝ) : 0 < hideDispersionPoly 0 A p q ω := by
  rw [hideDispersionPoly_def]
  have h1 : 0 ≤ (p ^ 2 + q ^ 2) * ω ^ 2 := by positivity
  have h2 : 0 < A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2) := by positivity
  linarith

/-- Residual of the leading slow root $\omega_0 = (A^2 / \beta) p k^2$ in `hideDispersionPoly`
under the opposite-sign convention $\beta_{\mathrm{Hide}} = -\beta$ stated in
`adiabatic3.tex:221`: the $O(p^2 k^2)$ terms fail to cancel, leaving a strictly positive
$2 A^2 p^2 (p^2 + q^2)$ remainder whenever $A \neq 0$ and $p \neq 0$. -/
theorem hideDispersionPoly_opp_sign_leading_residual {β : ℝ} (hβ : β ≠ 0) (A p q : ℝ) :
    hideDispersionPoly (-β) A p q ((A ^ 2 / β) * p * (p ^ 2 + q ^ 2)) =
      2 * A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2) +
        (A ^ 4 / β ^ 2) * p ^ 2 * (p ^ 2 + q ^ 2) ^ 3 := by
  rw [hideDispersionPoly_def]
  field_simp
  ring

/-- Counterexample for the slow-wave claim in `adiabatic3.tex:228` under `\label{Hide}` as
printed with opposite-sign $\beta \mapsto -\beta$: whenever $\beta, A, p \neq 0$, every real root
$\omega$ of `hideDispersionPoly (-β) A p q ω = 0` satisfies
$\omega \cdot \bigl((A^2 / \beta) p (p^2 + q^2)\bigr) < 0$, i.e., has sign strictly opposite to
the slow wave frequency `\label{0}`. -/
theorem hideDispersionPoly_opp_sign_root_opposite_sign {β A p q ω : ℝ}
    (hβ : β ≠ 0) (hA : A ≠ 0) (hp : p ≠ 0) (hω : hideDispersionPoly (-β) A p q ω = 0) :
    ω * ((A ^ 2 / β) * p * (p ^ 2 + q ^ 2)) < 0 := by
  rw [hideDispersionPoly_def] at hω
  have hk2_pos : 0 < p ^ 2 + q ^ 2 := by positivity
  have hωA_pos : 0 < ω ^ 2 + A ^ 2 * p ^ 2 := by positivity
  have hbpω : β * p * ω = -((p ^ 2 + q ^ 2) * (ω ^ 2 + A ^ 2 * p ^ 2)) := by linarith
  have hbpω_neg : β * p * ω < 0 := by
    rw [hbpω]
    exact neg_lt_zero.2 (mul_pos hk2_pos hωA_pos)
  have hid : ω * ((A ^ 2 / β) * p * (p ^ 2 + q ^ 2)) =
      (A ^ 2 * (p ^ 2 + q ^ 2) / β ^ 2) * (β * p * ω) := by
    field_simp
  have hfac_pos : 0 < A ^ 2 * (p ^ 2 + q ^ 2) / β ^ 2 := by positivity
  rw [hid]
  exact mul_neg_of_pos_of_neg hfac_pos hbpω_neg

/-- Non-vacuity witness for `hideDispersionPoly_opp_sign_root_opposite_sign`: at
$\beta = 4, A = 1, p = 1, q = 0$, the polynomial `hideDispersionPoly (-4) 1 1 0` has an explicit
real root $\omega = -2 + \sqrt{3} < 0$, strictly opposite in sign to
$(A^2 / \beta) p (p^2 + q^2) = 1 / 4$. -/
theorem hideDispersionPoly_opp_sign_real_root_witness :
    ∃ (β A p q ω : ℝ), β ≠ 0 ∧ A ≠ 0 ∧ p ≠ 0 ∧
      hideDispersionPoly (-β) A p q ω = 0 ∧
      ω * ((A ^ 2 / β) * p * (p ^ 2 + q ^ 2)) < 0 := by
  have hroot : hideDispersionPoly (-4) 1 1 0 (-2 + Real.sqrt 3) = 0 := by
    rw [hideDispersionPoly_def]
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  exact ⟨4, 1, 1, 0, -2 + Real.sqrt 3, by norm_num, by norm_num, by norm_num, hroot,
    hideDispersionPoly_opp_sign_root_opposite_sign
      (by norm_num) (by norm_num) (by norm_num) hroot⟩

/-- Under the un-negated $+\beta$ parameterization, `hideDispersionPoly` evaluates at
$(A^2 / \beta) p (p^2 + q^2)$ with an $O(p^2 k^6)$ residual (in contrast to the paper's
opposite-sign convention $\beta \mapsto -\beta$; see
`hideDispersionPoly_opp_sign_leading_residual`). -/
theorem hideDispersionPoly_leading_residual {β : ℝ} (hβ : β ≠ 0) (A p q : ℝ) :
    hideDispersionPoly β A p q ((A ^ 2 / β) * p * (p ^ 2 + q ^ 2)) =
      (A ^ 4 / β ^ 2) * p ^ 2 * (p ^ 2 + q ^ 2) ^ 3 := by
  rw [hideDispersionPoly_def]
  field_simp
  ring

/-- Sharp sign repair of Hide's 2D Taylor–Proudman dispersion polynomial:
$k^2 \omega^2 - \beta p \omega - A^2 p^2 k^2$, replacing $+ A^2 p^2 k^2$ by $- A^2 p^2 k^2$. -/
def hideDispersionPolyRepaired (β A p q ω : ℝ) : ℝ :=
  (p ^ 2 + q ^ 2) * ω ^ 2 - β * p * ω - A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2)

theorem hideDispersionPolyRepaired_def (β A p q ω : ℝ) :
    hideDispersionPolyRepaired β A p q ω =
      (p ^ 2 + q ^ 2) * ω ^ 2 - β * p * ω - A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2) :=
  rfl

/-- Exact algebraic reduction from `\label{Zaqa}` to `hideDispersionPolyRepaired`: setting $f = 0$
and reversing the sign of $\beta$ cancels the linear and $c^2 A^2 p^2 k^2$ terms identically,
leaving only $(\omega^2 - A^2 p^2)^2$. -/
theorem betaSmhdDispersionPoly_eq_neg_hideRepaired_sub (β A c p q ω : ℝ) :
    betaSmhdDispersionPoly 0 (-β) A c p q ω =
      -c ^ 2 * hideDispersionPolyRepaired β A p q ω + (ω ^ 2 - A ^ 2 * p ^ 2) ^ 2 := by
  rw [betaSmhdDispersionPoly_def, hideDispersionPolyRepaired_def]
  ring

/-- At $\beta = 0$, the sign-repaired Hide dispersion polynomial recovers the exact real Alfvén
roots $\omega = \pm A p$ matching `betaSmhdDispersionPoly_beta_zero_alfven_root`. -/
theorem hideDispersionPolyRepaired_beta_zero_alfven_root (A p q : ℝ) :
    hideDispersionPolyRepaired 0 A p q (A * p) = 0 ∧
      hideDispersionPolyRepaired 0 A p q (-(A * p)) = 0 := by
  rw [hideDispersionPolyRepaired_def, hideDispersionPolyRepaired_def]
  constructor <;> ring

/-- Residual of $(A^2 / \beta) p (p^2 + q^2)$ in `hideDispersionPolyRepaired (-β)`: under the
opposite-sign convention $\beta \mapsto -\beta$, the leading $O(p^2 k^2)$ terms cancel cleanly,
leaving $(A^4 / \beta^2) p^2 k^6$. -/
theorem hideDispersionPolyRepaired_opp_sign_leading_residual {β : ℝ} (hβ : β ≠ 0)
    (A p q : ℝ) :
    hideDispersionPolyRepaired (-β) A p q ((A ^ 2 / β) * p * (p ^ 2 + q ^ 2)) =
      (A ^ 4 / β ^ 2) * p ^ 2 * (p ^ 2 + q ^ 2) ^ 3 := by
  rw [hideDispersionPolyRepaired_def]
  field_simp
  ring

/-- Global slow-wave asymptotic for `hideDispersionPolyRepaired` under $\beta \mapsto -\beta$:
for any $\beta \neq 0$, there exists an exact real root $\omega$ of
`hideDispersionPolyRepaired (-β) A p q ω = 0` matching $(A^2 / \beta) p (p^2 + q^2)$ to order
$O(|p| k^6)$ globally on $\mathbb{R}^2$. -/
theorem exists_hideRepaired_root_leading_asymptotic {β : ℝ} (hβ : β ≠ 0) (A p q : ℝ) :
    ∃ ω : ℝ, hideDispersionPolyRepaired (-β) A p q ω = 0 ∧
      |ω - (A ^ 2 / β) * p * (p ^ 2 + q ^ 2)| ≤
        (A ^ 4 / |β| ^ 3) * |p| * (p ^ 2 + q ^ 2) ^ 3 := by
  let k2 : ℝ := p ^ 2 + q ^ 2
  let s : ℝ := if 0 < β then 1 else -1
  let R : ℝ := Real.sqrt (β ^ 2 + 4 * A ^ 2 * k2 ^ 2)
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsβ : s * β = |β| := by
    dsimp only [s]
    split_ifs with hbp
    · rw [one_mul, abs_of_pos hbp]
    · have hbn : β < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hβ
      rw [neg_one_mul, abs_of_neg hbn]
  have hβ_eq : β = s * |β| := by
    calc
      β = s ^ 2 * β := by rw [hs_sq, one_mul]
      _ = s * (s * β) := by ring
      _ = s * |β| := by rw [hsβ]
  have hR_nn : 0 ≤ β ^ 2 + 4 * A ^ 2 * k2 ^ 2 := by positivity
  have hR_sq : R ^ 2 = β ^ 2 + 4 * A ^ 2 * k2 ^ 2 := Real.sq_sqrt hR_nn
  have hR_ge : |β| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs β]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * A ^ 2 * k2 ^ 2 by positivity])
  have hsum_ge : 2 * |β| ≤ |β| + R := by linarith
  have hsum_pos : 0 < |β| + R := lt_of_lt_of_le (by positivity) hsum_ge
  let D : ℝ := β + s * R
  have hD_fac : D = s * (|β| + R) := by
    calc
      D = s * |β| + s * R := by dsimp only [D]; rw [← hβ_eq]
      _ = s * (|β| + R) := by ring
  have hD_abs : |D| = |β| + R := by
    rw [hD_fac, abs_mul, hs_abs, one_mul, abs_of_pos hsum_pos]
  have hD_ne : D ≠ 0 := by rw [← abs_pos, hD_abs]; exact hsum_pos
  have hD_id : D ^ 2 - 2 * β * D = 4 * A ^ 2 * k2 ^ 2 := by
    have hsub : D - β = s * R := by dsimp only [D]; ring
    calc
      D ^ 2 - 2 * β * D = (D - β) ^ 2 - β ^ 2 := by ring
      _ = s ^ 2 * R ^ 2 - β ^ 2 := by rw [hsub]; ring
      _ = 1 * (β ^ 2 + 4 * A ^ 2 * k2 ^ 2) - β ^ 2 := by rw [hs_sq, hR_sq]
      _ = 4 * A ^ 2 * k2 ^ 2 := by ring
  let ω : ℝ := (2 * A ^ 2 * p * k2) / D
  refine ⟨ω, ?_, ?_⟩
  · rw [hideDispersionPolyRepaired_def]
    dsimp only [ω]
    have hnum_eq : k2 * (2 * A ^ 2 * p * k2) ^ 2 + β * p * (2 * A ^ 2 * p * k2) * D -
        A ^ 2 * p ^ 2 * k2 * D ^ 2 =
        A ^ 2 * p ^ 2 * k2 * (4 * A ^ 2 * k2 ^ 2 - (D ^ 2 - 2 * β * D)) := by
      dsimp only [k2]; ring
    have hnum_zero : k2 * (2 * A ^ 2 * p * k2) ^ 2 + β * p * (2 * A ^ 2 * p * k2) * D -
        A ^ 2 * p ^ 2 * k2 * D ^ 2 = 0 := by
      rw [hnum_eq, hD_id, sub_self, mul_zero]
    calc
      (p ^ 2 + q ^ 2) * ((2 * A ^ 2 * p * k2) / D) ^ 2 -
          -β * p * ((2 * A ^ 2 * p * k2) / D) -
          A ^ 2 * p ^ 2 * (p ^ 2 + q ^ 2)
        = (k2 * (2 * A ^ 2 * p * k2) ^ 2 + β * p * (2 * A ^ 2 * p * k2) * D -
            A ^ 2 * p ^ 2 * k2 * D ^ 2) / D ^ 2 := by
          dsimp only [k2]; field_simp [hD_ne]; ring
      _ = 0 := by rw [hnum_zero, zero_div]
  · have hdiff : ω - (A ^ 2 / β) * p * k2 =
        (-4 * A ^ 4 * p * k2 ^ 3) / (β * (|β| + R) ^ 2) := by
      have hconj : (2 * β - D) * (|β| + R) = s * (-4 * A ^ 2 * k2 ^ 2) := by
        have h1 : 2 * β - D = s * (|β| - R) := by
          rw [hD_fac]; nth_rw 1 [hβ_eq]; ring
        calc
          (2 * β - D) * (|β| + R) = s * (|β| ^ 2 - R ^ 2) := by rw [h1]; ring
          _ = s * (β ^ 2 - (β ^ 2 + 4 * A ^ 2 * k2 ^ 2)) := by rw [sq_abs, hR_sq]
          _ = s * (-4 * A ^ 2 * k2 ^ 2) := by ring
      have hmul_s : β * D * (|β| + R) = s * (β * (|β| + R) ^ 2) := by
        rw [hD_fac]; ring
      dsimp only [ω]
      calc
        (2 * A ^ 2 * p * k2) / D - (A ^ 2 / β) * p * k2
          = (A ^ 2 * p * k2 * (2 * β - D)) / (β * D) := by field_simp [hD_ne]
        _ = (A ^ 2 * p * k2 * ((2 * β - D) * (|β| + R))) / (β * D * (|β| + R)) := by
            field_simp [hsum_pos.ne']
        _ = (s * (-4 * A ^ 4 * p * k2 ^ 3)) / (s * (β * (|β| + R) ^ 2)) := by
            rw [hconj, hmul_s]; ring
        _ = (-4 * A ^ 4 * p * k2 ^ 3) / (β * (|β| + R) ^ 2) := by
            have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
            exact mul_div_mul_left _ _ hs_ne
    have hk2_nn : 0 ≤ k2 := by dsimp only [k2]; positivity
    have hden_ge : 4 * |β| ^ 3 ≤ |β| * (|β| + R) ^ 2 := by
      have hsq : 4 * |β| ^ 2 ≤ (|β| + R) ^ 2 := by
        calc
          4 * |β| ^ 2 = (2 * |β|) ^ 2 := by ring
          _ ≤ (|β| + R) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_ge 2
      calc
        4 * |β| ^ 3 = |β| * (4 * |β| ^ 2) := by ring
        _ ≤ |β| * (|β| + R) ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg β)
    have hnum_abs : |-4 * A ^ 4 * p * k2 ^ 3| = 4 * A ^ 4 * |p| * k2 ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (by positivity : 0 ≤ A ^ 4), abs_pow, abs_of_nonneg hk2_nn]
    have hden_abs : |β * (|β| + R) ^ 2| = |β| * (|β| + R) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (|β| + R))]
    change |ω - (A ^ 2 / β) * p * k2| ≤ (A ^ 4 / |β| ^ 3) * |p| * k2 ^ 3
    rw [hdiff, abs_div, hnum_abs, hden_abs]
    calc
      (4 * A ^ 4 * |p| * k2 ^ 3) / (|β| * (|β| + R) ^ 2)
        ≤ (4 * A ^ 4 * |p| * k2 ^ 3) / (4 * |β| ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (A ^ 4 / |β| ^ 3) * |p| * k2 ^ 3 := by ring

/-! ### Slow magneto-Rossby frequencies and Rossby rescaling -/

/-- Leading-order slow magneto-Rossby dispersion relation
$\omega_0(p, q) = (A^2 / \beta)\, p (q^2 + \alpha p^2)$. -/
noncomputable def leadingSlowFreq (β A c p q : ℝ) : ℝ :=
  (A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2)

@[simp]
theorem leadingSlowFreq_apply (β A c p q : ℝ) :
    leadingSlowFreq β A c p q = (A ^ 2 / β) * p * (q ^ 2 + anisotropyRatio A c * p ^ 2) :=
  rfl

/-- Second-order small-wavenumber slow magneto-Rossby dispersion relation
$\omega_2(p, q) = (A^2 / \beta)\, p (q^2 + \alpha p^2) [1 - \mathsf{m}^2 (q^2 + \alpha p^2)]$. -/
noncomputable def secondOrderSlowFreq (f β A c p q : ℝ) : ℝ :=
  leadingSlowFreq β A c p q *
    (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))

@[simp]
theorem secondOrderSlowFreq_apply (f β A c p q : ℝ) :
    secondOrderSlowFreq f β A c p q =
      leadingSlowFreq β A c p q *
        (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) :=
  rfl

/-- Padé approximant to the slow magneto-Rossby dispersion relation:
$\omega_{\mathrm{Pade}}(p, q) = \frac{A^2}{\beta}
\frac{p (q^2 + \alpha p^2)}{1 + \mathsf{m}^2 (q^2 + \alpha p^2)}$. -/
noncomputable def padeSlowFreq (f β A c p q : ℝ) : ℝ :=
  leadingSlowFreq β A c p q /
    (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))

@[simp]
theorem padeSlowFreq_apply (f β A c p q : ℝ) :
    padeSlowFreq f β A c p q =
      leadingSlowFreq β A c p q /
        (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) :=
  rfl

/-- Rescaled Rossby-type dispersion relation $\Omega(P, Q) = P (P^2 + Q^2) / (1 + P^2 + Q^2)$. -/
noncomputable def rossbyFreq (P Q : ℝ) : ℝ :=
  P * (P ^ 2 + Q ^ 2) / (1 + P ^ 2 + Q ^ 2)

@[simp]
theorem rossbyFreq_apply (P Q : ℝ) :
    rossbyFreq P Q = P * (P ^ 2 + Q ^ 2) / (1 + P ^ 2 + Q ^ 2) :=
  rfl

/-- Standard Rossby wave dispersion relation $\Omega_{\mathrm{std}}(P, Q) = P / (1 + P^2 + Q^2)$,
related to `rossbyFreq` by $\Omega_{\mathrm{std}}(P, Q) = P - \Omega(P, Q)$. -/
noncomputable def stdRossbyFreq (P Q : ℝ) : ℝ :=
  P / (1 + P ^ 2 + Q ^ 2)

@[simp]
theorem stdRossbyFreq_apply (P Q : ℝ) :
    stdRossbyFreq P Q = P / (1 + P ^ 2 + Q ^ 2) :=
  rfl

/-- Equivalence identity $\Omega_{\mathrm{std}}(P, Q) = P - \Omega(P, Q)$ relating the standard
Rossby dispersion relation to `rossbyFreq`. -/
theorem stdRossbyFreq_eq_fst_sub_rossbyFreq (P Q : ℝ) :
    stdRossbyFreq P Q = P - rossbyFreq P Q := by
  rw [stdRossbyFreq_apply, rossbyFreq_apply]
  have hden : 1 + P ^ 2 + Q ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- A wavevector triad is three-wave resonant for `stdRossbyFreq` if and only if it is three-wave
resonant for `rossbyFreq`. -/
theorem isThreeWaveResonant_stdRossbyFreq_iff (k₁ k₂ k₃ : ℝ × ℝ) :
    isThreeWaveResonant (fun k ↦ stdRossbyFreq k.1 k.2) k₁ k₂ k₃ ↔
      isThreeWaveResonant (fun k ↦ rossbyFreq k.1 k.2) k₁ k₂ k₃ := by
  simp only [isThreeWaveResonant_def, stdRossbyFreq_eq_fst_sub_rossbyFreq]
  constructor
  · rintro ⟨hk, hω⟩
    have hp : k₁.1 = k₂.1 + k₃.1 := congrArg Prod.fst hk
    exact ⟨hk, by linarith⟩
  · rintro ⟨hk, hω⟩
    have hp : k₁.1 = k₂.1 + k₃.1 := congrArg Prod.fst hk
    exact ⟨hk, by linarith⟩

end Papers.arxiv_2607_07654

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gossrin Jean-Marc Bomisso, Ali Ouattara
   Kouma, Marie Esther Anassé, "Maximum principle and local stability for a class of coupled
   nonlinear thermo--reaction--phase systems", arXiv:2604.21756,
   https://arxiv.org/abs/2604.21756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Thermo--Reaction--Phase PDE System, Kinetics, Potential, and Hypotheses `(H1)`--`(H6)`

Formulates the coupled nonlinear thermo--reaction--phase system on a bounded $C^{1,1}$ domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$) with homogeneous Neumann boundary conditions, the
Arrhenius kinetic rates, the double-well phase potential, hypotheses `(H1)`--`(H6)`, the weak
Neumann evolution formulation in $H^1(\Omega) = W^{1,2}(\Omega)$, and verification that the
Arrhenius laws and double-well potential satisfy `(H2)` and `(H3)`.

## Main declarations

* `Papers.arxiv_2604_21756.arrheniusKd`, `Papers.arxiv_2604_21756.arrheniusKr`: Arrhenius
  decolouration and recolouration kinetic rates (`\eqref{eq:Arrhenius}`).
* `Papers.arxiv_2604_21756.doubleWellF`, `Papers.arxiv_2604_21756.doubleWellFDeriv`,
  `Papers.arxiv_2604_21756.doubleWellFSecondDeriv`: double-well phase potential
  $F(\phi) = \frac{1}{4}\phi^2(1-\phi)^2$ and its first two derivatives (`\eqref{eq:F}`).
* `Papers.arxiv_2604_21756.HasConductivityBounds`,
  `Papers.arxiv_2604_21756.HasKineticRateBounds`,
  `Papers.arxiv_2604_21756.IsDoubleWellPotential`,
  `Papers.arxiv_2604_21756.HasPositiveParameters`,
  `Papers.arxiv_2604_21756.HasThermalSourceBounds`,
  `Papers.arxiv_2604_21756.HasAdmissibleInitialData`: general hypotheses `(H1)`--`(H6)`.
* `Papers.arxiv_2604_21756.IsWeakNeumannEvolution`,
  `Papers.arxiv_2604_21756.IsThermoReactionPhaseSolution`: weak Neumann formulation of
  `\eqref{eq:sys}`--`\eqref{eq:CI}`.
* `Papers.arxiv_2604_21756.arrhenius_hasKineticRateBounds`,
  `Papers.arxiv_2604_21756.hasDerivAt_doubleWellF`,
  `Papers.arxiv_2604_21756.hasDerivAt_doubleWellFDeriv`,
  `Papers.arxiv_2604_21756.doubleWellF_nonneg`: analytic verification of `(H2)` and `(H3)`.

## Source correspondence

Corresponds to `english_version_trp.tex` (`arXiv:2604.21756`,
Section 1):
* `\label{eq:sys}`, `\label{eq:CI}` —
  `IsWeakNeumannEvolution`, `IsThermoReactionPhaseSolution`.
* `\label{eq:Arrhenius}` — `arrheniusKd`, `arrheniusKr`, `arrhenius_hasKineticRateBounds`.
* `\label{eq:F}` — `doubleWellF`, `doubleWellFDeriv`, `doubleWellFSecondDeriv`,
  `hasDerivAt_doubleWellF`, `hasDerivAt_doubleWellFDeriv`, `doubleWellF_nonneg`.
* Hypotheses `(H1)`--`(H6)` — `HasConductivityBounds`, `HasKineticRateBounds`,
  `IsDoubleWellPotential`, `HasPositiveParameters`, `HasThermalSourceBounds`,
  `HasAdmissibleInitialData`.

## Formalization Notes

None in Section 1; see `README.md#formalization-notes` for Remark 4.4 ($F''(\phi)$ factor of
$1/2$) and Section 4 stability hypotheses.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_21756

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

/-! ### 1. Arrhenius Kinetics and Double-Well Potential -/

section KineticsAndPotential

/-- Arrhenius decolouration kinetic rate $K_d(\theta) = A_d \exp(-E_d / (R\theta))$. -/
def arrheniusKd (A_d E_d R θ : ℝ) : ℝ :=
  A_d * Real.exp (-(E_d / (R * θ)))

/-- Arrhenius recolouration kinetic rate $K_r(\theta) = A_r \exp(-E_r / (R\theta))$. -/
def arrheniusKr (A_r E_r R θ : ℝ) : ℝ :=
  A_r * Real.exp (-(E_r / (R * θ)))

/-- Unfolding identity for `arrheniusKd`. -/
theorem arrheniusKd_def (A_d E_d R θ : ℝ) :
    arrheniusKd A_d E_d R θ = A_d * Real.exp (-(E_d / (R * θ))) := rfl

/-- Unfolding identity for `arrheniusKr`. -/
theorem arrheniusKr_def (A_r E_r R θ : ℝ) :
    arrheniusKr A_r E_r R θ = A_r * Real.exp (-(E_r / (R * θ))) := rfl

/-- Nonnegativity of `arrheniusKd` for `A_d ≥ 0`. -/
theorem arrheniusKd_nonneg {A_d : ℝ} (hA : 0 ≤ A_d) (E_d R θ : ℝ) :
    0 ≤ arrheniusKd A_d E_d R θ :=
  mul_nonneg hA (Real.exp_pos _).le

/-- Nonnegativity of `arrheniusKr` for `A_r ≥ 0`. -/
theorem arrheniusKr_nonneg {A_r : ℝ} (hA : 0 ≤ A_r) (E_r R θ : ℝ) :
    0 ≤ arrheniusKr A_r E_r R θ :=
  mul_nonneg hA (Real.exp_pos _).le

/-- Strict positivity of `arrheniusKd` for `A_d > 0`. -/
theorem arrheniusKd_pos {A_d : ℝ} (hA : 0 < A_d) (E_d R θ : ℝ) :
    0 < arrheniusKd A_d E_d R θ :=
  mul_pos hA (Real.exp_pos _)

/-- Strict positivity of `arrheniusKr` for `A_r > 0`. -/
theorem arrheniusKr_pos {A_r : ℝ} (hA : 0 < A_r) (E_r R θ : ℝ) :
    0 < arrheniusKr A_r E_r R θ :=
  mul_pos hA (Real.exp_pos _)

/-- Upper bound `arrheniusKd A_d E_d R θ ≤ A_d` for `A_d ≥ 0`, `E_d ≥ 0`, `R > 0`, and `θ > 0`. -/
theorem arrheniusKd_le {A_d E_d R θ : ℝ} (hA : 0 ≤ A_d) (hE : 0 ≤ E_d) (hR : 0 < R) (hθ : 0 < θ) :
    arrheniusKd A_d E_d R θ ≤ A_d := by
  rw [arrheniusKd_def]
  have hnonpos : -(E_d / (R * θ)) ≤ 0 := neg_nonpos.mpr (div_nonneg hE (mul_pos hR hθ).le)
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hnonpos) hA

/-- Upper bound `arrheniusKr A_r E_r R θ ≤ A_r` for `A_r ≥ 0`, `E_r ≥ 0`, `R > 0`, and `θ > 0`. -/
theorem arrheniusKr_le {A_r E_r R θ : ℝ} (hA : 0 ≤ A_r) (hE : 0 ≤ E_r) (hR : 0 < R) (hθ : 0 < θ) :
    arrheniusKr A_r E_r R θ ≤ A_r :=
  arrheniusKd_le hA hE hR hθ

/-- Smoothness (`C¹` on `(0, ∞)`) of an Arrhenius rate `θ ↦ A * exp(-E / (R * θ))` for `R > 0`. -/
theorem contDiffOn_arrheniusRate {A E R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 1 (fun θ ↦ A * Real.exp (-(E / (R * θ)))) (Set.Ioi 0) := by
  have hden : ∀ θ ∈ Set.Ioi (0 : ℝ), R * θ ≠ 0 := fun θ hθ ↦ (mul_pos hR hθ).ne'
  have hinv : ContDiffOn ℝ 1 (fun θ : ℝ ↦ (R * θ)⁻¹) (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn.inv hden
  have harg : ContDiffOn ℝ 1 (fun θ : ℝ ↦ -(E / (R * θ))) (Set.Ioi 0) := by
    simpa only [div_eq_mul_inv] using (contDiff_const.contDiffOn.mul hinv).neg
  exact contDiff_const.contDiffOn.mul (Real.contDiff_exp.comp_contDiffOn harg)

/-- Double-well phase potential $F(\phi) = \frac{1}{4}\phi^2(1-\phi)^2$. -/
def doubleWellF (φ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * φ ^ 2 * (1 - φ) ^ 2

/-- First derivative of the double-well potential: $F'(\phi) = \frac{1}{2}\phi(1-\phi)(1-2\phi)$. -/
def doubleWellFDeriv (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φ * (1 - φ) * (1 - 2 * φ)

/-- Second derivative of the double-well potential:
$F''(\phi) = \frac{1}{2}(1 - 6\phi + 6\phi^2)$. -/
def doubleWellFSecondDeriv (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - 6 * φ + 6 * φ ^ 2)

/-- Unfolding identity for `doubleWellF`. -/
theorem doubleWellF_def (φ : ℝ) :
    doubleWellF φ = (1 / 4 : ℝ) * φ ^ 2 * (1 - φ) ^ 2 := rfl

/-- Unfolding identity for `doubleWellFDeriv`. -/
theorem doubleWellFDeriv_def (φ : ℝ) :
    doubleWellFDeriv φ = (1 / 2 : ℝ) * φ * (1 - φ) * (1 - 2 * φ) := rfl

/-- Unfolding identity for `doubleWellFSecondDeriv`. -/
theorem doubleWellFSecondDeriv_def (φ : ℝ) :
    doubleWellFSecondDeriv φ = (1 / 2 : ℝ) * (1 - 6 * φ + 6 * φ ^ 2) := rfl

/-- Nonnegativity of the double-well potential $F(\phi) \ge 0$. -/
theorem doubleWellF_nonneg (φ : ℝ) : 0 ≤ doubleWellF φ := by
  rw [doubleWellF_def]
  positivity

/-- Vanishing of `doubleWellF` at the two pure phases $\phi = 0$ and $\phi = 1$. -/
@[simp]
theorem doubleWellF_zero : doubleWellF 0 = 0 := by simp [doubleWellF_def]

/-- Vanishing of `doubleWellF` at $\phi = 1$. -/
@[simp]
theorem doubleWellF_one : doubleWellF 1 = 0 := by simp [doubleWellF_def]

/-- Vanishing of `doubleWellFDeriv` at $\phi = 0$. -/
@[simp]
theorem doubleWellFDeriv_zero : doubleWellFDeriv 0 = 0 := by simp [doubleWellFDeriv_def]

/-- Vanishing of `doubleWellFDeriv` at $\phi = 1$. -/
@[simp]
theorem doubleWellFDeriv_one : doubleWellFDeriv 1 = 0 := by simp [doubleWellFDeriv_def]

/-- Exact derivative `HasDerivAt doubleWellF (doubleWellFDeriv φ) φ`. -/
theorem hasDerivAt_doubleWellF (φ : ℝ) :
    HasDerivAt doubleWellF (doubleWellFDeriv φ) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2) ((1 / 4 : ℝ) * (2 * φ)) φ := by
    simpa using ((hasDerivAt_pow 2 φ).const_mul (1 / 4 : ℝ))
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - φ) * (-1)) φ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) φ := by
      simpa using (hasDerivAt_const φ (1 : ℝ)).fun_sub (hasDerivAt_id φ)
    simpa using (hsub.fun_pow 2)
  exact (h1.mul h2).congr_deriv (by dsimp [doubleWellFDeriv]; ring)

/-- Exact second derivative `HasDerivAt doubleWellFDeriv (doubleWellFSecondDeriv φ) φ`. -/
theorem hasDerivAt_doubleWellFDeriv (φ : ℝ) :
    HasDerivAt doubleWellFDeriv (doubleWellFSecondDeriv φ) φ := by
  have hpoly : doubleWellFDeriv = fun x : ℝ ↦ (1 / 2 : ℝ) * x - (3 / 2 : ℝ) * x ^ 2 + x ^ 3 := by
    ext x; dsimp [doubleWellFDeriv]; ring
  rw [hpoly]
  have d1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2 : ℝ) φ := by
    simpa using (hasDerivAt_id φ).const_mul (1 / 2 : ℝ)
  have d2 : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ 2) ((3 / 2 : ℝ) * (2 * φ)) φ := by
    simpa using (hasDerivAt_pow 2 φ).const_mul (3 / 2 : ℝ)
  have d3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * φ ^ 2) φ := by
    simpa using hasDerivAt_pow 3 φ
  exact ((d1.fun_sub d2).fun_add d3).congr_deriv (by dsimp [doubleWellFSecondDeriv]; ring)

/-- Smoothness (`ContDiff ℝ 2`) of `doubleWellF`. -/
theorem contDiff_doubleWellF : ContDiff ℝ 2 doubleWellF := by
  have hpoly : doubleWellF = fun x : ℝ ↦ (1 / 4 : ℝ) * (x ^ 2 * (1 - x) ^ 2) := by
    ext x; dsimp [doubleWellF]; ring
  rw [hpoly]
  exact contDiff_const.mul ((contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2))

end KineticsAndPotential

/-! ### 2. General Hypotheses `(H1)`--`(H6)` -/

section GeneralHypotheses

/-- Hypothesis `(H1)`: thermal conductivity $k \in C^1(\mathbb{R})$ satisfies uniform bounds
$0 < k_* \le k(s) \le k^* < \infty$ for all $s \in \mathbb{R}$. -/
def HasConductivityBounds (k : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 k ∧
    ∃ k_star k_sup : ℝ, 0 < k_star ∧ k_star ≤ k_sup ∧
      ∀ s : ℝ, k_star ≤ k s ∧ k s ≤ k_sup

/-- Hypothesis `(H2)`: kinetic rates $K_d, K_r \in C^1(0, \infty)$ satisfy $K_d, K_r \ge 0$ on
$(0, \infty)$ and are uniformly bounded on $[\theta_*, \infty)$ for every $\theta_* > 0$. -/
def HasKineticRateBounds (K_d K_r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 K_d (Set.Ioi 0) ∧ ContDiffOn ℝ 1 K_r (Set.Ioi 0) ∧
    (∀ θ > 0, 0 ≤ K_d θ ∧ 0 ≤ K_r θ) ∧
    ∀ θ_star > 0, ∃ M : ℝ, 0 < M ∧ ∀ θ ≥ θ_star, K_d θ ≤ M ∧ K_r θ ≤ M

/-- Arrhenius kinetic rates `\eqref{eq:Arrhenius}` with positive constants satisfy `(H2)`. -/
theorem arrhenius_hasKineticRateBounds {A_d A_r E_d E_r R : ℝ}
    (hAd : 0 < A_d) (hAr : 0 < A_r) (hEd : 0 < E_d) (hEr : 0 < E_r) (hR : 0 < R) :
    HasKineticRateBounds (arrheniusKd A_d E_d R) (arrheniusKr A_r E_r R) := by
  refine ⟨contDiffOn_arrheniusRate hR, contDiffOn_arrheniusRate hR, ?_, ?_⟩
  · intro θ _
    exact ⟨arrheniusKd_nonneg hAd.le E_d R θ, arrheniusKr_nonneg hAr.le E_r R θ⟩
  · intro θ_star hθ_star
    refine ⟨max A_d A_r, lt_max_of_lt_left hAd, fun θ hθ ↦ ?_⟩
    have hθ_pos : 0 < θ := lt_of_lt_of_le hθ_star hθ
    exact ⟨(arrheniusKd_le hAd.le hEd.le hR hθ_pos).trans (le_max_left _ _),
      (arrheniusKr_le hAr.le hEr.le hR hθ_pos).trans (le_max_right _ _)⟩

/-- Hypothesis `(H3)`: $F \in C^2(\mathbb{R})$, $F \ge 0$, is the double-well potential
$F(\phi) = \frac{1}{4}\phi^2(1-\phi)^2$. -/
def IsDoubleWellPotential (F : ℝ → ℝ) : Prop :=
  F = doubleWellF

/-- Any potential satisfying `(H3)` is $C^2(\mathbb{R})$. -/
theorem IsDoubleWellPotential.contDiff_two {F : ℝ → ℝ} (hF : IsDoubleWellPotential F) :
    ContDiff ℝ 2 F := by
  rw [hF]; exact contDiff_doubleWellF

/-- Any potential satisfying `(H3)` is everywhere nonnegative. -/
theorem IsDoubleWellPotential.nonneg {F : ℝ → ℝ} (hF : IsDoubleWellPotential F) (φ : ℝ) :
    0 ≤ F φ := by
  rw [hF]; exact doubleWellF_nonneg φ

/-- Hypothesis `(H4)`: physical parameters satisfy
$\rho, c_p, d_c, \tau_\phi, \varepsilon, \lambda, \beta, \gamma > 0$ and
$\alpha, L_c, L_\phi \ge 0$. -/
def HasPositiveParameters (ρ c_p d_c τ_φ ε lam β γ α L_c L_φ : ℝ) : Prop :=
  0 < ρ ∧ 0 < c_p ∧ 0 < d_c ∧ 0 < τ_φ ∧ 0 < ε ∧ 0 < lam ∧ 0 < β ∧ 0 < γ ∧
    0 ≤ α ∧ 0 ≤ L_c ∧ 0 ≤ L_φ

/-- Definitional characterization of `HasPositiveParameters`. -/
@[simp]
theorem hasPositiveParameters_iff (ρ c_p d_c τ_φ ε lam β γ α L_c L_φ : ℝ) :
    HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ ↔
      0 < ρ ∧ 0 < c_p ∧ 0 < d_c ∧ 0 < τ_φ ∧ 0 < ε ∧ 0 < lam ∧ 0 < β ∧ 0 < γ ∧
        0 ≤ α ∧ 0 ≤ L_c ∧ 0 ≤ L_φ := Iff.rfl

/-- Hypothesis `(H5)`: total thermal source $S(x, t)$ is essentially bounded on $Q_{\mathcal{T}}$
and satisfies $S(x, t) \ge -C_0$ a.e. in $Q_{\mathcal{T}}$ for some $C_0 \ge 0$. -/
def HasThermalSourceBounds {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (S : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ C₀ M_S : ℝ, 0 ≤ C₀ ∧ 0 ≤ M_S ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ᵐ x ∂volume.restrict Ω, -C₀ ≤ S t x ∧ |S t x| ≤ M_S

/-- Hypothesis `(H6)`: admissible initial data $\theta_0 \in L^2(\Omega) \cap L^\infty(\Omega)$
with $\theta_0 \ge \theta_* > 0$ a.e. in $\Omega$, and $c_0, \phi_0 \in H^1(\Omega)$ with
$0 \le c_0, \phi_0 \le 1$ a.e. in $\Omega$. -/
def HasAdmissibleInitialData {N : ℕ} (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (θ₀ : EuclideanSpace ℝ (Fin N) → ℝ)
    (c₀ φ₀ : TauCeti.W1p volume Ω_open 2) : Prop :=
  MemLp θ₀ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (∃ θ_star M₀ : ℝ, 0 < θ_star ∧
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        θ_star ≤ θ₀ x ∧ |θ₀ x| ≤ M₀) ∧
    (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value c₀ x ∧ TauCeti.W1p.value c₀ x ≤ 1) ∧
    (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value φ₀ x ∧ TauCeti.W1p.value φ₀ x ≤ 1)

/-- Physically admissible domain
$\mathcal{D} = \{(\theta, c, \phi) : \theta > 0,\; 0 \le c \le 1,\; 0 \le \phi \le 1\}$. -/
def InAdmissibleDomain (θ c φ : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ φ ∧ φ ≤ 1

/-- Definitional characterization of `InAdmissibleDomain`. -/
@[simp]
theorem inAdmissibleDomain_iff (θ c φ : ℝ) :
    InAdmissibleDomain θ c φ ↔ 0 < θ ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ φ ∧ φ ≤ 1 := Iff.rfl

end GeneralHypotheses

/-! ### 3. Weak Neumann Parabolic Evolution and Coupled System Solution -/

section WeakSolutionFormulation

variable {N : ℕ}

/-- Positive part $[u]^+ = \max(u, 0)$ in $H^1(\Omega) = W^{1,2}(\Omega)$. -/
def w1pPosPart {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.W1p volume Ω_open 2) : TauCeti.W1p volume Ω_open 2 :=
  TauCeti.W1p.posPart (by norm_num) u

/-- Definitional unfolding of `w1pPosPart`. -/
theorem w1pPosPart_def {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.W1p volume Ω_open 2) :
    w1pPosPart u = TauCeti.W1p.posPart (by norm_num) u := rfl

/-- Negative part $[u]^- = \max(-u, 0) = [-u]^+$ in $H^1(\Omega) = W^{1,2}(\Omega)$. -/
def w1pNegPart {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.W1p volume Ω_open 2) : TauCeti.W1p volume Ω_open 2 :=
  TauCeti.W1p.posPart (by norm_num) (-u)

/-- Definitional unfolding of `w1pNegPart`. -/
theorem w1pNegPart_def {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.W1p volume Ω_open 2) :
    w1pNegPart u = TauCeti.W1p.posPart (by norm_num) (-u) := rfl

/-- Weak solution of a scalar parabolic equation
$\sigma \partial_t u - \nabla \cdot (a(t, x)\nabla u) = f(t, x)$ in $\Omega \times (0, T)$
with homogeneous Neumann boundary condition $\partial u / \partial \mathbf{n} = 0$ on
$\partial\Omega \times (0, T)$ and initial datum $u(\cdot, 0) = u_0$ in $L^2(\Omega)$, formulated
in $H^1(\Omega) = \mathrm{TauCeti.W1p}\;\mathrm{volume}\;\Omega_{\mathrm{open}}\;2$. -/
def IsWeakNeumannEvolution (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (σ : ℝ) (a f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T : ℝ)
    (u : ℝ → TauCeti.W1p volume Ω_open 2)
    (dt_u : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  (TauCeti.W1p.value (u 0) =ᵐ[volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))] u₀) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ ψ : TauCeti.W1p volume Ω_open 2,
      (∫ x in Ω_open, σ * dt_u t x * TauCeti.W1p.value ψ x) +
        (∫ x in Ω_open, a t x *
          ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient ψ x⟫_ℝ) =
        ∫ x in Ω_open, f t x * TauCeti.W1p.value ψ x) ∧
    ContinuousOn (fun t ↦ ‖TauCeti.W1p.value (u t)‖ ^ 2) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (u s)‖ ^ 2)
        (2 * ∫ x in Ω_open, dt_u t x * TauCeti.W1p.value (u t) x) t) ∧
    ContinuousOn (fun t ↦ ‖TauCeti.W1p.value (w1pPosPart (u t))‖ ^ 2) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (w1pPosPart (u s))‖ ^ 2)
        (2 * ∫ x in Ω_open, dt_u t x * TauCeti.W1p.value (w1pPosPart (u t)) x) t) ∧
    ContinuousOn (fun t ↦ ‖TauCeti.W1p.value (w1pNegPart (u t))‖ ^ 2) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (w1pNegPart (u s))‖ ^ 2)
        (-2 * ∫ x in Ω_open, dt_u t x * TauCeti.W1p.value (w1pNegPart (u t)) x) t)

/-- Weak solution $(\theta, c, \phi)$ of the coupled thermo--reaction--phase system
`\eqref{eq:sys}`--`\eqref{eq:CI}` on $\Omega \times (0, T)$ with homogeneous Neumann boundary
conditions. -/
def IsThermoReactionPhaseSolution (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (ρ c_p d_c τ_φ ε lam β γ α L_c L_φ : ℝ)
    (k K_d K_r F : ℝ → ℝ) (H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin N) → ℝ)
    (c₀ φ₀ : TauCeti.W1p volume Ω_open 2) (T : ℝ)
    (θ c φ : ℝ → TauCeti.W1p volume Ω_open 2)
    (dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  IsWeakNeumannEvolution Ω_open (ρ * c_p)
      (fun t x ↦ k (TauCeti.W1p.value (φ t) x))
      (fun t x ↦ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x)
      θ₀ T θ dt_θ ∧
    IsWeakNeumannEvolution Ω_open 1
      (fun _ _ ↦ d_c)
      (fun t x ↦
        -β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
          γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x))
      (TauCeti.W1p.value c₀) T c dt_c ∧
    IsWeakNeumannEvolution Ω_open τ_φ
      (fun _ _ ↦ ε ^ 2)
      (fun t x ↦
        lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
          deriv F (TauCeti.W1p.value (φ t) x))
      (TauCeti.W1p.value φ₀) T φ dt_φ

end WeakSolutionFormulation

end Papers.arxiv_2604_21756

end

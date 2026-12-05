module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E Aydiner, "Equation of Motion for
   Thermodynamic Systems and Their Dynamical Equivalence with Mechanical and Electrical
   Systems", arXiv:2609.07810 (v1), https://arxiv.org/abs/2609.07810. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07810.ThermodynamicEoM
public import Papers.arxiv_2609_07810.LagrangeHamiltonian
public import Papers.arxiv_2609_07810.DimensionalAnalysis
public import Papers.arxiv_2609_07810.DynamicalEquivalence

/-!
# Thermodynamic Equation of Motion and Dynamical Equivalence (`arXiv:2609.07810v1`)

Formalization in Lean 4 of E Aydiner, *Equation of Motion for Thermodynamic Systems and Their
Dynamical Equivalence with Mechanical and Electrical Systems* (`arXiv:2609.07810v1`, `math-ph`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_07810.ThermodynamicEoM`: First law total power balance, extended
  irreversible thermodynamics entropy-deficit inertia `M = \alpha T`, mechanical-stability
  restoring coefficient `K = \Gamma_V \lambda_V^2`, Onsager particle-transfer resistance
  `R = T / L_N`, and the thermodynamic equation of motion
  `M \ddot{\phi} + R \dot{\phi} + K \phi = \mathcal{A}(t)` (Section 2).
- `Papers.arxiv_2609_07810.LagrangeHamiltonian`: Nondissipative limit (`R = 0`), energy
  conservation, quadratic Lagrangian `\mathcal{L}_{\mathrm{th}}`, Euler–Lagrange equivalence,
  canonical momentum `p_\phi = M \dot{\phi}`, Legendre-transformed Hamiltonian
  `\mathcal{H}_{\mathrm{th}}`, Hamilton's equations equivalence, and canonical correspondence
  across mechanical, electrical, and thermodynamic systems (Section 3).
- `Papers.arxiv_2609_07810.DimensionalAnalysis`: SI base-dimension exponent lattice `SIDim`
  and dimensional consistency of the first law, the coefficients `(M, R, K)`, the power-level
  equation, and the molar-potential-level equation (Appendices A and B).
- `Papers.arxiv_2609_07810.DynamicalEquivalence`: Dimensionless reduction of driven damped
  second-order linear systems to `Y'' + 2 \zeta Y' + Y = s(\tau)`, solution-space scaling
  bijections among mechanical oscillators, series RLC circuits, and open thermodynamic systems,
  joint intended-domain non-vacuity instantiation, and source-erratum counterexample (Appendix C).

## Source correspondence

- `ata.tex` (`arXiv:2609.07810v1`):
  - Section 1 (, lines 122–217) and Figure 1 (`x-figure.pdf`,
    ): canonical equations of motion for the damped mechanical oscillator,
    series RLC circuit, and open thermodynamic system (`DynamicalEquivalence`).
  - Section 2 (, lines 225–1219): `ThermodynamicEoM`.
  - Section 3 (, lines 1225–1550): `LagrangeHamiltonian`.
  - Appendix A (, lines 1590–1674) and Appendix B (,
    lines 1680–2288): `DimensionalAnalysis`.
  - Appendix C (, lines 2294–2683): `DynamicalEquivalence`.

## Formalization Notes

- See `README.md#formalization-notes` for the sign and equilibrium-rate discrepancy in
  equation `eq:entropy_dynamic_power` (`ata.tex`, line 461),
  verified by `erratum_entropy_dynamic_power_sign_counterexample` and repaired in
  `entropy_deficit_power`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07810

/-- End-to-end summary theorem combining the thermodynamic equation of motion derived from the
first law (`first_law_thermodynamic_dynamical_equivalence`) with the dimensional homogeneity of
both the power-level and molar-potential-level formulations (`power_level_terms_dimPower`,
`force_level_terms_dimMolarPotential`). -/
theorem thermodynamic_dynamical_equivalence_summary
    {α T ΓV lamV LN V₀ p₀ φc : ℝ}
    {φ φ' φ'' S Seq V V' p μ₁ μ₂ Udyn' dΔS' : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hΓ : 0 < ΓV) (hlam : lamV ≠ 0) (hLN : 0 < LN) (hφc : φc ≠ 0)
    (hφ'_ne : ∀ t, φ' t ≠ 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hS_eit : ∀ τ, S τ = Seq τ - (α / 2) * (φ' τ) ^ 2)
    (hdΔS : ∀ t, HasDerivAt (fun τ ↦ Seq τ - S τ) (dΔS' t) t)
    (hV_mode : ∀ τ, V τ - V₀ = lamV * φ τ)
    (hV : ∀ t, HasDerivAt V (V' t) t)
    (hp_resp : ∀ t, p t - p₀ = -ΓV * (V t - V₀))
    (hN_ons : ∀ t, φ' t = LN * ((μ₁ t - μ₂ t) / T))
    (hUdyn : ∀ t, Udyn' t =
      T * dΔS' t + pvDynamicPower (p t - p₀) (V' t) + (μ₁ t - μ₂ t) * φ' t) :
    IsDimensionlessOscillatorSol
      (thermoDampingRatio (thermoInertia α T) (thermoResistance T LN) (thermoRestoring ΓV lamV))
      (thermoDimlessAffinity (thermoInertia α T) (thermoRestoring ΓV lamV) φc
        (fun t ↦ thermoAffinity (Udyn' t) (φ' t)))
      (rescaleTraj (thermoFreq (thermoInertia α T) (thermoRestoring ΓV lamV)) φc φ) ∧
    (dimThermoM + dimPhiDot + dimPhiDDot = dimPower ∧
      dimThermoR + (2 : ℤ) • dimPhiDot = dimPower ∧
      dimThermoK + dimPhi + dimPhiDot = dimPower) ∧
    (dimThermoM + dimPhiDDot = dimMolarPotential ∧
      dimThermoR + dimPhiDot = dimMolarPotential ∧
      dimThermoK + dimPhi = dimMolarPotential) := by
  have hdim := first_law_thermodynamic_dynamical_equivalence hα hT hΓ hlam hLN hφc hφ'_ne
    hφ hφ' hS_eit hdΔS hV_mode hV hp_resp hN_ons hUdyn
  obtain ⟨hP1, hP2, hP3, _⟩ := power_level_terms_dimPower
  obtain ⟨hF1, hF2, hF3⟩ := force_level_terms_dimMolarPotential
  exact ⟨hdim, ⟨hP1, hP2, hP3⟩, ⟨hF1, hF2, hF3⟩⟩

end Papers.arxiv_2609_07810

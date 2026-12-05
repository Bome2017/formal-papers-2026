module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.LatticeHamiltonians

/-!
# Per-Spin Free Energy, Cumulant Thermodynamic Derivatives, and Finite-Volume Variance Scaling

Exact finite-volume per-spin free energy, magnetic susceptibility, and specific heat for finite
Ising spin systems in a uniform magnetic field, exact cumulant derivative identities with respect to
field $H$ and inverse temperature $\beta$, and finite-volume counterexamples exhibiting the explicit
volume factor $N = |V|$ in the fluctuation-dissipation formulas for normalized observables
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

- **Per-spin thermodynamic observables**: `isingFreeEnergyPerSpin`, `isingSusceptibilityPerSpin`,
  `isingSpecificHeatPerSpin`.
- **Cumulant thermodynamic derivative identities**: `hasDerivAt_isingFreeEnergyPerSpin_field`,
  `deriv_isingFreeEnergyPerSpin_field`, `hasDerivAt_isingMagPerSpin_field`,
  `isingSusceptibilityPerSpin_eq_variance`, `hasDerivAt_isingPressurePerSpin_beta`,
  `hasDerivAt_beta_mul_isingFreeEnergyPerSpin_beta`, `hasDerivAt_isingInternalEnergyPerSpin_beta`,
  `isingSpecificHeatPerSpin_eq_variance`.
- **Finite-volume variance scaling counterexamples**: `torus2_susceptibility_variance_lt_deriv`,
  `torus2_specificHeat_variance_lt_deriv`, `chain2_susceptibility_variance_lt_deriv`,
  `chain2_specificHeat_variance_lt_deriv`.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section II (`lines 79–98`):
  - Per-spin magnetization `\label{eq:magnetization_theo}` (`line 81`): `isingFreeEnergyPerSpin`,
    `hasDerivAt_isingFreeEnergyPerSpin_field`, `deriv_isingFreeEnergyPerSpin_field`.
  - Per-spin magnetic susceptibility `\label{eq:susceptibility_theo}` (`line 86`):
    `isingSusceptibilityPerSpin`, `hasDerivAt_isingMagPerSpin_field`,
    `isingSusceptibilityPerSpin_eq_variance`.
  - Per-spin internal energy `\label{eq:meanEnergy_theo}` (`line 91`):
    `hasDerivAt_isingPressurePerSpin_beta`, `hasDerivAt_beta_mul_isingFreeEnergyPerSpin_beta`.
  - Per-spin specific heat `\label{eq:specHeat_theo}` (`line 96`): `isingSpecificHeatPerSpin`,
    `hasDerivAt_isingInternalEnergyPerSpin_beta`, `isingSpecificHeatPerSpin_eq_variance`.
- Section IV (`lines 380, 386`) & Supplementary Material (`lines 870, 874`):
  `torus2_susceptibility_variance_lt_deriv`, `torus2_specificHeat_variance_lt_deriv`,
  `chain2_susceptibility_variance_lt_deriv`, `chain2_specificHeat_variance_lt_deriv`.

## Formalization Notes

In Section II (`lines 80–98`), $\beta F = -\ln Z$ omits the per-spin normalization $1/N$ (`N = |V|`)
needed for the per-spin magnetization $\mathcal{M} = -\partial F/\partial H$ (`line 81`) and
per-spin internal energy $U = \partial(\beta F)/\partial\beta$ (`line 91`), formalized with explicit
$|V|^{-1}$ normalization in `isingFreeEnergyPerSpin`. Furthermore, Section II (`lines 86, 96`),
Section IV (`lines 380, 386`), and the Supplementary Material (`lines 870, 874`) write the per-spin
susceptibility $\chi = \partial\mathcal{M}/\partial H$ and per-spin specific heat
$C = -\beta^2 \partial U/\partial\beta$ in terms of the normalized observables
$\mathcal{S} = \frac{1}{N}\sum_{x \in V} S_x$ and $\mathcal{E} = \frac{1}{N} E$ without the system
volume factor $N = |V|$ as $\beta \langle \Delta\mathcal{S}^2 \rangle$ and
$\beta^2 \langle \Delta\mathcal{E}^2 \rangle$. Because dividing an extensive observable by $N$
rescales its variance by $N^{-2}$, the exact finite-volume identities carry an explicit factor of
$N$: $\chi_V = \beta N \langle \Delta\mathcal{S}^2 \rangle$
(`hasDerivAt_isingMagPerSpin_field`, `isingSusceptibilityPerSpin_eq_variance`) and
$C_V = \beta^2 N \langle \Delta\mathcal{E}^2 \rangle$
(`hasDerivAt_isingInternalEnergyPerSpin_beta`, `isingSpecificHeatPerSpin_eq_variance`). The
theorems `torus2_susceptibility_variance_lt_deriv`, `torus2_specificHeat_variance_lt_deriv`,
`chain2_susceptibility_variance_lt_deriv`, and `chain2_specificHeat_variance_lt_deriv` exhibit
concrete counterexamples on `Fin 2 × Fin 2` ($N = 4$) and `Fin 2` ($N = 2$) at
$\beta = 1, J = 1, H = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### Per-spin free energy and exact cumulant thermodynamic derivatives -/

section ThermodynamicIdentities

/-- Finite-volume Helmholtz free energy per spin
$F_V(\beta, J, H) = -\frac{1}{\beta |V|} \log Z_V(\beta, J, H)$ on a finite vertex type $V$. -/
noncomputable def isingFreeEnergyPerSpin (V : Type*) [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (H : ℝ) : ℝ :=
  -(β * Fintype.card V)⁻¹ * isingPressure β J (fun _ ↦ H)

/-- Definitional unfolding of `isingFreeEnergyPerSpin`. -/
theorem isingFreeEnergyPerSpin_def (V : Type*) [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (H : ℝ) :
    isingFreeEnergyPerSpin V β J H =
      -(β * Fintype.card V)⁻¹ * isingPressure β J (fun _ ↦ H) := rfl

/-- Finite-volume magnetic susceptibility per spin
$\chi_V(\beta, J, H) = \frac{\partial}{\partial H}\langle \mathcal{S} \rangle_{\beta, J, H}$. -/
noncomputable def isingSusceptibilityPerSpin (V : Type*) [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (H : ℝ) : ℝ :=
  deriv (fun h ↦ isingExpect β J (fun _ ↦ h) meanSpin) H

/-- Definitional unfolding of `isingSusceptibilityPerSpin`. -/
theorem isingSusceptibilityPerSpin_def (V : Type*) [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (H : ℝ) :
    isingSusceptibilityPerSpin V β J H =
      deriv (fun h ↦ isingExpect β J (fun _ ↦ h) meanSpin) H := rfl

/-- Finite-volume specific heat per spin
$C_V(\beta, J, H) = -\beta^2 \frac{\partial}{\partial \beta}
\langle \mathcal{E}_{J, H} \rangle_{\beta, J, H}$. -/
noncomputable def isingSpecificHeatPerSpin (V : Type*) [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (H : ℝ) : ℝ :=
  -β ^ 2 * deriv (fun b ↦ isingExpect b J (fun _ ↦ H) (energyPerSpin J H)) β

/-- Definitional unfolding of `isingSpecificHeatPerSpin`. -/
theorem isingSpecificHeatPerSpin_def (V : Type*) [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (H : ℝ) :
    isingSpecificHeatPerSpin V β J H =
      -β ^ 2 * deriv (fun b ↦ isingExpect b J (fun _ ↦ H) (energyPerSpin J H)) β := rfl

private lemma isingExpect_centered_sq {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (f : (V → Bool) → ℝ) :
    isingExpect β J h (fun ω ↦ (f ω - isingExpect β J h f) ^ 2) =
      isingExpect β J h (fun ω ↦ f ω ^ 2) - isingExpect β J h f ^ 2 := by
  set μ : ℝ := isingExpect β J h f
  have hexp : (fun ω : V → Bool ↦ (f ω - μ) ^ 2) =
      fun ω ↦ (f ω ^ 2 - 2 * μ * f ω) + μ ^ 2 := by
    ext ω; ring
  rw [hexp, isingExpect_def, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, ← isingExpect_def, μ]
  ring

private lemma hasDerivAt_isingPressure_param {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (b : ℝ → ℝ) (h : ℝ → V → ℝ) (g' : (V → Bool) → ℝ) (t₀ : ℝ)
    (hg : ∀ ω : V → Bool,
      HasDerivAt (fun t ↦ -b t * isingHamiltonian J (h t) ω) (g' ω) t₀) :
    HasDerivAt (fun t ↦ isingPressure (b t) J (h t))
      (isingExpect (b t₀) J (h t₀) g') t₀ := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hw : ∀ ω : V → Bool,
      HasDerivAt (fun t ↦ isingBoltzmannWeight (b t) J (h t) ω)
        (isingBoltzmannWeight (b t₀) J (h t₀) ω * g' ω) t₀ := fun ω ↦ by
    simpa only [isingBoltzmannWeight_def] using (hg ω).exp
  have hZ : HasDerivAt (fun t ↦ isingPartition (b t) J (h t))
      (∑ ω : V → Bool, isingBoltzmannWeight (b t₀) J (h t₀) ω * g' ω) t₀ := by
    simpa only [isingPartition_def] using HasDerivAt.fun_sum fun ω _ ↦ hw ω
  have hP := hZ.log (isingPartition_pos (b t₀) J (h t₀)).ne'
  simpa only [isingPressure_def, isingExpect_eq_sum] using hP

private lemma hasDerivAt_isingExpect_param {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (b : ℝ → ℝ) (h : ℝ → V → ℝ) (f g' : (V → Bool) → ℝ) (t₀ : ℝ)
    (hg : ∀ ω : V → Bool,
      HasDerivAt (fun t ↦ -b t * isingHamiltonian J (h t) ω) (g' ω) t₀) :
    HasDerivAt (fun t ↦ isingExpect (b t) J (h t) f)
      (isingExpect (b t₀) J (h t₀) (fun ω ↦ f ω * g' ω) -
        isingExpect (b t₀) J (h t₀) f * isingExpect (b t₀) J (h t₀) g') t₀ := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [funext fun t ↦ isingExpect_eq_sum (b t) J (h t) f]
  have hw : ∀ ω : V → Bool,
      HasDerivAt (fun t ↦ isingBoltzmannWeight (b t) J (h t) ω)
        (isingBoltzmannWeight (b t₀) J (h t₀) ω * g' ω) t₀ := fun ω ↦ by
    simpa only [isingBoltzmannWeight_def] using (hg ω).exp
  have hnum : HasDerivAt
      (fun t ↦ ∑ ω : V → Bool, isingBoltzmannWeight (b t) J (h t) ω * f ω)
      (∑ ω : V → Bool, isingBoltzmannWeight (b t₀) J (h t₀) ω * (f ω * g' ω)) t₀ := by
    refine (HasDerivAt.fun_sum fun ω _ ↦ (hw ω).mul_const (f ω)).congr_deriv ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : HasDerivAt (fun t ↦ isingPartition (b t) J (h t))
      (∑ ω : V → Bool, isingBoltzmannWeight (b t₀) J (h t₀) ω * g' ω) t₀ := by
    simpa only [isingPartition_def] using HasDerivAt.fun_sum fun ω _ ↦ hw ω
  have hZ : isingPartition (b t₀) J (h t₀) ≠ 0 := (isingPartition_pos (b t₀) J (h t₀)).ne'
  refine (hnum.div hden hZ).congr_deriv ?_
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum]
  field_simp [hZ]

private lemma hasDerivAt_neg_beta_hamiltonian_field {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) (ω : V → Bool) :
    HasDerivAt (fun h ↦ -β * isingHamiltonian J (fun _ ↦ h) ω)
      (β * Fintype.card V * meanSpin ω) H := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfun : (fun h : ℝ ↦ -β * isingHamiltonian J (fun _ ↦ h) ω) =
      fun h ↦ (β / 2) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) +
        h * (β * Fintype.card V * meanSpin ω) := by
    ext h
    rw [isingHamiltonian_def, meanSpin_def, ← Finset.mul_sum]
    field_simp [hN]
    ring
  rw [hfun]
  simpa only [id_eq, one_mul, zero_add] using
    ((hasDerivAt_id H).mul_const (β * Fintype.card V * meanSpin ω)).const_add _

private lemma hasDerivAt_neg_beta_hamiltonian_beta {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) (ω : V → Bool) :
    HasDerivAt (fun b ↦ -b * isingHamiltonian J (fun _ ↦ H) ω)
      (-(Fintype.card V : ℝ) * energyPerSpin J H ω) β := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfun : (fun b : ℝ ↦ -b * isingHamiltonian J (fun _ ↦ H) ω) =
      fun b ↦ b * (-(Fintype.card V : ℝ) * energyPerSpin J H ω) := by
    ext b
    rw [energyPerSpin_def]
    field_simp [hN]
  rw [hfun]
  simpa only [id_eq, one_mul] using
    (hasDerivAt_id β).mul_const (-(Fintype.card V : ℝ) * energyPerSpin J H ω)

/-- **Magnetization from per-spin free energy**: for any nonempty finite vertex set $V$ and
$\beta \ne 0$, differentiating $h \mapsto F_V(\beta, J, h)$ at $H$ yields
$-\langle \mathcal{S} \rangle_{\beta, J, H}$. -/
theorem hasDerivAt_isingFreeEnergyPerSpin_field {V : Type*} [Fintype V] [Nonempty V]
    {β : ℝ} (hβ : β ≠ 0) (J : Matrix V V ℝ) (H : ℝ) :
    HasDerivAt (fun h ↦ isingFreeEnergyPerSpin V β J h)
      (-isingExpect β J (fun _ ↦ H) meanSpin) H := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp := hasDerivAt_isingPressure_param J (fun _ ↦ β) (fun h _ ↦ h)
    (fun ω ↦ β * Fintype.card V * meanSpin ω) H
    (hasDerivAt_neg_beta_hamiltonian_field β J H)
  refine (hp.const_mul (-(β * Fintype.card V)⁻¹)).congr_deriv ?_
  rw [isingExpect_def, integral_const_mul, ← isingExpect_def]
  field_simp [hβ, hN]

/-- Derivative form of the magnetization identity
$-\frac{\partial F_V}{\partial H} = \langle \mathcal{S} \rangle_{\beta, J, H}$ for $\beta \ne 0$.
-/
theorem deriv_isingFreeEnergyPerSpin_field {V : Type*} [Fintype V] [Nonempty V]
    {β : ℝ} (hβ : β ≠ 0) (J : Matrix V V ℝ) (H : ℝ) :
    -deriv (fun h ↦ isingFreeEnergyPerSpin V β J h) H =
      isingExpect β J (fun _ ↦ H) meanSpin := by
  rw [(hasDerivAt_isingFreeEnergyPerSpin_field hβ J H).deriv, neg_neg]

/-- **Magnetic susceptibility fluctuation-dissipation identity**: for any nonempty finite vertex
set $V$, differentiating the per-spin magnetization $h \mapsto \langle \mathcal{S} \rangle_{\beta,
J, h}$ at $H$ gives $\beta |V| \mathrm{Var}_{\beta, J, H}(\mathcal{S})$. -/
theorem hasDerivAt_isingMagPerSpin_field {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) :
    HasDerivAt (fun h ↦ isingExpect β J (fun _ ↦ h) meanSpin)
      (β * Fintype.card V * isingExpect β J (fun _ ↦ H)
        (fun ω ↦ (meanSpin ω - isingExpect β J (fun _ ↦ H) meanSpin) ^ 2)) H := by
  have he := hasDerivAt_isingExpect_param J (fun _ ↦ β) (fun h _ ↦ h) meanSpin
    (fun ω ↦ β * Fintype.card V * meanSpin ω) H
    (hasDerivAt_neg_beta_hamiltonian_field β J H)
  refine he.congr_deriv ?_
  rw [isingExpect_centered_sq]
  have h1 : isingExpect β J (fun _ ↦ H)
      (fun ω ↦ meanSpin ω * (β * Fintype.card V * meanSpin ω)) =
      β * Fintype.card V * isingExpect β J (fun _ ↦ H) (fun ω ↦ meanSpin ω ^ 2) := by
    rw [show (fun ω : V → Bool ↦ meanSpin ω * (β * Fintype.card V * meanSpin ω)) =
        fun ω ↦ (β * Fintype.card V) * meanSpin ω ^ 2 by ext ω; ring,
      isingExpect_def, integral_const_mul, ← isingExpect_def]
  have h2 : isingExpect β J (fun _ ↦ H) (fun ω ↦ β * Fintype.card V * meanSpin ω) =
      β * Fintype.card V * isingExpect β J (fun _ ↦ H) meanSpin := by
    rw [isingExpect_def, integral_const_mul, ← isingExpect_def]
  rw [h1, h2]
  ring

/-- Exact equality $\chi_V(\beta, J, H) = \beta |V| \mathrm{Var}_{\beta, J, H}(\mathcal{S})$. -/
theorem isingSusceptibilityPerSpin_eq_variance {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) :
    isingSusceptibilityPerSpin V β J H =
      β * Fintype.card V * isingExpect β J (fun _ ↦ H)
        (fun ω ↦ (meanSpin ω - isingExpect β J (fun _ ↦ H) meanSpin) ^ 2) :=
  (hasDerivAt_isingMagPerSpin_field β J H).deriv

/-- **Internal energy from normalized log-partition pressure**: for any nonempty finite vertex set
$V$, differentiating $b \mapsto -|V|^{-1} \Psi_V(b, J, H)$ at $\beta$ gives the average energy per
spin $\langle \mathcal{E}_{J, H} \rangle_{\beta, J, H}$. -/
theorem hasDerivAt_isingPressurePerSpin_beta {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) :
    HasDerivAt (fun b ↦ -(Fintype.card V : ℝ)⁻¹ * isingPressure b J (fun _ ↦ H))
      (isingExpect β J (fun _ ↦ H) (energyPerSpin J H)) β := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp := hasDerivAt_isingPressure_param J id (fun _ _ ↦ H)
    (fun ω ↦ -(Fintype.card V : ℝ) * energyPerSpin J H ω) β
    (hasDerivAt_neg_beta_hamiltonian_beta β J H)
  refine (hp.const_mul (-(Fintype.card V : ℝ)⁻¹)).congr_deriv ?_
  rw [id_eq, isingExpect_def, integral_const_mul, ← isingExpect_def]
  field_simp [hN]

/-- For $\beta \ne 0$, differentiating $b \mapsto b F_V(b, J, H)$ at $\beta$ yields the internal
energy per spin $\langle \mathcal{E}_{J, H} \rangle_{\beta, J, H}$. -/
theorem hasDerivAt_beta_mul_isingFreeEnergyPerSpin_beta {V : Type*} [Fintype V] [Nonempty V]
    {β : ℝ} (hβ : β ≠ 0) (J : Matrix V V ℝ) (H : ℝ) :
    HasDerivAt (fun b ↦ b * isingFreeEnergyPerSpin V b J H)
      (isingExpect β J (fun _ ↦ H) (energyPerSpin J H)) β := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (hasDerivAt_isingPressurePerSpin_beta β J H).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hβ] with b hb
  have hb' : b ≠ 0 := hb
  rw [isingFreeEnergyPerSpin_def]
  field_simp [hb', hN]

/-- **Internal-energy derivative identity**: for any nonempty finite vertex set $V$, differentiating
$b \mapsto \langle \mathcal{E}_{J, H} \rangle_{b, J, H}$ at $\beta$ gives
$-|V| \mathrm{Var}_{\beta, J, H}(\mathcal{E}_{J, H})$. -/
theorem hasDerivAt_isingInternalEnergyPerSpin_beta {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) :
    HasDerivAt (fun b ↦ isingExpect b J (fun _ ↦ H) (energyPerSpin J H))
      (-(Fintype.card V : ℝ) * isingExpect β J (fun _ ↦ H)
        (fun ω ↦ (energyPerSpin J H ω -
          isingExpect β J (fun _ ↦ H) (energyPerSpin J H)) ^ 2)) β := by
  have he := hasDerivAt_isingExpect_param J id (fun _ _ ↦ H) (energyPerSpin J H)
    (fun ω ↦ -(Fintype.card V : ℝ) * energyPerSpin J H ω) β
    (hasDerivAt_neg_beta_hamiltonian_beta β J H)
  refine he.congr_deriv ?_
  rw [id_eq, isingExpect_centered_sq]
  have h1 : isingExpect β J (fun _ ↦ H)
      (fun ω ↦ energyPerSpin J H ω * (-(Fintype.card V : ℝ) * energyPerSpin J H ω)) =
      -(Fintype.card V : ℝ) *
        isingExpect β J (fun _ ↦ H) (fun ω ↦ energyPerSpin J H ω ^ 2) := by
    rw [show (fun ω : V → Bool ↦
          energyPerSpin J H ω * (-(Fintype.card V : ℝ) * energyPerSpin J H ω)) =
        fun ω ↦ (-(Fintype.card V : ℝ)) * energyPerSpin J H ω ^ 2 by ext ω; ring,
      isingExpect_def, integral_const_mul, ← isingExpect_def]
  have h2 : isingExpect β J (fun _ ↦ H)
      (fun ω ↦ -(Fintype.card V : ℝ) * energyPerSpin J H ω) =
      -(Fintype.card V : ℝ) * isingExpect β J (fun _ ↦ H) (energyPerSpin J H) := by
    rw [isingExpect_def, integral_const_mul, ← isingExpect_def]
  rw [h1, h2]
  ring

/-- Exact equality
$C_V(\beta, J, H) = \beta^2 |V| \mathrm{Var}_{\beta, J, H}(\mathcal{E}_{J, H})$. -/
theorem isingSpecificHeatPerSpin_eq_variance {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (H : ℝ) :
    isingSpecificHeatPerSpin V β J H =
      β ^ 2 * Fintype.card V * isingExpect β J (fun _ ↦ H)
        (fun ω ↦ (energyPerSpin J H ω -
          isingExpect β J (fun _ ↦ H) (energyPerSpin J H)) ^ 2) := by
  rw [isingSpecificHeatPerSpin_def, (hasDerivAt_isingInternalEnergyPerSpin_beta β J H).deriv]
  ring

end ThermodynamicIdentities

/-! ### Finite-volume variance scaling counterexamples -/

section FiniteVolumeVarianceDiscrepancies

private lemma isingExpect_centered_sq_pos_of_ne {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) {f : (V → Bool) → ℝ} {ω₁ ω₂ : V → Bool}
    (hne : f ω₁ ≠ f ω₂) :
    0 < isingExpect β J h (fun ω ↦ (f ω - isingExpect β J h f) ^ 2) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  set μ : ℝ := isingExpect β J h f
  have hex : ∃ ω₀ : V → Bool, f ω₀ - μ ≠ 0 := by
    by_cases h1 : f ω₁ - μ = 0
    · refine ⟨ω₂, fun h2 ↦ hne ?_⟩
      linarith
    · exact ⟨ω₁, h1⟩
  rcases hex with ⟨ω₀, hω₀⟩
  rw [isingExpect_eq_sum]
  refine div_pos ?_ (isingPartition_pos β J h)
  exact Finset.sum_pos'
    (fun ω _ ↦ mul_nonneg (isingBoltzmannWeight_pos β J h ω).le (sq_nonneg _))
    ⟨ω₀, Finset.mem_univ ω₀, mul_pos (isingBoltzmannWeight_pos β J h ω₀) (sq_pos_of_ne_zero hω₀)⟩

private lemma energyPerSpin_const_true_ne_false {V : Type*} [Fintype V] [Nonempty V]
    (J : Matrix V V ℝ) {H : ℝ} (hH : H ≠ 0) :
    energyPerSpin J H (fun _ ↦ true) ≠ energyPerSpin J H (fun _ ↦ false) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  intro heq
  have hham : isingHamiltonian J (fun _ ↦ H) (fun _ ↦ true) =
      isingHamiltonian J (fun _ ↦ H) (fun _ ↦ false) := by
    have h1 := congrArg (· * (Fintype.card V : ℝ)) heq
    simpa only [energyPerSpin_def, div_mul_cancel₀ _ hN] using h1
  rw [isingHamiltonian_def, isingHamiltonian_def] at hham
  simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hham
  have hdiff : 2 * ((Fintype.card V : ℝ) * H) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h2 | hNH
  · norm_num at h2
  · exact (mul_ne_zero hN hH) hNH

/-- Concrete counterexample on `Fin 2 × Fin 2` ($N = 4$) at $\beta = 1, J = 1, H = 1$:
$\beta \mathrm{Var}(\mathcal{S}) < \frac{\partial}{\partial H}\langle \mathcal{S} \rangle$,
demonstrating the factor $N = n^2$ omitted in Section IV (`line 380`). -/
theorem torus2_susceptibility_variance_lt_deriv :
    (1 : ℝ) * isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
        (fun ω ↦ (meanSpin ω -
          isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1) meanSpin) ^ 2) <
      deriv (fun h ↦ isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ h) meanSpin) 1 := by
  rw [(hasDerivAt_isingMagPerSpin_field 1 (torusCouplingMatrix 2 1) 1).deriv, Fintype.card_prod,
    Fintype.card_fin]
  have hpos : 0 < isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
      (fun ω ↦ (meanSpin ω -
        isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1) meanSpin) ^ 2) :=
    isingExpect_centered_sq_pos_of_ne 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
      (ω₁ := fun _ ↦ true) (ω₂ := fun _ ↦ false)
      (by rw [meanSpin_const_true, meanSpin_const_false]; norm_num)
  push_cast
  linarith

/-- Concrete counterexample on `Fin 2 × Fin 2` ($N = 4$) at $\beta = 1, J = 1, H = 1$:
$\beta^2 \mathrm{Var}(\mathcal{E}) < -\beta^2 \frac{\partial}{\partial\beta}\langle \mathcal{E}
\rangle$, demonstrating the factor $N = n^2$ omitted in Section IV (`line 386`). -/
theorem torus2_specificHeat_variance_lt_deriv :
    (1 : ℝ) ^ 2 * isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
        (fun ω ↦ (energyPerSpin (torusCouplingMatrix 2 1) 1 ω -
          isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
            (energyPerSpin (torusCouplingMatrix 2 1) 1)) ^ 2) <
      -(1 : ℝ) ^ 2 * deriv (fun b ↦ isingExpect b (torusCouplingMatrix 2 1) (fun _ ↦ 1)
        (energyPerSpin (torusCouplingMatrix 2 1) 1)) 1 := by
  rw [(hasDerivAt_isingInternalEnergyPerSpin_beta 1 (torusCouplingMatrix 2 1) 1).deriv,
    Fintype.card_prod, Fintype.card_fin]
  have hpos : 0 < isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
      (fun ω ↦ (energyPerSpin (torusCouplingMatrix 2 1) 1 ω -
        isingExpect 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
          (energyPerSpin (torusCouplingMatrix 2 1) 1)) ^ 2) :=
    isingExpect_centered_sq_pos_of_ne 1 (torusCouplingMatrix 2 1) (fun _ ↦ 1)
      (energyPerSpin_const_true_ne_false (torusCouplingMatrix 2 1) one_ne_zero)
  push_cast
  linarith

/-- Concrete counterexample on `Fin 2` ($N = 2$) at $\beta = 1, J = 1, H = 1$:
$\beta \mathrm{Var}(\mathcal{S}) < \frac{\partial}{\partial H}\langle \mathcal{S} \rangle$,
demonstrating the factor $N = n$ omitted in the Supplementary Material (`line 870`). -/
theorem chain2_susceptibility_variance_lt_deriv :
    (1 : ℝ) * isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
        (fun ω ↦ (meanSpin ω -
          isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1) meanSpin) ^ 2) <
      deriv (fun h ↦ isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ h) meanSpin) 1 := by
  rw [(hasDerivAt_isingMagPerSpin_field 1 (chainCouplingMatrix 2 1) 1).deriv, Fintype.card_fin]
  have hpos : 0 < isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
      (fun ω ↦ (meanSpin ω -
        isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1) meanSpin) ^ 2) :=
    isingExpect_centered_sq_pos_of_ne 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
      (ω₁ := fun _ ↦ true) (ω₂ := fun _ ↦ false)
      (by rw [meanSpin_const_true, meanSpin_const_false]; norm_num)
  push_cast
  linarith

/-- Concrete counterexample on `Fin 2` ($N = 2$) at $\beta = 1, J = 1, H = 1$:
$\beta^2 \mathrm{Var}(\mathcal{E}) < -\beta^2 \frac{\partial}{\partial\beta}\langle \mathcal{E}
\rangle$, demonstrating the factor $N = n$ omitted in the Supplementary Material (`line 874`). -/
theorem chain2_specificHeat_variance_lt_deriv :
    (1 : ℝ) ^ 2 * isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
        (fun ω ↦ (energyPerSpin (chainCouplingMatrix 2 1) 1 ω -
          isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
            (energyPerSpin (chainCouplingMatrix 2 1) 1)) ^ 2) <
      -(1 : ℝ) ^ 2 * deriv (fun b ↦ isingExpect b (chainCouplingMatrix 2 1) (fun _ ↦ 1)
        (energyPerSpin (chainCouplingMatrix 2 1) 1)) 1 := by
  rw [(hasDerivAt_isingInternalEnergyPerSpin_beta 1 (chainCouplingMatrix 2 1) 1).deriv,
    Fintype.card_fin]
  have hpos : 0 < isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
      (fun ω ↦ (energyPerSpin (chainCouplingMatrix 2 1) 1 ω -
        isingExpect 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
          (energyPerSpin (chainCouplingMatrix 2 1) 1)) ^ 2) :=
    isingExpect_centered_sq_pos_of_ne 1 (chainCouplingMatrix 2 1) (fun _ ↦ 1)
      (energyPerSpin_const_true_ne_false (chainCouplingMatrix 2 1) one_ne_zero)
  push_cast
  linarith

end FiniteVolumeVarianceDiscrepancies

end Papers.arxiv_2607_16735

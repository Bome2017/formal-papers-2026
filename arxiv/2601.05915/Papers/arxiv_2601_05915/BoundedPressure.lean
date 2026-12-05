module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import Papers.arxiv_2601_05915.AnalyticPerturbation
public import Papers.arxiv_2601_05915.SchneiderCoding

/-!
# Canonical Thermodynamic and Multifractal Objects on Bounded-Valuation Subsystems

Shared interface connecting the bounded-valuation Schneider subsystems
$(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$ to the symbolic full-shift thermodynamic formalism on
`Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (BoundedSymbol p n))` and to canonical pointwise
dimensions under standard Lean axioms:
1. **Symbolic–$p$-adic conjugacy bridges**: `boundedSymHomeomorph`, `boundedSymMeasurableEquiv`,
   and shift semiconjugacy `semiconj_boundedSymHomeomorph`.
2. **Subsystem potentials, pressure, equilibrium measures, and temperature**:
   `boundedPullback`, `boundedLogPsi`, `boundedPressure` ($P_n(\rho)$),
   `boundedGeomPressure` ($P_n(-t\log\psi)$), `boundedNormPotential` ($\log\vartheta$),
   `boundedTemp` ($\mathcal{T}(q)$), `boundedSymEquilibrium` ($\mu_\zeta$),
   `boundedEquilibrium` ($\nu_\rho$ on $p\mathbb{Z}_{p,n} \setminus F$), and
   `boundedAmbientEquilibrium` ($\nu_\rho$ pushed forward to $p\mathbb{Z}_p$).
3. **Pointwise dimension decomposition**: `HasPointwiseDim`, `IsExactDimensional`,
   `pointwiseDimLevelSet` ($K_\alpha$), `pointwiseDimIrregularSet` ($K_\infty$),
   `pointwiseDimSpectrum` ($f_\nu(\alpha)$), and partition identity
   $p\mathbb{Z}_{p,n} = K_\infty \cup \bigcup_{\alpha \in \mathbb{R}} K_\alpha$.

## Main declarations
- `Papers.arxiv_2601_05915.boundedSymHomeomorph`,
  `Papers.arxiv_2601_05915.boundedSymMeasurableEquiv`,
  `Papers.arxiv_2601_05915.boundedPullback`, `Papers.arxiv_2601_05915.boundedLogPsi`,
  `Papers.arxiv_2601_05915.boundedPressure`, `Papers.arxiv_2601_05915.boundedGeomPressure`,
  `Papers.arxiv_2601_05915.boundedNormPotential`, `Papers.arxiv_2601_05915.boundedTemp`.
- `Papers.arxiv_2601_05915.boundedSymEquilibrium`,
  `Papers.arxiv_2601_05915.boundedEquilibrium`,
  `Papers.arxiv_2601_05915.boundedAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.boundedGeomEquilibrium`,
  `Papers.arxiv_2601_05915.boundedGeomAmbientEquilibrium`.
- `Papers.arxiv_2601_05915.HasPointwiseDim`, `Papers.arxiv_2601_05915.IsExactDimensional`,
  `Papers.arxiv_2601_05915.pointwiseDimLevelSet`,
  `Papers.arxiv_2601_05915.pointwiseDimIrregularSet`,
  `Papers.arxiv_2601_05915.pointwiseDimSpectrum`,
  `Papers.arxiv_2601_05915.boundedValSet_eq_irregular_union_iUnion_levelSet`.

## Source correspondence
Section 3 (`Lyapunov_scheinder.tex`, lines 620--651) of Matias Alvarado and
Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$*
(`arXiv:2601.05915`).

## Formalization Notes
None.
-/

public section

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

section BoundedThermodynamicInterface
variable (p n : ℕ) [hp : Fact p.Prime]

/-- Topological conjugacy between `OneSidedMarkovSpace (FullRel (BoundedSymbol p n))` and
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def boundedSymHomeomorph :
    OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) ≃ₜ
      ↥(boundedValSet p n \ finiteExpansionSet p) :=
  (fullMarkovHomeomorph (BoundedSymbol p n)).symm.trans (boundedCodingHomeomorph p n)

lemma boundedSymHomeomorph_def :
    boundedSymHomeomorph p n =
      (fullMarkovHomeomorph (BoundedSymbol p n)).symm.trans (boundedCodingHomeomorph p n) := by
  unfold boundedSymHomeomorph; rfl

@[simp, grind =]
theorem boundedSymHomeomorph_apply (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedSymHomeomorph p n ω = boundedCodingHomeomorph p n ω.1 := by
  unfold boundedSymHomeomorph; rfl

@[simp, grind =]
theorem boundedSymHomeomorph_symm_val (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    ((boundedSymHomeomorph p n).symm x).1 = (boundedCodingHomeomorph p n).symm x := by
  unfold boundedSymHomeomorph; rfl

/-- Measurable conjugacy between `OneSidedMarkovSpace (FullRel (BoundedSymbol p n))` and
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def boundedSymMeasurableEquiv :
    OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) ≃ᵐ
      ↥(boundedValSet p n \ finiteExpansionSet p) :=
  (boundedSymHomeomorph p n).toMeasurableEquiv

@[simp, grind =]
theorem boundedSymMeasurableEquiv_apply (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedSymMeasurableEquiv p n ω = boundedCodingHomeomorph p n ω.1 := by
  unfold boundedSymMeasurableEquiv; simp

@[simp, grind =]
theorem boundedSymMeasurableEquiv_symm_val (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    ((boundedSymMeasurableEquiv p n).symm x).1 = (boundedCodingHomeomorph p n).symm x := by
  unfold boundedSymMeasurableEquiv; simp

/-- `boundedSymHomeomorph p n` intertwines `oneSidedMarkovShift` with `schneiderBoundedRestrict`. -/
theorem boundedSymHomeomorph_shift (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedSymHomeomorph p n (oneSidedMarkovShift (FullRel (BoundedSymbol p n)) ω) =
      schneiderBoundedRestrict p n (boundedSymHomeomorph p n ω) := by
  have hshift : (oneSidedMarkovShift (FullRel (BoundedSymbol p n)) ω).1 =
      TauCeti.Probability.shift (BoundedSymbol p n) ω.1 :=
    funext fun k ↦ by simp [TauCeti.Probability.shift_apply]
  rw [boundedSymHomeomorph_apply, hshift, boundedCodingHomeomorph_shift, boundedSymHomeomorph_apply]

/-- Semiconjugacy
`Semiconj (boundedSymHomeomorph p n) oneSidedMarkovShift schneiderBoundedRestrict`. -/
theorem semiconj_boundedSymHomeomorph :
    Function.Semiconj (boundedSymHomeomorph p n)
      (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) (schneiderBoundedRestrict p n) :=
  boundedSymHomeomorph_shift p n

/-- Symbolic pullback $\zeta = \rho \circ \pi_n$ of an observable
$\rho : p\mathbb{Z}_p \setminus F \to \mathbb{R}$ to
`OneSidedMarkovSpace (FullRel (BoundedSymbol p n))`. -/
noncomputable def boundedPullback (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) : ℝ :=
  ρ (boundedIncl p n (boundedCodingHomeomorph p n ω.1))

lemma boundedPullback_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    boundedPullback p n ρ = fun ω ↦ ρ (boundedIncl p n (boundedCodingHomeomorph p n ω.1)) := by
  unfold boundedPullback; rfl

@[simp, grind =]
theorem boundedPullback_apply (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedPullback p n ρ ω = ρ (boundedIncl p n (boundedCodingHomeomorph p n ω.1)) := by
  unfold boundedPullback; rfl

/-- Symbolic geometric expansion potential $\log(\psi \circ \pi_n)(\omega) = a_1(\omega_0) \log p$
on `OneSidedMarkovSpace (FullRel (BoundedSymbol p n))`. -/
noncomputable def boundedLogPsi (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) : ℝ :=
  boundedPullback p n (fun x ↦ Real.log (geomPotential p x.1)) ω

lemma boundedLogPsi_def :
    boundedLogPsi p n = boundedPullback p n (fun x ↦ Real.log (geomPotential p x.1)) := by
  unfold boundedLogPsi; rfl

@[simp, grind =]
theorem boundedLogPsi_apply (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedLogPsi p n ω = ((ω.1 0).1.1 : ℝ) * Real.log p := by
  simp [boundedLogPsi_def]

/-- `boundedLogPsi p n` is $\theta$-Hölder for every $\theta > 0$. -/
theorem isOneSidedHolder_boundedLogPsi {θ : ℝ} (hθ : 0 < θ) :
    IsOneSidedHolder θ (boundedLogPsi p n) := by
  rw [boundedLogPsi_def, boundedPullback_def]
  exact isOneSidedHolder_log_geomPotential_comp_boundedCodingHomeomorph hθ

/-- Uniform positive lower bound $\log p \le \log(\psi \circ \pi_n)(\omega)$. -/
theorem log_le_boundedLogPsi (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    Real.log p ≤ boundedLogPsi p n ω := by
  rw [boundedLogPsi_apply]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  simpa using mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr (ω.1 0).1.2.1) hlog

/-- Uniform upper bound $\log(\psi \circ \pi_n)(\omega) \le n \log p$. -/
theorem boundedLogPsi_le_mul_log (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedLogPsi p n ω ≤ (n : ℝ) * Real.log p := by
  rw [boundedLogPsi_apply]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ω.1 0).1.2.2) hlog

/-- Strictly positive uniform lower bound witness for `boundedLogPsi p n`. -/
theorem exists_pos_le_boundedLogPsi :
    ∃ c₀ > 0, ∀ ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)),
      c₀ ≤ boundedLogPsi p n ω :=
  ⟨Real.log p, Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt), log_le_boundedLogPsi p n⟩

/-- Subsystem topological pressure $P_n(\rho)$ on $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$. -/
noncomputable def boundedPressure (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) : ℝ :=
  sftTopologicalPressure (FullRel (BoundedSymbol p n)) (boundedPullback p n ρ)

lemma boundedPressure_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    boundedPressure p n ρ =
      sftTopologicalPressure (FullRel (BoundedSymbol p n)) (boundedPullback p n ρ) := by
  unfold boundedPressure; rfl

/-- Subsystem geometric pressure $P_n(-t \log \psi)$ at inverse temperature $t \in \mathbb{R}$. -/
noncomputable def boundedGeomPressure (t : ℝ) : ℝ :=
  boundedPressure p n (fun x ↦ -t * Real.log (geomPotential p x.1))

lemma boundedGeomPressure_def (t : ℝ) :
    boundedGeomPressure p n t =
      boundedPressure p n (fun x ↦ -t * Real.log (geomPotential p x.1)) := by
  unfold boundedGeomPressure; rfl

/-- `boundedGeomPressure p n t` coincides with `sftTopologicalPressure` of
`(-t) • boundedLogPsi p n`. -/
theorem boundedGeomPressure_eq_sftTopologicalPressure (t : ℝ) :
    boundedGeomPressure p n t =
      sftTopologicalPressure (FullRel (BoundedSymbol p n)) ((-t) • boundedLogPsi p n) := by
  rw [boundedGeomPressure_def, boundedPressure_def, boundedLogPsi_def]
  congr 1

/-- Pressure-normalized symbolic potential $\log \vartheta = \rho \circ \pi_n - P_n(\rho)$. -/
noncomputable def boundedNormPotential (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) : ℝ :=
  boundedPullback p n ρ ω - boundedPressure p n ρ

lemma boundedNormPotential_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    boundedNormPotential p n ρ = fun ω ↦ boundedPullback p n ρ ω - boundedPressure p n ρ := by
  unfold boundedNormPotential; rfl

@[simp, grind =]
theorem boundedNormPotential_apply (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedNormPotential p n ρ ω = boundedPullback p n ρ ω - boundedPressure p n ρ := by
  unfold boundedNormPotential; rfl

/-- Bowen--Pesin--Weiss multifractal temperature function $\mathcal{T}(q)$ solving
$P_n(-\mathcal{T}(q)\log(\psi \circ \pi_n) + q \log\vartheta) = 0$. -/
noncomputable def boundedTemp (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) : ℝ :=
  symbolicTemp (boundedLogPsi p n) (boundedNormPotential p n ρ) q

lemma boundedTemp_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedTemp p n ρ q = symbolicTemp (boundedLogPsi p n) (boundedNormPotential p n ρ) q := by
  unfold boundedTemp; rfl

/-- Canonical symbolic equilibrium measure on `OneSidedMarkovSpace (FullRel (BoundedSymbol p n))`
for a potential $\zeta$ (totalized to `0` when no unique equilibrium measure exists). -/
noncomputable def boundedSymEquilibrium
    (ζ : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) → ℝ) :
    Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) := by
  classical
  exact if h : ∃! μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))),
      IsProbabilityMeasure μ ∧
      MeasurePreserving (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) μ μ ∧
      measureFreeEnergy (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) ζ μ =
        sftTopologicalPressure (FullRel (BoundedSymbol p n)) ζ
    then h.choose else 0

/-- Specification and uniqueness of `boundedSymEquilibrium` for any one-sided $\theta$-Hölder
potential $\zeta$ ($0 < \theta < 1$) when $1 \le n$. -/
theorem boundedSymEquilibrium_spec {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ζ : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) → ℝ} (hζ : IsOneSidedHolder θ ζ) :
    (IsProbabilityMeasure (boundedSymEquilibrium p n ζ) ∧
      MeasurePreserving (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        (boundedSymEquilibrium p n ζ) (boundedSymEquilibrium p n ζ) ∧
      measureFreeEnergy (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) ζ
        (boundedSymEquilibrium p n ζ) =
          sftTopologicalPressure (FullRel (BoundedSymbol p n)) ζ) ∧
    ∀ μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))),
      IsProbabilityMeasure μ →
      MeasurePreserving (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) μ μ →
      measureFreeEnergy (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) ζ μ =
        sftTopologicalPressure (FullRel (BoundedSymbol p n)) ζ →
      μ = boundedSymEquilibrium p n ζ := by
  classical
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  have hex := existsUnique_oneSided_equilibrium isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hζ
  have heq : boundedSymEquilibrium p n ζ = hex.choose := by
    unfold boundedSymEquilibrium
    exact dite_eq_left hex
  rw [heq]
  exact ⟨hex.choose_spec.1, fun μ h1 h2 h3 ↦ hex.choose_spec.2 μ ⟨h1, h2, h3⟩⟩

/-- Pushforward equilibrium state $\nu_\rho = (\pi_n)_* \mu_\zeta$ on
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def boundedEquilibrium (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    Measure ↥(boundedValSet p n \ finiteExpansionSet p) :=
  (boundedSymEquilibrium p n (boundedPullback p n ρ)).map (boundedSymMeasurableEquiv p n)

lemma boundedEquilibrium_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    boundedEquilibrium p n ρ =
      (boundedSymEquilibrium p n (boundedPullback p n ρ)).map (boundedSymMeasurableEquiv p n) := by
  unfold boundedEquilibrium; rfl

/-- Pushforward equilibrium state $\nu_\rho$ viewed as a Borel measure on the ambient space
`↥(IsLocalRing.maximalIdeal ℤ_[p])` supported on `boundedValSet p n \ finiteExpansionSet p`. -/
noncomputable def boundedAmbientEquilibrium (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    Measure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  (boundedEquilibrium p n ρ).map Subtype.val

lemma boundedAmbientEquilibrium_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    boundedAmbientEquilibrium p n ρ = (boundedEquilibrium p n ρ).map Subtype.val := by
  unfold boundedAmbientEquilibrium; rfl

/-- Subsystem equilibrium state $\nu_{t, n}$ of $-t \log \psi$ on
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def boundedGeomEquilibrium (t : ℝ) :
    Measure ↥(boundedValSet p n \ finiteExpansionSet p) :=
  boundedEquilibrium p n (fun x ↦ -t * Real.log (geomPotential p x.1))

lemma boundedGeomEquilibrium_def (t : ℝ) :
    boundedGeomEquilibrium p n t =
      boundedEquilibrium p n (fun x ↦ -t * Real.log (geomPotential p x.1)) := by
  unfold boundedGeomEquilibrium; rfl

/-- Subsystem equilibrium state $\nu_{t, n}$ of $-t \log \psi$ viewed as a Borel measure on
`↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
noncomputable def boundedGeomAmbientEquilibrium (t : ℝ) :
    Measure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  boundedAmbientEquilibrium p n (fun x ↦ -t * Real.log (geomPotential p x.1))

lemma boundedGeomAmbientEquilibrium_def (t : ℝ) :
    boundedGeomAmbientEquilibrium p n t =
      boundedAmbientEquilibrium p n (fun x ↦ -t * Real.log (geomPotential p x.1)) := by
  unfold boundedGeomAmbientEquilibrium; rfl

end BoundedThermodynamicInterface

/-! ### Pointwise Dimension Level Sets $K_\alpha$, $K_\infty$, and Spectrum $f_\nu(\alpha)$ -/

section PointwiseDimDecomposition

/-- Guarded finite real pointwise dimension predicate $d_\mu(x) = \alpha$ (`0 ≤ α` and
$\underline{d}_\mu(x) = \overline{d}_\mu(x) = \alpha$). -/
def HasPointwiseDim {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) (α : ℝ) : Prop :=
  0 ≤ α ∧ lowerPointwiseDim μ x = ENNReal.ofReal α ∧ upperPointwiseDim μ x = ENNReal.ofReal α

lemma hasPointwiseDim_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) (α : ℝ) :
    HasPointwiseDim μ x α =
      (0 ≤ α ∧ lowerPointwiseDim μ x = ENNReal.ofReal α ∧
        upperPointwiseDim μ x = ENNReal.ofReal α) := by
  unfold HasPointwiseDim; rfl

@[simp, grind =]
theorem hasPointwiseDim_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} {α : ℝ} :
    HasPointwiseDim μ x α ↔
      0 ≤ α ∧ lowerPointwiseDim μ x = ENNReal.ofReal α ∧
        upperPointwiseDim μ x = ENNReal.ofReal α := by
  unfold HasPointwiseDim; rfl

/-- Uniqueness of the pointwise dimension $\alpha$ at $x$. -/
theorem HasPointwiseDim.unique {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} {α₁ α₂ : ℝ}
    (h₁ : HasPointwiseDim μ x α₁) (h₂ : HasPointwiseDim μ x α₂) : α₁ = α₂ := by
  rw [hasPointwiseDim_iff] at h₁ h₂
  have heq : ENNReal.ofReal α₁ = ENNReal.ofReal α₂ := h₁.2.1.symm.trans h₂.2.1
  rwa [ENNReal.ofReal_eq_ofReal_iff h₁.1 h₂.1] at heq

/-- Exact dimensionality predicate: a measure $\mu$ is exact dimensional of dimension $d \ge 0$ if
`HasPointwiseDim μ x d` holds for $\mu$-almost every $x$. -/
def IsExactDimensional {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ᵐ x ∂μ, HasPointwiseDim μ x d

lemma isExactDimensional_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : ℝ) :
    IsExactDimensional μ d = (0 ≤ d ∧ ∀ᵐ x ∂μ, HasPointwiseDim μ x d) := by
  unfold IsExactDimensional; rfl

variable (p n : ℕ) [Fact p.Prime]

/-- Pointwise-dimension level set
$K_\alpha(\nu) = \{x \in p\mathbb{Z}_{p,n} : d_\nu(x) = \alpha\}$. -/
def pointwiseDimLevelSet (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ boundedValSet p n | HasPointwiseDim ν x α}

lemma pointwiseDimLevelSet_def (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    pointwiseDimLevelSet p n ν α = {x ∈ boundedValSet p n | HasPointwiseDim ν x α} := by
  unfold pointwiseDimLevelSet; rfl

@[simp, grind =]
theorem mem_pointwiseDimLevelSet_iff {ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    {α : ℝ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ pointwiseDimLevelSet p n ν α ↔ x ∈ boundedValSet p n ∧ HasPointwiseDim ν x α := by
  unfold pointwiseDimLevelSet; rfl

/-- Irregular pointwise-dimension set $K_\infty(\nu)$ on $p\mathbb{Z}_{p,n}$ where no finite
pointwise dimension exists. -/
def pointwiseDimIrregularSet (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ boundedValSet p n | ¬ ∃ α : ℝ, HasPointwiseDim ν x α}

lemma pointwiseDimIrregularSet_def (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    pointwiseDimIrregularSet p n ν =
      {x ∈ boundedValSet p n | ¬ ∃ α : ℝ, HasPointwiseDim ν x α} := by
  unfold pointwiseDimIrregularSet; rfl

/-- Pointwise-dimension multifractal spectrum $f_\nu(\alpha) = \dim_{\mathrm{H}}(K_\alpha(\nu))$
valued in `ℝ`. -/
noncomputable def pointwiseDimSpectrum
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) : ℝ :=
  (dimH (pointwiseDimLevelSet p n ν α)).toReal

lemma pointwiseDimSpectrum_def
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    pointwiseDimSpectrum p n ν α = (dimH (pointwiseDimLevelSet p n ν α)).toReal := by
  unfold pointwiseDimSpectrum; rfl

@[simp]
theorem ofReal_pointwiseDimSpectrum
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    ENNReal.ofReal (pointwiseDimSpectrum p n ν α) = dimH (pointwiseDimLevelSet p n ν α) := by
  rw [pointwiseDimSpectrum_def]
  exact ENNReal.ofReal_toReal (dimH_lt_top _).ne

/-- Multifractal decomposition
$p\mathbb{Z}_{p,n} = K_\infty(\nu) \cup \bigcup_{\alpha \in \mathbb{R}} K_\alpha(\nu)$. -/
theorem boundedValSet_eq_irregular_union_iUnion_levelSet
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    boundedValSet p n =
      pointwiseDimIrregularSet p n ν ∪ ⋃ α : ℝ, pointwiseDimLevelSet p n ν α := by
  ext x
  simp only [Set.mem_union, pointwiseDimIrregularSet_def, Set.mem_ofPred_eq, Set.mem_iUnion,
    mem_pointwiseDimLevelSet_iff]
  constructor
  · intro hx
    by_cases h : ∃ α : ℝ, HasPointwiseDim ν x α
    · obtain ⟨α, hα⟩ := h; exact Or.inr ⟨α, hx, hα⟩
    · exact Or.inl ⟨hx, h⟩
  · rintro (⟨hx, -⟩ | ⟨_, hx, -⟩) <;> exact hx

end PointwiseDimDecomposition

end Papers.arxiv_2601_05915

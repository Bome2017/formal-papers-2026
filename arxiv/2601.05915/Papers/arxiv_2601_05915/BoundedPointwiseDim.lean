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

public import Papers.arxiv_2601_05915.MoranCover

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multifractal Auxiliary Measures, Symbolic Ratio Level Sets, and Pointwise Dimension Transfer

One-parameter multifractal Gibbs families $\phi_{q,n} = -\mathcal{T}(q)\log(\psi \circ \pi_n) +
q \log \vartheta$, equilibrium measures $\mu_q$ and $\nu_q$, multifractal slope
$\alpha(q) = -\mathcal{T}'(q)$, symbolic Birkhoff-ratio level sets $\tilde{K}_\alpha$, and exact
pointwise-dimension transfer between the symbolic model and $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus
F)$ under standard Lean axioms:
1. **Multifractal auxiliary family**: `boundedMultifractalPotential`,
   `boundedMultifractalSymMeasure`, `boundedMultifractalMeasure`,
   `boundedMultifractalAmbientMeasure`, `boundedAlpha`, `symbolicRatioLevelSet`, pressure
   normalization `sftTopologicalPressure_boundedNormPotential`, equilibrium coincidence
   `boundedSymEquilibrium_boundedNormPotential`, and slope formula
   `boundedAlpha_eq_neg_integral_div`.
2. **Symbolic-to-$p$-adic pointwise-dimension transfer**:
   `mem_symbolicRatioLevelSet_iff_hasPointwiseDim` and
   `image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet` ($\pi_n(\tilde{K}_\alpha) =
   K_\alpha(\nu_\rho)$).
3. **Auxiliary-measure concentration and Hausdorff dimension**:
   `boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet`
   ($\nu_q(\pi_n(\tilde{K}_{\alpha(q)})) = 1$),
   `hasPointwiseDim_boundedMultifractalAmbientMeasure_of_mem`,
   `isExactDimensional_boundedMultifractalAmbientMeasure`, and
   `dimH_image_symbolicRatioLevelSet`
   ($\dim_{\mathrm{H}}(\pi_n(\tilde{K}_{\alpha(q)})) = \mathcal{T}(q) + q\alpha(q)$).
4. **Boundary and sign/subscript counterexamples on $p = 3, n = 2$**:
   `boundedTemp_three_two_zero_lt_boundedAlpha`,
   `exists_mem_symbolicRatioLevelSet_not_hasPointwiseDim_multifractal`,
   `clampedGeomPotential`, `isPadicHolder_clampedGeomPotential`, and
   `boundedAlpha_clampedGeomPotential_notMem_Icc`.

## Main declarations
- `Papers.arxiv_2601_05915.boundedMultifractalPotential`,
  `Papers.arxiv_2601_05915.boundedMultifractalSymMeasure`,
  `Papers.arxiv_2601_05915.boundedMultifractalMeasure`,
  `Papers.arxiv_2601_05915.boundedMultifractalAmbientMeasure`,
  `Papers.arxiv_2601_05915.boundedAlpha`,
  `Papers.arxiv_2601_05915.symbolicRatioLevelSet`.
- `Papers.arxiv_2601_05915.sftTopologicalPressure_boundedNormPotential`,
  `Papers.arxiv_2601_05915.boundedSymEquilibrium_boundedNormPotential`,
  `Papers.arxiv_2601_05915.boundedAlpha_eq_neg_integral_div`,
  `Papers.arxiv_2601_05915.boundedAlpha_nonneg`.
- `Papers.arxiv_2601_05915.mem_symbolicRatioLevelSet_iff_hasPointwiseDim`,
  `Papers.arxiv_2601_05915.image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet`,
  `Papers.arxiv_2601_05915.boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet`,
  `Papers.arxiv_2601_05915.isExactDimensional_boundedMultifractalAmbientMeasure`,
  `Papers.arxiv_2601_05915.dimH_image_symbolicRatioLevelSet`.
- `Papers.arxiv_2601_05915.exists_mem_symbolicRatioLevelSet_not_hasPointwiseDim_multifractal`,
  `Papers.arxiv_2601_05915.clampedGeomPotential`,
  `Papers.arxiv_2601_05915.isPadicHolder_clampedGeomPotential`,
  `Papers.arxiv_2601_05915.boundedAlpha_clampedGeomPotential_notMem_Icc`.

## Source correspondence
Section 3 (`\label{PrincipalPesinWeiss}`, lines 647--674) and Section 6.2 (`\label{Lemma3}` and
`\label{Proposition 1}`, lines 1066--1203) of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`).

## Formalization Notes
1. In `arXiv:2601.05915`, Section 3, Item 3 of Theorem 3.2 (line 671) states that for a general
   Hölder observable $\rho : p\mathbb{Z}_p \setminus F \to \mathbb{R}$, $\alpha(q) :=
   -\mathcal{T}'(q)$ takes values in $[\log p, n \log p]$. That interval is the range of the
   Lyapunov exponent $\int \log(\psi \circ \pi_n)\,d\mu_q$, whereas $\alpha(q) =
   \left(-\int \log\vartheta\,d\mu_q\right) / \left(\int \log(\psi \circ \pi_n)\,d\mu_q\right)$
   scales with $\rho$: for $p = 3, n = 2$, the $1$-Hölder potential `clampedGeomPotential` satisfies
   `boundedAlpha 3 2 clampedGeomPotential q < Real.log 3` for all $q \in \mathbb{R}$
   (`boundedAlpha_clampedGeomPotential_notMem_Icc`), while general nonnegativity
   `0 ≤ boundedAlpha p n ρ q` holds unconditionally (`boundedAlpha_nonneg`).
2. In `arXiv:2601.05915`, Section 6.2, Item 1 of Proposition 6.3 (line 1137) writes
   $d_{\nu_q}(x) = \alpha(q)$ for $w \in \tilde{K}_{\alpha(q)}$ and $x = \pi_n(w)$, where the
   intended measure is $\nu_\rho$ (whereas $d_{\nu_q}(x) = \mathcal{T}(q) + q\alpha(q)$ by Lemma
   6.2). At $p = 3, n = 2, \rho = 0, q = 0$, $\mathcal{T}(0) < \alpha(0)$ and
   $d_{\nu_0}(\pi_2(w)) \ne \alpha(0)$ for $w \in \tilde{K}_{\alpha(0)}$
   (`exists_mem_symbolicRatioLevelSet_not_hasPointwiseDim_multifractal`), while the repaired
   identity $d_{\nu_\rho}(\pi_n(w)) = \alpha(q)$ holds for all $w \in \tilde{K}_{\alpha(q)}$
   (`mem_symbolicRatioLevelSet_iff_hasPointwiseDim`).
-/

public section

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. One-Parameter Multifractal Gibbs Family and Slope $\alpha(q)$ -/

section MultifractalFamily
variable (p n : ℕ) [hp : Fact p.Prime]

/-- One-parameter symbolic multifractal potential
$\phi_{q,n}(\omega) = -\mathcal{T}(q)\log(\psi \circ \pi_n)(\omega) + q \log\vartheta(\omega)$. -/
noncomputable def boundedMultifractalPotential (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) : ℝ :=
  -boundedTemp p n ρ q * boundedLogPsi p n ω + q * boundedNormPotential p n ρ ω

lemma boundedMultifractalPotential_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedMultifractalPotential p n ρ q =
      fun ω ↦ -boundedTemp p n ρ q * boundedLogPsi p n ω + q * boundedNormPotential p n ρ ω := by
  unfold boundedMultifractalPotential; rfl

@[simp, grind =]
theorem boundedMultifractalPotential_apply (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedMultifractalPotential p n ρ q ω =
      -boundedTemp p n ρ q * boundedLogPsi p n ω + q * boundedNormPotential p n ρ ω := by
  unfold boundedMultifractalPotential; rfl

theorem boundedMultifractalPotential_eq_smul_add (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedMultifractalPotential p n ρ q =
      (-(boundedTemp p n ρ q)) • boundedLogPsi p n + q • boundedNormPotential p n ρ := by
  ext ω; simp [boundedMultifractalPotential_apply]

/-- Symbolic equilibrium state $\mu_q$ of `boundedMultifractalPotential p n ρ q`. -/
noncomputable def boundedMultifractalSymMeasure (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :=
  boundedSymEquilibrium p n (boundedMultifractalPotential p n ρ q)

lemma boundedMultifractalSymMeasure_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedMultifractalSymMeasure p n ρ q =
      boundedSymEquilibrium p n (boundedMultifractalPotential p n ρ q) := by
  unfold boundedMultifractalSymMeasure; rfl

/-- Subsystem pushforward multifractal measure on `↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def boundedMultifractalMeasure (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    Measure ↥(boundedValSet p n \ finiteExpansionSet p) :=
  (boundedMultifractalSymMeasure p n ρ q).map (boundedSymMeasurableEquiv p n)

lemma boundedMultifractalMeasure_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedMultifractalMeasure p n ρ q =
      (boundedMultifractalSymMeasure p n ρ q).map (boundedSymMeasurableEquiv p n) := by
  unfold boundedMultifractalMeasure; rfl

/-- Ambient Borel pushforward $\nu_q = (\pi_n)_* \mu_q$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
noncomputable def boundedMultifractalAmbientMeasure (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    Measure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  (boundedMultifractalMeasure p n ρ q).map Subtype.val

lemma boundedMultifractalAmbientMeasure_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedMultifractalAmbientMeasure p n ρ q =
      (boundedMultifractalMeasure p n ρ q).map Subtype.val := by
  unfold boundedMultifractalAmbientMeasure; rfl

/-- Multifractal local-dimension parameter $\alpha(q) = -\mathcal{T}'(q)$. -/
noncomputable def boundedAlpha (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) : ℝ :=
  -deriv (boundedTemp p n ρ) q

lemma boundedAlpha_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (q : ℝ) :
    boundedAlpha p n ρ q = -deriv (boundedTemp p n ρ) q := by
  unfold boundedAlpha; rfl

/-- Symbolic Birkhoff-ratio level set $\tilde{K}_\alpha$ of paths where
$-S_m \log\vartheta(\omega) / S_m \log(\psi \circ \pi_n)(\omega) \to \alpha$. -/
def symbolicRatioLevelSet (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (α : ℝ) :
    Set (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :=
  {ω | Tendsto (fun m : ℕ ↦
    -birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        (boundedNormPotential p n ρ) m ω /
      birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        (boundedLogPsi p n) m ω) atTop (𝓝 α)}

lemma symbolicRatioLevelSet_def (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) (α : ℝ) :
    symbolicRatioLevelSet p n ρ α =
      {ω | Tendsto (fun m : ℕ ↦
        -birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
            (boundedNormPotential p n ρ) m ω /
          birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
            (boundedLogPsi p n) m ω) atTop (𝓝 α)} := by
  unfold symbolicRatioLevelSet; rfl

@[simp, grind =]
theorem mem_symbolicRatioLevelSet_iff {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} {α : ℝ}
    {ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))} :
    ω ∈ symbolicRatioLevelSet p n ρ α ↔
      Tendsto (fun m : ℕ ↦
        -birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
            (boundedNormPotential p n ρ) m ω /
          birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
            (boundedLogPsi p n) m ω) atTop (𝓝 α) := by
  unfold symbolicRatioLevelSet; rfl

end MultifractalFamily

section MultifractalProperties
variable (p : ℕ) [hp : Fact p.Prime]

theorem isOneSidedHolder_boundedNormPotential {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    IsOneSidedHolder θ (boundedNormPotential p n ρ) := by
  rw [boundedNormPotential_def]
  exact hρ.sub (isOneSidedHolder_const hθ0 _)

theorem isOneSidedHolder_boundedMultifractalPotential {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsOneSidedHolder θ (boundedPullback p n ρ))
    (q : ℝ) :
    IsOneSidedHolder θ (boundedMultifractalPotential p n ρ q) := by
  rw [boundedMultifractalPotential_eq_smul_add]
  exact ((isOneSidedHolder_boundedLogPsi p n hθ0).smul _).add
    ((isOneSidedHolder_boundedNormPotential p hθ0 hρ).smul q)

/-- Pressure normalization $P_n(\log\vartheta) = 0$ and coincidence of the symbolic equilibrium
states of $\log\vartheta$ and $\zeta = \rho \circ \pi_n$. -/
theorem sftTopologicalPressure_boundedNormPotential_and_equilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    sftTopologicalPressure (FullRel (BoundedSymbol p n)) (boundedNormPotential p n ρ) = 0 ∧
      boundedSymEquilibrium p n (boundedNormPotential p n ρ) =
        boundedSymEquilibrium p n (boundedPullback p n ρ) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  set ζ := boundedPullback p n ρ
  set η := boundedNormPotential p n ρ
  set σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  have hη : IsOneSidedHolder θ η := isOneSidedHolder_boundedNormPotential p hθ0 hρ
  obtain ⟨⟨hμζ_prob, hμζ_mp, hμζ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  obtain ⟨⟨hμη_prob, hμη_mp, hμη_fe⟩, hμη_uniq⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hη
  have hfe_sub : ∀ μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))),
      IsProbabilityMeasure μ → measureFreeEnergy σ η μ =
        measureFreeEnergy σ ζ μ - boundedPressure p n ρ := fun μ _ ↦ by
    rw [measureFreeEnergy_def, measureFreeEnergy_def]
    have hint : (∫ ω, η ω ∂μ) = (∫ ω, ζ ω ∂μ) - boundedPressure p n ρ := by
      simp_rw [show ∀ ω, η ω = ζ ω - boundedPressure p n ρ from boundedNormPotential_apply p n ρ]
      rw [integral_sub (hρ.integrable hθ1 μ) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    rw [hint]; ring
  have hfe_μζ : measureFreeEnergy σ η (boundedSymEquilibrium p n ζ) = 0 := by
    rw [hfe_sub _ hμζ_prob, hμζ_fe, boundedPressure_def, sub_self]
  have hP0_ge : 0 ≤ sftTopologicalPressure (FullRel (BoundedSymbol p n)) η := by
    rw [← hfe_μζ]
    exact measureFreeEnergy_oneSided_le_sftTopologicalPressure
      isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hη hμζ_mp
  have hP0_le : sftTopologicalPressure (FullRel (BoundedSymbol p n)) η ≤ 0 := by
    rw [← hμη_fe, hfe_sub _ hμη_prob, boundedPressure_def]
    linarith [measureFreeEnergy_oneSided_le_sftTopologicalPressure
      isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hρ hμη_mp]
  have hP0 : sftTopologicalPressure (FullRel (BoundedSymbol p n)) η = 0 :=
    le_antisymm hP0_le hP0_ge
  exact ⟨hP0, (hμη_uniq (boundedSymEquilibrium p n ζ) hμζ_prob hμζ_mp
    (hfe_μζ.trans hP0.symm)).symm⟩

/-- The normalized symbolic potential `boundedNormPotential p n ρ` has topological pressure
`0` on `OneSidedMarkovSpace (FullRel (BoundedSymbol p n))`. -/
theorem sftTopologicalPressure_boundedNormPotential {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    sftTopologicalPressure (FullRel (BoundedSymbol p n)) (boundedNormPotential p n ρ) = 0 :=
  (sftTopologicalPressure_boundedNormPotential_and_equilibrium p hn hθ0 hθ1 hρ).1

/-- The symbolic equilibrium measure of the normalized potential `boundedNormPotential p n ρ`
coincides with `boundedSymEquilibrium p n (boundedPullback p n ρ)`. -/
theorem boundedSymEquilibrium_boundedNormPotential {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    boundedSymEquilibrium p n (boundedNormPotential p n ρ) =
      boundedSymEquilibrium p n (boundedPullback p n ρ) :=
  (sftTopologicalPressure_boundedNormPotential_and_equilibrium p hn hθ0 hθ1 hρ).2

/-- Bowen--Pesin--Weiss zero-pressure equation $P_n(\phi_{q,n}) = 0$. -/
theorem sftTopologicalPressure_boundedMultifractalPotential {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    sftTopologicalPressure (FullRel (BoundedSymbol p n))
      (boundedMultifractalPotential p n ρ q) = 0 := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [boundedMultifractalPotential_eq_smul_add, boundedTemp_def]
  exact symbolicTemp_spec hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n) q

/-- Normalization $\mathcal{T}(1) = 0$. -/
theorem boundedTemp_one_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    boundedTemp p n ρ 1 = 0 := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [boundedTemp_def]
  exact symbolicTemp_one_eq_zero hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n)
    (sftTopologicalPressure_boundedNormPotential p hn hθ0 hθ1 hρ)

/-- At $q = 1$, the auxiliary measure $\nu_1$ coincides with $\nu_\rho$. -/
theorem boundedMultifractalAmbientMeasure_one {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    boundedMultifractalAmbientMeasure p n ρ 1 = boundedAmbientEquilibrium p n ρ := by
  have hpot : boundedMultifractalPotential p n ρ 1 = boundedNormPotential p n ρ := by
    ext ω
    rw [boundedMultifractalPotential_apply, boundedTemp_one_eq_zero p hn hθ0 hθ1 hρ]
    ring
  rw [boundedMultifractalAmbientMeasure_def, boundedMultifractalMeasure_def,
    boundedMultifractalSymMeasure_def, hpot,
    boundedSymEquilibrium_boundedNormPotential p hn hθ0 hθ1 hρ,
    ← boundedEquilibrium_def, ← boundedAmbientEquilibrium_def]

/-- Exact quotient formula $\alpha(q) = \left(-\int \log\vartheta\,d\mu_q\right) /
\left(\int \log(\psi \circ \pi_n)\,d\mu_q\right)$. -/
theorem boundedAlpha_eq_neg_integral_div {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    boundedAlpha p n ρ q =
      (-∫ ω, boundedNormPotential p n ρ ω ∂boundedMultifractalSymMeasure p n ρ q) /
        (∫ ω, boundedLogPsi p n ω ∂boundedMultifractalSymMeasure p n ρ q) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  have hpot := isOneSidedHolder_boundedMultifractalPotential p hθ0 hρ q
  obtain ⟨⟨hμ_prob, hμ_mp, hμ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hpot
  rw [boundedAlpha_def, show boundedTemp p n ρ = symbolicTemp (boundedLogPsi p n)
    (boundedNormPotential p n ρ) from funext (boundedTemp_def p n ρ),
    boundedMultifractalSymMeasure_def]
  rw [boundedMultifractalPotential_eq_smul_add, boundedTemp_def] at hμ_prob hμ_mp hμ_fe ⊢
  exact neg_deriv_symbolicTemp hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n) q
    hμ_mp hμ_fe

/-- Unconditional nonnegativity $0 \le \alpha(q)$ for every $q \in \mathbb{R}$. -/
theorem boundedAlpha_nonneg {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    0 ≤ boundedAlpha p n ρ q := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [boundedAlpha_def, show boundedTemp p n ρ = symbolicTemp (boundedLogPsi p n)
    (boundedNormPotential p n ρ) from funext (boundedTemp_def p n ρ)]
  exact neg_deriv_symbolicTemp_nonneg hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n)
    (sftTopologicalPressure_boundedNormPotential p hn hθ0 hθ1 hρ) q

/-! ### 2. Symbolic-to-$p$-adic Pointwise-Dimension Transfer -/

/-- Symbolic Birkhoff-ratio convergence at $\omega$ is equivalent to
`HasPointwiseDim (boundedAmbientEquilibrium p n ρ) (boundedSymHomeomorph p n ω).1 α`. -/
theorem mem_symbolicRatioLevelSet_iff_hasPointwiseDim {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ))
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (α : ℝ) :
    ω ∈ symbolicRatioLevelSet p n ρ α ↔
      HasPointwiseDim (boundedAmbientEquilibrium p n ρ) (boundedSymHomeomorph p n ω).1 α := by
  have hη := isOneSidedHolder_boundedNormPotential p hθ0 hρ
  have hP0 := sftTopologicalPressure_boundedNormPotential p hn hθ0 hθ1 hρ
  have hν_eq : boundedAmbientEquilibrium p n ρ =
      ((boundedSymEquilibrium p n (boundedNormPotential p n ρ)).map
        (boundedSymMeasurableEquiv p n)).map Subtype.val := by
    rw [boundedAmbientEquilibrium_def, boundedEquilibrium_def,
      boundedSymEquilibrium_boundedNormPotential p hn hθ0 hθ1 hρ]
  rw [hν_eq, hasPointwiseDim_gibbs_iff p hn hθ0 hθ1 hη ω α, hP0, mem_symbolicRatioLevelSet_iff]
  simp only [mul_zero, zero_sub]

/-- Exact level-set image identity
$\pi_n(\tilde{K}_\alpha) = K_\alpha(\nu_\rho)$ for every $\alpha \in \mathbb{R}$. -/
theorem image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (α : ℝ) :
    (fun ω ↦ (boundedSymHomeomorph p n ω).1) '' symbolicRatioLevelSet p n ρ α =
      pointwiseDimLevelSet p n (boundedAmbientEquilibrium p n ρ) α := by
  ext x
  simp only [Set.mem_image, mem_pointwiseDimLevelSet_iff]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨(boundedSymHomeomorph p n ω).2.1,
      (mem_symbolicRatioLevelSet_iff_hasPointwiseDim p hn hθ0 hθ1 hρ ω α).mp hω⟩
  · rintro ⟨hx_bdd, hdim⟩
    have hx_sdiff : x ∈ boundedValSet p n \ finiteExpansionSet p := by
      by_contra hnot
      rw [boundedAmbientEquilibrium_def] at hdim
      exact not_hasPointwiseDim_map_subtype_of_notMem p (boundedEquilibrium p n ρ) hnot α hdim
    let ω := (boundedSymHomeomorph p n).symm ⟨x, hx_sdiff⟩
    have hx_eq : (boundedSymHomeomorph p n ω).1 = x :=
      congrArg Subtype.val ((boundedSymHomeomorph p n).apply_symm_apply ⟨x, hx_sdiff⟩)
    exact ⟨ω, (mem_symbolicRatioLevelSet_iff_hasPointwiseDim p hn hθ0 hθ1 hρ ω α).mpr
      (hx_eq ▸ hdim), hx_eq⟩

/-! ### 3. Auxiliary-Measure Concentration and Hausdorff Dimension -/

/-- `pointwiseDimLevelSet p n ν α` is Borel-measurable in `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem measurableSet_pointwiseDimLevelSet (n : ℕ)
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    MeasurableSet (pointwiseDimLevelSet p n ν α) := by
  have heq : pointwiseDimLevelSet p n ν α =
      boundedValSet p n ∩ ({x | 0 ≤ α} ∩
        ((lowerPointwiseDim ν ⁻¹' {ENNReal.ofReal α}) ∩
          (upperPointwiseDim ν ⁻¹' {ENNReal.ofReal α}))) := by
    ext x; simp [mem_pointwiseDimLevelSet_iff, hasPointwiseDim_iff]
  rw [heq]
  exact (isClosed_boundedValSet p n).measurableSet.inter ((MeasurableSet.const _).inter
    (((measurable_lowerPointwiseDim ν) (measurableSet_singleton _)).inter
      ((measurable_upperPointwiseDim ν) (measurableSet_singleton _))))

/-- Full $\nu_q$-measure concentration $\nu_q(\pi_n(\tilde{K}_{\alpha(q)})) = 1$. -/
theorem boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    boundedMultifractalAmbientMeasure p n ρ q
      ((fun ω ↦ (boundedSymHomeomorph p n ω).1) ''
        symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q)) = 1 := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  have hpot := isOneSidedHolder_boundedMultifractalPotential p hθ0 hρ q
  obtain ⟨⟨hμ_prob, hμ_mp, hμ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hpot
  set μ_q := boundedSymEquilibrium p n (boundedMultifractalPotential p n ρ q)
  set σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  have herg : Ergodic σ μ_q := ergodic_of_equilibrium_fullRel hθ0 hθ1 hpot hμ_mp hμ_fe
  have hη_int : Integrable (boundedNormPotential p n ρ) μ_q :=
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ).integrable hθ1 μ_q
  have hL_int : Integrable (boundedLogPsi p n) μ_q :=
    (isOneSidedHolder_boundedLogPsi p n hθ0).integrable hθ1 μ_q
  have hlogp : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hden_pos : 0 < ∫ y, boundedLogPsi p n y ∂μ_q :=
    lt_of_lt_of_le hlogp ((by rw [integral_const, probReal_univ, one_smul] :
      Real.log p = ∫ _y, Real.log p ∂μ_q).trans_le
        (integral_mono (integrable_const _) hL_int (log_le_boundedLogPsi p n)))
  have hae : ∀ᵐ ω ∂μ_q, ω ∈ symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q) := by
    filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hη_int,
      herg.ae_tendsto_birkhoffAverage_integral hL_int] with ω ht_η ht_L
    rw [mem_symbolicRatioLevelSet_iff, boundedAlpha_eq_neg_integral_div p hn hθ0 hθ1 hρ q,
      boundedMultifractalSymMeasure_def]
    refine (ht_η.neg.div ht_L hden_pos.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : ((m : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    dsimp only [Pi.div_apply, Pi.neg_apply, birkhoffAverage, smul_eq_mul]
    rw [← neg_mul, neg_mul_comm, mul_div_mul_left _ _ hm0]
  have hK_meas := measurableSet_pointwiseDimLevelSet p n (boundedAmbientEquilibrium p n ρ)
    (boundedAlpha p n ρ q)
  rw [image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet p hn hθ0 hθ1 hρ,
    boundedMultifractalAmbientMeasure_def,
    Measure.map_apply measurable_subtype_coe hK_meas,
    boundedMultifractalMeasure_def,
    Measure.map_apply (boundedSymMeasurableEquiv p n).measurable
      (hK_meas.preimage measurable_subtype_coe),
    boundedMultifractalSymMeasure_def, ← Set.preimage_comp]
  have hpre : ((Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) →
        ↥(IsLocalRing.maximalIdeal ℤ_[p])) ∘ boundedSymMeasurableEquiv p n) ⁻¹'
      pointwiseDimLevelSet p n (boundedAmbientEquilibrium p n ρ) (boundedAlpha p n ρ q) =
      symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q) := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, boundedSymMeasurableEquiv_apply,
      ← boundedSymHomeomorph_apply, mem_pointwiseDimLevelSet_iff,
      mem_symbolicRatioLevelSet_iff_hasPointwiseDim p hn hθ0 hθ1 hρ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(boundedSymHomeomorph p n ω).2.1, h⟩⟩
  rw [hpre]
  have h0 : μ_q (symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q))ᶜ = 0 := ae_iff.mp hae
  exact le_antisymm prob_le_one (by
    have h1 : (1 : ℝ≥0∞) = μ_q Set.univ := measure_univ.symm
    rw [h1, ← Set.union_compl_self (symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q))]
    exact (measure_union_le _ _).trans (by rw [h0, add_zero]))

/-- Deterministic pointwise dimension of $\nu_q$ at every point $\pi_n(\omega)$ with
$\omega \in \tilde{K}_\alpha$: $d_{\nu_q}(\pi_n(\omega)) = \mathcal{T}(q) + q \alpha$. -/
theorem hasPointwiseDim_boundedMultifractalAmbientMeasure_of_mem {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q α : ℝ)
    {ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))}
    (hω : ω ∈ symbolicRatioLevelSet p n ρ α) :
    HasPointwiseDim (boundedMultifractalAmbientMeasure p n ρ q)
      (boundedSymHomeomorph p n ω).1 (boundedTemp p n ρ q + q * α) := by
  have hpot := isOneSidedHolder_boundedMultifractalPotential p hθ0 hρ q
  have hP0 := sftTopologicalPressure_boundedMultifractalPotential p hn hθ0 hθ1 hρ q
  rw [boundedMultifractalAmbientMeasure_def, boundedMultifractalMeasure_def,
    boundedMultifractalSymMeasure_def,
    hasPointwiseDim_gibbs_iff p hn hθ0 hθ1 hpot ω (boundedTemp p n ρ q + q * α), hP0]
  rw [mem_symbolicRatioLevelSet_iff] at hω
  refine (tendsto_const_nhds.add (hω.const_mul q)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  set σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  have hB_pos : 0 < birkhoffSum σ (boundedLogPsi p n) m ω := by
    rw [← wordSumA_boundedPrefixWord_mul_log]
    exact mul_pos (Nat.cast_pos.mpr (hm.trans (le_wordSumA_boundedPrefixWord p n ω m)))
      (Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt))
  have hsum : birkhoffSum σ (boundedMultifractalPotential p n ρ q) m ω =
      -boundedTemp p n ρ q * birkhoffSum σ (boundedLogPsi p n) m ω +
        q * birkhoffSum σ (boundedNormPotential p n ρ) m ω := by
    simp only [birkhoffSum, boundedMultifractalPotential_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [mul_zero, zero_sub, hsum]
  field_simp [hB_pos.ne']
  ring

/-- Nonnegativity $0 \le \mathcal{T}(q) + q \alpha(q)$. -/
theorem boundedTemp_add_mul_boundedAlpha_nonneg {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    0 ≤ boundedTemp p n ρ q + q * boundedAlpha p n ρ q := by
  have hmeas := boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet p hn hθ0 hθ1 hρ q
  have hne : ((fun ω ↦ (boundedSymHomeomorph p n ω).1) ''
      symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hmeas
    exact zero_ne_one hmeas
  obtain ⟨_, ω, hω, rfl⟩ := hne
  exact (hasPointwiseDim_iff.mp
    (hasPointwiseDim_boundedMultifractalAmbientMeasure_of_mem p hn hθ0 hθ1 hρ q _ hω)).1

/-- Exact dimensionality of $\nu_q$ with dimension $\mathcal{T}(q) + q \alpha(q)$. -/
theorem isExactDimensional_boundedMultifractalAmbientMeasure {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    IsExactDimensional (boundedMultifractalAmbientMeasure p n ρ q)
      (boundedTemp p n ρ q + q * boundedAlpha p n ρ q) := by
  have hpot := isOneSidedHolder_boundedMultifractalPotential p hθ0 hρ q
  obtain ⟨⟨hμ_prob, _, _⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hpot
  have hν_prob : IsProbabilityMeasure (boundedMultifractalAmbientMeasure p n ρ q) :=
    ⟨by rw [boundedMultifractalAmbientMeasure_def,
      Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
      boundedMultifractalMeasure_def,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      boundedMultifractalSymMeasure_def, measure_univ]⟩
  set ν_q := boundedMultifractalAmbientMeasure p n ρ q
  rw [isExactDimensional_def]
  refine ⟨boundedTemp_add_mul_boundedAlpha_nonneg p hn hθ0 hθ1 hρ q, ?_⟩
  let E := (fun ω ↦ (boundedSymHomeomorph p n ω).1) ''
    symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q)
  have hE_meas : MeasurableSet E := by
    dsimp only [E]
    rw [image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet p hn hθ0 hθ1 hρ]
    exact measurableSet_pointwiseDimLevelSet p n _ _
  have hE_compl : ν_q Eᶜ = 0 := by
    have hE1 : ν_q E = 1 :=
      boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet p hn hθ0 hθ1 hρ q
    have hu : ν_q E + ν_q Eᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hE_meas.compl, Set.union_compl_self, measure_univ]
    rw [hE1] at hu
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (hu.trans (add_zero 1).symm)
  filter_upwards [ae_iff.mpr hE_compl] with x hxE
  obtain ⟨ω, hω, rfl⟩ := hxE
  exact hasPointwiseDim_boundedMultifractalAmbientMeasure_of_mem p hn hθ0 hθ1 hρ q _ hω

/-- Hausdorff dimension formula
$\dim_{\mathrm{H}}(\pi_n(\tilde{K}_{\alpha(q)})) = \mathcal{T}(q) + q \alpha(q)$. -/
theorem dimH_image_symbolicRatioLevelSet {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    (dimH ((fun ω ↦ (boundedSymHomeomorph p n ω).1) ''
      symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q))).toReal =
      boundedTemp p n ρ q + q * boundedAlpha p n ρ q := by
  have hpot := isOneSidedHolder_boundedMultifractalPotential p hθ0 hρ q
  obtain ⟨⟨hμ_prob, _, _⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hpot
  have hν_prob : IsProbabilityMeasure (boundedMultifractalAmbientMeasure p n ρ q) :=
    ⟨by rw [boundedMultifractalAmbientMeasure_def,
      Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
      boundedMultifractalMeasure_def,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      boundedMultifractalSymMeasure_def, measure_univ]⟩
  set ν_q := boundedMultifractalAmbientMeasure p n ρ q
  set E := (fun ω ↦ (boundedSymHomeomorph p n ω).1) ''
    symbolicRatioLevelSet p n ρ (boundedAlpha p n ρ q)
  set d := boundedTemp p n ρ q + q * boundedAlpha p n ρ q
  have hd0 : 0 ≤ d := boundedTemp_add_mul_boundedAlpha_nonneg p hn hθ0 hθ1 hρ q
  have hE1 : ν_q E = 1 :=
    boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet p hn hθ0 hθ1 hρ q
  have hE_sub : E ⊆ (finiteExpansionSet p)ᶜ := by
    rintro _ ⟨ω, _, rfl⟩; exact (boundedSymHomeomorph p n ω).2.2
  have hpt : ∀ x ∈ E, HasPointwiseDim ν_q x d := by
    rintro _ ⟨ω, hω, rfl⟩
    exact hasPointwiseDim_boundedMultifractalAmbientMeasure_of_mem p hn hθ0 hθ1 hρ q _ hω
  have hdim_eq : dimH E = ENNReal.ofReal d :=
    le_antisymm
      (dimH_le_of_upperPointwiseDim_le p hE_sub ν_q hd0 fun x hx ↦
        (hasPointwiseDim_iff.mp (hpt x hx)).2.2.le)
      (ofReal_le_dimH_of_lowerPointwiseDim p (by rw [hE1]; exact one_ne_zero) fun x hx ↦
        (hasPointwiseDim_iff.mp (hpt x hx)).2.1.ge)
  rw [hdim_eq, ENNReal.toReal_ofReal hd0]

end MultifractalProperties

/-! ### 4. Counterexamples on $p = 3, n = 2$ -/

section CounterexamplesThreeTwo

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- At $p = 3, n = 2, \rho = 0, q = 0$, $\mathcal{T}(0) < 13 / 14 < \alpha(0)$. -/
theorem boundedTemp_three_two_zero_lt_boundedAlpha :
    boundedTemp 3 2 0 0 < 13 / 14 ∧ (13 / 14 : ℝ) < boundedAlpha 3 2 0 0 := by
  have hn : (1 : ℕ) ≤ 2 := by decide
  have : Nonempty (BoundedSymbol 3 2) := nonempty_boundedSymbol 3 hn
  have hpull_zero : boundedPullback 3 2 (0 : ↥((finiteExpansionSet 3)ᶜ) → ℝ) = fun _ ↦ 0 := by
    ext ω; simp
  have h0_hol : IsOneSidedHolder (1 / 2 : ℝ)
      (boundedPullback 3 2 (0 : ↥((finiteExpansionSet 3)ᶜ) → ℝ)) := by
    rw [hpull_zero]; exact isOneSidedHolder_const (by norm_num) 0
  obtain ⟨hs_temp, _, hs_sum, _, _⟩ :=
    bowen_formula_boundedValSet 3 hn (by norm_num) (by norm_num) h0_hol
  set s := (dimH (boundedValSet 3 2 \ finiteExpansionSet 3)).toReal
  set u : ℝ := (3 : ℝ) ^ (-s)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) (-s)
  have h1_pow : (3 : ℝ) ^ (-(1 : ℝ) * s) = u := by dsimp only [u]; ring_nf
  have h2_pow : (3 : ℝ) ^ (-(2 : ℝ) * s) = u ^ 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast ((3 : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hu_sq : u + u ^ 2 = 1 / 2 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)] at hs_sum
    push_cast at hs_sum
    rw [h1_pow, h2_pow] at hs_sum
    linarith
  have hu_gt : (4 / 11 : ℝ) < u := by
    by_contra hle; push Not at hle
    have hsq : u ^ 2 ≤ (4 / 11 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
    linarith
  have hs_lt : s < 13 / 14 := by
    have hpow : (3 : ℝ) ^ (-(13 / 14 : ℝ)) < u := by
      refine lt_of_lt_of_le ?_ hu_gt.le
      have h14 : ((3 : ℝ) ^ (-(13 / 14 : ℝ))) ^ (14 : ℕ) < (4 / 11 : ℝ) ^ (14 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show -(13 / 14 : ℝ) * (14 : ℕ) = ((-13 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num
      by_contra hge; push Not at hge
      exact h14.not_ge (pow_le_pow_left₀ (by positivity) hge 14)
    have hlt_exp : -(13 / 14 : ℝ) < -s := by
      by_contra hge; push Not at hge
      exact hpow.not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) hge)
    linarith
  have hP0_zero : boundedPressure 3 2 0 = Real.log 4 := by
    rw [boundedPressure_def]
    have heq : boundedPullback 3 2 (0 : ↥((finiteExpansionSet 3)ᶜ) → ℝ) =
        fun ω ↦ (fun _ : BoundedSymbol 3 2 ↦ (0 : ℝ)) (ω.1 0) := hpull_zero
    rw [heq, sftTopologicalPressure_coordZero_fullRel (fun _ : BoundedSymbol 3 2 ↦ (0 : ℝ))]
    simp [card_boundedSymbol]
  have hpot_zero : boundedMultifractalPotential 3 2 0 0 =
      fun ω ↦ (fun a : BoundedSymbol 3 2 ↦ -s * (a.1.1 : ℝ) * Real.log 3) (ω.1 0) := by
    ext ω; simp [boundedMultifractalPotential_apply, hs_temp, boundedLogPsi_apply]; ring
  have hpot_hol := isOneSidedHolder_boundedMultifractalPotential 3 (by norm_num : (0 : ℝ) < 1 / 2)
    h0_hol 0
  obtain ⟨⟨hμ0_prob, hμ0_mp, hμ0_fe⟩, _⟩ :=
    boundedSymEquilibrium_spec 3 hn (by norm_num) (by norm_num) hpot_hol
  have hint_η : (-∫ ω, boundedNormPotential 3 2 0 ω ∂boundedMultifractalSymMeasure 3 2 0 0) =
      Real.log 4 := by
    have hconst : boundedNormPotential 3 2 0 = fun _ ↦ -Real.log 4 := by
      ext ω; simp [boundedNormPotential_apply, hP0_zero]
    rw [boundedMultifractalSymMeasure_def, hconst, integral_const, probReal_univ, one_smul, neg_neg]
  have hint_L : (∫ ω, boundedLogPsi 3 2 ω ∂boundedMultifractalSymMeasure 3 2 0 0) =
      2 * (1 - u) * Real.log 3 := by
    let g0 : BoundedSymbol 3 2 → ℝ := fun a ↦ -s * (a.1.1 : ℝ) * Real.log 3
    let f0 : BoundedSymbol 3 2 → ℝ := fun a ↦ (a.1.1 : ℝ) * Real.log 3
    have hf_eq : boundedLogPsi 3 2 = fun ω ↦ f0 (ω.1 0) := by
      ext ω; simp [f0, boundedLogPsi_apply]
    rw [boundedMultifractalSymMeasure_def]
    rw [hpot_zero] at hμ0_prob hμ0_mp hμ0_fe ⊢
    rw [hf_eq, integral_coordZero_of_equilibrium g0 f0 hμ0_mp hμ0_fe]
    let eFin : {k : ℕ // 1 ≤ k ∧ k ≤ 2} ≃ Fin 2 :=
      ⟨fun k ↦ ⟨k.1 - 1, by omega⟩, fun i ↦ ⟨i.1 + 1, by omega, by omega⟩,
        fun k ↦ Subtype.ext (by dsimp only; omega), fun i ↦ Fin.ext (by dsimp only; omega)⟩
    let eProd : BoundedSymbol 3 2 ≃ Fin 2 × Fin 2 := Equiv.prodCongr eFin eFin
    have he_fst (a : BoundedSymbol 3 2) : ((eProd a).1.1 + 1 : ℕ) = a.1.1 := by
      have h1 : (eProd a).1.1 = a.1.1 - 1 := rfl
      have hk := a.1.2.1; omega
    have hden : (∑ b : BoundedSymbol 3 2, Real.exp (g0 b)) = 1 := by
      rw [Fintype.sum_equiv eProd _ (fun x : Fin 2 × Fin 2 ↦
        (3 : ℝ) ^ (-(((x.1.1 + 1 : ℕ) : ℝ)) * s)) fun a ↦ by
          rw [Real.rpow_def_of_pos (by norm_num), he_fst a]; dsimp only [g0]; congr 1; ring]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      push_cast; rw [h1_pow, h2_pow]
      linarith
    have hnum : (∑ a : BoundedSymbol 3 2, f0 a * Real.exp (g0 a)) =
        2 * (1 - u) * Real.log 3 := by
      rw [Fintype.sum_equiv eProd _ (fun x : Fin 2 × Fin 2 ↦
        ((x.1.1 + 1 : ℕ) : ℝ) * Real.log 3 * (3 : ℝ) ^ (-(((x.1.1 + 1 : ℕ) : ℝ)) * s)) fun a ↦ by
          rw [Real.rpow_def_of_pos (by norm_num), he_fst a]; dsimp only [f0, g0]; congr 2; ring]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      push_cast; rw [h1_pow, h2_pow]
      calc 1 * Real.log 3 * u + 1 * Real.log 3 * u +
            (2 * Real.log 3 * u ^ 2 + 2 * Real.log 3 * u ^ 2)
          = (2 * u + 4 * u ^ 2) * Real.log 3 := by ring
        _ = 2 * (1 - u) * Real.log 3 := by rw [show 2 * u + 4 * u ^ 2 = 2 * (1 - u) by linarith]
    rw [hnum, hden, div_one]
  refine ⟨hs_temp ▸ hs_lt, ?_⟩
  rw [boundedAlpha_eq_neg_integral_div 3 hn (by norm_num) (by norm_num) h0_hol 0, hint_η, hint_L]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1mu_pos : 0 < 1 - u := by
    have : u < 1 := by nlinarith
    linarith
  rw [lt_div_iff₀ (by positivity)]
  have hlog_cmp : 13 * Real.log 3 < 11 * Real.log 4 := by
    have hpow_cmp : (3 : ℝ) ^ (13 : ℕ) < (4 : ℝ) ^ (11 : ℕ) := by norm_num
    have hlog_lt := Real.log_lt_log (by positivity) hpow_cmp
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog_lt
  nlinarith

/-- Witness at $p = 3, n = 2, \rho = 0, q = 0$: there exists $\omega \in \tilde{K}_{\alpha(0)}$
whose coded point $\pi_2(\omega)$ has pointwise dimension $\alpha(0)$ for $\nu_0 = \nu_\rho$ but
does NOT have pointwise dimension $\alpha(0)$ for the auxiliary measure $\nu_{q=0}$. -/
theorem exists_mem_symbolicRatioLevelSet_not_hasPointwiseDim_multifractal :
    ∃ ω ∈ symbolicRatioLevelSet 3 2 0 (boundedAlpha 3 2 0 0),
      HasPointwiseDim (boundedAmbientEquilibrium 3 2 0)
        (boundedSymHomeomorph 3 2 ω).1 (boundedAlpha 3 2 0 0) ∧
      ¬ HasPointwiseDim (boundedMultifractalAmbientMeasure 3 2 0 0)
        (boundedSymHomeomorph 3 2 ω).1 (boundedAlpha 3 2 0 0) := by
  have hn : (1 : ℕ) ≤ 2 := by decide
  have h0_hol : IsOneSidedHolder (1 / 2 : ℝ)
      (boundedPullback 3 2 (0 : ↥((finiteExpansionSet 3)ᶜ) → ℝ)) := by
    have hpull_zero : boundedPullback 3 2 (0 : ↥((finiteExpansionSet 3)ᶜ) → ℝ) = fun _ ↦ 0 := by
      ext ω; simp
    rw [hpull_zero]; exact isOneSidedHolder_const (by norm_num) 0
  have hmeas := boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet 3 hn
    (by norm_num) (by norm_num) h0_hol 0
  have hne : ((fun ω ↦ (boundedSymHomeomorph 3 2 ω).1) ''
      symbolicRatioLevelSet 3 2 0 (boundedAlpha 3 2 0 0)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hmeas
    exact zero_ne_one hmeas
  obtain ⟨_, ω, hω, rfl⟩ := hne
  refine ⟨ω, hω, (mem_symbolicRatioLevelSet_iff_hasPointwiseDim 3 hn
    (by norm_num) (by norm_num) h0_hol ω _).mp hω, fun hbad ↦ ?_⟩
  have hgood := hasPointwiseDim_boundedMultifractalAmbientMeasure_of_mem 3 hn
    (by norm_num) (by norm_num) h0_hol 0 _ hω
  rw [zero_mul, add_zero] at hgood
  have heq := hgood.unique hbad
  obtain ⟨hlt1, hlt2⟩ := boundedTemp_three_two_zero_lt_boundedAlpha
  linarith

/-- Clamped geometric observable on `↥((finiteExpansionSet 3)ᶜ)` agreeing with
$-\tilde{s}\log\psi$ on $p\mathbb{Z}_{3,2} \setminus F$. -/
noncomputable def clampedGeomPotential (x : ↥((finiteExpansionSet 3)ᶜ)) : ℝ :=
  -(dimH (boundedValSet 3 2 \ finiteExpansionSet 3)).toReal *
    ((min (digitA x.1) 2 : ℕ) : ℝ) * Real.log 3

lemma clampedGeomPotential_def (x : ↥((finiteExpansionSet 3)ᶜ)) :
    clampedGeomPotential x =
      -(dimH (boundedValSet 3 2 \ finiteExpansionSet 3)).toReal *
        ((min (digitA x.1) 2 : ℕ) : ℝ) * Real.log 3 := by
  unfold clampedGeomPotential; rfl

/-- `clampedGeomPotential` is globally $1$-Hölder on `↥((finiteExpansionSet 3)ᶜ)`. -/
theorem isPadicHolder_clampedGeomPotential :
    IsPadicHolder 3 1 clampedGeomPotential := by
  rw [isPadicHolder_iff]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let s := (dimH (boundedValSet 3 2 \ finiteExpansionSet 3)).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  refine ⟨zero_lt_one, le_rfl, (9 / 2 : ℝ) * (s * Real.log 3 + 1), by positivity, fun x y ↦ ?_⟩
  rw [Real.rpow_one, clampedGeomPotential_def, clampedGeomPotential_def]
  change |(-s * ((min (digitA x.1) 2 : ℕ) : ℝ) * Real.log 3) -
      (-s * ((min (digitA y.1) 2 : ℕ) : ℝ) * Real.log 3)| ≤
    (9 / 2 : ℝ) * (s * Real.log 3 + 1) * dist x y
  by_cases heq : min (digitA x.1) 2 = min (digitA y.1) 2
  · rw [heq, sub_self, abs_zero]
    exact mul_nonneg (by positivity) dist_nonneg
  · have hx_ne : x.1 ≠ 0 := ne_zero_of_mem_compl_finiteExpansionSet x.2
    have hy_ne : y.1 ≠ 0 := ne_zero_of_mem_compl_finiteExpansionSet y.2
    have hx1 : 1 ≤ digitA x.1 := one_le_digitA_of_ne_zero hx_ne
    have hy1 : 1 ≤ digitA y.1 := one_le_digitA_of_ne_zero hy_ne
    have hcases : (digitA x.1 = 1 ∧ 2 ≤ digitA y.1) ∨ (digitA y.1 = 1 ∧ 2 ≤ digitA x.1) := by
      omega
    have hdist_ge : (2 / 9 : ℝ) ≤ dist x y := by
      have hd_eq : dist x y = ‖(x.1 : ℤ_[3]) - (y.1 : ℤ_[3])‖ :=
        dist_eq_norm (x.1 : ℤ_[3]) (y.1 : ℤ_[3])
      rw [hd_eq]
      rcases hcases with ⟨hx_one, hy_two⟩ | ⟨hy_one, hx_two⟩
      · have hnx : ‖(x.1 : ℤ_[3])‖ = 1 / 3 := by
          rw [norm_coe_eq_zpow_neg_digitA hx_ne, hx_one]; norm_num
        have hny : ‖(y.1 : ℤ_[3])‖ ≤ 1 / 9 := by
          rw [norm_coe_eq_zpow_neg_digitA hy_ne]
          exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega :
            -(digitA y.1 : ℤ) ≤ -2)).trans_eq (by norm_num)
        linarith [norm_sub_norm_le (x.1 : ℤ_[3]) (y.1 : ℤ_[3])]
      · have hny : ‖(y.1 : ℤ_[3])‖ = 1 / 3 := by
          rw [norm_coe_eq_zpow_neg_digitA hy_ne, hy_one]; norm_num
        have hnx : ‖(x.1 : ℤ_[3])‖ ≤ 1 / 9 := by
          rw [norm_coe_eq_zpow_neg_digitA hx_ne]
          exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega :
            -(digitA x.1 : ℤ) ≤ -2)).trans_eq (by norm_num)
        rw [norm_sub_rev]
        linarith [norm_sub_norm_le (y.1 : ℤ_[3]) (x.1 : ℤ_[3])]
    have hdiff_le : |((min (digitA x.1) 2 : ℕ) : ℝ) - ((min (digitA y.1) 2 : ℕ) : ℝ)| ≤ 1 := by
      rcases hcases with ⟨hx_one, hy_two⟩ | ⟨hy_one, hx_two⟩
      · rw [hx_one, Nat.min_eq_right hy_two]; norm_num
      · rw [hy_one, Nat.min_eq_right hx_two]; norm_num
    have hlhs : |(-s * ((min (digitA x.1) 2 : ℕ) : ℝ) * Real.log 3) -
        (-s * ((min (digitA y.1) 2 : ℕ) : ℝ) * Real.log 3)| ≤ s * Real.log 3 := by
      have hfac : (-s * ((min (digitA x.1) 2 : ℕ) : ℝ) * Real.log 3) -
          (-s * ((min (digitA y.1) 2 : ℕ) : ℝ) * Real.log 3) =
          -(s * Real.log 3) *
            (((min (digitA x.1) 2 : ℕ) : ℝ) - ((min (digitA y.1) 2 : ℕ) : ℝ)) := by ring
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hs0 hlog3.le)]
      exact (mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hs0 hlog3.le)).trans_eq (mul_one _)
    calc |(-s * ((min (digitA x.1) 2 : ℕ) : ℝ) * Real.log 3) -
          (-s * ((min (digitA y.1) 2 : ℕ) : ℝ) * Real.log 3)|
        ≤ s * Real.log 3 := hlhs
      _ ≤ (s * Real.log 3 + 1) * 1 := by linarith
      _ ≤ (s * Real.log 3 + 1) * ((9 / 2 : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (9 / 2 : ℝ) * (s * Real.log 3 + 1) * dist x y := by ring

/-- For every $q \in \mathbb{R}$, `boundedAlpha 3 2 clampedGeomPotential q` equals
$\dim_{\mathrm{H}}(p\mathbb{Z}_{3,2} \setminus F) < \log 3$, hence lies strictly outside
$[\log 3, 2 \log 3]$. -/
theorem boundedAlpha_clampedGeomPotential_notMem_Icc (q : ℝ) :
    boundedAlpha 3 2 clampedGeomPotential q =
        (dimH (boundedValSet 3 2 \ finiteExpansionSet 3)).toReal ∧
      boundedAlpha 3 2 clampedGeomPotential q < Real.log 3 ∧
      boundedAlpha 3 2 clampedGeomPotential q ∉ Set.Icc (Real.log 3) (2 * Real.log 3) := by
  have hn : (1 : ℕ) ≤ 2 := by decide
  let s := (dimH (boundedValSet 3 2 \ finiteExpansionSet 3)).toReal
  have hpull : boundedPullback 3 2 clampedGeomPotential = (-s) • boundedLogPsi 3 2 := by
    ext ω
    rw [boundedPullback_apply, clampedGeomPotential_def, Pi.smul_apply, smul_eq_mul,
      boundedLogPsi_apply]
    have hdig : digitA (boundedIncl 3 2 (boundedCodingHomeomorph 3 2 ω.1)).1 = (ω.1 0).1.1 := by
      simp
    rw [hdig, Nat.min_eq_left (ω.1 0).1.2.2]; push_cast; dsimp only [s]; ring
  have hρ_hol : IsOneSidedHolder (1 / 2 : ℝ) (boundedPullback 3 2 clampedGeomPotential) :=
    hpull ▸ (isOneSidedHolder_boundedLogPsi 3 2 (by norm_num)).smul (-s)
  obtain ⟨_, hPs0, _, _⟩ := dimH_boundedValSet_sdiff_spec 3 hn
  have hPρ0 : boundedPressure 3 2 clampedGeomPotential = 0 := by
    rw [boundedPressure_def, hpull, ← boundedGeomPressure_eq_sftTopologicalPressure]
    exact hPs0
  have hη_eq : boundedNormPotential 3 2 clampedGeomPotential = (-s) • boundedLogPsi 3 2 := by
    ext ω; rw [boundedNormPotential_apply, congrFun hpull ω, hPρ0, sub_zero]
  have htemp_eq : boundedTemp 3 2 clampedGeomPotential = fun r : ℝ ↦ (1 - r) * s := by
    funext r
    have : Nonempty (BoundedSymbol 3 2) := nonempty_boundedSymbol 3 hn
    rw [boundedTemp_def, symbolicTemp_eq_iff (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (isOneSidedHolder_boundedLogPsi 3 2 (by norm_num))
      (isOneSidedHolder_boundedNormPotential 3 (by norm_num) hρ_hol)
      (exists_pos_le_boundedLogPsi 3 2), hη_eq]
    have hcomb : (-(1 - r) * s) • boundedLogPsi 3 2 + r • ((-s) • boundedLogPsi 3 2) =
        (-s) • boundedLogPsi 3 2 := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [neg_mul_eq_neg_mul, hcomb, ← boundedGeomPressure_eq_sftTopologicalPressure]
    exact hPs0
  have hα_eq : boundedAlpha 3 2 clampedGeomPotential q = s := by
    rw [boundedAlpha_def, htemp_eq]
    have hd : HasDerivAt (fun r : ℝ ↦ (1 - r) * s) (-s) q := by
      simpa using ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).mul_const s
    rw [hd.deriv, neg_neg]
  have hs_le_one : s ≤ 1 := by
    simpa [s] using ENNReal.toReal_mono ENNReal.one_ne_top
      (dimH_le_one (boundedValSet 3 2 \ finiteExpansionSet 3))
  have h1_lt_log3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have hlt : boundedAlpha 3 2 clampedGeomPotential q < Real.log 3 :=
    hα_eq ▸ hs_le_one.trans_lt h1_lt_log3
  exact ⟨hα_eq, hlt, fun hmem ↦ hlt.not_ge hmem.1⟩

end CounterexamplesThreeTwo

end Papers.arxiv_2601_05915

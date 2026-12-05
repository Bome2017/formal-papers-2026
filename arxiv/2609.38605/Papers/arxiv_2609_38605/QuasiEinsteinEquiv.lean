module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Bellorin, "Quasi-Einstein metrics
   from Horava gravity", arXiv:2609.38605 (v1), https://arxiv.org/abs/2609.38605. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38605.StaticEquations
public import Papers.arxiv_2609_38605.ChangeOfVariable

/-!
# Equivalence Between 3D Static-Orthogonal Hořava Solutions and Quasi-Einstein Metrics

This module establishes the main forward, converse, and equivalence theorems of Section 2 of
Jorge Bellorín's preprint *"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`):

1. **Parameter identities**: algebraic relations for the synthetic Bakry–Émery dimension
   $m = (1 - \alpha/\beta)^{-1}$ and the effective cosmological parameter
   $\gamma = 2\beta\Lambda / (2\beta - \alpha)$, including the $\Lambda = 0$ vanishing case, the
   $\alpha = \beta$ boundary $\gamma = 2\Lambda$, and the converse couplings
   $\alpha = \beta(1 - m^{-1})$ and $\Lambda = (m + 1)k / 2$.
2. **Forward theorems**: every three-dimensional static-orthogonal vacuum Hořava solution with
   $\beta \ne 0$, $\alpha \ne \beta$, and $2\beta - \alpha \ne 0$ satisfies the algebraic
   $m$-Bakry–Émery equation and logarithmic potential equation for $f = -\log N$
   (`horava_to_bakryEmeryRicciDim_algebraic`). Under the sharp positivity hypothesis
   $\alpha / \beta < 1$ (equivalently $0 < m$), it defines a quasi-Einstein metric solving the
   logarithmic potential equation (`horava_to_quasiEinstein`), with $\mathrm{Ric}_f^m = 0$ when
   $\Lambda = 0$ (`horava_to_quasiEinstein_of_vanishing_cosmological`). At the $\alpha = \beta$
   ($m \to \infty$) boundary, static-orthogonal solutions yield steady gradient Ricci solitons
   `IsGradientRicciSoliton I f 0` (`horava_to_isGradientRicciSoliton_of_eq`).
3. **Converse theorems**: conversely, any three-dimensional quasi-Einstein metric `(M, g, f)`
   satisfying `PotentialLaplaceEq I (horavaGamma α β Λ) f` yields a static-orthogonal Hořava
   solution with lapse $N = e^{-f}$ (`quasiEinstein_to_horava`), and for any nonzero $\beta$ and
   any quasi-Einstein metric solving `PotentialLaplaceEq I (m * k) f`, explicit Hořava couplings
   $\alpha = \beta(1 - m^{-1})$ and $\Lambda = (m + 1)k / 2$ exist
   (`quasiEinstein_exists_horava_params`).
   At $m = \infty$, steady gradient Ricci solitons solving `PotentialLaplaceEq I (2 * Λ) f` yield
   $\alpha = \beta$ static-orthogonal Hořava solutions (`isGradientRicciSoliton_to_horava`).
4. **Sharp equivalence and time-dependent extensions**: full bi-implications for positive smooth
   lapses (`staticOrthogonal_iff_quasiEinstein_and_potentialEq`) and nowhere-vanishing lapses
   (`staticOrthogonal_iff_quasiEinstein_and_potentialEq_of_ne_zero`,
   `staticOrthogonal_iff_isGradientRicciSoliton_of_eq`), together with liftings to full
   time-dependent static-orthogonal ADM configurations (`timeDependentHorava_to_quasiEinstein`,
   `quasiEinstein_to_timeDependentHorava`, `timeDependentHorava_to_isGradientRicciSoliton_of_eq`,
   `timeDependentHorava_iff_quasiEinstein_and_potentialEq`).

All results in this module use only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38605».horavaGamma_zero_right`,
  `Papers.«arxiv-2609.38605».horavaGamma_eq_two_mul_of_eq`,
  `Papers.«arxiv-2609.38605».horavaGamma_div_horavaDimParam`: algebraic parameter identities.
- `Papers.«arxiv-2609.38605».horava_to_bakryEmeryRicciDim_algebraic`,
  `Papers.«arxiv-2609.38605».horava_to_quasiEinstein`,
  `Papers.«arxiv-2609.38605».horava_to_quasiEinstein_of_vanishing_cosmological`: forward
  quasi-Einstein theorems.
- `Papers.«arxiv-2609.38605».horava_to_isGradientRicciSoliton_of_eq`,
  `Papers.«arxiv-2609.38605».horava_to_isGradientRicciSoliton_of_eq_of_vanishing_cosmological`,
  `Papers.«arxiv-2609.38605».horava_to_reducedHamiltonianEq_neg_log`: steady soliton boundary and
  Hamiltonian identity.
- `Papers.«arxiv-2609.38605».quasiEinstein_to_horava`,
  `Papers.«arxiv-2609.38605».quasiEinstein_to_horava_of_zero_const`,
  `Papers.«arxiv-2609.38605».quasiEinstein_exists_horava_params`,
  `Papers.«arxiv-2609.38605».isGradientRicciSoliton_to_horava`,
  `Papers.«arxiv-2609.38605».quasiEinstein_reducedHamiltonianEq_of_potentialLaplaceEq`: converse
  theorems and parameter identification.
- `Papers.«arxiv-2609.38605».staticOrthogonal_iff_quasiEinstein_and_potentialEq_of_ne_zero`,
  `Papers.«arxiv-2609.38605».staticOrthogonal_iff_quasiEinstein_and_potentialEq`,
  `Papers.«arxiv-2609.38605».staticOrthogonal_iff_isGradientRicciSoliton_of_eq`: sharp equivalences.
- `Papers.«arxiv-2609.38605».timeDependentHorava_to_quasiEinstein`,
  `Papers.«arxiv-2609.38605».quasiEinstein_to_timeDependentHorava`,
  `Papers.«arxiv-2609.38605».timeDependentHorava_to_isGradientRicciSoliton_of_eq`,
  `Papers.«arxiv-2609.38605».timeDependentHorava_iff_quasiEinstein_and_potentialEq`: full
  time-dependent static-orthogonal extensions.

## Source correspondence

- `\label{quasiEinstein}`, `\label{m}` (`quasiEinstein.tex:201-212`, Eqs. (2.14)–(2.15)):
  `horava_to_bakryEmeryRicciDim_algebraic`, `horava_to_quasiEinstein`,
  `timeDependentHorava_to_quasiEinstein`, `horavaGamma_div_horavaDimParam`
- Vanishing $\Lambda = 0$ remark (`quasiEinstein.tex:212-213`):
  `horavaGamma_zero_right`, `horava_to_quasiEinstein_of_vanishing_cosmological`,
  `quasiEinstein_to_horava_of_zero_const`
- $m \to \infty$ ($\alpha = \beta$) steady gradient Ricci soliton limit
  (`quasiEinstein.tex:98, 209`):
  `horavaGamma_eq_two_mul_of_eq`, `horava_to_isGradientRicciSoliton_of_eq`,
  `horava_to_isGradientRicciSoliton_of_eq_of_vanishing_cosmological`,
  `isGradientRicciSoliton_to_horava`, `staticOrthogonal_iff_isGradientRicciSoliton_of_eq`,
  `timeDependentHorava_to_isGradientRicciSoliton_of_eq`
- `\label{eqf}` and converse (`quasiEinstein.tex:214-219`, Eq. (2.16)):
  `quasiEinstein_to_horava`, `quasiEinstein_to_timeDependentHorava`,
  `quasiEinstein_exists_horava_params`,
  `staticOrthogonal_iff_quasiEinstein_and_potentialEq`,
  `staticOrthogonal_iff_quasiEinstein_and_potentialEq_of_ne_zero`,
  `timeDependentHorava_iff_quasiEinstein_and_potentialEq`
- `\label{hamiltonianfin}` (`quasiEinstein.tex:189-191`, Eq. (2.12)):
  `horava_to_reducedHamiltonianEq_neg_log`,
  `quasiEinstein_reducedHamiltonianEq_of_potentialLaplaceEq`

## Formalization notes

Section 1 (Eq. (1.3), `quasiEinstein.tex:90`) restricts the Bakry–Émery dimension parameter in
quasi-Einstein metrics to $0 < m \le \infty$, whereas Section 2 (`quasiEinstein.tex:201-212`)
states that every static-orthogonal Hořava solution is a quasi-Einstein metric without stating the
sharp condition $\alpha / \beta < 1$ (equivalently $m = (1 - \alpha/\beta)^{-1} > 0$), nor
separating the $\alpha = \beta$ ($m = \infty$) steady gradient Ricci soliton boundary. Here
`horava_to_bakryEmeryRicciDim_algebraic` isolates the unrestricted algebraic identity for
$\alpha \ne \beta$, `horava_to_quasiEinstein` and
`staticOrthogonal_iff_quasiEinstein_and_potentialEq` incorporate the sharp $\alpha / \beta < 1$
repair, and `horava_to_isGradientRicciSoliton_of_eq` / `isGradientRicciSoliton_to_horava`
formalize the $\alpha = \beta$ boundary case separately.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38605

open Bundle CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

/-! ### 1. Algebraic Parameter Identifications -/

section ParameterIdentities

/-- When the cosmological constant vanishes, the effective parameter `horavaGamma α β 0` is zero.
-/
@[simp]
theorem horavaGamma_zero_right (α β : ℝ) : horavaGamma α β 0 = 0 := by
  simp [horavaGamma_def]

/-- At the boundary `α = β` with `β ≠ 0`, the effective cosmological parameter reduces to `2 * Λ`.
-/
theorem horavaGamma_eq_two_mul_of_eq {α β : ℝ} (hβ : β ≠ 0) (hαβ : α = β) (Λ : ℝ) :
    horavaGamma α β Λ = 2 * Λ := by
  rw [horavaGamma_def, hαβ]
  have h2b : 2 * β - β = β := by ring
  rw [h2b]
  field_simp [hβ]

/-- Explicit expression for the proportionality constant `horavaGamma α β Λ / horavaDimParam α β`
in terms of `α`, `β`, and `Λ` whenever `β ≠ 0` and `2 * β - α ≠ 0`. -/
theorem horavaGamma_div_horavaDimParam {α β Λ : ℝ} (hβ : β ≠ 0) (h2βα : 2 * β - α ≠ 0) :
    horavaGamma α β Λ / horavaDimParam α β = 2 * (β - α) * Λ / (2 * β - α) := by
  rw [horavaGamma_def, div_eq_mul_inv, inv_horavaDimParam]
  field_simp [hβ, h2βα]

private theorem ne_of_div_lt_one {α β : ℝ} (hβ : β ≠ 0) (hαβ : α / β < 1) : α ≠ β := by
  intro heq
  rw [heq, div_self hβ] at hαβ
  exact lt_irrefl 1 hαβ

private theorem ne_of_horavaDimParam_pos {α β : ℝ} (hβ : β ≠ 0)
    (hm : 0 < horavaDimParam α β) : α ≠ β := by
  intro heq
  have hz : horavaDimParam α β = 0 := by
    rw [horavaDimParam_def, heq, div_self hβ, sub_self, inv_zero]
  exact hm.ne' hz

private theorem converse_params_div_lt_one {β m : ℝ} (hm : 0 < m) (hβ : β ≠ 0) :
    (β * (1 - m⁻¹)) / β < 1 := by
  have hdiv : (β * (1 - m⁻¹)) / β = 1 - m⁻¹ := by
    field_simp [hβ]
  rw [hdiv]
  linarith [inv_pos.mpr hm]

private theorem converse_params_horavaDimParam {β m : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0) :
    horavaDimParam (β * (1 - m⁻¹)) β = m := by
  rw [horavaDimParam_def]
  field_simp [hβ, hm]
  ring

private theorem converse_params_horavaGamma {β m k : ℝ} (hm : 0 < m) (hβ : β ≠ 0) :
    horavaGamma (β * (1 - m⁻¹)) β ((m + 1) * k / 2) = m * k := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm1_ne : 1 + m ≠ 0 := by linarith
  rw [horavaGamma_def]
  have hden : 2 * β - β * (1 - m⁻¹) = β * (1 + m) / m := by
    field_simp [hm_ne]
    ring
  rw [hden, show m + 1 = 1 + m by ring]
  field_simp [hβ, hm_ne, hm1_ne]

end ParameterIdentities

/-! ### 2. Forward Theorems: Static-Orthogonal Hořava Solutions to Quasi-Einstein Metrics -/

section ForwardTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- General algebraic Bakry–Émery identity for three-dimensional static-orthogonal Hořava
solutions: assuming `β ≠ 0`, `α ≠ β`, and `2 * β - α ≠ 0`, the logarithmic potential
`f = fun y ↦ -Real.log (N y)` is smooth and satisfies both the `horavaDimParam α β`-Bakry–Émery
metric equation with proportionality `(horavaGamma α β Λ) / horavaDimParam α β` and the
logarithmic potential Laplace equation with parameter `horavaGamma α β Λ`. -/
theorem horava_to_bakryEmeryRicciDim_algebraic {α β Λ : ℝ} {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α ≠ β) (h2βα : 2 * β - α ≠ 0)
    (hsol : IsStaticOrthogonalHoravaSolution I α β Λ N) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ -Real.log (N y)) ∧
      (∀ (x : M) (u v : TangentSpace I x),
        bakryEmeryRicciDim I (fun y ↦ -Real.log (N y)) (horavaDimParam α β) x u v =
          (horavaGamma α β Λ / horavaDimParam α β) * inner ℝ u v) ∧
      ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) (fun y ↦ -Real.log (N y)) x := by
  have hred :=
    (staticOrthogonal_iff_reduced I α β Λ hdim h2βα hsol.contMDiff hsol.lapse_ne_zero).mp hsol
  have hN2 : ContMDiff I 𝓘(ℝ) 2 N := hsol.contMDiff.of_le (by simp)
  refine ⟨contMDiff_neg_log I hsol.contMDiff hsol.lapse_ne_zero, ?_, ?_⟩
  · intro x u v
    exact (reducedMetricEq_neg_log_iff_bakryEmeryRicciDim I (hN2 x)
      (hsol.lapse_ne_zero x) hβ hαβ u v).mp (hred.2 x u v)
  · intro x
    exact (lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log I hN2
      hsol.lapse_ne_zero x).mp (hred.1 x)

/-- Repaired forward theorem: every three-dimensional static-orthogonal vacuum Hořava solution
with `β ≠ 0` and `α / β < 1` induces a quasi-Einstein structure `(M, g, -Real.log ∘ N)` with
Bakry–Émery dimension `horavaDimParam α β` and constant `horavaGamma α β Λ / horavaDimParam α β`,
together with the logarithmic potential Laplace equation. -/
theorem horava_to_quasiEinstein {α β Λ : ℝ} {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α / β < 1)
    (hsol : IsStaticOrthogonalHoravaSolution I α β Λ N) :
    IsQuasiEinstein I (fun y ↦ -Real.log (N y)) (horavaDimParam α β)
        (horavaGamma α β Λ / horavaDimParam α β) ∧
      ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) (fun y ↦ -Real.log (N y)) x := by
  have hpos := horavaDimParam_pos_of_div_lt_one hβ hαβ
  have hne : α ≠ β := ne_of_div_lt_one hβ hαβ
  obtain ⟨hf_diff, hric, hpot⟩ :=
    horava_to_bakryEmeryRicciDim_algebraic I hdim hβ hne hpos.2 hsol
  exact ⟨⟨hpos.1, hf_diff, hric⟩, hpot⟩

/-- Vanishing cosmological constant specialization: when `Λ = 0`, any three-dimensional
static-orthogonal Hořava solution with `β ≠ 0` and `α / β < 1` is quasi-Einstein with vanishing
`m`-Bakry–Émery Ricci tensor. -/
theorem horava_to_quasiEinstein_of_vanishing_cosmological {α β : ℝ} {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α / β < 1)
    (hsol : IsStaticOrthogonalHoravaSolution I α β 0 N) :
    IsQuasiEinstein I (fun y ↦ -Real.log (N y)) (horavaDimParam α β) 0 := by
  have h := (horava_to_quasiEinstein I hdim hβ hαβ hsol).1
  simpa [horavaGamma_zero_right] using h

/-- Boundary limit `α = β` (`m → ∞`): every three-dimensional static-orthogonal Hořava solution
with `α = β ≠ 0` defines a steady gradient Ricci soliton with potential `fun y ↦ -Real.log (N y)`
solving `PotentialLaplaceEq I (2 * Λ)`. -/
theorem horava_to_isGradientRicciSoliton_of_eq {α β Λ : ℝ} {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α = β)
    (hsol : IsStaticOrthogonalHoravaSolution I α β Λ N) :
    TauCeti.Manifold.IsGradientRicciSoliton I (fun y ↦ -Real.log (N y)) 0 ∧
      ∀ x : M, PotentialLaplaceEq I (2 * Λ) (fun y ↦ -Real.log (N y)) x := by
  have h2βα : 2 * β - α ≠ 0 := by rw [hαβ, show 2 * β - β = β by ring]; exact hβ
  have hred :=
    (staticOrthogonal_iff_reduced I α β Λ hdim h2βα hsol.contMDiff hsol.lapse_ne_zero).mp hsol
  have hN2 : ContMDiff I 𝓘(ℝ) 2 N := hsol.contMDiff.of_le (by simp)
  have hgam : horavaGamma α β Λ = 2 * Λ := horavaGamma_eq_two_mul_of_eq hβ hαβ Λ
  refine ⟨⟨contMDiff_neg_log I hsol.contMDiff hsol.lapse_ne_zero, ?_⟩, ?_⟩
  · intro x u v
    have hric := (reducedMetricEq_neg_log_iff_bakryEmeryRicci_of_eq I (hN2 x)
      (hsol.lapse_ne_zero x) hαβ hβ u v).mp (hred.2 x u v)
    simpa only [zero_mul] using hric
  · intro x
    have hpot := (lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log I hN2
      hsol.lapse_ne_zero x).mp (hred.1 x)
    rwa [hgam] at hpot

/-- Vanishing cosmological constant specialization at the `α = β` boundary: any three-dimensional
static-orthogonal Hořava solution with `α = β ≠ 0` and `Λ = 0` is a steady gradient Ricci soliton
whose logarithmic potential satisfies `PotentialLaplaceEq I 0`. -/
theorem horava_to_isGradientRicciSoliton_of_eq_of_vanishing_cosmological {α β : ℝ} {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α = β)
    (hsol : IsStaticOrthogonalHoravaSolution I α β 0 N) :
    TauCeti.Manifold.IsGradientRicciSoliton I (fun y ↦ -Real.log (N y)) 0 ∧
      ∀ x : M, PotentialLaplaceEq I 0 (fun y ↦ -Real.log (N y)) x := by
  simpa using horava_to_isGradientRicciSoliton_of_eq I hdim hβ hαβ hsol

/-- Every three-dimensional static-orthogonal Hořava solution with `2 * β - α ≠ 0` satisfies the
transformed reduced Hamiltonian relation in terms of the logarithmic potential
`f = fun y ↦ -Real.log (N y)`. -/
theorem horava_to_reducedHamiltonianEq_neg_log {α β Λ : ℝ} {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (h2βα : 2 * β - α ≠ 0)
    (hsol : IsStaticOrthogonalHoravaSolution I α β Λ N) (x : M) :
    β * (leviCivitaConnection I M).scalarCurvature x +
        α * ‖mgradient I (fun y ↦ -Real.log (N y)) x‖ ^ 2 =
      -(3 * α - 2 * β) * horavaGamma α β Λ := by
  have hRedHam := reducedHamiltonianEq_of_static_eqs I hdim h2βα (hsol.lapse_ne_zero x)
    (hsol.metric_eom x) (hsol.hamiltonian_constraint x)
  have hNd : MDifferentiableAt I 𝓘(ℝ) N x := hsol.contMDiff.mdifferentiable (by simp) x
  exact (reducedHamiltonianEq_neg_log_iff I hNd).mp hRedHam

end ForwardTheorems

/-! ### 3. Converse Theorems: Quasi-Einstein Metrics and Steady Solitons to Hořava Solutions -/

section ConverseTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Converse theorem: any three-dimensional quasi-Einstein metric `(M, g, f)` with constants
`m = horavaDimParam α β` and `k = horavaGamma α β Λ / m` whose potential satisfies
`PotentialLaplaceEq I (horavaGamma α β Λ) f` everywhere defines a static-orthogonal Hořava
solution with lapse `fun y ↦ Real.exp (-f y)`. -/
theorem quasiEinstein_to_horava {α β Λ m k : ℝ} {f : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (h2βα : 2 * β - α ≠ 0)
    (hm : m = horavaDimParam α β) (hk : k = horavaGamma α β Λ / m)
    (hqe : IsQuasiEinstein I f m k)
    (hf : ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) f x) :
    IsStaticOrthogonalHoravaSolution I α β Λ (fun y ↦ Real.exp (-f y)) := by
  have hm_pos : 0 < horavaDimParam α β := hm ▸ hqe.m_pos
  have hαβ : α ≠ β := ne_of_horavaDimParam_pos hβ hm_pos
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hqe.contMDiff.of_le (by simp)
  have hN_diff : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (-f y)) :=
    contMDiff_exp_neg I hqe.contMDiff
  have hN_nz : ∀ x, Real.exp (-f x) ≠ 0 := fun x ↦ (Real.exp_pos (-f x)).ne'
  refine (staticOrthogonal_iff_reduced I α β Λ hdim h2βα hN_diff hN_nz).mpr ⟨?_, ?_⟩
  · intro x
    exact (lapseHelmholtzEq_exp_neg_iff I hf2 x).mpr (hf x)
  · intro x u v
    refine (reducedMetricEq_exp_neg_iff_bakryEmeryRicciDim I (hf2 x) hβ hαβ u v).mpr ?_
    have hric := hqe.bakryEmeryRicciDim_eq x u v
    rwa [hm, hk, hm] at hric

/-- Vanishing-constant specialization of `quasiEinstein_to_horava`: a quasi-Einstein metric with
`k = 0` solving `PotentialLaplaceEq I 0 f` yields a `Λ = 0` static-orthogonal Hořava solution. -/
theorem quasiEinstein_to_horava_of_zero_const {α β m : ℝ} {f : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (h2βα : 2 * β - α ≠ 0)
    (hm : m = horavaDimParam α β) (hqe : IsQuasiEinstein I f m 0)
    (hf : ∀ x : M, PotentialLaplaceEq I 0 f x) :
    IsStaticOrthogonalHoravaSolution I α β 0 (fun y ↦ Real.exp (-f y)) := by
  have hk : (0 : ℝ) = horavaGamma α β 0 / m := by simp
  have hf' : ∀ x : M, PotentialLaplaceEq I (horavaGamma α β 0) f x := by simpa using hf
  exact quasiEinstein_to_horava I hdim hβ h2βα hm hk hqe hf'

/-- Converse parameter identification: given any three-dimensional quasi-Einstein metric
`IsQuasiEinstein I f m k` solving `PotentialLaplaceEq I (m * k) f` and any nonzero coupling `β`,
taking `α = β * (1 - m⁻¹)` and `Λ = (m + 1) * k / 2` satisfies `α / β < 1`, `2 * β - α ≠ 0`,
`horavaDimParam α β = m`, `horavaGamma α β Λ = m * k`,
`horavaGamma α β Λ / horavaDimParam α β = k`, and yields a static-orthogonal Hořava solution
with lapse `fun y ↦ Real.exp (-f y)`. -/
theorem quasiEinstein_exists_horava_params {β m k : ℝ} {f : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hqe : IsQuasiEinstein I f m k)
    (hf : ∀ x : M, PotentialLaplaceEq I (m * k) f x) (hβ : β ≠ 0) :
    ∃ α Λ : ℝ, α / β < 1 ∧ 2 * β - α ≠ 0 ∧ horavaDimParam α β = m ∧
      horavaGamma α β Λ = m * k ∧ horavaGamma α β Λ / horavaDimParam α β = k ∧
      IsStaticOrthogonalHoravaSolution I α β Λ (fun y ↦ Real.exp (-f y)) := by
  let α : ℝ := β * (1 - m⁻¹)
  let Λ : ℝ := (m + 1) * k / 2
  have hm_pos : 0 < m := hqe.m_pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hdiv : α / β < 1 := converse_params_div_lt_one hm_pos hβ
  have h2βα : 2 * β - α ≠ 0 := (horavaDimParam_pos_of_div_lt_one hβ hdiv).2
  have hm_eq : horavaDimParam α β = m := converse_params_horavaDimParam hm_ne hβ
  have hgam_eq : horavaGamma α β Λ = m * k := converse_params_horavaGamma hm_pos hβ
  have hk_eq : horavaGamma α β Λ / horavaDimParam α β = k := by
    rw [hgam_eq, hm_eq]
    exact mul_div_cancel_left₀ k hm_ne
  have hf' : ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) f x := by
    intro x
    rw [hgam_eq]
    exact hf x
  have hsol : IsStaticOrthogonalHoravaSolution I α β Λ (fun y ↦ Real.exp (-f y)) :=
    quasiEinstein_to_horava I hdim hβ h2βα hm_eq.symm
      (by rw [hgam_eq, mul_div_cancel_left₀ k hm_ne]) hqe hf'
  exact ⟨α, Λ, hdiv, h2βα, hm_eq, hgam_eq, hk_eq, hsol⟩

/-- Converse at the `m = ∞` boundary: any three-dimensional steady gradient Ricci soliton
`IsGradientRicciSoliton I f 0` whose potential satisfies `PotentialLaplaceEq I (2 * Λ) f` defines
a static-orthogonal Hořava solution with `α = β` and lapse `fun y ↦ Real.exp (-f y)`. -/
theorem isGradientRicciSoliton_to_horava {β Λ : ℝ} {f : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0)
    (hsol : TauCeti.Manifold.IsGradientRicciSoliton I f 0)
    (hf : ∀ x : M, PotentialLaplaceEq I (2 * Λ) f x) :
    IsStaticOrthogonalHoravaSolution I β β Λ (fun y ↦ Real.exp (-f y)) := by
  have h2βα : 2 * β - β ≠ 0 := by rw [show 2 * β - β = β by ring]; exact hβ
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hsol.contMDiff.of_le (by simp)
  have hN_diff : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (-f y)) :=
    contMDiff_exp_neg I hsol.contMDiff
  have hN_nz : ∀ x, Real.exp (-f x) ≠ 0 := fun x ↦ (Real.exp_pos (-f x)).ne'
  have hgam : horavaGamma β β Λ = 2 * Λ := horavaGamma_eq_two_mul_of_eq hβ rfl Λ
  refine (staticOrthogonal_iff_reduced I β β Λ hdim h2βα hN_diff hN_nz).mpr ⟨?_, ?_⟩
  · intro x
    rw [hgam]
    exact (lapseHelmholtzEq_exp_neg_iff I hf2 x).mpr (hf x)
  · intro x u v
    refine (reducedMetricEq_exp_neg_iff_bakryEmeryRicci_of_eq I (hf2 x) rfl hβ u v).mpr ?_
    simpa only [zero_mul] using hsol.bakryEmeryRicci_eq x u v

/-- Any three-dimensional quasi-Einstein metric `(M, g, f)` coupled to `PotentialLaplaceEq` under
the Hořava parameter correspondence satisfies the transformed reduced Hamiltonian identity. -/
theorem quasiEinstein_reducedHamiltonianEq_of_potentialLaplaceEq {α β Λ m k : ℝ} {f : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (h2βα : 2 * β - α ≠ 0)
    (hm : m = horavaDimParam α β) (hk : k = horavaGamma α β Λ / m)
    (hqe : IsQuasiEinstein I f m k)
    (hf : ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) f x) (x : M) :
    β * (leviCivitaConnection I M).scalarCurvature x + α * ‖mgradient I f x‖ ^ 2 =
      -(3 * α - 2 * β) * horavaGamma α β Λ := by
  have hsol := quasiEinstein_to_horava I hdim hβ h2βα hm hk hqe hf
  have hRedHam := reducedHamiltonianEq_of_static_eqs I (N := fun y ↦ Real.exp (-f y)) (x := x)
    hdim h2βα (hsol.lapse_ne_zero x) (hsol.metric_eom x) (hsol.hamiltonian_constraint x)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hqe.contMDiff.mdifferentiable (by simp) x
  exact (reducedHamiltonianEq_exp_neg_iff I hfd).mp hRedHam

end ConverseTheorems

/-! ### 4. Sharp Equivalence Theorems -/

section EquivalenceTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Sharp equivalence for any smooth nowhere-vanishing lapse `N`: in three spatial dimensions with
`β ≠ 0` and `α / β < 1`, `N` defines a static-orthogonal Hořava solution if and only if
`fun y ↦ -Real.log (N y)` defines a quasi-Einstein structure with parameters `horavaDimParam α β`
and `horavaGamma α β Λ / horavaDimParam α β` solving `PotentialLaplaceEq I (horavaGamma α β Λ)`.
-/
theorem staticOrthogonal_iff_quasiEinstein_and_potentialEq_of_ne_zero (α β Λ : ℝ) {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α / β < 1)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ N) (hN_nz : ∀ x : M, N x ≠ 0) :
    IsStaticOrthogonalHoravaSolution I α β Λ N ↔
      IsQuasiEinstein I (fun y ↦ -Real.log (N y)) (horavaDimParam α β)
          (horavaGamma α β Λ / horavaDimParam α β) ∧
        ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) (fun y ↦ -Real.log (N y)) x := by
  constructor
  · intro hsol
    exact horava_to_quasiEinstein I hdim hβ hαβ hsol
  · rintro ⟨hqe, hf⟩
    have hpos := horavaDimParam_pos_of_div_lt_one hβ hαβ
    have hne : α ≠ β := ne_of_div_lt_one hβ hαβ
    have hN2 : ContMDiff I 𝓘(ℝ) 2 N := hN_diff.of_le (by simp)
    refine (staticOrthogonal_iff_reduced I α β Λ hdim hpos.2 hN_diff hN_nz).mpr ⟨?_, ?_⟩
    · intro x
      exact (lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log I hN2 hN_nz x).mpr (hf x)
    · intro x u v
      exact (reducedMetricEq_neg_log_iff_bakryEmeryRicciDim I (hN2 x) (hN_nz x)
        hβ hne u v).mpr (hqe.bakryEmeryRicciDim_eq x u v)

/-- Sharp equivalence for a smooth positive lapse `N`: in three spatial dimensions with `β ≠ 0`
and `α / β < 1`, `N` defines a static-orthogonal Hořava solution if and only if
`fun y ↦ -Real.log (N y)` defines a quasi-Einstein structure with parameters `horavaDimParam α β`
and `horavaGamma α β Λ / horavaDimParam α β` solving `PotentialLaplaceEq I (horavaGamma α β Λ)`.
-/
theorem staticOrthogonal_iff_quasiEinstein_and_potentialEq (α β Λ : ℝ) {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α / β < 1)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ N) (hN_pos : ∀ x : M, 0 < N x) :
    IsStaticOrthogonalHoravaSolution I α β Λ N ↔
      IsQuasiEinstein I (fun y ↦ -Real.log (N y)) (horavaDimParam α β)
          (horavaGamma α β Λ / horavaDimParam α β) ∧
        ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) (fun y ↦ -Real.log (N y)) x :=
  staticOrthogonal_iff_quasiEinstein_and_potentialEq_of_ne_zero I α β Λ hdim hβ hαβ
    hN_diff (fun x ↦ (hN_pos x).ne')

/-- Sharp equivalence at the `α = β` (`m = ∞`) boundary: for a smooth nowhere-vanishing lapse `N`
and `α = β ≠ 0`, `N` defines a three-dimensional static-orthogonal Hořava solution if and only if
`fun y ↦ -Real.log (N y)` is a steady gradient Ricci soliton solving
`PotentialLaplaceEq I (2 * Λ)`. -/
theorem staticOrthogonal_iff_isGradientRicciSoliton_of_eq (α β Λ : ℝ) {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α = β)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ N) (hN_nz : ∀ x : M, N x ≠ 0) :
    IsStaticOrthogonalHoravaSolution I α β Λ N ↔
      TauCeti.Manifold.IsGradientRicciSoliton I (fun y ↦ -Real.log (N y)) 0 ∧
        ∀ x : M, PotentialLaplaceEq I (2 * Λ) (fun y ↦ -Real.log (N y)) x := by
  constructor
  · intro hsol
    exact horava_to_isGradientRicciSoliton_of_eq I hdim hβ hαβ hsol
  · rintro ⟨hsol, hf⟩
    have h2βα : 2 * β - α ≠ 0 := by rw [hαβ, show 2 * β - β = β by ring]; exact hβ
    have hN2 : ContMDiff I 𝓘(ℝ) 2 N := hN_diff.of_le (by simp)
    have hgam : horavaGamma α β Λ = 2 * Λ := horavaGamma_eq_two_mul_of_eq hβ hαβ Λ
    refine (staticOrthogonal_iff_reduced I α β Λ hdim h2βα hN_diff hN_nz).mpr ⟨?_, ?_⟩
    · intro x
      refine (lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log I hN2 hN_nz x).mpr ?_
      rw [hgam]
      exact hf x
    · intro x u v
      refine (reducedMetricEq_neg_log_iff_bakryEmeryRicci_of_eq I (hN2 x) (hN_nz x)
        hαβ hβ u v).mpr ?_
      simpa only [zero_mul] using hsol.bakryEmeryRicci_eq x u v

end EquivalenceTheorems

/-! ### 5. Full Time-Dependent Static-Orthogonal Extensions -/

section TimeDependentTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Full time-dependent forward theorem: any static-orthogonal solution of the time-dependent
three-dimensional Hořava field equations with `β ≠ 0`, `α / β < 1`, and smooth nowhere-vanishing
lapse `N 0` yields a quasi-Einstein metric on `(M, g 0)` with potential
`fun y ↦ -Real.log (N 0 y)` solving `PotentialLaplaceEq I (horavaGamma α β Λ)`. -/
theorem timeDependentHorava_to_quasiEinstein {α β lam Λ : ℝ}
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α / β < 1)
    (hstat : IsStaticConfig I g N shift) (horth : IsOrthogonalConfig I shift)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ (N 0)) (hN_nz : ∀ x, N 0 x ≠ 0)
    (hsol : IsTimeDependentHoravaSolution I α β lam Λ g N shift) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    IsQuasiEinstein I (fun y ↦ -Real.log (N 0 y)) (horavaDimParam α β)
        (horavaGamma α β Λ / horavaDimParam α β) ∧
      ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) (fun y ↦ -Real.log (N 0 y)) x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
  have hst := (isTimeDependentHoravaSolution_iff_staticOrthogonal I α β lam Λ hstat horth
    hN_diff hN_nz).mp hsol
  exact horava_to_quasiEinstein I hdim hβ hαβ hst

/-- Full time-dependent converse theorem: a three-dimensional quasi-Einstein metric `(M, g₀, f)`
satisfying `PotentialLaplaceEq I (horavaGamma α β Λ) f` with `m = horavaDimParam α β` and
`k = horavaGamma α β Λ / m` defines a static-orthogonal time-dependent Hořava solution with metric
`fun _ ↦ g₀`, lapse `fun _ y ↦ Real.exp (-f y)`, and zero shift. -/
theorem quasiEinstein_to_timeDependentHorava (lam : ℝ) {α β Λ m k : ℝ} {f : M → ℝ}
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (h2βα : 2 * β - α ≠ 0)
    (hm : m = horavaDimParam α β) (hk : k = horavaGamma α β Λ / m)
    (hqe : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      IsQuasiEinstein I f m k)
    (hf : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) f x) :
    IsTimeDependentHoravaSolution I α β lam Λ
      (fun _ ↦ g₀) (fun _ y ↦ Real.exp (-f y)) (fun _ _ ↦ 0) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  have hst : IsStaticOrthogonalHoravaSolution I α β Λ (fun y ↦ Real.exp (-f y)) :=
    quasiEinstein_to_horava I hdim hβ h2βα hm hk hqe hf
  let N₀ : ℝ → M → ℝ := fun _ y ↦ Real.exp (-f y)
  let sh₀ : ℝ → Π x : M, TangentSpace I x := fun _ _ ↦ 0
  have hstat : IsStaticConfig I (fun _ ↦ g₀) N₀ sh₀ := by simp [N₀, sh₀]
  have horth : IsOrthogonalConfig I sh₀ := by simp [sh₀]
  have hN_diff : ContMDiff I 𝓘(ℝ) ∞ (N₀ 0) := contMDiff_exp_neg I hqe.contMDiff
  have hN_nz : ∀ x, N₀ 0 x ≠ 0 := fun x ↦ (Real.exp_pos (-f x)).ne'
  exact (isTimeDependentHoravaSolution_iff_staticOrthogonal I α β lam Λ hstat horth
    hN_diff hN_nz).mpr hst

/-- Full time-dependent steady soliton boundary theorem: when `α = β ≠ 0`, any static-orthogonal
time-dependent three-dimensional Hořava solution with smooth nowhere-vanishing lapse `N 0` yields
a steady gradient Ricci soliton `IsGradientRicciSoliton I (fun y ↦ -Real.log (N 0 y)) 0` on
`(M, g 0)` solving `PotentialLaplaceEq I (2 * Λ)`. -/
theorem timeDependentHorava_to_isGradientRicciSoliton_of_eq {α β lam Λ : ℝ}
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α = β)
    (hstat : IsStaticConfig I g N shift) (horth : IsOrthogonalConfig I shift)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ (N 0)) (hN_nz : ∀ x, N 0 x ≠ 0)
    (hsol : IsTimeDependentHoravaSolution I α β lam Λ g N shift) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    TauCeti.Manifold.IsGradientRicciSoliton I (fun y ↦ -Real.log (N 0 y)) 0 ∧
      ∀ x : M, PotentialLaplaceEq I (2 * Λ) (fun y ↦ -Real.log (N 0 y)) x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
  have hst := (isTimeDependentHoravaSolution_iff_staticOrthogonal I α β lam Λ hstat horth
    hN_diff hN_nz).mp hsol
  exact horava_to_isGradientRicciSoliton_of_eq I hdim hβ hαβ hst

/-- Full time-dependent equivalence on a static-orthogonal ADM configuration: in three spatial
dimensions with `β ≠ 0`, `α / β < 1`, smooth `N 0`, and `∀ x, 0 < N 0 x`, the full
time-dependent Hořava system holds if and only if `(M, g 0, -Real.log ∘ N 0)` is quasi-Einstein
with parameters `horavaDimParam α β` and `horavaGamma α β Λ / horavaDimParam α β` solving
`PotentialLaplaceEq I (horavaGamma α β Λ)`. -/
theorem timeDependentHorava_iff_quasiEinstein_and_potentialEq (α β lam Λ : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hdim : Module.finrank ℝ E = 3) (hβ : β ≠ 0) (hαβ : α / β < 1)
    (hstat : IsStaticConfig I g N shift) (horth : IsOrthogonalConfig I shift)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ (N 0)) (hN_pos : ∀ x, 0 < N 0 x) :
    IsTimeDependentHoravaSolution I α β lam Λ g N shift ↔
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
      IsQuasiEinstein I (fun y ↦ -Real.log (N 0 y)) (horavaDimParam α β)
          (horavaGamma α β Λ / horavaDimParam α β) ∧
        ∀ x : M, PotentialLaplaceEq I (horavaGamma α β Λ) (fun y ↦ -Real.log (N 0 y)) x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
  have hN_nz : ∀ x, N 0 x ≠ 0 := fun x ↦ (hN_pos x).ne'
  rw [isTimeDependentHoravaSolution_iff_staticOrthogonal I α β lam Λ hstat horth hN_diff hN_nz]
  exact staticOrthogonal_iff_quasiEinstein_and_potentialEq I α β Λ hdim hβ hαβ hN_diff hN_pos

end TimeDependentTheorems

end Papers.arxiv_2609_38605

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Ball
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfVariables
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Delta
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LineDeriv
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Little
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Norming
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

/-!
# Localized Centered Second-Chaos Operators: Core Setup and Definitions

Core definitions, localized frequency cutoffs, normalized order-zero symbol norms, four-linear
kernels, oriented Hilbert-tensor flattenings, covariance synthesis pullbacks, centered second-chaos
blocks, dyadic Sobolev--Besov sequence spaces, and deterministic majorants for
`arXiv:2606.26065` ("Localized Centered Second-Chaos Operators").

## Main declarations

* `Papers.arxiv_2606_26065.FreqSpace`, `Papers.arxiv_2606_26065.L2Freq`,
  `Papers.arxiv_2606_26065.dyadicScale`, `Papers.arxiv_2606_26065.GalerkinCutoff`,
  `Papers.arxiv_2606_26065.DyadicAdmissibility`,
  `Papers.arxiv_2606_26065.IsAdmissibleTriad`: inhomogeneous dyadic scales `2^j` (`j ∈ ℕ`) and
  near-output admissible dyadic triples `(N, Q, M)`.
* `Papers.arxiv_2606_26065.CutoffSystem`, `Papers.arxiv_2606_26065.GalerkinMultipliers`,
  `Papers.arxiv_2606_26065.SoftIncidenceKernel`, `Papers.arxiv_2606_26065.symbolNorm`,
  `Papers.arxiv_2606_26065.baseKernel`: physical localization cutoffs, Galerkin multipliers,
  soft-incidence kernel `k ∈ L¹ ∩ L²`, order-zero symbol norm, and
  four-linear kernel `H⁰_{Λ,N,Q,M,u}`.
* `Papers.arxiv_2606_26065.HilbertTensor`, `Papers.arxiv_2606_26065.FourLinearForm`,
  `Papers.arxiv_2606_26065.FourFlatteningSystem`,
  `Papers.arxiv_2606_26065.covariancePullback`: completed Hilbert tensor products, the four
  oriented flattenings `F₁, F₂, F₃, F₄` (`\label{eq:F1-def}`–`\eqref{eq:F4-def}`), and
  covariance synthesis pullback.
* `Papers.arxiv_2606_26065.DecoupledChaosFamily`, `Papers.arxiv_2606_26065.WickChaosFamily`,
  `Papers.arxiv_2606_26065.DyadicSourceENorm`, `Papers.arxiv_2606_26065.DyadicTargetENorm`,
  `Papers.arxiv_2606_26065.blockProfile`, `Papers.arxiv_2606_26065.sobolevMajorant`,
  `besovMajorant`: centered second-chaos families, dyadic sequence norms, block profile, and
  Sobolev--Besov majorants.

## Source correspondence

Formalizes Section 1.3, Section 2.1 (`\eqref{eq:F1-def}`–`\eqref{eq:F4-def}`),
and Section 3.2 (`\eqref{eq:Xspace}`–`\eqref{eq:assembled}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace TensorProduct
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_26065

/-! ### 1. Frequency Spaces, Dyadic Geometry, and Admissible Triples -/

/-- Frequency Euclidean space `ℝ^d` modeled on `EuclideanSpace ℝ (Fin d)`. -/
abbrev FreqSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Lebesgue `L²(ℝ^d)` space in a single frequency variable. -/
abbrev L2Freq (d : ℕ) := Lp ℝ 2 (volume : Measure (FreqSpace d))

/-- Joint four-variable frequency space `(ℓ, η, q, n) ∈ (ℝ^d)^4`. -/
abbrev JointFreq (d : ℕ) := FreqSpace d × FreqSpace d × FreqSpace d × FreqSpace d

/-- Inhomogeneous dyadic scale `2^j` (`j ∈ ℕ`), starting at scale `2^0 = 1`. -/
def dyadicScale (j : ℕ) : ℝ := (2 : ℝ) ^ j

/-- Definitional expansion of `dyadicScale`. -/
lemma dyadicScale_def (j : ℕ) : dyadicScale j = (2 : ℝ) ^ j := by
  unfold dyadicScale; rfl

/-- Evaluation of `dyadicScale`. -/
@[simp, grind =]
lemma dyadicScale_apply (j : ℕ) : dyadicScale j = (2 : ℝ) ^ j := by
  unfold dyadicScale; rfl

/-- Every dyadic scale is strictly positive. -/
lemma dyadicScale_pos (j : ℕ) : 0 < dyadicScale j := by
  rw [dyadicScale_apply]; positivity

/-- Every inhomogeneous dyadic scale is at least `1`. -/
lemma one_le_dyadicScale (j : ℕ) : 1 ≤ dyadicScale j := by
  rw [dyadicScale_apply]; exact one_le_pow₀ (by norm_num)

/-- The sequence of dyadic scales is strictly monotone. -/
lemma dyadicScale_strictMono : StrictMono dyadicScale :=
  fun _ _ h ↦ pow_lt_pow_right₀ (by norm_num) h

/-- Galerkin frequency cutoff `Λ ∈ 𝔻 ∪ {∞}`, encoded as `WithTop ℕ`. -/
abbrev GalerkinCutoff := WithTop ℕ

/-- Admissibility constants `0 < c_ap < 1` and `C_out ≥ 1` defining the near-output dyadic set. -/
structure DyadicAdmissibility where
  /-- Apery/paraproduct separation constant `c_ap ∈ (0, 1)`. -/
  cAp : ℝ
  /-- Output-to-high-frequency ratio bound `C_out ≥ 1`. -/
  cOut : ℝ
  /-- Positivity of `c_ap`. -/
  hcAp_pos : 0 < cAp
  /-- Strict sub-unity `c_ap < 1`. -/
  hcAp_lt_one : cAp < 1
  /-- Lower bound `C_out ≥ 1`. -/
  hcOut_ge_one : 1 ≤ cOut

/-- Admissible near-output dyadic triple `(2^{jN}, 2^{jQ}, 2^{jM}) ∈ 𝔇`:
`2^{jQ} ≤ c_ap * 2^{jN}` and `2^{jM} ≤ C_out * 2^{jN}`. -/
def IsAdmissibleTriad (adm : DyadicAdmissibility) (jN jQ jM : ℕ) : Prop :=
  dyadicScale jQ ≤ adm.cAp * dyadicScale jN ∧
    dyadicScale jM ≤ adm.cOut * dyadicScale jN

/-- Definitional characterization of `IsAdmissibleTriad`. -/
@[simp, grind =]
lemma isAdmissibleTriad_iff (adm : DyadicAdmissibility) (jN jQ jM : ℕ) :
    IsAdmissibleTriad adm jN jQ jM ↔
      dyadicScale jQ ≤ adm.cAp * dyadicScale jN ∧
        dyadicScale jM ≤ adm.cOut * dyadicScale jN := by
  unfold IsAdmissibleTriad; rfl

/-! ### 2. Physical Localization Cutoffs, Galerkin Multipliers, and Soft Incidence -/

/-- Fixed real-valued smooth compactly supported frequency cutoffs `ρ, χ_in, χ_out ∈ C_c^∞(ℝ^d)`
with `‖ρ‖_∞ + ‖χ_in‖_∞ + ‖χ_out‖_∞ ≤ 3` and `supp ρ ⊆ {ξ : r₀ ≤ ‖ξ‖ ≤ R₀}` (`0 < r₀ < R₀`). -/
structure CutoffSystem (d : ℕ) where
  /-- Annular high-frequency cutoff `ρ`. -/
  rho : FreqSpace d → ℝ
  /-- Input low-frequency cutoff `χ_in`. -/
  chiIn : FreqSpace d → ℝ
  /-- Output frequency cutoff `χ_out`. -/
  chiOut : FreqSpace d → ℝ
  /-- Inner annulus radius `r₀ > 0`. -/
  r0 : ℝ
  /-- Outer annulus radius `R₀ > r₀`. -/
  r1 : ℝ
  /-- Positivity of `r₀`. -/
  hr0_pos : 0 < r0
  /-- Strict ordering `r₀ < R₀`. -/
  hr0_lt_r1 : r0 < r1
  /-- Smoothness of `ρ`. -/
  smooth_rho : ContDiff ℝ (⊤ : ℕ∞) rho
  /-- Smoothness of `χ_in`. -/
  smooth_chiIn : ContDiff ℝ (⊤ : ℕ∞) chiIn
  /-- Smoothness of `χ_out`. -/
  smooth_chiOut : ContDiff ℝ (⊤ : ℕ∞) chiOut
  /-- Compact support of `ρ`. -/
  compactSupport_rho : HasCompactSupport rho
  /-- Compact support of `χ_in`. -/
  compactSupport_chiIn : HasCompactSupport chiIn
  /-- Compact support of `χ_out`. -/
  compactSupport_chiOut : HasCompactSupport chiOut
  /-- Uniform `L^∞` bound `‖ρ‖_∞ + ‖χ_in‖_∞ + ‖χ_out‖_∞ ≤ 3`. -/
  linfty_bound : ∀ ξ q n, |rho ξ| + |chiIn q| + |chiOut n| ≤ 3
  /-- Annular support localization `tsupport ρ ⊆ {ξ : r₀ ≤ ‖ξ‖ ≤ R₀}`. -/
  tsupport_rho_subset : tsupport rho ⊆ {ξ : FreqSpace d | r0 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r1}

/-- Dyadic rescaling `f_N(ξ) = f(N⁻¹ • ξ)` at scale `N = 2^j`. -/
def rescaledCutoff {d : ℕ} (f : FreqSpace d → ℝ) (j : ℕ) (ξ : FreqSpace d) : ℝ :=
  f ((dyadicScale j)⁻¹ • ξ)

/-- Definitional expansion of `rescaledCutoff`. -/
lemma rescaledCutoff_def {d : ℕ} (f : FreqSpace d → ℝ) (j : ℕ) :
    rescaledCutoff f j = fun ξ ↦ f ((dyadicScale j)⁻¹ • ξ) := by
  unfold rescaledCutoff; rfl

/-- Evaluation of `rescaledCutoff`. -/
@[simp, grind =]
lemma rescaledCutoff_apply {d : ℕ} (f : FreqSpace d → ℝ) (j : ℕ) (ξ : FreqSpace d) :
    rescaledCutoff f j ξ = f ((dyadicScale j)⁻¹ • ξ) := by
  unfold rescaledCutoff; rfl

/-- High-frequency shell cutoff `ρ_N(ξ) = ρ(N⁻¹ • ξ)`. -/
def rhoScale {d : ℕ} (cs : CutoffSystem d) (jN : ℕ) (ξ : FreqSpace d) : ℝ :=
  rescaledCutoff cs.rho jN ξ

/-- Evaluation of `rhoScale`. -/
@[simp, grind =]
lemma rhoScale_apply {d : ℕ} (cs : CutoffSystem d) (jN : ℕ) (ξ : FreqSpace d) :
    rhoScale cs jN ξ = cs.rho ((dyadicScale jN)⁻¹ • ξ) := by
  unfold rhoScale; simp

/-- Input frequency cutoff `χ_Q(q) = χ_in(Q⁻¹ • q)`. -/
def chiInScale {d : ℕ} (cs : CutoffSystem d) (jQ : ℕ) (q : FreqSpace d) : ℝ :=
  rescaledCutoff cs.chiIn jQ q

/-- Evaluation of `chiInScale`. -/
@[simp, grind =]
lemma chiInScale_apply {d : ℕ} (cs : CutoffSystem d) (jQ : ℕ) (q : FreqSpace d) :
    chiInScale cs jQ q = cs.chiIn ((dyadicScale jQ)⁻¹ • q) := by
  unfold chiInScale; simp

/-- Output frequency cutoff `χ_M(n) = χ_out(M⁻¹ • n)`. -/
def chiOutScale {d : ℕ} (cs : CutoffSystem d) (jM : ℕ) (n : FreqSpace d) : ℝ :=
  rescaledCutoff cs.chiOut jM n

/-- Evaluation of `chiOutScale`. -/
@[simp, grind =]
lemma chiOutScale_apply {d : ℕ} (cs : CutoffSystem d) (jM : ℕ) (n : FreqSpace d) :
    chiOutScale cs jM n = cs.chiOut ((dyadicScale jM)⁻¹ • n) := by
  unfold chiOutScale; simp

/-- Smooth Galerkin cutoff multipliers `c_Λ^{(1)}, c_Λ^{(2)}` for `Λ ∈ 𝔻 ∪ {∞}`:
`|c_Λ^{(j)}| ≤ 1`, `c_Λ^{(j)}(ξ) = 1` for `‖ξ‖ ≤ Λ`, `c_Λ^{(j)}(ξ) = 0` for `‖ξ‖ ≥ 2Λ`,
and `c_∞^{(j)} ≡ 1`. -/
structure GalerkinMultipliers (d : ℕ) where
  /-- First high-frequency Galerkin multiplier `c_Λ^{(1)}`. -/
  mult1 : GalerkinCutoff → FreqSpace d → ℝ
  /-- Second high-frequency Galerkin multiplier `c_Λ^{(2)}`. -/
  mult2 : GalerkinCutoff → FreqSpace d → ℝ
  /-- Smoothness of `c_Λ^{(1)}`. -/
  smooth1 : ∀ Λ, ContDiff ℝ (⊤ : ℕ∞) (mult1 Λ)
  /-- Smoothness of `c_Λ^{(2)}`. -/
  smooth2 : ∀ Λ, ContDiff ℝ (⊤ : ℕ∞) (mult2 Λ)
  /-- Uniform bound `|c_Λ^{(1)}(ξ)| ≤ 1`. -/
  abs_le_one1 : ∀ Λ ξ, |mult1 Λ ξ| ≤ 1
  /-- Uniform bound `|c_Λ^{(2)}(ξ)| ≤ 1`. -/
  abs_le_one2 : ∀ Λ ξ, |mult2 Λ ξ| ≤ 1
  /-- Unit plateau `c_Λ^{(1)}(ξ) = 1` on `‖ξ‖ ≤ Λ`. -/
  one_of_le1 : ∀ (jL : ℕ) ξ, ‖ξ‖ ≤ dyadicScale jL → mult1 (jL : GalerkinCutoff) ξ = 1
  /-- Unit plateau `c_Λ^{(2)}(ξ) = 1` on `‖ξ‖ ≤ Λ`. -/
  one_of_le2 : ∀ (jL : ℕ) ξ, ‖ξ‖ ≤ dyadicScale jL → mult2 (jL : GalerkinCutoff) ξ = 1
  /-- High-frequency vanishing `c_Λ^{(1)}(ξ) = 0` on `‖ξ‖ ≥ 2Λ`. -/
  zero_of_ge1 : ∀ (jL : ℕ) ξ, 2 * dyadicScale jL ≤ ‖ξ‖ → mult1 (jL : GalerkinCutoff) ξ = 0
  /-- High-frequency vanishing `c_Λ^{(2)}(ξ) = 0` on `‖ξ‖ ≥ 2Λ`. -/
  zero_of_ge2 : ∀ (jL : ℕ) ξ, 2 * dyadicScale jL ≤ ‖ξ‖ → mult2 (jL : GalerkinCutoff) ξ = 0
  /-- Limiting identity `c_∞^{(1)} ≡ 1`. -/
  top_eq_one1 : ∀ ξ, mult1 ⊤ ξ = 1
  /-- Limiting identity `c_∞^{(2)} ≡ 1`. -/
  top_eq_one2 : ∀ ξ, mult2 ⊤ ξ = 1

/-- Truncated first high-frequency shell cutoff `ρ_{Λ,N}^{(1)} = ρ_N c_Λ^{(1)}`. -/
def rhoGalerkin1 {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (Λ : GalerkinCutoff) (jN : ℕ) (ξ : FreqSpace d) : ℝ :=
  rhoScale cs jN ξ * gm.mult1 Λ ξ

/-- Evaluation of `rhoGalerkin1`. -/
@[simp, grind =]
lemma rhoGalerkin1_apply {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (Λ : GalerkinCutoff) (jN : ℕ) (ξ : FreqSpace d) :
    rhoGalerkin1 cs gm Λ jN ξ = rhoScale cs jN ξ * gm.mult1 Λ ξ := by
  unfold rhoGalerkin1; rfl

/-- Truncated second high-frequency shell cutoff `ρ_{Λ,N}^{(2)} = ρ_N c_Λ^{(2)}`. -/
def rhoGalerkin2 {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (Λ : GalerkinCutoff) (jN : ℕ) (ξ : FreqSpace d) : ℝ :=
  rhoScale cs jN ξ * gm.mult2 Λ ξ

/-- Evaluation of `rhoGalerkin2`. -/
@[simp, grind =]
lemma rhoGalerkin2_apply {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (Λ : GalerkinCutoff) (jN : ℕ) (ξ : FreqSpace d) :
    rhoGalerkin2 cs gm Λ jN ξ = rhoScale cs jN ξ * gm.mult2 Λ ξ := by
  unfold rhoGalerkin2; rfl

/-- Soft incidence kernel `k ∈ L¹(ℝ^d) ∩ L²(ℝ^d)` coupling `n - q - ℓ - η`. -/
structure SoftIncidenceKernel (d : ℕ) where
  /-- Kernel function `k : ℝ^d → ℝ`. -/
  kernel : FreqSpace d → ℝ
  /-- `L¹(ℝ^d)` integrability of `k`. -/
  integrable : Integrable kernel volume
  /-- `L²(ℝ^d)` membership of `k`. -/
  memLp_two : MemLp kernel 2 volume

/-- Combined kernel constant `C_k = max {‖k‖_{L¹}, ‖k‖_{L²}}`. -/
def SoftIncidenceKernel.const {d : ℕ} (sk : SoftIncidenceKernel d) : ℝ :=
  max (∫ x, |sk.kernel x| ∂volume) (eLpNorm sk.kernel 2 volume).toReal

/-- Definitional expansion of `SoftIncidenceKernel.const`. -/
lemma SoftIncidenceKernel.const_def {d : ℕ} (sk : SoftIncidenceKernel d) :
    sk.const = max (∫ x, |sk.kernel x| ∂volume) (eLpNorm sk.kernel 2 volume).toReal := by
  unfold SoftIncidenceKernel.const; rfl

/-! ### 3. Normalized Order-Zero Symbol Norms and Four-Linear Kernels -/

/-- Normalized amplitude `(u, v, x, y) ↦ m(N u, N v, Q x, M y)` on `(ℝ^d)^4`. -/
def rescaledAmplitude {d : ℕ} (jN jQ jM : ℕ) (m : JointFreq d → ℝ) (y : JointFreq d) : ℝ :=
  m (dyadicScale jN • y.1, dyadicScale jN • y.2.1,
    dyadicScale jQ • y.2.2.1, dyadicScale jM • y.2.2.2)

/-- Evaluation of `rescaledAmplitude`. -/
@[simp, grind =]
lemma rescaledAmplitude_apply {d : ℕ} (jN jQ jM : ℕ) (m : JointFreq d → ℝ) (y : JointFreq d) :
    rescaledAmplitude jN jQ jM m y =
      m (dyadicScale jN • y.1, dyadicScale jN • y.2.1,
        dyadicScale jQ • y.2.2.1, dyadicScale jM • y.2.2.2) := by
  unfold rescaledAmplitude; rfl

/-- Normalized order-zero symbol norm `‖m‖_{𝔐^K_{N,Q,M}}`,
defined as the uniform `C^K` norm after rescaling `(ℓ, η, q, n) = (N u, N v, Q x, M y)`. -/
def symbolNorm {d : ℕ} (K jN jQ jM : ℕ) (m : JointFreq d → ℝ) : ℝ :=
  ⨆ (k : Fin (K + 1)) (y : JointFreq d),
    ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖

/-- Definitional expansion of `symbolNorm`. -/
lemma symbolNorm_def {d : ℕ} (K jN jQ jM : ℕ) (m : JointFreq d → ℝ) :
    symbolNorm K jN jQ jM m =
      ⨆ (k : Fin (K + 1)) (y : JointFreq d),
        ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖ := by
  unfold symbolNorm; rfl

/-- Two-parameter time simplex `Δ_T = {(t, s) : 0 ≤ s ≤ t ≤ T}`. -/
def TimeSimplex (T : ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | 0 ≤ u.2 ∧ u.2 ≤ u.1 ∧ u.1 ≤ T}

/-- Definitional membership in `TimeSimplex T`. -/
@[simp, grind =]
lemma mem_timeSimplex_iff {T : ℝ} {u : ℝ × ℝ} :
    u ∈ TimeSimplex T ↔ 0 ≤ u.2 ∧ u.2 ≤ u.1 ∧ u.1 ≤ T := by
  unfold TimeSimplex; rfl

/-- `ℓ¹` simplex distance `d_Δ((t, s), (t', s')) = |t - t'| + |s - s'|`. -/
def simplexDist (u v : ℝ × ℝ) : ℝ :=
  |u.1 - v.1| + |u.2 - v.2|

/-- Evaluation of `simplexDist`. -/
@[simp, grind =]
lemma simplexDist_apply (u v : ℝ × ℝ) :
    simplexDist u v = |u.1 - v.1| + |u.2 - v.2| := by
  unfold simplexDist; rfl

/-- Frequency four-linear kernel `H⁰_{Λ,N,Q,M,u}(ℓ, η, q, n)`. -/
def baseKernel {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d)
    (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (x : JointFreq d) : ℝ :=
  kDet jN * rhoGalerkin1 cs gm Λ jN x.1 * rhoGalerkin2 cs gm Λ jN x.2.1 *
    chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 *
    m Λ jN jQ jM u x * sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1)

/-- Evaluation of `baseKernel`. -/
@[simp, grind =]
lemma baseKernel_apply {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d)
    (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (x : JointFreq d) :
    baseKernel kDet cs gm sk m Λ jN jQ jM u x =
      kDet jN * rhoGalerkin1 cs gm Λ jN x.1 * rhoGalerkin2 cs gm Λ jN x.2.1 *
        chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 *
        m Λ jN jQ jM u x * sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) := by
  unfold baseKernel; rfl

/-! ### 4. Hilbert Tensor Products, Four Flattenings, and Covariance Pullback -/

/-- Completed Hilbert tensor product `U ⊗_2 V` realized via `UniformSpace.Completion (U ⊗[ℝ] V)`. -/
abbrev HilbertTensor (U V : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  UniformSpace.Completion (U ⊗[ℝ] V)

/-- Canonical elementary tensor `u ⊗₂ v` in `HilbertTensor U V`. -/
def pureHilbertTensor {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : U) (v : V) : HilbertTensor U V :=
  ((u ⊗ₜ[ℝ] v : U ⊗[ℝ] V) : HilbertTensor U V)

/-- Definitional expansion of `pureHilbertTensor`. -/
lemma pureHilbertTensor_def {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : U) (v : V) :
    pureHilbertTensor u v = ((u ⊗ₜ[ℝ] v : U ⊗[ℝ] V) : HilbertTensor U V) := by
  unfold pureHilbertTensor; rfl

/-- Bounded real four-linear form `ℋ : 𝒜 × ℬ × 𝒞 × ℰ → ℝ`. -/
abbrev FourLinearForm (𝒜 ℬ 𝒞 ℰ : Type*)
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] :=
  𝒜 →L[ℝ] ℬ →L[ℝ] 𝒞 →L[ℝ] ℰ →L[ℝ] ℝ

/-- The four oriented flattenings `F₁, F₂, F₃, F₄` of a four-linear form `H` characterized by
the Riesz identities `\eqref{eq:F1-def}`–`\eqref{eq:F4-def}`. -/
structure FourFlatteningSystem {𝒜 ℬ 𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    (H : FourLinearForm 𝒜 ℬ 𝒞 ℰ) where
  /-- First flattening `F₁ : (𝒜 ⊗_2 ℬ) ⊗_2 𝒞 → ℰ`. -/
  f1 : HilbertTensor (HilbertTensor 𝒜 ℬ) 𝒞 →L[ℝ] ℰ
  /-- Second flattening `F₂ : (𝒜 ⊗_2 ℬ) ⊗_2 ℰ → 𝒞`. -/
  f2 : HilbertTensor (HilbertTensor 𝒜 ℬ) ℰ →L[ℝ] 𝒞
  /-- Third flattening `F₃ : 𝒜 ⊗_2 𝒞 → ℬ ⊗_2 ℰ`. -/
  f3 : HilbertTensor 𝒜 𝒞 →L[ℝ] HilbertTensor ℬ ℰ
  /-- Fourth flattening `F₄ : ℬ ⊗_2 𝒞 → 𝒜 ⊗_2 ℰ`. -/
  f4 : HilbertTensor ℬ 𝒞 →L[ℝ] HilbertTensor 𝒜 ℰ
  /-- Riesz identity for `F₁`. -/
  inner_f1 : ∀ (a : 𝒜) (b : ℬ) (c : 𝒞) (e : ℰ),
    ⟪f1 (pureHilbertTensor (pureHilbertTensor a b) c), e⟫ = H a b c e
  /-- Riesz identity for `F₂`. -/
  inner_f2 : ∀ (a : 𝒜) (b : ℬ) (c : 𝒞) (e : ℰ),
    ⟪f2 (pureHilbertTensor (pureHilbertTensor a b) e), c⟫ = H a b c e
  /-- Riesz identity for `F₃`. -/
  inner_f3 : ∀ (a : 𝒜) (b : ℬ) (c : 𝒞) (e : ℰ),
    ⟪f3 (pureHilbertTensor a c), pureHilbertTensor b e⟫ = H a b c e
  /-- Riesz identity for `F₄`. -/
  inner_f4 : ∀ (a : 𝒜) (b : ℬ) (c : 𝒞) (e : ℰ),
    ⟪f4 (pureHilbertTensor b c), pureHilbertTensor a e⟫ = H a b c e

/-- Covariance pullback `\widetilde{H}(a, b, f, g) = H⁰(S₁* a, S₂* b, f, g)`. -/
def covariancePullback {𝒜 ℬ 𝒜₀ ℬ₀ 𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒜₀] [InnerProductSpace ℝ 𝒜₀] [CompleteSpace 𝒜₀]
    [NormedAddCommGroup ℬ₀] [InnerProductSpace ℝ ℬ₀] [CompleteSpace ℬ₀]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (H0 : FourLinearForm 𝒜₀ ℬ₀ 𝒞 ℰ)
    (S1 : 𝒜₀ →L[ℝ] 𝒜) (S2 : ℬ₀ →L[ℝ] ℬ) :
    FourLinearForm 𝒜 ℬ 𝒞 ℰ :=
  let L : 𝒜 →ₗ[ℝ] ℬ →L[ℝ] 𝒞 →L[ℝ] ℰ →L[ℝ] ℝ :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            H0 (ContinuousLinearMap.adjoint S1 a) (ContinuousLinearMap.adjoint S2 b)
          map_add' := fun b₁ b₂ ↦ by simp [map_add]
          map_smul' := fun r b ↦ by simp [map_smul]
          cont :=
            (H0 (ContinuousLinearMap.adjoint S1 a)).continuous.comp
              (ContinuousLinearMap.adjoint S2).continuous }
      map_add' := fun a₁ a₂ ↦ by ext b c e; simp [map_add]
      map_smul' := fun r a ↦ by ext b c e; simp [map_smul] }
  { toLinearMap := L
    cont := by
      refine AddMonoidHomClass.continuous_of_bound L (‖H0‖ * ‖S1‖ * ‖S2‖) fun a ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
      have ha : ‖ContinuousLinearMap.adjoint S1 a‖ ≤ ‖S1‖ * ‖a‖ := by
        calc ‖ContinuousLinearMap.adjoint S1 a‖
            ≤ ‖ContinuousLinearMap.adjoint S1‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖S1‖ * ‖a‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      have hb : ‖ContinuousLinearMap.adjoint S2 b‖ ≤ ‖S2‖ * ‖b‖ := by
        calc ‖ContinuousLinearMap.adjoint S2 b‖
            ≤ ‖ContinuousLinearMap.adjoint S2‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖S2‖ * ‖b‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      change ‖H0 (ContinuousLinearMap.adjoint S1 a)
        (ContinuousLinearMap.adjoint S2 b) c e‖ ≤ _
      calc ‖H0 (ContinuousLinearMap.adjoint S1 a) (ContinuousLinearMap.adjoint S2 b) c e‖
          ≤ ‖H0 (ContinuousLinearMap.adjoint S1 a) (ContinuousLinearMap.adjoint S2 b) c‖ *
              ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H0 (ContinuousLinearMap.adjoint S1 a) (ContinuousLinearMap.adjoint S2 b)‖ *
              ‖c‖) * ‖e‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((‖H0 (ContinuousLinearMap.adjoint S1 a)‖ *
              ‖ContinuousLinearMap.adjoint S2 b‖) * ‖c‖) * ‖e‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (((‖H0‖ * ‖ContinuousLinearMap.adjoint S1 a‖) *
              ‖ContinuousLinearMap.adjoint S2 b‖) * ‖c‖) * ‖e‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (((‖H0‖ * (‖S1‖ * ‖a‖)) * (‖S2‖ * ‖b‖)) * ‖c‖) * ‖e‖ := by gcongr
        _ = ‖H0‖ * ‖S1‖ * ‖S2‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖e‖ := by ring }

/-- Pointwise evaluation of `covariancePullback`. -/
@[simp, grind =]
lemma covariancePullback_apply {𝒜 ℬ 𝒜₀ ℬ₀ 𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒜₀] [InnerProductSpace ℝ 𝒜₀] [CompleteSpace 𝒜₀]
    [NormedAddCommGroup ℬ₀] [InnerProductSpace ℝ ℬ₀] [CompleteSpace ℬ₀]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (H0 : FourLinearForm 𝒜₀ ℬ₀ 𝒞 ℰ)
    (S1 : 𝒜₀ →L[ℝ] 𝒜) (S2 : ℬ₀ →L[ℝ] ℬ)
    (a : 𝒜) (b : ℬ) (c : 𝒞) (e : ℰ) :
    covariancePullback H0 S1 S2 a b c e =
      H0 (ContinuousLinearMap.adjoint S1 a) (ContinuousLinearMap.adjoint S2 b) c e := by
  unfold covariancePullback; rfl

/-- Total centered amplitude envelope `𝒢(N) = K_det(N) 𝒜₁(N) 𝒜₂(N)`. -/
def totalCenteredEnvelope (kDet amp1 amp2 : ℕ → ℝ) (jN : ℕ) : ℝ :=
  kDet jN * amp1 jN * amp2 jN

/-- Evaluation of `totalCenteredEnvelope`. -/
@[simp, grind =]
lemma totalCenteredEnvelope_apply (kDet amp1 amp2 : ℕ → ℝ) (jN : ℕ) :
    totalCenteredEnvelope kDet amp1 amp2 jN = kDet jN * amp1 jN * amp2 jN := by
  unfold totalCenteredEnvelope; rfl

/-! ### 5. Centered Second-Chaos Operators -/

/-- Finite-rank decoupled second-chaos operator `Z_H(ω) = ∑_{i,j} W₁(a_i)(ω) W₂(b_j)(ω) H_{ij}`
associated with independent isonormal processes `W₁, W₂`. -/
def finiteRankDecoupledChaos {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ))
    {m₁ m₂ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂)
    (H : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ)) (ω : Ω) : 𝒞 →L[ℝ] ℰ :=
  ∑ i : Fin m₁, ∑ j : Fin m₂, (W1 (a i) ω * W2 (b j) ω) • H i j

/-- Evaluation of `finiteRankDecoupledChaos`. -/
@[simp, grind =]
lemma finiteRankDecoupledChaos_apply {ℋ₁ ℋ₂ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)) (W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ))
    {m₁ m₂ : ℕ} (a : Fin m₁ → ℋ₁) (b : Fin m₂ → ℋ₂)
    (H : Fin m₁ → Fin m₂ → (𝒞 →L[ℝ] ℰ)) (ω : Ω) (c : 𝒞) :
    finiteRankDecoupledChaos W1 W2 a b H ω c =
      ∑ i : Fin m₁, ∑ j : Fin m₂, (W1 (a i) ω * W2 (b j) ω) • H i j c := by
  unfold finiteRankDecoupledChaos; simp

/-- Finite-rank completely Wick-centered same-family second-chaos operator
`∑_{i,j} H^{sym}_{ij} (G_i G_j - ⟪e_i, e_j⟫)` on an orthonormal system `(e_i)`. -/
def finiteRankWickChaos {ℋ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (e : Fin m → ℋ)
    (H : Fin m → Fin m → (𝒞 →L[ℝ] ℰ)) (ω : Ω) : 𝒞 →L[ℝ] ℰ :=
  ∑ i : Fin m, ∑ j : Fin m,
    (W (e i) ω * W (e j) ω - inner ℝ (e i) (e j)) •
      ((1 / 2 : ℝ) • (H i j + H j i))

/-- Evaluation of `finiteRankWickChaos`. -/
@[simp, grind =]
lemma finiteRankWickChaos_apply {ℋ 𝒞 ℰ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) {m : ℕ} (e : Fin m → ℋ)
    (H : Fin m → Fin m → (𝒞 →L[ℝ] ℰ)) (ω : Ω) (c : 𝒞) :
    finiteRankWickChaos W e H ω c =
      ∑ i : Fin m, ∑ j : Fin m,
        (W (e i) ω * W (e j) ω - inner ℝ (e i) (e j)) •
          ((1 / 2 : ℝ) • (H i j c + H j i c)) := by
  unfold finiteRankWickChaos; simp

/-! ### 6. Dyadic Sequence Spaces and Majorants -/

/-- Extended source norm `‖w‖_{𝕏_T^σ}`:
`sup_{0 ≤ t ≤ T} (∑_Q ‖w_Q(t)‖_{L²}^2)^{1/2} + sup_Q Q^σ sup_{0 ≤ t ≤ T} ‖w_Q(t)‖_{L²}`
in `ℝ≥0∞`. -/
def dyadicSourceENorm {d : ℕ} (T σ : ℝ) (w : ℕ → ℝ → L2Freq d) : ℝ≥0∞ :=
  (⨆ t ∈ Icc (0 : ℝ) T, (∑' jQ : ℕ, ‖w jQ t‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) +
    ⨆ jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ σ) * ⨆ t ∈ Icc (0 : ℝ) T, ‖w jQ t‖ₑ

/-- Definitional expansion of `dyadicSourceENorm`. -/
lemma dyadicSourceENorm_def {d : ℕ} (T σ : ℝ) (w : ℕ → ℝ → L2Freq d) :
    dyadicSourceENorm T σ w =
      (⨆ t ∈ Icc (0 : ℝ) T, (∑' jQ : ℕ, ‖w jQ t‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) +
        ⨆ jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ σ) *
          ⨆ t ∈ Icc (0 : ℝ) T, ‖w jQ t‖ₑ := by
  unfold dyadicSourceENorm; rfl

/-- Extended target norm `‖u‖_{𝕐_T^{β,ζ}}`:
`sup_{0 ≤ t ≤ T} (∑_M M^{2β} ‖u_M(t)‖_{L²}^2)^{1/2} + ∫_0^T sup_M M^ζ ‖u_M(t)‖_{L²} dt`
in `ℝ≥0∞`. -/
def dyadicTargetENorm {d : ℕ} (T β ζ : ℝ) (u : ℕ → ℝ → L2Freq d) : ℝ≥0∞ :=
  (⨆ t ∈ Icc (0 : ℝ) T,
      (∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ (2 * β)) * ‖u jM t‖ₑ ^ (2 : ℝ)) ^
        ((1 : ℝ) / 2)) +
    ∫⁻ t in Ioc (0 : ℝ) T, ⨆ jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * ‖u jM t‖ₑ

/-- Definitional expansion of `dyadicTargetENorm`. -/
lemma dyadicTargetENorm_def {d : ℕ} (T β ζ : ℝ) (u : ℕ → ℝ → L2Freq d) :
    dyadicTargetENorm T β ζ u =
      (⨆ t ∈ Icc (0 : ℝ) T,
          (∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ (2 * β)) * ‖u jM t‖ₑ ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2)) +
        ∫⁻ t in Ioc (0 : ℝ) T, ⨆ jM : ℕ,
          ENNReal.ofReal ((dyadicScale jM) ^ ζ) * ‖u jM t‖ₑ := by
  unfold dyadicTargetENorm; rfl

/-- Deterministic dyadic block profile
`a^{(ε)}_{N,Q,M} = 𝒢(N) N^{d/2 + ε} (Q^{d/2 + ε} + M^{d/2 + ε})`. -/
def blockProfile (d : ℕ) (gEnv : ℕ → ℝ) (eps : ℝ) (jN jQ jM : ℕ) : ℝ :=
  gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
    ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))

/-- Evaluation of `blockProfile`. -/
@[simp, grind =]
lemma blockProfile_apply (d : ℕ) (gEnv : ℕ → ℝ) (eps : ℝ) (jN jQ jM : ℕ) :
    blockProfile d gEnv eps jN jQ jM =
      gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
        ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) := by
  unfold blockProfile; rfl

/-- Deterministic Sobolev majorant `𝔖_H^{(ε)}(β, σ)`. -/
def sobolevMajorant (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps β σ : ℝ) : ℝ≥0∞ :=
  (∑' jM : ℕ,
    (ENNReal.ofReal ((dyadicScale jM) ^ β) *
      ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
        ENNReal.ofReal (blockProfile d gEnv eps p.1.1 p.1.2 jM *
          (dyadicScale p.1.2) ^ (-σ))) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)

/-- Definitional expansion of `sobolevMajorant`. -/
lemma sobolevMajorant_def (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps β σ : ℝ) :
    sobolevMajorant d adm gEnv eps β σ =
      (∑' jM : ℕ,
        (ENNReal.ofReal ((dyadicScale jM) ^ β) *
          ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
            ENNReal.ofReal (blockProfile d gEnv eps p.1.1 p.1.2 jM *
              (dyadicScale p.1.2) ^ (-σ))) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  unfold sobolevMajorant; rfl

/-- Deterministic Besov majorant `𝔖_B^{(ε)}(ζ, σ)`. -/
def besovMajorant (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps ζ σ : ℝ) : ℝ≥0∞ :=
  ∑' jM : ℕ,
    ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
      ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
        ENNReal.ofReal (blockProfile d gEnv eps p.1.1 p.1.2 jM *
          (dyadicScale p.1.2) ^ (-σ))

/-- Definitional expansion of `besovMajorant`. -/
lemma besovMajorant_def (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps ζ σ : ℝ) :
    besovMajorant d adm gEnv eps ζ σ =
      ∑' jM : ℕ,
        ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
          ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
            ENNReal.ofReal (blockProfile d gEnv eps p.1.1 p.1.2 jM *
              (dyadicScale p.1.2) ^ (-σ)) := by
  unfold besovMajorant; rfl

/-- Finite-shell Volterra operator
`(ℬ^∘_{Λ,ℱ} w)_M(t) = ∑_{(N,Q,M) ∈ ℱ} ∫_0^t B^∘_{Λ,N,Q,M}(t,s) w_Q(s) ds`. -/
def finiteShellVolterraOp {d : ℕ} (block : ℕ → ℕ → ℕ → ℝ → ℝ → (L2Freq d →L[ℝ] L2Freq d))
    (shell : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ → L2Freq d) (jM : ℕ) (t : ℝ) : L2Freq d :=
  ∑ tr ∈ shell with tr.2.2 = jM,
    ∫ s in Ioc (0 : ℝ) t, block tr.1 tr.2.1 jM t s (w tr.2.1 s)

/-- Evaluation of `finiteShellVolterraOp`. -/
@[simp, grind =]
lemma finiteShellVolterraOp_apply {d : ℕ}
    (block : ℕ → ℕ → ℕ → ℝ → ℝ → (L2Freq d →L[ℝ] L2Freq d))
    (shell : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ → L2Freq d) (jM : ℕ) (t : ℝ) :
    finiteShellVolterraOp block shell w jM t =
      ∑ tr ∈ shell with tr.2.2 = jM,
        ∫ s in Ioc (0 : ℝ) t, block tr.1 tr.2.1 jM t s (w tr.2.1 s) := by
  unfold finiteShellVolterraOp; rfl

end Papers.arxiv_2606_26065

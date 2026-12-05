module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.VecNotation

/-!
# Two-Strain Dengue Host–Vector Model (`arXiv:2601.07403`, Section 2)

This module defines the 14-dimensional state space `DengueState = EuclideanSpace ℝ (Fin 14)`,
the positive epidemiological parameter bundle `ModelParams`, the total human and vector
populations `humanPop` ($N$) and `vectorPop` ($M$), the deterministic ODE vector field
`vectorField` matching the 14-compartment system, the disease-free equilibrium `ModelParams.dfe`,
the basic reproduction number `ModelParams.R0`, the $\mathbb{Z}_2$ strain-exchange involution
`z2Swap`, and concrete baseline parameter instantiations from the manuscript's epidemiological
parameter table.

## Main declarations

- `Papers.arxiv_2601_07403.DengueState`, `Papers.arxiv_2601_07403.ofPi`,
  `Papers.arxiv_2601_07403.stateVec`: 14-dimensional Euclidean state space and compartment
  constructor.
- `Papers.arxiv_2601_07403.ModelParams`: epidemiological parameters
  $(\Lambda_N, \Lambda_M, \mu, \kappa, \alpha, \sigma, \gamma, \nu, \delta, \beta)$
  together with derived rates `γbar`, `νbar`, `δbar`, `αbar`, `R0Sq`, `R0`, and `dfe`.
- `Papers.arxiv_2601_07403.humanPop`, `Papers.arxiv_2601_07403.vectorPop`: total human and
  vector populations.
- `Papers.arxiv_2601_07403.vectorField`: right-hand side of the 14-compartment ODE system.
- `Papers.arxiv_2601_07403.z2Swap`, `Papers.arxiv_2601_07403.vectorField_z2Swap`:
  strain-exchange symmetry.
- `Papers.arxiv_2601_07403.baselineParams`, `Papers.arxiv_2601_07403.baselineParamsWithMort`,
  `Papers.arxiv_2601_07403.testPointP1`, `Papers.arxiv_2601_07403.backwardBifParams`:
  baseline parameter instances.

## Source correspondence

Corresponds to `twostrainbg.tex`:
- Section `\label{Sec:Model}` (`\eqref{Eq:Model}`, `\eqref{Eq:S}`–`\eqref{Eq:V12}`):
  `DengueState`, `ModelParams`, `humanPop`, `vectorPop`, `vectorField`.
- Section `\label{Subsec:DFE}` & `\label{Subsec:R0}`: `ModelParams.dfe`, `ModelParams.R0`,
  `vectorField_dfe_eq_zero`.
- Section `\label{Sec:NumSim}`, Table `\label{tab:params_values}`: `baselineParams`,
  `baselineParamsWithMort`, `testPointP1`, `backwardBifParams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07403

/-- Fourteen-dimensional Euclidean state space for the host–vector dengue model:
coordinates `0..9` represent human compartments
`(S, I₁, I₂, R₁, R₂, S₁, S₂, I₁₂, I₂₁, R)` and coordinates `10..13` represent vector
compartments `(U, V₁, V₂, V₁₂)`. -/
abbrev DengueState := EuclideanSpace ℝ (Fin 14)

/-- Embeds a `Fin 14 → ℝ` tuple into `DengueState`. -/
noncomputable def ofPi (f : Fin 14 → ℝ) : DengueState :=
  (EuclideanSpace.equiv (Fin 14) ℝ).symm f

/-- Coordinate evaluation of `ofPi`. -/
@[simp, grind =]
lemma ofPi_apply (f : Fin 14 → ℝ) (i : Fin 14) : ofPi f i = f i := rfl

/-- Constructs a `DengueState` from explicit values for the 14 compartments
`(S, I₁, I₂, R₁, R₂, S₁, S₂, I₁₂, I₂₁, R, U, V₁, V₂, V₁₂)`. -/
noncomputable def stateVec (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) : DengueState :=
  ofPi ![s, i1, i2, r1, r2, s1, s2, i12, i21, r, u, v1, v2, v12]

@[simp] lemma stateVec_0 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 0 = s := rfl
@[simp] lemma stateVec_1 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 1 = i1 := rfl
@[simp] lemma stateVec_2 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 2 = i2 := rfl
@[simp] lemma stateVec_3 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 3 = r1 := rfl
@[simp] lemma stateVec_4 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 4 = r2 := rfl
@[simp] lemma stateVec_5 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 5 = s1 := rfl
@[simp] lemma stateVec_6 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 6 = s2 := rfl
@[simp] lemma stateVec_7 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 7 = i12 := rfl
@[simp] lemma stateVec_8 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 8 = i21 := rfl
@[simp] lemma stateVec_9 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 9 = r := rfl
@[simp] lemma stateVec_10 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 10 = u := rfl
@[simp] lemma stateVec_11 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 11 = v1 := rfl
@[simp] lemma stateVec_12 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 12 = v2 := rfl
@[simp] lemma stateVec_13 (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 13 = v12 := rfl

/-- Total human population $N = S + I_1 + I_2 + R_1 + R_2 + S_1 + S_2 + I_{12} + I_{21} + R$. -/
def humanPop (x : DengueState) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9

/-- Total vector population $M = U + V_1 + V_2 + V_{12}$. -/
def vectorPop (x : DengueState) : ℝ :=
  x 10 + x 11 + x 12 + x 13

/-- Explicit formula for `humanPop` in terms of coordinates `0..9`. -/
lemma humanPop_def (x : DengueState) :
    humanPop x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 := rfl

/-- Explicit formula for `vectorPop` in terms of coordinates `10..13`. -/
lemma vectorPop_def (x : DengueState) :
    vectorPop x = x 10 + x 11 + x 12 + x 13 := rfl

@[simp] lemma humanPop_stateVec (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    humanPop (stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12) =
      s + i1 + i2 + r1 + r2 + s1 + s2 + i12 + i21 + r := by
  simp [humanPop]

@[simp] lemma vectorPop_stateVec (s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12 : ℝ) :
    vectorPop (stateVec s i1 i2 r1 r2 s1 s2 i12 i21 r u v1 v2 v12) =
      u + v1 + v2 + v12 := by
  simp [vectorPop]

/-- Non-negativity of `humanPop` when every coordinate is non-negative. -/
lemma humanPop_nonneg {x : DengueState} (hx : ∀ i, 0 ≤ x i) : 0 ≤ humanPop x := by
  unfold humanPop
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  have h5 := hx 5; have h6 := hx 6; have h7 := hx 7; have h8 := hx 8; have h9 := hx 9
  linarith

/-- Non-negativity of `vectorPop` when every coordinate is non-negative. -/
lemma vectorPop_nonneg {x : DengueState} (hx : ∀ i, 0 ≤ x i) : 0 ≤ vectorPop x := by
  unfold vectorPop
  have h10 := hx 10; have h11 := hx 11; have h12 := hx 12; have h13 := hx 13
  linarith

/-- Smoothness of `humanPop` on `DengueState`. -/
lemma contDiff_humanPop : ContDiff ℝ ⊤ humanPop := by
  have hcoord : ∀ j : Fin 14, ContDiff ℝ ⊤ (fun x : DengueState ↦ x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  unfold humanPop
  fun_prop

/-- Smoothness of `vectorPop` on `DengueState`. -/
lemma contDiff_vectorPop : ContDiff ℝ ⊤ vectorPop := by
  have hcoord : ∀ j : Fin 14, ContDiff ℝ ⊤ (fun x : DengueState ↦ x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  unfold vectorPop
  fun_prop

/-- Epidemiological parameters of the two-strain dengue host–vector model. -/
@[ext]
structure ModelParams where
  /-- Human recruitment rate $\Lambda_N > 0$. -/
  ΛN : ℝ
  /-- Vector recruitment rate $\Lambda_M > 0$. -/
  ΛM : ℝ
  /-- Human natural death rate $\mu > 0$. -/
  μ : ℝ
  /-- Vector natural death rate $\kappa > 0$. -/
  κ : ℝ
  /-- Primary infection rate $\alpha > 0$. -/
  α : ℝ
  /-- Secondary infection rate $\sigma > 0$. -/
  σ : ℝ
  /-- Human recovery rate $\gamma > 0$. -/
  γ : ℝ
  /-- Rate of loss of temporary cross-immunity $\nu > 0$. -/
  ν : ℝ
  /-- Disease-induced mortality rate in secondary infections $\delta \ge 0$. -/
  δ : ℝ
  /-- Human-to-vector transmission rate $\beta > 0$. -/
  β : ℝ
  ΛN_pos : 0 < ΛN
  ΛM_pos : 0 < ΛM
  μ_pos : 0 < μ
  κ_pos : 0 < κ
  α_pos : 0 < α
  σ_pos : 0 < σ
  γ_pos : 0 < γ
  ν_pos : 0 < ν
  δ_nonneg : 0 ≤ δ
  β_pos : 0 < β

namespace ModelParams

variable (p : ModelParams)

/-- Combined primary removal rate $\bar{\gamma} = \gamma + \mu$. -/
def γbar : ℝ := p.γ + p.μ

/-- Combined temporary-immunity removal rate $\bar{\nu} = \nu + \mu$. -/
def νbar : ℝ := p.ν + p.μ

/-- Combined secondary removal rate $\bar{\delta} = \gamma + \mu + \delta$. -/
def δbar : ℝ := p.γ + p.μ + p.δ

/-- Combined primary-transmission and natural-death rate $\bar{\alpha} = \alpha + \mu$. -/
def αbar : ℝ := p.α + p.μ

@[simp] lemma γbar_def : p.γbar = p.γ + p.μ := rfl
@[simp] lemma νbar_def : p.νbar = p.ν + p.μ := rfl
@[simp] lemma δbar_def : p.δbar = p.γ + p.μ + p.δ := rfl
@[simp] lemma αbar_def : p.αbar = p.α + p.μ := rfl

lemma γbar_pos : 0 < p.γbar := add_pos p.γ_pos p.μ_pos
lemma νbar_pos : 0 < p.νbar := add_pos p.ν_pos p.μ_pos
lemma δbar_pos : 0 < p.δbar := add_pos_of_pos_of_nonneg (add_pos p.γ_pos p.μ_pos) p.δ_nonneg
lemma αbar_pos : 0 < p.αbar := add_pos p.α_pos p.μ_pos

/-- Disease-free susceptible human population $S^* = \Lambda_N / \mu$. -/
noncomputable def dfeS : ℝ := p.ΛN / p.μ

/-- Disease-free susceptible vector population $U^* = \Lambda_M / \kappa$. -/
noncomputable def dfeU : ℝ := p.ΛM / p.κ

lemma dfeS_def : p.dfeS = p.ΛN / p.μ := rfl
lemma dfeU_def : p.dfeU = p.ΛM / p.κ := rfl

lemma dfeS_pos : 0 < p.dfeS := div_pos p.ΛN_pos p.μ_pos
lemma dfeU_pos : 0 < p.dfeU := div_pos p.ΛM_pos p.κ_pos

/-- Squared basic reproduction number
$\mathcal{R}_0^2 = \frac{\alpha \beta}{\kappa (\gamma + \mu)}$. -/
noncomputable def R0Sq : ℝ := (p.α * p.β) / (p.κ * p.γbar)

/-- Basic reproduction number
$\mathcal{R}_0 = \sqrt{\frac{\alpha \beta}{\kappa (\gamma + \mu)}}$. -/
noncomputable def R0 : ℝ := Real.sqrt p.R0Sq

lemma R0Sq_def : p.R0Sq = (p.α * p.β) / (p.κ * p.γbar) := rfl
lemma R0_def : p.R0 = Real.sqrt p.R0Sq := rfl

lemma R0Sq_pos : 0 < p.R0Sq :=
  div_pos (mul_pos p.α_pos p.β_pos) (mul_pos p.κ_pos p.γbar_pos)

lemma R0_pos : 0 < p.R0 := Real.sqrt_pos.2 p.R0Sq_pos

@[simp]
lemma R0_sq : p.R0 ^ 2 = p.R0Sq := Real.sq_sqrt p.R0Sq_pos.le

lemma R0_lt_one_iff : p.R0 < 1 ↔ p.α * p.β < p.κ * p.γbar := by
  rw [R0_def, Real.sqrt_lt' one_pos, one_pow, R0Sq_def,
    div_lt_one (mul_pos p.κ_pos p.γbar_pos)]

lemma one_lt_R0_iff : 1 < p.R0 ↔ p.κ * p.γbar < p.α * p.β := by
  rw [R0_def, Real.lt_sqrt zero_le_one, one_pow, R0Sq_def,
    one_lt_div (mul_pos p.κ_pos p.γbar_pos)]

lemma R0_eq_one_iff : p.R0 = 1 ↔ p.α * p.β = p.κ * p.γbar := by
  rw [R0_def, Real.sqrt_eq_iff_eq_sq p.R0Sq_pos.le zero_le_one, one_pow, R0Sq_def,
    div_eq_one_iff_eq (mul_pos p.κ_pos p.γbar_pos).ne']

/-- Disease-free equilibrium $E_0 = (S^*, 0, \dots, 0, U^*, 0, 0, 0)$. -/
noncomputable def dfe : DengueState :=
  stateVec p.dfeS 0 0 0 0 0 0 0 0 0 p.dfeU 0 0 0

@[simp] lemma dfe_0 : p.dfe 0 = p.dfeS := rfl
@[simp] lemma dfe_1 : p.dfe 1 = 0 := rfl
@[simp] lemma dfe_2 : p.dfe 2 = 0 := rfl
@[simp] lemma dfe_3 : p.dfe 3 = 0 := rfl
@[simp] lemma dfe_4 : p.dfe 4 = 0 := rfl
@[simp] lemma dfe_5 : p.dfe 5 = 0 := rfl
@[simp] lemma dfe_6 : p.dfe 6 = 0 := rfl
@[simp] lemma dfe_7 : p.dfe 7 = 0 := rfl
@[simp] lemma dfe_8 : p.dfe 8 = 0 := rfl
@[simp] lemma dfe_9 : p.dfe 9 = 0 := rfl
@[simp] lemma dfe_10 : p.dfe 10 = p.dfeU := rfl
@[simp] lemma dfe_11 : p.dfe 11 = 0 := rfl
@[simp] lemma dfe_12 : p.dfe 12 = 0 := rfl
@[simp] lemma dfe_13 : p.dfe 13 = 0 := rfl

@[simp]
lemma humanPop_dfe : humanPop p.dfe = p.dfeS := by
  simp [dfe]

@[simp]
lemma vectorPop_dfe : vectorPop p.dfe = p.dfeU := by
  simp [dfe]

/-- Replaces the primary infection rate $\alpha$ while keeping all other parameters fixed. -/
def withAlpha (α' : ℝ) (hα' : 0 < α') : ModelParams :=
  { p with α := α', α_pos := hα' }

/-- Replaces the secondary infection rate $\sigma$ while keeping all other parameters fixed. -/
def withSigma (σ' : ℝ) (hσ' : 0 < σ') : ModelParams :=
  { p with σ := σ', σ_pos := hσ' }

@[simp] lemma withAlpha_ΛN (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').ΛN = p.ΛN := rfl
@[simp] lemma withAlpha_ΛM (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').ΛM = p.ΛM := rfl
@[simp] lemma withAlpha_μ (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').μ = p.μ := rfl
@[simp] lemma withAlpha_κ (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').κ = p.κ := rfl
@[simp] lemma withAlpha_α (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').α = α' := rfl
@[simp] lemma withAlpha_σ (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').σ = p.σ := rfl
@[simp] lemma withAlpha_γ (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').γ = p.γ := rfl
@[simp] lemma withAlpha_ν (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').ν = p.ν := rfl
@[simp] lemma withAlpha_δ (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').δ = p.δ := rfl
@[simp] lemma withAlpha_β (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').β = p.β := rfl
@[simp] lemma withAlpha_γbar (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').γbar = p.γbar := rfl
@[simp] lemma withAlpha_νbar (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').νbar = p.νbar := rfl
@[simp] lemma withAlpha_δbar (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').δbar = p.δbar := rfl
@[simp] lemma withAlpha_dfeS (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').dfeS = p.dfeS := rfl
@[simp] lemma withAlpha_dfeU (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').dfeU = p.dfeU := rfl
@[simp] lemma withAlpha_dfe (α' : ℝ) (hα' : 0 < α') : (p.withAlpha α' hα').dfe = p.dfe := rfl

@[simp] lemma withSigma_ΛN (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').ΛN = p.ΛN := rfl
@[simp] lemma withSigma_ΛM (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').ΛM = p.ΛM := rfl
@[simp] lemma withSigma_μ (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').μ = p.μ := rfl
@[simp] lemma withSigma_κ (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').κ = p.κ := rfl
@[simp] lemma withSigma_α (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').α = p.α := rfl
@[simp] lemma withSigma_σ (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').σ = σ' := rfl
@[simp] lemma withSigma_γ (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').γ = p.γ := rfl
@[simp] lemma withSigma_ν (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').ν = p.ν := rfl
@[simp] lemma withSigma_δ (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').δ = p.δ := rfl
@[simp] lemma withSigma_β (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').β = p.β := rfl
@[simp] lemma withSigma_γbar (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').γbar = p.γbar := rfl
@[simp] lemma withSigma_νbar (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').νbar = p.νbar := rfl
@[simp] lemma withSigma_δbar (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').δbar = p.δbar := rfl
@[simp] lemma withSigma_dfeS (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').dfeS = p.dfeS := rfl
@[simp] lemma withSigma_dfeU (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').dfeU = p.dfeU := rfl
@[simp] lemma withSigma_dfe (σ' : ℝ) (hσ' : 0 < σ') : (p.withSigma σ' hσ').dfe = p.dfe := rfl

end ModelParams

/-- Right-hand side of the 14-compartment two-strain dengue ODE system. -/
noncomputable def vectorField (p : ModelParams) (x : DengueState) : DengueState :=
  let n := humanPop x
  let m := vectorPop x
  stateVec
    (p.ΛN - (p.α / m) * x 0 * (x 11 + x 12 + 2 * x 13) - p.μ * x 0)
    ((p.α / m) * x 0 * (x 11 + x 13) - p.γbar * x 1)
    ((p.α / m) * x 0 * (x 12 + x 13) - p.γbar * x 2)
    (p.γ * x 1 - p.νbar * x 3)
    (p.γ * x 2 - p.νbar * x 4)
    (p.ν * x 3 - (p.σ / m) * x 5 * (x 12 + x 13) - p.μ * x 5)
    (p.ν * x 4 - (p.σ / m) * x 6 * (x 11 + x 13) - p.μ * x 6)
    ((p.σ / m) * x 5 * (x 12 + x 13) - p.δbar * x 7)
    ((p.σ / m) * x 6 * (x 11 + x 13) - p.δbar * x 8)
    (p.γ * (x 7 + x 8) - p.μ * x 9)
    (p.ΛM - (p.β / n) * x 10 * (x 1 + x 2 + x 7 + x 8) - p.κ * x 10)
    ((p.β / n) * x 10 * (x 1 + x 8) - (p.β / n) * x 11 * (x 2 + x 7) - p.κ * x 11)
    ((p.β / n) * x 10 * (x 2 + x 7) - (p.β / n) * x 12 * (x 1 + x 8) - p.κ * x 12)
    ((p.β / n) * x 11 * (x 2 + x 7) + (p.β / n) * x 12 * (x 1 + x 8) - p.κ * x 13)

@[simp] lemma vectorField_0 (p : ModelParams) (x : DengueState) :
    vectorField p x 0 =
      p.ΛN - (p.α / vectorPop x) * x 0 * (x 11 + x 12 + 2 * x 13) - p.μ * x 0 := rfl

@[simp] lemma vectorField_1 (p : ModelParams) (x : DengueState) :
    vectorField p x 1 =
      (p.α / vectorPop x) * x 0 * (x 11 + x 13) - p.γbar * x 1 := rfl

@[simp] lemma vectorField_2 (p : ModelParams) (x : DengueState) :
    vectorField p x 2 =
      (p.α / vectorPop x) * x 0 * (x 12 + x 13) - p.γbar * x 2 := rfl

@[simp] lemma vectorField_3 (p : ModelParams) (x : DengueState) :
    vectorField p x 3 = p.γ * x 1 - p.νbar * x 3 := rfl

@[simp] lemma vectorField_4 (p : ModelParams) (x : DengueState) :
    vectorField p x 4 = p.γ * x 2 - p.νbar * x 4 := rfl

@[simp] lemma vectorField_5 (p : ModelParams) (x : DengueState) :
    vectorField p x 5 =
      p.ν * x 3 - (p.σ / vectorPop x) * x 5 * (x 12 + x 13) - p.μ * x 5 := rfl

@[simp] lemma vectorField_6 (p : ModelParams) (x : DengueState) :
    vectorField p x 6 =
      p.ν * x 4 - (p.σ / vectorPop x) * x 6 * (x 11 + x 13) - p.μ * x 6 := rfl

@[simp] lemma vectorField_7 (p : ModelParams) (x : DengueState) :
    vectorField p x 7 =
      (p.σ / vectorPop x) * x 5 * (x 12 + x 13) - p.δbar * x 7 := rfl

@[simp] lemma vectorField_8 (p : ModelParams) (x : DengueState) :
    vectorField p x 8 =
      (p.σ / vectorPop x) * x 6 * (x 11 + x 13) - p.δbar * x 8 := rfl

@[simp] lemma vectorField_9 (p : ModelParams) (x : DengueState) :
    vectorField p x 9 = p.γ * (x 7 + x 8) - p.μ * x 9 := rfl

@[simp] lemma vectorField_10 (p : ModelParams) (x : DengueState) :
    vectorField p x 10 =
      p.ΛM - (p.β / humanPop x) * x 10 * (x 1 + x 2 + x 7 + x 8) - p.κ * x 10 := rfl

@[simp] lemma vectorField_11 (p : ModelParams) (x : DengueState) :
    vectorField p x 11 =
      (p.β / humanPop x) * x 10 * (x 1 + x 8) -
        (p.β / humanPop x) * x 11 * (x 2 + x 7) - p.κ * x 11 := rfl

@[simp] lemma vectorField_12 (p : ModelParams) (x : DengueState) :
    vectorField p x 12 =
      (p.β / humanPop x) * x 10 * (x 2 + x 7) -
        (p.β / humanPop x) * x 12 * (x 1 + x 8) - p.κ * x 12 := rfl

@[simp] lemma vectorField_13 (p : ModelParams) (x : DengueState) :
    vectorField p x 13 =
      (p.β / humanPop x) * x 11 * (x 2 + x 7) +
        (p.β / humanPop x) * x 12 * (x 1 + x 8) - p.κ * x 13 := rfl

/-- Total human population balance along `vectorField`:
$\sum_{i=0}^9 F_i(x) = \Lambda_N - \mu N(x) - \delta (I_{12} + I_{21})$. -/
lemma humanPop_vectorField (p : ModelParams) (x : DengueState) :
    humanPop (vectorField p x) = p.ΛN - p.μ * humanPop x - p.δ * (x 7 + x 8) := by
  simp only [humanPop_def, vectorField_0, vectorField_1, vectorField_2, vectorField_3,
    vectorField_4, vectorField_5, vectorField_6, vectorField_7, vectorField_8, vectorField_9,
    ModelParams.γbar_def, ModelParams.νbar_def, ModelParams.δbar_def]
  ring

/-- Total vector population balance along `vectorField`:
$\sum_{i=10}^{13} F_i(x) = \Lambda_M - \kappa M(x)$. -/
lemma vectorPop_vectorField (p : ModelParams) (x : DengueState) :
    vectorPop (vectorField p x) = p.ΛM - p.κ * vectorPop x := by
  simp only [vectorPop_def, vectorField_10, vectorField_11, vectorField_12, vectorField_13]
  ring

/-- The disease-free equilibrium `p.dfe` is a zero of `vectorField p`. -/
theorem vectorField_dfe_eq_zero (p : ModelParams) : vectorField p p.dfe = 0 := by
  ext i
  have hS : p.ΛN - p.μ * p.dfeS = 0 := by
    rw [ModelParams.dfeS_def, mul_div_cancel₀ _ p.μ_pos.ne', sub_self]
  have hU : p.ΛM - p.κ * p.dfeU = 0 := by
    rw [ModelParams.dfeU_def, mul_div_cancel₀ _ p.κ_pos.ne', sub_self]
  fin_cases i <;> simp [hS, hU]

/-- `vectorField p` is smooth ($C^\infty$) on the open set where `humanPop x ≠ 0` and
`vectorPop x ≠ 0`. -/
theorem contDiffOn_vectorField (p : ModelParams) :
    ContDiffOn ℝ ⊤ (vectorField p) {x | humanPop x ≠ 0 ∧ vectorPop x ≠ 0} := by
  have hcoord : ∀ j : Fin 14, ContDiffOn ℝ ⊤ (fun x : DengueState ↦ x j)
      {x | humanPop x ≠ 0 ∧ vectorPop x ≠ 0} := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
  have hN : ContDiffOn ℝ ⊤ humanPop {x | humanPop x ≠ 0 ∧ vectorPop x ≠ 0} :=
    contDiff_humanPop.contDiffOn
  have hM : ContDiffOn ℝ ⊤ vectorPop {x | humanPop x ≠ 0 ∧ vectorPop x ≠ 0} :=
    contDiff_vectorPop.contDiffOn
  have hN_ne : ∀ x ∈ {x : DengueState | humanPop x ≠ 0 ∧ vectorPop x ≠ 0}, humanPop x ≠ 0 :=
    fun _ hx ↦ hx.1
  have hM_ne : ∀ x ∈ {x : DengueState | humanPop x ≠ 0 ∧ vectorPop x ≠ 0}, vectorPop x ≠ 0 :=
    fun _ hx ↦ hx.2
  have hcomp : ContDiffOn ℝ ⊤ (fun x : DengueState ↦ fun i : Fin 14 ↦ vectorField p x i)
      {x | humanPop x ≠ 0 ∧ vectorPop x ≠ 0} := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · simpa [vectorField_0] using
        ((contDiffOn_const.sub (((contDiffOn_const.div hM hM_ne).mul (hcoord 0)).mul
          (((hcoord 11).add (hcoord 12)).add (contDiffOn_const.mul (hcoord 13))))).sub
          (contDiffOn_const.mul (hcoord 0)))
    · simpa [vectorField_1] using
        (((contDiffOn_const.div hM hM_ne).mul (hcoord 0)).mul ((hcoord 11).add (hcoord 13))).sub
          (contDiffOn_const.mul (hcoord 1))
    · simpa [vectorField_2] using
        (((contDiffOn_const.div hM hM_ne).mul (hcoord 0)).mul ((hcoord 12).add (hcoord 13))).sub
          (contDiffOn_const.mul (hcoord 2))
    · simpa [vectorField_3] using
        (contDiffOn_const.mul (hcoord 1)).sub (contDiffOn_const.mul (hcoord 3))
    · simpa [vectorField_4] using
        (contDiffOn_const.mul (hcoord 2)).sub (contDiffOn_const.mul (hcoord 4))
    · simpa [vectorField_5] using
        (((contDiffOn_const.mul (hcoord 3)).sub
          (((contDiffOn_const.div hM hM_ne).mul (hcoord 5)).mul
            ((hcoord 12).add (hcoord 13)))).sub
          (contDiffOn_const.mul (hcoord 5)))
    · simpa [vectorField_6] using
        (((contDiffOn_const.mul (hcoord 4)).sub
          (((contDiffOn_const.div hM hM_ne).mul (hcoord 6)).mul
            ((hcoord 11).add (hcoord 13)))).sub
          (contDiffOn_const.mul (hcoord 6)))
    · simpa [vectorField_7] using
        (((contDiffOn_const.div hM hM_ne).mul (hcoord 5)).mul ((hcoord 12).add (hcoord 13))).sub
          (contDiffOn_const.mul (hcoord 7))
    · simpa [vectorField_8] using
        (((contDiffOn_const.div hM hM_ne).mul (hcoord 6)).mul ((hcoord 11).add (hcoord 13))).sub
          (contDiffOn_const.mul (hcoord 8))
    · simpa [vectorField_9] using
        (contDiffOn_const.mul ((hcoord 7).add (hcoord 8))).sub (contDiffOn_const.mul (hcoord 9))
    · simpa [vectorField_10] using
        ((contDiffOn_const.sub (((contDiffOn_const.div hN hN_ne).mul (hcoord 10)).mul
          ((((hcoord 1).add (hcoord 2)).add (hcoord 7)).add (hcoord 8)))).sub
          (contDiffOn_const.mul (hcoord 10)))
    · simpa [vectorField_11] using
        ((((contDiffOn_const.div hN hN_ne).mul (hcoord 10)).mul ((hcoord 1).add (hcoord 8))).sub
          (((contDiffOn_const.div hN hN_ne).mul (hcoord 11)).mul
            ((hcoord 2).add (hcoord 7)))).sub
          (contDiffOn_const.mul (hcoord 11))
    · simpa [vectorField_12] using
        ((((contDiffOn_const.div hN hN_ne).mul (hcoord 10)).mul ((hcoord 2).add (hcoord 7))).sub
          (((contDiffOn_const.div hN hN_ne).mul (hcoord 12)).mul
            ((hcoord 1).add (hcoord 8)))).sub
          (contDiffOn_const.mul (hcoord 12))
    · simpa [vectorField_13] using
        ((((contDiffOn_const.div hN hN_ne).mul (hcoord 11)).mul ((hcoord 2).add (hcoord 7))).add
          (((contDiffOn_const.div hN hN_ne).mul (hcoord 12)).mul
            ((hcoord 1).add (hcoord 8)))).sub
          (contDiffOn_const.mul (hcoord 13))
  exact (EuclideanSpace.equiv (Fin 14) ℝ).symm.contDiff.comp_contDiffOn hcomp

/-- Strain-exchange involution $\mathcal{S}$ swapping strains $1$ and $2$:
$(I_1, R_1, S_1, I_{12}, V_1) \leftrightarrow (I_2, R_2, S_2, I_{21}, V_2)$. -/
noncomputable def z2Swap (x : DengueState) : DengueState :=
  stateVec (x 0) (x 2) (x 1) (x 4) (x 3) (x 6) (x 5) (x 8) (x 7) (x 9)
    (x 10) (x 12) (x 11) (x 13)

@[simp] lemma z2Swap_0 (x : DengueState) : z2Swap x 0 = x 0 := rfl
@[simp] lemma z2Swap_1 (x : DengueState) : z2Swap x 1 = x 2 := rfl
@[simp] lemma z2Swap_2 (x : DengueState) : z2Swap x 2 = x 1 := rfl
@[simp] lemma z2Swap_3 (x : DengueState) : z2Swap x 3 = x 4 := rfl
@[simp] lemma z2Swap_4 (x : DengueState) : z2Swap x 4 = x 3 := rfl
@[simp] lemma z2Swap_5 (x : DengueState) : z2Swap x 5 = x 6 := rfl
@[simp] lemma z2Swap_6 (x : DengueState) : z2Swap x 6 = x 5 := rfl
@[simp] lemma z2Swap_7 (x : DengueState) : z2Swap x 7 = x 8 := rfl
@[simp] lemma z2Swap_8 (x : DengueState) : z2Swap x 8 = x 7 := rfl
@[simp] lemma z2Swap_9 (x : DengueState) : z2Swap x 9 = x 9 := rfl
@[simp] lemma z2Swap_10 (x : DengueState) : z2Swap x 10 = x 10 := rfl
@[simp] lemma z2Swap_11 (x : DengueState) : z2Swap x 11 = x 12 := rfl
@[simp] lemma z2Swap_12 (x : DengueState) : z2Swap x 12 = x 11 := rfl
@[simp] lemma z2Swap_13 (x : DengueState) : z2Swap x 13 = x 13 := rfl

@[simp]
lemma z2Swap_z2Swap (x : DengueState) : z2Swap (z2Swap x) = x := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma humanPop_z2Swap (x : DengueState) : humanPop (z2Swap x) = humanPop x := by
  simp only [humanPop_def, z2Swap_0, z2Swap_1, z2Swap_2, z2Swap_3, z2Swap_4,
    z2Swap_5, z2Swap_6, z2Swap_7, z2Swap_8, z2Swap_9]
  ring

@[simp]
lemma vectorPop_z2Swap (x : DengueState) : vectorPop (z2Swap x) = vectorPop x := by
  simp only [vectorPop_def, z2Swap_10, z2Swap_11, z2Swap_12, z2Swap_13]
  ring

/-- The two-strain ODE vector field is equivariant under the strain-exchange symmetry `z2Swap`. -/
theorem vectorField_z2Swap (p : ModelParams) (x : DengueState) :
    vectorField p (z2Swap x) = z2Swap (vectorField p x) := by
  ext i
  fin_cases i <;> dsimp <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring

/-- Baseline epidemiological parameters from Table `tab:params_values` with $\delta = 0$
and $\sigma = 0.45$ (constant human population, per-month units). -/
def baselineParams : ModelParams where
  ΛN := 12.8
  ΛM := 100000
  μ := 0.00128
  κ := 1
  α := 0.39
  σ := 0.45
  γ := 2.0
  ν := 0.111
  δ := 0
  β := 6
  ΛN_pos := by norm_num
  ΛM_pos := by norm_num
  μ_pos := by norm_num
  κ_pos := by norm_num
  α_pos := by norm_num
  σ_pos := by norm_num
  γ_pos := by norm_num
  ν_pos := by norm_num
  δ_nonneg := by norm_num
  β_pos := by norm_num

/-- Baseline parameters from Table `tab:params_values` including secondary disease-induced
mortality $\delta = 0.01$ and $\sigma = 0.45$. -/
def baselineParamsWithMort : ModelParams :=
  { baselineParams with δ := 0.01, δ_nonneg := by norm_num }

/-- Test point `P1` from Section 4 with primary transmission rate $\alpha = 0.15$. -/
def testPointP1 : ModelParams :=
  baselineParams.withAlpha 0.15 (by norm_num)

/-- ADE parameter point from the Table `tab:params_values` range with $\sigma = 0.8$
and $\alpha = 0.332 < \alpha^*$ exhibiting backward bifurcation. -/
def backwardBifParams : ModelParams :=
  (baselineParamsWithMort.withSigma 0.8 (by norm_num)).withAlpha 0.332 (by norm_num)

lemma baselineParams_eq :
    baselineParams.ΛN = 12.8 ∧ baselineParams.ΛM = 100000 ∧ baselineParams.μ = 0.00128 ∧
      baselineParams.κ = 1 ∧ baselineParams.α = 0.39 ∧ baselineParams.σ = 0.45 ∧
      baselineParams.γ = 2.0 ∧ baselineParams.ν = 0.111 ∧ baselineParams.δ = 0 ∧
      baselineParams.β = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma baselineParamsWithMort_eq :
    baselineParamsWithMort.ΛN = 12.8 ∧ baselineParamsWithMort.ΛM = 100000 ∧
      baselineParamsWithMort.μ = 0.00128 ∧ baselineParamsWithMort.κ = 1 ∧
      baselineParamsWithMort.α = 0.39 ∧ baselineParamsWithMort.σ = 0.45 ∧
      baselineParamsWithMort.γ = 2.0 ∧ baselineParamsWithMort.ν = 0.111 ∧
      baselineParamsWithMort.δ = 0.01 ∧ baselineParamsWithMort.β = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma testPointP1_def :
    testPointP1 = baselineParams.withAlpha 0.15 (by norm_num) := rfl

lemma backwardBifParams_def :
    backwardBifParams =
      (baselineParamsWithMort.withSigma 0.8 (by norm_num)).withAlpha 0.332 (by norm_num) := rfl

end Papers.arxiv_2601_07403

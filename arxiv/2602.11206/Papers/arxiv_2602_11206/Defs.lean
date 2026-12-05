module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Marie Antonio Miñoza, "UltraLIF: Fully
   Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra",
   arXiv:2602.11206 (v1), https://arxiv.org/abs/2602.11206v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for UltraLIF and UltraDLIF Spiking Neural Networks

Defines the max-plus and ultradiscretization operators, temperature-scaled log-sum-exp (`LSE_ε`),
softmax, softplus, temperature-scaled logistic sigmoid, Heaviside threshold, temporal UltraLIF
and classical LIF neuron dynamics, spatial UltraDLIF and max-plus diffusion dynamics, multi-layer
feedforward spike-rate readouts, and relative synaptic operation (SOP) energy objectives.

## Main declarations

- `Papers.arxiv_2602_11206.maxPlusAdd`, `maxPlusMul`, `ultradiscretizeMap`,
  `invUltradiscretizeMap`, `softMaxPlus`: max-plus operations and ultradiscretization maps.
- `Papers.arxiv_2602_11206.lseTemp`, `lseFin`, `softmaxTemp`, `softmaxFin`,
  `softplusTemp`, `relu`: temperature-scaled log-sum-exp, softmax, softplus, and ReLU.
- `Papers.arxiv_2602_11206.heaviside`, `sigmoidTemp`, `lifDiscreteStep`,
  `diffusionDiscreteStep`, `spatialMaxStep`: spike activations and discretized source stencils.
- `Papers.arxiv_2602_11206.ultralifPreVoltage`, `ultralifSpike`, `ultralifNextVoltage`,
  `ultralifTrajectory`, `ultralifSpikeSeq`, `lifPreVoltage`, `lifSpike`, `lifNextVoltage`,
  `lifTrajectory`, `lifSpikeSeq`: temporal UltraLIF and classical LIF neuron dynamics.
- `Papers.arxiv_2602_11206.circLeft`, `circRight`, `spatialTriple`, `ultradlifPreVoltage`,
  `ultradlifSpike`, `ultradlifNextVoltage`, `ultradlifTrajectory`, `ultradlifSpikeSeq`,
  `maxPlusDiffusionPreVoltage`, `maxPlusDiffusionNextVoltage`, `maxPlusDiffusionTrajectory`,
  `maxPlusDiffusionSpikeSeq`: spatial UltraDLIF and max-plus diffusion dynamics.
- `Papers.arxiv_2602_11206.affineLayerCurrent`, `feedforwardLayerStep`, `meanSpikeRate`,
  `singleLayerReadout`, `relativeSOPCount`, `sparsityRegularizedLoss`: network architecture and
  energy-regularized loss definitions.

## Source correspondence

Compiled source: `main_arxiv.tex` (`arXiv:2602.11206v1`):
- Section 3.1: `maxPlusAdd`, `maxPlusMul` (and `MaxTropical (WithBot ℝ)`).
- Section 3.2: `lseTemp`, `lseFin`,
  `softmaxTemp`, `softmaxFin`.
- Section 4.1:
  `ultradiscretizeMap`, `invUltradiscretizeMap`, `softMaxPlus`, `lifDiscreteStep`,
  `diffusionDiscreteStep`, `spatialMaxStep`.
- Section 4.2: `heaviside`, `sigmoidTemp`,
  `ultralifPreVoltage`, `ultralifSpike`, `ultralifNextVoltage`, `ultralifTrajectory`,
  `ultralifSpikeSeq`, `lifPreVoltage`, `lifSpike`, `lifNextVoltage`, `lifTrajectory`,
  `lifSpikeSeq`, `circLeft`, `circRight`, `spatialTriple`, `ultradlifPreVoltage`, `ultradlifSpike`,
  `ultradlifNextVoltage`, `ultradlifTrajectory`, `ultradlifSpikeSeq`,
  `maxPlusDiffusionPreVoltage`, `maxPlusDiffusionNextVoltage`, `maxPlusDiffusionTrajectory`,
  `maxPlusDiffusionSpikeSeq`.
- Section 4.3 & Appendix D:
  `affineLayerCurrent`, `feedforwardLayerStep`, `meanSpikeRate`, `singleLayerReadout`,
  `relativeSOPCount`, `sparsityRegularizedLoss`.
- Appendix B: `softplusTemp`, `relu`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11206

/-! ### Max-plus operations and ultradiscretization maps -/

/-- Tropical addition `a ⊕ b = max a b` on `ℝ`. -/
def maxPlusAdd (a b : ℝ) : ℝ := max a b
lemma maxPlusAdd_def (a b : ℝ) : maxPlusAdd a b = max a b := rfl

/-- Tropical multiplication `a ⊙ b = a + b` on `ℝ`. -/
def maxPlusMul (a b : ℝ) : ℝ := a + b
lemma maxPlusMul_def (a b : ℝ) : maxPlusMul a b = a + b := rfl

/-- The ultradiscretization map `D_ε(x) = ε * log x` sending `(0, ∞)` to `ℝ` for `ε > 0`. -/
noncomputable def ultradiscretizeMap (ε x : ℝ) : ℝ := ε * Real.log x
lemma ultradiscretizeMap_def (ε x : ℝ) : ultradiscretizeMap ε x = ε * Real.log x := rfl

/-- The inverse ultradiscretization map `X ↦ exp (X / ε)` sending `ℝ` to `(0, ∞)` for `ε > 0`. -/
noncomputable def invUltradiscretizeMap (ε X : ℝ) : ℝ := Real.exp (X / ε)
lemma invUltradiscretizeMap_def (ε X : ℝ) : invUltradiscretizeMap ε X = Real.exp (X / ε) := rfl

/-- Temperature-smoothed tropical addition `a ⊕_ε b = ε * log (exp (a / ε) + exp (b / ε))`. -/
noncomputable def softMaxPlus (ε a b : ℝ) : ℝ :=
  ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))
lemma softMaxPlus_def (ε a b : ℝ) :
    softMaxPlus ε a b = ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)) := rfl

/-! ### Temperature-scaled log-sum-exp, softmax, softplus, and ReLU -/

/-- Temperature-scaled log-sum-exp `LSE_ε(x) = ε * log (∑ i ∈ s, exp (x i / ε))`. -/
noncomputable def lseTemp {ι : Type*} (s : Finset ι) (ε : ℝ) (x : ι → ℝ) : ℝ :=
  ε * s.logSumExp (fun i ↦ x i / ε)
lemma lseTemp_def {ι : Type*} (s : Finset ι) (ε : ℝ) (x : ι → ℝ) :
    lseTemp s ε x = ε * s.logSumExp (fun i ↦ x i / ε) := rfl

/-- Temperature-scaled log-sum-exp on `Fin n → ℝ`. -/
noncomputable def lseFin {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  lseTemp Finset.univ ε x
lemma lseFin_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    lseFin ε x = lseTemp Finset.univ ε x := rfl

/-- Temperature-scaled softmax `softmax(x / ε)_i = exp (x i / ε) / ∑ j ∈ s, exp (x j / ε)`. -/
noncomputable def softmaxTemp {ι : Type*} (s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  s.softmax (fun j ↦ x j / ε) i
lemma softmaxTemp_def {ι : Type*} (s : Finset ι) (ε : ℝ) (x : ι → ℝ) (i : ι) :
    softmaxTemp s ε x i = s.softmax (fun j ↦ x j / ε) i := rfl

/-- Temperature-scaled softmax on `Fin n → ℝ`. -/
noncomputable def softmaxFin {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  softmaxTemp Finset.univ ε x i
lemma softmaxFin_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    softmaxFin ε x i = softmaxTemp Finset.univ ε x i := rfl

/-- Temperature-scaled softplus `LSE_ε(0, x)`. -/
noncomputable def softplusTemp (ε x : ℝ) : ℝ := lseFin ε ![0, x]
lemma softplusTemp_def (ε x : ℝ) : softplusTemp ε x = lseFin ε ![0, x] := rfl

/-- Rectified linear unit `ReLU(x) = max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x
lemma relu_def (x : ℝ) : relu x = max 0 x := rfl

/-! ### Spike activations and discretized source equations -/

/-- Heaviside step function `H(x) = 1` for `0 < x` and `0` otherwise. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else 0
lemma heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := rfl

@[simp]
lemma heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp only [heaviside_def]; split_ifs; rfl

@[simp]
lemma heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  simp only [heaviside_def]; split_ifs with h
  · exact (not_lt.mpr hx h).elim
  · rfl

/-- Temperature-scaled logistic sigmoid `σ_ε(x) = Real.sigmoid (x / ε)`. -/
noncomputable def sigmoidTemp (ε x : ℝ) : ℝ := Real.sigmoid (x / ε)
lemma sigmoidTemp_def (ε x : ℝ) : sigmoidTemp ε x = Real.sigmoid (x / ε) := rfl

/-- Forward-Euler discretized LIF voltage update `τ₀ * v + input`. -/
def lifDiscreteStep (τ₀ v input : ℝ) : ℝ := τ₀ * v + input
lemma lifDiscreteStep_def (τ₀ v input : ℝ) : lifDiscreteStep τ₀ v input = τ₀ * v + input := rfl

/-- Explicit finite-difference spatial diffusion update `v_i + α * (v_{i-1} - 2 v_i + v_{i+1})`. -/
def diffusionDiscreteStep (α vLeft vCenter vRight : ℝ) : ℝ :=
  vCenter + α * (vLeft - 2 * vCenter + vRight)
lemma diffusionDiscreteStep_def (α vLeft vCenter vRight : ℝ) :
    diffusionDiscreteStep α vLeft vCenter vRight =
      vCenter + α * (vLeft - 2 * vCenter + vRight) := rfl

/-- Three-point spatial morphological dilation `max (v_{i-1}, v_i, v_{i+1})`. -/
def spatialMaxStep (vLeft vCenter vRight : ℝ) : ℝ := max vLeft (max vCenter vRight)
lemma spatialMaxStep_def (vLeft vCenter vRight : ℝ) :
    spatialMaxStep vLeft vCenter vRight = max vLeft (max vCenter vRight) := rfl

/-! ### Temporal UltraLIF and classical LIF neuron dynamics -/

/-- Pre-reset membrane potential `LSE_ε(V + log τ₀, I)` for a temporal UltraLIF neuron. -/
noncomputable def ultralifPreVoltage (ε τ₀ vPrev input : ℝ) : ℝ :=
  lseFin ε ![vPrev + Real.log τ₀, input]
lemma ultralifPreVoltage_def (ε τ₀ vPrev input : ℝ) :
    ultralifPreVoltage ε τ₀ vPrev input = lseFin ε ![vPrev + Real.log τ₀, input] := rfl

/-- Soft spike activation `σ((Ṽ - θ) / ε)` for an ultradiscretized neuron. -/
noncomputable def ultralifSpike (ε θ vTilde : ℝ) : ℝ := sigmoidTemp ε (vTilde - θ)
lemma ultralifSpike_def (ε θ vTilde : ℝ) :
    ultralifSpike ε θ vTilde = sigmoidTemp ε (vTilde - θ) := rfl

/-- Post-reset voltage `Ṽ * (1 - s_ε) + V_reset * s_ε` for a temporal UltraLIF neuron. -/
noncomputable def ultralifNextVoltage (ε τ₀ θ vReset vPrev input : ℝ) : ℝ :=
  let vTilde := ultralifPreVoltage ε τ₀ vPrev input
  let s := ultralifSpike ε θ vTilde
  vTilde * (1 - s) + vReset * s
lemma ultralifNextVoltage_def (ε τ₀ θ vReset vPrev input : ℝ) :
    ultralifNextVoltage ε τ₀ θ vReset vPrev input =
      ultralifPreVoltage ε τ₀ vPrev input *
        (1 - ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev input)) +
      vReset * ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev input) := rfl

/-- Temporal UltraLIF post-reset voltage trajectory `{V_ε(t)}_{t ≥ 0}` from `V_ε(0) = v₀`. -/
noncomputable def ultralifTrajectory (ε τ₀ θ vReset v₀ : ℝ) (inputs : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | t + 1 => ultralifNextVoltage ε τ₀ θ vReset (ultralifTrajectory ε τ₀ θ vReset v₀ inputs t)
      (inputs t)

@[simp]
lemma ultralifTrajectory_zero (ε τ₀ θ vReset v₀ : ℝ) (inputs : ℕ → ℝ) :
    ultralifTrajectory ε τ₀ θ vReset v₀ inputs 0 = v₀ := rfl

@[simp]
lemma ultralifTrajectory_succ (ε τ₀ θ vReset v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ) :
    ultralifTrajectory ε τ₀ θ vReset v₀ inputs (t + 1) =
      ultralifNextVoltage ε τ₀ θ vReset (ultralifTrajectory ε τ₀ θ vReset v₀ inputs t)
        (inputs t) := rfl

/-- Temporal UltraLIF soft spike sequence `s_ε(t)` with `V_reset = 0` (`s_ε(0) = σ((v₀ - θ)/ε)`). -/
noncomputable def ultralifSpikeSeq (ε τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) : ℕ → ℝ
  | 0 => ultralifSpike ε θ v₀
  | t + 1 => ultralifSpike ε θ (ultralifPreVoltage ε τ₀
      (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (inputs t))
lemma ultralifSpikeSeq_zero (ε τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) :
    ultralifSpikeSeq ε τ₀ θ v₀ inputs 0 = ultralifSpike ε θ v₀ := rfl
lemma ultralifSpikeSeq_succ (ε τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ) :
    ultralifSpikeSeq ε τ₀ θ v₀ inputs (t + 1) =
      ultralifSpike ε θ (ultralifPreVoltage ε τ₀
        (ultralifTrajectory ε τ₀ θ 0 v₀ inputs t) (inputs t)) := rfl

/-- Max-plus limit pre-reset voltage `max (v + log τ₀) input` for the classical LIF limit. -/
noncomputable def lifPreVoltage (τ₀ vPrev input : ℝ) : ℝ := max (vPrev + Real.log τ₀) input
lemma lifPreVoltage_def (τ₀ vPrev input : ℝ) :
    lifPreVoltage τ₀ vPrev input = max (vPrev + Real.log τ₀) input := rfl

/-- Hard Heaviside spike `H(ṽ - θ)` for the classical LIF limit. -/
noncomputable def lifSpike (θ vTilde : ℝ) : ℝ := heaviside (vTilde - θ)
lemma lifSpike_def (θ vTilde : ℝ) : lifSpike θ vTilde = heaviside (vTilde - θ) := rfl

/-- Hard-reset post-spike voltage `ṽ * (1 - s) + V_reset * s` for the classical LIF limit. -/
noncomputable def lifNextVoltage (τ₀ θ vReset vPrev input : ℝ) : ℝ :=
  let vTilde := lifPreVoltage τ₀ vPrev input
  let s := lifSpike θ vTilde
  vTilde * (1 - s) + vReset * s
lemma lifNextVoltage_def (τ₀ θ vReset vPrev input : ℝ) :
    lifNextVoltage τ₀ θ vReset vPrev input =
      lifPreVoltage τ₀ vPrev input * (1 - lifSpike θ (lifPreVoltage τ₀ vPrev input)) +
      vReset * lifSpike θ (lifPreVoltage τ₀ vPrev input) := rfl

/-- Classical max-plus LIF post-reset voltage trajectory `{v(t)}_{t ≥ 0}` from `v(0) = v₀`. -/
noncomputable def lifTrajectory (τ₀ θ vReset v₀ : ℝ) (inputs : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | t + 1 => lifNextVoltage τ₀ θ vReset (lifTrajectory τ₀ θ vReset v₀ inputs t) (inputs t)

@[simp]
lemma lifTrajectory_zero (τ₀ θ vReset v₀ : ℝ) (inputs : ℕ → ℝ) :
    lifTrajectory τ₀ θ vReset v₀ inputs 0 = v₀ := rfl

@[simp]
lemma lifTrajectory_succ (τ₀ θ vReset v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ) :
    lifTrajectory τ₀ θ vReset v₀ inputs (t + 1) =
      lifNextVoltage τ₀ θ vReset (lifTrajectory τ₀ θ vReset v₀ inputs t) (inputs t) := rfl

/-- Classical LIF spike sequence `s(t)` with `V_reset = 0` (`s(0) = H(v₀ - θ)`). -/
noncomputable def lifSpikeSeq (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) : ℕ → ℝ
  | 0 => lifSpike θ v₀
  | t + 1 => lifSpike θ (lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t))
lemma lifSpikeSeq_zero (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) :
    lifSpikeSeq τ₀ θ v₀ inputs 0 = lifSpike θ v₀ := rfl
lemma lifSpikeSeq_succ (τ₀ θ v₀ : ℝ) (inputs : ℕ → ℝ) (t : ℕ) :
    lifSpikeSeq τ₀ θ v₀ inputs (t + 1) =
      lifSpike θ (lifPreVoltage τ₀ (lifTrajectory τ₀ θ 0 v₀ inputs t) (inputs t)) := rfl

/-! ### Spatial UltraDLIF and max-plus diffusion neuron dynamics -/

/-- Left circular neighbor index `(i - 1) mod N` on `Fin N`. -/
def circLeft {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + (N - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩
lemma circLeft_def {N : ℕ} [NeZero N] (i : Fin N) :
    circLeft i = ⟨(i.1 + (N - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

/-- Right circular neighbor index `(i + 1) mod N` on `Fin N`. -/
def circRight {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
lemma circRight_def {N : ℕ} [NeZero N] (i : Fin N) :
    circRight i = ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

/-- Three-element spatial neighborhood triple `![v_{i-1}, v_i, v_{i+1}]` under circular BCs. -/
def spatialTriple {N : ℕ} [NeZero N] (v : Fin N → ℝ) (i : Fin N) : Fin 3 → ℝ :=
  ![v (circLeft i), v i, v (circRight i)]
lemma spatialTriple_def {N : ℕ} [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    spatialTriple v i = ![v (circLeft i), v i, v (circRight i)] := rfl

/-- Pre-reset potential `LSE_ε(V_{i-1}, V_i, V_{i+1}) + I_i` for a spatial UltraDLIF neuron. -/
noncomputable def ultradlifPreVoltage {N : ℕ} [NeZero N] (ε : ℝ) (vPrev input : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  lseFin ε (spatialTriple vPrev i) + input i
lemma ultradlifPreVoltage_def {N : ℕ} [NeZero N] (ε : ℝ) (vPrev input : Fin N → ℝ) (i : Fin N) :
    ultradlifPreVoltage ε vPrev input i = lseFin ε (spatialTriple vPrev i) + input i := rfl

/-- Soft spike activation `σ((Ṽ_i - θ) / ε)` for a spatial UltraDLIF neuron. -/
noncomputable def ultradlifSpike {N : ℕ} (ε θ : ℝ) (vTilde : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  sigmoidTemp ε (vTilde i - θ)
lemma ultradlifSpike_def {N : ℕ} (ε θ : ℝ) (vTilde : Fin N → ℝ) (i : Fin N) :
    ultradlifSpike ε θ vTilde i = sigmoidTemp ε (vTilde i - θ) := rfl

/-- Post-reset voltage `Ṽ_i * (1 - s_{i,ε}) + V_reset * s_{i,ε}` for UltraDLIF. -/
noncomputable def ultradlifNextVoltage {N : ℕ} [NeZero N] (ε θ vReset : ℝ) (vPrev input : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  let vTilde := ultradlifPreVoltage ε vPrev input
  let s := ultradlifSpike ε θ vTilde i
  vTilde i * (1 - s) + vReset * s
lemma ultradlifNextVoltage_def {N : ℕ} [NeZero N] (ε θ vReset : ℝ) (vPrev input : Fin N → ℝ)
    (i : Fin N) :
    ultradlifNextVoltage ε θ vReset vPrev input i =
      ultradlifPreVoltage ε vPrev input i *
        (1 - ultradlifSpike ε θ (ultradlifPreVoltage ε vPrev input) i) +
      vReset * ultradlifSpike ε θ (ultradlifPreVoltage ε vPrev input) i := rfl

/-- Spatial UltraDLIF post-reset voltage trajectory `{V_{i,ε}(t)}_{t ≥ 0}` from `V_ε(0) = v₀`. -/
noncomputable def ultradlifTrajectory {N : ℕ} [NeZero N] (ε θ vReset : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => v₀
  | t + 1 => fun i ↦ ultradlifNextVoltage ε θ vReset
      (ultradlifTrajectory ε θ vReset v₀ inputs t) (inputs t) i

@[simp]
lemma ultradlifTrajectory_zero {N : ℕ} [NeZero N] (ε θ vReset : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) :
    ultradlifTrajectory ε θ vReset v₀ inputs 0 = v₀ := rfl

@[simp]
lemma ultradlifTrajectory_succ {N : ℕ} [NeZero N] (ε θ vReset : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) :
    ultradlifTrajectory ε θ vReset v₀ inputs (t + 1) i =
      ultradlifNextVoltage ε θ vReset (ultradlifTrajectory ε θ vReset v₀ inputs t)
        (inputs t) i := rfl

/-- Spatial UltraDLIF soft spike sequence `s_{i,ε}(t)` with `V_reset = 0`. -/
noncomputable def ultradlifSpikeSeq {N : ℕ} [NeZero N] (ε θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun i ↦ sigmoidTemp ε (v₀ i - θ)
  | t + 1 => fun i ↦ ultradlifSpike ε θ
      (ultradlifPreVoltage ε (ultradlifTrajectory ε θ 0 v₀ inputs t) (inputs t)) i
lemma ultradlifSpikeSeq_zero {N : ℕ} [NeZero N] (ε θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (i : Fin N) :
    ultradlifSpikeSeq ε θ v₀ inputs 0 i = sigmoidTemp ε (v₀ i - θ) := rfl
lemma ultradlifSpikeSeq_succ {N : ℕ} [NeZero N] (ε θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) :
    ultradlifSpikeSeq ε θ v₀ inputs (t + 1) i =
      ultradlifSpike ε θ
        (ultradlifPreVoltage ε (ultradlifTrajectory ε θ 0 v₀ inputs t) (inputs t)) i := rfl

/-- Max-plus spatial diffusion pre-reset voltage `max (V_{i-1}, V_i, V_{i+1}) + I_i`. -/
def maxPlusDiffusionPreVoltage {N : ℕ} [NeZero N] (vPrev input : Fin N → ℝ) (i : Fin N) : ℝ :=
  spatialMaxStep (vPrev (circLeft i)) (vPrev i) (vPrev (circRight i)) + input i
lemma maxPlusDiffusionPreVoltage_def {N : ℕ} [NeZero N] (vPrev input : Fin N → ℝ) (i : Fin N) :
    maxPlusDiffusionPreVoltage vPrev input i =
      spatialMaxStep (vPrev (circLeft i)) (vPrev i) (vPrev (circRight i)) + input i := rfl

/-- Hard-reset post-spike voltage for the max-plus spatial diffusion limit. -/
noncomputable def maxPlusDiffusionNextVoltage {N : ℕ} [NeZero N] (θ vReset : ℝ)
    (vPrev input : Fin N → ℝ) (i : Fin N) : ℝ :=
  let vTilde := maxPlusDiffusionPreVoltage vPrev input i
  let s := heaviside (vTilde - θ)
  vTilde * (1 - s) + vReset * s
lemma maxPlusDiffusionNextVoltage_def {N : ℕ} [NeZero N] (θ vReset : ℝ)
    (vPrev input : Fin N → ℝ) (i : Fin N) :
    maxPlusDiffusionNextVoltage θ vReset vPrev input i =
      maxPlusDiffusionPreVoltage vPrev input i *
        (1 - heaviside (maxPlusDiffusionPreVoltage vPrev input i - θ)) +
      vReset * heaviside (maxPlusDiffusionPreVoltage vPrev input i - θ) := rfl

/-- Max-plus spatial diffusion trajectory `{V_i(t)}_{t ≥ 0}` from `V(0) = v₀`. -/
noncomputable def maxPlusDiffusionTrajectory {N : ℕ} [NeZero N] (θ vReset : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => v₀
  | t + 1 => fun i ↦ maxPlusDiffusionNextVoltage θ vReset
      (maxPlusDiffusionTrajectory θ vReset v₀ inputs t) (inputs t) i

@[simp]
lemma maxPlusDiffusionTrajectory_zero {N : ℕ} [NeZero N] (θ vReset : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) :
    maxPlusDiffusionTrajectory θ vReset v₀ inputs 0 = v₀ := rfl

@[simp]
lemma maxPlusDiffusionTrajectory_succ {N : ℕ} [NeZero N] (θ vReset : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) :
    maxPlusDiffusionTrajectory θ vReset v₀ inputs (t + 1) i =
      maxPlusDiffusionNextVoltage θ vReset
        (maxPlusDiffusionTrajectory θ vReset v₀ inputs t) (inputs t) i := rfl

/-- Max-plus spatial diffusion hard spike sequence `s_i(t)` with `V_reset = 0`. -/
noncomputable def maxPlusDiffusionSpikeSeq {N : ℕ} [NeZero N] (θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun i ↦ heaviside (v₀ i - θ)
  | t + 1 => fun i ↦ heaviside
      (maxPlusDiffusionPreVoltage (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i - θ)
lemma maxPlusDiffusionSpikeSeq_zero {N : ℕ} [NeZero N] (θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (i : Fin N) :
    maxPlusDiffusionSpikeSeq θ v₀ inputs 0 i = heaviside (v₀ i - θ) := rfl
lemma maxPlusDiffusionSpikeSeq_succ {N : ℕ} [NeZero N] (θ : ℝ) (v₀ : Fin N → ℝ)
    (inputs : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) :
    maxPlusDiffusionSpikeSeq θ v₀ inputs (t + 1) i =
      heaviside (maxPlusDiffusionPreVoltage
        (maxPlusDiffusionTrajectory θ 0 v₀ inputs t) (inputs t) i - θ) := rfl

/-! ### Feedforward network architecture and energy definitions -/

/-- Synaptic input current `I_l = W_l · s_{l-1} + b_l` for a feedforward SNN layer. -/
def affineLayerCurrent {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (sPrev : Fin d → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin d, W i j * sPrev j) + b i
lemma affineLayerCurrent_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (sPrev : Fin d → ℝ) (i : Fin m) :
    affineLayerCurrent W b sPrev i = (∑ j : Fin d, W i j * sPrev j) + b i := rfl

/-- Single timestep `(V_l^{(t)}, s_l^{(t)}) ↦ (V_l^{(t+1)}, s_l^{(t+1)})` of a feedforward UltraLIF
layer driven by presynaptic spikes `s_{l-1}^{(t)}`. -/
noncomputable def feedforwardLayerStep {m d : ℕ} (ε τ₀ θ vReset : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ)
    (state : (Fin m → ℝ) × (Fin m → ℝ)) : (Fin m → ℝ) × (Fin m → ℝ) :=
  let curr := affineLayerCurrent W b sPrev
  let vNext : Fin m → ℝ := fun i ↦
    lseFin ε ![state.1 i + Real.log τ₀, curr i] * (1 - state.2 i) + vReset * state.2 i
  let sNext : Fin m → ℝ := fun i ↦ sigmoidTemp ε (vNext i - θ)
  (vNext, sNext)
lemma feedforwardLayerStep_def {m d : ℕ} (ε τ₀ θ vReset : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ)
    (state : (Fin m → ℝ) × (Fin m → ℝ)) :
    feedforwardLayerStep ε τ₀ θ vReset W b sPrev state =
      (fun i ↦ lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
        (1 - state.2 i) + vReset * state.2 i,
       fun i ↦ sigmoidTemp ε ((lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
        (1 - state.2 i) + vReset * state.2 i) - θ)) := rfl

/-- Mean output spike rate `ŷ_c = (1 / T) ∑_{t=1}^T s_L^{(t)}_c` over `T` timesteps. -/
noncomputable def meanSpikeRate {m : ℕ} (T : ℕ) (s : ℕ → Fin m → ℝ) (c : Fin m) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, s (t + 1) c
lemma meanSpikeRate_def {m : ℕ} (T : ℕ) (s : ℕ → Fin m → ℝ) (c : Fin m) :
    meanSpikeRate T s c = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, s (t + 1) c := rfl

/-- Single-hidden-layer linear readout `ŷ_c = (1 / T) ∑_{t=1}^T (W_out s^{(t)})_c`. -/
noncomputable def singleLayerReadout {C h : ℕ} (Wout : Matrix (Fin C) (Fin h) ℝ) (T : ℕ)
    (s : ℕ → Fin h → ℝ) (c : Fin C) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∑ j : Fin h, Wout c j * s (t + 1) j
lemma singleLayerReadout_def {C h : ℕ} (Wout : Matrix (Fin C) (Fin h) ℝ) (T : ℕ)
    (s : ℕ → Fin h → ℝ) (c : Fin C) :
    singleLayerReadout Wout T s c =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∑ j : Fin h, Wout c j * s (t + 1) j := rfl

/-- Relative synaptic operation (SOP) count `T * s̄` proportional to SNN computational energy. -/
def relativeSOPCount (T : ℕ) (meanRate : ℝ) : ℝ := (T : ℝ) * meanRate
lemma relativeSOPCount_def (T : ℕ) (meanRate : ℝ) :
    relativeSOPCount T meanRate = (T : ℝ) * meanRate := rfl

/-- Sparsity-regularized training objective `L = L_CE + λ * s̄`. -/
def sparsityRegularizedLoss (ceLoss lam meanRate : ℝ) : ℝ := ceLoss + lam * meanRate
lemma sparsityRegularizedLoss_def (ceLoss lam meanRate : ℝ) :
    sparsityRegularizedLoss ceLoss lam meanRate = ceLoss + lam * meanRate := rfl

end Papers.arxiv_2602_11206

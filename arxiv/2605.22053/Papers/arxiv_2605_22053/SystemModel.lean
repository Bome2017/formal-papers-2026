module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Probability.MarcumQ.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# System Model for Stacked Intelligent Metasurface-Assisted Fluid Antenna Systems

Formalizes the downlink communication system model in which a base station employs an
$(L + 1)$-layer stacked intelligent metasurface (SIM) with $M$ meta-atoms per layer for wave-domain
analog precoding and a user receiver employs an $N$-port fluid antenna system (FAS) over a
normalized aperture $W$:

1. **SIM wave-domain precoding**: diagonal unit-modulus phase-shift matrices
   $\boldsymbol{\Theta}_\ell = \mathrm{diag}(\mathrm{e}^{\mathrm{i}\theta_{\ell,1}}, \ldots,
   \mathrm{e}^{\mathrm{i}\theta_{\ell,M}})$, cascaded wave-domain precoding vector
   $\mathbf{g}_{\mathrm{SIM}} = \bigl(\prod_{\ell=2}^{L+1} \boldsymbol{\Theta}_\ell
   \mathbf{W}_\ell\bigr)\boldsymbol{\Theta}_1 \mathbf{w}_1$, and the single-layer factorization
   $\mathbf{g}_{\mathrm{SIM}} = \mathbf{D}_\ell \boldsymbol{\Theta}_\ell \mathbf{u}_\ell$ isolating
   layer $\ell$.
2. **Rician fading, Jakes spatial correlation, and BDMA**: per-port Rician fading channel vectors,
   Jakes spatial correlation coefficients $\mu_{1,k} = J_0(2\pi(k-1)W/(N-1))$ and symmetric
   Toeplitz correlation matrix $\boldsymbol{\Sigma}$ built on `Matrix.toeplitz`, the block-diagonal
   matrix approximation (BDMA)
   $\hat{\boldsymbol{\Sigma}} = \mathrm{Blkdiag}(\mathbf{C}_1, \ldots, \mathbf{C}_B)$ with
   equicorrelated Toeplitz blocks $\mathbf{C}_b = \mathrm{toeplitz}(1, \mu_b^2, \ldots, \mu_b^2)$
   and their positive semidefiniteness for $|\mu_b| \le 1$, and the equivalent block-correlated
   channel representation.
3. **Received baseband signal, port selection, and outage density/integral carriers**: received
   signal $y_k = \sqrt{P}\,\mathbf{h}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}\,x + n_k$, complex
   port gain $C_k$, instantaneous and post-selection signal-to-noise ratios $\gamma_k$ and $\gamma$,
   SNR threshold $\gamma_{\mathrm{th}} = (2^R - 1)\sigma^2 / P$, effective NLoS variance
   $\tilde{\sigma}^2$, LoS projection $\delta$, conditional and marginal Rician envelope densities,
   and the BDMA joint CDF and outage probability expressed via canonical
   `ProbabilityTheory.marcumQ1`.

## Main declarations

* `Papers.«arxiv-2605.22053».simLayerDiag`, `Papers.«arxiv-2605.22053».simPrecodingVec`,
  `Papers.«arxiv-2605.22053».simPostMatrix`, `Papers.«arxiv-2605.22053».simPreVec`,
  `Papers.«arxiv-2605.22053».simPrecodingVec_eq_post_mul_diag_mul_pre`.
* `Papers.«arxiv-2605.22053».ricianChannelVec`, `Papers.«arxiv-2605.22053».jakesCorrelation`,
  `Papers.«arxiv-2605.22053».jakesToeplitzMatrix`,
  `Papers.«arxiv-2605.22053».isToeplitz_jakesToeplitzMatrix`,
  `Papers.«arxiv-2605.22053».bdmaBlockMatrix`,
  `Papers.«arxiv-2605.22053».isToeplitz_bdmaBlockMatrix`,
  `Papers.«arxiv-2605.22053».bdmaCorrelationMatrix`,
  `Papers.«arxiv-2605.22053».posSemidef_bdmaBlockMatrix`,
  `Papers.«arxiv-2605.22053».posSemidef_bdmaCorrelationMatrix`,
  `Papers.«arxiv-2605.22053».bdmaEquivChannel`.
* `Papers.«arxiv-2605.22053».receivedSignal`, `Papers.«arxiv-2605.22053».portComplexGain`,
  `Papers.«arxiv-2605.22053».portSNR`, `Papers.«arxiv-2605.22053».postSelectionSNR`,
  `Papers.«arxiv-2605.22053».snrThreshold`, `Papers.«arxiv-2605.22053».outage_rate_lt_iff_forall`.
* `Papers.«arxiv-2605.22053».effectiveVariance`, `Papers.«arxiv-2605.22053».losComponent`,
  `Papers.«arxiv-2605.22053».condPortEnvelopePDF`,
  `Papers.«arxiv-2605.22053».blockCommonEnvelopePDF`,
  `Papers.«arxiv-2605.22053».jointCondBlockEnvelopePDF`, `Papers.«arxiv-2605.22053».bdmaJointCDF`,
  `Papers.«arxiv-2605.22053».blockOutageIntegral`, `Papers.«arxiv-2605.22053».outageProbability`.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`, `\label{System}`):
  - `\label{eq:SIM}` (Eq. (1)): `simLayerDiag`, `simPrecodingVec`.
  - `\label{eq1}` (Eq. (25)): `simPostMatrix`, `simPreVec`,
    `simPrecodingVec_eq_post_mul_diag_mul_pre`.
  - `\label{eq:h_k}` (Eq. (2)): `ricianChannelVec`.
  - `\label{eq:jakes}` (Eq. (3)): `jakesCorrelation`, `jakesCorrelation_zero`,
    `abs_jakesCorrelation_le_one`.
  - `\label{eq:toeplitz}` (Eq. (4)): `jakesToeplitzMatrix`, `isToeplitz_jakesToeplitzMatrix`,
    `isSymm_jakesToeplitzMatrix`, `jakesToeplitzMatrix_diag`, `jakesToeplitzMatrix_first_row`.
  - `\label{eq:bdma}`, `\label{eq:block}` (Eqs. (5)–(6)): `bdmaBlockMatrix`,
    `isToeplitz_bdmaBlockMatrix`, `bdmaCorrelationMatrix`, `card_bdmaPortIndex`,
    `isSymm_bdmaBlockMatrix`, `posSemidef_bdmaBlockMatrix`, `posSemidef_bdmaCorrelationMatrix`.
  - `\label{eq:h_equiv}` (Eq. (7)): `bdmaEquivChannel`.
  - `\label{eq:yk}` (Eq. (8)) and Eq. (9): `receivedSignal`, `portComplexGain`, `portSNR`,
    `postSelectionSNR`, `snrThreshold`, `exists_port_achieving_postSelectionSNR`,
    `outage_rate_lt_iff_forall`.
  - `\label{eq:effective_channel}` (Eq. (10)), `\label{eq:ak_pdf}` (Eq. (12)),
    `\label{eq:lambda_pdf}` (Eq. (13)), `\label{eq:joint_pdf_Ak}` (Eq. (14)),
    `\label{eq:cdf_An}` (Eq. (15)), `\label{eq:Pout_final}` (Eq. (16)):
    `effectiveVariance`, `losComponent`, `condPortEnvelopePDF`, `blockCommonEnvelopePDF`,
    `jointCondBlockEnvelopePDF`, `bdmaJointCDF`, `blockOutageIntegral`, `outageProbability`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open MeasureTheory ProbabilityTheory Filter Set Complex Matrix
open scoped BigOperators Matrix ComplexOrder Real Topology

/-! ### 1. SIM wave-domain precoding and single-layer factorization -/

section SIMPrecoding

variable {M : ℕ}

/-- Complex unit-modulus phase shift $\mathrm{e}^{\mathrm{i}\vartheta}$ of a single meta-atom with
phase angle $\vartheta \in \mathbb{R}$. -/
def metaAtomPhase (ϑ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ϑ : ℂ))

/-- Unfolds `metaAtomPhase` to $\mathrm{e}^{\mathrm{i}\vartheta}$. -/
theorem metaAtomPhase_def (ϑ : ℝ) :
    metaAtomPhase ϑ = Complex.exp (Complex.I * (ϑ : ℂ)) := by rfl

@[simp, grind =]
theorem norm_metaAtomPhase (ϑ : ℝ) : ‖metaAtomPhase ϑ‖ = 1 := by
  rw [metaAtomPhase_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I ϑ

theorem star_metaAtomPhase (ϑ : ℝ) :
    star (metaAtomPhase ϑ) = Complex.exp (-(Complex.I * (ϑ : ℂ))) := by
  rw [metaAtomPhase_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

theorem star_mul_metaAtomPhase (ϑ : ℝ) : star (metaAtomPhase ϑ) * metaAtomPhase ϑ = 1 := by
  rw [star_metaAtomPhase, metaAtomPhase_def, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem metaAtomPhase_mul_star (ϑ : ℝ) : metaAtomPhase ϑ * star (metaAtomPhase ϑ) = 1 := by
  rw [mul_comm, star_mul_metaAtomPhase]

/-- Diagonal phase-shift matrix
$\boldsymbol{\Theta}_\ell = \mathrm{diag}(\mathrm{e}^{\mathrm{i}\theta_{\ell,1}}, \ldots,
\mathrm{e}^{\mathrm{i}\theta_{\ell,M}}) \in \mathbb{C}^{M \times M}$ of a single SIM metasurface
layer with phase vector $\theta \in \mathbb{R}^M$. -/
def simLayerDiag (θ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun m ↦ metaAtomPhase (θ m))

/-- Unfolds `simLayerDiag` to the diagonal matrix of `metaAtomPhase (θ m)`. -/
theorem simLayerDiag_def (θ : Fin M → ℝ) :
    simLayerDiag θ = Matrix.diagonal (fun m ↦ metaAtomPhase (θ m)) := by rfl

@[simp, grind =]
theorem simLayerDiag_apply_same (θ : Fin M → ℝ) (m : Fin M) :
    simLayerDiag θ m m = metaAtomPhase (θ m) :=
  Matrix.diagonal_apply_eq _ m

theorem simLayerDiag_apply_ne (θ : Fin M → ℝ) {m n : Fin M} (h : m ≠ n) :
    simLayerDiag θ m n = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Each SIM layer matrix $\boldsymbol{\Theta}_\ell$ is unitary:
$\boldsymbol{\Theta}_\ell^{\mathsf{H}} \boldsymbol{\Theta}_\ell = \mathbf{I}_M$. -/
@[simp, grind =]
theorem conjTranspose_mul_simLayerDiag (θ : Fin M → ℝ) :
    (simLayerDiag θ)ᴴ * simLayerDiag θ = 1 := by
  rw [simLayerDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, star_mul_metaAtomPhase]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Right unitary identity
$\boldsymbol{\Theta}_\ell \boldsymbol{\Theta}_\ell^{\mathsf{H}} = \mathbf{I}_M$. -/
@[simp, grind =]
theorem simLayerDiag_mul_conjTranspose (θ : Fin M → ℝ) :
    simLayerDiag θ * (simLayerDiag θ)ᴴ = 1 := by
  rw [simLayerDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, metaAtomPhase_mul_star]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Action of the diagonal phase-shift matrix $\boldsymbol{\Theta}_\ell$ on a vector
$\mathbf{u} \in \mathbb{C}^M$: $(\boldsymbol{\Theta}_\ell \mathbf{u})_m =
\mathrm{e}^{\mathrm{i}\theta_m} u_m$. -/
@[simp, grind =]
theorem simLayerDiag_mulVec (θ : Fin M → ℝ) (u : Fin M → ℂ) (m : Fin M) :
    (simLayerDiag θ *ᵥ u) m = metaAtomPhase (θ m) * u m :=
  Matrix.mulVec_diagonal _ u m

/-- Recursive multi-layer SIM wave-domain transfer matrix
$\mathbf{G}_{(K)} = \boldsymbol{\Theta}_K \mathbf{W}_K \cdots \boldsymbol{\Theta}_1 \mathbf{W}_1$
over $K$ cascaded inter-layer stages. -/
def simCascadeMatrix :
    (K : ℕ) → (Fin K → Fin M → ℝ) → (Fin K → Matrix (Fin M) (Fin M) ℂ) →
      Matrix (Fin M) (Fin M) ℂ
  | 0, _, _ => 1
  | K + 1, θ, W =>
      simLayerDiag (θ (Fin.last K)) * W (Fin.last K) *
        simCascadeMatrix K (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc)

@[simp, grind =]
theorem simCascadeMatrix_zero (θ : Fin 0 → Fin M → ℝ) (W : Fin 0 → Matrix (Fin M) (Fin M) ℂ) :
    simCascadeMatrix 0 θ W = 1 := by rfl

theorem simCascadeMatrix_succ (K : ℕ) (θ : Fin (K + 1) → Fin M → ℝ)
    (W : Fin (K + 1) → Matrix (Fin M) (Fin M) ℂ) :
    simCascadeMatrix (K + 1) θ W =
      simLayerDiag (θ (Fin.last K)) * W (Fin.last K) *
        simCascadeMatrix K (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) := by rfl

/-- Wave-domain precoding vector of an $(L + 1)$-layer SIM:
$\mathbf{g}_{\mathrm{SIM}} = \bigl(\prod_{\ell=2}^{L+1} \boldsymbol{\Theta}_\ell
\mathbf{W}_\ell\bigr)\boldsymbol{\Theta}_1 \mathbf{w}_1 \in \mathbb{C}^M$, where `θ 0` is the first
metasurface layer phase vector, `w₁` is the input excitation, and `W i` (`i : Fin L`) is the
coupling matrix from layer `i` to layer `i + 1`. -/
def simPrecodingVec (L : ℕ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) : Fin M → ℂ :=
  (simCascadeMatrix L (fun i ↦ θ i.succ) W * simLayerDiag (θ 0)) *ᵥ w₁

/-- Unfolds `simPrecodingVec` to the cascaded SIM transfer matrix applied to $\mathbf{w}_1$. -/
theorem simPrecodingVec_def (L : ℕ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) :
    simPrecodingVec L θ W w₁ =
      (simCascadeMatrix L (fun i ↦ θ i.succ) W * simLayerDiag (θ 0)) *ᵥ w₁ := by rfl

@[simp]
theorem simPrecodingVec_zero (θ : Fin 1 → Fin M → ℝ)
    (W : Fin 0 → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) :
    simPrecodingVec 0 θ W w₁ = simLayerDiag (θ 0) *ᵥ w₁ := by
  simp [simPrecodingVec_def]

theorem simPrecodingVec_succ (L : ℕ) (θ : Fin (L + 2) → Fin M → ℝ)
    (W : Fin (L + 1) → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) :
    simPrecodingVec (L + 1) θ W w₁ =
      (simLayerDiag (θ (Fin.last (L + 1))) * W (Fin.last L)) *ᵥ
        simPrecodingVec L (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁ := by
  simp only [simPrecodingVec_def, simCascadeMatrix_succ, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rfl

/-- Post-layer propagation matrix
$\mathbf{D}_\ell = \boldsymbol{\Theta}_L \mathbf{W}_L \cdots \boldsymbol{\Theta}_{\ell+1}
\mathbf{W}_{\ell+1} \in \mathbb{C}^{M \times M}$ collecting all SIM layers after layer $\ell$. -/
def simPostMatrix :
    {L : ℕ} → (θ : Fin (L + 1) → Fin M → ℝ) → (W : Fin L → Matrix (Fin M) (Fin M) ℂ) →
      (ℓ : Fin (L + 1)) → Matrix (Fin M) (Fin M) ℂ
  | 0, _, _, _ => 1
  | L + 1, θ, W, ℓ =>
      if h : ℓ = Fin.last (L + 1) then
        1
      else
        simLayerDiag (θ (Fin.last (L + 1))) * W (Fin.last L) *
          simPostMatrix (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) (ℓ.castPred h)

@[simp]
theorem simPostMatrix_zero (θ : Fin 1 → Fin M → ℝ)
    (W : Fin 0 → Matrix (Fin M) (Fin M) ℂ) (ℓ : Fin 1) :
    simPostMatrix θ W ℓ = 1 := by rfl

theorem simPostMatrix_succ (K : ℕ) (θ : Fin (K + 2) → Fin M → ℝ)
    (W : Fin (K + 1) → Matrix (Fin M) (Fin M) ℂ) (ℓ : Fin (K + 2)) :
    simPostMatrix θ W ℓ =
      if h : ℓ = Fin.last (K + 1) then
        1
      else
        simLayerDiag (θ (Fin.last (K + 1))) * W (Fin.last K) *
          simPostMatrix (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) (ℓ.castPred h) := by rfl

/-- Pre-layer excitation vector
$\mathbf{u}_\ell = \mathbf{W}_\ell \boldsymbol{\Theta}_{\ell-1} \mathbf{W}_{\ell-1} \cdots
\boldsymbol{\Theta}_1 \mathbf{w}_1 \in \mathbb{C}^M$ arriving at layer $\ell$ (with
$\mathbf{u}_1 = \mathbf{w}_1$). -/
def simPreVec :
    {L : ℕ} → (θ : Fin (L + 1) → Fin M → ℝ) → (W : Fin L → Matrix (Fin M) (Fin M) ℂ) →
      (w₁ : Fin M → ℂ) → (ℓ : Fin (L + 1)) → Fin M → ℂ
  | 0, _, _, w₁, _ => w₁
  | L + 1, θ, W, w₁, ℓ =>
      if h : ℓ = Fin.last (L + 1) then
        W (Fin.last L) *ᵥ simPrecodingVec L (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁
      else
        simPreVec (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁ (ℓ.castPred h)

@[simp]
theorem simPreVec_zero (θ : Fin 1 → Fin M → ℝ)
    (W : Fin 0 → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) (ℓ : Fin 1) :
    simPreVec θ W w₁ ℓ = w₁ := by rfl

theorem simPreVec_succ (K : ℕ) (θ : Fin (K + 2) → Fin M → ℝ)
    (W : Fin (K + 1) → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) (ℓ : Fin (K + 2)) :
    simPreVec θ W w₁ ℓ =
      if h : ℓ = Fin.last (K + 1) then
        W (Fin.last K) *ᵥ simPrecodingVec K (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁
      else
        simPreVec (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁ (ℓ.castPred h) := by rfl

/-- Single-layer factorization $\mathbf{g}_{\mathrm{SIM}} = \mathbf{D}_\ell \boldsymbol{\Theta}_\ell
\mathbf{u}_\ell$ isolating the diagonal phase-shift matrix $\boldsymbol{\Theta}_\ell$ of any layer
$\ell \in \{1, \ldots, L + 1\}$. -/
theorem simPrecodingVec_eq_post_mul_diag_mul_pre :
    ∀ (L : ℕ) (θ : Fin (L + 1) → Fin M → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
      (w₁ : Fin M → ℂ) (ℓ : Fin (L + 1)),
      simPrecodingVec L θ W w₁ =
        (simPostMatrix θ W ℓ * simLayerDiag (θ ℓ)) *ᵥ simPreVec θ W w₁ ℓ
  | 0, θ, W, w₁, ℓ => by
      fin_cases ℓ
      simp [simPostMatrix, simPreVec]
  | L + 1, θ, W, w₁, ℓ => by
      by_cases h : ℓ = Fin.last (L + 1)
      · subst h
        simp [simPostMatrix, simPreVec, simPrecodingVec_succ, Matrix.mulVec_mulVec]
      · have ih := simPrecodingVec_eq_post_mul_diag_mul_pre L
          (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁ (ℓ.castPred h)
        simp only [simPostMatrix, simPreVec, dite_eq_right h, simPrecodingVec_succ, ih,
          Fin.castSucc_castPred, Matrix.mul_assoc, Matrix.mulVec_mulVec]

end SIMPrecoding

/-! ### 2. Rician fading channel, Jakes spatial correlation, and BDMA approximation -/

section ChannelAndBDMA

variable {M : ℕ}

/-- Rician fading channel vector $\mathbf{h}_k = \sqrt{\frac{\alpha K}{K + 1}}\,\bar{\mathbf{h}}_k +
\sqrt{\frac{\alpha}{K + 1}}\,\tilde{\mathbf{h}}_k \in \mathbb{C}^M$ to the $k$-th FAS port, with
large-scale path loss $\alpha$, Rician $K$-factor $K$, deterministic LoS component
$\bar{\mathbf{h}}_k$, and NLoS component $\tilde{\mathbf{h}}_k$. -/
def ricianChannelVec (α K : ℝ) (hBar hTilde : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt (α * K / (K + 1)) : ℂ) • hBar + (Real.sqrt (α / (K + 1)) : ℂ) • hTilde

/-- Unfolds `ricianChannelVec` to the weighted sum of LoS and NLoS channel components. -/
theorem ricianChannelVec_def (α K : ℝ) (hBar hTilde : Fin M → ℂ) :
    ricianChannelVec α K hBar hTilde =
      (Real.sqrt (α * K / (K + 1)) : ℂ) • hBar + (Real.sqrt (α / (K + 1)) : ℂ) • hTilde := by rfl

/-- Jakes spatial correlation coefficient $\mu_{1,k} = J_0\bigl(\frac{2\pi(k-1)W}{N-1}\bigr)$
between the first port and the $k$-th port (indexed $0 \le k < N$) across a normalized aperture
$W$. -/
def jakesCorrelation (W : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))

/-- Unfolds `jakesCorrelation` to the zero-order Bessel function evaluation. -/
theorem jakesCorrelation_def (W : ℝ) (N : ℕ) (k : Fin N) :
    jakesCorrelation W N k = Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1)) := by rfl

/-- Self-correlation at the reference port $k = 0$ is $\mu_{1,1} = J_0(0) = 1$. -/
@[simp, grind =]
theorem jakesCorrelation_zero (W : ℝ) {N : ℕ} [NeZero N] :
    jakesCorrelation W N (0 : Fin N) = 1 := by
  simp [jakesCorrelation_def]

/-- Every Jakes spatial correlation coefficient satisfies $|\mu_{1,k}| \le 1$. -/
theorem abs_jakesCorrelation_le_one (W : ℝ) (N : ℕ) (k : Fin N) :
    |jakesCorrelation W N k| ≤ 1 := by
  rw [jakesCorrelation_def]
  simpa using Real.abs_besselJ_int_le_one 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))

/-- Symmetric Toeplitz spatial correlation matrix $\boldsymbol{\Sigma} \in \mathbb{R}^{N \times N}$
under the Jakes model, built on `Matrix.toeplitz`, with entry $(i, k)$ equal to
$J_0\bigl(\frac{2\pi |i - k| W}{N - 1}\bigr)$. -/
def jakesToeplitzMatrix (W : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.toeplitz N (fun d : ℤ ↦ Real.besselJ 0 (2 * Real.pi * |(d : ℝ)| * W / ((N : ℝ) - 1)))

/-- Unfolds `jakesToeplitzMatrix` to `Matrix.toeplitz`. -/
theorem jakesToeplitzMatrix_def (W : ℝ) (N : ℕ) :
    jakesToeplitzMatrix W N =
      Matrix.toeplitz N
        (fun d : ℤ ↦ Real.besselJ 0 (2 * Real.pi * |(d : ℝ)| * W / ((N : ℝ) - 1))) := by rfl

/-- Entrywise Bessel formula for `jakesToeplitzMatrix`. -/
theorem jakesToeplitzMatrix_apply (W : ℝ) (N : ℕ) (i k : Fin N) :
    jakesToeplitzMatrix W N i k =
      Real.besselJ 0 (2 * Real.pi * |(i : ℝ) - (k : ℝ)| * W / ((N : ℝ) - 1)) := by
  rw [jakesToeplitzMatrix_def, Matrix.toeplitz_apply]
  push_cast
  rfl

/-- The Jakes spatial correlation matrix $\boldsymbol{\Sigma}$ is Toeplitz. -/
theorem isToeplitz_jakesToeplitzMatrix (W : ℝ) (N : ℕ) :
    (jakesToeplitzMatrix W N).IsToeplitz :=
  Matrix.isToeplitz_toeplitz N _

/-- The Jakes spatial correlation matrix $\boldsymbol{\Sigma}$ is symmetric. -/
theorem isSymm_jakesToeplitzMatrix (W : ℝ) (N : ℕ) :
    (jakesToeplitzMatrix W N).IsSymm := by
  ext i k
  simp [jakesToeplitzMatrix_apply, abs_sub_comm]

/-- Every diagonal entry of $\boldsymbol{\Sigma}$ equals $\mu_{1,1} = 1$. -/
@[simp, grind =]
theorem jakesToeplitzMatrix_diag (W : ℝ) (N : ℕ) (i : Fin N) :
    jakesToeplitzMatrix W N i i = 1 := by
  simp [jakesToeplitzMatrix_apply]

/-- The first row of $\boldsymbol{\Sigma}$ coincides with the Jakes correlation vector
$\mu_{1,k}$. -/
@[simp, grind =]
theorem jakesToeplitzMatrix_first_row (W : ℝ) {N : ℕ} [NeZero N] (k : Fin N) :
    jakesToeplitzMatrix W N 0 k = jakesCorrelation W N k := by
  simp [jakesToeplitzMatrix_apply, jakesCorrelation_def]

/-- Intra-block correlation matrix
$\mathbf{C}_b = \mathrm{toeplitz}(1, \mu_b^2, \ldots, \mu_b^2) \in \mathbb{R}^{L_b \times L_b}$ of
the $b$-th BDMA block, built on `Matrix.toeplitz`, having $1$ on the diagonal and $\mu_b^2$ off the
diagonal. -/
def bdmaBlockMatrix (Lb : ℕ) (μb : ℝ) : Matrix (Fin Lb) (Fin Lb) ℝ :=
  Matrix.toeplitz Lb (fun d : ℤ ↦ if d = 0 then 1 else μb ^ 2)

/-- Unfolds `bdmaBlockMatrix` to `Matrix.toeplitz`. -/
theorem bdmaBlockMatrix_def (Lb : ℕ) (μb : ℝ) :
    bdmaBlockMatrix Lb μb = Matrix.toeplitz Lb (fun d : ℤ ↦ if d = 0 then 1 else μb ^ 2) := by rfl

/-- Entrywise evaluation of `bdmaBlockMatrix`. -/
theorem bdmaBlockMatrix_apply (Lb : ℕ) (μb : ℝ) (i k : Fin Lb) :
    bdmaBlockMatrix Lb μb i k = if i = k then 1 else μb ^ 2 := by
  rw [bdmaBlockMatrix_def, Matrix.toeplitz_apply]
  have hiff : ((i : ℤ) - (k : ℤ) = 0) ↔ i = k := by
    rw [sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  by_cases h : i = k
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- Each BDMA block matrix $\mathbf{C}_b$ is Toeplitz. -/
theorem isToeplitz_bdmaBlockMatrix (Lb : ℕ) (μb : ℝ) :
    (bdmaBlockMatrix Lb μb).IsToeplitz :=
  Matrix.isToeplitz_toeplitz Lb _

@[simp, grind =]
theorem bdmaBlockMatrix_diag (Lb : ℕ) (μb : ℝ) (i : Fin Lb) :
    bdmaBlockMatrix Lb μb i i = 1 := by
  simp [bdmaBlockMatrix_apply]

/-- Each BDMA block matrix $\mathbf{C}_b$ is symmetric. -/
theorem isSymm_bdmaBlockMatrix (Lb : ℕ) (μb : ℝ) :
    (bdmaBlockMatrix Lb μb).IsSymm := by
  ext i k
  simp [bdmaBlockMatrix_apply, eq_comm]

/-- Quadratic form identity for a BDMA block matrix:
$\mathbf{x}^{\mathsf{T}} \mathbf{C}_b \mathbf{x} = (1 - \mu_b^2)\sum_i x_i^2 +
\mu_b^2 \bigl(\sum_i x_i\bigr)^2$. -/
theorem dotProduct_mulVec_bdmaBlockMatrix (Lb : ℕ) (μb : ℝ) (x : Fin Lb → ℝ) :
    x ⬝ᵥ (bdmaBlockMatrix Lb μb *ᵥ x) =
      (1 - μb ^ 2) * (∑ i : Fin Lb, x i ^ 2) + μb ^ 2 * (∑ i : Fin Lb, x i) ^ 2 := by
  have hmat : ∀ i k : Fin Lb, bdmaBlockMatrix Lb μb i k =
      (1 - μb ^ 2) * (if i = k then 1 else 0) + μb ^ 2 := by
    intro i k
    rw [bdmaBlockMatrix_apply]
    split_ifs <;> ring
  simp only [dotProduct, Matrix.mulVec, hmat]
  have h1 : ∀ i : Fin Lb,
      x i * ∑ j : Fin Lb, ((1 - μb ^ 2) * (if i = j then 1 else 0) + μb ^ 2) * x j =
        (1 - μb ^ 2) * x i ^ 2 + μb ^ 2 * (x i * ∑ j : Fin Lb, x j) := by
    intro i
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    simp [pow_two]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- For $|\mu_b| \le 1$, the BDMA block correlation matrix $\mathbf{C}_b$ is positive
semidefinite. -/
theorem posSemidef_bdmaBlockMatrix (Lb : ℕ) {μb : ℝ} (hμ : |μb| ≤ 1) :
    (bdmaBlockMatrix Lb μb).PosSemidef := by
  have hμsq : μb ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg μb]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_bdmaBlockMatrix Lb μb, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_bdmaBlockMatrix]
  have hsum_sq : 0 ≤ ∑ i : Fin Lb, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have h1 : 0 ≤ 1 - μb ^ 2 := sub_nonneg.mpr hμsq
  positivity

/-- Block-diagonal BDMA spatial correlation matrix
$\hat{\boldsymbol{\Sigma}} = \mathrm{Blkdiag}(\mathbf{C}_1, \ldots, \mathbf{C}_B)$ indexed over the
disjoint union $\Sigma_{b : \mathrm{Fin}\,B}\,\mathrm{Fin}(L_b)$ of total size
$N = \sum_{b=1}^{B} L_b$. -/
def bdmaCorrelationMatrix {B : ℕ} (L : Fin B → ℕ) (μ : Fin B → ℝ) :
    Matrix (Σ b : Fin B, Fin (L b)) (Σ b : Fin B, Fin (L b)) ℝ :=
  Matrix.blockDiagonal' (fun b ↦ bdmaBlockMatrix (L b) (μ b))

/-- Unfolds `bdmaCorrelationMatrix` to `Matrix.blockDiagonal'`. -/
theorem bdmaCorrelationMatrix_def {B : ℕ} (L : Fin B → ℕ) (μ : Fin B → ℝ) :
    bdmaCorrelationMatrix L μ =
      Matrix.blockDiagonal' (fun b ↦ bdmaBlockMatrix (L b) (μ b)) := by rfl

/-- The total port index cardinality of the BDMA partition equals $\sum_{b=1}^{B} L_b$. -/
theorem card_bdmaPortIndex {B : ℕ} (L : Fin B → ℕ) :
    Fintype.card (Σ b : Fin B, Fin (L b)) = ∑ b : Fin B, L b := by
  simp

/-- The BDMA block-diagonal correlation matrix $\hat{\boldsymbol{\Sigma}}$ is symmetric. -/
theorem isSymm_bdmaCorrelationMatrix {B : ℕ} (L : Fin B → ℕ) (μ : Fin B → ℝ) :
    (bdmaCorrelationMatrix L μ).IsSymm := by
  rw [bdmaCorrelationMatrix_def, Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1
  ext b i k
  exact (isSymm_bdmaBlockMatrix (L b) (μ b)).apply i k

/-- The BDMA block-diagonal correlation matrix $\hat{\boldsymbol{\Sigma}}$ is positive semidefinite
whenever $|\mu_b| \le 1$ for every block $b$. -/
theorem posSemidef_bdmaCorrelationMatrix {B : ℕ} (L : Fin B → ℕ) {μ : Fin B → ℝ}
    (hμ : ∀ b, |μ b| ≤ 1) :
    (bdmaCorrelationMatrix L μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_bdmaCorrelationMatrix L μ, fun x ↦ ?_⟩
  rw [star_trivial, bdmaCorrelationMatrix_def]
  have hsum : x ⬝ᵥ (Matrix.blockDiagonal' (fun b ↦ bdmaBlockMatrix (L b) (μ b)) *ᵥ x) =
      ∑ b : Fin B, (fun i ↦ x ⟨b, i⟩) ⬝ᵥ
        (bdmaBlockMatrix (L b) (μ b) *ᵥ fun i ↦ x ⟨b, i⟩) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun j _ ↦ by simp [dite_eq_right hb'.symm]
    · simp
  rw [hsum]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  have hb := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_bdmaBlockMatrix (L b) (hμ b))).2 (fun i ↦ x ⟨b, i⟩)
  simpa using hb

/-- Equivalent BDMA channel vector of the $k$-th port within the $b$-th block:
$\mathbf{h}_k = \sqrt{\frac{\alpha K}{K + 1}}\,\bar{\mathbf{h}} + \mu_b \tilde{\mathbf{h}}_b +
\sqrt{1 - \mu_b^2}\,\mathbf{e}_k \in \mathbb{C}^M$. -/
def bdmaEquivChannel (α K μb : ℝ) (hBar hTildeB eK : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt (α * K / (K + 1)) : ℂ) • hBar + (μb : ℂ) • hTildeB +
    (Real.sqrt (1 - μb ^ 2) : ℂ) • eK

/-- Unfolds `bdmaEquivChannel` to its three-term BDMA representation. -/
theorem bdmaEquivChannel_def (α K μb : ℝ) (hBar hTildeB eK : Fin M → ℂ) :
    bdmaEquivChannel α K μb hBar hTildeB eK =
      (Real.sqrt (α * K / (K + 1)) : ℂ) • hBar + (μb : ℂ) • hTildeB +
        (Real.sqrt (1 - μb ^ 2) : ℂ) • eK := by rfl

end ChannelAndBDMA

/-! ### 3. Received baseband signal, port selection, and post-selection SNR -/

section ReceivedSignalAndSNR

variable {M : ℕ} {ι : Type*}

/-- Complex scalar gain $C_k \triangleq \mathbf{h}_k^{\mathsf{T}} \mathbf{g}_{\mathrm{SIM}}$ at the
$k$-th FAS port. -/
def portComplexGain (hk gSIM : Fin M → ℂ) : ℂ :=
  hk ⬝ᵥ gSIM

/-- Unfolds `portComplexGain` to the bilinear dot product $\mathbf{h}_k^{\mathsf{T}}
\mathbf{g}_{\mathrm{SIM}}$. -/
theorem portComplexGain_def (hk gSIM : Fin M → ℂ) :
    portComplexGain hk gSIM = hk ⬝ᵥ gSIM := by rfl

/-- Received baseband signal $y_k = \sqrt{P}\,\mathbf{h}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}\,x
+ n_k$ at the $k$-th FAS port. -/
def receivedSignal (P : ℝ) (hk gSIM : Fin M → ℂ) (x nk : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * portComplexGain hk gSIM * x + nk

/-- Unfolds `receivedSignal` in terms of `portComplexGain`. -/
theorem receivedSignal_def (P : ℝ) (hk gSIM : Fin M → ℂ) (x nk : ℂ) :
    receivedSignal P hk gSIM x nk = (Real.sqrt P : ℂ) * portComplexGain hk gSIM * x + nk := by rfl

/-- Instantaneous signal-to-noise ratio $\gamma_k = \frac{P\,|C_k|^2}{\sigma^2}$ at the $k$-th FAS
port. -/
def portSNR (P σSq : ℝ) (Ck : ℂ) : ℝ :=
  P * ‖Ck‖ ^ 2 / σSq

/-- Unfolds `portSNR` to $P\,\|C_k\|^2 / \sigma^2$. -/
theorem portSNR_def (P σSq : ℝ) (Ck : ℂ) :
    portSNR P σSq Ck = P * ‖Ck‖ ^ 2 / σSq := by rfl

/-- Maximum port envelope $\max_{k} |C_k|$ across all FAS ports indexed by a nonempty finite type
`ι` (instantiating to both `Fin N` and the BDMA partitioned index `Σ b : Fin B, Fin (L b)`). -/
def maxPortEnvelope [Fintype ι] [Nonempty ι] (C : ι → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖C k‖)

/-- Unfolds `maxPortEnvelope` to the supremum of $\|C_k\|$ over `Finset.univ`. -/
theorem maxPortEnvelope_def [Fintype ι] [Nonempty ι] (C : ι → ℂ) :
    maxPortEnvelope C = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖C k‖) := by rfl

theorem le_maxPortEnvelope [Fintype ι] [Nonempty ι] (C : ι → ℂ) (k : ι) :
    ‖C k‖ ≤ maxPortEnvelope C :=
  Finset.le_sup' (fun i ↦ ‖C i‖) (Finset.mem_univ k)

theorem maxPortEnvelope_nonneg [Fintype ι] [Nonempty ι] (C : ι → ℂ) :
    0 ≤ maxPortEnvelope C := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact (norm_nonneg (C k₀)).trans (le_maxPortEnvelope C k₀)

theorem maxPortEnvelope_lt_iff [Fintype ι] [Nonempty ι] (C : ι → ℂ) (r : ℝ) :
    maxPortEnvelope C < r ↔ ∀ k : ι, ‖C k‖ < r := by
  rw [maxPortEnvelope_def, Finset.sup'_lt_iff]
  simp

theorem maxPortEnvelope_le_iff [Fintype ι] [Nonempty ι] (C : ι → ℂ) (r : ℝ) :
    maxPortEnvelope C ≤ r ↔ ∀ k : ι, ‖C k‖ ≤ r := by
  rw [maxPortEnvelope_def, Finset.sup'_le_iff]
  simp

/-- Post-selection SNR $\gamma = \frac{P \max_k |C_k|^2}{\sigma^2}$ obtained by selecting the
optimal FAS port $k^\star \in \arg\max_k |C_k|$. -/
def postSelectionSNR [Fintype ι] [Nonempty ι] (P σSq : ℝ) (C : ι → ℂ) : ℝ :=
  P * maxPortEnvelope C ^ 2 / σSq

/-- Unfolds `postSelectionSNR` to $P\,(\max_k \|C_k\|)^2 / \sigma^2$. -/
theorem postSelectionSNR_def [Fintype ι] [Nonempty ι] (P σSq : ℝ) (C : ι → ℂ) :
    postSelectionSNR P σSq C = P * maxPortEnvelope C ^ 2 / σSq := by rfl

/-- Port selection: there exists an activated port $k^\star \in \iota$ that maximizes
$|C_k|$ and achieves the post-selection SNR $\gamma = \gamma_{k^\star}$. -/
theorem exists_port_achieving_postSelectionSNR [Fintype ι] [Nonempty ι] (P σSq : ℝ) (C : ι → ℂ) :
    ∃ kStar : ι, ‖C kStar‖ = maxPortEnvelope C ∧
      (∀ k : ι, ‖C k‖ ≤ ‖C kStar‖) ∧
      postSelectionSNR P σSq C = portSNR P σSq (C kStar) := by
  obtain ⟨kStar, _, hkStar⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : ι ↦ ‖C k‖)
  have hkEq : ‖C kStar‖ = maxPortEnvelope C := by
    rw [maxPortEnvelope_def, hkStar]
  refine ⟨kStar, hkEq, fun k ↦ hkEq.symm ▸ le_maxPortEnvelope C k, ?_⟩
  rw [postSelectionSNR_def, portSNR_def, hkEq]

/-- Envelope-squared threshold $\gamma_{\mathrm{th}} = \frac{(2^R - 1)\sigma^2}{P}$ corresponding to
target transmission rate $R$ (in bps/Hz), noise variance $\sigma^2$, and transmit power $P$. -/
def snrThreshold (R σSq P : ℝ) : ℝ :=
  ((2 : ℝ) ^ R - 1) * σSq / P

/-- Unfolds `snrThreshold` to $(2^R - 1)\sigma^2 / P$. -/
theorem snrThreshold_def (R σSq P : ℝ) :
    snrThreshold R σSq P = ((2 : ℝ) ^ R - 1) * σSq / P := by rfl

theorem snrThreshold_nonneg {R σSq P : ℝ} (hR : 0 ≤ R) (hσ : 0 ≤ σSq) (hP : 0 < P) :
    0 ≤ snrThreshold R σSq P := by
  rw [snrThreshold_def]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h2) hσ) hP.le

theorem snrThreshold_pos {R σSq P : ℝ} (hR : 0 < R) (hσ : 0 < σSq) (hP : 0 < P) :
    0 < snrThreshold R σSq P := by
  rw [snrThreshold_def]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  exact div_pos (mul_pos (sub_pos.mpr h2) hσ) hP

/-- Equivalence of the Shannon rate outage condition $\log_2(1 + \gamma) < R$ and the simultaneous
port-envelope threshold condition $\forall k, |C_k| < \sqrt{\gamma_{\mathrm{th}}}$. -/
theorem outage_rate_lt_iff_forall [Fintype ι] [Nonempty ι] {P σSq R : ℝ} (hP : 0 < P)
    (hσ : 0 < σSq) (C : ι → ℂ) :
    Real.logb 2 (1 + postSelectionSNR P σSq C) < R ↔
      ∀ k : ι, ‖C k‖ < Real.sqrt (snrThreshold R σSq P) := by
  have hγ_nonneg : 0 ≤ postSelectionSNR P σSq C := by
    rw [postSelectionSNR_def]
    positivity
  have h1γ : 0 < 1 + postSelectionSNR P σSq C := by linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) h1γ, ← lt_sub_iff_add_lt',
    postSelectionSNR_def, div_lt_iff₀ hσ, ← lt_div_iff₀' hP, ← snrThreshold_def,
    ← Real.sqrt_lt_sqrt_iff (sq_nonneg _), Real.sqrt_sq (maxPortEnvelope_nonneg C),
    maxPortEnvelope_lt_iff]

end ReceivedSignalAndSNR

/-! ### 4. Core analytic carriers for outage probability and optimization -/

section AnalyticCarriers

variable {M : ℕ}

/-- Effective NLoS variance
$\tilde{\sigma}^2 = \frac{\alpha}{K + 1}\,\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ of the projected
Gaussian components $Z_1 = \tilde{\mathbf{h}}_b^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$ and
$Z_2 = \mathbf{e}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$. -/
def effectiveVariance (α K : ℝ) (gSIM : Fin M → ℂ) : ℝ :=
  α / (K + 1) * ∑ m : Fin M, ‖gSIM m‖ ^ 2

/-- Unfolds `effectiveVariance` to
$\frac{\alpha}{K + 1}\sum_m \|(\mathbf{g}_{\mathrm{SIM}})_m\|^2$. -/
theorem effectiveVariance_def (α K : ℝ) (gSIM : Fin M → ℂ) :
    effectiveVariance α K gSIM = α / (K + 1) * ∑ m : Fin M, ‖gSIM m‖ ^ 2 := by rfl

/-- Deterministic line-of-sight projection
$\delta = \sqrt{\frac{\alpha K}{K + 1}}\,\bar{\mathbf{h}}^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}
\in \mathbb{C}$. -/
def losComponent (α K : ℝ) (hBar gSIM : Fin M → ℂ) : ℂ :=
  (Real.sqrt (α * K / (K + 1)) : ℂ) * (hBar ⬝ᵥ gSIM)

/-- Unfolds `losComponent` to $\sqrt{\frac{\alpha K}{K + 1}}\,(\bar{\mathbf{h}} \cdot
\mathbf{g}_{\mathrm{SIM}})$. -/
theorem losComponent_def (α K : ℝ) (hBar gSIM : Fin M → ℂ) :
    losComponent α K hBar gSIM = (Real.sqrt (α * K / (K + 1)) : ℂ) * (hBar ⬝ᵥ gSIM) := by rfl

/-- Conditional Rician probability density function $f_{C_k \mid \Delta_b}(r_k \mid r_b)$ of the
$k$-th port envelope $C_k = |\mathbf{h}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}|$ given the common
intra-block envelope $\Delta_b = r_b$:
$$f_{C_k \mid \Delta_b}(r_k \mid r_b) = \frac{2 r_k}{\tilde{\sigma}^2(1 - \mu_b^2)}
\exp\!\left(-\frac{r_k^2 + r_b^2}{\tilde{\sigma}^2(1 - \mu_b^2)}\right)
I_0\!\left(\frac{2 r_k r_b}{\tilde{\sigma}^2(1 - \mu_b^2)}\right).$$ -/
def condPortEnvelopePDF (σTildeSq μb rb rk : ℝ) : ℝ :=
  2 * rk / (σTildeSq * (1 - μb ^ 2)) *
    Real.exp (-(rk ^ 2 + rb ^ 2) / (σTildeSq * (1 - μb ^ 2))) *
    Real.besselI 0 (2 * rk * rb / (σTildeSq * (1 - μb ^ 2)))

/-- Unfolds `condPortEnvelopePDF` to its closed-form Rician expression. -/
theorem condPortEnvelopePDF_def (σTildeSq μb rb rk : ℝ) :
    condPortEnvelopePDF σTildeSq μb rb rk =
      2 * rk / (σTildeSq * (1 - μb ^ 2)) *
        Real.exp (-(rk ^ 2 + rb ^ 2) / (σTildeSq * (1 - μb ^ 2))) *
        Real.besselI 0 (2 * rk * rb / (σTildeSq * (1 - μb ^ 2))) := by rfl

/-- Marginal Rician probability density function $f_{\Delta_b}(r_b)$ of the common intra-block
envelope $\Delta_b = |\delta + \mu_b \tilde{\mathbf{h}}_b^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}|$:
$$f_{\Delta_b}(r_b) = \frac{2 r_b}{\tilde{\sigma}^2 \mu_b^2}
\exp\!\left(-\frac{r_b^2 + |\delta|^2}{\tilde{\sigma}^2 \mu_b^2}\right)
I_0\!\left(\frac{2 r_b |\delta|}{\tilde{\sigma}^2 \mu_b^2}\right).$$ -/
def blockCommonEnvelopePDF (σTildeSq μb absDelta rb : ℝ) : ℝ :=
  2 * rb / (σTildeSq * μb ^ 2) *
    Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
    Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2))

/-- Unfolds `blockCommonEnvelopePDF` to its closed-form Rician expression. -/
theorem blockCommonEnvelopePDF_def (σTildeSq μb absDelta rb : ℝ) :
    blockCommonEnvelopePDF σTildeSq μb absDelta rb =
      2 * rb / (σTildeSq * μb ^ 2) *
        Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
        Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2)) := by rfl

/-- Conditional joint PDF of the port envelopes $\{C_k\}_{k \in \mathcal{K}_b}$ within the $b$-th
BDMA block given $\Delta_b = r_b$, formed as the product of the conditionally independent port
densities. -/
def jointCondBlockEnvelopePDF {Lb : ℕ} (σTildeSq μb rb : ℝ) (r : Fin Lb → ℝ) : ℝ :=
  ∏ k : Fin Lb, condPortEnvelopePDF σTildeSq μb rb (r k)

/-- Unfolds `jointCondBlockEnvelopePDF` to the product of `condPortEnvelopePDF` over the block. -/
theorem jointCondBlockEnvelopePDF_def {Lb : ℕ} (σTildeSq μb rb : ℝ) (r : Fin Lb → ℝ) :
    jointCondBlockEnvelopePDF σTildeSq μb rb r =
      ∏ k : Fin Lb, condPortEnvelopePDF σTildeSq μb rb (r k) := by rfl

/-- Normalized Marcum scale factor $\sqrt{\frac{2}{\tilde{\sigma}^2(1 - \mu_b^2)}}$ for the $b$-th
BDMA block. -/
def marcumScale (σTildeSq μb : ℝ) : ℝ :=
  Real.sqrt (2 / (σTildeSq * (1 - μb ^ 2)))

/-- Unfolds `marcumScale` to $\sqrt{2 / (\tilde{\sigma}^2(1 - \mu_b^2))}$. -/
theorem marcumScale_def (σTildeSq μb : ℝ) :
    marcumScale σTildeSq μb = Real.sqrt (2 / (σTildeSq * (1 - μb ^ 2))) := by rfl

/-- Joint cumulative distribution function $F_{C_1,\ldots,C_N}(r_1,\ldots,r_N)$ of the $N$ port
envelopes under the $B$-block BDMA model, expressed using canonical `ProbabilityTheory.marcumQ1`:
$$F_{C_1,\ldots,C_N}(r) = \prod_{b=1}^{B} \int_0^\infty f_{\Delta_b}(r_b)
\prod_{k \in \mathcal{K}_b} \Bigl[1 - Q_1\bigl(\kappa_b r_b,\, \kappa_b r_{b,k}\bigr)\Bigr]
\mathrm{d}r_b,$$
where $\kappa_b = \sqrt{\frac{2}{\tilde{\sigma}^2(1 - \mu_b^2)}}$. -/
def bdmaJointCDF {B : ℕ} (L : Fin B → ℕ) (σTildeSq absDelta : ℝ) (μ : Fin B → ℝ)
    (r : ∀ b : Fin B, Fin (L b) → ℝ) : ℝ :=
  ∏ b : Fin B, ∫ rb in Ioi (0 : ℝ),
    blockCommonEnvelopePDF σTildeSq (μ b) absDelta rb *
      ∏ k : Fin (L b),
        (1 - ProbabilityTheory.marcumQ1 (marcumScale σTildeSq (μ b) * rb)
          (marcumScale σTildeSq (μ b) * r b k))

/-- Unfolds `bdmaJointCDF` to the product of block integrals. -/
theorem bdmaJointCDF_def {B : ℕ} (L : Fin B → ℕ) (σTildeSq absDelta : ℝ) (μ : Fin B → ℝ)
    (r : ∀ b : Fin B, Fin (L b) → ℝ) :
    bdmaJointCDF L σTildeSq absDelta μ r =
      ∏ b : Fin B, ∫ rb in Ioi (0 : ℝ),
        blockCommonEnvelopePDF σTildeSq (μ b) absDelta rb *
          ∏ k : Fin (L b),
            (1 - ProbabilityTheory.marcumQ1 (marcumScale σTildeSq (μ b) * rb)
              (marcumScale σTildeSq (μ b) * r b k)) := by rfl

/-- Single-block outage integral $J_b(\tilde{\sigma}^2, |\delta|)$ expressed using canonical
`ProbabilityTheory.marcumQ1`:
$$J_b = \int_0^\infty f_{\Delta_b}(r_b) \left[1 - Q_1\!\left(
\sqrt{\frac{2}{\tilde{\sigma}^2(1 - \mu_b^2)}}\,r_b,\,
\sqrt{\frac{2\gamma_{\mathrm{th}}}{\tilde{\sigma}^2(1 - \mu_b^2)}}\right)\right]^{L_b}
\mathrm{d}r_b.$$ -/
def blockOutageIntegral (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) : ℝ :=
  ∫ rb in Ioi (0 : ℝ),
    blockCommonEnvelopePDF σTildeSq μb absDelta rb *
      (1 - ProbabilityTheory.marcumQ1 (marcumScale σTildeSq μb * rb)
        (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ Lb

/-- Unfolds `blockOutageIntegral` to the integral over $r_b \in (0, \infty)$. -/
theorem blockOutageIntegral_def (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) :
    blockOutageIntegral Lb σTildeSq μb absDelta γth =
      ∫ rb in Ioi (0 : ℝ),
        blockCommonEnvelopePDF σTildeSq μb absDelta rb *
          (1 - ProbabilityTheory.marcumQ1 (marcumScale σTildeSq μb * rb)
            (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ Lb := by rfl

/-- Overall closed-form outage probability $P_{\mathrm{out}} = \prod_{b=1}^{B}
J_b(\tilde{\sigma}^2, |\delta|)$ of the SIM-assisted fluid antenna system under BDMA. -/
def outageProbability {B : ℕ} (L : Fin B → ℕ) (σTildeSq absDelta γth : ℝ) (μ : Fin B → ℝ) : ℝ :=
  ∏ b : Fin B, blockOutageIntegral (L b) σTildeSq (μ b) absDelta γth

/-- Unfolds `outageProbability` to the product of `blockOutageIntegral` across all $B$ blocks. -/
theorem outageProbability_def {B : ℕ} (L : Fin B → ℕ) (σTildeSq absDelta γth : ℝ)
    (μ : Fin B → ℝ) :
    outageProbability L σTildeSq absDelta γth μ =
      ∏ b : Fin B, blockOutageIntegral (L b) σTildeSq (μ b) absDelta γth := by rfl

end AnalyticCarriers

end Papers.arxiv_2605_22053

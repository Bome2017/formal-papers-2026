module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Decoder-Only Transformer Dynamics, Final-Token Reduction, and Activation Steering

Formalization of the architectural and steered dynamical-system foundations in Section 3
(`Preliminaries and Problem Statement`, Section 3.1 linearization `\label{lqr_linearization}`, and
Section 3.2 `Activation Steering and Problem Statement`) of Julian Skifstad, Xinyue
Annie Yang, and Glen Chou, *"Local Linearity of LLMs Enables Activation Steering via Model-Based
Linear Optimal Control"* (`arXiv:2604.19018v1`):

- **Decoder-only transformer architecture**:
  residual self-attention update `Papers.arxiv_2604_19018.attnResidual`, full pre-norm block
  `Papers.arxiv_2604_19018.transformerBlock`, layerwise unsteered rollout
  `Papers.arxiv_2604_19018.unsteeredRollout` (and 1-indexed composition matching Eq. (1)),
  decoder-only LLM `Papers.arxiv_2604_19018.decoderLLM`, and reduction of all-token sequence
  embeddings `Fin (P + 1) → E` (or prompt matrices `Matrix (Fin (P + 1)) (Fin d) ℝ`) to the final
  token via `Papers.arxiv_2604_19018.lastTokenEmbedding` and
  `Papers.arxiv_2604_19018.lastTokenEmbedding_unsteeredRollout_transformerBlock`.
- **Activation-steered LLM dynamics**:
  controlled layer step `Papers.arxiv_2604_19018.steeredStep` ($\rho_k(z_k, u_k) = \phi_k(z_k) +
  u_k$), open-loop and closed-loop rollouts `Papers.arxiv_2604_19018.controlledRollout` and
  `Papers.arxiv_2604_19018.steeredRollout`, steered model `Papers.arxiv_2604_19018.steeredLLM`,
  and final-token reduction `Papers.arxiv_2604_19018.lastTokenEmbedding_steeredRollout`.
- **First-order Taylor linearization and transformer block Jacobian**:
  `Papers.arxiv_2604_19018.nonlinearTaylorApprox`, exact state/control Jacobians
  `Papers.arxiv_2604_19018.fderiv_steeredStep_fst` and
  `Papers.arxiv_2604_19018.fderiv_steeredStep_snd`, and the chain-rule Fréchet derivative of
  a differentiable pre-norm transformer block
  `Papers.arxiv_2604_19018.hasFDerivAt_transformerBlock`.

## Main declarations

- `Papers.arxiv_2604_19018.attnResidual`, `Papers.arxiv_2604_19018.transformerBlock`,
  `Papers.arxiv_2604_19018.unsteeredRollout`, `Papers.arxiv_2604_19018.decoderLLM`,
  `Papers.arxiv_2604_19018.transformerBlockDecoderLLM`,
  `Papers.arxiv_2604_19018.oneIndexedRollout`, `Papers.arxiv_2604_19018.oneIndexedDecoderLLM`.
- `Papers.arxiv_2604_19018.lastTokenEmbedding`, `Papers.arxiv_2604_19018.lastRowEmbedding`,
  `Papers.arxiv_2604_19018.lastTokenEmbedding_unsteeredRollout`,
  `Papers.arxiv_2604_19018.lastTokenEmbedding_unsteeredRollout_transformerBlock`.
- `Papers.arxiv_2604_19018.steeredStep`, `Papers.arxiv_2604_19018.controlledRollout`,
  `Papers.arxiv_2604_19018.steeredRollout`, `Papers.arxiv_2604_19018.steeredLLM`,
  `Papers.arxiv_2604_19018.oneIndexedSteeredLLM`,
  `Papers.arxiv_2604_19018.lastTokenEmbedding_steeredRollout`.
- `Papers.arxiv_2604_19018.nonlinearTaylorApprox`,
  `Papers.arxiv_2604_19018.fderiv_steeredStep_fst`,
  `Papers.arxiv_2604_19018.fderiv_steeredStep_snd`,
  `Papers.arxiv_2604_19018.nonlinearTaylorApprox_steeredStep`,
  `Papers.arxiv_2604_19018.hasFDerivAt_transformerBlock`,
  `Papers.arxiv_2604_19018.fderiv_transformerBlock`.

## Source correspondence

- `arxiv_version.tex`, Section 3.

## Formalization Notes

None in the architectural and steered dynamics definitions of Section 3.
-/

public section

namespace Papers.arxiv_2604_19018

/-! ### 1. Pre-norm decoder-only transformer architecture -/

section TransformerArchitecture

variable {Prompt V E : Type*}

/-- The intermediate attention-residual representation
$z_{\mathrm{attn}} := z + \mathrm{Attn}(\mathrm{Norm}(z))$ of a pre-norm transformer block
(Eq. `\eqref{transformer}`). -/
def attnResidual [Add E] (norm attn : E → E) (z : E) : E :=
  z + attn (norm z)

theorem attnResidual_def [Add E] (norm attn : E → E) (z : E) :
    attnResidual norm attn z = z + attn (norm z) := by rfl

@[simp, grind =]
lemma attnResidual_zero_attn [AddZeroClass E] (norm : E → E) (z : E) :
    attnResidual norm (fun _ ↦ 0) z = z :=
  add_zero z

/-- A pre-norm decoder-only transformer block
$\phi_k(z_k) := z_{\mathrm{attn}} + \mathrm{MLP}_k(\mathrm{Norm}(z_{\mathrm{attn}}))$ with
$z_{\mathrm{attn}} := z_k + \mathrm{Attn}_k(\mathrm{Norm}(z_k))$ (Eq. `\eqref{transformer}`). -/
def transformerBlock [Add E] (norm attn mlp : E → E) (z : E) : E :=
  let zAttn := attnResidual norm attn z
  zAttn + mlp (norm zAttn)

theorem transformerBlock_def [Add E] (norm attn mlp : E → E) (z : E) :
    transformerBlock norm attn mlp z =
      attnResidual norm attn z + mlp (norm (attnResidual norm attn z)) := by rfl

@[simp, grind =]
lemma transformerBlock_zero_mlp [AddZeroClass E] (norm attn : E → E) (z : E) :
    transformerBlock norm attn (fun _ ↦ 0) z = attnResidual norm attn z :=
  add_zero _

@[grind =]
lemma transformerBlock_zero_attn_zero_mlp [AddZeroClass E] (norm : E → E) (z : E) :
    transformerBlock norm (fun _ ↦ 0) (fun _ ↦ 0) z = z := by
  simp [transformerBlock_def]

/-- Layer-wise unsteered latent activation rollout $z_{k+1} = \phi_k(z_k)$ initialized at $z_0$
(Eq. `\eqref{transformer}`). -/
def unsteeredRollout (ϕ : ℕ → E → E) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => ϕ k (unsteeredRollout ϕ z₀ k)

theorem unsteeredRollout_def (ϕ : ℕ → E → E) (z₀ : E) :
    unsteeredRollout ϕ z₀ = Nat.rec z₀ (fun k zk ↦ ϕ k zk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (ϕ k) ih

@[simp, grind =]
lemma unsteeredRollout_zero (ϕ : ℕ → E → E) (z₀ : E) :
    unsteeredRollout ϕ z₀ 0 = z₀ := by rfl

@[simp, grind =]
lemma unsteeredRollout_succ (ϕ : ℕ → E → E) (z₀ : E) (k : ℕ) :
    unsteeredRollout ϕ z₀ (k + 1) = ϕ k (unsteeredRollout ϕ z₀ k) := by rfl

@[simp, grind =]
lemma unsteeredRollout_id (z₀ : E) (k : ℕ) :
    unsteeredRollout (fun _ z ↦ z) z₀ k = z₀ := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- An $\ell$-layer decoder-only large language model
$M(p) := \mathrm{Unembed}(\phi_{\ell-1}(\cdots \phi_0(\mathrm{Embed}(p))\cdots))$
(Eq. `\eqref{llm}`). -/
def decoderLLM (embed : Prompt → E) (unembed : E → V) (ϕ : ℕ → E → E) (ℓ : ℕ) (p : Prompt) : V :=
  unembed (unsteeredRollout ϕ (embed p) ℓ)

theorem decoderLLM_def (embed : Prompt → E) (unembed : E → V) (ϕ : ℕ → E → E) (ℓ : ℕ)
    (p : Prompt) :
    decoderLLM embed unembed ϕ ℓ p = unembed (unsteeredRollout ϕ (embed p) ℓ) := by rfl

@[simp, grind =]
lemma decoderLLM_zero (embed : Prompt → E) (unembed : E → V) (ϕ : ℕ → E → E) (p : Prompt) :
    decoderLLM embed unembed ϕ 0 p = unembed (embed p) := by rfl

/-- Decoder-only LLM built directly from pre-norm transformer blocks $\phi_k =
\mathrm{transformerBlock}(\mathrm{Norm}_k, \mathrm{Attn}_k, \mathrm{MLP}_k)$
(Eqs. `\eqref{llm}` and `\eqref{transformer}`). -/
def transformerBlockDecoderLLM [Add E] (embed : Prompt → E) (unembed : E → V)
    (norm attn mlp : ℕ → E → E) (ℓ : ℕ) (p : Prompt) : V :=
  decoderLLM embed unembed (fun k ↦ transformerBlock (norm k) (attn k) (mlp k)) ℓ p

theorem transformerBlockDecoderLLM_def [Add E] (embed : Prompt → E) (unembed : E → V)
    (norm attn mlp : ℕ → E → E) (ℓ : ℕ) (p : Prompt) :
    transformerBlockDecoderLLM embed unembed norm attn mlp ℓ p =
      unembed
        (unsteeredRollout (fun k ↦ transformerBlock (norm k) (attn k) (mlp k)) (embed p) ℓ) := by
  rfl

/-- 1-indexed layer rollout matching Eq. `\eqref{llm}`: $z_1 = z_{\mathrm{init}}$ and
$z_{k+1} = \phi^{(k)}(z_k)$ for $k \ge 1$. -/
def oneIndexedRollout (ϕ : ℕ → E → E) (z₁ : E) (k : ℕ) : E :=
  unsteeredRollout (fun i ↦ ϕ (i + 1)) z₁ (k - 1)

theorem oneIndexedRollout_def (ϕ : ℕ → E → E) (z₁ : E) (k : ℕ) :
    oneIndexedRollout ϕ z₁ k = unsteeredRollout (fun i ↦ ϕ (i + 1)) z₁ (k - 1) := by rfl

@[simp, grind =]
lemma oneIndexedRollout_one (ϕ : ℕ → E → E) (z₁ : E) :
    oneIndexedRollout ϕ z₁ 1 = z₁ := by rfl

@[simp, grind =]
lemma oneIndexedRollout_succ_of_pos (ϕ : ℕ → E → E) (z₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    oneIndexedRollout ϕ z₁ (k + 1) = ϕ k (oneIndexedRollout ϕ z₁ k) := by
  have hksub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [oneIndexedRollout_def, oneIndexedRollout_def, Nat.add_sub_cancel, ← hksub,
    unsteeredRollout_succ, hksub]

/-- Explicit composition equivalence with Eq. `\eqref{llm}`:
$M(p) = \mathrm{Unembed} \circ \phi^{(\ell)} \circ \dots \circ \phi^{(1)} \circ
\mathrm{Embed}(p)$. -/
def oneIndexedDecoderLLM (embed : Prompt → E) (unembed : E → V) (ϕ : ℕ → E → E) (ℓ : ℕ)
    (p : Prompt) : V :=
  unembed ((List.range ℓ).foldl (fun z i ↦ ϕ (i + 1) z) (embed p))

theorem oneIndexedDecoderLLM_def (embed : Prompt → E) (unembed : E → V) (ϕ : ℕ → E → E) (ℓ : ℕ)
    (p : Prompt) :
    oneIndexedDecoderLLM embed unembed ϕ ℓ p =
      unembed ((List.range ℓ).foldl (fun z i ↦ ϕ (i + 1) z) (embed p)) := by rfl

/-- `oneIndexedDecoderLLM` coincides with `decoderLLM` applied to the shifted layer sequence
$i \mapsto \phi^{(i+1)}$. -/
theorem oneIndexedDecoderLLM_eq_decoderLLM (embed : Prompt → E) (unembed : E → V) (ϕ : ℕ → E → E)
    (ℓ : ℕ) (p : Prompt) :
    oneIndexedDecoderLLM embed unembed ϕ ℓ p =
      decoderLLM embed unembed (fun i ↦ ϕ (i + 1)) ℓ p := by
  rw [oneIndexedDecoderLLM_def, decoderLLM_def]
  congr 1
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      unsteeredRollout_succ]

/-! ### 2. Sequence-of-token embeddings and final-token reduction (Section 3, line 137) -/

/-- Extraction of the final-token embedding $Z(P) \in E$ from a sequence of $P + 1$ token
embeddings $Z \in E^{P + 1}$ (Section 3, reduction from $\mathbb{R}^{(P+1)\times d}$ to
$\mathbb{R}^d$). -/
def lastTokenEmbedding {P : ℕ} (Z : Fin (P + 1) → E) : E :=
  Z (Fin.last P)

theorem lastTokenEmbedding_def {P : ℕ} (Z : Fin (P + 1) → E) :
    lastTokenEmbedding Z = Z (Fin.last P) := by rfl

@[simp, grind =]
lemma lastTokenEmbedding_apply {P : ℕ} (Z : Fin (P + 1) → E) :
    lastTokenEmbedding Z = Z (Fin.last P) := by rfl

/-- Final-token embedding extracted as an `EuclideanSpace ℝ (Fin d)` vector from a token matrix
$Z \in \mathbb{R}^{(P + 1) \times d}$ (Section 3, `Embed : V^P → ℝ^{P×d}`). -/
def lastRowEmbedding {P d : ℕ} (Z : Matrix (Fin (P + 1)) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (lastTokenEmbedding Z)

theorem lastRowEmbedding_def {P d : ℕ} (Z : Matrix (Fin (P + 1)) (Fin d) ℝ) :
    lastRowEmbedding Z = WithLp.toLp 2 (Z (Fin.last P)) := by rfl

/-- In an autoregressive decoder-only transformer whose full-prompt layers $\Phi_k$ act on the
final token position via reduced maps $\phi_k \colon E \to E$, the final-token embedding at layer
$k$ coincides with the reduced $E$-valued rollout `unsteeredRollout ϕ (lastTokenEmbedding Z₀) k`. -/
theorem lastTokenEmbedding_unsteeredRollout {P : ℕ}
    (Φ : ℕ → (Fin (P + 1) → E) → (Fin (P + 1) → E))
    (ϕ : ℕ → E → E) (hlast : ∀ k Z, lastTokenEmbedding (Φ k Z) = ϕ k (lastTokenEmbedding Z))
    (Z₀ : Fin (P + 1) → E) (k : ℕ) :
    lastTokenEmbedding (unsteeredRollout Φ Z₀ k) =
      unsteeredRollout ϕ (lastTokenEmbedding Z₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unsteeredRollout_succ, hlast, ih, unsteeredRollout_succ]

/-- When the layer normalization, causal self-attention, and token-wise MLP of a full-prompt
pre-norm transformer block act on the final token position via reduced maps
$\mathrm{Norm}_{\mathrm{last}}, \mathrm{Attn}_{\mathrm{last}}, \mathrm{MLP}_{\mathrm{last}} \colon
E \to E$, the full-sequence transformer rollout on $E^{P + 1}$ induces the exact reduced
$E$-valued transformer block rollout on the final token (Section 3, `\eqref{transformer}` and
line 137). -/
theorem lastTokenEmbedding_unsteeredRollout_transformerBlock [Add E] {P : ℕ}
    (norm attn mlp : ℕ → (Fin (P + 1) → E) → (Fin (P + 1) → E))
    (normLast attnLast mlpLast : ℕ → E → E)
    (hnorm : ∀ k Z, lastTokenEmbedding (norm k Z) = normLast k (lastTokenEmbedding Z))
    (hattn : ∀ k Z, lastTokenEmbedding (attn k Z) = attnLast k (lastTokenEmbedding Z))
    (hmlp : ∀ k Z, lastTokenEmbedding (mlp k Z) = mlpLast k (lastTokenEmbedding Z))
    (Z₀ : Fin (P + 1) → E) (k : ℕ) :
    lastTokenEmbedding
        (unsteeredRollout (fun j ↦ transformerBlock (norm j) (attn j) (mlp j)) Z₀ k) =
      unsteeredRollout
        (fun j ↦ transformerBlock (normLast j) (attnLast j) (mlpLast j))
        (lastTokenEmbedding Z₀) k := by
  refine lastTokenEmbedding_unsteeredRollout _ _ (fun j Z ↦ ?_) Z₀ k
  have hres : lastTokenEmbedding (attnResidual (norm j) (attn j) Z) =
      attnResidual (normLast j) (attnLast j) (lastTokenEmbedding Z) := by
    rw [lastTokenEmbedding_def (attnResidual (norm j) (attn j) Z), attnResidual_def, Pi.add_apply,
      attnResidual_def, ← lastTokenEmbedding_def Z,
      ← lastTokenEmbedding_def (attn j (norm j Z)), hattn j (norm j Z), hnorm j Z]
  rw [lastTokenEmbedding_def (transformerBlock (norm j) (attn j) (mlp j) Z),
    transformerBlock_def, Pi.add_apply, transformerBlock_def,
    ← lastTokenEmbedding_def (attnResidual (norm j) (attn j) Z), hres,
    ← lastTokenEmbedding_def (mlp j (norm j (attnResidual (norm j) (attn j) Z))),
    hmlp j _, hnorm j _, hres]

end TransformerArchitecture

/-! ### 3. Activation-steered LLM dynamics -/

section SteeredRollout

variable {Prompt V E : Type*}

/-- Controlled transformer layer dynamics $\rho_k(z_k, u_k) := \phi_k(z_k) + u_k$ with additive
activation perturbation $u_k$ (Eq. `\eqref{steered_transformer}`). -/
def steeredStep [Add E] (ϕ : E → E) (z u : E) : E :=
  ϕ z + u

theorem steeredStep_def [Add E] (ϕ : E → E) (z u : E) :
    steeredStep ϕ z u = ϕ z + u := by rfl

@[grind =]
lemma steeredStep_apply [Add E] (ϕ : E → E) (z u : E) :
    steeredStep ϕ z u = ϕ z + u := by rfl

@[simp, grind =]
lemma steeredStep_zero [AddZeroClass E] (ϕ : E → E) (z : E) :
    steeredStep ϕ z 0 = ϕ z :=
  add_zero (ϕ z)

/-- Open-loop controlled activation trajectory $z_{k+1} = \rho_k(z_k, u_k) = \phi_k(z_k) + u_k$
under an intervention sequence $u \colon \mathbb{N} \to E$ (Eq. `\eqref{steered_transformer}`). -/
def controlledRollout [Add E] (ϕ : ℕ → E → E) (z₀ : E) (u : ℕ → E) : ℕ → E
  | 0 => z₀
  | k + 1 => steeredStep (ϕ k) (controlledRollout ϕ z₀ u k) (u k)

theorem controlledRollout_def [Add E] (ϕ : ℕ → E → E) (z₀ : E) (u : ℕ → E) :
    controlledRollout ϕ z₀ u = Nat.rec z₀ (fun k zk ↦ steeredStep (ϕ k) zk (u k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun zk ↦ steeredStep (ϕ k) zk (u k)) ih

@[simp, grind =]
lemma controlledRollout_zero [Add E] (ϕ : ℕ → E → E) (z₀ : E) (u : ℕ → E) :
    controlledRollout ϕ z₀ u 0 = z₀ := by rfl

@[simp, grind =]
lemma controlledRollout_succ [Add E] (ϕ : ℕ → E → E) (z₀ : E) (u : ℕ → E) (k : ℕ) :
    controlledRollout ϕ z₀ u (k + 1) =
      ϕ k (controlledRollout ϕ z₀ u k) + u k := by rfl

@[simp, grind =]
lemma controlledRollout_zero_control [AddZeroClass E] (ϕ : ℕ → E → E) (z₀ : E) (k : ℕ) :
    controlledRollout ϕ z₀ (fun _ ↦ 0) k = unsteeredRollout ϕ z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [controlledRollout_succ, ih, add_zero, unsteeredRollout_succ]

/-- Closed-loop activation-steered trajectory $z_{k+1} = \rho_k(z_k, \pi_k(z_k)) =
\phi_k(z_k) + \pi_k(z_k)$ under state-feedback control policies $\pi_k \colon E \to E$
(Section 3.2, Eqs. `\eqref{steered_model}` and `\eqref{steered_transformer}`). -/
def steeredRollout [Add E] (ϕ π : ℕ → E → E) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
      let zk := steeredRollout ϕ π z₀ k
      steeredStep (ϕ k) zk (π k zk)

theorem steeredRollout_def [Add E] (ϕ π : ℕ → E → E) (z₀ : E) :
    steeredRollout ϕ π z₀ = Nat.rec z₀ (fun k zk ↦ steeredStep (ϕ k) zk (π k zk)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun zk ↦ steeredStep (ϕ k) zk (π k zk)) ih

@[simp, grind =]
lemma steeredRollout_zero [Add E] (ϕ π : ℕ → E → E) (z₀ : E) :
    steeredRollout ϕ π z₀ 0 = z₀ := by rfl

@[simp, grind =]
lemma steeredRollout_succ [Add E] (ϕ π : ℕ → E → E) (z₀ : E) (k : ℕ) :
    steeredRollout ϕ π z₀ (k + 1) =
      ϕ k (steeredRollout ϕ π z₀ k) + π k (steeredRollout ϕ π z₀ k) := by rfl

/-- The closed-loop trajectory `steeredRollout ϕ π z₀` coincides with the open-loop
`controlledRollout` driven by the realized feedback inputs $u_k = \pi_k(z_k)$. -/
theorem steeredRollout_eq_controlledRollout [Add E] (ϕ π : ℕ → E → E) (z₀ : E) (k : ℕ) :
    steeredRollout ϕ π z₀ k =
      controlledRollout ϕ z₀ (fun i ↦ π i (steeredRollout ϕ π z₀ i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steeredRollout_succ, controlledRollout_succ, ← ih]

@[simp, grind =]
lemma steeredRollout_zero_policy [AddZeroClass E] (ϕ : ℕ → E → E) (z₀ : E) (k : ℕ) :
    steeredRollout ϕ (fun _ _ ↦ 0) z₀ k = unsteeredRollout ϕ z₀ k := by
  rw [steeredRollout_eq_controlledRollout, controlledRollout_zero_control]

/-- The activation-steered decoder-only LLM
$M_{\mathrm{steered}}(q) := \mathrm{Unembed} \circ \rho_\ell \circ \dots \circ \rho_1 \circ
\mathrm{Embed}(q)$ under closed-loop feedback policies $\pi_k \colon E \to E$
(Eq. `\eqref{steered_model}`). -/
def steeredLLM [Add E] (embed : Prompt → E) (unembed : E → V) (ϕ π : ℕ → E → E) (ℓ : ℕ)
    (q : Prompt) : V :=
  unembed (steeredRollout ϕ π (embed q) ℓ)

theorem steeredLLM_def [Add E] (embed : Prompt → E) (unembed : E → V) (ϕ π : ℕ → E → E) (ℓ : ℕ)
    (q : Prompt) :
    steeredLLM embed unembed ϕ π ℓ q = unembed (steeredRollout ϕ π (embed q) ℓ) := by rfl

/-- 1-indexed composition form of the activation-steered decoder-only LLM
$M_{\mathrm{steered}}(q) = \mathrm{Unembed} \circ \rho_\ell(\cdot, \pi_\ell(\cdot)) \circ
\dots \circ \rho_1(\cdot, \pi_1(\cdot)) \circ \mathrm{Embed}(q)$ (Eq. `\eqref{steered_model}`). -/
def oneIndexedSteeredLLM [Add E] (embed : Prompt → E) (unembed : E → V) (ϕ π : ℕ → E → E)
    (ℓ : ℕ) (q : Prompt) : V :=
  unembed ((List.range ℓ).foldl (fun z i ↦ steeredStep (ϕ (i + 1)) z (π (i + 1) z)) (embed q))

theorem oneIndexedSteeredLLM_def [Add E] (embed : Prompt → E) (unembed : E → V) (ϕ π : ℕ → E → E)
    (ℓ : ℕ) (q : Prompt) :
    oneIndexedSteeredLLM embed unembed ϕ π ℓ q =
      unembed
        ((List.range ℓ).foldl (fun z i ↦ steeredStep (ϕ (i + 1)) z (π (i + 1) z)) (embed q)) := by
  rfl

/-- `oneIndexedSteeredLLM` agrees with `steeredLLM` on the shifted layer/policy sequences
$i \mapsto (\phi_{i+1}, \pi_{i+1})$. -/
theorem oneIndexedSteeredLLM_eq_steeredLLM [Add E] (embed : Prompt → E) (unembed : E → V)
    (ϕ π : ℕ → E → E) (ℓ : ℕ) (q : Prompt) :
    oneIndexedSteeredLLM embed unembed ϕ π ℓ q =
      steeredLLM embed unembed (fun i ↦ ϕ (i + 1)) (fun i ↦ π (i + 1)) ℓ q := by
  rw [oneIndexedSteeredLLM_def, steeredLLM_def]
  congr 1
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      steeredRollout_succ, steeredStep_def]

/-- Under the zero control policy $\pi_k \equiv 0$, the steered LLM $M_{\mathrm{steered}}$ coincides
with the base unsteered model $M$. -/
@[simp, grind =]
theorem steeredLLM_zero_policy [AddZeroClass E] (embed : Prompt → E) (unembed : E → V)
    (ϕ : ℕ → E → E) (ℓ : ℕ) (q : Prompt) :
    steeredLLM embed unembed ϕ (fun _ _ ↦ 0) ℓ q = decoderLLM embed unembed ϕ ℓ q := by
  simp [steeredLLM_def, decoderLLM_def]

/-- Under a full-prompt steered policy $\Pi_k$ acting on $E^{P + 1}$ whose final-token action
equals $\pi_k(z_{\mathrm{last}})$ (for instance, zero steering on earlier tokens and $\pi_k$ on the
final token as in Section 3.2, or uniform token-wise steering as in `A-LQR+` Section 8), the
final-token embedding of the full-prompt steered rollout equals `steeredRollout ϕ π`. -/
theorem lastTokenEmbedding_steeredRollout [Add E] {P : ℕ}
    (Φ piFull : ℕ → (Fin (P + 1) → E) → (Fin (P + 1) → E))
    (ϕ π : ℕ → E → E)
    (hlastΦ : ∀ k Z, lastTokenEmbedding (Φ k Z) = ϕ k (lastTokenEmbedding Z))
    (hlastPi : ∀ k Z, lastTokenEmbedding (piFull k Z) = π k (lastTokenEmbedding Z))
    (Z₀ : Fin (P + 1) → E) (k : ℕ) :
    lastTokenEmbedding (steeredRollout Φ piFull Z₀ k) =
      steeredRollout ϕ π (lastTokenEmbedding Z₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [steeredRollout_succ, steeredRollout_succ,
      lastTokenEmbedding_def
        (Φ k (steeredRollout Φ piFull Z₀ k) + piFull k (steeredRollout Φ piFull Z₀ k)),
      Pi.add_apply,
      ← lastTokenEmbedding_def (Φ k (steeredRollout Φ piFull Z₀ k)), hlastΦ, ih,
      ← lastTokenEmbedding_def (piFull k (steeredRollout Φ piFull Z₀ k)), hlastPi, ih]

end SteeredRollout

/-! ### 4. First-order Taylor linearization and transformer block Jacobians -/

section TaylorLinearization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Taylor expansion $f_k(\bar{z}_k, \bar{u}_k) + A_k \delta z_k + B_k \delta u_k$ of a
nonlinear controlled step $f_k \colon E \times F \to E$ about $(\bar{z}_k, \bar{u}_k)$, where
$A_k = (\partial f_k / \partial z)|_{(\bar{z}_k, \bar{u}_k)}$ and
$B_k = (\partial f_k / \partial u)|_{(\bar{z}_k, \bar{u}_k)}$ (Eq. `\eqref{lqr_linearization}`). -/
noncomputable def nonlinearTaylorApprox (f : E → F → E) (zBar : E) (uBar : F)
    (δz : E) (δu : F) : E :=
  f zBar uBar + fderiv ℝ (fun z ↦ f z uBar) zBar δz + fderiv ℝ (fun u ↦ f zBar u) uBar δu

theorem nonlinearTaylorApprox_def (f : E → F → E) (zBar : E) (uBar : F) (δz : E) (δu : F) :
    nonlinearTaylorApprox f zBar uBar δz δu =
      f zBar uBar + fderiv ℝ (fun z ↦ f z uBar) zBar δz +
        fderiv ℝ (fun u ↦ f zBar u) uBar δu := by rfl

@[simp, grind =]
lemma nonlinearTaylorApprox_sub_nominal (f : E → F → E) (zBar : E) (uBar : F)
    (δz : E) (δu : F) :
    nonlinearTaylorApprox f zBar uBar δz δu - f zBar uBar =
      fderiv ℝ (fun z ↦ f z uBar) zBar δz + fderiv ℝ (fun u ↦ f zBar u) uBar δu := by
  rw [nonlinearTaylorApprox_def, add_assoc, add_sub_cancel_left]

/-- The state Jacobian $(\partial \rho_k / \partial z)|_{(z, u)}$ of the steered transformer block
$\rho_k(z, u) = \phi_k(z) + u$ equals $(\partial \phi_k / \partial z)|_z$ (Eq.
`\eqref{eq:linearized_llm}`). -/
@[simp]
theorem fderiv_steeredStep_fst (ϕ : E → E) (z u : E) :
    fderiv ℝ (fun z' ↦ steeredStep ϕ z' u) z = fderiv ℝ ϕ z := by
  change fderiv ℝ (fun z' ↦ ϕ z' + u) z = fderiv ℝ ϕ z
  exact fderiv_add_const u

/-- The control Jacobian $(\partial \rho_k / \partial u)|_{(z, u)}$ of the steered transformer block
$\rho_k(z, u) = \phi_k(z) + u$ equals the identity operator $B_k = I$ (Eq.
`\eqref{eq:linearized_llm}`). -/
@[simp]
theorem fderiv_steeredStep_snd (ϕ : E → E) (z u : E) :
    fderiv ℝ (fun u' ↦ steeredStep ϕ z u') u = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (fun u' ↦ ϕ z + u') u = ContinuousLinearMap.id ℝ E
  rw [fderiv_const_add (ϕ z), fderiv_fun_id]

/-- First-order Taylor approximation of `steeredStep ϕ` about $(\bar{z}_k, \bar{u}_k = 0)$ yields
$\phi_k(\bar{z}_k) + A_k \delta z + \delta u$ with $A_k = D\phi_k(\bar{z}_k)$ and $B_k = I$
(Eqs. `\eqref{lqr_linearization}` and `\eqref{linear_tf}`). -/
@[simp, grind =]
theorem nonlinearTaylorApprox_steeredStep (ϕ : E → E) (zBar δz δu : E) :
    nonlinearTaylorApprox (steeredStep ϕ) zBar 0 δz δu =
      ϕ zBar + fderiv ℝ ϕ zBar δz + δu := by
  rw [nonlinearTaylorApprox_def, fderiv_steeredStep_fst, fderiv_steeredStep_snd, steeredStep_zero,
    ContinuousLinearMap.id_apply]

/-- Exact Fréchet derivative of the attention-residual stage `attnResidual norm attn` by the chain
rule. -/
theorem hasFDerivAt_attnResidual {norm attn : E → E} {z : E}
    {dNorm dAttn : E →L[ℝ] E}
    (hNorm : HasFDerivAt norm dNorm z)
    (hAttn : HasFDerivAt attn dAttn (norm z)) :
    HasFDerivAt (attnResidual norm attn)
      (ContinuousLinearMap.id ℝ E + dAttn.comp dNorm) z :=
  (hasFDerivAt_id z).add (hAttn.comp z hNorm)

/-- Exact Fréchet derivative of a pre-norm transformer block
$\phi_k(z) = z_{\mathrm{attn}} + \mathrm{MLP}(\mathrm{Norm}(z_{\mathrm{attn}}))$ (Eq.
`\eqref{transformer}`). -/
theorem hasFDerivAt_transformerBlock {norm attn mlp : E → E} {z : E}
    {dNormZ dAttn dNormAttn dMlp : E →L[ℝ] E}
    (hNormZ : HasFDerivAt norm dNormZ z)
    (hAttn : HasFDerivAt attn dAttn (norm z))
    (hNormAttn : HasFDerivAt norm dNormAttn (attnResidual norm attn z))
    (hMlp : HasFDerivAt mlp dMlp (norm (attnResidual norm attn z))) :
    let dRes : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + dAttn.comp dNormZ
    HasFDerivAt (transformerBlock norm attn mlp)
      (dRes + (dMlp.comp dNormAttn).comp dRes) z := by
  intro dRes
  have hres : HasFDerivAt (attnResidual norm attn) dRes z :=
    hasFDerivAt_attnResidual hNormZ hAttn
  exact hres.add ((hMlp.comp _ hNormAttn).comp z hres)

/-- Exact Fréchet Jacobian formula
$D\phi_k(z) = (I + D(\mathrm{MLP} \circ \mathrm{Norm})|_{z_{\mathrm{attn}}}) \circ
(I + D(\mathrm{Attn} \circ \mathrm{Norm})|_z)$ for a differentiable pre-norm transformer block. -/
theorem fderiv_transformerBlock {norm attn mlp : E → E} {z : E}
    (hNormZ : DifferentiableAt ℝ norm z)
    (hAttn : DifferentiableAt ℝ attn (norm z))
    (hNormAttn : DifferentiableAt ℝ norm (attnResidual norm attn z))
    (hMlp : DifferentiableAt ℝ mlp (norm (attnResidual norm attn z))) :
    let dRes := ContinuousLinearMap.id ℝ E + (fderiv ℝ attn (norm z)).comp (fderiv ℝ norm z)
    fderiv ℝ (transformerBlock norm attn mlp) z =
      dRes +
        ((fderiv ℝ mlp (norm (attnResidual norm attn z))).comp
          (fderiv ℝ norm (attnResidual norm attn z))).comp dRes :=
  (hasFDerivAt_transformerBlock hNormZ.hasFDerivAt hAttn.hasFDerivAt hNormAttn.hasFDerivAt
    hMlp.hasFDerivAt).fderiv

end TaylorLinearization

end Papers.arxiv_2604_19018

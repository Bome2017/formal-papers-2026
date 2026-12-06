module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihoon Hong, Alice Chan, Qiyue Dai, Julian
   Skifstad, Glen Chou, "Activation Steering of Video Generation Models via Reduced-Order Linear
   Optimal Control", arXiv:2606.04775 (v1), https://arxiv.org/abs/2606.04775. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Diffusion
public import Papers.arxiv_2606_04775.Defs

/-!
# Text-to-Video Diffusion Transformer Dynamical Systems

Formalization of the Text-to-Video (T2V) Diffusion Transformer (DiT) denoising architecture and
its reformulation as a flattened discrete-time nonlinear control system (`arXiv:2606.04775v1`)
under standard Lean axioms:

1. **Patch/token reshaping and unsteered T2V DiT denoising**: linear equivalence and smoothness
   between video tensors `Fin F → Fin Q → Fin d → ℝ` and token sequences `Fin (F * Q) → Fin d → ℝ`
   (`patchifyTensor`, `unpatchifyTensor`, `patchifyLinearEquiv`), unsteered DiT passes
   (`ditDenoisingPass`), and reverse diffusion rollouts (`reverseDiffusionLatent`,
   `reverseDiffusionRollout`).
2. **Cumulative text streams, structured controls, and steered DiT passes**: cumulative text
   streams (`cumulativeTextStream`), token-uniform broadcasts (`broadcastTextControl`), selective
   masks (`maskSeqControl`), and steered DiT passes (`steeredDitDenoisingPass`).
3. **Flattened `T(L + 1)`-step T2V dynamical systems**: unsteered and controlled step maps and
   rollouts (`t2vUnsteeredStep`, `t2vControlledStep`, `t2vUnsteeredRollout`,
   `t2vControlledRollout`), zero-control agreement, grid-to-flattened correspondence, joint
   `ContDiff ℝ r` smoothness, and a multi-step `T = 2, L = 2` DiT steering-sensitivity witness.

## Main declarations

- `Papers.arxiv_2606_04775.patchifyTensor`, `Papers.arxiv_2606_04775.unpatchifyTensor`,
  `Papers.arxiv_2606_04775.patchifyLinearEquiv`, `Papers.arxiv_2606_04775.ditDenoisingPass`,
  `Papers.arxiv_2606_04775.reverseDiffusionLatent`,
  `Papers.arxiv_2606_04775.reverseDiffusionRollout`.
- `Papers.arxiv_2606_04775.cumulativeTextStream`,
  `Papers.arxiv_2606_04775.broadcastTextControl`, `Papers.arxiv_2606_04775.maskSeqControl`,
  `Papers.arxiv_2606_04775.steeredDitDenoisingPass`.
- `Papers.arxiv_2606_04775.t2vUnsteeredStep`, `Papers.arxiv_2606_04775.t2vControlledStep`,
  `Papers.arxiv_2606_04775.t2vUnsteeredRollout`,
  `Papers.arxiv_2606_04775.t2vControlledRollout`,
  `Papers.arxiv_2606_04775.t2vControlledRollout_zero_controls`,
  `Papers.arxiv_2606_04775.t2vUnsteeredRollout_flattenStepLayer_le`,
  `Papers.arxiv_2606_04775.t2vUnsteeredRollout_next_pass`,
  `Papers.arxiv_2606_04775.t2vControlledRollout_flattenStepLayer_le`,
  `Papers.arxiv_2606_04775.t2vControlledRollout_next_pass`,
  `Papers.arxiv_2606_04775.t2vUnsteeredRollout_eq_patchify_reverseDiffusionLatent`,
  `Papers.arxiv_2606_04775.contDiff_t2vControlledStep`,
  `Papers.arxiv_2606_04775.exists_t2v_multiStep_smooth_and_steering_sensitive`.

## Source correspondence

Compiled `arxiv.tex` (`arXiv:2606.04775v1`):
- Section 3, Eqs. (1)--(3c) (L170--195): `patchifyTensor`, `unpatchifyTensor`,
  `patchifyLinearEquiv`, `ditDenoisingPass`, `reverseDiffusionLatent`, `reverseDiffusionRollout`.
- Section 4.1, Eqs. (11a)--(11c) (L296--346, L426): `cumulativeTextStream`,
  `broadcastTextControl`, `maskSeqControl`, `steeredDitDenoisingPass`,
  `t2vControlledRollout_flattenStepLayer_le`, `t2vControlledRollout_next_pass`.
- Section 4.1, Eqs. (8)--(10), (12) (L258--295, L347--352):
  `t2vUnsteeredStep`, `t2vControlledStep`, `t2vUnsteeredRollout`, `t2vControlledRollout`,
  `contDiff_t2vControlledStep`, `exists_t2v_multiStep_smooth_and_steering_sensitive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_04775

/-! ### Patch/Token Tensor Reshaping and Unsteered T2V DiT Denoising -/

section PatchifyAndDenoising
variable {h d_model d_text d_k d_v d_ff F Q C d P_len d_prompt F_out Q_out d_out : ℕ}

/-- Reshape video tensor `V : Fin F → Fin Q → Fin d → ℝ` into `Fin (F * Q) → Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def patchifyTensor (V : Fin F → Fin Q → Fin d → ℝ) : Fin (F * Q) → Fin d → ℝ :=
  fun k ↦ V (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
lemma patchifyTensor_def (V : Fin F → Fin Q → Fin d → ℝ) :
    patchifyTensor V = fun k ↦ V (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
@[simp, grind =] lemma patchifyTensor_apply (V : Fin F → Fin Q → Fin d → ℝ) (k : Fin (F * Q)) :
    patchifyTensor V k = V (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Reshape token sequence `X : Fin (F * Q) → Fin d → ℝ` into `Fin F → Fin Q → Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def unpatchifyTensor (X : Fin (F * Q) → Fin d → ℝ) : Fin F → Fin Q → Fin d → ℝ :=
  fun f q ↦ X (finProdFinEquiv (f, q))
lemma unpatchifyTensor_def (X : Fin (F * Q) → Fin d → ℝ) :
    unpatchifyTensor X = fun f q ↦ X (finProdFinEquiv (f, q)) := by rfl
@[simp, grind =] lemma unpatchifyTensor_apply (X : Fin (F * Q) → Fin d → ℝ) (f : Fin F)
    (q : Fin Q) : unpatchifyTensor X f q = X (finProdFinEquiv (f, q)) := by rfl

/-- Unpatchifying a patchified video tensor recovers the original tensor. -/
@[simp, grind =] theorem unpatchifyTensor_patchifyTensor (V : Fin F → Fin Q → Fin d → ℝ) :
    unpatchifyTensor (patchifyTensor V) = V := by ext f q a; simp

/-- Patchifying an unpatchified token sequence recovers the original sequence. -/
@[simp, grind =] theorem patchifyTensor_unpatchifyTensor (X : Fin (F * Q) → Fin d → ℝ) :
    patchifyTensor (unpatchifyTensor X) = X := by
  ext k a; simp only [patchifyTensor_apply, unpatchifyTensor_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]

lemma patchifyTensor_smul (c : ℝ) (V : Fin F → Fin Q → Fin d → ℝ) :
    patchifyTensor (c • V) = c • patchifyTensor V := by ext k a; simp

/-- Linear equivalence between `Fin F → Fin Q → Fin d → ℝ` and `Fin (F * Q) → Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def patchifyLinearEquiv (F Q d : ℕ) :
    (Fin F → Fin Q → Fin d → ℝ) ≃ₗ[ℝ] (Fin (F * Q) → Fin d → ℝ) where
  toFun := patchifyTensor; invFun := unpatchifyTensor; map_add' _ _ := (by ext; simp)
  map_smul' := patchifyTensor_smul
  left_inv := unpatchifyTensor_patchifyTensor; right_inv := patchifyTensor_unpatchifyTensor
@[simp, grind =] lemma patchifyLinearEquiv_apply (V : Fin F → Fin Q → Fin d → ℝ) :
    patchifyLinearEquiv F Q d V = patchifyTensor V := by rfl
@[simp, grind =] lemma patchifyLinearEquiv_symm_apply (X : Fin (F * Q) → Fin d → ℝ) :
    (patchifyLinearEquiv F Q d).symm X = unpatchifyTensor X := by rfl

/-- `patchifyTensor` is `ContDiff ℝ r` of arbitrary order `r`. -/
theorem contDiff_patchifyTensor {r : WithTop ℕ∞} :
    ContDiff ℝ r (patchifyTensor (F := F) (Q := Q) (d := d)) :=
  contDiff_pi.mpr fun k ↦
    (contDiff_apply ℝ (fun _ : Fin Q ↦ Fin d → ℝ) (finProdFinEquiv.symm k).2).comp
      (contDiff_apply ℝ (fun _ : Fin F ↦ Fin Q → Fin d → ℝ) (finProdFinEquiv.symm k).1)

/-- `unpatchifyTensor` is `ContDiff ℝ r` of arbitrary order `r`. -/
theorem contDiff_unpatchifyTensor {r : WithTop ℕ∞} :
    ContDiff ℝ r (unpatchifyTensor (F := F) (Q := Q) (d := d)) :=
  contDiff_pi.mpr fun f ↦ contDiff_pi.mpr fun q ↦
    contDiff_apply ℝ (fun _ : Fin (F * Q) ↦ Fin d → ℝ) (finProdFinEquiv (f, q))

section DenoisingPass
variable (blocks : List (NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff))

/-- Unsteered Pre-LN DiT denoising pass composing `patchifyTensor`, `DiTBlock.evalStack`, and
`unpatchifyTensor`. -/
@[nolint defsWithUnderscore]
noncomputable def ditDenoisingPass (act : ℝ → ℝ) (eps : ℝ) (H : Fin C → Fin d_text → ℝ)
    (xHat : Fin F → Fin Q → Fin d_model → ℝ) : Fin F → Fin Q → Fin d_model → ℝ :=
  unpatchifyTensor (NeuralNetwork.DiTBlock.evalStack blocks act eps H (patchifyTensor xHat))
lemma ditDenoisingPass_def (act : ℝ → ℝ) (eps : ℝ) (H : Fin C → Fin d_text → ℝ)
    (xHat : Fin F → Fin Q → Fin d_model → ℝ) : ditDenoisingPass blocks act eps H xHat =
      unpatchifyTensor (NeuralNetwork.DiTBlock.evalStack blocks act eps H
        (patchifyTensor xHat)) := by rfl
@[simp, grind =] lemma ditDenoisingPass_apply (act : ℝ → ℝ) (eps : ℝ) (H : Fin C → Fin d_text → ℝ)
    (xHat : Fin F → Fin Q → Fin d_model → ℝ) (f : Fin F) (q : Fin Q) :
    ditDenoisingPass blocks act eps H xHat f q = NeuralNetwork.DiTBlock.evalStack blocks act eps H
      (patchifyTensor xHat) (finProdFinEquiv (f, q)) := by rfl

/-- `ditDenoisingPass` is `ContDiff ℝ r` jointly in `(H, xHat)` under `0 < eps, F, Q, C`. -/
theorem contDiff_ditDenoisingPass {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hF : 0 < F) (hQ : 0 < Q) (hC : 0 < C) :
    ContDiff ℝ r (fun p : (Fin C → Fin d_text → ℝ) × (Fin F → Fin Q → Fin d_model → ℝ) ↦
      ditDenoisingPass blocks act eps p.1 p.2) :=
  contDiff_unpatchifyTensor.comp ((NeuralNetwork.DiTBlock.contDiff_evalStack blocks ha heps
    (Nat.mul_pos hF hQ) hC).comp
    (contDiff_fst.prodMk (contDiff_patchifyTensor.comp contDiff_snd)))
end DenoisingPass

/-- An empty DiT block list acts as the identity in `ditDenoisingPass`. -/
@[simp, grind =] theorem ditDenoisingPass_nil (act : ℝ → ℝ) (eps : ℝ) (H : Fin C → Fin d_text → ℝ)
    (xHat : Fin F → Fin Q → Fin d_model → ℝ) :
    ditDenoisingPass ([] : List (NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff))
      act eps H xHat = xHat := by
  rw [ditDenoisingPass_def, NeuralNetwork.DiTBlock.evalStack_nil, unpatchifyTensor_patchifyTensor]

section ReverseRollout
variable
  (denoiser : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin C → Fin d_text → ℝ) →
    (Fin F → Fin Q → Fin d_model → ℝ))
  (embed : (Fin P_len → Fin d_prompt → ℝ) → (Fin C → Fin d_text → ℝ))
  (scheduler : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F → Fin Q → Fin d_model → ℝ) →
    (Fin F → Fin Q → Fin d_model → ℝ))

/-- Iterative reverse-diffusion latent trajectory `xHat (τ + 1) = scheduler τ xHat μ`. -/
@[nolint defsWithUnderscore]
def reverseDiffusionLatent (prompt : Fin P_len → Fin d_prompt → ℝ)
    (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ) : ℕ → Fin F → Fin Q → Fin d_model → ℝ
  | 0 => xHat₀
  | τ + 1 =>
    let xHat := reverseDiffusionLatent prompt xHat₀ τ
    scheduler τ xHat (denoiser τ xHat (embed prompt))
@[simp, grind =] lemma reverseDiffusionLatent_zero (prompt : Fin P_len → Fin d_prompt → ℝ)
    (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ) :
    reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ 0 = xHat₀ := by rfl
@[simp, grind =] lemma reverseDiffusionLatent_succ (prompt : Fin P_len → Fin d_prompt → ℝ)
    (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ) (τ : ℕ) :
    reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ (τ + 1) =
      scheduler τ (reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ τ)
        (denoiser τ (reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ τ)
          (embed prompt)) := by rfl

/-- Full `T`-step reverse diffusion rollout followed by latent-to-video decoding `dec`. -/
@[nolint defsWithUnderscore]
def reverseDiffusionRollout
    (dec : (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F_out → Fin Q_out → Fin d_out → ℝ))
    (prompt : Fin P_len → Fin d_prompt → ℝ) (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ) (T : ℕ) :
    Fin F_out → Fin Q_out → Fin d_out → ℝ :=
  dec (reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ T)
lemma reverseDiffusionRollout_def
    (dec : (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F_out → Fin Q_out → Fin d_out → ℝ))
    (prompt : Fin P_len → Fin d_prompt → ℝ) (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ) (T : ℕ) :
    reverseDiffusionRollout denoiser embed scheduler dec prompt xHat₀ T =
      dec (reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ T) := by rfl
@[simp, grind =] lemma reverseDiffusionRollout_apply
    (dec : (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F_out → Fin Q_out → Fin d_out → ℝ))
    (prompt : Fin P_len → Fin d_prompt → ℝ) (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ)
    (T : ℕ) (f : Fin F_out) (q : Fin Q_out) :
    reverseDiffusionRollout denoiser embed scheduler dec prompt xHat₀ T f q =
      dec (reverseDiffusionLatent denoiser embed scheduler prompt xHat₀ T) f q := by rfl
end ReverseRollout
end PatchifyAndDenoising

/-! ### Cumulative Text Stream, Structured Controls, and Steered DiT Passes -/

section SteeredControls
variable {h d_model d_text d_k d_v d_ff F Q C m d : ℕ}

/-- Cumulative text-embedding stream `h 0 = h₀`, `h (s + 1) = h s + u_h s`. -/
@[nolint defsWithUnderscore]
def cumulativeTextStream (h₀ : Fin C → Fin d_text → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ) :
    ℕ → Fin C → Fin d_text → ℝ
  | 0 => h₀
  | s + 1 => cumulativeTextStream h₀ u_h s + u_h s
@[simp, grind =] lemma cumulativeTextStream_zero (h₀ : Fin C → Fin d_text → ℝ)
    (u_h : ℕ → Fin C → Fin d_text → ℝ) : cumulativeTextStream h₀ u_h 0 = h₀ := by rfl
@[simp, grind =] lemma cumulativeTextStream_succ (h₀ : Fin C → Fin d_text → ℝ)
    (u_h : ℕ → Fin C → Fin d_text → ℝ) (s : ℕ) :
    cumulativeTextStream h₀ u_h (s + 1) = cumulativeTextStream h₀ u_h s + u_h s := by rfl

/-- Closed-form sum `h₀ + ∑ j ∈ Finset.range s, u_h j` for `cumulativeTextStream`. -/
theorem cumulativeTextStream_eq_add_sum (h₀ : Fin C → Fin d_text → ℝ)
    (u_h : ℕ → Fin C → Fin d_text → ℝ) (s : ℕ) :
    cumulativeTextStream h₀ u_h s = h₀ + ∑ j ∈ Finset.range s, u_h j := by
  induction s with
  | zero => simp
  | succ s ih => rw [cumulativeTextStream_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Effective cross-attention input `cumulativeTextStream h₀ u_h s + u_h s` at step `s`. -/
theorem cumulativeTextStream_add_step (h₀ : Fin C → Fin d_text → ℝ)
    (u_h : ℕ → Fin C → Fin d_text → ℝ) (s : ℕ) :
    cumulativeTextStream h₀ u_h s + u_h s = h₀ + ∑ j ∈ Finset.range (s + 1), u_h j := by
  rw [← cumulativeTextStream_succ, cumulativeTextStream_eq_add_sum]

/-- At zero text-control perturbation `u_h = 0`, `cumulativeTextStream` stays identically `h₀`. -/
@[simp, grind =] theorem cumulativeTextStream_zero_control (h₀ : Fin C → Fin d_text → ℝ) (s : ℕ) :
    cumulativeTextStream h₀ 0 s = h₀ := by rw [cumulativeTextStream_eq_add_sum]; simp

/-- Token-uniform text broadcast adding `u ∈ ℝ^{d_text}` to every token position `Fin C`. -/
@[nolint defsWithUnderscore]
def broadcastTextControl (C : ℕ) (u : Fin d_text → ℝ) : Fin C → Fin d_text → ℝ := fun _ ↦ u
lemma broadcastTextControl_def (C : ℕ) (u : Fin d_text → ℝ) :
    broadcastTextControl C u = fun _ ↦ u := by rfl
@[simp, grind =] lemma broadcastTextControl_apply (C : ℕ) (u : Fin d_text → ℝ) (j : Fin C) :
    broadcastTextControl C u j = u := by rfl
@[simp, grind =] lemma broadcastTextControl_zero (C d_text : ℕ) :
    broadcastTextControl C (0 : Fin d_text → ℝ) = 0 := by ext j a; simp

/-- Bundled `ℝ`-linear map for token-uniform text broadcast `broadcastTextControl`. -/
@[nolint defsWithUnderscore]
def broadcastTextLinearMap (C d_text : ℕ) : (Fin d_text → ℝ) →ₗ[ℝ] (Fin C → Fin d_text → ℝ) where
  toFun := broadcastTextControl C; map_add' _ _ := (by ext; simp); map_smul' _ _ := (by ext; simp)
@[simp, grind =] lemma broadcastTextLinearMap_apply (C d_text : ℕ) (u : Fin d_text → ℝ) :
    broadcastTextLinearMap C d_text u = broadcastTextControl C u := by rfl

/-- `broadcastTextControl C` is smooth (`ContDiff ℝ r` for every `r`, including `r = ⊤`). -/
theorem contDiff_broadcastTextControl (C d_text : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (broadcastTextControl C (d_text := d_text)) :=
  contDiff_pi.mpr fun _ ↦ contDiff_id

/-- Selective sequence-masking operator zeroing rows where `mask i = false`. -/
@[nolint defsWithUnderscore]
def maskSeqControl (mask : Fin m → Bool) (u : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fun i ↦ if mask i then u i else 0
lemma maskSeqControl_def (mask : Fin m → Bool) (u : Fin m → Fin d → ℝ) :
    maskSeqControl mask u = fun i ↦ if mask i then u i else 0 := by rfl
@[simp, grind =] lemma maskSeqControl_apply (mask : Fin m → Bool) (u : Fin m → Fin d → ℝ)
    (i : Fin m) : maskSeqControl mask u i = if mask i then u i else 0 := by rfl
@[simp, grind =] lemma maskSeqControl_zero (mask : Fin m → Bool) :
    maskSeqControl mask (0 : Fin m → Fin d → ℝ) = 0 := by ext i a; simp
@[simp, grind =] lemma maskSeqControl_idem (mask : Fin m → Bool) (u : Fin m → Fin d → ℝ) :
    maskSeqControl mask (maskSeqControl mask u) = maskSeqControl mask u := by
  ext i a; simp only [maskSeqControl_apply]; cases mask i <;> simp

/-- Bundled `ℝ`-linear map for selective token/patch masking `maskSeqControl`. -/
@[nolint defsWithUnderscore]
def maskSeqLinearMap (mask : Fin m → Bool) : (Fin m → Fin d → ℝ) →ₗ[ℝ] (Fin m → Fin d → ℝ) where
  toFun := maskSeqControl mask
  map_add' _ _ := by
    ext i a; simp only [maskSeqControl_apply, Pi.add_apply]; cases mask i <;> simp
  map_smul' _ _ := by
    ext i a; simp only [maskSeqControl_apply, Pi.smul_apply]; cases mask i <;> simp
@[simp, grind =] lemma maskSeqLinearMap_apply (mask : Fin m → Bool) (u : Fin m → Fin d → ℝ) :
    maskSeqLinearMap mask u = maskSeqControl mask u := by rfl

/-- `maskSeqControl mask` is smooth (`ContDiff ℝ r` for every `r`, including `r = ⊤`). -/
theorem contDiff_maskSeqControl (mask : Fin m → Bool) {r : WithTop ℕ∞} :
    ContDiff ℝ r (maskSeqControl (d := d) mask) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  cases h : mask i
  · simpa [maskSeqControl_apply, h] using (contDiff_const : ContDiff ℝ r fun _ ↦ (0 : Fin d → ℝ))
  · simpa [maskSeqControl_apply, h] using
      (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d → ℝ) i : ContDiff ℝ r _)

section SteeredPass
variable (blocks : List (NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff))

/-- Steered Pre-LN DiT denoising pass `M_steer` composing `patchifyTensor`,
`DiTBlock.evalSteeredStack` under cumulative per-layer text perturbations
`fun l ↦ ∑ j ∈ Finset.Iic l, u_h j` (`h_s + u_s^h` with `h_s = h_{s-1} + u_{s-1}^h`), and
`unpatchifyTensor`. -/
@[nolint defsWithUnderscore]
noncomputable def steeredDitDenoisingPass (act : ℝ → ℝ) (eps : ℝ) (H : Fin C → Fin d_text → ℝ)
    (xHat : Fin F → Fin Q → Fin d_model → ℝ) (u_h : Fin blocks.length → Fin C → Fin d_text → ℝ)
    (u_v : Fin blocks.length → Fin (F * Q) → Fin d_model → ℝ) : Fin F → Fin Q → Fin d_model → ℝ :=
  unpatchifyTensor
    (NeuralNetwork.DiTBlock.evalSteeredStack blocks act eps H (patchifyTensor xHat)
      (fun l ↦ ∑ j ∈ Finset.Iic l, u_h j) u_v)
lemma steeredDitDenoisingPass_def (act : ℝ → ℝ) (eps : ℝ) (H : Fin C → Fin d_text → ℝ)
    (xHat : Fin F → Fin Q → Fin d_model → ℝ) (u_h : Fin blocks.length → Fin C → Fin d_text → ℝ)
    (u_v : Fin blocks.length → Fin (F * Q) → Fin d_model → ℝ) :
    steeredDitDenoisingPass blocks act eps H xHat u_h u_v =
      unpatchifyTensor (NeuralNetwork.DiTBlock.evalSteeredStack blocks act eps H
        (patchifyTensor xHat) (fun l ↦ ∑ j ∈ Finset.Iic l, u_h j) u_v) := by rfl
@[simp, grind =] lemma steeredDitDenoisingPass_apply (act : ℝ → ℝ) (eps : ℝ)
    (H : Fin C → Fin d_text → ℝ) (xHat : Fin F → Fin Q → Fin d_model → ℝ)
    (u_h : Fin blocks.length → Fin C → Fin d_text → ℝ)
    (u_v : Fin blocks.length → Fin (F * Q) → Fin d_model → ℝ) (f : Fin F) (q : Fin Q) :
    steeredDitDenoisingPass blocks act eps H xHat u_h u_v f q =
      NeuralNetwork.DiTBlock.evalSteeredStack blocks act eps H (patchifyTensor xHat)
        (fun l ↦ ∑ j ∈ Finset.Iic l, u_h j) u_v (finProdFinEquiv (f, q)) := by rfl

/-- At zero controls, `steeredDitDenoisingPass` coincides identically with `ditDenoisingPass`. -/
@[simp, grind =] theorem steeredDitDenoisingPass_zero (act : ℝ → ℝ) (eps : ℝ)
    (H : Fin C → Fin d_text → ℝ) (xHat : Fin F → Fin Q → Fin d_model → ℝ) :
    steeredDitDenoisingPass blocks act eps H xHat 0 0 =
      ditDenoisingPass blocks act eps H xHat := by
  have hsum : (fun l : Fin blocks.length ↦
      ∑ j ∈ Finset.Iic l, (0 : Fin blocks.length → Fin C → Fin d_text → ℝ) j) = 0 := by
    ext l c a; simp
  rw [steeredDitDenoisingPass_def, hsum, ditDenoisingPass_def,
    NeuralNetwork.DiTBlock.evalSteeredStack_zero]

/-- `steeredDitDenoisingPass` is `ContDiff ℝ r` jointly in `(H, xHat, u_h, u_v)`. -/
theorem contDiff_steeredDitDenoisingPass {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hF : 0 < F) (hQ : 0 < Q) (hC : 0 < C) :
    ContDiff ℝ r (fun p : (Fin C → Fin d_text → ℝ) × (Fin F → Fin Q → Fin d_model → ℝ) ×
        (Fin blocks.length → Fin C → Fin d_text → ℝ) ×
        (Fin blocks.length → Fin (F * Q) → Fin d_model → ℝ) ↦
      steeredDitDenoisingPass blocks act eps p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := (Fin C → Fin d_text → ℝ) × (Fin F → Fin Q → Fin d_model → ℝ) ×
    (Fin blocks.length → Fin C → Fin d_text → ℝ) ×
    (Fin blocks.length → Fin (F * Q) → Fin d_model → ℝ)
  have hstack := NeuralNetwork.DiTBlock.contDiff_evalSteeredStack blocks ha heps
    (Nat.mul_pos hF hQ) hC
  have huh : ContDiff ℝ r (fun p : P ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hcum : ContDiff ℝ r
      (fun p : P ↦ fun l : Fin blocks.length ↦ ∑ j ∈ Finset.Iic l, p.2.2.1 j) :=
    contDiff_pi.mpr fun l ↦ ContDiff.sum fun j _ ↦
      (contDiff_apply ℝ (fun _ : Fin blocks.length ↦ Fin C → Fin d_text → ℝ) j).comp huh
  have huv : ContDiff ℝ r (fun p : P ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact contDiff_unpatchifyTensor.comp (hstack.comp (contDiff_fst.prodMk
    ((contDiff_patchifyTensor.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (hcum.prodMk huv))))
end SteeredPass
end SteeredControls

/-! ### Flattened Unsteered and Controlled T2V Dynamical Systems -/

section FlattenedDynamics
variable {h d_model d_text d_k d_v d_ff F Q C L P_len d_prompt : ℕ}
variable (blocks : ℕ → Fin L → NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff)

section StepAndRollout
variable (act : ℝ → ℝ) (eps : ℝ)
  (stepScheduler : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F → Fin Q → Fin d_model → ℝ))

/-- Unsteered flattened step map: `DiTBlock.eval` when `unflattenLayer L s < L`, and
scheduler transition at `unflattenLayer L s = L`. -/
@[nolint defsWithUnderscore]
noncomputable def t2vUnsteeredStep (H : Fin C → Fin d_text → ℝ) (s : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) : Fin (F * Q) → Fin d_model → ℝ :=
  if hl : unflattenLayer L s < L then
    (blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).eval act eps H x
  else patchifyTensor (stepScheduler (unflattenStep L s) (unpatchifyTensor x))
lemma t2vUnsteeredStep_def (H : Fin C → Fin d_text → ℝ) (s : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) :
    t2vUnsteeredStep blocks act eps stepScheduler H s x =
      if hl : unflattenLayer L s < L then
        (blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).eval act eps H x
      else patchifyTensor (stepScheduler (unflattenStep L s) (unpatchifyTensor x)) := by rfl

/-- Evaluation of `t2vUnsteeredStep` at `flattenStepLayer L step layer` for `layer < L`. -/
theorem t2vUnsteeredStep_flatten_lt (H : Fin C → Fin d_text → ℝ) (step : ℕ)
    {layer : ℕ} (hl : layer < L) (x : Fin (F * Q) → Fin d_model → ℝ) :
    t2vUnsteeredStep blocks act eps stepScheduler H (flattenStepLayer L step layer) x =
      (blocks step ⟨layer, hl⟩).eval act eps H x := by
  have hl' := Nat.lt_succ_of_lt hl
  have hlayer := unflattenLayer_flattenStepLayer L step hl'
  have hlt : unflattenLayer L (flattenStepLayer L step layer) < L := by rw [hlayer]; exact hl
  rw [t2vUnsteeredStep_def]; split_ifs
  rw [unflattenStep_flattenStepLayer L step hl']; congr 2; exact Fin.ext hlayer

/-- Evaluation of `t2vUnsteeredStep` at pass boundary `flattenStepLayer L step L`. -/
theorem t2vUnsteeredStep_flatten_boundary (H : Fin C → Fin d_text → ℝ) (step : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) :
    t2vUnsteeredStep blocks act eps stepScheduler H (flattenStepLayer L step L) x =
      patchifyTensor (stepScheduler step (unpatchifyTensor x)) := by
  have hl' := Nat.lt_succ_self L
  have hlayer := unflattenLayer_flattenStepLayer L step hl'
  have hnlt : ¬ unflattenLayer L (flattenStepLayer L step L) < L := by omega
  rw [t2vUnsteeredStep_def]; split_ifs; rw [unflattenStep_flattenStepLayer L step hl']

/-- Controlled flattened step map: `DiTBlock.evalSteered` when `unflattenLayer L s < L`, and
scheduler transition at `unflattenLayer L s = L`. -/
@[nolint defsWithUnderscore]
noncomputable def t2vControlledStep (H_s : Fin C → Fin d_text → ℝ) (s : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) (u_h_s : Fin C → Fin d_text → ℝ)
    (u_v_s : Fin (F * Q) → Fin d_model → ℝ) : Fin (F * Q) → Fin d_model → ℝ :=
  if hl : unflattenLayer L s < L then
    (blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).evalSteered act eps H_s x u_h_s u_v_s
  else patchifyTensor (stepScheduler (unflattenStep L s) (unpatchifyTensor x))
lemma t2vControlledStep_def (H_s : Fin C → Fin d_text → ℝ) (s : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) (u_h_s : Fin C → Fin d_text → ℝ)
    (u_v_s : Fin (F * Q) → Fin d_model → ℝ) :
    t2vControlledStep blocks act eps stepScheduler H_s s x u_h_s u_v_s =
      if hl : unflattenLayer L s < L then
        (blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).evalSteered act eps
          H_s x u_h_s u_v_s
      else patchifyTensor (stepScheduler (unflattenStep L s) (unpatchifyTensor x)) := by rfl

/-- Evaluation of `t2vControlledStep` at `flattenStepLayer L step layer` for `layer < L`. -/
theorem t2vControlledStep_flatten_lt (H_s : Fin C → Fin d_text → ℝ) (step : ℕ)
    {layer : ℕ} (hl : layer < L) (x : Fin (F * Q) → Fin d_model → ℝ)
    (u_h_s : Fin C → Fin d_text → ℝ) (u_v_s : Fin (F * Q) → Fin d_model → ℝ) :
    t2vControlledStep blocks act eps stepScheduler H_s
        (flattenStepLayer L step layer) x u_h_s u_v_s =
      (blocks step ⟨layer, hl⟩).evalSteered act eps H_s x u_h_s u_v_s := by
  have hl' := Nat.lt_succ_of_lt hl
  have hlayer := unflattenLayer_flattenStepLayer L step hl'
  have hlt : unflattenLayer L (flattenStepLayer L step layer) < L := by rw [hlayer]; exact hl
  rw [t2vControlledStep_def]; split_ifs
  rw [unflattenStep_flattenStepLayer L step hl']; congr 2; exact Fin.ext hlayer

/-- Evaluation of `t2vControlledStep` at pass boundary `flattenStepLayer L step L`. -/
theorem t2vControlledStep_flatten_boundary (H_s : Fin C → Fin d_text → ℝ) (step : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) (u_h_s : Fin C → Fin d_text → ℝ)
    (u_v_s : Fin (F * Q) → Fin d_model → ℝ) :
    t2vControlledStep blocks act eps stepScheduler H_s (flattenStepLayer L step L) x u_h_s u_v_s =
      patchifyTensor (stepScheduler step (unpatchifyTensor x)) := by
  have hl' := Nat.lt_succ_self L
  have hlayer := unflattenLayer_flattenStepLayer L step hl'
  have hnlt : ¬ unflattenLayer L (flattenStepLayer L step L) < L := by omega
  rw [t2vControlledStep_def]; split_ifs; rw [unflattenStep_flattenStepLayer L step hl']

/-- Unsteered flattened T2V state rollout starting from initial patchified state `x₀`. -/
@[nolint defsWithUnderscore]
noncomputable def t2vUnsteeredRollout (H : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) : ℕ → Fin (F * Q) → Fin d_model → ℝ
  | 0 => x₀
  | s + 1 => t2vUnsteeredStep blocks act eps stepScheduler H s (t2vUnsteeredRollout H x₀ s)
@[simp, grind =] lemma t2vUnsteeredRollout_zero (H : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) :
    t2vUnsteeredRollout blocks act eps stepScheduler H x₀ 0 = x₀ := by rfl
@[simp, grind =] lemma t2vUnsteeredRollout_succ (H : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (s : ℕ) :
    t2vUnsteeredRollout blocks act eps stepScheduler H x₀ (s + 1) =
      t2vUnsteeredStep blocks act eps stepScheduler H s
        (t2vUnsteeredRollout blocks act eps stepScheduler H x₀ s) := by rfl

/-- Controlled flattened T2V rollout under cumulative stream `cumulativeTextStream h₀ u_h`. -/
@[nolint defsWithUnderscore]
noncomputable def t2vControlledRollout (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ)
    (u_v : ℕ → Fin (F * Q) → Fin d_model → ℝ) : ℕ → Fin (F * Q) → Fin d_model → ℝ
  | 0 => x₀
  | s + 1 =>
    t2vControlledStep blocks act eps stepScheduler (cumulativeTextStream h₀ u_h s) s
      (t2vControlledRollout h₀ x₀ u_h u_v s) (u_h s) (u_v s)
@[simp, grind =] lemma t2vControlledRollout_zero (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ)
    (u_v : ℕ → Fin (F * Q) → Fin d_model → ℝ) :
    t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v 0 = x₀ := by rfl
@[simp, grind =] lemma t2vControlledRollout_succ (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ)
    (u_v : ℕ → Fin (F * Q) → Fin d_model → ℝ) (s : ℕ) :
    t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v (s + 1) =
      t2vControlledStep blocks act eps stepScheduler (cumulativeTextStream h₀ u_h s) s
        (t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v s) (u_h s) (u_v s) := by
  rfl

/-- At zero perturbations `(0, 0)`, `t2vControlledStep` coincides with `t2vUnsteeredStep`. -/
@[simp, grind =] theorem t2vControlledStep_zero (H : Fin C → Fin d_text → ℝ) (s : ℕ)
    (x : Fin (F * Q) → Fin d_model → ℝ) :
    t2vControlledStep blocks act eps stepScheduler H s x 0 0 =
      t2vUnsteeredStep blocks act eps stepScheduler H s x := by
  rw [t2vControlledStep_def, t2vUnsteeredStep_def]; split_ifs with hl
  · exact (blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).evalSteered_zero act eps H x
  · rfl

/-- At zero control trajectories, `t2vControlledRollout` coincides with `t2vUnsteeredRollout`. -/
@[simp, grind =] theorem t2vControlledRollout_zero_controls (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (s : ℕ) :
    t2vControlledRollout blocks act eps stepScheduler h₀ x₀ 0 0 s =
      t2vUnsteeredRollout blocks act eps stepScheduler h₀ x₀ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [t2vControlledRollout_succ, t2vUnsteeredRollout_succ,
      cumulativeTextStream_zero_control, ih]
    exact t2vControlledStep_zero blocks act eps stepScheduler h₀ s _

/-- Within pass `step` (`layer ≤ L`), `t2vUnsteeredRollout` matches `DiTBlock.evalStack` of the
first `layer` blocks applied to the pass's initial patchified state. -/
theorem t2vUnsteeredRollout_flattenStepLayer_le (H : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (step : ℕ) {layer : ℕ} (hlayer : layer ≤ L) :
    t2vUnsteeredRollout blocks act eps stepScheduler H x₀ (flattenStepLayer L step layer) =
      NeuralNetwork.DiTBlock.evalStack ((List.ofFn (blocks step)).take layer) act eps H
        (t2vUnsteeredRollout blocks act eps stepScheduler H x₀ (flattenStepLayer L step 0)) := by
  induction layer with
  | zero => simp
  | succ k ih =>
    have hk : k < L := Nat.lt_of_succ_le hlayer
    have hsucc : flattenStepLayer L step (k + 1) = flattenStepLayer L step k + 1 := by
      simp [Nat.add_assoc]
    have htake : (List.ofFn (blocks step)).take (k + 1) =
        (List.ofFn (blocks step)).take k ++ [blocks step ⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_ofFn]
    rw [hsucc, t2vUnsteeredRollout_succ, ih (Nat.le_of_lt hk),
      t2vUnsteeredStep_flatten_lt blocks act eps stepScheduler H step hk,
      htake, NeuralNetwork.DiTBlock.evalStack_append, NeuralNetwork.DiTBlock.evalStack_singleton]

/-- At `layer = L`, `t2vUnsteeredRollout` equals full `L`-block `DiTBlock.evalStack`. -/
theorem t2vUnsteeredRollout_flattenStepLayer_end (H : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (step : ℕ) :
    t2vUnsteeredRollout blocks act eps stepScheduler H x₀ (flattenStepLayer L step L) =
      NeuralNetwork.DiTBlock.evalStack (List.ofFn (blocks step)) act eps H
        (t2vUnsteeredRollout blocks act eps stepScheduler H x₀ (flattenStepLayer L step 0)) := by
  rw [t2vUnsteeredRollout_flattenStepLayer_le blocks act eps stepScheduler H x₀ step (le_refl L),
    List.take_of_length_le (by simp)]

/-- Across pass boundaries, pass `step + 1` layer `0` equals the patchified scheduler update
applied to `ditDenoisingPass` of pass `step`. -/
theorem t2vUnsteeredRollout_next_pass (H : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (step : ℕ) :
    t2vUnsteeredRollout blocks act eps stepScheduler H x₀ (flattenStepLayer L (step + 1) 0) =
      patchifyTensor (stepScheduler step (ditDenoisingPass (List.ofFn (blocks step)) act eps H
        (unpatchifyTensor
          (t2vUnsteeredRollout blocks act eps stepScheduler H x₀
            (flattenStepLayer L step 0))))) := by
  have hbound : flattenStepLayer L (step + 1) 0 = flattenStepLayer L step L + 1 := by
    simp [flattenStepLayer_apply]; ring
  rw [hbound, t2vUnsteeredRollout_succ, t2vUnsteeredStep_flatten_boundary,
    t2vUnsteeredRollout_flattenStepLayer_end, ditDenoisingPass_def,
    patchifyTensor_unpatchifyTensor]

private lemma evalSteeredStack_append_singleton
    (l : List (NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff))
    (B : NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff)
    (H : Fin C → Fin d_text → ℝ) (X : Fin (F * Q) → Fin d_model → ℝ)
    (uh : ℕ → Fin C → Fin d_text → ℝ) (uv : ℕ → Fin (F * Q) → Fin d_model → ℝ) :
    NeuralNetwork.DiTBlock.evalSteeredStack (l ++ [B]) act eps H X
        (fun i ↦ uh i.1) (fun i ↦ uv i.1) =
      B.evalSteered act eps H
        (NeuralNetwork.DiTBlock.evalSteeredStack l act eps H X
          (fun i ↦ uh i.1) (fun i ↦ uv i.1))
        (uh l.length) (uv l.length) := by
  induction l generalizing X uh uv with
  | nil => rfl
  | cons B₀ rest ih =>
    simpa [List.cons_append, NeuralNetwork.DiTBlock.evalSteeredStack_cons] using
      ih (B₀.evalSteered act eps H X (uh 0) (uv 0)) (fun n ↦ uh (n + 1)) (fun n ↦ uv (n + 1))

private lemma evalSteeredStack_congr_list
    {l₁ l₂ : List (NeuralNetwork.DiTBlock h d_model d_text d_k d_v d_ff)} (hl : l₁ = l₂)
    (H : Fin C → Fin d_text → ℝ) (X : Fin (F * Q) → Fin d_model → ℝ)
    (uh : ℕ → Fin C → Fin d_text → ℝ) (uv : ℕ → Fin (F * Q) → Fin d_model → ℝ) :
    NeuralNetwork.DiTBlock.evalSteeredStack l₁ act eps H X (fun i ↦ uh i.1) (fun i ↦ uv i.1) =
      NeuralNetwork.DiTBlock.evalSteeredStack l₂ act eps H X
        (fun i ↦ uh i.1) (fun i ↦ uv i.1) := by
  subst hl; rfl

private lemma sum_Iic_fin_eq_sum_range {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : ℕ → G) (l : Fin n) :
    ∑ j ∈ Finset.Iic l, f j.1 = ∑ m ∈ Finset.range (l.1 + 1), f m := by
  refine Finset.sum_nbij Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj)))
  · have hml : m ≤ l.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ⟨⟨m, Nat.lt_of_le_of_lt hml l.2⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hml), rfl⟩

private lemma cumulativeTextStream_add_offset (h₀ : Fin C → Fin d_text → ℝ)
    (u_h : ℕ → Fin C → Fin d_text → ℝ) (s₀ k : ℕ) :
    cumulativeTextStream h₀ u_h (s₀ + k) =
      cumulativeTextStream h₀ u_h s₀ + ∑ m ∈ Finset.range k, u_h (s₀ + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, cumulativeTextStream_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Within pass `step` (`layer ≤ L`), `t2vControlledRollout` matches `DiTBlock.evalSteeredStack`
of the first `layer` blocks under cumulative per-layer text perturbations starting from the pass's
initial text stream `cumulativeTextStream h₀ u_h (flattenStepLayer L step 0)`. -/
theorem t2vControlledRollout_flattenStepLayer_le (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ)
    (u_v : ℕ → Fin (F * Q) → Fin d_model → ℝ) (step : ℕ) {layer : ℕ} (hlayer : layer ≤ L) :
    t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v
        (flattenStepLayer L step layer) =
      NeuralNetwork.DiTBlock.evalSteeredStack ((List.ofFn (blocks step)).take layer) act eps
        (cumulativeTextStream h₀ u_h (flattenStepLayer L step 0))
        (t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v
          (flattenStepLayer L step 0))
        (fun l ↦ ∑ j ∈ Finset.Iic l, u_h (flattenStepLayer L step j.1))
        (fun l ↦ u_v (flattenStepLayer L step l.1)) := by
  let uh_sum : ℕ → Fin C → Fin d_text → ℝ :=
    fun n ↦ ∑ m ∈ Finset.range (n + 1), u_h (flattenStepLayer L step m)
  let uv_seq : ℕ → Fin (F * Q) → Fin d_model → ℝ := fun n ↦ u_v (flattenStepLayer L step n)
  have hconv : ∀ n : ℕ,
      (fun l : Fin n ↦ ∑ j ∈ Finset.Iic l, u_h (flattenStepLayer L step j.1)) =
        fun l : Fin n ↦ uh_sum l.1 :=
    fun n ↦ funext fun l ↦ sum_Iic_fin_eq_sum_range (fun m ↦ u_h (flattenStepLayer L step m)) l
  rw [hconv]
  induction layer with
  | zero => simp
  | succ k ih =>
    have hk : k < L := Nat.lt_of_succ_le hlayer
    have hsucc : flattenStepLayer L step (k + 1) = flattenStepLayer L step k + 1 := by
      simp [Nat.add_assoc]
    have htake : (List.ofFn (blocks step)).take (k + 1) =
        (List.ofFn (blocks step)).take k ++ [blocks step ⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_ofFn]
    have hlen : ((List.ofFn (blocks step)).take k).length = k := by
      simp [Nat.le_of_lt hk]
    have hs_eq : flattenStepLayer L step k = flattenStepLayer L step 0 + k := by
      simp [flattenStepLayer_apply]
    have hH_sum : cumulativeTextStream h₀ u_h (flattenStepLayer L step k) +
        u_h (flattenStepLayer L step k) =
        cumulativeTextStream h₀ u_h (flattenStepLayer L step 0) + uh_sum k := by
      rw [hs_eq, cumulativeTextStream_add_offset, add_assoc]
      dsimp only [uh_sum]
      rw [← Finset.sum_range_succ]
      congr 2; ext m; simp [flattenStepLayer_apply]
    rw [hsucc, t2vControlledRollout_succ, ih (Nat.le_of_lt hk),
      t2vControlledStep_flatten_lt blocks act eps stepScheduler _ step hk,
      evalSteeredStack_congr_list act eps htake _ _ uh_sum uv_seq,
      evalSteeredStack_append_singleton, congrArg uh_sum hlen, congrArg uv_seq hlen,
      NeuralNetwork.DiTBlock.evalSteered_def, NeuralNetwork.DiTBlock.evalSteered_def, hH_sum]

/-- At `layer = L`, `t2vControlledRollout` equals full `L`-block `DiTBlock.evalSteeredStack` with
cumulative per-layer text perturbations. -/
theorem t2vControlledRollout_flattenStepLayer_end (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ)
    (u_v : ℕ → Fin (F * Q) → Fin d_model → ℝ) (step : ℕ) :
    t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v
        (flattenStepLayer L step L) =
      NeuralNetwork.DiTBlock.evalSteeredStack (List.ofFn (blocks step)) act eps
        (cumulativeTextStream h₀ u_h (flattenStepLayer L step 0))
        (t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v
          (flattenStepLayer L step 0))
        (fun l ↦ ∑ j ∈ Finset.Iic l, u_h (flattenStepLayer L step j.1))
        (fun l ↦ u_v (flattenStepLayer L step l.1)) := by
  let uh_sum : ℕ → Fin C → Fin d_text → ℝ :=
    fun n ↦ ∑ m ∈ Finset.range (n + 1), u_h (flattenStepLayer L step m)
  have hconv : ∀ n : ℕ,
      (fun l : Fin n ↦ ∑ j ∈ Finset.Iic l, u_h (flattenStepLayer L step j.1)) =
        fun l : Fin n ↦ uh_sum l.1 :=
    fun n ↦ funext fun l ↦ sum_Iic_fin_eq_sum_range (fun m ↦ u_h (flattenStepLayer L step m)) l
  have htake : (List.ofFn (blocks step)).take L = List.ofFn (blocks step) :=
    List.take_of_length_le (by simp)
  rw [t2vControlledRollout_flattenStepLayer_le blocks act eps stepScheduler h₀ x₀ u_h u_v
    step (le_refl L), hconv, hconv]
  exact evalSteeredStack_congr_list act eps htake _ _ uh_sum
    (fun m ↦ u_v (flattenStepLayer L step m))

/-- Across pass boundaries, pass `step + 1` layer `0` of `t2vControlledRollout` equals the
patchified scheduler update applied to `steeredDitDenoisingPass` (`M_steer`, Eq. (11a)) of pass
`step`. -/
theorem t2vControlledRollout_next_pass (h₀ : Fin C → Fin d_text → ℝ)
    (x₀ : Fin (F * Q) → Fin d_model → ℝ) (u_h : ℕ → Fin C → Fin d_text → ℝ)
    (u_v : ℕ → Fin (F * Q) → Fin d_model → ℝ) (step : ℕ) :
    t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v
        (flattenStepLayer L (step + 1) 0) =
      patchifyTensor (stepScheduler step
        (steeredDitDenoisingPass (List.ofFn (blocks step)) act eps
          (cumulativeTextStream h₀ u_h (flattenStepLayer L step 0))
          (unpatchifyTensor
            (t2vControlledRollout blocks act eps stepScheduler h₀ x₀ u_h u_v
              (flattenStepLayer L step 0)))
          (fun l ↦ u_h (flattenStepLayer L step l.1))
          (fun l ↦ u_v (flattenStepLayer L step l.1)))) := by
  have hbound : flattenStepLayer L (step + 1) 0 = flattenStepLayer L step L + 1 := by
    simp [flattenStepLayer_apply]; ring
  rw [hbound, t2vControlledRollout_succ, t2vControlledStep_flatten_boundary,
    t2vControlledRollout_flattenStepLayer_end, steeredDitDenoisingPass_def,
    patchifyTensor_unpatchifyTensor]
end StepAndRollout

/-- Pass `step` layer `0` of `t2vUnsteeredRollout` equals `patchifyTensor` of pass `step` of
`reverseDiffusionLatent` when `stepScheduler` evaluates `scheduler` along the pass trajectory. -/
theorem t2vUnsteeredRollout_eq_patchify_reverseDiffusionLatent (act : ℝ → ℝ) (eps : ℝ)
    (embed : (Fin P_len → Fin d_prompt → ℝ) → (Fin C → Fin d_text → ℝ))
    (scheduler : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F → Fin Q → Fin d_model → ℝ) →
      (Fin F → Fin Q → Fin d_model → ℝ))
    (prompt : Fin P_len → Fin d_prompt → ℝ) (xHat₀ : Fin F → Fin Q → Fin d_model → ℝ) (step : ℕ) :
    let denoiser := fun τ xHat H ↦ ditDenoisingPass (List.ofFn (blocks τ)) act eps H xHat
    let xHatTraj := reverseDiffusionLatent denoiser embed scheduler prompt xHat₀
    let stepScheduler := fun τ μ ↦ scheduler τ (xHatTraj τ) μ
    t2vUnsteeredRollout blocks act eps stepScheduler (embed prompt) (patchifyTensor xHat₀)
        (flattenStepLayer L step 0) = patchifyTensor (xHatTraj step) := by
  intro denoiser xHatTraj stepScheduler
  induction step with
  | zero => simp [xHatTraj]
  | succ step ih =>
    rw [t2vUnsteeredRollout_next_pass, ih, unpatchifyTensor_patchifyTensor]; rfl

/-- Flattened step map `t2vControlledStep` is `ContDiff ℝ r` jointly in `(x_s, u_h_s, u_v_s)`
when `act` and `stepScheduler (unflattenStep L s)` are `ContDiff ℝ r` and `0 < eps, F, Q, C`. -/
theorem contDiff_t2vControlledStep {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hF : 0 < F) (hQ : 0 < Q) (hC : 0 < C)
    {stepScheduler : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F → Fin Q → Fin d_model → ℝ)}
    (H_s : Fin C → Fin d_text → ℝ) (s : ℕ)
    (hSched : ContDiff ℝ r (stepScheduler (unflattenStep L s))) :
    ContDiff ℝ r (fun p : (Fin (F * Q) → Fin d_model → ℝ) ×
        (Fin C → Fin d_text → ℝ) × (Fin (F * Q) → Fin d_model → ℝ) ↦
      t2vControlledStep blocks act eps stepScheduler H_s s p.1 p.2.1 p.2.2) := by
  let P := (Fin (F * Q) → Fin d_model → ℝ) ×
    (Fin C → Fin d_text → ℝ) × (Fin (F * Q) → Fin d_model → ℝ)
  by_cases hl : unflattenLayer L s < L
  · have heq :
        (fun p : P ↦ t2vControlledStep blocks act eps stepScheduler H_s s p.1 p.2.1 p.2.2) =
          fun p ↦ (blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).evalSteered
            act eps H_s p.1 p.2.1 p.2.2 := by
      ext p i a; rw [t2vControlledStep_def]; split_ifs; rfl
    rw [heq]
    exact ((blocks (unflattenStep L s) ⟨unflattenLayer L s, hl⟩).contDiff_evalSteered
      ha heps (Nat.mul_pos hF hQ) hC).comp (contDiff_const.prodMk contDiff_id)
  · have heq :
        (fun p : P ↦ t2vControlledStep blocks act eps stepScheduler H_s s p.1 p.2.1 p.2.2) =
          fun p ↦ patchifyTensor (stepScheduler (unflattenStep L s) (unpatchifyTensor p.1)) := by
      ext p i a; rw [t2vControlledStep_def]; split_ifs; rfl
    rw [heq]
    exact contDiff_patchifyTensor.comp (hSched.comp (contDiff_unpatchifyTensor.comp contDiff_fst))

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `contDiff_t2vControlledStep` for `Real.tanh`. -/
theorem contDiff_t2vControlledStep_tanh {eps : ℝ} (heps : 0 < eps) (hF : 0 < F) (hQ : 0 < Q)
    (hC : 0 < C)
    {stepScheduler : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F → Fin Q → Fin d_model → ℝ)}
    (H_s : Fin C → Fin d_text → ℝ) (s : ℕ)
    (hSched : ContDiff ℝ ⊤ (stepScheduler (unflattenStep L s))) :
    ContDiff ℝ ⊤ (fun p : (Fin (F * Q) → Fin d_model → ℝ) ×
        (Fin C → Fin d_text → ℝ) × (Fin (F * Q) → Fin d_model → ℝ) ↦
      t2vControlledStep blocks Real.tanh eps stepScheduler H_s s p.1 p.2.1 p.2.2) :=
  contDiff_t2vControlledStep blocks NeuralNetwork.contDiff_tanh heps hF hQ hC H_s s hSched

/-- Unsteered flattened step map `t2vUnsteeredStep` is `ContDiff ℝ r` in `x_s`. -/
theorem contDiff_t2vUnsteeredStep {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hF : 0 < F) (hQ : 0 < Q) (hC : 0 < C)
    {stepScheduler : ℕ → (Fin F → Fin Q → Fin d_model → ℝ) → (Fin F → Fin Q → Fin d_model → ℝ)}
    (H : Fin C → Fin d_text → ℝ) (s : ℕ)
    (hSched : ContDiff ℝ r (stepScheduler (unflattenStep L s))) :
    ContDiff ℝ r (t2vUnsteeredStep blocks act eps stepScheduler H s) := by
  have heq : t2vUnsteeredStep blocks act eps stepScheduler H s =
      fun x ↦ t2vControlledStep blocks act eps stepScheduler H s x 0 0 := by
    ext x i a; exact (t2vControlledStep_zero blocks act eps stepScheduler H s x).symm ▸ rfl
  rw [heq]; exact (contDiff_t2vControlledStep blocks ha heps hF hQ hC H s hSched).comp
    (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
end FlattenedDynamics

/-! ### Multi-Step Non-Degenerate DiT Steering Witness -/

section MultiStepWitness
private def t2vIdAffine : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
private def t2vDoubleAffine : NeuralNetwork.AffineLayer 2 2 := ⟨(2 : ℝ) • 1, 0⟩
private def t2vOutAffine : NeuralNetwork.AffineLayer (1 * 2) 2 :=
  ⟨Matrix.of fun i r ↦ if i.val = r.val then 1 else 0, 0⟩
private def t2vHead : NeuralNetwork.AttentionHead 2 2 2 := ⟨t2vIdAffine, t2vIdAffine, t2vIdAffine⟩
private def t2vMHA : NeuralNetwork.MultiHeadAttention 1 2 2 2 := ⟨fun _ ↦ t2vHead, t2vOutAffine⟩
private def t2vFFN : NeuralNetwork.FeedForwardSublayer 2 2 := ⟨t2vIdAffine, t2vIdAffine⟩
private def t2vUnitNorm : NeuralNetwork.LayerNormAffine 2 := ⟨fun _ ↦ 1, 0⟩
private def t2vWitnessBlock : NeuralNetwork.DiTBlock 1 2 2 2 2 2 :=
  ⟨t2vMHA, t2vMHA, t2vDoubleAffine, t2vFFN, t2vUnitNorm, t2vUnitNorm, t2vUnitNorm⟩
private def t2vWitnessBlocks : ℕ → Fin 2 → NeuralNetwork.DiTBlock 1 2 2 2 2 2 :=
  fun _ _ ↦ t2vWitnessBlock
private noncomputable def t2vWitnessScheduler :
    ℕ → (Fin 2 → Fin 1 → Fin 2 → ℝ) → (Fin 2 → Fin 1 → Fin 2 → ℝ) := fun _ V ↦ (1 / 2 : ℝ) • V

private lemma t2vOutAffine_eval (v : Fin (1 * 2) → ℝ) (a : Fin 2) :
    t2vOutAffine.eval v a = v ⟨a.val, by omega⟩ := by
  rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases a <;> simp [t2vOutAffine]

private lemma t2vMHA_const_val (Xq : Fin 2 → Fin 2 → ℝ) (c : ℝ) (i a : Fin 2) :
    t2vMHA.eval (NeuralNetwork.fullMask 2 2) Xq (fun _ _ ↦ c) i a = c := by
  have hhead : t2vHead.eval (NeuralNetwork.fullMask 2 2) Xq (fun _ _ ↦ c) i a = c := by
    rw [NeuralNetwork.AttentionHead.eval_apply, NeuralNetwork.scaledDotProductAttention_apply]
    have hwv : ∀ j : Fin 2, t2vHead.wv.eval (fun _ : Fin 2 ↦ c) a = c := fun _ ↦ by
      fin_cases a <;> simp [t2vHead, t2vIdAffine, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hwv j], ← Finset.sum_mul,
      NeuralNetwork.sum_attentionWeights_eq_one _ _
        (NeuralNetwork.fullMask_nonempty (by norm_num) i), one_mul]
  rw [NeuralNetwork.MultiHeadAttention.eval_apply]
  change t2vOutAffine.eval
    (t2vMHA.concatHeads (NeuralNetwork.fullMask 2 2) Xq (fun _ _ ↦ c) i) a = c
  rw [t2vOutAffine_eval, NeuralNetwork.MultiHeadAttention.concatHeads_apply]
  have hsymm : finProdFinEquiv.symm (⟨a.val, by omega⟩ : Fin (1 * 2)) = (0, a) := by
    fin_cases a <;> decide
  rw [hsymm]; exact hhead

private lemma t2vUnitNorm_const (c : ℝ) : t2vUnitNorm.eval 1 (fun _ ↦ c) = 0 := by
  ext a; rw [NeuralNetwork.LayerNormAffine.eval_apply, NeuralNetwork.layerNorm_apply,
    NeuralNetwork.coordMean_const (by norm_num)]; simp [t2vUnitNorm]

private lemma t2vWitnessBlock_eval_rowConst (c : Fin (2 * 1) → ℝ) (δ : ℝ) :
    t2vWitnessBlock.eval Real.tanh 1 (fun _ : Fin 2 ↦ fun _ : Fin 2 ↦ δ) (fun i _ ↦ c i) =
      fun i _ ↦ c i + 2 * δ := by
  have hnorm1 : (fun j : Fin 2 ↦ t2vWitnessBlock.norm1.eval 1 (fun _ ↦ c j)) = 0 := by
    ext j a; exact congrFun (t2vUnitNorm_const (c j)) a
  have hself : t2vWitnessBlock.selfAttnStep 1 (fun i _ ↦ c i) = fun i _ ↦ c i := by
    ext i a; rw [NeuralNetwork.DiTBlock.selfAttnStep_apply, hnorm1]
    change c i + t2vMHA.eval (NeuralNetwork.fullMask 2 2) 0 (fun _ _ ↦ 0) i a = c i
    rw [t2vMHA_const_val _ 0 i a, add_zero]
  have hproj : (fun _ : Fin 2 ↦ t2vWitnessBlock.textProj.eval (fun _ : Fin 2 ↦ δ)) =
      fun _ _ ↦ 2 * δ := by
    ext j a; fin_cases a <;> simp [t2vWitnessBlock, t2vDoubleAffine,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hcross : t2vWitnessBlock.crossAttnStep 1 (fun i _ ↦ c i)
      (fun _ : Fin 2 ↦ fun _ : Fin 2 ↦ δ) = fun i _ ↦ c i + 2 * δ := by
    ext i a; rw [NeuralNetwork.DiTBlock.crossAttnStep_apply, hproj]
    change c i + t2vMHA.eval (NeuralNetwork.fullMask 2 2) _ (fun _ _ ↦ 2 * δ) i a = c i + 2 * δ
    rw [t2vMHA_const_val _ (2 * δ) i a]
  have hffn0 : t2vFFN.eval Real.tanh 0 = 0 := by
    ext a; fin_cases a <;> simp [t2vFFN, t2vIdAffine,
      NeuralNetwork.FeedForwardSublayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
  ext i a
  rw [NeuralNetwork.DiTBlock.eval_apply, hself, hcross, NeuralNetwork.DiTBlock.mlpStep_apply]
  have hn3 : t2vWitnessBlock.norm3.eval 1 (fun _ ↦ c i + 2 * δ) = 0 :=
    t2vUnitNorm_const (c i + 2 * δ)
  rw [hn3]; change (c i + 2 * δ) + t2vFFN.eval Real.tanh 0 a = c i + 2 * δ; rw [hffn0]; simp

private noncomputable def t2vWitnessCoeff (α β : ℝ) (c₀ : Fin (2 * 1) → ℝ) :
    ℕ → Fin (2 * 1) → ℝ
  | 0 => c₀
  | s + 1 =>
    if unflattenLayer 2 s < 2 then
      fun i ↦ t2vWitnessCoeff α β c₀ s i + 2 * (((s : ℝ) + 1) * α) + β
    else fun i ↦ (1 / 2 : ℝ) * t2vWitnessCoeff α β c₀ s i

private lemma t2vWitnessRollout_const (α β : ℝ) (c₀ : Fin (2 * 1) → ℝ) (s : ℕ) :
    t2vControlledRollout t2vWitnessBlocks Real.tanh 1 t2vWitnessScheduler 0
        (fun i _ ↦ c₀ i) (fun _ ↦ broadcastTextControl 2 (fun _ ↦ α)) (fun _ _ _ ↦ β) s =
      fun i _ ↦ t2vWitnessCoeff α β c₀ s i := by
  have hcum : ∀ k : ℕ, cumulativeTextStream (0 : Fin 2 → Fin 2 → ℝ)
      (fun _ ↦ broadcastTextControl 2 (fun _ ↦ α)) k = fun _ _ ↦ (k : ℝ) * α := by
    intro k; induction k with
    | zero => ext j a; simp
    | succ k ihk =>
      rw [cumulativeTextStream_succ, ihk]; ext j a; simp [broadcastTextControl_apply]; ring
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [t2vControlledRollout_succ, ih, hcum s, t2vControlledStep_def]; split_ifs with hl
    · have hH : (fun _ : Fin 2 ↦ fun _ : Fin 2 ↦ (s : ℝ) * α) +
          broadcastTextControl 2 (fun _ ↦ α) = fun _ _ ↦ ((s : ℝ) + 1) * α := by
        ext j a; simp [broadcastTextControl_apply]; ring
      ext i a; rw [NeuralNetwork.DiTBlock.evalSteered_apply, hH]
      have hev := congrFun (congrFun (t2vWitnessBlock_eval_rowConst
        (t2vWitnessCoeff α β c₀ s) (((s : ℝ) + 1) * α)) i) a
      simp only [t2vWitnessBlocks, Pi.add_apply, t2vWitnessCoeff, hl, ↓reduceIte] at hev ⊢
      rw [hev]
    · have hsched : patchifyTensor (t2vWitnessScheduler (unflattenStep 2 s)
          (unpatchifyTensor (fun i _ ↦ t2vWitnessCoeff α β c₀ s i))) =
          fun i _ ↦ (1 / 2 : ℝ) * t2vWitnessCoeff α β c₀ s i := by
        rw [show t2vWitnessScheduler (unflattenStep 2 s) = fun V ↦ (1 / 2 : ℝ) • V from rfl,
          patchifyTensor_smul, patchifyTensor_unpatchifyTensor]; rfl
      rw [hsched]; ext i a; simp only [t2vWitnessCoeff, hl, ↓reduceIte]

/-- Concrete non-degenerate multi-step T2V DiT steering witness (`T = 2, L = 2`, horizon
`T(L + 1) = 6`, `F = 2, Q = 1`, `C = 2`, `d_model = d_text = 2`, `Real.tanh`, `eps = 1`): every
step map `t2vControlledStep` is `ContDiff ℝ ⊤` jointly in `(x_s, u_h_s, u_v_s)`, zero-control
rollout matches unsteered rollout at every step, and terminal `6`-step activation exhibits strict
sensitivity to both nonzero broadcast text control `broadcastTextControl 2 u` and nonzero
video-token control `u_v`. -/
theorem exists_t2v_multiStep_smooth_and_steering_sensitive :
    ∃ (blocks : ℕ → Fin 2 → NeuralNetwork.DiTBlock 1 2 2 2 2 2)
      (stepScheduler : ℕ → (Fin 2 → Fin 1 → Fin 2 → ℝ) → (Fin 2 → Fin 1 → Fin 2 → ℝ))
      (h₀ : Fin 2 → Fin 2 → ℝ) (x₀ : Fin (2 * 1) → Fin 2 → ℝ)
      (u : Fin 2 → ℝ) (u_v : ℕ → Fin (2 * 1) → Fin 2 → ℝ),
      broadcastTextControl 2 u ≠ 0 ∧ u_v ≠ 0 ∧
      (∀ (s : ℕ) (H_s : Fin 2 → Fin 2 → ℝ),
        ContDiff ℝ ⊤ (fun p : (Fin (2 * 1) → Fin 2 → ℝ) ×
            (Fin 2 → Fin 2 → ℝ) × (Fin (2 * 1) → Fin 2 → ℝ) ↦
          t2vControlledStep blocks Real.tanh 1 stepScheduler H_s s p.1 p.2.1 p.2.2)) ∧
      (∀ s ≤ 2 * (2 + 1),
        t2vControlledRollout blocks Real.tanh 1 stepScheduler h₀ x₀ 0 0 s =
          t2vUnsteeredRollout blocks Real.tanh 1 stepScheduler h₀ x₀ s) ∧
      t2vControlledRollout blocks Real.tanh 1 stepScheduler h₀ x₀
          (fun _ ↦ broadcastTextControl 2 u) 0 (2 * (2 + 1)) ≠
        t2vUnsteeredRollout blocks Real.tanh 1 stepScheduler h₀ x₀ (2 * (2 + 1)) ∧
      t2vControlledRollout blocks Real.tanh 1 stepScheduler h₀ x₀ 0 u_v (2 * (2 + 1)) ≠
        t2vUnsteeredRollout blocks Real.tanh 1 stepScheduler h₀ x₀ (2 * (2 + 1)) := by
  let c₀ : Fin (2 * 1) → ℝ := fun i ↦ if i.val = 0 then 1 else -1
  let h₀ : Fin 2 → Fin 2 → ℝ := 0
  have hu0 : t2vUnsteeredRollout t2vWitnessBlocks Real.tanh 1 t2vWitnessScheduler h₀
      (fun i _ ↦ c₀ i) (2 * (2 + 1)) = fun i _ ↦ t2vWitnessCoeff 0 0 c₀ 6 i := by
    rw [← t2vControlledRollout_zero_controls]
    convert t2vWitnessRollout_const 0 0 c₀ 6 using 2; ext; simp
  refine ⟨t2vWitnessBlocks, t2vWitnessScheduler, h₀, fun i _ ↦ c₀ i,
    fun _ ↦ 1, fun _ _ _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
  · intro h; have h000 := congrFun (congrFun (congrFun h 0) 0) 0; simp at h000
  · exact fun s H_s ↦ contDiff_t2vControlledStep_tanh t2vWitnessBlocks (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) H_s s (contDiff_id.const_smul (1 / 2 : ℝ))
  · exact fun s _ ↦ t2vControlledRollout_zero_controls _ _ _ _ _ _ s
  · intro heq
    have ht : t2vControlledRollout t2vWitnessBlocks Real.tanh 1 t2vWitnessScheduler h₀
        (fun i _ ↦ c₀ i) (fun _ ↦ broadcastTextControl 2 (fun _ ↦ 1)) 0 (2 * (2 + 1)) =
        fun i _ ↦ t2vWitnessCoeff 1 0 c₀ 6 i := by
      convert t2vWitnessRollout_const 1 0 c₀ 6 using 2
    have h00 := congrFun (congrFun heq 0) 0
    rw [ht, hu0] at h00; simp only [t2vWitnessCoeff, unflattenLayer_apply, c₀] at h00
    norm_num at h00
  · intro heq
    have hv : t2vControlledRollout t2vWitnessBlocks Real.tanh 1 t2vWitnessScheduler h₀
        (fun i _ ↦ c₀ i) 0 (fun _ _ _ ↦ 1) (2 * (2 + 1)) =
        fun i _ ↦ t2vWitnessCoeff 0 1 c₀ 6 i := by
      convert t2vWitnessRollout_const 0 1 c₀ 6 using 2; ext; simp
    have h00 := congrFun (congrFun heq 0) 0
    rw [hv, hu0] at h00; simp only [t2vWitnessCoeff, unflattenLayer_apply, c₀] at h00
    norm_num at h00
end MultiStepWitness

end Papers.arxiv_2606_04775

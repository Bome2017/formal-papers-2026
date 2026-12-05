module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Tong, Peng Chen, "From Sparse
   Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction", arXiv:2602.04201
   (v1), https://arxiv.org/abs/2602.04201v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2602_04201.Defs

/-!
# STRIDE Temporal Window Encoders, Modulated INR Decoders, and Reconstruction Metrics

Formalizes the neural architectures, coordinate encodings, normalization maps, MSE training loss,
and evaluation metrics of Yanjie Tong and Peng Chen, *From Sparse Sensors to Continuous Fields:
STRIDE for Spatiotemporal Reconstruction* (`arXiv:2602.04201v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_04201.zeroPaddedObs`, `Papers.arxiv_2602_04201.recurrentHiddenSeq`,
  `Papers.arxiv_2602_04201.recurrentWindowEncoder`, `Papers.arxiv_2602_04201.lstmWindowEncoder`.
- `Papers.arxiv_2602_04201.SirenArch`, `Papers.arxiv_2602_04201.sirenEval`,
  `Papers.arxiv_2602_04201.ModulatedSirenArch`, `Papers.arxiv_2602_04201.modulatedSirenEval`.
- `Papers.arxiv_2602_04201.FmmnnLayer`, `Papers.arxiv_2602_04201.FmmnnArch`,
  `Papers.arxiv_2602_04201.fmmnnEval`, `Papers.arxiv_2602_04201.ModulatedFmmnnArch`,
  `Papers.arxiv_2602_04201.modulatedFmmnnEval`.
- `Papers.arxiv_2602_04201.fourierSpatialEncode`, `Papers.arxiv_2602_04201.channelNormalize`,
  `Papers.arxiv_2602_04201.channelDenormalize`, `Papers.arxiv_2602_04201.empiricalMseLoss`,
  `Papers.arxiv_2602_04201.meanRelativeL2Error`,
  `Papers.arxiv_2602_04201.relativeFrobeniusError`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2602.04201v1`): Sections 2.2--2.4
  (Eqs. (2), (4)--(8)) and Sections 4.2--4.3 (Eqs. (17)--(18) and FMMNN parameter counts).

## Formalization Notes

None.
-/

public section

open Function Set
open scoped ContDiff

namespace Papers.arxiv_2602_04201

private lemma contDiff_ofLp {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
  (EuclideanSpace.equiv (Fin d) ℝ).contDiff
private lemma contDiff_toLp {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff
private lemma contDiff_mulVec {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n W.mulVec :=
  contDiff_pi.mpr fun i ↦ show ContDiff ℝ n fun x : Fin d → ℝ ↦ ∑ j : Fin d, W i j * x j from
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)
private lemma contDiff_finAppend_uncurry {m d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ Fin.append p.1 p.2) := by
  refine contDiff_pi.mpr fun j ↦ Fin.addCases
    (motive := fun j ↦ ContDiff ℝ n fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ Fin.append p.1 p.2 j)
    (fun i ↦ ?_) (fun i ↦ ?_) j
  · have h : (fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ Fin.append p.1 p.2 (Fin.castAdd d i)) =
        fun p ↦ p.1 i := funext fun p ↦ Fin.append_left p.1 p.2 i
    exact h ▸ (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst
  · have h : (fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ Fin.append p.1 p.2 (Fin.natAdd m i)) =
        fun p ↦ p.2 i := funext fun p ↦ Fin.append_right p.1 p.2 i
    exact h ▸ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp contDiff_snd

/-- Layer-dimension sequence $(d_{\mathrm{in}}, w_0, \dots, w_{L-1})$ across $L$ layers. -/
abbrev layerDims (dIn : ℕ) {L : ℕ} (widths : Fin L → ℕ) : Fin (L + 1) → ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) dIn widths

/-! ### Recurrent Window Encoder, Early-Time Zero Padding, and LSTM Realization -/

section RecurrentEncoders
variable {p d_z m : ℕ}

/-- Early-time zero-padded sensor sequence returning $\boldsymbol{0}$ for $i \le 0$. -/
def zeroPaddedObs (ySeq : ℕ → EuclideanSpace ℝ (Fin p)) (i : ℤ) : EuclideanSpace ℝ (Fin p) :=
  if i ≤ 0 then 0 else ySeq i.toNat
@[simp, grind =] lemma zeroPaddedObs_of_nonpos (ySeq : ℕ → EuclideanSpace ℝ (Fin p)) {i : ℤ}
    (hi : i ≤ 0) : zeroPaddedObs ySeq i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
@[simp, grind =] lemma zeroPaddedObs_of_pos (ySeq : ℕ → EuclideanSpace ℝ (Fin p)) {i : ℤ}
    (hi : 0 < i) : zeroPaddedObs ySeq i = ySeq i.toNat :=
  ite_eq_right_iff.mpr fun h ↦ absurd hi (not_lt.mpr h)
@[simp, grind =] lemma zeroPaddedObs_natCast (ySeq : ℕ → EuclideanSpace ℝ (Fin p)) {t : ℕ}
    (ht : 1 ≤ t) : zeroPaddedObs ySeq (t : ℤ) = ySeq t := by
  rw [zeroPaddedObs_of_pos ySeq (by omega), Int.toNat_natCast]

section GeneralRecurrence
variable (g : EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_z))
/-- Autoregressive hidden sequence evolving from $\boldsymbol{h}_0 = \boldsymbol{0}$ via $g$. -/
def recurrentHiddenSeq (yWin : Fin m → EuclideanSpace ℝ (Fin p)) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin d_z) := Fin.induction 0 fun j h ↦ g h (yWin j)
@[simp, grind =] lemma recurrentHiddenSeq_zero (yWin : Fin m → EuclideanSpace ℝ (Fin p)) :
    recurrentHiddenSeq g yWin 0 = 0 := by simp [recurrentHiddenSeq]
@[simp, grind =] lemma recurrentHiddenSeq_succ (yWin : Fin m → EuclideanSpace ℝ (Fin p))
    (j : Fin m) :
    recurrentHiddenSeq g yWin j.succ = g (recurrentHiddenSeq g yWin j.castSucc) (yWin j) := by
  simp [recurrentHiddenSeq]
/-- Recurrent window encoder returning the final state $\boldsymbol{z} = \boldsymbol{h}_m$. -/
def recurrentWindowEncoder (yWin : Fin m → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin d_z) := recurrentHiddenSeq g yWin (Fin.last m)
@[simp, grind =] lemma recurrentWindowEncoder_zero (yWin : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    recurrentWindowEncoder g yWin = 0 := by simp [recurrentWindowEncoder]
/-- One-step recurrence unfolding of `recurrentWindowEncoder` on a window of length $m + 1$. -/
theorem recurrentWindowEncoder_succ (yWin : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) :
    recurrentWindowEncoder g yWin =
      g (recurrentWindowEncoder g (Fin.init yWin)) (yWin (Fin.last m)) := by
  have hinit : ∀ s : Fin (m + 1),
      recurrentHiddenSeq g yWin s.castSucc = recurrentHiddenSeq g (Fin.init yWin) s := by
    refine Fin.induction (by simp) fun j ih ↦ ?_
    rw [Fin.castSucc_succ, recurrentHiddenSeq_succ, recurrentHiddenSeq_succ, ih]; rfl
  simp only [recurrentWindowEncoder, ← Fin.succ_last, recurrentHiddenSeq_succ, hinit (Fin.last m)]
end GeneralRecurrence

/-- Joint continuity of $g$ implies continuity of `recurrentHiddenSeq g`. -/
theorem continuous_recurrentHiddenSeq
    {g : EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_z)}
    (hg : Continuous (uncurry g)) : Continuous (recurrentHiddenSeq g (m := m)) := by
  refine continuous_pi fun s ↦ Fin.induction
    (motive := fun s ↦ Continuous fun yWin ↦ recurrentHiddenSeq g yWin s)
    (by simpa only [recurrentHiddenSeq_zero] using continuous_const) (fun j ih ↦ ?_) s
  simp_rw [recurrentHiddenSeq_succ]; exact hg.comp (ih.prodMk (continuous_apply j))
/-- Joint continuity of $g$ implies continuity of `recurrentWindowEncoder g`. -/
theorem continuous_recurrentWindowEncoder
    {g : EuclideanSpace ℝ (Fin d_z) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_z)}
    (hg : Continuous (uncurry g)) : Continuous (recurrentWindowEncoder g (m := m)) :=
  (continuous_apply (Fin.last m)).comp (continuous_recurrentHiddenSeq hg)

/-- Canonical LSTM window encoder unstacking $\boldsymbol{y}$ and evaluating `evalForwardFinal`. -/
noncomputable def lstmWindowEncoder (cell : NeuralNetwork.LstmCell p d_z) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin ((k + 1) * p))) : EuclideanSpace ℝ (Fin d_z) :=
  WithLp.toLp 2 (cell.evalForwardFinal fun t : Fin (k + 1) ↦
    (((windowStack (k + 1) p).symm y).ofLp t).ofLp)
@[simp, grind =] lemma lstmWindowEncoder_ofLp_apply (cell : NeuralNetwork.LstmCell p d_z) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin ((k + 1) * p))) (j : Fin d_z) :
    (lstmWindowEncoder cell k y).ofLp j = cell.evalForwardFinal (fun t : Fin (k + 1) ↦
      (((windowStack (k + 1) p).symm y).ofLp t).ofLp) j := by rfl
/-- Smoothness ($C^\infty$) of `lstmWindowEncoder cell k` on $\mathbb{R}^{(k+1)p}$. -/
theorem contDiff_lstmWindowEncoder (cell : NeuralNetwork.LstmCell p d_z) (k : ℕ) :
    ContDiff ℝ ∞ (lstmWindowEncoder cell k) := by
  have h1 := (windowStack (k + 1) p).symm.toContinuousLinearEquiv.contDiff (n := ∞)
  have h2 := (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin p)).contDiff (n := ∞)
  exact contDiff_toLp.comp (cell.contDiff_evalForwardFinal.comp (contDiff_pi.mpr fun t ↦
    contDiff_ofLp.comp ((contDiff_apply ℝ (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin p)) t).comp
      (h2.comp h1))))
/-- Continuity of `lstmWindowEncoder cell k` on $\mathbb{R}^{(k+1)p}$. -/
theorem continuous_lstmWindowEncoder (cell : NeuralNetwork.LstmCell p d_z) (k : ℕ) :
    Continuous (lstmWindowEncoder cell k) := (contDiff_lstmWindowEncoder cell k).continuous
/-- Strict coordinatewise bound $|(\mathcal{G}_{\mathrm{LSTM}}(\boldsymbol{y}))_j| < 1$. -/
theorem abs_lstmWindowEncoder_ofLp_lt_one (cell : NeuralNetwork.LstmCell p d_z) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin ((k + 1) * p))) (j : Fin d_z) :
    |(lstmWindowEncoder cell k y).ofLp j| < 1 := by
  rw [lstmWindowEncoder_ofLp_apply]; exact cell.abs_evalForwardFinal_lt_one _ j
/-- Euclidean latent-norm bound $\|\mathcal{G}_{\mathrm{LSTM}}(\boldsymbol{y})\| \le \sqrt{d_z}$. -/
theorem norm_lstmWindowEncoder_le_sqrt (cell : NeuralNetwork.LstmCell p d_z) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin ((k + 1) * p))) :
    ‖lstmWindowEncoder cell k y‖ ≤ Real.sqrt (d_z : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by simp : ∑ _ : Fin d_z, (1 : ℝ) = (d_z : ℝ))
  rw [Real.norm_eq_abs]
  nlinarith [(abs_lstmWindowEncoder_ofLp_lt_one cell k y j).le,
    abs_nonneg ((lstmWindowEncoder cell k y).ofLp j)]
end RecurrentEncoders

/-! ### SIREN and FiLM Shift-Modulated SIREN Decoders -/

section SirenDecoders
variable {dIn dOut dZ L : ℕ} {widths : Fin L → ℕ}

/-- Unmodulated SIREN layer $\sin(\omega_0(\boldsymbol{W}\boldsymbol{\eta} + \boldsymbol{b}))$. -/
noncomputable def sirenLayer (ω₀ : ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ)
    (η : Fin dIn → ℝ) : Fin dOut → ℝ := fun j ↦ Real.sin (ω₀ * ((W.mulVec η) j + b j))
@[simp, grind =] lemma sirenLayer_apply (ω₀ : ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (η : Fin dIn → ℝ) (j : Fin dOut) :
    sirenLayer ω₀ W b η j = Real.sin (ω₀ * ((W.mulVec η) j + b j)) := by rfl
/-- Shift-modulated SIREN layer $\sin(\omega_0(\boldsymbol{W}\boldsymbol{\eta} + \boldsymbol{b} +
\boldsymbol{\phi}))$. -/
noncomputable def modulatedSirenLayer (ω₀ : ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b φ : Fin dOut → ℝ) (η : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun j ↦ Real.sin (ω₀ * ((W.mulVec η) j + b j + φ j))
@[simp, grind =] lemma modulatedSirenLayer_apply (ω₀ : ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b φ : Fin dOut → ℝ) (η : Fin dIn → ℝ) (j : Fin dOut) :
    modulatedSirenLayer ω₀ W b φ η j = Real.sin (ω₀ * ((W.mulVec η) j + b j + φ j)) := by rfl
@[simp, grind =] lemma modulatedSirenLayer_zero_shift (ω₀ : ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (η : Fin dIn → ℝ) :
    modulatedSirenLayer ω₀ W b 0 η = sirenLayer ω₀ W b η := by ext j; simp

/-- Standard SIREN architecture with $L$ sinusoidal hidden layers and affine output layer. -/
structure SirenArch (dIn dOut L : ℕ) (widths : Fin L → ℕ) where
  /-- Frequency bandwidth hyperparameter $\omega_0$. -/
  omega0 : ℝ
  /-- Hidden weight matrices $\boldsymbol{W}_i$ for $i = 0, \dots, L - 1$. -/
  hidWeight : ∀ i : Fin L, Matrix (Fin (widths i)) (Fin (layerDims dIn widths i.castSucc)) ℝ
  /-- Hidden bias vectors $\boldsymbol{b}_i$ for $i = 0, \dots, L - 1$. -/
  hidBias : ∀ i : Fin L, Fin (widths i) → ℝ
  /-- Output weight matrix $\boldsymbol{W}_L$. -/
  outWeight : Matrix (Fin dOut) (Fin (layerDims dIn widths (Fin.last L))) ℝ
  /-- Output bias vector $\boldsymbol{b}_L$. -/
  outBias : Fin dOut → ℝ

/-- Trainable scalar parameter count of a `SirenArch`. -/
def SirenArch.trainableParamCount (_ : SirenArch dIn dOut L widths) : ℕ :=
  (∑ i : Fin L, widths i * (layerDims dIn widths i.castSucc + 1)) +
    dOut * (layerDims dIn widths (Fin.last L) + 1)
private noncomputable def sirenHiddenStates (arch : SirenArch dIn dOut L widths)
    (φ : ∀ i : Fin L, Fin (widths i) → ℝ) (ξ : Fin dIn → ℝ) :
    ∀ s : Fin (L + 1), Fin (layerDims dIn widths s) → ℝ :=
  Fin.induction ξ fun i η ↦
    modulatedSirenLayer arch.omega0 (arch.hidWeight i) (arch.hidBias i) (φ i) η
/-- Unmodulated SIREN evaluation $f_\theta(\boldsymbol{\xi}) \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
noncomputable def sirenEval (arch : SirenArch dIn dOut L widths)
    (ξ : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2
    (arch.outWeight.mulVec (sirenHiddenStates arch 0 ξ.ofLp (Fin.last L)) + arch.outBias)

/-- FiLM shift-modulated SIREN pairing a shared `SirenArch` with an affine hypernetwork. -/
structure ModulatedSirenArch (dIn dOut dZ L : ℕ) (widths : Fin L → ℕ) where
  /-- Shared SIREN backbone $\theta$. -/
  base : SirenArch dIn dOut L widths
  /-- Hypernetwork weight matrices $\boldsymbol{H}_i \in \mathbb{R}^{w_i \times d_z}$. -/
  modWeight : ∀ i : Fin L, Matrix (Fin (widths i)) (Fin dZ) ℝ
  /-- Hypernetwork bias vectors $\boldsymbol{d}_i \in \mathbb{R}^{w_i}$. -/
  modBias : ∀ i : Fin L, Fin (widths i) → ℝ

/-- Hypernetwork scalar parameter count $\sum_{i=0}^{L-1} w_i (d_z + 1)$. -/
def ModulatedSirenArch.hyperParamCount (_ : ModulatedSirenArch dIn dOut dZ L widths) : ℕ :=
  ∑ i : Fin L, widths i * (dZ + 1)

section ModulatedSirenProps
variable (arch : ModulatedSirenArch dIn dOut dZ L widths)
/-- Affine FiLM shift modulation $\boldsymbol{\phi}_i(\boldsymbol{z})$ on layer $i$. -/
def ModulatedSirenArch.shiftAt (z : EuclideanSpace ℝ (Fin dZ)) (i : Fin L) : Fin (widths i) → ℝ :=
  (arch.modWeight i).mulVec z.ofLp + arch.modBias i
/-- Total trainable parameter count of a `ModulatedSirenArch` (backbone plus hypernetwork). -/
def ModulatedSirenArch.trainableParamCount : ℕ :=
  arch.base.trainableParamCount + arch.hyperParamCount
/-- Explicit parameter-count formula for `ModulatedSirenArch`. -/
theorem ModulatedSirenArch.trainableParamCount_eq_sum :
    arch.trainableParamCount =
      (∑ i : Fin L, widths i * (layerDims dIn widths i.castSucc + 1)) +
        dOut * (layerDims dIn widths (Fin.last L) + 1) + ∑ i : Fin L, widths i * (dZ + 1) := by rfl
/-- Conditional SIREN decoder evaluation $\mathcal{F}(\boldsymbol{\xi}, \boldsymbol{z})$. -/
noncomputable def modulatedSirenEval (ξ : EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dZ)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (arch.base.outWeight.mulVec
    (sirenHiddenStates arch.base (arch.shiftAt z) ξ.ofLp (Fin.last L)) + arch.base.outBias)
/-- Whenever `arch.shiftAt z = 0`, `modulatedSirenEval arch ξ z` equals `sirenEval arch.base ξ`. -/
theorem modulatedSirenEval_eq_sirenEval_of_shiftAt_zero (ξ : EuclideanSpace ℝ (Fin dIn))
    {z : EuclideanSpace ℝ (Fin dZ)} (hz : arch.shiftAt z = 0) :
    modulatedSirenEval arch ξ z = sirenEval arch.base ξ := by
  simp only [modulatedSirenEval, sirenEval, hz]
/-- Joint $C^\infty$ smoothness of `modulatedSirenEval arch` in $(\boldsymbol{\xi},
\boldsymbol{z})$. -/
theorem contDiff_modulatedSirenEval :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
      modulatedSirenEval arch p.1 p.2) := by
  have hstates : ∀ s : Fin (L + 1),
      ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
        sirenHiddenStates arch.base (arch.shiftAt p.2) p.1.ofLp s) := by
    refine Fin.induction (contDiff_ofLp.comp contDiff_fst) fun i ih ↦ ?_
    have hw := (contDiff_mulVec (n := ∞) (arch.base.hidWeight i)).comp ih
    have hφ : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
        arch.shiftAt p.2 i) :=
      ((contDiff_mulVec (arch.modWeight i)).comp
        (contDiff_ofLp.comp (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin dIn))))).add
        contDiff_const
    refine contDiff_pi.mpr fun j ↦ Real.contDiff_sin.comp (contDiff_const.mul ?_)
    exact (((contDiff_apply ℝ _ j).comp hw).add contDiff_const).add ((contDiff_apply ℝ _ j).comp hφ)
  exact contDiff_toLp.comp
    (((contDiff_mulVec arch.base.outWeight).comp (hstates (Fin.last L))).add contDiff_const)
/-- Joint continuity of `modulatedSirenEval arch` in $(\boldsymbol{\xi}, \boldsymbol{z})$. -/
theorem continuous_modulatedSirenEval :
    Continuous (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
      modulatedSirenEval arch p.1 p.2) := (contDiff_modulatedSirenEval arch).continuous
/-- Uniform Euclidean output bound on `modulatedSirenEval` for positive hidden depth $L > 0$. -/
theorem norm_modulatedSirenEval_le (hL : 0 < L) (ξ : EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dZ)) :
    ‖modulatedSirenEval arch ξ z‖ ≤ Real.sqrt (∑ q : Fin dOut,
      ((∑ r : Fin (layerDims dIn widths (Fin.last L)), |arch.base.outWeight q r|) +
        |arch.base.outBias q|) ^ 2) := by
  have hlast : ∀ r : Fin (layerDims dIn widths (Fin.last L)),
      |sirenHiddenStates arch.base (arch.shiftAt z) ξ.ofLp (Fin.last L) r| ≤ 1 := by
    cases L with
    | zero => exact absurd hL (lt_irrefl 0)
    | succ m => exact fun _ ↦ Real.abs_sin_le_one _
  rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun q _ ↦ ?_; rw [Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  change |(∑ r, arch.base.outWeight q r *
      sirenHiddenStates arch.base (arch.shiftAt z) ξ.ofLp (Fin.last L) r) + arch.base.outBias q| ≤ _
  refine (abs_add_le _ _).trans (add_le_add_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)) _)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hlast r)
end ModulatedSirenProps

/-- Zero hypernetwork parameters reduce `modulatedSirenEval` identically to `sirenEval`. -/
@[simp, grind =] theorem modulatedSirenEval_zero_hyper (base : SirenArch dIn dOut L widths)
    (ξ : EuclideanSpace ℝ (Fin dIn)) (z : EuclideanSpace ℝ (Fin dZ)) :
    modulatedSirenEval ⟨base, 0, 0⟩ ξ z = sirenEval base ξ :=
  modulatedSirenEval_eq_sirenEval_of_shiftAt_zero ⟨base, 0, 0⟩ ξ
    (by ext i j; simp [ModulatedSirenArch.shiftAt])
/-- Smoothness ($C^\infty$) of the unmodulated `sirenEval arch`. -/
theorem contDiff_sirenEval (arch : SirenArch dIn dOut L widths) :
    ContDiff ℝ ∞ (sirenEval arch) := by
  have heq : sirenEval arch = fun ξ ↦ modulatedSirenEval (dZ := 0) ⟨arch, 0, 0⟩ ξ 0 := by
    ext ξ q; simp
  rw [heq]; exact (contDiff_modulatedSirenEval ⟨arch, 0, 0⟩).comp₂ contDiff_id contDiff_const
end SirenDecoders

/-! ### FMMNN and Shift-Modulated FMMNN Decoders -/

section FmmnnDecoders
variable {dIn dOut dZ m nWidth dRank : ℕ} {widths ranks : Fin m → ℕ} {outWidth : ℕ}

/-- Single FMMNN layer with fixed random $(\boldsymbol{W}, \boldsymbol{b})$ and trainable
$(\boldsymbol{A}, \boldsymbol{c})$. -/
structure FmmnnLayer (dIn nWidth dRank : ℕ) where
  /-- Fixed random basis weights $\boldsymbol{W}$. -/
  randWeight : Matrix (Fin nWidth) (Fin dIn) ℝ
  /-- Fixed random basis bias $\boldsymbol{b}$. -/
  randBias : Fin nWidth → ℝ
  /-- Trainable rank-projection matrix $\boldsymbol{A}$. -/
  compWeight : Matrix (Fin dRank) (Fin nWidth) ℝ
  /-- Trainable rank bias $\boldsymbol{c}$. -/
  compBias : Fin dRank → ℝ

/-- Unmodulated FMMNN layer map $\boldsymbol{A}\sin(\boldsymbol{W}\boldsymbol{\eta} +
\boldsymbol{b}) + \boldsymbol{c}$. -/
noncomputable def FmmnnLayer.eval (layer : FmmnnLayer dIn nWidth dRank) (η : Fin dIn → ℝ) :
    Fin dRank → ℝ :=
  layer.compWeight.mulVec (fun r ↦ Real.sin ((layer.randWeight.mulVec η) r + layer.randBias r)) +
    layer.compBias
/-- Shift-modulated FMMNN layer map `layer.eval η + φ`. -/
noncomputable def FmmnnLayer.evalModulated (layer : FmmnnLayer dIn nWidth dRank)
    (φ : Fin dRank → ℝ) (η : Fin dIn → ℝ) : Fin dRank → ℝ := layer.eval η + φ
@[simp, grind =] lemma FmmnnLayer.evalModulated_zero (layer : FmmnnLayer dIn nWidth dRank)
    (η : Fin dIn → ℝ) : layer.evalModulated 0 η = layer.eval η := add_zero _
/-- Trainable parameter count $d_{\mathrm{rank}} (n_{\mathrm{width}} + 1)$ of `FmmnnLayer`. -/
def FmmnnLayer.trainableParamCount (_ : FmmnnLayer dIn nWidth dRank) : ℕ := dRank * (nWidth + 1)
/-- Fixed random parameter count $n_{\mathrm{width}} (d_{\mathrm{in}} + 1)$ of `FmmnnLayer`. -/
def FmmnnLayer.fixedParamCount (_ : FmmnnLayer dIn nWidth dRank) : ℕ := nWidth * (dIn + 1)
/-- Total parameter count of an `FmmnnLayer`. -/
def FmmnnLayer.totalParamCount (layer : FmmnnLayer dIn nWidth dRank) : ℕ :=
  layer.trainableParamCount + layer.fixedParamCount
private lemma contDiff_fmmnnLayer_eval (layer : FmmnnLayer dIn nWidth dRank) {n : ℕ∞ω} :
    ContDiff ℝ n layer.eval :=
  ((contDiff_mulVec layer.compWeight).comp (contDiff_pi.mpr fun r ↦ Real.contDiff_sin.comp
    (((contDiff_apply ℝ _ r).comp (contDiff_mulVec layer.randWeight)).add contDiff_const))).add
    contDiff_const

/-- Multi-layer FMMNN architecture of depth $L = m + 1$. -/
structure FmmnnArch (dIn dOut m : ℕ) (widths ranks : Fin m → ℕ) (outWidth : ℕ) where
  /-- Internal FMMNN layers $\sigma_1, \dots, \sigma_m$. -/
  internal : ∀ i : Fin m, FmmnnLayer (layerDims dIn ranks i.castSucc) (widths i) (ranks i)
  /-- Final output FMMNN layer $\sigma_{m+1}$. -/
  final : FmmnnLayer (layerDims dIn ranks (Fin.last m)) outWidth dOut

/-- Trainable parameter count $\sum_{i=1}^L d_i (n_i + 1)$ of an `FmmnnArch`. -/
def FmmnnArch.trainableParamCount (arch : FmmnnArch dIn dOut m widths ranks outWidth) : ℕ :=
  (∑ i : Fin m, (arch.internal i).trainableParamCount) + arch.final.trainableParamCount
/-- Fixed random parameter count $\sum_{i=1}^L n_i (d_{i-1} + 1)$ of an `FmmnnArch`. -/
def FmmnnArch.fixedParamCount (arch : FmmnnArch dIn dOut m widths ranks outWidth) : ℕ :=
  (∑ i : Fin m, (arch.internal i).fixedParamCount) + arch.final.fixedParamCount
private noncomputable def fmmnnInternalStates (arch : FmmnnArch dIn dOut m widths ranks outWidth)
    (φ : ∀ i : Fin m, Fin (ranks i) → ℝ) (ξ : Fin dIn → ℝ) :
    ∀ s : Fin (m + 1), Fin (layerDims dIn ranks s) → ℝ :=
  Fin.induction ξ fun i η ↦ (arch.internal i).evalModulated (φ i) η
/-- Unmodulated FMMNN evaluation $f_\theta(\boldsymbol{\xi}) \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
noncomputable def fmmnnEval (arch : FmmnnArch dIn dOut m widths ranks outWidth)
    (ξ : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (arch.final.eval (fmmnnInternalStates arch 0 ξ.ofLp (Fin.last m)))

/-- Shift-modulated FMMNN modulating internal layers $1, \dots, L - 1$ while keeping layer $L$
unmodulated. -/
structure ModulatedFmmnnArch (dIn dOut dZ m : ℕ) (widths ranks : Fin m → ℕ) (outWidth : ℕ) where
  /-- Shared FMMNN backbone of depth $L = m + 1$. -/
  base : FmmnnArch dIn dOut m widths ranks outWidth
  /-- Linear hypernetwork matrices $\boldsymbol{H}_i \in \mathbb{R}^{d_i \times d_z}$. -/
  modWeight : ∀ i : Fin m, Matrix (Fin (ranks i)) (Fin dZ) ℝ

/-- Hypernetwork parameter count $\sum_{i=1}^{L-1} d_i d_z$. -/
def ModulatedFmmnnArch.hyperParamCount
    (_ : ModulatedFmmnnArch dIn dOut dZ m widths ranks outWidth) : ℕ := ∑ i : Fin m, ranks i * dZ

section ModulatedFmmnnProps
variable (arch : ModulatedFmmnnArch dIn dOut dZ m widths ranks outWidth)
/-- Linear rank-shift modulation $\boldsymbol{\phi}_i(\boldsymbol{z}) = \boldsymbol{H}_i
\boldsymbol{z}$ on internal layer $i$. -/
def ModulatedFmmnnArch.shiftAt (z : EuclideanSpace ℝ (Fin dZ)) (i : Fin m) : Fin (ranks i) → ℝ :=
  (arch.modWeight i).mulVec z.ofLp
/-- Trainable parameter count ($\sum (A_i, c_i)$ plus hypernetwork) of `ModulatedFmmnnArch`. -/
def ModulatedFmmnnArch.trainableParamCount : ℕ :=
  arch.base.trainableParamCount + arch.hyperParamCount
/-- Total parameter count (trainable parameters plus fixed random $(W_i, b_i)$ weights). -/
def ModulatedFmmnnArch.totalParamCount : ℕ := arch.trainableParamCount + arch.base.fixedParamCount
/-- Trainable parameter count never exceeds total parameter count. -/
theorem ModulatedFmmnnArch.trainableParamCount_le_totalParamCount :
    arch.trainableParamCount ≤ arch.totalParamCount := Nat.le_add_right _ _
/-- Strict inequality `trainableParamCount < totalParamCount` iff some layer has positive width. -/
theorem ModulatedFmmnnArch.trainableParamCount_lt_totalParamCount_iff :
    arch.trainableParamCount < arch.totalParamCount ↔
      (∃ i : Fin m, 0 < widths i) ∨ 0 < outWidth := by
  simp only [totalParamCount, FmmnnArch.fixedParamCount, FmmnnLayer.fixedParamCount,
    Nat.lt_add_right_iff_pos, Nat.add_pos_iff_pos_or_pos, Finset.sum_pos_iff, Finset.mem_univ,
    true_and]
  exact ⟨by rintro (⟨i, hi⟩ | h); exacts [Or.inl ⟨i, Nat.pos_of_mul_pos_right hi⟩,
      Or.inr (Nat.pos_of_mul_pos_right h)],
    by rintro (⟨i, hi⟩ | h); exacts [Or.inl ⟨i, Nat.mul_pos hi (Nat.succ_pos _)⟩,
      Or.inr (Nat.mul_pos h (Nat.succ_pos _))]⟩
/-- Conditional FMMNN decoder evaluation $\mathcal{F}(\boldsymbol{\xi}, \boldsymbol{z})$. -/
noncomputable def modulatedFmmnnEval (ξ : EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dZ)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (arch.base.final.eval
    (fmmnnInternalStates arch.base (arch.shiftAt z) ξ.ofLp (Fin.last m)))
/-- At $\boldsymbol{z} = \boldsymbol{0}$, `modulatedFmmnnEval` reduces to `fmmnnEval arch.base`. -/
@[simp, grind =] theorem modulatedFmmnnEval_zero_latent (ξ : EuclideanSpace ℝ (Fin dIn)) :
    modulatedFmmnnEval arch ξ 0 = fmmnnEval arch.base ξ := by
  have hshift : arch.shiftAt 0 = 0 := by ext i j; simp [ModulatedFmmnnArch.shiftAt]
  simp only [modulatedFmmnnEval, fmmnnEval, hshift]
/-- Joint $C^\infty$ smoothness of `modulatedFmmnnEval arch` in $(\boldsymbol{\xi},
\boldsymbol{z})$. -/
theorem contDiff_modulatedFmmnnEval :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
      modulatedFmmnnEval arch p.1 p.2) := by
  have hstates : ∀ s : Fin (m + 1),
      ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
        fmmnnInternalStates arch.base (arch.shiftAt p.2) p.1.ofLp s) := by
    refine Fin.induction (contDiff_ofLp.comp contDiff_fst) fun i ih ↦ ?_
    have hφ := (contDiff_mulVec (n := ∞) (arch.modWeight i)).comp
      (contDiff_ofLp.comp (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin dIn))))
    exact ((contDiff_fmmnnLayer_eval (arch.base.internal i)).comp ih).add hφ
  exact contDiff_toLp.comp ((contDiff_fmmnnLayer_eval arch.base.final).comp (hstates (Fin.last m)))
/-- Joint continuity of `modulatedFmmnnEval arch` in $(\boldsymbol{\xi}, \boldsymbol{z})$. -/
theorem continuous_modulatedFmmnnEval :
    Continuous (fun p : EuclideanSpace ℝ (Fin dIn) × EuclideanSpace ℝ (Fin dZ) ↦
      modulatedFmmnnEval arch p.1 p.2) := (contDiff_modulatedFmmnnEval arch).continuous
end ModulatedFmmnnProps

/-- Zero hypernetwork matrices reduce `modulatedFmmnnEval` identically to `fmmnnEval`. -/
@[simp, grind =] theorem modulatedFmmnnEval_zero_hyper
    (base : FmmnnArch dIn dOut m widths ranks outWidth) (ξ : EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dZ)) : modulatedFmmnnEval ⟨base, 0⟩ ξ z = fmmnnEval base ξ := by
  have hshift : (ModulatedFmmnnArch.mk base 0).shiftAt z = 0 := by
    ext i j; simp [ModulatedFmmnnArch.shiftAt]
  simp only [modulatedFmmnnEval, fmmnnEval, hshift]

/-- Concrete 2-layer `ModulatedFmmnnArch` with strict parameter gap and joint sensitivity. -/
theorem exists_nontrivial_modulatedFmmnnArch :
    ∃ arch : ModulatedFmmnnArch 1 1 1 1 (fun _ ↦ 2) (fun _ ↦ 1) 2,
      arch.trainableParamCount < arch.totalParamCount ∧
      (∃ ξ z₁ z₂, modulatedFmmnnEval arch ξ z₁ ≠ modulatedFmmnnEval arch ξ z₂) ∧
      (∃ ξ₁ ξ₂ z, modulatedFmmnnEval arch ξ₁ z ≠ modulatedFmmnnEval arch ξ₂ z) := by
  let lyr : FmmnnLayer 1 2 1 :=
    { randWeight := Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0, randBias := 0
      compWeight := Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0, compBias := 0 }
  let arch : ModulatedFmmnnArch 1 1 1 1 (fun _ ↦ 2) (fun _ ↦ 1) 2 :=
    { base := { internal := (Fin.cases lyr fun j ↦ j.elim0), final := lyr }
      modWeight := fun _ ↦ Matrix.of fun _ _ ↦ 1 }
  have heval : ∀ ξ z : EuclideanSpace ℝ (Fin 1),
      (modulatedFmmnnEval arch ξ z).ofLp 0 = Real.sin (Real.sin (ξ.ofLp 0) + z.ofLp 0) := by
    intro ξ z
    have hstep : (modulatedFmmnnEval arch ξ z).ofLp 0 =
        lyr.eval (lyr.evalModulated (arch.shiftAt z 0) ξ.ofLp) 0 := rfl
    have hsh : (arch.shiftAt z 0 : Fin 1 → ℝ) = fun _ ↦ z.ofLp 0 := by
      ext i; rw [Subsingleton.elim i 0]
      simp [ModulatedFmmnnArch.shiftAt, Matrix.mulVec, dotProduct, arch]
    rw [hstep, hsh]
    simp [FmmnnLayer.eval, FmmnnLayer.evalModulated, Matrix.mulVec, dotProduct, lyr]
  refine ⟨arch, arch.trainableParamCount_lt_totalParamCount_iff.mpr (Or.inr (by decide)), ?_, ?_⟩
  · refine ⟨0, 0, WithLp.toLp 2 fun _ ↦ Real.pi / 2, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [heval, heval] at h0; simp at h0
  · refine ⟨0, WithLp.toLp 2 fun _ ↦ 1, 0, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [heval, heval] at h0; simp at h0
    have hs1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith [Real.sin_pos_of_pos_of_lt_pi hs1
      (lt_of_le_of_lt (Real.sin_le_one 1) (by linarith [Real.two_le_pi]))]
end FmmnnDecoders

/-! ### Fourier Spatial Encoding, Channel Normalization, MSE Loss, and Evaluation Metrics -/

section EncodingNormalizationMetrics
variable {d d_ξ m_F N_tr N_test N_t N_ξ d_x : ℕ}

/-- Spatial Fourier embedding $\boldsymbol{\xi} \mapsto [\boldsymbol{\xi}, \cos(P\boldsymbol{\xi}),
\sin(P\boldsymbol{\xi})]$. -/
noncomputable def fourierSpatialEncode (P : Matrix (Fin m_F) (Fin d_ξ) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) : EuclideanSpace ℝ (Fin (d_ξ + (m_F + m_F))) :=
  WithLp.toLp 2 (Fin.append ξ.ofLp
    (Fin.append (fun r ↦ Real.cos ((P.mulVec ξ.ofLp) r)) (fun r ↦ Real.sin ((P.mulVec ξ.ofLp) r))))
@[simp, grind =] lemma fourierSpatialEncode_apply_coord (P : Matrix (Fin m_F) (Fin d_ξ) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) (i : Fin d_ξ) :
    (fourierSpatialEncode P ξ).ofLp (Fin.castAdd (m_F + m_F) i) = ξ.ofLp i := by
  simp [fourierSpatialEncode]
/-- Smoothness ($C^\infty$) of `fourierSpatialEncode P` on $\mathbb{R}^{d_\xi}$. -/
theorem contDiff_fourierSpatialEncode (P : Matrix (Fin m_F) (Fin d_ξ) ℝ) :
    ContDiff ℝ ∞ (fourierSpatialEncode P) := by
  have hp := (contDiff_mulVec (n := ∞) P).comp contDiff_ofLp
  have hcos := contDiff_pi.mpr fun r : Fin m_F ↦ Real.contDiff_cos.comp
    ((contDiff_apply ℝ _ r).comp hp)
  have hsin := contDiff_pi.mpr fun r : Fin m_F ↦ Real.contDiff_sin.comp
    ((contDiff_apply ℝ _ r).comp hp)
  exact contDiff_toLp.comp (contDiff_finAppend_uncurry.comp
    (contDiff_ofLp.prodMk (contDiff_finAppend_uncurry.comp (hcos.prodMk hsin))))
/-- Injectivity of `fourierSpatialEncode P` for every frequency matrix $P$. -/
theorem fourierSpatialEncode_injective (P : Matrix (Fin m_F) (Fin d_ξ) ℝ) :
    Injective (fourierSpatialEncode P) := fun _ _ h ↦ by
  ext i; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (d_ξ + (m_F + m_F))) ↦
    v.ofLp (Fin.castAdd (m_F + m_F) i)) h
/-- Exact Pythagorean identity for `fourierSpatialEncode` squared norm. -/
theorem norm_sq_fourierSpatialEncode (P : Matrix (Fin m_F) (Fin d_ξ) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) : ‖fourierSpatialEncode P ξ‖ ^ 2 = ‖ξ‖ ^ 2 + (m_F : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, Fin.sum_univ_add]
  have hcoord : (∑ i : Fin d_ξ, ‖(fourierSpatialEncode P ξ).ofLp (Fin.castAdd (m_F + m_F) i)‖ ^ 2) =
      ∑ i : Fin d_ξ, ‖ξ.ofLp i‖ ^ 2 := by simp
  have htrig :
      (∑ r : Fin m_F, ‖(fourierSpatialEncode P ξ).ofLp (Fin.natAdd d_ξ (Fin.castAdd m_F r))‖ ^ 2) +
      (∑ r : Fin m_F, ‖(fourierSpatialEncode P ξ).ofLp (Fin.natAdd d_ξ (Fin.natAdd m_F r))‖ ^ 2) =
        (m_F : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (by simp : ∑ _ : Fin m_F, (1 : ℝ) = (m_F : ℝ))
    simp only [fourierSpatialEncode, WithLp.ofLp_toLp, Fin.append_right, Fin.append_left,
      Real.norm_eq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq _
  linarith
/-- Channel-wise affine normalization mapping $[l_i, h_i]$ onto $[-1, 1]$. -/
noncomputable def channelNormalize (lo hi u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ 2 * (u i - lo i) / (hi i - lo i) - 1
@[simp, grind =] lemma channelNormalize_apply (lo hi u : Fin d → ℝ) (i : Fin d) :
    channelNormalize lo hi u i = 2 * (u i - lo i) / (hi i - lo i) - 1 := by rfl
/-- Inverse channel-wise affine denormalization mapping $[-1, 1]$ onto $[l_i, h_i]$. -/
noncomputable def channelDenormalize (lo hi v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ lo i + (v i + 1) / 2 * (hi i - lo i)
@[simp, grind =] lemma channelDenormalize_apply (lo hi v : Fin d → ℝ) (i : Fin d) :
    channelDenormalize lo hi v i = lo i + (v i + 1) / 2 * (hi i - lo i) := by rfl
/-- Denormalizing after normalizing is the identity whenever $l_i < h_i$ for all $i$. -/
theorem channelDenormalize_channelNormalize {lo hi : Fin d → ℝ} (hbounds : ∀ i, lo i < hi i)
    (u : Fin d → ℝ) : channelDenormalize lo hi (channelNormalize lo hi u) = u := by
  ext i; have hne : hi i - lo i ≠ 0 := sub_ne_zero.mpr (hbounds i).ne'
  simp only [channelDenormalize_apply, channelNormalize_apply]; field_simp; ring
/-- Normalizing after denormalizing is the identity whenever $l_i < h_i$ for all $i$. -/
theorem channelNormalize_channelDenormalize {lo hi : Fin d → ℝ} (hbounds : ∀ i, lo i < hi i)
    (v : Fin d → ℝ) : channelNormalize lo hi (channelDenormalize lo hi v) = v := by
  ext i; have hne : hi i - lo i ≠ 0 := sub_ne_zero.mpr (hbounds i).ne'
  simp only [channelNormalize_apply, channelDenormalize_apply]; field_simp; ring
/-- For $l_i < h_i$, $u_i \in [l_i, h_i]$ holds iff `channelNormalize lo hi u i ∈ [-1, 1]`. -/
theorem mem_Icc_channelNormalize_iff {lo hi : Fin d → ℝ} {i : Fin d} (hbound : lo i < hi i)
    (u : Fin d → ℝ) : u i ∈ Icc (lo i) (hi i) ↔ channelNormalize lo hi u i ∈ Icc (-1 : ℝ) 1 := by
  have hpos : 0 < hi i - lo i := sub_pos.mpr hbound
  simp only [mem_Icc, channelNormalize_apply]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have := div_nonneg (by linarith : 0 ≤ 2 * (u i - lo i)) hpos.le; linarith
  · have := (div_le_iff₀ hpos).mpr (by linarith : 2 * (u i - lo i) ≤ 2 * (hi i - lo i)); linarith
  · have h0 : 0 ≤ 2 * (u i - lo i) := by
      simpa using (le_div_iff₀ hpos).mp (by linarith : (0 : ℝ) ≤ 2 * (u i - lo i) / (hi i - lo i))
    have h2 : 2 * (u i - lo i) ≤ 2 * (hi i - lo i) := (div_le_iff₀ hpos).mp (by linarith)
    exact ⟨by linarith, by linarith⟩
private lemma sum2_norm_sq_eq_zero_iff {m n q : ℕ} (f : Fin m → Fin n → EuclideanSpace ℝ (Fin q)) :
    (∑ j : Fin m, ∑ t : Fin n, ‖f j t‖ ^ 2 = 0) ↔ ∀ j t, f j t = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j t ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h j (Finset.mem_univ j)) t (Finset.mem_univ t))),
    fun h j _ ↦ Finset.sum_eq_zero fun t _ ↦ by rw [h j t, norm_zero, zero_pow two_ne_zero]⟩
section MseLoss
variable (truth pred : Fin N_tr → Fin N_t → Fin N_ξ → EuclideanSpace ℝ (Fin d_x))
/-- Empirical training MSE loss over $N_{\mathrm{tr}} \times N_t \times N_\xi$ samples. -/
noncomputable def empiricalMseLoss : ℝ :=
  ((N_tr : ℝ) * (N_t : ℝ) * (N_ξ : ℝ))⁻¹ * ∑ j, ∑ t, ∑ q, ‖truth j t q - pred j t q‖ ^ 2
/-- Nonnegativity of `empiricalMseLoss`. -/
theorem empiricalMseLoss_nonneg : 0 ≤ empiricalMseLoss truth pred :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
end MseLoss
/-- For $N_{\mathrm{tr}}, N_t, N_\xi > 0$, `empiricalMseLoss = 0` iff predictions match truth. -/
theorem empiricalMseLoss_eq_zero_iff (hTr : 0 < N_tr) (hT : 0 < N_t) (hXi : 0 < N_ξ)
    (truth pred : Fin N_tr → Fin N_t → Fin N_ξ → EuclideanSpace ℝ (Fin d_x)) :
    empiricalMseLoss truth pred = 0 ↔ ∀ j t q, pred j t q = truth j t q := by
  have hdenom : 0 < (N_tr : ℝ) * (N_t : ℝ) * (N_ξ : ℝ) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hTr) (Nat.cast_pos.mpr hT)) (Nat.cast_pos.mpr hXi)
  rw [empiricalMseLoss, mul_eq_zero, or_iff_right (inv_ne_zero hdenom.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j t q ↦ (sub_eq_zero.mp ((sum2_norm_sq_eq_zero_iff _).mp
    (h j (Finset.mem_univ j)) t q)).symm, fun h j _ ↦ (sum2_norm_sq_eq_zero_iff _).mpr fun t q ↦
      sub_eq_zero.mpr (h j t q).symm⟩
section TestMetrics
variable (truth pred : Fin N_test → Fin N_t → EuclideanSpace ℝ (Fin N_ξ))
/-- Mean relative $\ell_2$ reconstruction error across test trajectories and snapshots. -/
noncomputable def meanRelativeL2Error : ℝ :=
  ((N_test : ℝ) * (N_t : ℝ))⁻¹ * ∑ j, ∑ t, ‖truth j t - pred j t‖ / ‖truth j t‖
/-- Nonnegativity of `meanRelativeL2Error`. -/
theorem meanRelativeL2Error_nonneg : 0 ≤ meanRelativeL2Error truth pred :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
/-- Positive-scalar invariance of `meanRelativeL2Error` for $c > 0$. -/
theorem meanRelativeL2Error_smul_pos {c : ℝ} (hc : 0 < c) :
    meanRelativeL2Error (fun j t ↦ c • truth j t) (fun j t ↦ c • pred j t) =
      meanRelativeL2Error truth pred := by
  unfold meanRelativeL2Error; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']
/-- Frobenius norm $\sqrt{\sum_{j,t} \|\boldsymbol{x}_{j,t}\|_2^2}$ of a spatiotemporal field. -/
noncomputable def spatiotemporalFrobeniusNorm
    (field : Fin N_test → Fin N_t → EuclideanSpace ℝ (Fin N_ξ)) : ℝ :=
  Real.sqrt (∑ j : Fin N_test, ∑ t : Fin N_t, ‖field j t‖ ^ 2)
/-- Overall relative Frobenius reconstruction error. -/
noncomputable def relativeFrobeniusError : ℝ :=
  spatiotemporalFrobeniusNorm (fun j t ↦ truth j t - pred j t) / spatiotemporalFrobeniusNorm truth
/-- Nonnegativity of `relativeFrobeniusError`. -/
theorem relativeFrobeniusError_nonneg : 0 ≤ relativeFrobeniusError truth pred :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Positive-scalar invariance of `relativeFrobeniusError` for $c > 0$. -/
theorem relativeFrobeniusError_smul_pos {c : ℝ} (hc : 0 < c) :
    relativeFrobeniusError (fun j t ↦ c • truth j t) (fun j t ↦ c • pred j t) =
      relativeFrobeniusError truth pred := by
  have hscale : ∀ f : Fin N_test → Fin N_t → EuclideanSpace ℝ (Fin N_ξ),
      spatiotemporalFrobeniusNorm (fun j t ↦ c • f j t) = c * spatiotemporalFrobeniusNorm f := by
    intro f; unfold spatiotemporalFrobeniusNorm
    have hsum : (∑ j : Fin N_test, ∑ t : Fin N_t, ‖c • f j t‖ ^ 2) =
        c ^ 2 * ∑ j : Fin N_test, ∑ t : Fin N_t, ‖f j t‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hsub : (fun j t ↦ c • truth j t - c • pred j t) =
      fun j t ↦ c • (truth j t - pred j t) := by ext j t q; simp [smul_sub]
  unfold relativeFrobeniusError; rw [hsub, hscale, hscale, mul_div_mul_left _ _ hc.ne']
end TestMetrics
/-- Guarded zero-error characterization for `meanRelativeL2Error` under nonzero snapshots. -/
theorem meanRelativeL2Error_eq_zero_iff (hTest : 0 < N_test) (hT : 0 < N_t)
    {truth pred : Fin N_test → Fin N_t → EuclideanSpace ℝ (Fin N_ξ)}
    (htruth : ∀ j t, truth j t ≠ 0) :
    meanRelativeL2Error truth pred = 0 ↔ ∀ j t, pred j t = truth j t := by
  have hdenom := mul_pos (Nat.cast_pos (α := ℝ).mpr hTest) (Nat.cast_pos (α := ℝ).mpr hT)
  rw [meanRelativeL2Error, mul_eq_zero, or_iff_right (inv_ne_zero hdenom.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)]
  refine ⟨fun h j t ↦ ?_, fun h j _ ↦ Finset.sum_eq_zero fun t _ ↦ by
    rw [h j t, sub_self, norm_zero, zero_div]⟩
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    div_nonneg (norm_nonneg _) (norm_nonneg _)).mp (h j (Finset.mem_univ j)) t (Finset.mem_univ t)
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    ((div_eq_zero_iff.mp ht).resolve_right (norm_ne_zero_iff.mpr (htruth j t))))).symm
/-- Guarded zero-error characterization for `relativeFrobeniusError` under nonzero ground truth. -/
theorem relativeFrobeniusError_eq_zero_iff
    {truth pred : Fin N_test → Fin N_t → EuclideanSpace ℝ (Fin N_ξ)}
    (htruth : ∃ j t, truth j t ≠ 0) :
    relativeFrobeniusError truth pred = 0 ↔ ∀ j t, pred j t = truth j t := by
  have hnonneg : 0 ≤ ∑ j : Fin N_test, ∑ t : Fin N_t, ‖truth j t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdenom_ne : spatiotemporalFrobeniusNorm truth ≠ 0 := fun h0 ↦ by
    rcases htruth with ⟨j₀, t₀, hne₀⟩
    exact hne₀ ((sum2_norm_sq_eq_zero_iff truth).mp ((Real.sqrt_eq_zero hnonneg).mp h0) j₀ t₀)
  rw [relativeFrobeniusError, div_eq_zero_iff, or_iff_left hdenom_ne, spatiotemporalFrobeniusNorm,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    sum2_norm_sq_eq_zero_iff]
  exact ⟨fun h j t ↦ (sub_eq_zero.mp (h j t)).symm, fun h j t ↦ sub_eq_zero.mpr (h j t).symm⟩
end EncodingNormalizationMetrics

end Papers.arxiv_2602_04201

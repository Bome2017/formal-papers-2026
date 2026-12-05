module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Troxell, Yulia Alexandr, Sofia Hunt,
   Stephanie Lei, Guido Montúfar, "Stress-Testing Neural Network Verifiers with Provably Robust
   Instances", arXiv:2605.17153 (v1), https://arxiv.org/abs/2605.17153v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17153.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# CNN Adversarial Robustness Constructors

Formalizes Section 2.2 and Appendices A.4–A.5 of `arXiv:2605.17153v1` under standard Lean axioms:
padded/strided 2D convolution (`ConvTensor`, `conv2dPre`, `conv2dBlock`, `convFilterL1Norm`),
depth-$D$ contractive chains (`applyChain`, `ConvStack`, `contractiveCnn_robust`,
`contractiveCnnUncentered_robust`), paired-bias CNNs (`pairedBiasLogits`, `pairedBiasConvLogits`,
`pairedBiasCnn_robust`, interval instability biases), and `cnnConstructors_nonvacuous_witness`.
Errata: None.
-/

public section
namespace Papers.arxiv_2605_17153
open scoped BigOperators
open Matrix

/-! ### 2D Strided/Padded Convolution and Contractive Blocks -/
section Conv2d
variable {C H W C_in H_in W_in K KH KW : ℕ}

/-- Feature tensor $\mathbb{R}^{C \times H \times W}$ with $\ell_\infty$ (`Pi.norm`) norm. -/
abbrev ConvTensor (C H W : ℕ) : Type := Fin C × Fin H × Fin W → ℝ

/-- Zero-padded spatial lookup at channel `c` and integer coordinates `(ih, iw)`. -/
def zeroPaddedLookup (Z : ConvTensor C H W) (c : Fin C) (ih iw : ℤ) : ℝ :=
  if h : 0 ≤ ih ∧ ih < H ∧ 0 ≤ iw ∧ iw < W then
    Z (c, ⟨ih.toNat, by omega⟩, ⟨iw.toNat, by omega⟩)
  else 0
lemma zeroPaddedLookup_def (Z : ConvTensor C H W) (c : Fin C) (ih iw : ℤ) :
    zeroPaddedLookup Z c ih iw = if h : 0 ≤ ih ∧ ih < H ∧ 0 ≤ iw ∧ iw < W then
      Z (c, ⟨ih.toNat, by omega⟩, ⟨iw.toNat, by omega⟩) else 0 := by rfl

private lemma zeroPaddedLookup_sub (Z₁ Z₂ : ConvTensor C H W) (c : Fin C) (ih iw : ℤ) :
    zeroPaddedLookup Z₁ c ih iw - zeroPaddedLookup Z₂ c ih iw =
      zeroPaddedLookup (Z₁ - Z₂) c ih iw := by
  rw [zeroPaddedLookup_def, zeroPaddedLookup_def, zeroPaddedLookup_def]; split_ifs with h <;> simp

private lemma abs_zeroPaddedLookup_le (Z : ConvTensor C H W) (c : Fin C) (ih iw : ℤ) :
    |zeroPaddedLookup Z c ih iw| ≤ ‖Z‖ := by
  rw [zeroPaddedLookup_def]; split_ifs with h
  · simpa [Real.norm_eq_abs] using
      norm_le_pi_norm Z (c, ⟨ih.toNat, by omega⟩, ⟨iw.toNat, by omega⟩)
  · simp

/-- 2D convolutional preactivation with padding, stride, output shape `(H_out, W_out)`. -/
def conv2dPre (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ)
    (Z : ConvTensor C_in H_in W_in) : ConvTensor K H_out W_out :=
  fun p ↦ b p.1 + ∑ c : Fin C_in, ∑ kh : Fin KH, ∑ kw : Fin KW, W p.1 c kh kw *
    zeroPaddedLookup Z c ((p.2.1 : ℤ) * strideH + kh - padH)
      ((p.2.2 : ℤ) * strideW + kw - padW)
@[simp] lemma conv2dPre_apply (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ) (Z : ConvTensor C_in H_in W_in)
    (k : Fin K) (oh : Fin H_out) (ow : Fin W_out) :
    conv2dPre padH padW strideH strideW H_out W_out W b Z (k, oh, ow) =
      b k + ∑ c : Fin C_in, ∑ kh : Fin KH, ∑ kw : Fin KW, W k c kh kw *
        zeroPaddedLookup Z c ((oh : ℤ) * strideH + kh - padH)
          ((ow : ℤ) * strideW + kw - padW) := by rfl

/-- Filter $\ell_1$ norm $\|\mathcal{W}_k\|_1 = \sum_{c,k_h,k_w} |\mathcal{W}_{k,c,k_h,k_w}|$. -/
def convFilterL1Norm (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (k : Fin K) : ℝ :=
  ∑ c : Fin C_in, ∑ kh : Fin KH, ∑ kw : Fin KW, |W k c kh kw|
lemma convFilterL1Norm_def (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (k : Fin K) :
    convFilterL1Norm W k = ∑ c : Fin C_in, ∑ kh : Fin KH, ∑ kw : Fin KW, |W k c kh kw| := by rfl
lemma convFilterL1Norm_nonneg (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (k : Fin K) :
    0 ≤ convFilterL1Norm W k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma abs_conv2dPre_sub_le (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ)
    (Z₁ Z₂ : ConvTensor C_in H_in W_in) (k : Fin K) (oh : Fin H_out) (ow : Fin W_out) :
    |conv2dPre padH padW strideH strideW H_out W_out W b Z₁ (k, oh, ow) -
      conv2dPre padH padW strideH strideW H_out W_out W b Z₂ (k, oh, ow)| ≤
      convFilterL1Norm W k * ‖Z₁ - Z₂‖ := by
  have hdiff : conv2dPre padH padW strideH strideW H_out W_out W b Z₁ (k, oh, ow) -
      conv2dPre padH padW strideH strideW H_out W_out W b Z₂ (k, oh, ow) =
      ∑ c : Fin C_in, ∑ kh : Fin KH, ∑ kw : Fin KW, W k c kh kw *
        zeroPaddedLookup (Z₁ - Z₂) c ((oh : ℤ) * strideH + kh - padH)
          ((ow : ℤ) * strideW + kw - padW) := by
    simp only [conv2dPre_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub,
      zeroPaddedLookup_sub]
  rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c : Fin C_in, |∑ kh : Fin KH, ∑ kw : Fin KW, W k c kh kw *
          zeroPaddedLookup (Z₁ - Z₂) c ((oh : ℤ) * strideH + kh - padH)
            ((ow : ℤ) * strideW + kw - padW)|
      ≤ ∑ c : Fin C_in, ∑ kh : Fin KH, ∑ kw : Fin KW, |W k c kh kw| * ‖Z₁ - Z₂‖ :=
        Finset.sum_le_sum fun c _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun kh _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun kw _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_zeroPaddedLookup_le _ _ _ _) (abs_nonneg _)
    _ = convFilterL1Norm W k * ‖Z₁ - Z₂‖ := by simp only [← Finset.sum_mul, convFilterL1Norm_def]

/-- Convolutional layer followed by a coordinatewise scalar activation `act`. -/
def conv2dBlock (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ) (act : ℝ → ℝ)
    (Z : ConvTensor C_in H_in W_in) : ConvTensor K H_out W_out :=
  fun idx ↦ act (conv2dPre padH padW strideH strideW H_out W_out W b Z idx)
@[simp] lemma conv2dBlock_apply (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ) (act : ℝ → ℝ)
    (Z : ConvTensor C_in H_in W_in) (idx : Fin K × Fin H_out × Fin W_out) :
    conv2dBlock padH padW strideH strideW H_out W_out W b act Z idx =
      act (conv2dPre padH padW strideH strideW H_out W_out W b Z idx) := by rfl

/-- `conv2dBlock` with `1`-Lipschitz activation and filter $\ell_1$ norms `≤ lam` is
`lam`-Lipschitz in $\ell_\infty$. -/
theorem lipschitz_conv2dBlock (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ) (act : ℝ → ℝ)
    (hact : LipschitzWith 1 act) {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ k, convFilterL1Norm W k ≤ lam) (Z₁ Z₂ : ConvTensor C_in H_in W_in) :
    ‖conv2dBlock padH padW strideH strideW H_out W_out W b act Z₁ -
      conv2dBlock padH padW strideH strideW H_out W_out W b act Z₂‖ ≤ lam * ‖Z₁ - Z₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hlam (norm_nonneg _))).mpr fun ⟨k, oh, ow⟩ ↦ ?_
  rw [Pi.sub_apply, conv2dBlock_apply, conv2dBlock_apply, Real.norm_eq_abs]
  set p₁ := conv2dPre padH padW strideH strideW H_out W_out W b Z₁ (k, oh, ow)
  set p₂ := conv2dPre padH padW strideH strideW H_out W_out W b Z₂ (k, oh, ow)
  have h1 : |act p₁ - act p₂| ≤ |p₁ - p₂| := by simpa [Real.dist_eq] using hact.dist_le_mul p₁ p₂
  exact h1.trans <| (abs_conv2dPre_sub_le padH padW strideH strideW H_out W_out W b Z₁ Z₂ k oh ow
    ).trans (mul_le_mul_of_nonneg_right (hW k) (norm_nonneg _))

/-- Specialization of `lipschitz_conv2dBlock` to `NeuralNetwork.relu`. -/
theorem lipschitz_conv2dReluBlock (padH padW strideH strideW H_out W_out : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : ∀ k, convFilterL1Norm W k ≤ lam) (Z₁ Z₂ : ConvTensor C_in H_in W_in) :
    ‖conv2dBlock padH padW strideH strideW H_out W_out W b NeuralNetwork.relu Z₁ -
      conv2dBlock padH padW strideH strideW H_out W_out W b NeuralNetwork.relu Z₂‖ ≤
      lam * ‖Z₁ - Z₂‖ :=
  lipschitz_conv2dBlock padH padW strideH strideW H_out W_out W b NeuralNetwork.relu
    NeuralNetwork.lipschitzWith_relu hlam hW Z₁ Z₂
end Conv2d

/-! ### Depth-$D$ Contractive Composition and Convolutional Stacks -/
section ContractiveChain
variable {C H W C_in H_in W_in K H_out W_out D C₀ H₀ W₀ C₁ H₁ W₁ C₂ H₂ W₂ : ℕ}

/-- Sequential composition $C_D \circ C_{D-1} \circ \cdots \circ C_1$ of `D` blocks on `Z`. -/
def applyChain {Z : Type*} : (D : ℕ) → (Fin D → Z → Z) → Z → Z
  | 0, _, z => z
  | D + 1, C, z => C (Fin.last D) (applyChain D (fun i ↦ C i.castSucc) z)
@[simp] lemma applyChain_zero {Z : Type*} (C : Fin 0 → Z → Z) (z : Z) :
    applyChain 0 C z = z := by rfl
@[simp] lemma applyChain_succ {Z : Type*} (D : ℕ) (C : Fin (D + 1) → Z → Z) (z : Z) :
    applyChain (D + 1) C z = C (Fin.last D) (applyChain D (fun i ↦ C i.castSucc) z) := by rfl

/-- Homogeneous depth-`D` contraction bound: `lam`-Lipschitz blocks compose to `lam ^ D`. -/
theorem lipschitz_applyChain {Z : Type*} [SeminormedAddCommGroup Z] (D : ℕ) (C : Fin D → Z → Z)
    {lam : ℝ} (hlam : 0 ≤ lam) (hC : ∀ ℓ u v, ‖C ℓ u - C ℓ v‖ ≤ lam * ‖u - v‖) (u v : Z) :
    ‖applyChain D C u - applyChain D C v‖ ≤ lam ^ D * ‖u - v‖ := by
  induction D with
  | zero => simp
  | succ D ih =>
    simp only [applyChain_succ]
    refine (hC (Fin.last D) _ _).trans <| (mul_le_mul_of_nonneg_left
      (ih (fun i ↦ C i.castSucc) fun ℓ x y ↦ hC ℓ.castSucc x y) hlam).trans_eq (by ring)

/-- Depth-`D` Lipschitz certificate for $\Phi = C_D \circ \cdots \circ C_1 \circ P$. -/
theorem lipschitz_applyChain_comp {X Z : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z] (D : ℕ) (P : X → Z) (C : Fin D → Z → Z) {Lfront lam : ℝ}
    (hP : ∀ x x', ‖P x - P x'‖ ≤ Lfront * ‖x - x'‖) (hlam : 0 ≤ lam)
    (hC : ∀ ℓ u v, ‖C ℓ u - C ℓ v‖ ≤ lam * ‖u - v‖) (x x' : X) :
    ‖applyChain D C (P x) - applyChain D C (P x')‖ ≤ Lfront * lam ^ D * ‖x - x'‖ :=
  (lipschitz_applyChain D C hlam hC (P x) (P x')).trans <|
    (mul_le_mul_of_nonneg_left (hP x x') (pow_nonneg hlam D)).trans_eq (by ring)

/-- 2D convolutional layer mapping `ConvTensor C_in H_in W_in` to `ConvTensor K H_out W_out`. -/
structure ConvBlock (C_in H_in W_in K H_out W_out : ℕ) where
  /-- Kernel height. -/
  KH : ℕ
  /-- Kernel width. -/
  KW : ℕ
  /-- Vertical zero-padding size. -/
  padH : ℕ
  /-- Horizontal zero-padding size. -/
  padW : ℕ
  /-- Vertical convolution stride. -/
  strideH : ℕ
  /-- Horizontal convolution stride. -/
  strideW : ℕ
  /-- Filter weight tensor indexed by output channel, input channel, and kernel coordinates. -/
  weight : Fin K → Fin C_in → Fin KH → Fin KW → ℝ
  /-- Per-channel bias vector. -/
  bias : Fin K → ℝ
  /-- Coordinatewise scalar activation function. -/
  act : ℝ → ℝ

/-- Evaluate a `ConvBlock` on an input feature tensor. -/
def ConvBlock.eval (blk : ConvBlock C_in H_in W_in K H_out W_out)
    (Z : ConvTensor C_in H_in W_in) : ConvTensor K H_out W_out :=
  conv2dBlock blk.padH blk.padW blk.strideH blk.strideW H_out W_out blk.weight blk.bias blk.act Z
@[simp] lemma ConvBlock.eval_apply (blk : ConvBlock C_in H_in W_in K H_out W_out)
    (Z : ConvTensor C_in H_in W_in) (idx : Fin K × Fin H_out × Fin W_out) :
    blk.eval Z idx = blk.act (conv2dPre blk.padH blk.padW blk.strideH blk.strideW H_out W_out
      blk.weight blk.bias Z idx) := by rfl

/-- Construct a `ConvBlock` with `NeuralNetwork.relu` activation. -/
abbrev reluConvBlock (KH KW padH padW strideH strideW : ℕ)
    (W : Fin K → Fin C_in → Fin KH → Fin KW → ℝ) (b : Fin K → ℝ) :
    ConvBlock C_in H_in W_in K H_out W_out :=
  ⟨KH, KW, padH, padW, strideH, strideW, W, b, NeuralNetwork.relu⟩

/-- Heterogeneous stack of `D` 2D convolutional blocks with compatible tensor shapes. -/
inductive ConvStack : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type where
  | nil {C H W : ℕ} : ConvStack 0 C H W C H W
  | snoc {D C₀ H₀ W₀ C₁ H₁ W₁ C₂ H₂ W₂ : ℕ} :
      ConvStack D C₀ H₀ W₀ C₁ H₁ W₁ → ConvBlock C₁ H₁ W₁ C₂ H₂ W₂ →
      ConvStack (D + 1) C₀ H₀ W₀ C₂ H₂ W₂

/-- Evaluate a `ConvStack` on an input tensor `Z`. -/
def ConvStack.eval : {D C₀ H₀ W₀ C₁ H₁ W₁ : ℕ} →
    ConvStack D C₀ H₀ W₀ C₁ H₁ W₁ → ConvTensor C₀ H₀ W₀ → ConvTensor C₁ H₁ W₁
  | _, _, _, _, _, _, _, .nil, Z => Z
  | _, _, _, _, _, _, _, .snoc stack blk, Z => blk.eval (stack.eval Z)
@[simp] lemma ConvStack.eval_nil (Z : ConvTensor C H W) :
    (ConvStack.nil (C := C) (H := H) (W := W)).eval Z = Z := by rfl
@[simp] lemma ConvStack.eval_snoc (stack : ConvStack D C₀ H₀ W₀ C₁ H₁ W₁)
    (blk : ConvBlock C₁ H₁ W₁ C₂ H₂ W₂) (Z : ConvTensor C₀ H₀ W₀) :
    (stack.snoc blk).eval Z = blk.eval (stack.eval Z) := by rfl

/-- Layerwise contraction condition: `1`-Lipschitz activation and filter $\ell_1$ norm `≤ lam`. -/
def ConvStack.IsContractive (lam : ℝ) :
    {D C₀ H₀ W₀ C₁ H₁ W₁ : ℕ} → ConvStack D C₀ H₀ W₀ C₁ H₁ W₁ → Prop
  | _, _, _, _, _, _, _, .nil => True
  | _, _, _, _, _, _, _, .snoc stack blk =>
      stack.IsContractive lam ∧ LipschitzWith 1 blk.act ∧ ∀ k, convFilterL1Norm blk.weight k ≤ lam
@[simp] lemma convStack_isContractive_nil (lam : ℝ) :
    (ConvStack.nil (C := C) (H := H) (W := W)).IsContractive lam := trivial
@[simp] lemma convStack_isContractive_snoc (lam : ℝ) (stack : ConvStack D C₀ H₀ W₀ C₁ H₁ W₁)
    (blk : ConvBlock C₁ H₁ W₁ C₂ H₂ W₂) :
    (stack.snoc blk).IsContractive lam ↔ stack.IsContractive lam ∧ LipschitzWith 1 blk.act ∧
      ∀ k, convFilterL1Norm blk.weight k ≤ lam := by rfl

/-- Heterogeneous depth-`D` contraction bound for a concrete `ConvStack`. -/
theorem lipschitz_convStack (stack : ConvStack D C₀ H₀ W₀ C₁ H₁ W₁) {lam : ℝ} (hlam : 0 ≤ lam)
    (hstack : stack.IsContractive lam) (Z₁ Z₂ : ConvTensor C₀ H₀ W₀) :
    ‖stack.eval Z₁ - stack.eval Z₂‖ ≤ lam ^ D * ‖Z₁ - Z₂‖ := by
  induction stack with
  | nil => simp
  | @snoc D C₀ H₀ W₀ C₁ H₁ W₁ C₂ H₂ W₂ stack blk ih =>
    rcases (convStack_isContractive_snoc lam stack blk).mp hstack with ⟨hs, hact, hW⟩
    rw [ConvStack.eval_snoc, ConvStack.eval_snoc]
    refine (lipschitz_conv2dBlock blk.padH blk.padW blk.strideH blk.strideW H₂ W₂
      blk.weight blk.bias blk.act hact hlam hW _ _).trans <|
      (mul_le_mul_of_nonneg_left (ih hs Z₁ Z₂) hlam).trans_eq (by ring)

/-- Depth-`D` $\ell_\infty$ Lipschitz bound for `stack.eval ∘ P`. -/
theorem lipschitz_convStack_comp {X : Type*} [SeminormedAddCommGroup X]
    (P : X → ConvTensor C₀ H₀ W₀) (stack : ConvStack D C₀ H₀ W₀ C₁ H₁ W₁) {Lfront lam : ℝ}
    (hP : ∀ x x', ‖P x - P x'‖ ≤ Lfront * ‖x - x'‖) (hlam : 0 ≤ lam)
    (hstack : stack.IsContractive lam) (x x' : X) :
    ‖stack.eval (P x) - stack.eval (P x')‖ ≤ Lfront * lam ^ D * ‖x - x'‖ :=
  (lipschitz_convStack stack hlam hstack (P x) (P x')).trans <|
    (mul_le_mul_of_nonneg_left (hP x x') (pow_nonneg hlam D)).trans_eq (by ring)
end ContractiveChain

/-! ### Contractive CNN Robustness Certificates -/
section ContractiveCnn
variable {D C₀ H₀ W₀ C₁ H₁ W₁ : ℕ}

private lemma dotProduct_drift_le {ι_in ι_out : Type*} [Fintype ι_in] [Fintype ι_out]
    (Phi : (ι_in → ℝ) → ι_out → ℝ) (x x₀ : ι_in → ℝ) (v : ι_out → ℝ) (D : ℕ)
    {Lfront lam ε : ℝ} (hL : 0 ≤ Lfront) (hlam : 0 ≤ lam)
    (hPhi : ∀ u w, ‖Phi u - Phi w‖ ≤ Lfront * lam ^ D * ‖u - w‖)
    (hx : x ∈ linftyClosedBall x₀ ε) :
    |dotProduct v (Phi x - Phi x₀)| ≤ l1Norm v * Lfront * lam ^ D * ε := by
  rw [mem_linftyClosedBall_iff] at hx
  have hcoeff : 0 ≤ l1Norm v * Lfront * lam ^ D :=
    mul_nonneg (mul_nonneg (l1Norm_nonneg v) hL) (pow_nonneg hlam D)
  calc |dotProduct v (Phi x - Phi x₀)|
      ≤ l1Norm v * ‖Phi x - Phi x₀‖ := abs_dotProduct_le_l1Norm_mul_linfty v _
    _ ≤ l1Norm v * (Lfront * lam ^ D * ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_left (hPhi x x₀) (l1Norm_nonneg v)
    _ ≤ l1Norm v * (Lfront * lam ^ D * ε) := by nlinarith [mul_le_mul_of_nonneg_left hx hcoeff]
    _ = l1Norm v * Lfront * lam ^ D * ε := by ring

/-- Centered contractive CNN logits: $f_y(x) = \Gamma + w_y^\top (\Phi(x) - \Phi(x_0))$ and
$f_k(x) = 0$ for $k \neq y$. -/
def contractiveCnnCentered {X C ι : Type*} [DecidableEq C] [Fintype ι] (Phi : X → ι → ℝ)
    (x₀ : X) (y : C) (Gamma : ℝ) (wy : ι → ℝ) (x : X) (k : C) : ℝ :=
  if k = y then Gamma + dotProduct wy (Phi x - Phi x₀) else 0
@[simp] lemma contractiveCnnCentered_self {X C ι : Type*} [DecidableEq C] [Fintype ι]
    (Phi : X → ι → ℝ) (x₀ : X) (y : C) (Gamma : ℝ) (wy : ι → ℝ) (x : X) :
    contractiveCnnCentered Phi x₀ y Gamma wy x y = Gamma + dotProduct wy (Phi x - Phi x₀) := by
  simp [contractiveCnnCentered]
@[simp] lemma contractiveCnnCentered_ne {X C ι : Type*} [DecidableEq C] [Fintype ι]
    (Phi : X → ι → ℝ) (x₀ : X) (y : C) (Gamma : ℝ) (wy : ι → ℝ) (x : X) {k : C} (hk : k ≠ y) :
    contractiveCnnCentered Phi x₀ y Gamma wy x k = 0 := by simp [contractiveCnnCentered, hk]

/-- Centered contractive CNN certificate from an explicit feature Lipschitz bound. -/
theorem contractiveCnn_robust_of_bound {C ι_in ι_out : Type*} [DecidableEq C] [Fintype ι_in]
    [Fintype ι_out] (Phi : (ι_in → ℝ) → ι_out → ℝ) (x₀ : ι_in → ℝ) (y : C) (Gamma : ℝ)
    (wy : ι_out → ℝ) (D : ℕ) {Lfront lam : ℝ} (ε : ℝ) (hL : 0 ≤ Lfront) (hlam : 0 ≤ lam)
    (hPhi : ∀ x x', ‖Phi x - Phi x'‖ ≤ Lfront * lam ^ D * ‖x - x'‖)
    (hGamma : l1Norm wy * Lfront * lam ^ D * ε < Gamma) :
    IsRobustWithMarginOn (contractiveCnnCentered Phi x₀ y Gamma wy) y
      (linftyClosedBall x₀ ε) (Gamma - l1Norm wy * Lfront * lam ^ D * ε) := by
  rw [isRobustWithMarginOn_iff]; refine ⟨sub_pos.mpr hGamma, fun x hx k hky ↦ ?_⟩
  have hlow := (abs_le.mp (dotProduct_drift_le Phi x x₀ wy D hL hlam hPhi hx)).1
  rw [contractiveCnnCentered_self, contractiveCnnCentered_ne _ _ _ _ _ _ hky]; linarith

/-- Contractive CNN certificate for $\Phi = C_D \circ \cdots \circ C_1 \circ P$. -/
theorem contractiveCnn_robust {C ι_in ι_out : Type*} [DecidableEq C] [Fintype ι_in]
    [Fintype ι_out] (D : ℕ) (P : (ι_in → ℝ) → ι_out → ℝ)
    (C_blk : Fin D → (ι_out → ℝ) → (ι_out → ℝ)) (x₀ : ι_in → ℝ) (y : C) (Gamma : ℝ)
    (wy : ι_out → ℝ) {Lfront lam : ℝ} (ε : ℝ) (hL : 0 ≤ Lfront)
    (hP : ∀ x x', ‖P x - P x'‖ ≤ Lfront * ‖x - x'‖) (hlam : 0 ≤ lam)
    (hC : ∀ ℓ u v, ‖C_blk ℓ u - C_blk ℓ v‖ ≤ lam * ‖u - v‖)
    (hGamma : l1Norm wy * Lfront * lam ^ D * ε < Gamma) :
    IsRobustWithMarginOn (contractiveCnnCentered (fun x ↦ applyChain D C_blk (P x)) x₀ y Gamma wy)
      y (linftyClosedBall x₀ ε) (Gamma - l1Norm wy * Lfront * lam ^ D * ε) :=
  contractiveCnn_robust_of_bound (fun x ↦ applyChain D C_blk (P x)) x₀ y Gamma wy D ε hL hlam
    (lipschitz_applyChain_comp D P C_blk hP hlam hC) hGamma

/-- Contractive CNN certificate specialized to a concrete `ConvStack`. -/
theorem contractiveConvStack_robust {C ι_in : Type*} [DecidableEq C] [Fintype ι_in]
    (P : (ι_in → ℝ) → ConvTensor C₀ H₀ W₀) (stack : ConvStack D C₀ H₀ W₀ C₁ H₁ W₁)
    (x₀ : ι_in → ℝ) (y : C) (Gamma : ℝ) (wy : ConvTensor C₁ H₁ W₁) {Lfront lam : ℝ} (ε : ℝ)
    (hL : 0 ≤ Lfront) (hP : ∀ x x', ‖P x - P x'‖ ≤ Lfront * ‖x - x'‖) (hlam : 0 ≤ lam)
    (hstack : stack.IsContractive lam) (hGamma : l1Norm wy * Lfront * lam ^ D * ε < Gamma) :
    IsRobustWithMarginOn (contractiveCnnCentered (fun x ↦ stack.eval (P x)) x₀ y Gamma wy) y
      (linftyClosedBall x₀ ε) (Gamma - l1Norm wy * Lfront * lam ^ D * ε) :=
  contractiveCnn_robust_of_bound (fun x ↦ stack.eval (P x)) x₀ y Gamma wy D ε hL hlam
    (lipschitz_convStack_comp P stack hP hlam hstack) hGamma

/-- Uncentered linear logit head $f_i(x) = b_i + w_i^\top \Phi(x)$. -/
def contractiveCnnUncentered {X C ι : Type*} [Fintype ι] (Phi : X → ι → ℝ) (b : C → ℝ)
    (w : C → ι → ℝ) (x : X) (k : C) : ℝ := b k + dotProduct (w k) (Phi x)
@[simp] lemma contractiveCnnUncentered_apply {X C ι : Type*} [Fintype ι] (Phi : X → ι → ℝ)
    (b : C → ℝ) (w : C → ι → ℝ) (x : X) (k : C) :
    contractiveCnnUncentered Phi b w x k = b k + dotProduct (w k) (Phi x) := by rfl

/-- Per-class margin lower bound for an uncentered linear head on
$\mathcal{B}_\varepsilon(x_0)$. -/
lemma perClassMargin_contractiveCnnUncentered_ge {C ι_in ι_out : Type*} [Fintype ι_in]
    [Fintype ι_out] (Phi : (ι_in → ℝ) → ι_out → ℝ) (b : C → ℝ) (w : C → ι_out → ℝ)
    (x₀ : ι_in → ℝ) (y k : C) (D : ℕ) {Lfront lam : ℝ} (ε : ℝ) (hL : 0 ≤ Lfront)
    (hlam : 0 ≤ lam) (hPhi : ∀ x x', ‖Phi x - Phi x'‖ ≤ Lfront * lam ^ D * ‖x - x'‖)
    {x : ι_in → ℝ} (hx : x ∈ linftyClosedBall x₀ ε) :
    perClassMargin (contractiveCnnUncentered Phi b w) y k x₀ -
        l1Norm (w y - w k) * Lfront * lam ^ D * ε ≤
      perClassMargin (contractiveCnnUncentered Phi b w) y k x := by
  have hlow := (abs_le.mp (dotProduct_drift_le Phi x x₀ (w y - w k) D hL hlam hPhi hx)).1
  have hdec : perClassMargin (contractiveCnnUncentered Phi b w) y k x =
      perClassMargin (contractiveCnnUncentered Phi b w) y k x₀ +
        dotProduct (w y - w k) (Phi x - Phi x₀) := by
    simp only [perClassMargin_apply, contractiveCnnUncentered_apply, sub_dotProduct,
      dotProduct_sub]; ring
  rw [hdec]; linarith

/-- Uncentered contractive CNN certificate from an explicit feature Lipschitz bound. -/
theorem contractiveCnnUncentered_robust_of_bound {C ι_in ι_out : Type*} [Fintype ι_in]
    [Fintype ι_out] (Phi : (ι_in → ℝ) → ι_out → ℝ) (b : C → ℝ) (w : C → ι_out → ℝ)
    (x₀ : ι_in → ℝ) (y : C) (D : ℕ) {Lfront lam : ℝ} (ε : ℝ) (hL : 0 ≤ Lfront)
    (hlam : 0 ≤ lam) (hPhi : ∀ x x', ‖Phi x - Phi x'‖ ≤ Lfront * lam ^ D * ‖x - x'‖)
    (hm : ∀ k ≠ y, l1Norm (w y - w k) * Lfront * lam ^ D * ε <
      perClassMargin (contractiveCnnUncentered Phi b w) y k x₀) :
    IsRobustOn (contractiveCnnUncentered Phi b w) y (linftyClosedBall x₀ ε) := by
  rw [isRobustOn_def]; intro x hx k hky
  linarith [perClassMargin_contractiveCnnUncentered_ge Phi b w x₀ y k D ε hL hlam hPhi hx,
    hm k hky]

/-- Uncentered contractive CNN certificate for $\Phi = C_D \circ \cdots \circ C_1 \circ P$. -/
theorem contractiveCnnUncentered_robust {C ι_in ι_out : Type*} [Fintype ι_in] [Fintype ι_out]
    (D : ℕ) (P : (ι_in → ℝ) → ι_out → ℝ) (C_blk : Fin D → (ι_out → ℝ) → (ι_out → ℝ))
    (b : C → ℝ) (w : C → ι_out → ℝ) (x₀ : ι_in → ℝ) (y : C) {Lfront lam : ℝ} (ε : ℝ)
    (hL : 0 ≤ Lfront) (hP : ∀ x x', ‖P x - P x'‖ ≤ Lfront * ‖x - x'‖) (hlam : 0 ≤ lam)
    (hC : ∀ ℓ u v, ‖C_blk ℓ u - C_blk ℓ v‖ ≤ lam * ‖u - v‖)
    (hm : ∀ k ≠ y, l1Norm (w y - w k) * Lfront * lam ^ D * ε <
      perClassMargin (contractiveCnnUncentered (fun x ↦ applyChain D C_blk (P x)) b w) y k x₀) :
    IsRobustOn (contractiveCnnUncentered (fun x ↦ applyChain D C_blk (P x)) b w) y
      (linftyClosedBall x₀ ε) :=
  contractiveCnnUncentered_robust_of_bound (fun x ↦ applyChain D C_blk (P x)) b w x₀ y D ε
    hL hlam (lipschitz_applyChain_comp D P C_blk hP hlam hC) hm

/-- Uncentered contractive CNN certificate specialized to a concrete `ConvStack`. -/
theorem contractiveConvStackUncentered_robust {C ι_in : Type*} [Fintype ι_in]
    (P : (ι_in → ℝ) → ConvTensor C₀ H₀ W₀) (stack : ConvStack D C₀ H₀ W₀ C₁ H₁ W₁)
    (b : C → ℝ) (w : C → ConvTensor C₁ H₁ W₁) (x₀ : ι_in → ℝ) (y : C) {Lfront lam : ℝ} (ε : ℝ)
    (hL : 0 ≤ Lfront) (hP : ∀ x x', ‖P x - P x'‖ ≤ Lfront * ‖x - x'‖) (hlam : 0 ≤ lam)
    (hstack : stack.IsContractive lam)
    (hm : ∀ k ≠ y, l1Norm (w y - w k) * Lfront * lam ^ D * ε <
      perClassMargin (contractiveCnnUncentered (fun x ↦ stack.eval (P x)) b w) y k x₀) :
    IsRobustOn (contractiveCnnUncentered (fun x ↦ stack.eval (P x)) b w) y
      (linftyClosedBall x₀ ε) :=
  contractiveCnnUncentered_robust_of_bound (fun x ↦ stack.eval (P x)) b w x₀ y D ε
    hL hlam (lipschitz_convStack_comp P stack hP hlam hstack) hm
end ContractiveCnn

/-! ### Paired-Bias CNN Constructor -/
section PairedBiasCnn
variable {C_in H_in W_in P KH KW : ℕ}

/-- `NeuralNetwork.relu` is monotone nondecreasing on `ℝ`. -/
lemma monotone_relu : Monotone NeuralNetwork.relu := fun _ _ hxy ↦ by
  rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]; exact max_le_max hxy le_rfl

/-- Paired shifted ReLU nonnegativity for `c ≤ b`: `0 ≤ relu (s + b) - relu (s + c)`. -/
lemma relu_sub_relu_nonneg_of_le {s b c : ℝ} (hcb : c ≤ b) :
    0 ≤ NeuralNetwork.relu (s + b) - NeuralNetwork.relu (s + c) :=
  sub_nonneg.mpr (monotone_relu (by linarith))

/-- Paired shifted ReLU nonnegativity for `c < b`: `0 ≤ relu (s + b) - relu (s + c)`. -/
lemma relu_sub_relu_nonneg_of_lt {s b c : ℝ} (hcb : c < b) :
    0 ≤ NeuralNetwork.relu (s + b) - NeuralNetwork.relu (s + c) :=
  relu_sub_relu_nonneg_of_le hcb.le

/-- Paired-bias CNN logits over a shared response map `s`. -/
noncomputable def pairedBiasLogits {X C : Type*} [DecidableEq C] (P H_sp W_sp : ℕ)
    (s : X → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ)
    (x : X) (k : C) : ℝ :=
  if k = y then
    Gamma + (1 / ((P : ℝ) * H_sp * W_sp)) * ∑ i : Fin P, ∑ h : Fin H_sp, ∑ w : Fin W_sp,
      (NeuralNetwork.relu (s x i h w + b i) - NeuralNetwork.relu (s x i h w + c i))
  else 0
@[simp] lemma pairedBiasLogits_self {X C : Type*} [DecidableEq C] (P H_sp W_sp : ℕ)
    (s : X → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ) (x : X) :
    pairedBiasLogits P H_sp W_sp s y Gamma b c x y =
      Gamma + (1 / ((P : ℝ) * H_sp * W_sp)) * ∑ i : Fin P, ∑ h : Fin H_sp, ∑ w : Fin W_sp,
        (NeuralNetwork.relu (s x i h w + b i) - NeuralNetwork.relu (s x i h w + c i)) := by
  simp [pairedBiasLogits]
@[simp] lemma pairedBiasLogits_ne {X C : Type*} [DecidableEq C] (P H_sp W_sp : ℕ)
    (s : X → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ)
    (x : X) {k : C} (hk : k ≠ y) : pairedBiasLogits P H_sp W_sp s y Gamma b c x k = 0 := by
  simp [pairedBiasLogits, hk]

/-- Shared convolutional response $s^{(i)} = \mathcal{W}_i \star \Psi(x)$. -/
def pairedBiasConvResponse {X : Type*} (padH padW strideH strideW H_sp W_sp : ℕ)
    (Psi : X → ConvTensor C_in H_in W_in) (W : Fin P → Fin C_in → Fin KH → Fin KW → ℝ)
    (x : X) (i : Fin P) (h : Fin H_sp) (w : Fin W_sp) : ℝ :=
  conv2dPre padH padW strideH strideW H_sp W_sp W 0 (Psi x) (i, h, w)
lemma pairedBiasConvResponse_apply {X : Type*} (padH padW strideH strideW H_sp W_sp : ℕ)
    (Psi : X → ConvTensor C_in H_in W_in) (W : Fin P → Fin C_in → Fin KH → Fin KW → ℝ)
    (x : X) (i : Fin P) (h : Fin H_sp) (w : Fin W_sp) :
    pairedBiasConvResponse padH padW strideH strideW H_sp W_sp Psi W x i h w =
      conv2dPre padH padW strideH strideW H_sp W_sp W 0 (Psi x) (i, h, w) := by rfl

/-- Paired-bias CNN logits instantiated with a 2D convolutional shared response layer. -/
noncomputable def pairedBiasConvLogits {X C : Type*} [DecidableEq C]
    (padH padW strideH strideW H_sp W_sp : ℕ) (Psi : X → ConvTensor C_in H_in W_in)
    (W : Fin P → Fin C_in → Fin KH → Fin KW → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ) :
    X → C → ℝ :=
  pairedBiasLogits P H_sp W_sp
    (pairedBiasConvResponse padH padW strideH strideW H_sp W_sp Psi W) y Gamma b c
@[simp] lemma pairedBiasConvLogits_apply {X C : Type*} [DecidableEq C]
    (padH padW strideH strideW H_sp W_sp : ℕ) (Psi : X → ConvTensor C_in H_in W_in)
    (W : Fin P → Fin C_in → Fin KH → Fin KW → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ)
    (x : X) (k : C) :
    pairedBiasConvLogits padH padW strideH strideW H_sp W_sp Psi W y Gamma b c x k =
      pairedBiasLogits P H_sp W_sp
        (pairedBiasConvResponse padH padW strideH strideW H_sp W_sp Psi W)
        y Gamma b c x k := by rfl

/-- Paired-bias CNN certificate: if `0 < Gamma` and `c i < b i`, `pairedBiasLogits` is globally
robust with margin at least `Gamma`. -/
theorem pairedBiasCnn_robust {X C : Type*} [DecidableEq C] (P H_sp W_sp : ℕ)
    (s : X → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ)
    (hGamma : 0 < Gamma) (hcb : ∀ i, c i < b i) :
    IsRobustWithMarginOn (pairedBiasLogits P H_sp W_sp s y Gamma b c) y Set.univ Gamma := by
  rw [isRobustWithMarginOn_iff]; refine ⟨hGamma, fun x _ k hky ↦ ?_⟩
  rw [pairedBiasLogits_self, pairedBiasLogits_ne _ _ _ _ _ _ _ _ _ hky, sub_zero]
  have hsum_nn : 0 ≤ ∑ i : Fin P, ∑ h : Fin H_sp, ∑ w : Fin W_sp,
      (NeuralNetwork.relu (s x i h w + b i) - NeuralNetwork.relu (s x i h w + c i)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun w _ ↦
      relu_sub_relu_nonneg_of_lt (hcb i)
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / ((P : ℝ) * H_sp * W_sp)) hsum_nn]

/-- Paired-bias CNN certificate restricted to any $\ell_\infty$ perturbation ball. -/
theorem pairedBiasCnn_robust_on_ball {C ι : Type*} [DecidableEq C] [Fintype ι]
    (P H_sp W_sp : ℕ) (s : (ι → ℝ) → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ)
    (b c : Fin P → ℝ) (x₀ : ι → ℝ) (ε : ℝ) (hGamma : 0 < Gamma) (hcb : ∀ i, c i < b i) :
    IsRobustWithMarginOn (pairedBiasLogits P H_sp W_sp s y Gamma b c) y
      (linftyClosedBall x₀ ε) Gamma := by
  have h := pairedBiasCnn_robust P H_sp W_sp s y Gamma b c hGamma hcb
  rw [isRobustWithMarginOn_iff] at h ⊢; exact ⟨h.1, fun x _ k hky ↦ h.2 x trivial k hky⟩

/-- Convolutional paired-bias CNN certificate on `Set.univ`. -/
theorem pairedBiasConv_robust {X C : Type*} [DecidableEq C]
    (padH padW strideH strideW H_sp W_sp : ℕ) (Psi : X → ConvTensor C_in H_in W_in)
    (W : Fin P → Fin C_in → Fin KH → Fin KW → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ)
    (hGamma : 0 < Gamma) (hcb : ∀ i, c i < b i) :
    IsRobustWithMarginOn
      (pairedBiasConvLogits padH padW strideH strideW H_sp W_sp Psi W y Gamma b c)
      y Set.univ Gamma :=
  pairedBiasCnn_robust P H_sp W_sp
    (pairedBiasConvResponse padH padW strideH strideW H_sp W_sp Psi W) y Gamma b c hGamma hcb

/-- Strict improvement over `Gamma` whenever `0 < P, H_sp, W_sp` and some upper ReLU fires. -/
theorem pairedBiasLogits_gt_of_active {X C : Type*} [DecidableEq C] (P H_sp W_sp : ℕ)
    (s : X → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ) (b c : Fin P → ℝ) (x : X)
    (hP : 0 < P) (hH : 0 < H_sp) (hW : 0 < W_sp) (hcb : ∀ i, c i < b i) (i₀ : Fin P)
    (h₀ : Fin H_sp) (w₀ : Fin W_sp) (hact : 0 < s x i₀ h₀ w₀ + b i₀) :
    Gamma < pairedBiasLogits P H_sp W_sp s y Gamma b c x y := by
  rw [pairedBiasLogits_self]
  have hterm : 0 < NeuralNetwork.relu (s x i₀ h₀ w₀ + b i₀) -
      NeuralNetwork.relu (s x i₀ h₀ w₀ + c i₀) := by
    rw [NeuralNetwork.relu_eq_self_of_nonneg hact.le]
    rcases le_total (s x i₀ h₀ w₀ + c i₀) 0 with hc | hc
    · rw [NeuralNetwork.relu_eq_zero_of_nonpos hc, sub_zero]; exact hact
    · rw [NeuralNetwork.relu_eq_self_of_nonneg hc]; linarith [hcb i₀]
  have hnn : ∀ i h w,
      0 ≤ NeuralNetwork.relu (s x i h w + b i) - NeuralNetwork.relu (s x i h w + c i) :=
    fun i _ _ ↦ relu_sub_relu_nonneg_of_lt (hcb i)
  have hsum : 0 < ∑ i : Fin P, ∑ h : Fin H_sp, ∑ w : Fin W_sp,
      (NeuralNetwork.relu (s x i h w + b i) - NeuralNetwork.relu (s x i h w + c i)) :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun w _ ↦ hnn i h w)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos'
        (fun h _ ↦ Finset.sum_nonneg fun w _ ↦ hnn i₀ h w) ⟨h₀, Finset.mem_univ h₀,
          Finset.sum_pos' (fun w _ ↦ hnn i₀ h₀ w) ⟨w₀, Finset.mem_univ w₀, hterm⟩⟩⟩
  linarith [mul_pos (by positivity : 0 < 1 / ((P : ℝ) * H_sp * W_sp)) hsum]

/-- Upper paired bias $b_i = -t_i + \Delta_i$ for channelwise center `t` and half-gap `Delta`. -/
def pairedBiasUpper (t Delta : Fin P → ℝ) (i : Fin P) : ℝ := -t i + Delta i
@[simp] lemma pairedBiasUpper_apply (t Delta : Fin P → ℝ) (i : Fin P) :
    pairedBiasUpper t Delta i = -t i + Delta i := by rfl

/-- Lower paired bias $c_i = -t_i - \Delta_i$ for channelwise center `t` and half-gap `Delta`. -/
def pairedBiasLower (t Delta : Fin P → ℝ) (i : Fin P) : ℝ := -t i - Delta i
@[simp] lemma pairedBiasLower_apply (t Delta : Fin P → ℝ) (i : Fin P) :
    pairedBiasLower t Delta i = -t i - Delta i := by rfl

lemma pairedBiasUpper_sub_pairedBiasLower (t Delta : Fin P → ℝ) (i : Fin P) :
    pairedBiasUpper t Delta i - pairedBiasLower t Delta i = 2 * Delta i := by simp; ring
lemma pairedBiasLower_lt_pairedBiasUpper (t Delta : Fin P → ℝ) (i : Fin P)
    (hDelta : 0 < Delta i) : pairedBiasLower t Delta i < pairedBiasUpper t Delta i := by
  linarith [pairedBiasUpper_sub_pairedBiasLower t Delta i]

/-- Shifted interval containment for paired-bias ReLU preactivations. -/
lemma pairedBias_shifted_mem_Icc (t Delta : Fin P → ℝ) (i : Fin P) {s s_lo s_hi : ℝ}
    (hs : s ∈ Set.Icc s_lo s_hi) :
    s + pairedBiasUpper t Delta i ∈ Set.Icc (s_lo - t i + Delta i) (s_hi - t i + Delta i) ∧
      s + pairedBiasLower t Delta i ∈ Set.Icc (s_lo - t i - Delta i) (s_hi - t i - Delta i) := by
  rcases hs with ⟨hlo, hhi⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [pairedBiasUpper_apply, pairedBiasLower_apply] <;>
    linarith

/-- If `s_lo - t i + Delta i < 0 < s_hi - t i - Delta i` with `0 < Delta i`, then both shifted
intervals strictly straddle `0`. -/
lemma pairedBias_intervals_cross_zero (t Delta : Fin P → ℝ) (i : Fin P) (hDelta : 0 < Delta i)
    {s_lo s_hi : ℝ} (hlo : s_lo - t i + Delta i < 0) (hhi : 0 < s_hi - t i - Delta i) :
    (s_lo - t i + Delta i < 0 ∧ 0 < s_hi - t i + Delta i) ∧
      (s_lo - t i - Delta i < 0 ∧ 0 < s_hi - t i - Delta i) :=
  ⟨⟨hlo, by linarith⟩, ⟨by linarith, hhi⟩⟩

/-- Global robustness certificate for the interval-instability bias parameterization. -/
theorem pairedBiasCnn_instability_robust {X C : Type*} [DecidableEq C] (P H_sp W_sp : ℕ)
    (s : X → Fin P → Fin H_sp → Fin W_sp → ℝ) (y : C) (Gamma : ℝ) (t Delta : Fin P → ℝ)
    (hGamma : 0 < Gamma) (hDelta : ∀ i, 0 < Delta i) :
    IsRobustWithMarginOn (pairedBiasLogits P H_sp W_sp s y Gamma
      (pairedBiasUpper t Delta) (pairedBiasLower t Delta)) y Set.univ Gamma :=
  pairedBiasCnn_robust P H_sp W_sp s y Gamma (pairedBiasUpper t Delta) (pairedBiasLower t Delta)
    hGamma (fun i ↦ pairedBiasLower_lt_pairedBiasUpper t Delta i (hDelta i))
end PairedBiasCnn

/-! ### Non-Vacuity Joint Witness -/
section NonVacuityWitness

/-- Joint non-vacuity witness on a concrete 1-channel, $2 \times 2$ filter, depth-$2$,
$\lambda = 1/2 < 1$ ReLU CNN satisfying the centered contractive, uncentered linear head, and
paired-bias CNN certificates with genuinely unstable paired ReLUs. -/
theorem cnnConstructors_nonvacuous_witness :
    ∃ (stack : ConvStack 2 1 2 2 1 2 2) (x₀ wy : ConvTensor 1 2 2) (b_head : Fin 2 → ℝ)
      (w_head : Fin 2 → ConvTensor 1 2 2) (W_pb : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ)
      (t Delta : Fin 1 → ℝ) (xNeg xPos : ConvTensor 1 2 2),
      (stack.IsContractive (1 / 2) ∧ (1 / 2 : ℝ) < 1) ∧
      IsRobustWithMarginOn (contractiveCnnCentered (fun x ↦ stack.eval x) x₀ (0 : Fin 2) 1 wy)
        0 (linftyClosedBall x₀ (1 / 2)) (1 / 2) ∧
      IsRobustOn (contractiveCnnUncentered (fun x ↦ stack.eval x) b_head w_head)
        (0 : Fin 2) (linftyClosedBall x₀ (1 / 2)) ∧
      (0 < Delta 0 ∧ pairedBiasLower t Delta 0 < pairedBiasUpper t Delta 0 ∧
        IsRobustWithMarginOn (pairedBiasConvLogits 0 0 1 1 2 2
          (id : ConvTensor 1 2 2 → ConvTensor 1 2 2) W_pb (0 : Fin 2) 1
          (pairedBiasUpper t Delta) (pairedBiasLower t Delta)) 0 Set.univ 1 ∧
        xNeg ∈ linftyClosedBall (fun _ ↦ (0 : ℝ)) 2 ∧
        xPos ∈ linftyClosedBall (fun _ ↦ (0 : ℝ)) 2 ∧
        pairedBiasConvResponse 0 0 1 1 2 2 id W_pb xNeg 0 0 0 + pairedBiasUpper t Delta 0 < 0 ∧
        pairedBiasConvResponse 0 0 1 1 2 2 id W_pb xNeg 0 0 0 + pairedBiasLower t Delta 0 < 0 ∧
        0 < pairedBiasConvResponse 0 0 1 1 2 2 id W_pb xPos 0 0 0 + pairedBiasUpper t Delta 0 ∧
        0 < pairedBiasConvResponse 0 0 1 1 2 2 id W_pb xPos 0 0 0 + pairedBiasLower t Delta 0)
      := by
  let W_conv : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 1 / 8
  let blk : ConvBlock 1 2 2 1 2 2 := reluConvBlock 2 2 0 0 1 1 W_conv (fun _ ↦ 0)
  let stack : ConvStack 2 1 2 2 1 2 2 := (ConvStack.nil.snoc blk).snoc blk
  let x₀ : ConvTensor 1 2 2 := fun _ ↦ 1; let wy : ConvTensor 1 2 2 := fun _ ↦ 1
  let b_head : Fin 2 → ℝ := fun k ↦ if k = 0 then 2 else 0
  let w_head : Fin 2 → ConvTensor 1 2 2 := fun k _ ↦ if k = 0 then 1 else -1
  let t : Fin 1 → ℝ := fun _ ↦ 0; let Delta : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let xNeg : ConvTensor 1 2 2 := fun _ ↦ -2; let xPos : ConvTensor 1 2 2 := fun _ ↦ 2
  have hW : ∀ k, convFilterL1Norm W_conv k ≤ (1 / 2 : ℝ) := fun k ↦ by
    fin_cases k; norm_num [convFilterL1Norm_def, W_conv]
  have hstack : stack.IsContractive (1 / 2) :=
    ⟨⟨trivial, NeuralNetwork.lipschitzWith_relu, hW⟩, NeuralNetwork.lipschitzWith_relu, hW⟩
  have hP : ∀ u v : ConvTensor 1 2 2, ‖id u - id v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u v ↦ by simp
  have hwy : l1Norm wy = 4 := by norm_num [l1Norm_def, wy]
  have hcent : IsRobustWithMarginOn
      (contractiveCnnCentered (fun x ↦ stack.eval x) x₀ (0 : Fin 2) 1 wy) 0
      (linftyClosedBall x₀ (1 / 2)) (1 / 2) := by
    have hcert := contractiveConvStack_robust id stack x₀ (0 : Fin 2) 1 wy (1 / 2)
      (by norm_num) hP (by norm_num) hstack (by rw [hwy]; norm_num)
    rw [show (1 : ℝ) - l1Norm wy * 1 * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) = 1 / 2 by
      rw [hwy]; norm_num] at hcert; exact hcert
  have huncent : IsRobustOn (contractiveCnnUncentered (fun x ↦ stack.eval x) b_head w_head)
      (0 : Fin 2) (linftyClosedBall x₀ (1 / 2)) := by
    refine contractiveConvStackUncentered_robust id stack b_head w_head x₀ (0 : Fin 2) (1 / 2)
      (by norm_num) hP (by norm_num) hstack fun k hk ↦ ?_
    fin_cases k
    · exact absurd rfl hk
    · change l1Norm (w_head 0 - w_head 1) * 1 * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) <
        perClassMargin (contractiveCnnUncentered (fun x ↦ stack.eval x) b_head w_head) 0 1 x₀
      have hl1 : l1Norm (w_head 0 - w_head 1) = 8 := by norm_num [l1Norm_def, w_head]
      have hdot : 0 ≤ dotProduct (w_head 0 - w_head 1) (stack.eval x₀) :=
        Finset.sum_nonneg fun idx _ ↦ by
          rw [show (w_head 0 - w_head 1) idx = 2 by norm_num [w_head],
            ConvStack.eval_snoc, ConvBlock.eval_apply]
          exact mul_nonneg (by norm_num) (NeuralNetwork.relu_nonneg _)
      have hb0 : b_head 0 = 2 := by dsimp [b_head]
      have hb1 : b_head 1 = 0 := by dsimp [b_head]
      have hsub := sub_dotProduct (w_head 0) (w_head 1) (stack.eval x₀)
      simp only [perClassMargin_apply, contractiveCnnUncentered_apply, hb0, hb1]
      rw [hl1]; linarith
  have hsNeg : pairedBiasConvResponse 0 0 1 1 2 2 id W_conv xNeg 0 0 0 = -1 := by
    norm_num [pairedBiasConvResponse_apply, conv2dPre_apply, zeroPaddedLookup_def, W_conv, xNeg]
  have hsPos : pairedBiasConvResponse 0 0 1 1 2 2 id W_conv xPos 0 0 0 = 1 := by
    norm_num [pairedBiasConvResponse_apply, conv2dPre_apply, zeroPaddedLookup_def, W_conv, xPos]
  refine ⟨stack, x₀, wy, b_head, w_head, W_conv, t, Delta, xNeg, xPos,
    ⟨hstack, by norm_num⟩, hcent, huncent, by norm_num [Delta],
    pairedBiasLower_lt_pairedBiasUpper t Delta 0 (by norm_num [Delta]),
    pairedBiasConv_robust 0 0 1 1 2 2 id W_conv (0 : Fin 2) 1
      (pairedBiasUpper t Delta) (pairedBiasLower t Delta) (by norm_num)
      (fun i ↦ pairedBiasLower_lt_pairedBiasUpper t Delta i (by norm_num [Delta])),
    (mem_linftyClosedBall_coord_iff (by norm_num)).mpr (fun _ ↦ by norm_num [xNeg]),
    (mem_linftyClosedBall_coord_iff (by norm_num)).mpr (fun _ ↦ by norm_num [xPos]),
    ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hsNeg]; norm_num [t, Delta]) | (rw [hsPos]; norm_num [t, Delta])
end NonVacuityWitness

end Papers.arxiv_2605_17153

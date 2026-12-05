module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwen Fu, Ming Xiao, "Resource-efficient
   Semantic Coding Schemes with Manifold-constrained Hyper-connections", arXiv:2608.13253 (v1),
   https://arxiv.org/abs/2608.13253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13253.Defs

import Mathlib.Tactic

/-!
# Baseline Residual Inclusion Analysis and Single-Stream Counterexamples

Analysis of the relationship between single-stream standard residual semantic encoders and
multi-stream manifold-constrained hyper-connection (`mHC`) semantic encoders for Fu and Xiao
(`arXiv:2608.13253v1`), proved under standard Lean axioms on canonical `Mathlib` and `PaperLib`
carriers.

## Main declarations

- `Papers.arxiv_2608_13253.singleStreamMHCLayer`,
  `Papers.arxiv_2608_13253.mhcStack_singleStreamMHCLayer_apply`,
  `Papers.arxiv_2608_13253.mhcEncode_singleStreamMHCLayer_eq`,
  `Papers.arxiv_2608_13253.mhcEncode_singleStreamMHCLayer_fin_one`:
  exact trajectory and stream-reduced sum under one-hot single-stream `mHC` mixing weights.
- `Papers.arxiv_2608_13253.reluNegFour`,
  `Papers.arxiv_2608_13253.singleStream_mhcEncode_counterexample_fin4`,
  `Papers.arxiv_2608_13253.not_baselineEncoderClass_subset_mhcEncoderClass_singleton`:
  genuine-carrier counterexamples at `S = Fin 4` showing stream-sum cancellation under the
  one-stream weight assignment and necessity of sub-block scale closure.
- `Papers.arxiv_2608_13253.baselineEncoderClass`, `Papers.arxiv_2608_13253.mhcEncoderClass`,
  `Papers.arxiv_2608_13253.mhcSoftmaxEncoderClass`, `Papers.arxiv_2608_13253.uniformMHCLayer`,
  `Papers.arxiv_2608_13253.mhcStack_uniformMHCLayer_eq_residualStack`,
  `Papers.arxiv_2608_13253.mhcEncodeNorm_uniformMHCLayer_eq_smul`,
  `Papers.arxiv_2608_13253.mhcEncode_uniformMHCLayer_eq_smul`,
  `Papers.arxiv_2608_13253.baselineEncoderClass_subset_mhcSoftmaxEncoderClass_of_smul`,
  `Papers.arxiv_2608_13253.projSubblockFamily`,
  `Papers.arxiv_2608_13253.affineChannelEncFamily`,
  `Papers.arxiv_2608_13253.baselineEncoderClass_proj_subset_mhcEncoderClass`:
  repaired baseline-into-`mHC` encoder-class inclusion via uniform softmax mixing weights and
  output-projected Transformer sub-blocks.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2608.13253v1`):
  Section IV-A (lines 378–396) and Lemma 1 (lines 672–677).
- See `README.md` (`## Formalization Notes`) for the single-stream weight analysis at `S ≥ 2`,
  compiling `Fin 4` counterexamples, and the uniform-softmax formulation used here.
-/

public section

namespace Papers.arxiv_2608_13253

open Matrix Finset BigOperators

/-! ### Single-Stream Weight Analysis and Genuine-Carrier Counterexamples -/

section SingleStreamAnalysis

variable {S D : Type*}

private lemma isSimplexWeightOn_pi_single [Fintype S] [DecidableEq S] (s₀ : S) :
    (Finset.univ : Finset S).IsSimplexWeightOn (Pi.single s₀ (1 : ℝ)) := by
  rw [Finset.isSimplexWeightOn_iff]
  exact ⟨fun s _ ↦ by by_cases h : s = s₀ <;> simp [h], by simp⟩

/-- An `mHC` layer with identity skip mixing `H^{res} = 1` and pre/post-mixing weights
concentrated on a single stream `s₀ : S` (`Pi.single s₀ 1`). -/
def singleStreamMHCLayer [Fintype S] [DecidableEq S] (s₀ : S)
    (F : (D → ℝ) → (D → ℝ)) : MHCLayer S D :=
  ⟨⟨1, Pi.single s₀ 1, Pi.single s₀ 1, F⟩, Submonoid.one_mem (doublyStochastic ℝ S),
    isSimplexWeightOn_pi_single s₀, isSimplexWeightOn_pi_single s₀⟩

private lemma singleStreamMHCLayer_step_row [Fintype S] [DecidableEq S] (s₀ : S)
    (F : (D → ℝ) → (D → ℝ)) (X : Matrix S D ℝ) :
    (singleStreamMHCLayer s₀ F).step X s₀ = residualStep F (X s₀) ∧
      ∀ s : S, s ≠ s₀ → (singleStreamMHCLayer s₀ F).step X s = X s := by
  have hRes : (singleStreamMHCLayer s₀ F).hRes = 1 := by rfl
  have hPre : (singleStreamMHCLayer s₀ F).hPre = Pi.single s₀ 1 := by rfl
  have hPost : (singleStreamMHCLayer s₀ F).hPost = Pi.single s₀ 1 := by rfl
  have hSub : (singleStreamMHCLayer s₀ F).subblock = F := by rfl
  have hpre : (Pi.single s₀ (1 : ℝ) ᵥ* X) = X s₀ := by
    ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨?_, fun s hs ↦ ?_⟩ <;> ext j
  · simp [MHCLayer.step_apply, hRes, hPre, hPost, hSub, Matrix.one_mul, Matrix.vecMulVec_apply,
      hpre, residualStep_apply]
  · simp [MHCLayer.step_apply, hRes, hPre, hPost, hSub, Matrix.one_mul, Matrix.vecMulVec_apply,
      hpre, hs]

/-- Across `L` layers of `singleStreamMHCLayer s₀ (F l)` on `streamExpand S x`, stream `s₀` equals
`residualStack F x` while every other stream `s ≠ s₀` remains equal to `x`. -/
theorem mhcStack_singleStreamMHCLayer_apply [Fintype S] [DecidableEq S] {L : ℕ} (s₀ : S)
    (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    mhcStack (fun l ↦ singleStreamMHCLayer s₀ (F l)) (streamExpand S x) s₀ = residualStack F x ∧
      ∀ s : S, s ≠ s₀ →
        mhcStack (fun l ↦ singleStreamMHCLayer s₀ (F l)) (streamExpand S x) s = x := by
  induction L with
  | zero => simp [streamExpand_row]
  | succ L ih =>
    obtain ⟨ih₀, ih_ne⟩ := ih (fun i : Fin L ↦ F i.castSucc)
    have hstep := singleStreamMHCLayer_step_row s₀ (F (Fin.last L))
      (mhcStack (fun i : Fin L ↦ singleStreamMHCLayer s₀ (F i.castSucc)) (streamExpand S x))
    exact ⟨by rw [mhcStack_succ, residualStack_succ, hstep.1, ih₀],
      fun s hs ↦ by rw [mhcStack_succ, hstep.2 s hs, ih_ne s hs]⟩

/-- Stream-reduced encoding under `singleStreamMHCLayer s₀` equals `residualStack F x` plus the
uncancelled bypass term `((Fintype.card S : ℝ) - 1) • x` from the remaining `S - 1` streams. -/
theorem mhcEncode_singleStreamMHCLayer_eq [Fintype S] [DecidableEq S] {L : ℕ} (s₀ : S)
    (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    mhcEncode (fun l ↦ singleStreamMHCLayer s₀ (F l)) x =
      residualStack F x + ((Fintype.card S : ℝ) - 1) • x := by
  obtain ⟨h₀, hne⟩ := mhcStack_singleStreamMHCLayer_apply s₀ F x
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  ext j
  rw [mhcEncode_apply, streamReduce_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀), h₀]
  have herase : ∑ s ∈ Finset.univ.erase s₀,
      mhcStack (fun l ↦ singleStreamMHCLayer s₀ (F l)) (streamExpand S x) s j =
        ((Fintype.card S : ℝ) - 1) * x j := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hne s (Finset.ne_of_mem_erase hs)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
  rw [herase, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- When `S = Fin 1`, `mhcEncode` under `singleStreamMHCLayer 0` coincides with `residualStack`. -/
theorem mhcEncode_singleStreamMHCLayer_fin_one {L : ℕ}
    (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    mhcEncode (fun l ↦ singleStreamMHCLayer (0 : Fin 1) (F l)) x = residualStack F x := by
  rw [mhcEncode_singleStreamMHCLayer_eq]; simp

/-- Coordinatewise ReLU sub-block `v ↦ -4 * max 0 v` witnessing stream-sum cancellation on
`Fin 4`. -/
def reluNegFour (v : D → ℝ) : D → ℝ := fun j ↦ -(4 : ℝ) * max 0 (v j)

@[simp, grind =]
theorem reluNegFour_apply (v : D → ℝ) (j : D) : reluNegFour v j = -(4 : ℝ) * max 0 (v j) := by rfl

/-- On `S = Fin 4` and any nonempty feature index `D`, `mhcEncode` with `singleStreamMHCLayer` and
`reluNegFour` vanishes on all strictly positive inputs while `residualStack` separates `1` and `2`,
so no channel encoder `g` can recover `residualStack` from `mhcEncode`. -/
theorem singleStream_mhcEncode_counterexample_fin4 [Nonempty D] :
    (∀ x : D → ℝ, (∀ j, 0 < x j) →
      mhcEncode (fun _ : Fin 1 ↦ singleStreamMHCLayer (0 : Fin 4) reluNegFour) x = 0) ∧
    residualStack (fun _ : Fin 1 ↦ (reluNegFour : (D → ℝ) → (D → ℝ))) (fun _ ↦ 1) ≠
      residualStack (fun _ : Fin 1 ↦ (reluNegFour : (D → ℝ) → (D → ℝ))) (fun _ ↦ 2) ∧
    ¬ ∃ g : (D → ℝ) → (D → ℝ),
      g ∘ mhcEncode (fun _ : Fin 1 ↦ singleStreamMHCLayer (0 : Fin 4) reluNegFour) =
        id ∘ residualStack (fun _ : Fin 1 ↦ (reluNegFour : (D → ℝ) → (D → ℝ))) := by
  have hzero : ∀ x : D → ℝ, (∀ j, 0 < x j) →
      mhcEncode (fun _ : Fin 1 ↦ singleStreamMHCLayer (0 : Fin 4) reluNegFour) x = 0 := by
    intro x hx; rw [mhcEncode_singleStreamMHCLayer_eq]; ext j
    simp only [residualStack_succ, residualStack_zero, residualStep_apply, Pi.add_apply,
      reluNegFour_apply, max_eq_right (hx j).le, Fintype.card_fin, Nat.cast_ofNat, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]; ring
  have hne : residualStack (fun _ : Fin 1 ↦ (reluNegFour : (D → ℝ) → (D → ℝ))) (fun _ ↦ 1) ≠
      residualStack (fun _ : Fin 1 ↦ (reluNegFour : (D → ℝ) → (D → ℝ))) (fun _ ↦ 2) := by
    obtain ⟨j₀⟩ := ‹Nonempty D›; intro heq; have hj := congrFun heq j₀
    simp only [residualStack_succ, residualStack_zero, residualStep_apply, Pi.add_apply,
      reluNegFour_apply] at hj; norm_num at hj
  refine ⟨hzero, hne, fun ⟨g, hg⟩ ↦ ?_⟩
  have h1 := congrFun hg (fun _ ↦ (1 : ℝ))
  have h2 := congrFun hg (fun _ ↦ (2 : ℝ))
  simp only [Function.comp_apply, id_eq, hzero (fun _ ↦ 1) (fun _ ↦ zero_lt_one),
    hzero (fun _ ↦ 2) (fun _ ↦ two_pos)] at h1 h2
  exact hne (h1.symm.trans h2)

end SingleStreamAnalysis

/-! ### Encoder Hypothesis Classes and Uniform-Softmax Baseline Inclusion -/

section BaselineInclusion

variable {D M K : Type*} {L : ℕ}

/-- Hypothesis class of single-stream residual semantic-and-channel encoders
`x ↦ g (norm (residualStack F x))` with `F l ∈ subblocks l` and `g ∈ chEncs`. -/
def baselineEncoderClass (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ)))
    (norm : (D → ℝ) → (D → ℝ)) (chEncs : Set ((D → ℝ) → (K → ℝ))) : Set ((D → ℝ) → (K → ℝ)) :=
  {h | ∃ F : Fin L → (D → ℝ) → (D → ℝ), (∀ l, F l ∈ subblocks l) ∧
    ∃ g ∈ chEncs, h = fun x ↦ g (norm (residualStack F x))}

@[simp, grind =]
theorem mem_baselineEncoderClass_iff {subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))}
    {norm : (D → ℝ) → (D → ℝ)} {chEncs : Set ((D → ℝ) → (K → ℝ))} {h : (D → ℝ) → (K → ℝ)} :
    h ∈ baselineEncoderClass subblocks norm chEncs ↔
      ∃ F : Fin L → (D → ℝ) → (D → ℝ), (∀ l, F l ∈ subblocks l) ∧
        ∃ g ∈ chEncs, h = fun x ↦ g (norm (residualStack F x)) := by rfl

/-- Hypothesis class of `S`-stream `mHC` semantic-and-channel encoders
`x ↦ g (mhcEncodeNorm norm layers x)` with `(layers l).subblock ∈ subblocks l` and `g ∈ chEncs`. -/
def mhcEncoderClass (S : Type*) [Fintype S] [DecidableEq S]
    (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ)))
    (norm : (D → ℝ) → (D → ℝ)) (chEncs : Set ((D → ℝ) → (K → ℝ))) : Set ((D → ℝ) → (K → ℝ)) :=
  {h | ∃ layers : Fin L → MHCLayer S D, (∀ l, (layers l).subblock ∈ subblocks l) ∧
    ∃ g ∈ chEncs, h = fun x ↦ g (mhcEncodeNorm norm layers x)}

@[simp, grind =]
theorem mem_mhcEncoderClass_iff (S : Type*) [Fintype S] [DecidableEq S]
    {subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))}
    {norm : (D → ℝ) → (D → ℝ)} {chEncs : Set ((D → ℝ) → (K → ℝ))} {h : (D → ℝ) → (K → ℝ)} :
    h ∈ mhcEncoderClass S subblocks norm chEncs ↔
      ∃ layers : Fin L → MHCLayer S D, (∀ l, (layers l).subblock ∈ subblocks l) ∧
        ∃ g ∈ chEncs, h = fun x ↦ g (mhcEncodeNorm norm layers x) := by rfl

/-- Hypothesis class of logit-parameterized `S`-stream `mHC` encoders built from
`MHCLayer.ofLogits` with doubly stochastic skip matrices and softmax pre/post-mixing weights. -/
def mhcSoftmaxEncoderClass (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ)))
    (norm : (D → ℝ) → (D → ℝ)) (chEncs : Set ((D → ℝ) → (K → ℝ))) : Set ((D → ℝ) → (K → ℝ)) :=
  {h | ∃ (hRes : Fin L → Matrix S S ℝ) (hDS : ∀ l, hRes l ∈ doublyStochastic ℝ S)
    (aPre aPost : Fin L → S → ℝ) (F : Fin L → (D → ℝ) → (D → ℝ)),
    (∀ l, F l ∈ subblocks l) ∧ ∃ g ∈ chEncs,
      h = fun x ↦ g (mhcEncodeNorm norm
        (fun l ↦ MHCLayer.ofLogits (hRes l) (hDS l) (aPre l) (aPost l) (F l)) x)}

@[simp, grind =]
theorem mem_mhcSoftmaxEncoderClass_iff (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    {subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))}
    {norm : (D → ℝ) → (D → ℝ)} {chEncs : Set ((D → ℝ) → (K → ℝ))} {h : (D → ℝ) → (K → ℝ)} :
    h ∈ mhcSoftmaxEncoderClass S subblocks norm chEncs ↔
      ∃ (hRes : Fin L → Matrix S S ℝ) (hDS : ∀ l, hRes l ∈ doublyStochastic ℝ S)
        (aPre aPost : Fin L → S → ℝ) (F : Fin L → (D → ℝ) → (D → ℝ)),
        (∀ l, F l ∈ subblocks l) ∧ ∃ g ∈ chEncs,
          h = fun x ↦ g (mhcEncodeNorm norm
            (fun l ↦ MHCLayer.ofLogits (hRes l) (hDS l) (aPre l) (aPost l) (F l)) x) := by rfl

/-- Every softmax-parameterized `mHC` encoder belongs to `mhcEncoderClass`. -/
theorem mhcSoftmaxEncoderClass_subset_mhcEncoderClass (S : Type*) [Fintype S] [DecidableEq S]
    [Nonempty S] (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ)))
    (norm : (D → ℝ) → (D → ℝ)) (chEncs : Set ((D → ℝ) → (K → ℝ))) :
    mhcSoftmaxEncoderClass S subblocks norm chEncs ⊆
      mhcEncoderClass S subblocks norm chEncs := by
  intro h hh
  rcases (mem_mhcSoftmaxEncoderClass_iff S).mp hh with ⟨hRes, hDS, aPre, aPost, F, hF, g, hg, rfl⟩
  exact (mem_mhcEncoderClass_iff S).mpr
    ⟨fun l ↦ MHCLayer.ofLogits (hRes l) (hDS l) (aPre l) (aPost l) (F l),
      fun l ↦ by simpa using hF l, g, hg, rfl⟩

/-- Parameterized Transformer sub-block family `{v ↦ W *ᵥ φ v + b | φ ∈ Φ, W, b}`. -/
def projSubblockFamily [Fintype M] (Φ : Set ((D → ℝ) → (M → ℝ))) : Set ((D → ℝ) → (D → ℝ)) :=
  {f | ∃ φ ∈ Φ, ∃ (W : Matrix D M ℝ) (b : D → ℝ), f = fun v ↦ W *ᵥ φ v + b}

@[simp, grind =]
theorem mem_projSubblockFamily_iff [Fintype M] {Φ : Set ((D → ℝ) → (M → ℝ))}
    {f : (D → ℝ) → (D → ℝ)} :
    f ∈ projSubblockFamily Φ ↔
      ∃ φ ∈ Φ, ∃ (W : Matrix D M ℝ) (b : D → ℝ), f = fun v ↦ W *ᵥ φ v + b := by rfl

/-- Linear/affine channel encoder family `{y ↦ A *ᵥ y + c | A, c}` mapping `D → ℝ` to `K → ℝ`. -/
def affineChannelEncFamily (D K : Type*) [Fintype D] : Set ((D → ℝ) → (K → ℝ)) :=
  {g | ∃ (A : Matrix K D ℝ) (c : K → ℝ), g = fun y ↦ A *ᵥ y + c}

@[simp, grind =]
theorem mem_affineChannelEncFamily_iff [Fintype D] {g : (D → ℝ) → (K → ℝ)} :
    g ∈ affineChannelEncFamily D K ↔
      ∃ (A : Matrix K D ℝ) (c : K → ℝ), g = fun y ↦ A *ᵥ y + c := by rfl

/-- Without output-projection rescaling in the sub-block family, baseline inclusion fails across
the entire `mHC` manifold on `S = Fin 4` for the singleton sub-block class `{reluNegFour}`. -/
theorem not_baselineEncoderClass_subset_mhcEncoderClass_singleton :
    ¬ (baselineEncoderClass (fun _ : Fin 1 ↦ ({reluNegFour} : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))))
        id (affineChannelEncFamily (Fin 1) (Fin 1)) ⊆
      mhcEncoderClass (Fin 4) (fun _ : Fin 1 ↦ ({reluNegFour} : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))))
        id (affineChannelEncFamily (Fin 1) (Fin 1))) := by
  intro hsub
  let h₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
    id (residualStack (fun _ : Fin 1 ↦ (reluNegFour : (Fin 1 → ℝ) → (Fin 1 → ℝ))) x) + 0
  have hh₀ : h₀ ∈ baselineEncoderClass
      (fun _ : Fin 1 ↦ ({reluNegFour} : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))))
      id (affineChannelEncFamily (Fin 1) (Fin 1)) :=
    mem_baselineEncoderClass_iff.mpr ⟨fun _ ↦ reluNegFour, fun _ ↦ Set.mem_singleton _,
      fun y ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y + 0,
      mem_affineChannelEncFamily_iff.mpr ⟨1, 0, rfl⟩, rfl⟩
  rcases (mem_mhcEncoderClass_iff (Fin 4)).mp (hsub hh₀) with ⟨layers, hlayers, g, _, hg⟩
  have hsub0 : (layers 0).subblock = reluNegFour := Set.mem_singleton_iff.mp (hlayers 0)
  have henc_zero : ∀ x : Fin 1 → ℝ, (∀ j, 0 < x j) → mhcEncodeNorm id layers x = 0 := by
    intro x hx
    rw [mhcEncodeNorm_id, mhcEncode_apply, mhcStack_succ, mhcStack_zero]
    change streamReduce ((layers 0).step (streamExpand (Fin 4) x)) = 0
    rw [streamReduce_mhcLayer_step, streamReduce_streamExpand, hsub0]
    have hpre : (layers 0).hPre ᵥ* streamExpand (Fin 4) x = x := by
      have hsum : ∑ s : Fin 4, (layers 0).hPre s = 1 :=
        (Finset.isSimplexWeightOn_iff.mp (layers 0).hPre_simplex).2
      ext j; simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hsum]
    rw [hpre]; ext j
    simp only [Pi.add_apply, Pi.smul_apply, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
      reluNegFour_apply, max_eq_right (hx j).le, Pi.zero_apply]; ring
  have h1 := congrFun (congrFun hg (fun _ ↦ (1 : ℝ))) 0
  have h2 := congrFun (congrFun hg (fun _ ↦ (2 : ℝ))) 0
  rw [henc_zero (fun _ ↦ 1) (fun _ ↦ zero_lt_one)] at h1
  rw [henc_zero (fun _ ↦ 2) (fun _ ↦ two_pos)] at h2
  have h12 : h₀ (fun _ ↦ 1) 0 = h₀ (fun _ ↦ 2) 0 := h1.trans h2.symm
  simp only [h₀, Matrix.one_mulVec, id_eq, add_zero, residualStack_succ, residualStack_zero,
    residualStep_apply, Pi.add_apply, reluNegFour_apply] at h12
  norm_num at h12

/-- Uniformly initialized `mHC` layer via `MHCLayer.ofLogits` with identity skip matrix `1` and
zero pre/post-mixing softmax logits (producing uniform weights `(card S)⁻¹` across streams). -/
noncomputable def uniformMHCLayer {S D : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (F : (D → ℝ) → (D → ℝ)) : MHCLayer S D :=
  MHCLayer.ofLogits 1 (Submonoid.one_mem (doublyStochastic ℝ S)) 0 0 F

/-- Definitional unfolding of `uniformMHCLayer` as `MHCLayer.ofLogits 1 _ 0 0 F`. -/
theorem uniformMHCLayer_def {S D : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (F : (D → ℝ) → (D → ℝ)) :
    (uniformMHCLayer F : MHCLayer S D) =
      MHCLayer.ofLogits 1 (Submonoid.one_mem (doublyStochastic ℝ S)) 0 0 F := by rfl

private lemma uniformMHCLayer_step_streamExpand {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (F : (D → ℝ) → (D → ℝ)) (y : D → ℝ) :
    (uniformMHCLayer (S := S) ((Fintype.card S : ℝ) • F)).step (streamExpand S y) =
      streamExpand S (residualStep F y) := by
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsoft : ∀ s : S, (Finset.univ : Finset S).softmax (0 : S → ℝ) s =
      (Fintype.card S : ℝ)⁻¹ := fun s ↦ by
    rw [Pi.zero_def, Finset.softmax_const Finset.univ_nonempty 0 s, Finset.card_univ]
  have hpre : (Finset.univ : Finset S).softmax (0 : S → ℝ) ᵥ* streamExpand S y = y := by
    ext j; simp [Matrix.vecMul, dotProduct, hsoft, hcard]
  ext s j; rw [uniformMHCLayer_def]
  simp [MHCLayer.step_apply, Matrix.one_mul, Matrix.vecMulVec_apply, hpre, hsoft,
    residualStep_apply, hcard]

private lemma mhcStack_uniformMHCLayer_eq_streamExpand {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    mhcStack (fun l ↦ uniformMHCLayer (S := S) ((Fintype.card S : ℝ) • F l)) (streamExpand S x) =
      streamExpand S (residualStack F x) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [mhcStack_succ, ih (fun i : Fin L ↦ F i.castSucc), uniformMHCLayer_step_streamExpand,
      residualStack_succ]

/-- Under uniform softmax `mHC` initialization with `(Fintype.card S : ℝ)`-scaled sub-blocks,
every stream `s : S` of `mhcStack` equals `residualStack F x`. -/
theorem mhcStack_uniformMHCLayer_eq_residualStack {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) (s : S) :
    mhcStack (fun l ↦ uniformMHCLayer (S := S) ((Fintype.card S : ℝ) • F l))
        (streamExpand S x) s = residualStack F x := by
  rw [mhcStack_uniformMHCLayer_eq_streamExpand, streamExpand_row]

/-- With per-stream output normalization `norm`, uniform softmax `mHC` layers with
`(Fintype.card S : ℝ)`-scaled sub-blocks produce `(Fintype.card S : ℝ) • norm (residualStack F x)`
after stream reduction. -/
theorem mhcEncodeNorm_uniformMHCLayer_eq_smul {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (norm : (D → ℝ) → (D → ℝ)) (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    mhcEncodeNorm norm (fun l ↦ uniformMHCLayer (S := S) ((Fintype.card S : ℝ) • F l)) x =
      (Fintype.card S : ℝ) • norm (residualStack F x) := by
  rw [mhcEncodeNorm_apply]
  have hmat : (Matrix.of fun s j ↦
      norm (mhcStack (fun l ↦ uniformMHCLayer (S := S) ((Fintype.card S : ℝ) • F l))
        (streamExpand S x) s) j) = streamExpand S (norm (residualStack F x)) := by
    ext s j; simp [mhcStack_uniformMHCLayer_eq_residualStack]
  rw [hmat, streamReduce_streamExpand]

/-- At `norm = id`, uniform softmax `mHC` encoding with `(Fintype.card S : ℝ)`-scaled sub-blocks
equals `(Fintype.card S : ℝ) • residualStack F x`. -/
theorem mhcEncode_uniformMHCLayer_eq_smul {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (F : Fin L → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    mhcEncode (fun l ↦ uniformMHCLayer (S := S) ((Fintype.card S : ℝ) • F l)) x =
      (Fintype.card S : ℝ) • residualStack F x := by
  rw [← mhcEncodeNorm_id, mhcEncodeNorm_uniformMHCLayer_eq_smul]; rfl

/-- Under sub-block scalar closure and channel-encoder input rescaling closure,
`baselineEncoderClass` is contained in `mhcSoftmaxEncoderClass`. -/
theorem baselineEncoderClass_subset_mhcSoftmaxEncoderClass_of_smul (S : Type*) [Fintype S]
    [DecidableEq S] [Nonempty S] {subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))}
    {norm : (D → ℝ) → (D → ℝ)} {chEncs : Set ((D → ℝ) → (K → ℝ))}
    (hSub : ∀ l f, f ∈ subblocks l → ((Fintype.card S : ℝ) • f) ∈ subblocks l)
    (hCh : ∀ g, g ∈ chEncs → (fun y ↦ g ((Fintype.card S : ℝ)⁻¹ • y)) ∈ chEncs) :
    baselineEncoderClass subblocks norm chEncs ⊆
      mhcSoftmaxEncoderClass S subblocks norm chEncs := by
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  intro h hh
  rcases mem_baselineEncoderClass_iff.mp hh with ⟨F, hF, g, hg, rfl⟩
  refine (mem_mhcSoftmaxEncoderClass_iff S).mpr
    ⟨fun _ ↦ 1, fun _ ↦ Submonoid.one_mem (doublyStochastic ℝ S), fun _ ↦ 0, fun _ ↦ 0,
      fun l ↦ (Fintype.card S : ℝ) • F l, fun l ↦ hSub l (F l) (hF l),
      fun y ↦ g ((Fintype.card S : ℝ)⁻¹ • y), hCh g hg, ?_⟩
  ext x j
  simp only [← uniformMHCLayer_def, mhcEncodeNorm_uniformMHCLayer_eq_smul, inv_smul_smul₀ hcard]

/-- Under sub-block scalar closure and channel-encoder input rescaling closure,
`baselineEncoderClass` is contained in `mhcEncoderClass`. -/
theorem baselineEncoderClass_subset_mhcEncoderClass_of_smul (S : Type*) [Fintype S]
    [DecidableEq S] [Nonempty S] {subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))}
    {norm : (D → ℝ) → (D → ℝ)} {chEncs : Set ((D → ℝ) → (K → ℝ))}
    (hSub : ∀ l f, f ∈ subblocks l → ((Fintype.card S : ℝ) • f) ∈ subblocks l)
    (hCh : ∀ g, g ∈ chEncs → (fun y ↦ g ((Fintype.card S : ℝ)⁻¹ • y)) ∈ chEncs) :
    baselineEncoderClass subblocks norm chEncs ⊆ mhcEncoderClass S subblocks norm chEncs :=
  (baselineEncoderClass_subset_mhcSoftmaxEncoderClass_of_smul S hSub hCh).trans
    (mhcSoftmaxEncoderClass_subset_mhcEncoderClass S subblocks norm chEncs)

/-- Unconditional baseline-encoder inclusion for output-projected Transformer sub-blocks
`projSubblockFamily` and affine channel encoders `affineChannelEncFamily`. -/
theorem baselineEncoderClass_proj_subset_mhcEncoderClass (S : Type*) [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype D] [Fintype M] (Φ : Fin L → Set ((D → ℝ) → (M → ℝ)))
    (norm : (D → ℝ) → (D → ℝ)) :
    baselineEncoderClass (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K) ⊆
      mhcEncoderClass S (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K) := by
  refine baselineEncoderClass_subset_mhcEncoderClass_of_smul S ?_ ?_
  · intro l f hf; rcases mem_projSubblockFamily_iff.mp hf with ⟨φ, hφ, W, b, rfl⟩
    refine mem_projSubblockFamily_iff.mpr ⟨φ, hφ, (Fintype.card S : ℝ) • W,
      (Fintype.card S : ℝ) • b, ?_⟩
    ext v j; simp [Matrix.smul_mulVec]; ring
  · intro g hg; rcases mem_affineChannelEncFamily_iff.mp hg with ⟨A, c, rfl⟩
    refine mem_affineChannelEncFamily_iff.mpr ⟨(Fintype.card S : ℝ)⁻¹ • A, c, ?_⟩
    ext y j; simp [Matrix.mulVec_smul, Matrix.smul_mulVec]

end BaselineInclusion

end Papers.arxiv_2608_13253

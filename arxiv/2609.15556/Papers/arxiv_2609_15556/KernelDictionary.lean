module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Neumayer, Tino Ullrich, "A sharp
   bound for sampling widths in the uniform norm: kernel $D$-optimal designs and oversampling",
   arXiv:2609.15556, https://arxiv.org/abs/2609.15556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SamplingWidth
public import PaperLib.Analysis.Approximation.SubsetWidth
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef

/-!
# Kernel Translates Dictionary, Width Transference, and Finite-Frame Realization

This module formalizes the kernel translates dictionary transference identities between uniform
sampling/Gelfand widths in a bounded scalar reproducing kernel Hilbert space (`RKHS`) and
Hilbert-space subset/Kolmogorov widths of its kernel translate set, together with the finite-frame
Kolmogorov RKHS realization bridge used for sharpness.

## Main declarations

* `KernelDesign.linearSamplingWidth_rkhs_eq_subsetWidth`: identification of the linear sampling
  $m$-width $g_m^{\mathrm{lin}}(B_{\mathcal{H}_K})_\infty$ with the subset $m$-width
  $\tau_m(\mathcal{K})_{\mathcal{H}_K}$ of the kernel translate dictionary.
* `KernelDesign.gelfandWidth_rkhs_eq_approxWidth`,
  `KernelDesign.approxWidth_rkhs_eq_kolmogorovWidth`,
  `KernelDesign.gelfandWidth_rkhs_eq_kolmogorovWidth`,
  `KernelDesign.gelfand_dict_eq`: identification of Gelfand $n$-widths, approximation $n$-widths,
  and Hilbert-space Kolmogorov $n$-widths of the kernel translate dictionary.
* `KernelDesign.kolmogorovSpaceOfFrame`,
  `KernelDesign.isBoundedKernel_kolmogorovSpaceOfFrame`,
  `KernelDesign.isStrictlyPosDef_kernel_kolmogorovSpaceOfFrame`,
  `KernelDesign.linearSamplingWidth_kolmogorovSpaceOfFrame_eq`,
  `KernelDesign.gelfandWidth_kolmogorovSpaceOfFrame_eq`: minimal Kolmogorov RKHS realization of a
  linearly independent spanning finite frame, with bounded strictly positive definite kernel and
  matching sampling/Gelfand widths.

## Source correspondence

* `main.tex`, Section 4:
  - `\label{prop:sampling-dict}`: `KernelDesign.linearSamplingWidth_rkhs_eq_subsetWidth`
  - `\label{prop:gelfand-dict}`: `KernelDesign.gelfandWidth_rkhs_eq_approxWidth`,
    `KernelDesign.approxWidth_rkhs_eq_kolmogorovWidth`,
    `KernelDesign.gelfandWidth_rkhs_eq_kolmogorovWidth`, `KernelDesign.gelfand_dict_eq`
  - Sharpness realization bridge in `\label{thm:main}`:
    `KernelDesign.kolmogorovSpaceOfFrame`,
    `KernelDesign.isBoundedKernel_kolmogorovSpaceOfFrame`,
    `KernelDesign.isStrictlyPosDef_kernel_kolmogorovSpaceOfFrame`,
    `KernelDesign.linearSamplingWidth_kolmogorovSpaceOfFrame_eq`,
    `KernelDesign.gelfandWidth_kolmogorovSpaceOfFrame_eq`

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace KernelDesign

section DictionaryTransference

/-- For any scalar reproducing kernel Hilbert space `H` over `D` with bounded kernel `hK` and any
`m : ℕ`, the linear sampling `m`-width of `RKHS.toLpInftyCLM 𝕜 H hK` equals the subset `m`-width
of the kernel translate dictionary `RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem linearSamplingWidth_rkhs_eq_subsetWidth {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) (m : ℕ) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) m =
      Metric.subsetWidth 𝕜 (RKHS.kernelTranslateSet 𝕜 H) m := by
  classical
  rcases isEmpty_or_nonempty D with hD | _
  · have hset : RKHS.kernelTranslateSet 𝕜 H = ∅ := by
      rw [RKHS.kernelTranslateSet_def, Set.range_eq_empty]
    rw [Metric.linearSamplingWidth_eq_zero_of_isEmpty, hset, Metric.subsetWidth_empty]
  · rw [RKHS.linearSamplingWidth_toLpInftyCLM_eq_sInf_powerFun hK m, Metric.subsetWidth_def]
    congr 1
    ext r
    constructor
    · rintro ⟨X, hX, rfl⟩
      let T : Finset H := X.image (fun x ↦ RKHS.kerFun H x 1)
      have hTS : (T : Set H) ⊆ RKHS.kernelTranslateSet 𝕜 H := by
        rw [Finset.coe_image]
        rintro _ ⟨x, -, rfl⟩
        exact ⟨x, rfl⟩
      have hTcard : T.card ≤ m := Finset.card_image_le.trans hX
      have hspan : Submodule.span 𝕜 (T : Set H) = RKHS.nodalSpan 𝕜 H X := by
        rw [RKHS.nodalSpan_def, Finset.coe_image]
      have hbdd : BddAbove
          ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set H) : Set H)) ''
            RKHS.kernelTranslateSet 𝕜 H) :=
        Metric.bddAbove_image_infDist_of_isBounded (RKHS.isBounded_kernelTranslateSet hK) _
      refine ⟨T, hTS, hTcard, hbdd, ?_⟩
      rw [hspan, ← RKHS.sSup_range_powerFun_eq_worstApproxError X]
    · rintro ⟨T, hTS, hTcard, -, rfl⟩
      let pre : T → D := fun v ↦
        Classical.choose (RKHS.mem_kernelTranslateSet_iff.mp (hTS v.2))
      let X : Finset D := T.attach.image pre
      have hXcard : X.card ≤ m := Finset.card_image_le.trans (by simpa using hTcard)
      have himg : (fun x ↦ RKHS.kerFun H x 1) '' (X : Set D) = (T : Set H) := by
        ext v
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, X]
        constructor
        · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
          have hspec := Classical.choose_spec (RKHS.mem_kernelTranslateSet_iff.mp (hTS hw))
          simpa [pre, hspec] using hw
        · intro hv
          refine ⟨pre ⟨v, hv⟩, ⟨v, hv, rfl⟩, ?_⟩
          exact Classical.choose_spec (RKHS.mem_kernelTranslateSet_iff.mp (hTS hv))
      have hspan : RKHS.nodalSpan 𝕜 H X = Submodule.span 𝕜 (T : Set H) := by
        rw [RKHS.nodalSpan_def, himg]
      refine ⟨X, hXcard, ?_⟩
      rw [RKHS.sSup_range_powerFun_eq_worstApproxError X, hspan]

/-- For any scalar reproducing kernel Hilbert space `H` over `D` with bounded kernel `hK` and any
`n : ℕ`, the Gelfand `n`-width of `RKHS.toLpInftyCLM 𝕜 H hK` equals its approximation `n`-width. -/
theorem gelfandWidth_rkhs_eq_approxWidth {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n =
      Metric.approxWidth (RKHS.toLpInftyCLM 𝕜 H hK) n :=
  Metric.gelfandWidth_eq_approxWidth (RKHS.toLpInftyCLM 𝕜 H hK) n

/-- For any scalar reproducing kernel Hilbert space `H` over `D` with bounded kernel `hK` and any
`n : ℕ`, the approximation `n`-width of `RKHS.toLpInftyCLM 𝕜 H hK` equals the Kolmogorov `n`-width
of the kernel translate dictionary `RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem approxWidth_rkhs_eq_kolmogorovWidth {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.approxWidth (RKHS.toLpInftyCLM 𝕜 H hK) n =
      Metric.kolmogorovWidth 𝕜 (RKHS.kernelTranslateSet 𝕜 H) n :=
  RKHS.approxWidth_toLpInftyCLM_eq_kolmogorovWidth hK n

/-- For any scalar reproducing kernel Hilbert space `H` over `D` with bounded kernel `hK` and any
`n : ℕ`, the Gelfand `n`-width of `RKHS.toLpInftyCLM 𝕜 H hK` equals the Kolmogorov `n`-width of
the kernel translate dictionary `RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem gelfandWidth_rkhs_eq_kolmogorovWidth {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n =
      Metric.kolmogorovWidth 𝕜 (RKHS.kernelTranslateSet 𝕜 H) n :=
  RKHS.gelfandWidth_toLpInftyCLM_eq_kolmogorovWidth hK n

/-- Bundled width identification for a bounded scalar RKHS: Gelfand `n`-width equals approximation
`n`-width, which equals the Kolmogorov `n`-width of `RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem gelfand_dict_eq {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n =
        Metric.approxWidth (RKHS.toLpInftyCLM 𝕜 H hK) n ∧
      Metric.approxWidth (RKHS.toLpInftyCLM 𝕜 H hK) n =
        Metric.kolmogorovWidth 𝕜 (RKHS.kernelTranslateSet 𝕜 H) n :=
  ⟨gelfandWidth_rkhs_eq_approxWidth hK n, approxWidth_rkhs_eq_kolmogorovWidth hK n⟩

end DictionaryTransference

section FiniteFrameRealization

/-- Canonical Kolmogorov RKHS associated with the Gram matrix of a finite linearly independent
family `a : Fin N → E` in a complex inner product space `E`. -/
noncomputable abbrev kolmogorovSpaceOfFrame {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) :=
  @Matrix.PosSemidef.KolmogorovSpace ℂ _ (Fin N) (fun i j : Fin N ↦ ⟪a i, a j⟫_ℂ)
    (by
      change Matrix.PosSemidef (Matrix.gram ℂ a)
      exact (Matrix.posDef_gram_of_linearIndependent ha_ind).posSemidef)

private lemma kernel_kolmogorovSpaceOfFrame_apply {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) (i j : Fin N) :
    RKHS.kernel (kolmogorovSpaceOfFrame ha_ind) i j 1 = ⟪a i, a j⟫_ℂ := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i j : Fin N ↦ ⟪a i, a j⟫_ℂ)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (by
        change Matrix.PosSemidef (Matrix.gram ℂ a)
        exact (Matrix.posDef_gram_of_linearIndependent ha_ind).posSemidef)⟩
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- The Kolmogorov RKHS `kolmogorovSpaceOfFrame ha_ind` on the finite domain `Fin N` has a
bounded kernel. -/
theorem isBoundedKernel_kolmogorovSpaceOfFrame {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) :
    RKHS.IsBoundedKernel ℂ (kolmogorovSpaceOfFrame ha_ind) := by
  rw [RKHS.isBoundedKernel_def]
  exact (Set.finite_range _).bddAbove

/-- The scalar kernel `(i, j) ↦ RKHS.kernel (kolmogorovSpaceOfFrame ha_ind) i j 1` induced by a
linearly independent finite family `a : Fin N → E` is strictly positive definite. -/
theorem isStrictlyPosDef_kernel_kolmogorovSpaceOfFrame {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) :
    Matrix.IsStrictlyPosDef
      (fun i j : Fin N ↦ RKHS.kernel (kolmogorovSpaceOfFrame ha_ind) i j 1) := by
  have heq : (fun i j : Fin N ↦ RKHS.kernel (kolmogorovSpaceOfFrame ha_ind) i j 1) =
      fun i j : Fin N ↦ ⟪a i, a j⟫_ℂ := by
    ext i j
    exact kernel_kolmogorovSpaceOfFrame_apply ha_ind i j
  rw [heq, Matrix.isStrictlyPosDef_iff]
  refine ⟨Matrix.isHermitian_gram ℂ a, fun r x hx ↦ ?_⟩
  change ((Matrix.gram ℂ a).submatrix x x).PosDef
  exact (Matrix.posDef_gram_of_linearIndependent ha_ind).submatrix hx

private lemma inner_kerFun_kolmogorovSpaceOfFrame {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) (i j : Fin N) :
    ⟪RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i 1,
        RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) j 1⟫_ℂ =
      ⟪a i, a j⟫_ℂ := by
  rw [← RKHS.kernel_inner (kolmogorovSpaceOfFrame ha_ind) j i 1 1,
    RCLike.inner_apply, one_mul, kernel_kolmogorovSpaceOfFrame_apply ha_ind j i]
  exact inner_conj_symm _ _

private lemma topologicalClosure_span_range_kerFun_kolmogorovSpaceOfFrame {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) :
    (Submodule.span ℂ
        (Set.range fun i : Fin N ↦
          RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i 1)).topologicalClosure =
      ⊤ := by
  have hspan : Submodule.span ℂ
      {y : kolmogorovSpaceOfFrame ha_ind |
        ∃ (i : Fin N) (z : ℂ), RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i z = y} =
      Submodule.span ℂ
        (Set.range fun i : Fin N ↦ RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i 1) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro y ⟨i, z, rfl⟩
      have hsmul : RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i z =
          z • RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨i, rfl⟩)
    · rintro y ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, 1, rfl⟩
  rw [← hspan]
  exact RKHS.kerFun_dense (H := kolmogorovSpaceOfFrame ha_ind)

private lemma frameGramPosSemidef {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a) :
    Matrix.PosSemidef (fun i j : Fin N ↦ ⟪a i, a j⟫_ℂ) :=
  (Matrix.posDef_gram_of_linearIndependent ha_ind).posSemidef

private noncomputable def frameEquivOfKolmogorovSpace {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a)
    (ha_span : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤) :
    kolmogorovSpaceOfFrame ha_ind ≃ₗᵢ[ℂ] E :=
  ((frameGramPosSemidef ha_ind).kolmogorovEquiv
    (fun i : Fin N ↦ RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i 1)
    (inner_kerFun_kolmogorovSpaceOfFrame ha_ind)
    (topologicalClosure_span_range_kerFun_kolmogorovSpaceOfFrame ha_ind)).symm.trans
    ((frameGramPosSemidef ha_ind).kolmogorovEquiv a (fun _ _ ↦ rfl) ha_span)

private lemma frameEquivOfKolmogorovSpace_image_kernelTranslateSet {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a)
    (ha_span : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤) :
    (frameEquivOfKolmogorovSpace ha_ind ha_span) ''
        RKHS.kernelTranslateSet ℂ (kolmogorovSpaceOfFrame ha_ind) =
      Set.range a := by
  have happly (i : Fin N) :
      frameEquivOfKolmogorovSpace ha_ind ha_span
          (RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) i 1) =
        a i := by
    rw [frameEquivOfKolmogorovSpace, LinearIsometryEquiv.trans_apply]
    have h1 := Matrix.PosSemidef.kolmogorovEquiv_apply (frameGramPosSemidef ha_ind)
      (fun j : Fin N ↦ RKHS.kerFun (kolmogorovSpaceOfFrame ha_ind) j 1)
      (inner_kerFun_kolmogorovSpaceOfFrame ha_ind)
      (topologicalClosure_span_range_kerFun_kolmogorovSpaceOfFrame ha_ind) i
    rw [← h1, LinearIsometryEquiv.symm_apply_apply]
    exact Matrix.PosSemidef.kolmogorovEquiv_apply (frameGramPosSemidef ha_ind)
      a (fun _ _ ↦ rfl) ha_span i
  rw [RKHS.kernelTranslateSet_def, ← Set.range_comp]
  congr 1
  ext i
  exact happly i

/-- For a linearly independent spanning finite frame `a : Fin N → E` in a complex Hilbert space `E`,
the linear sampling `m`-width of the evaluation embedding of `kolmogorovSpaceOfFrame ha_ind` equals
the subset `m`-width of `Set.range a` in `E`. -/
theorem linearSamplingWidth_kolmogorovSpaceOfFrame_eq {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a)
    (ha_span : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤) (m : ℕ) :
    Metric.linearSamplingWidth
        (RKHS.toLpInftyCLM ℂ (kolmogorovSpaceOfFrame ha_ind)
          (isBoundedKernel_kolmogorovSpaceOfFrame ha_ind)) m =
      Metric.subsetWidth ℂ (Set.range a) m := by
  rw [linearSamplingWidth_rkhs_eq_subsetWidth (isBoundedKernel_kolmogorovSpaceOfFrame ha_ind) m,
    ← frameEquivOfKolmogorovSpace_image_kernelTranslateSet ha_ind ha_span,
    Metric.subsetWidth_image_linearIsometryEquiv]

/-- For a linearly independent spanning finite frame `a : Fin N → E` in a complex Hilbert space `E`,
the Gelfand `n`-width of the evaluation embedding of `kolmogorovSpaceOfFrame ha_ind` equals the
Kolmogorov `n`-width of `Set.range a` in `E`. -/
theorem gelfandWidth_kolmogorovSpaceOfFrame_eq {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a : Fin N → E} (ha_ind : LinearIndependent ℂ a)
    (ha_span : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤) (n : ℕ) :
    Metric.gelfandWidth
        (RKHS.toLpInftyCLM ℂ (kolmogorovSpaceOfFrame ha_ind)
          (isBoundedKernel_kolmogorovSpaceOfFrame ha_ind)) n =
      Metric.kolmogorovWidth ℂ (Set.range a) n := by
  rw [gelfandWidth_rkhs_eq_kolmogorovWidth (isBoundedKernel_kolmogorovSpaceOfFrame ha_ind) n,
    ← frameEquivOfKolmogorovSpace_image_kernelTranslateSet ha_ind ha_span,
    Metric.kolmogorovWidth_image_linearIsometryEquiv]

end FiniteFrameRealization

end KernelDesign

end

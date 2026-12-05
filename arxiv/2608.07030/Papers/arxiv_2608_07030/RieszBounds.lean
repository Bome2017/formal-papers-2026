module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Perelmuter, "A short note on Meyers'
   theorem", arXiv:2608.07030, https://arxiv.org/abs/2608.07030. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.RieszTensorReflection
public import PaperLib.Analysis.HarmonicAnalysis.RieszMatrixBound

/-!
# Riesz Tensor Bounds and Triangle Inequalities for the Riesz Reflection

This module formalizes Conjecture 2, Proposition 1,
Proposition 2, and the triangle inequality bounds from Section 2 of
M. A. Perelmuter, *"A short note on Meyers' theorem"* (`arXiv:2608.07030`). Proposition 1 and all
four downstream bounds in this module are proved unconditionally under standard Lean axioms via
`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le` and
`PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound`.

Main declarations:
* `Papers.arxiv_2608_07030.proposition1_rieszTensorMatrix_bound` and
  `Papers.arxiv_2608_07030.casseseProposition41`: Proposition 1 (G. Cassese, *"Korn's
  inequality from the viewpoint of calculus of variations"*, `arXiv:2603.22431`, Proposition 4.1),
  proved unconditionally under standard Lean axioms via
  `PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le` and
  `PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound`.
* `Papers.arxiv_2608_07030.IwaniecSbordoneConjecture91`: Conjecture 2 (Iwaniec--Sbordone 2001,
  Conjecture 9.1).
* `Papers.arxiv_2608_07030.proposition2_rieszTensorVector_bound`: Proposition 2, restricting the
  matrix Riesz tensor operator to the invariant subspace of matrices with a single nonzero column
  to deduce $\|\mathcal{R} \otimes \mathcal{R}\|_{p,p} \le p^* - 1$.
* `Papers.arxiv_2608_07030.rieszTensorVectorComplex_bound`: two-column isometric embedding of
  $\mathbb{C}^d$ into $\mathbb{R}^{d \times d}$ for $d \ge 2$, transferring the same sharp bound
  $\|(\mathcal{R} \otimes \mathcal{R})_{\mathbb{C}}\|_{p,p} \le p^* - 1$ to the complex vector
  operator without norm loss.
* `Papers.arxiv_2608_07030.rieszReflectionComplex_triangle_bound` and
  `Papers.arxiv_2608_07030.rieszReflection_triangle_bound`: the triangle inequality bounds
  $\|\mathbf{T}_{\mathbb{C}}\|_{p,p} \le 2 p^* - 1$ and $\|\mathbf{T}\|_{p,p} \le 2 p^* - 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07030

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Proposition 1 and Conjecture 2 -/

/-- **Proposition 1** of Perelmuter's note (`MeyersImprove.tex`), quoting
G. Cassese, *"Korn's inequality from the viewpoint of calculus of variations"*, `arXiv:2603.22431`,
Proposition 4.1: for $d \ge 2$ and $1 < p < \infty$, the matrix Riesz tensor operator satisfies
$\|(\mathcal{R} \otimes \mathcal{R})_{M_d}\|_{L^p \to L^p} \le p^* - 1$.

Proved unconditionally under standard Lean axioms via
`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`. -/
theorem proposition1_rieszTensorMatrix_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top‖ ≤
      MeasureTheory.conjugateMax p.toReal - 1 :=
  PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le d hd p hp hp_top

/-- **Proposition 1** packaged as
`MeasureTheory.RieszTensorMatrixSharpBound`, proved unconditionally under standard Lean axioms via
`PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound` (and
`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`). -/
theorem casseseProposition41 (d : ℕ) (hd : 2 ≤ d) :
    MeasureTheory.RieszTensorMatrixSharpBound d hd :=
  PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound d hd

/-- **Conjecture 2** of Perelmuter's note (`MeyersImprove.tex`), quoting
T. Iwaniec and C. Sbordone, *"Quasiharmonic fields"*, Ann. Inst. H. Poincaré Anal. Non Linéaire
**18** (2001), Conjecture 9.1: for every dimension $d \ge 2$ and every $1 < p < \infty$,
$\|\mathbf{T}\|_{p,p} = p^* - 1$. -/
abbrev IwaniecSbordoneConjecture91 : Prop :=
  MeasureTheory.IwaniecSbordoneConjecture91

/-! ### Private column embeddings and $L^p$ intertwining helpers -/

/-- The first column index $0 \in \mathrm{Fin}\, d$ when $d \ge 2$. -/
private def col0 (d : ℕ) (hd : 2 ≤ d) : Fin d :=
  ⟨0, by omega⟩

/-- The second column index $1 \in \mathrm{Fin}\, d$ when $d \ge 2$. -/
private def col1 (d : ℕ) (hd : 2 ≤ d) : Fin d :=
  ⟨1, by omega⟩

private theorem col0_ne_col1 (d : ℕ) (hd : 2 ≤ d) : col0 d hd ≠ col1 d hd := by
  intro h
  have hval := congrArg Fin.val h
  simp [col0, col1] at hval

private theorem coeFn_compLpL {α E₁ E₂ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E₁ →L[𝕜] E₂) (f : Lp E₁ p μ) :
    (T.compLpL p μ f : α → E₂) =ᵐ[μ] fun x ↦ T (f x) :=
  T.coeFn_compLp f

private theorem coeFn_compLpL_proj {α 𝕜 ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i : ι) (F : Lp (EuclideanSpace 𝕜 ι) p μ) :
    ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ F : α → 𝕜) =ᵐ[μ]
      fun x ↦ F x i :=
  coeFn_compLpL p (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) F

private theorem norm_compLpL_of_linearIsometry {α E₁ E₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E₁ →ₗᵢ[ℝ] E₂) (F : Lp E₁ p μ) :
    ‖T.toContinuousLinearMap.compLpL p μ F‖ = ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine (eLpNorm_congr_ae (coeFn_compLpL p T.toContinuousLinearMap F)).trans ?_
  exact eLpNorm_congr_norm_ae
    (T.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F))
    (Lp.aestronglyMeasurable F)
    (ae_of_all μ fun x ↦ T.norm_map (F x))

/-- Linear isometry embedding $\mathbb{R}^d$ into the first column of $\mathbb{R}^{d \times d}$
equipped with the Frobenius norm. -/
private def firstColIso (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun v := WithLp.toLp 2 fun q : Fin d × Fin d ↦ if q.2 = col0 d hd then v q.1 else 0
  map_add' u v := by
    ext ⟨i, l⟩
    change (if l = col0 d hd then (u + v) i else 0) =
      (if l = col0 d hd then u i else 0) + (if l = col0 d hd then v i else 0)
    split_ifs <;> simp
  map_smul' r v := by
    ext ⟨i, l⟩
    change (if l = col0 d hd then (r • v) i else 0) =
      r • (if l = col0 d hd then v i else 0)
    split_ifs <;> simp
  norm_map' v := by
    let fv : EuclideanSpace ℝ (Fin d × Fin d) :=
      WithLp.toLp 2 fun q : Fin d × Fin d ↦ if q.2 = col0 d hd then v q.1 else 0
    change ‖fv‖ = ‖v‖
    have hsq : ‖fv‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (col0 d hd)]
      · simp [fv]
      · intro l _ hl
        simp [fv, hl]
      · intro h
        exact absurd (Finset.mem_univ (col0 d hd)) h
    nlinarith [norm_nonneg fv, norm_nonneg v]

private theorem firstColIso_apply (d : ℕ) (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (i l : Fin d) :
    firstColIso d hd v (i, l) = if l = col0 d hd then v i else 0 := by
  rfl

/-- $L^p$-lifted isometric embedding placing a vector field into the first column of a matrix
field. -/
private def firstColLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (firstColIso d hd).toContinuousLinearMap.compLpL p volume

private theorem coeFn_firstColLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (firstColLp d hd p F :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume]
      fun x ↦ firstColIso d hd (F x) :=
  coeFn_compLpL p (firstColIso d hd).toContinuousLinearMap F

private theorem norm_firstColLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖firstColLp d hd p F‖ = ‖F‖ :=
  norm_compLpL_of_linearIsometry p (firstColIso d hd) F

private theorem proj_firstColLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j l : Fin d) :
    (EuclideanSpace.proj (j, l) : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
      (firstColLp d hd p F) =
      if l = col0 d hd then
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F
      else 0 := by
  apply Lp.ext
  by_cases hl : l = col0 d hd
  · simp only [hl, ↓reduceIte]
    filter_upwards [coeFn_compLpL_proj p (j, col0 d hd) (firstColLp d hd p F),
      coeFn_firstColLp d hd p F, coeFn_compLpL_proj p j F] with x h₁ h₂ h₃
    rw [h₁, h₂, firstColIso_apply, h₃]
    simp
  · simp only [hl, ↓reduceIte]
    filter_upwards [coeFn_compLpL_proj p (j, l) (firstColLp d hd p F),
      coeFn_firstColLp d hd p F,
      Lp.coeFn_zero ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x h₁ h₂ h₃
    rw [h₁, h₂, firstColIso_apply, h₃, Pi.zero_apply]
    simp [hl]

/-- The single-column subspace is invariant under `rieszTensorMatrixLp`, and `firstColLp`
intertwines `rieszTensorVectorLp` with `rieszTensorMatrixLp`. -/
private theorem rieszTensorMatrixLp_firstColLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    rieszTensorMatrixLp d hd p hp hp_top (firstColLp d hd p F) =
      firstColLp d hd p (rieszTensorVectorLp d hd p hp hp_top F) := by
  have : NeZero d := ⟨by omega⟩
  apply Lp.ext
  have hcoord : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ q : Fin d × Fin d,
        (rieszTensorMatrixLp d hd p hp hp_top (firstColLp d hd p F) x) q =
        (firstColLp d hd p (rieszTensorVectorLp d hd p hp hp_top F) x) q :=
    ae_all_iff.2 fun ⟨i, l⟩ ↦ by
      by_cases hl : l = col0 d hd
      · subst hl
        filter_upwards [rieszTensorMatrixLp_coord_ae d hd p hp hp_top (firstColLp d hd p F)
            i (col0 d hd),
          coeFn_firstColLp d hd p (rieszTensorVectorLp d hd p hp hp_top F),
          rieszTensorVectorLp_coord_ae d hd p hp hp_top F i] with x h₁ h₂ h₃
        rw [h₁, h₂, firstColIso_apply, h₃]
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [proj_firstColLp d hd p F j (col0 d hd)]
        simp only [↓reduceIte]
      · filter_upwards [rieszTensorMatrixLp_coord_ae d hd p hp hp_top (firstColLp d hd p F) i l,
          coeFn_firstColLp d hd p (rieszTensorVectorLp d hd p hp hp_top F),
          Lp.coeFn_zero ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x h₁ h₂ h₃
        rw [h₁, h₂, firstColIso_apply]
        simp only [hl, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [proj_firstColLp d hd p F j l]
        simp only [hl, ↓reduceIte, map_zero, h₃, Pi.zero_apply]
  filter_upwards [hcoord] with x hx
  ext q
  exact hx q

/-- Real-linear isometry embedding $\mathbb{C}^d$ into columns $0$ and $1$ of
$\mathbb{R}^{d \times d}$ (real parts in column $0$, imaginary parts in column $1$) for $d \ge 2$.
-/
private def twoColComplexIso (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℂ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun w := WithLp.toLp 2 fun q : Fin d × Fin d ↦
    if q.2 = col0 d hd then (w q.1).re
    else if q.2 = col1 d hd then (w q.1).im
    else 0
  map_add' u v := by
    ext ⟨i, l⟩
    change (if l = col0 d hd then ((u + v) i).re
        else if l = col1 d hd then ((u + v) i).im else 0) =
      (if l = col0 d hd then (u i).re else if l = col1 d hd then (u i).im else 0) +
      (if l = col0 d hd then (v i).re else if l = col1 d hd then (v i).im else 0)
    split_ifs <;> simp
  map_smul' r w := by
    ext ⟨i, l⟩
    change (if l = col0 d hd then ((r • w) i).re
        else if l = col1 d hd then ((r • w) i).im else 0) =
      r • (if l = col0 d hd then (w i).re else if l = col1 d hd then (w i).im else 0)
    split_ifs <;> simp [Complex.real_smul]
  norm_map' w := by
    let fw : EuclideanSpace ℝ (Fin d × Fin d) := WithLp.toLp 2 fun q : Fin d × Fin d ↦
      if q.2 = col0 d hd then (w q.1).re
      else if q.2 = col1 d hd then (w q.1).im
      else 0
    change ‖fw‖ = ‖w‖
    have hsq : ‖fw‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : col0 d hd ≠ col1 d hd := col0_ne_col1 d hd
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (col0 d hd))]
      have h1mem : col1 d hd ∈ Finset.univ.erase (col0 d hd) :=
        Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest : ∑ l ∈ (Finset.univ.erase (col0 d hd)).erase (col1 d hd),
          ‖fw (i, l)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl1 : l ≠ col1 d hd := (Finset.mem_erase.1 hl).1
        have hl0 : l ≠ col0 d hd := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
        simp [fw, hl0, hl1]
      rw [hrest, add_zero]
      have h0 : ‖fw (i, col0 d hd)‖ ^ 2 = (w i).re ^ 2 := by
        simp [fw]
      have h1 : ‖fw (i, col1 d hd)‖ ^ 2 = (w i).im ^ 2 := by
        simp [fw, hne.symm]
      rw [h0, h1, Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg fw, norm_nonneg w]

private theorem twoColComplexIso_apply (d : ℕ) (hd : 2 ≤ d) (w : EuclideanSpace ℂ (Fin d))
    (i l : Fin d) :
    twoColComplexIso d hd w (i, l) =
      if l = col0 d hd then (w i).re
      else if l = col1 d hd then (w i).im
      else 0 := by
  rfl

/-- $L^p$-lifted isometric embedding placing real and imaginary parts of a complex vector field
into columns $0$ and $1$ of a real matrix field. -/
private def twoColComplexLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (twoColComplexIso d hd).toContinuousLinearMap.compLpL p volume

private theorem coeFn_twoColComplexLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (twoColComplexLp d hd p F :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume]
      fun x ↦ twoColComplexIso d hd (F x) :=
  coeFn_compLpL p (twoColComplexIso d hd).toContinuousLinearMap F

private theorem norm_twoColComplexLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖twoColComplexLp d hd p F‖ = ‖F‖ :=
  norm_compLpL_of_linearIsometry p (twoColComplexIso d hd) F

private theorem proj_twoColComplexLp_col0 (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) :
    (EuclideanSpace.proj (j, col0 d hd) : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
      (twoColComplexLp d hd p F) =
      Complex.reCLM.compLpL p volume
        ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F) := by
  apply Lp.ext
  filter_upwards [coeFn_compLpL_proj p (j, col0 d hd) (twoColComplexLp d hd p F),
    coeFn_twoColComplexLp d hd p F,
    coeFn_compLpL p Complex.reCLM
      ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F),
    coeFn_compLpL_proj p j F] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, twoColComplexIso_apply, h₃, Complex.reCLM_apply, h₄]
  simp

private theorem proj_twoColComplexLp_col1 (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) :
    (EuclideanSpace.proj (j, col1 d hd) : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
      (twoColComplexLp d hd p F) =
      Complex.imCLM.compLpL p volume
        ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F) := by
  have hne : col1 d hd ≠ col0 d hd := (col0_ne_col1 d hd).symm
  apply Lp.ext
  filter_upwards [coeFn_compLpL_proj p (j, col1 d hd) (twoColComplexLp d hd p F),
    coeFn_twoColComplexLp d hd p F,
    coeFn_compLpL p Complex.imCLM
      ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F),
    coeFn_compLpL_proj p j F] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, twoColComplexIso_apply, h₃, Complex.imCLM_apply, h₄]
  simp [hne]

private theorem proj_twoColComplexLp_other (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j l : Fin d) (hl0 : l ≠ col0 d hd) (hl1 : l ≠ col1 d hd) :
    (EuclideanSpace.proj (j, l) : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
      (twoColComplexLp d hd p F) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_compLpL_proj p (j, l) (twoColComplexLp d hd p F),
    coeFn_twoColComplexLp d hd p F,
    Lp.coeFn_zero ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x h₁ h₂ h₃
  rw [h₁, h₂, twoColComplexIso_apply, h₃, Pi.zero_apply]
  simp [hl0, hl1]

private theorem rieszTransformLp_split {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (v : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    rieszTransformLp ℂ v p hp hp_top f =
      Complex.ofRealCLM.compLpL p volume
          (rieszTransformRealLp v p hp hp_top (Complex.reCLM.compLpL p volume f)) +
        Complex.I • Complex.ofRealCLM.compLpL p volume
          (rieszTransformRealLp v p hp hp_top (Complex.imCLM.compLpL p volume f)) := by
  have hdecomp : f =
      Complex.ofRealCLM.compLpL p volume (Complex.reCLM.compLpL p volume f) +
        Complex.I • Complex.ofRealCLM.compLpL p volume (Complex.imCLM.compLpL p volume f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
        (Complex.ofRealCLM.compLpL p volume (Complex.reCLM.compLpL p volume f))
        (Complex.I • Complex.ofRealCLM.compLpL p volume (Complex.imCLM.compLpL p volume f)),
      Lp.coeFn_smul Complex.I
        (Complex.ofRealCLM.compLpL p volume (Complex.imCLM.compLpL p volume f)),
      coeFn_compLpL p Complex.ofRealCLM (Complex.reCLM.compLpL p volume f),
      coeFn_compLpL p Complex.ofRealCLM (Complex.imCLM.compLpL p volume f),
      coeFn_compLpL p Complex.reCLM f,
      coeFn_compLpL p Complex.imCLM f] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, h₅, h₆, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, ← compLpL_ofReal_rieszTransformRealLp,
    ← compLpL_ofReal_rieszTransformRealLp]

private theorem re_rieszTransformLp {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (v : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Complex.reCLM.compLpL p volume (rieszTransformLp ℂ v p hp hp_top f) =
      rieszTransformRealLp v p hp hp_top (Complex.reCLM.compLpL p volume f) := by
  rw [rieszTransformLp_split v p hp hp_top f]
  apply Lp.ext
  set u := rieszTransformRealLp v p hp hp_top (Complex.reCLM.compLpL p volume f)
  set w := rieszTransformRealLp v p hp hp_top (Complex.imCLM.compLpL p volume f)
  filter_upwards [coeFn_compLpL p Complex.reCLM
      (Complex.ofRealCLM.compLpL p volume u + Complex.I • Complex.ofRealCLM.compLpL p volume w),
    Lp.coeFn_add (Complex.ofRealCLM.compLpL p volume u)
      (Complex.I • Complex.ofRealCLM.compLpL p volume w),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL p volume w),
    coeFn_compLpL p Complex.ofRealCLM u,
    coeFn_compLpL p Complex.ofRealCLM w] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Complex.reCLM_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  simp

private theorem im_rieszTransformLp {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (v : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Complex.imCLM.compLpL p volume (rieszTransformLp ℂ v p hp hp_top f) =
      rieszTransformRealLp v p hp hp_top (Complex.imCLM.compLpL p volume f) := by
  rw [rieszTransformLp_split v p hp hp_top f]
  apply Lp.ext
  set u := rieszTransformRealLp v p hp hp_top (Complex.reCLM.compLpL p volume f)
  set w := rieszTransformRealLp v p hp hp_top (Complex.imCLM.compLpL p volume f)
  filter_upwards [coeFn_compLpL p Complex.imCLM
      (Complex.ofRealCLM.compLpL p volume u + Complex.I • Complex.ofRealCLM.compLpL p volume w),
    Lp.coeFn_add (Complex.ofRealCLM.compLpL p volume u)
      (Complex.I • Complex.ofRealCLM.compLpL p volume w),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL p volume w),
    coeFn_compLpL p Complex.ofRealCLM u,
    coeFn_compLpL p Complex.ofRealCLM w] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Complex.imCLM_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  simp

/-- The two-column embedding intertwines `rieszTensorVectorComplexLp` with
`rieszTensorMatrixLp`. -/
private theorem rieszTensorMatrixLp_twoColComplexLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    rieszTensorMatrixLp d hd p hp hp_top (twoColComplexLp d hd p F) =
      twoColComplexLp d hd p (rieszTensorVectorComplexLp d hd p hp hp_top F) := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  apply Lp.ext
  have hcoord : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ q : Fin d × Fin d,
        (rieszTensorMatrixLp d hd p hp hp_top (twoColComplexLp d hd p F) x) q =
        (twoColComplexLp d hd p (rieszTensorVectorComplexLp d hd p hp hp_top F) x) q :=
    ae_all_iff.2 fun ⟨i, l⟩ ↦ by
      by_cases hl0 : l = col0 d hd
      · subst hl0
        have hterm : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
            ∀ j : Fin d,
              rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
                (rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                  ((EuclideanSpace.proj (j, col0 d hd) :
                    EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
                    (twoColComplexLp d hd p F))) x =
              (rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
                (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                  ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume
                    F)) x).re :=
          ae_all_iff.2 fun j ↦ by
            rw [proj_twoColComplexLp_col0, ← re_rieszTransformLp, ← re_rieszTransformLp]
            filter_upwards [coeFn_compLpL p Complex.reCLM _] with x hx
            simpa [Complex.reCLM_apply] using hx
        filter_upwards [rieszTensorMatrixLp_coord_ae d hd p hp hp_top (twoColComplexLp d hd p F)
            i (col0 d hd),
          coeFn_twoColComplexLp d hd p (rieszTensorVectorComplexLp d hd p hp hp_top F),
          rieszTensorVectorComplexLp_coord_ae d hd p hp hp_top F i,
          hterm] with x h₁ h₂ h₃ h₄
        rw [h₁, h₂, twoColComplexIso_apply]
        simp only [↓reduceIte, h₃, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ h₄ j
      · by_cases hl1 : l = col1 d hd
        · subst hl1
          have hterm : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
              ∀ j : Fin d,
                rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
                  (rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                    ((EuclideanSpace.proj (j, col1 d hd) :
                      EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
                      (twoColComplexLp d hd p F))) x =
                (rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
                  (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                    ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume
                      F)) x).im :=
            ae_all_iff.2 fun j ↦ by
              rw [proj_twoColComplexLp_col1, ← im_rieszTransformLp, ← im_rieszTransformLp]
              filter_upwards [coeFn_compLpL p Complex.imCLM _] with x hx
              simpa [Complex.imCLM_apply] using hx
          filter_upwards [rieszTensorMatrixLp_coord_ae d hd p hp hp_top (twoColComplexLp d hd p F)
              i (col1 d hd),
            coeFn_twoColComplexLp d hd p (rieszTensorVectorComplexLp d hd p hp hp_top F),
            rieszTensorVectorComplexLp_coord_ae d hd p hp hp_top F i,
            hterm] with x h₁ h₂ h₃ h₄
          rw [h₁, h₂, twoColComplexIso_apply]
          simp only [hl0, ↓reduceIte, h₃, Complex.im_sum]
          exact Finset.sum_congr rfl fun j _ ↦ h₄ j
        · filter_upwards [rieszTensorMatrixLp_coord_ae d hd p hp hp_top (twoColComplexLp d hd p F)
              i l,
            coeFn_twoColComplexLp d hd p (rieszTensorVectorComplexLp d hd p hp hp_top F),
            Lp.coeFn_zero ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x h₁ h₂ h₃
          rw [h₁, h₂, twoColComplexIso_apply]
          simp only [hl0, hl1, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [proj_twoColComplexLp_other d hd p F j l hl0 hl1, map_zero, map_zero, h₃,
            Pi.zero_apply]
  filter_upwards [hcoord] with x hx
  ext q
  exact hx q

/-! ### Proposition 2, complex two-column bound, and triangle inequalities -/

/-- **Proposition 2** of Perelmuter's note (`MeyersImprove.tex`):
restricting the matrix Riesz tensor operator to the invariant one-column subspace yields
$\|\mathcal{R} \otimes \mathcal{R}\|_{L^p(\mathbb{R}^d, \mathbb{R}^d)} \le p^* - 1$ for all
$d \ge 2$ and $1 < p < \infty$, proved unconditionally under standard Lean axioms from Proposition 1
(`proposition1_rieszTensorMatrix_bound` /
`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`). -/
theorem proposition2_rieszTensorVector_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszTensorVectorLp d hd p hp hp_top‖ ≤
      MeasureTheory.conjugateMax p.toReal - 1 := by
  have hM : ‖rieszTensorMatrixLp d hd p hp hp_top‖ ≤ conjugateMax p.toReal - 1 :=
    proposition1_rieszTensorMatrix_bound d hd p hp hp_top
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) hM) fun F ↦ ?_
  calc
    ‖rieszTensorVectorLp d hd p hp hp_top F‖
        = ‖firstColLp d hd p (rieszTensorVectorLp d hd p hp hp_top F)‖ :=
          (norm_firstColLp d hd p _).symm
    _ = ‖rieszTensorMatrixLp d hd p hp hp_top (firstColLp d hd p F)‖ := by
          rw [rieszTensorMatrixLp_firstColLp]
    _ ≤ ‖rieszTensorMatrixLp d hd p hp hp_top‖ * ‖firstColLp d hd p F‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖rieszTensorMatrixLp d hd p hp hp_top‖ * ‖F‖ := by
          rw [norm_firstColLp]
    _ ≤ (conjugateMax p.toReal - 1) * ‖F‖ := by
          gcongr

/-- Two-column complex embedding bound: for $d \ge 2$, placing real and imaginary parts into two
distinct columns of $\mathbb{R}^{d \times d}$ transfers Proposition 1
(`proposition1_rieszTensorMatrix_bound` /
`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`) unconditionally under standard Lean
axioms and without norm loss to the complex vector Riesz tensor operator:
$\|(\mathcal{R} \otimes \mathcal{R})_{\mathbb{C}}\|_{L^p(\mathbb{R}^d, \mathbb{C}^d)} \le p^* - 1$.
-/
theorem rieszTensorVectorComplex_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszTensorVectorComplexLp d hd p hp hp_top‖ ≤
      MeasureTheory.conjugateMax p.toReal - 1 := by
  have hM : ‖rieszTensorMatrixLp d hd p hp hp_top‖ ≤ conjugateMax p.toReal - 1 :=
    proposition1_rieszTensorMatrix_bound d hd p hp hp_top
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) hM) fun F ↦ ?_
  calc
    ‖rieszTensorVectorComplexLp d hd p hp hp_top F‖
        = ‖twoColComplexLp d hd p (rieszTensorVectorComplexLp d hd p hp hp_top F)‖ :=
          (norm_twoColComplexLp d hd p _).symm
    _ = ‖rieszTensorMatrixLp d hd p hp hp_top (twoColComplexLp d hd p F)‖ := by
          rw [rieszTensorMatrixLp_twoColComplexLp]
    _ ≤ ‖rieszTensorMatrixLp d hd p hp hp_top‖ * ‖twoColComplexLp d hd p F‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖rieszTensorMatrixLp d hd p hp hp_top‖ * ‖F‖ := by
          rw [norm_twoColComplexLp]
    _ ≤ (conjugateMax p.toReal - 1) * ‖F‖ := by
          gcongr

/-- Triangle inequality bound for the complex Riesz reflection operator
$\mathbf{T}_{\mathbb{C}} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})_{\mathbb{C}}$:
$\|\mathbf{T}_{\mathbb{C}}\|_{L^p(\mathbb{R}^d, \mathbb{C}^d)} \le 2 p^* - 1$, proved
unconditionally under standard Lean axioms from `rieszTensorVectorComplex_bound` (and hence
Proposition 1 via `PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`). -/
theorem rieszReflectionComplex_triangle_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionComplexLp d hd p hp hp_top‖ ≤
      2 * MeasureTheory.conjugateMax p.toReal - 1 := by
  rw [rieszReflectionComplexLp_def]
  have hbound := rieszTensorVectorComplex_bound d hd p hp hp_top
  calc
    ‖ContinuousLinearMap.id ℂ _ + (2 : ℂ) • rieszTensorVectorComplexLp d hd p hp hp_top‖
        ≤ ‖ContinuousLinearMap.id ℂ
            (Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ +
          ‖(2 : ℂ) • rieszTensorVectorComplexLp d hd p hp hp_top‖ := norm_add_le _ _
    _ ≤ 1 + ‖(2 : ℂ)‖ * ‖rieszTensorVectorComplexLp d hd p hp hp_top‖ := by
          rw [norm_smul]
          gcongr
          exact ContinuousLinearMap.norm_id_le
    _ = 1 + 2 * ‖rieszTensorVectorComplexLp d hd p hp hp_top‖ := by
          simp
    _ ≤ 1 + 2 * (conjugateMax p.toReal - 1) := by
          linarith
    _ = 2 * conjugateMax p.toReal - 1 := by
          ring

/-- Triangle inequality bound for the real Riesz reflection operator
$\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$ (Section 2 of `MeyersImprove.tex`):
$\|\mathbf{T}\|_{p,p} \le 2 p^* - 1$, proved unconditionally under standard Lean axioms from
`proposition2_rieszTensorVector_bound` (and hence Proposition 1 via
`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`). -/
theorem rieszReflection_triangle_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ ≤
      2 * MeasureTheory.conjugateMax p.toReal - 1 := by
  rw [rieszReflectionLp_def]
  have hbound := proposition2_rieszTensorVector_bound d hd p hp hp_top
  calc
    ‖ContinuousLinearMap.id ℝ _ + (2 : ℝ) • rieszTensorVectorLp d hd p hp hp_top‖
        ≤ ‖ContinuousLinearMap.id ℝ
            (Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ +
          ‖(2 : ℝ) • rieszTensorVectorLp d hd p hp hp_top‖ := norm_add_le _ _
    _ ≤ 1 + ‖(2 : ℝ)‖ * ‖rieszTensorVectorLp d hd p hp hp_top‖ := by
          rw [norm_smul]
          gcongr
          exact ContinuousLinearMap.norm_id_le
    _ = 1 + 2 * ‖rieszTensorVectorLp d hd p hp hp_top‖ := by
          simp
    _ ≤ 1 + 2 * (conjugateMax p.toReal - 1) := by
          linarith
    _ = 2 * conjugateMax p.toReal - 1 := by
          ring

end Papers.arxiv_2608_07030

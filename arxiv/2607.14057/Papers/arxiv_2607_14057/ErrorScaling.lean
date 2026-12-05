module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.Approx
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Error Scaling and Rescaled Saddle-Point Systems (`arXiv:2607.14057`, Section 5)

This module formalizes the radially rescaled stencil analysis from Section 5 of
*"Adaptivity in Local Kernel Based Methods for Approximating Solutions to the Poisson Equation"*
(`arXiv:2607.14057`):

1. **Rescaled stencils and basis scaling**: `rescaledStencil`, monomial scaling
   `shiftedMonomial_rescaledStencil`, odd-order cardinal basis scale invariance
   `cardinalBasis_rescaledStencil`, and spacing homogeneity `stencilMinPosSpacing_rescaledStencil`.
2. **Derivative scaling and Iske Lemma 3.2**: exact scaling of `partialDeriv` and `linearDiffOp`
   on cardinal basis functions (`partialDeriv_cardinalBasis_rescaledStencil`,
   `linearDiffOp_cardinalBasis_rescaledStencil`), together with the explicit bound
   `iske_cardinalBasis_op_bound` and asymptotic rate `O(h^{-|\boldsymbol{\alpha}_{k,*}|})`
   (`iske_cardinalBasis_op_isBigO`).
3. **Truncation residual scaling**: sum expansion `globalTruncationVec_eq_sum`, local and global
   explicit bounds and `O(h^{m + 1 - |\boldsymbol{\alpha}_{k,*}|})` asymptotics on `𝓝[>] 0`
   (`localTruncationErr_rescaled_bound`, `localTruncationErr_rescaled_isBigO`,
   `globalTruncationVec_rescaled_bound`, `globalTruncationVec_rescaled_isBigO`).
4. **Rescaled saddle-point system (Remark 2)**: polynomial scaling matrix `polyScaleMatrix`
   ($H_{k,n,m}$), preconditioned saddle matrix `rescaledSaddleMatrix` ($\tilde{S}_{k,n,m}$),
   independence of $h$ (`rescaledSaddleMatrix_eq_unscaled`), equivalence with the unscaled system
   (`weightRelationshipScaled_iff`), and application to the
   operator-applied cardinal weights (`cardinalRelationship_linearDiffOp_rescaled`).
5. **Row-preconditioned residual scaling (Section 5.2)**: explicit bound and `O(h^{m+1})` decay
   for $[G_n \mathbf{r}_{n,m}]_k$ (`rowScale_truncation_bound`, `rowScale_truncation_isBigO`) and
   $O(1)$ boundedness of the preconditioned matrix $G_n D_{n,m}$
   (`rowScale_globalCollocMatrix_bound`, `rowScale_globalCollocMatrix_isBigO`).

## Main declarations

* `Papers.arxiv_2607_14057.rescaledStencil`, `shiftedMonomial_rescaledStencil`,
  `cardinalBasis_rescaledStencil`, `stencilMinPosSpacing_rescaledStencil`.
* `Papers.arxiv_2607_14057.partialDeriv_cardinalBasis_rescaledStencil`,
  `linearDiffOp_cardinalBasis_rescaledStencil`, `iske_cardinalBasis_op_bound`,
  `iske_cardinalBasis_op_isBigO`.
* `Papers.arxiv_2607_14057.localTruncationErr`, `globalTruncationVec_eq_sum`,
  `localTruncationErr_rescaled_bound`, `localTruncationErr_rescaled_isBigO`,
  `globalTruncationVec_rescaled_bound`, `globalTruncationVec_rescaled_isBigO`.
* `Papers.arxiv_2607_14057.polyScaleMatrix`, `rescaledSaddleMatrix`,
  `rescaledSaddleMatrix_eq_unscaled`, `weightRelationshipScaled_iff`.
* `Papers.arxiv_2607_14057.rowScale_truncation_bound`, `rowScale_truncation_isBigO`,
  `rowScale_globalCollocMatrix_bound`, `rowScale_globalCollocMatrix_isBigO`.

## Source correspondence

* `main.tex` (`\label{sec:ErrorApprox}`, L385–558).
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric Asymptotics
open scoped Matrix Topology ContDiff

/-! ### 1. Rescaled Stencils, Basis Scaling, and Characteristic Spacings -/

section RescaledStencil

/-- Radially rescaled stencil $\mathbf{x}_{k,j}(h) = \mathbf{x}_k + h \mathbf{v}_j$ with fixed
direction family `v` and scale parameter `h`. -/
def rescaledStencil {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ xCenter + h • v j

/-- Definitional formula for `rescaledStencil`. -/
theorem rescaledStencil_def {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    rescaledStencil xCenter v h = fun j ↦ xCenter + h • v j := by
  rfl

/-- Pointwise evaluation formula for `rescaledStencil`. -/
@[simp, grind =]
theorem rescaledStencil_apply {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) (j : Fin n) :
    rescaledStencil xCenter v h j = xCenter + h • v j := by
  rfl

/-- Membership of the stencil center in the range of a nonzero-scaled stencil is equivalent to
`0 ∈ Set.range v`. -/
theorem mem_range_rescaledStencil_iff {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    xCenter ∈ Set.range (rescaledStencil xCenter v h) ↔
      (0 : EuclideanSpace ℝ (Fin d)) ∈ Set.range v := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hs : h • v j = 0 := by simpa [rescaledStencil_apply] using congrArg (· - xCenter) hj
    exact (smul_eq_zero.mp hs).resolve_left hh
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [rescaledStencil_apply, hj]⟩

/-- Absence of the stencil center from the range of a nonzero-scaled stencil is equivalent to
`0 ∉ Set.range v`. -/
theorem not_mem_range_rescaledStencil_iff {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    xCenter ∉ Set.range (rescaledStencil xCenter v h) ↔
      (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v :=
  not_congr (mem_range_rescaledStencil_iff xCenter v hh)

/-- Monomial homogeneity under radial translation:
$((\mathbf{x}_k + h \mathbf{w}) - \mathbf{x}_k)^{\boldsymbol{\alpha}} =
h^{|\boldsymbol{\alpha}|} \mathbf{w}^{\boldsymbol{\alpha}}$. -/
theorem shiftedMonomial_add_smul {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (h : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    shiftedMonomial xCenter α (xCenter + h • w) =
      h ^ multiIndexOrder α * shiftedMonomial 0 α w := by
  simp [shiftedMonomial_apply, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    multiIndexOrder_def]

/-- Exact monomial scaling on a radially rescaled stencil:
$(\mathbf{x}_{k,j}(h) - \mathbf{x}_k)^{\boldsymbol{\alpha}} =
h^{|\boldsymbol{\alpha}|} \mathbf{v}_j^{\boldsymbol{\alpha}}$. -/
theorem shiftedMonomial_rescaledStencil {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (h : ℝ) (j : Fin n) :
    shiftedMonomial xCenter α (rescaledStencil xCenter v h j) =
      h ^ multiIndexOrder α * shiftedMonomial 0 α (v j) := by
  rw [rescaledStencil_apply, shiftedMonomial_add_smul]

/-- Invertibility of the translated PHS saddle-point matrix is preserved under positive radial
rescaling for odd polyharmonic order `ρ`. -/
theorem isUnit_phsSaddleMatrix_rescaledStencil {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) :
    IsUnit (RadialBasis.phsSaddleMatrix d ρ m
        (fun i ↦ rescaledStencil xCenter v h i - xCenter)) ↔
      IsUnit (RadialBasis.phsSaddleMatrix d ρ m v) := by
  have hsub : (fun i ↦ rescaledStencil xCenter v h i - xCenter) = fun i ↦ h • v i := by
    ext i j
    simp [rescaledStencil_apply]
  rw [hsub]
  exact RadialBasis.isUnit_phsSaddleMatrix_smul_of_odd hρ hh

/-- Invertibility of `shiftedSaddleMatrix` on a positively rescaled stencil reduces to the
unscaled `phsSaddleMatrix` for `v`. -/
theorem isUnit_shiftedSaddleMatrix_rescaledStencil_iff {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) :
    IsUnit (shiftedSaddleMatrix d ρ m xCenter (rescaledStencil xCenter v h)) ↔
      IsUnit (RadialBasis.phsSaddleMatrix d ρ m v) := by
  let e := Equiv.sumCongr (Equiv.refl (Fin n)) (gradedMultiIndexEquiv d m)
  rw [shiftedSaddleMatrix_eq_reindex, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_submatrix_equiv_self e, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_phsSaddleMatrix_rescaledStencil hρ xCenter v hh

/-- Exact scale-invariance of the odd-order cardinal basis on a radially rescaled stencil:
$\psi_{k,n,m,j}^{(h)}(\mathbf{x}) = \psi_{0,v,j}(h^{-1}(\mathbf{x} - \mathbf{x}_k))$. -/
theorem cardinalBasis_rescaledStencil {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v)) {h : ℝ} (hh : 0 < h)
    (j : Fin n) (z : EuclideanSpace ℝ (Fin d)) :
    cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j z =
      cardinalBasis d ρ m 0 v j (h⁻¹ • (z - xCenter)) := by
  have hsub : (fun i ↦ rescaledStencil xCenter v h i - xCenter) = fun i ↦ h • v i := by
    ext i a
    simp [rescaledStencil_apply]
  have hvsub : (fun i ↦ v i - (0 : EuclideanSpace ℝ (Fin d))) = v := by
    ext i a
    simp
  rw [cardinalBasis_def, hsub, cardinalBasis_def, hvsub, sub_zero]
  conv_lhs => rw [← smul_inv_smul₀ hh.ne' (z - xCenter)]
  exact RadialBasis.phsCardinalBasis_smul_of_odd hρ hunit hh j (h⁻¹ • (z - xCenter))

/-- Homogeneity of `stencilMinPosSpacing` on a positively rescaled stencil. -/
theorem stencilMinPosSpacing_rescaledStencil {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    stencilMinPosSpacing xCenter (rescaledStencil xCenter v h) =
      h * stencilMinPosSpacing 0 v := by
  rw [rescaledStencil_def]
  exact stencilMinPosSpacing_add_smul xCenter v hh

/-- Homogeneity of `stencilMaxSpacing` on a nonnegatively rescaled stencil. -/
theorem stencilMaxSpacing_rescaledStencil {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h) :
    stencilMaxSpacing xCenter (rescaledStencil xCenter v h) =
      h * stencilMaxSpacing 0 v := by
  classical
  rw [stencilMaxSpacing_def, stencilMaxSpacing_def]
  have himg : ((fun j ↦ dist xCenter (rescaledStencil xCenter v h j)) '' Set.univ) =
      (fun t : ℝ ↦ h * t) '' ((fun j ↦ dist (0 : EuclideanSpace ℝ (Fin d)) (v j)) '' Set.univ) := by
    ext r
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨dist (0 : EuclideanSpace ℝ (Fin d)) (v j), ⟨j, rfl⟩, ?_⟩
      simp [rescaledStencil_apply, dist_eq_norm, norm_smul, Real.norm_of_nonneg hh]
    · rintro ⟨t, ⟨j, rfl⟩, rfl⟩
      refine ⟨j, ?_⟩
      simp [rescaledStencil_apply, dist_eq_norm, norm_smul, Real.norm_of_nonneg hh]
  rw [himg]
  let T : Set ℝ := (fun j ↦ dist (0 : EuclideanSpace ℝ (Fin d)) (v j)) '' Set.univ
  rcases isEmpty_or_nonempty (Fin n) with h0 | hne
  · have hT : T = ∅ := by
      simp [T, Set.eq_empty_iff_forall_notMem]
    change sSup ((fun t : ℝ ↦ h * t) '' T) = h * sSup T
    rw [hT, Set.image_empty, Real.sSup_empty, mul_zero]
  · have hfin : T.Finite := Set.finite_univ.image _
    have hTne : T.Nonempty := Set.image_nonempty.mpr Set.univ_nonempty
    let S : Finset ℝ := hfin.toFinset
    have hSne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hTne
      exact ⟨t, hfin.mem_toFinset.mpr ht⟩
    have hsSup_eq : sSup T = S.max' hSne := by
      refine le_antisymm (csSup_le hTne fun x hx ↦ S.le_max' x (hfin.mem_toFinset.mpr hx)) ?_
      exact le_csSup hfin.bddAbove (hfin.mem_toFinset.mp (S.max'_mem hSne))
    have hmem_sSup : sSup T ∈ T := by
      rw [hsSup_eq]
      exact hfin.mem_toFinset.mp (S.max'_mem hSne)
    refine le_antisymm ?_ ?_
    · refine csSup_le (hTne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hfin.bddAbove ht) hh
    · exact le_csSup (hfin.image (fun t : ℝ ↦ h * t)).bddAbove ⟨sSup T, hmem_sSup, rfl⟩

end RescaledStencil

/-! ### 2. Cardinal Basis Derivative Scaling and Iske's Lemma 3.2 -/

section IskeLemma

private lemma iteratedFDeriv_comp_const_smul_at {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : E → F} (a : ℝ) {x : E} (hf : ContDiffAt ℝ k f (a • x)) :
    iteratedFDeriv ℝ k (fun z ↦ f (a • z)) x = a ^ k • iteratedFDeriv ℝ k f (a • x) := by
  have hk_ne : (k : WithTop ℕ∞) ≠ ∞ := by simp
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (le_refl (k : WithTop ℕ∞)) (fun h ↦ absurd h hk_ne)
  obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hfV : ContDiffOn ℝ k f V := hfU.mono hVU
  let g : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hpre_open : IsOpen (g ⁻¹' V) := hV_open.preimage g.continuous
  have hxg : g x = a • x := by simp [g]
  have hgxV : g x ∈ V := hxg ▸ hxV
  have hf_comp : ContDiffAt ℝ k (f ∘ g) x :=
    (hfV.contDiffAt (hV_open.mem_nhds hgxV)).comp x g.contDiff.contDiffAt
  have hwithin := g.iteratedFDerivWithin_comp_right hfV hV_open.uniqueDiffOn hpre_open.uniqueDiffOn
    hgxV le_rfl
  have h1 : iteratedFDerivWithin ℝ k (f ∘ g) (g ⁻¹' V) x = iteratedFDeriv ℝ k (f ∘ g) x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hpre_open.uniqueDiffOn hf_comp hgxV
  have h2 : iteratedFDerivWithin ℝ k f V (g x) = iteratedFDeriv ℝ k f (g x) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hV_open.uniqueDiffOn
      (hfV.contDiffAt (hV_open.mem_nhds hgxV)) hgxV
  rw [h1, h2, hxg] at hwithin
  have hfg : (fun z ↦ f (a • z)) = f ∘ g := by ext z; simp [g]
  rw [hfg, hwithin]
  ext v
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, g,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const]

/-- Exact radial scaling of multi-index partial derivatives of the cardinal basis at the stencil
center:
$\partial^{\boldsymbol{\alpha}'}\psi_{k,n,m,j}^{(h)}(\mathbf{x}_k) =
h^{-|\boldsymbol{\alpha}'|} \partial^{\boldsymbol{\alpha}'}\psi_{0,v,j}(\mathbf{0})$. -/
theorem partialDeriv_cardinalBasis_rescaledStencil {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v)) {h : ℝ} (hh : 0 < h)
    (α' : Fin d → ℕ) (j : Fin n)
    (hreg : multiIndexOrder α' < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v) :
    partialDeriv α' (cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j) xCenter =
      h⁻¹ ^ multiIndexOrder α' * partialDeriv α' (cardinalBasis d ρ m 0 v j) 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := cardinalBasis d ρ m 0 v j
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ f (h⁻¹ • w)
  have hfun : cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j =
      fun z ↦ g (z + (-xCenter)) := funext fun z ↦ by
    rw [cardinalBasis_rescaledStencil hρ xCenter hunit hh j z, sub_eq_add_neg]
  have hreg' : (∑ i : Fin d, α' i) < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v := by
    simpa [multiIndexOrder_def] using hreg
  have hf_cd : ContDiffAt ℝ ((∑ i : Fin d, α' i : ℕ) : WithTop ℕ∞) f
      (h⁻¹ • (0 : EuclideanSpace ℝ (Fin d))) := by
    rw [smul_zero]
    exact contDiffAt_cardinalBasis_of_lt_or_not_mem (m := m) hρ 0 j hreg'
  rw [partialDeriv_def, hfun, iteratedFDeriv_comp_add_right, add_neg_cancel]
  dsimp [g]
  rw [iteratedFDeriv_comp_const_smul_at h⁻¹ hf_cd, smul_zero, multiIndexOrder_def,
    partialDeriv_def]
  exact smul_eq_mul _ _

/-- Exact inverse-polynomial expansion in $h$ of the differential operator applied to a rescaled
cardinal basis function at the stencil center. -/
theorem linearDiffOp_cardinalBasis_rescaledStencil {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v)) {h : ℝ} (hh : 0 < h)
    (j : Fin n)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v) :
    linearDiffOp c m (cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j) xCenter =
      ∑ α' : MvPolynomial.PrincipalLattice d m,
        c α'.1 xCenter * h⁻¹ ^ multiIndexOrder α'.1 *
          partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0 := by
  rw [linearDiffOp_def]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  by_cases hc : c α'.1 xCenter = 0
  · simp [hc]
  · rw [partialDeriv_cardinalBasis_rescaledStencil hρ xCenter hunit hh α'.1 j (hord α' hc)]
    ring

/-- Explicit Iske Lemma 3.2 bound (`h ∈ Set.Ioc 0 1`):
$|(\mathcal{L}\psi_{k,n,m,j}^{(h)})(\mathbf{x}_k)| \le C \, h^{-|\boldsymbol{\alpha}_{k,*}|}$
with constant $C$ independent of $h$. -/
theorem iske_cardinalBasis_op_bound {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v)) (j : Fin n)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v) :
    ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |linearDiffOp c m (cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j) xCenter| ≤
        (∑ α' : MvPolynomial.PrincipalLattice d m,
          |c α'.1 xCenter * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0|) *
          h ^ (-(maxActiveOrder c m xCenter : ℤ)) := by
  intro h hh
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ 1 := hh.2
  have hinv_ge : (1 : ℝ) ≤ h⁻¹ := one_le_inv₀ hh_pos |>.mpr hh_le
  rw [linearDiffOp_cardinalBasis_rescaledStencil hρ c xCenter hunit hh_pos j hord]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α' _ ↦ ?_
  by_cases hc : c α'.1 xCenter = 0
  · simp [hc]
  · have hord_le : multiIndexOrder α'.1 ≤ maxActiveOrder c m xCenter :=
      le_maxActiveOrder_of_ne_zero hc
    have hpow_le : h⁻¹ ^ multiIndexOrder α'.1 ≤ h ^ (-(maxActiveOrder c m xCenter : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_right₀ hinv_ge hord_le
    calc
      |c α'.1 xCenter * h⁻¹ ^ multiIndexOrder α'.1 *
          partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0|
          = |c α'.1 xCenter * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0| *
              (h⁻¹ ^ multiIndexOrder α'.1) := by
            rw [mul_right_comm, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh_pos.le) _)]
      _ ≤ |c α'.1 xCenter * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0| *
            h ^ (-(maxActiveOrder c m xCenter : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)

/-- **Iske Lemma 3.2 asymptotic rate**:
$(\mathcal{L}\psi_{k,n,m,j}^{(h)})(\mathbf{x}_k) =
O(h^{-|\boldsymbol{\alpha}_{k,*}|})$ as $h \to 0^+$. -/
theorem iske_cardinalBasis_op_isBigO {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v)) (j : Fin n)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v) :
    (fun h ↦
        linearDiffOp c m (cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j) xCenter)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (-(maxActiveOrder c m xCenter : ℤ)) := by
  let C : ℝ := ∑ α' : MvPolynomial.PrincipalLattice d m,
    |c α'.1 xCenter * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0|
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hh.1 _)]
  exact iske_cardinalBasis_op_bound hρ c xCenter hunit j hord h hh

end IskeLemma

/-! ### 3. Truncation Residual Expansion and $O(h^{m + 1 - |\boldsymbol{\alpha}_{k,*}|})$ Scaling -/

section TruncationScaling

/-- Local truncation residual $(\mathcal{L} s_{k,n,m}[R_m[u]])(\mathbf{x}_k)$ for center `xCenter`
and stencil `xLoc`. -/
noncomputable def localTruncationErr {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  linearDiffOp c m (localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u)) xCenter

/-- Definitional formula for `localTruncationErr`. -/
theorem localTruncationErr_def {d : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    localTruncationErr c ρ m xCenter xLoc u =
      linearDiffOp c m (localInterp d ρ m xCenter xLoc (taylorRemainder m xCenter u)) xCenter := by
  rfl

/-- Exact multi-index Taylor expansion of the local truncation residual. -/
theorem localTruncationErr_eq_sum {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ xCenter ∉ Set.range xLoc) :
    localTruncationErr c ρ m xCenter xLoc u =
      ∑ α : RadialBasis.MultiIndex d (m + 1), ∑ j : Fin n,
        linearDiffOp c m (cardinalBasis d ρ m xCenter xLoc j) xCenter *
          (((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) *
            taylorRemainderCoeff xCenter α.1 u (xLoc j) *
            shiftedMonomial xCenter α.1 (xLoc j)) := by
  have hreg : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ∀ j : Fin n,
        ContDiffAt ℝ (multiIndexOrder α'.1) (cardinalBasis d ρ m xCenter xLoc j) xCenter :=
    fun α' hc j ↦ contDiffAt_cardinalBasis_of_lt_or_not_mem hρ xCenter j (hord α' hc)
  rw [localTruncationErr_def, linearDiffOp_localInterp_eq_sum c xCenter xLoc _ hreg]
  simp_rw [taylorRemainder_def, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Global truncation residual expansion**:
$(\mathcal{L} s_{k,n,m}[R_m[u]])(\mathbf{x}_k) = \sum_{|\boldsymbol{\alpha}| = m + 1} \sum_{j=1}^n
(\mathcal{L}\psi_{k,n,m,j})(\mathbf{x}_k) \frac{m+1}{\boldsymbol{\alpha}!}
I_{k,\boldsymbol{\alpha}}[u](\mathbf{x}_{k,j})
(\mathbf{x}_{k,j} - \mathbf{x}_k)^{\boldsymbol{\alpha}}$. -/
theorem globalTruncationVec_eq_sum {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (u : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin N)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨
        xNodes k ∉ Set.range (fun a ↦ xNodes (stencilIdx k a))) :
    globalTruncationVec (ρ := ρ) (m := m) c xNodes stencilIdx u k =
      ∑ α : RadialBasis.MultiIndex d (m + 1), ∑ j : Fin n,
        linearDiffOp c m
          (cardinalBasis d ρ m (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) j) (xNodes k) *
          (((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) *
            taylorRemainderCoeff (xNodes k) α.1 u (xNodes (stencilIdx k j)) *
            shiftedMonomial (xNodes k) α.1 (xNodes (stencilIdx k j))) := by
  rw [globalTruncationVec_def]
  exact localTruncationErr_eq_sum hρ c (xNodes k) (fun a ↦ xNodes (stencilIdx k a)) u hord

private lemma uniqueDiffOn_closedBall {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    UniqueDiffOn ℝ (Metric.closedBall xCenter R₀) :=
  uniqueDiffOn_convex (convex_closedBall xCenter R₀)
    ⟨xCenter, mem_interior.mpr ⟨Metric.ball xCenter R₀, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self hR₀⟩⟩

private lemma exists_bound_iteratedFDerivWithin_closedBall {d m : ℕ}
    {xCenter : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall xCenter R₀)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall xCenter R₀,
      ‖iteratedFDerivWithin ℝ (m + 1) u (Metric.closedBall xCenter R₀) y‖ ≤ M := by
  have huniq := uniqueDiffOn_closedBall xCenter hR₀
  have hu' : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u (Metric.closedBall xCenter R₀) := by
    simpa using hu
  have hcont : ContinuousOn
      (fun y ↦ ‖iteratedFDerivWithin ℝ (m + 1) u (Metric.closedBall xCenter R₀) y‖)
      (Metric.closedBall xCenter R₀) :=
    (hu'.continuousOn_iteratedFDerivWithin le_rfl huniq).norm
  have hcomp : IsCompact (Metric.closedBall xCenter R₀) := isCompact_closedBall xCenter R₀
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont).bddAbove
  refine ⟨max M₀ 0, le_max_right _ _, fun y hy ↦ ?_⟩
  exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)

private lemma iteratedFDeriv_multiIndex_cast {d k n : ℕ} (h : n = k)
    (α : RadialBasis.MultiIndex d k) (β : RadialBasis.MultiIndex d n) (hval : β.1 = α.1)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n u y
        (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord β r) (1 : ℝ)) =
      iteratedFDeriv ℝ k u y
        (fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord α r) (1 : ℝ)) := by
  subst h
  have heq : β = α := Subtype.ext hval
  subst heq
  rfl

private lemma abs_taylorRemainderCoeff_rescaled_le {d m : ℕ}
    {xCenter : EuclideanSpace ℝ (Fin d)} {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM0 : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall xCenter R₀))
    (hM : ∀ y ∈ Metric.closedBall xCenter R₀,
      ‖iteratedFDerivWithin ℝ (m + 1) u (Metric.closedBall xCenter R₀) y‖ ≤ M)
    (α : RadialBasis.MultiIndex d (m + 1))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.closedBall 0 R₀)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    |taylorRemainderCoeff xCenter α.1 u (xCenter + h • w)| ≤ M := by
  have huniq := uniqueDiffOn_closedBall xCenter hR₀
  have hord_eq : (∑ j : Fin d, α.1 j) = m + 1 := α.2
  have hord_sub : multiIndexOrder α.1 - 1 = m := by
    rw [multiIndexOrder_def, hord_eq]
    omega
  let eDir : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord α r) (1 : ℝ)
  let Dα : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    iteratedFDerivWithin ℝ (m + 1) u (Metric.closedBall xCenter R₀) y eDir
  have hy_closed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      xCenter + t • (h • w) ∈ Metric.closedBall xCenter R₀ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hh.1.le]
    have hwnorm : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    calc
      t * (h * ‖w‖) ≤ 1 * (1 * R₀) :=
        mul_le_mul ht.2 (mul_le_mul hh.2 hwnorm (norm_nonneg w) zero_le_one)
          (mul_nonneg hh.1.le (norm_nonneg w)) zero_le_one
      _ = R₀ := by ring
  have hy_ball : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      xCenter + t • (h • w) ∈ Metric.ball xCenter R₀ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hh.1.le]
    have hwnorm : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    calc
      t * (h * ‖w‖) ≤ t * (1 * R₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hh.2 hwnorm (norm_nonneg w) zero_le_one) ht.1.le
      _ = t * R₀ := by ring
      _ < 1 * R₀ := mul_lt_mul_of_pos_right ht.2 hR₀
      _ = R₀ := one_mul R₀
  have hmaps : Set.MapsTo (fun t : ℝ ↦ xCenter + t • (h • w)) (Set.Icc (0 : ℝ) 1)
      (Metric.closedBall xCenter R₀) := fun t ht ↦ hy_closed t ht
  have hcont_Dα : ContinuousOn (fun t : ℝ ↦ Dα (xCenter + t • (h • w)) * (1 - t) ^ m)
      (Set.Icc (0 : ℝ) 1) := by
    have hu' : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u (Metric.closedBall xCenter R₀) := by
      simpa using hu
    have hcd_w : ContinuousOn Dα (Metric.closedBall xCenter R₀) :=
      (hu'.continuousOn_iteratedFDerivWithin le_rfl huniq).eval_const eDir
    have hcomp : ContinuousOn (fun t : ℝ ↦ Dα (xCenter + t • (h • w))) (Set.Icc (0 : ℝ) 1) :=
      hcd_w.comp (by fun_prop : Continuous fun t : ℝ ↦ xCenter + t • (h • w)).continuousOn hmaps
    exact hcomp.mul (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m).continuousOn
  have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      partialDeriv α.1 u (xCenter + t • ((xCenter + h • w) - xCenter)) *
        (1 - t) ^ (multiIndexOrder α.1 - 1) =
        Dα (xCenter + t • (h • w)) * (1 - t) ^ m := by
    have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne1] with t ht1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    have hball := hy_ball t htoo
    have hcd_at : ContDiffAt ℝ (m + 1) u (xCenter + t • (h • w)) :=
      hu.contDiffAt
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hball) Metric.ball_subset_closedBall)
    have hid : iteratedFDeriv ℝ (m + 1) u (xCenter + t • (h • w)) =
        iteratedFDerivWithin ℝ (m + 1) u (Metric.closedBall xCenter R₀)
          (xCenter + t • (h • w)) :=
      (iteratedFDerivWithin_eq_iteratedFDeriv huniq hcd_at
        (Metric.ball_subset_closedBall hball)).symm
    have hsub_pt : (xCenter + h • w) - xCenter = h • w := add_sub_cancel_left _ _
    rw [hsub_pt, hord_sub]
    congr 1
    rw [partialDeriv_def]
    have hcast :
        iteratedFDeriv ℝ (∑ i : Fin d, α.1 i) u (xCenter + t • (h • w))
            (fun r ↦
              EuclideanSpace.single (RadialBasis.multiIndexWord ⟨α.1, rfl⟩ r) (1 : ℝ)) =
          iteratedFDeriv ℝ (m + 1) u (xCenter + t • (h • w)) eDir :=
      iteratedFDeriv_multiIndex_cast hord_eq α ⟨α.1, rfl⟩ rfl u _
    rw [hcast, hid]
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ Dα (xCenter + t • (h • w)) * (1 - t) ^ m)
      MeasureTheory.volume 0 1 :=
    (hcont_Dα.mono (by simp)).intervalIntegrable
  rw [taylorRemainderCoeff_def, intervalIntegral.integral_congr_ae hae]
  have hle_abs : |∫ t in (0 : ℝ)..1, Dα (xCenter + t • (h • w)) * (1 - t) ^ m| ≤
      ∫ t in (0 : ℝ)..1, |Dα (xCenter + t • (h • w)) * (1 - t) ^ m| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun t : ℝ ↦ Dα (xCenter + t • (h • w)) * (1 - t) ^ m) zero_le_one
  refine hle_abs.trans ?_
  have hle_const :
      ∫ t in (0 : ℝ)..1, |Dα (xCenter + t • (h • w)) * (1 - t) ^ m| ≤
        ∫ _ in (0 : ℝ)..1, M := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_g.abs intervalIntegrable_const ?_
    intro t ht
    have hD_le : |Dα (xCenter + t • (h • w))| ≤ M := by
      have hnorm_e : ∀ r : Fin (m + 1), ‖eDir r‖ = 1 := fun r ↦ by
        simp [eDir, PiLp.norm_single]
      have hbound := (iteratedFDerivWithin ℝ (m + 1) u (Metric.closedBall xCenter R₀)
        (xCenter + t • (h • w))).le_opNorm eDir
      simp only [hnorm_e, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at hbound
      exact hbound.trans (hM _ (hy_closed t ht))
    have hpow_le : |(1 - t) ^ m| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) m)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
    rw [abs_mul]
    calc
      |Dα (xCenter + t • (h • w))| * |(1 - t) ^ m| ≤ M * 1 :=
        mul_le_mul hD_le hpow_le (abs_nonneg _) hM0
      _ = M := mul_one M
  simpa using hle_const

/-- Explicit bound on the local truncation residual for a rescaled stencil when $h \in (0, 1]$:
$|(\mathcal{L} s_{k,n,m}^{(h)}[R_m[u]])(\mathbf{x}_k)| \le
C \, h^{m + 1 - |\boldsymbol{\alpha}_{k,*}|}$. -/
theorem localTruncationErr_rescaled_bound {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv : ∀ j, v j ∈ Metric.closedBall 0 R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall xCenter R₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |localTruncationErr c ρ m xCenter (rescaledStencil xCenter v h) u| ≤
        C * h ^ (m + 1 - maxActiveOrder c m xCenter) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDerivWithin_closedBall hR₀ hu
  let wOp : Fin n → ℝ := fun j ↦ ∑ α' : MvPolynomial.PrincipalLattice d m,
    |c α'.1 xCenter * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0|
  let C : ℝ := ∑ α : RadialBasis.MultiIndex d (m + 1), ∑ j : Fin n,
    wOp j * (((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) * M *
      |shiftedMonomial 0 α.1 (v j)|)
  have hC0 : 0 ≤ C := by
    refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    refine mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    exact mul_nonneg (mul_nonneg (by positivity) hM0) (abs_nonneg _)
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  have hord_h : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ xCenter ∉ Set.range (rescaledStencil xCenter v h) :=
    fun α' hc ↦ (hord α' hc).imp_right fun hnot ↦
      (not_mem_range_rescaledStencil_iff xCenter v hh.1.ne').mpr hnot
  rw [localTruncationErr_eq_sum hρ c xCenter (rescaledStencil xCenter v h) u hord_h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hop := iske_cardinalBasis_op_bound hρ c xCenter hunit j hord h hh
  have hrem : |taylorRemainderCoeff xCenter α.1 u (rescaledStencil xCenter v h j)| ≤ M := by
    rw [rescaledStencil_apply]
    exact abs_taylorRemainderCoeff_rescaled_le hR₀ hM0 hu hM α (hv j) hh
  have hα_ord : multiIndexOrder α.1 = m + 1 := by
    rw [multiIndexOrder_def, α.2]
  have hmon : |shiftedMonomial xCenter α.1 (rescaledStencil xCenter v h j)| =
      h ^ (m + 1) * |shiftedMonomial 0 α.1 (v j)| := by
    rw [shiftedMonomial_rescaledStencil, hα_ord, abs_mul,
      abs_of_nonneg (pow_nonneg hh.1.le _)]
  have hpow_comb : h ^ (-(maxActiveOrder c m xCenter : ℤ)) * h ^ (m + 1) =
      h ^ (m + 1 - maxActiveOrder c m xCenter) := by
    have hle : maxActiveOrder c m xCenter ≤ m + 1 :=
      Nat.le_succ_of_le (maxActiveOrder_le c m xCenter)
    have hne : h ≠ 0 := hh.1.ne'
    calc
      h ^ (-(maxActiveOrder c m xCenter : ℤ)) * h ^ (m + 1)
          = (h ^ maxActiveOrder c m xCenter)⁻¹ *
              (h ^ maxActiveOrder c m xCenter * h ^ (m + 1 - maxActiveOrder c m xCenter)) := by
            rw [zpow_neg, zpow_natCast, ← pow_add, Nat.add_sub_of_le hle]
      _ = h ^ (m + 1 - maxActiveOrder c m xCenter) := by
            field_simp [pow_ne_zero _ hne]
  have hcoeff_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) := by positivity
  have hh0 : 0 ≤ h := hh.1.le
  have hwOp0 : 0 ≤ wOp j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [abs_mul, abs_mul, abs_mul, hmon, abs_of_nonneg hcoeff_nonneg]
  calc
    |linearDiffOp c m (cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j) xCenter| *
        (((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) *
          |taylorRemainderCoeff xCenter α.1 u (rescaledStencil xCenter v h j)| *
          (h ^ (m + 1) * |shiftedMonomial 0 α.1 (v j)|))
        ≤ (wOp j * h ^ (-(maxActiveOrder c m xCenter : ℤ))) *
            ((((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ)) * M *
              (h ^ (m + 1) * |shiftedMonomial 0 α.1 (v j)|)) := by
          gcongr
    _ = wOp j * (((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) * M *
          |shiftedMonomial 0 α.1 (v j)|) *
          (h ^ (-(maxActiveOrder c m xCenter : ℤ)) * h ^ (m + 1)) := by ring
    _ = wOp j * (((m + 1 : ℕ) : ℝ) / (multiIndexFactorial α.1 : ℝ) * M *
          |shiftedMonomial 0 α.1 (v j)|) *
          h ^ (m + 1 - maxActiveOrder c m xCenter) := by rw [hpow_comb]

/-- Asymptotic decay of the local truncation residual as $h \to 0^+$:
$(\mathcal{L} s_{k,n,m}^{(h)}[R_m[u]])(\mathbf{x}_k) =
O(h^{m + 1 - |\boldsymbol{\alpha}_{k,*}|})$. -/
theorem localTruncationErr_rescaled_isBigO {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv : ∀ j, v j ∈ Metric.closedBall 0 R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall xCenter R₀)) :
    (fun h ↦ localTruncationErr c ρ m xCenter (rescaledStencil xCenter v h) u)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (m + 1 - maxActiveOrder c m xCenter) := by
  obtain ⟨C, _, hC⟩ := localTruncationErr_rescaled_bound hρ c xCenter hunit hord hR₀ hv hu
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 _)]
  exact hC h hh

/-- Explicit bound on the `k`-th component of `globalTruncationVec` when the `k`-th stencil
undergoes radial rescaling around `xNodes k` (`main.tex:515`). -/
theorem globalTruncationVec_rescaled_bound {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv : ∀ j, v j ∈ Metric.closedBall 0 R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall (xNodes k) R₀))
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u k| ≤
        C * h ^ (m + 1 - maxActiveOrder c m (xNodes k)) := by
  obtain ⟨C, hC0, hC⟩ :=
    localTruncationErr_rescaled_bound hρ c (xNodes k) hunit hord hR₀ hv hu
  refine ⟨C, hC0, fun h hh ↦ ?_⟩
  obtain ⟨hxk, hst⟩ := hx h hh
  have heq : globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u k =
      localTruncationErr c ρ m (xNodes k) (rescaledStencil (xNodes k) v h) u := by
    rw [globalTruncationVec_def, localTruncationErr_def, hxk, hst]
  rw [heq]
  exact hC h hh

/-- **Global truncation residual scaling**:
$[\mathbf{r}_{n,m}(h)]_k = O(h^{m + 1 - |\boldsymbol{\alpha}_{k,*}|})$ as $h \to 0^+$. -/
theorem globalTruncationVec_rescaled_isBigO {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv : ∀ j, v j ∈ Metric.closedBall 0 R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall (xNodes k) R₀))
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    (fun h ↦ globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u k)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (m + 1 - maxActiveOrder c m (xNodes k)) := by
  obtain ⟨C, _, hC⟩ :=
    globalTruncationVec_rescaled_bound hρ c xNodes xNodesOf stencilIdx k hunit hord hR₀ hv hu hx
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 _)]
  exact hC h hh

end TruncationScaling

/-! ### 4. Remark 2: Rescaled Saddle-Point System (`eq:weightrelationshipscaled`) -/

section RescaledSaddleSystem

/-- Polynomial scaling diagonal matrix
$H_{k,n,m} = \mathrm{diag}(h^{|\boldsymbol{\alpha}_1|}, \dots,
h^{|\boldsymbol{\alpha}_{M_{d,m}}|})$. -/
noncomputable def polyScaleMatrix (d m : ℕ) (h : ℝ) :
    Matrix (Fin (multiIndexCount d m)) (Fin (multiIndexCount d m)) ℝ :=
  Matrix.diagonal fun l ↦ h ^ multiIndexOrder (gradedMultiIndexEquiv d m l).1

/-- Definitional formula for `polyScaleMatrix`. -/
theorem polyScaleMatrix_def (d m : ℕ) (h : ℝ) :
    polyScaleMatrix d m h =
      Matrix.diagonal fun l ↦ h ^ multiIndexOrder (gradedMultiIndexEquiv d m l).1 := by
  rfl

/-- Entry formula for `polyScaleMatrix`. -/
@[simp, grind =]
theorem polyScaleMatrix_apply (d m : ℕ) (h : ℝ) (l₁ l₂ : Fin (multiIndexCount d m)) :
    polyScaleMatrix d m h l₁ l₂ =
      if l₁ = l₂ then h ^ multiIndexOrder (gradedMultiIndexEquiv d m l₁).1 else 0 :=
  Matrix.diagonal_apply _ _ _

/-- `polyScaleMatrix d m h` is invertible whenever `h ≠ 0`. -/
theorem isUnit_polyScaleMatrix (d m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (polyScaleMatrix d m h) := by
  rw [polyScaleMatrix_def, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun l ↦ isUnit_iff_ne_zero.mpr (pow_ne_zero _ hh)

/-- Explicit diagonal inverse of `polyScaleMatrix d m h` for `h ≠ 0`. -/
theorem polyScaleMatrix_inv (d m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (polyScaleMatrix d m h)⁻¹ =
      Matrix.diagonal fun l ↦ (h ^ multiIndexOrder (gradedMultiIndexEquiv d m l).1)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [polyScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  ext l₁ l₂
  by_cases h12 : l₁ = l₂
  · subst h12
    simp [inv_mul_cancel₀ (pow_ne_zero _ hh)]
  · simp [h12]

/-- Left block-diagonal preconditioner $\mathrm{diag}(h^{-\rho} I_n, H_{k,n,m}^{-1})$. -/
noncomputable def rescaledSaddleLeft (d ρ m n : ℕ) (h : ℝ) :
    Matrix (Fin n ⊕ Fin (multiIndexCount d m)) (Fin n ⊕ Fin (multiIndexCount d m)) ℝ :=
  Matrix.fromBlocks ((h ^ ρ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
    (polyScaleMatrix d m h)⁻¹

/-- Definitional formula for `rescaledSaddleLeft`. -/
theorem rescaledSaddleLeft_def (d ρ m n : ℕ) (h : ℝ) :
    rescaledSaddleLeft d ρ m n h =
      Matrix.fromBlocks ((h ^ ρ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (polyScaleMatrix d m h)⁻¹ := by
  rfl

/-- Right block-diagonal preconditioner $\mathrm{diag}(I_n, h^{\rho} H_{k,n,m}^{-1})$. -/
noncomputable def rescaledSaddleRight (d ρ m n : ℕ) (h : ℝ) :
    Matrix (Fin n ⊕ Fin (multiIndexCount d m)) (Fin n ⊕ Fin (multiIndexCount d m)) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
    (h ^ ρ • (polyScaleMatrix d m h)⁻¹)

/-- Definitional formula for `rescaledSaddleRight`. -/
theorem rescaledSaddleRight_def (d ρ m n : ℕ) (h : ℝ) :
    rescaledSaddleRight d ρ m n h =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
        (h ^ ρ • (polyScaleMatrix d m h)⁻¹) := by
  rfl

/-- `rescaledSaddleLeft d ρ m n h` is invertible whenever `h ≠ 0`. -/
theorem isUnit_rescaledSaddleLeft (d ρ m n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (rescaledSaddleLeft d ρ m n h) := by
  rw [rescaledSaddleLeft_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, mul_one, polyScaleMatrix_inv d m hh, Matrix.det_diagonal]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hh)))).mul
    (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun l _ ↦
      inv_ne_zero (pow_ne_zero _ hh)))

/-- `rescaledSaddleRight d ρ m n h` is invertible whenever `h ≠ 0`. -/
theorem isUnit_rescaledSaddleRight (d ρ m n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (rescaledSaddleRight d ρ m n h) := by
  rw [rescaledSaddleRight_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, Matrix.det_smul, polyScaleMatrix_inv d m hh, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hh))
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ inv_ne_zero (pow_ne_zero _ hh)))

/-- Rescaled saddle-point matrix $\tilde{S}_{k,n,m}$ (Remark 2). -/
noncomputable def rescaledSaddleMatrix (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) :
    Matrix (Fin n ⊕ Fin (multiIndexCount d m)) (Fin n ⊕ Fin (multiIndexCount d m)) ℝ :=
  rescaledSaddleLeft d ρ m n h *
    shiftedSaddleMatrix d ρ m xCenter (rescaledStencil xCenter v h) *
    rescaledSaddleRight d ρ m n h

/-- Definitional formula for `rescaledSaddleMatrix`. -/
theorem rescaledSaddleMatrix_def (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) :
    rescaledSaddleMatrix d ρ m xCenter v h =
      rescaledSaddleLeft d ρ m n h *
        shiftedSaddleMatrix d ρ m xCenter (rescaledStencil xCenter v h) *
        rescaledSaddleRight d ρ m n h := by
  rfl

/-- Block-matrix expansion of `rescaledSaddleMatrix`. -/
theorem rescaledSaddleMatrix_eq_blocks (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) :
    rescaledSaddleMatrix d ρ m xCenter v h =
      Matrix.fromBlocks
        ((h ^ ρ)⁻¹ • shiftedKernelMatrix ρ (rescaledStencil xCenter v h))
        ((h ^ ρ)⁻¹ • shiftedPolyMatrix d m xCenter (rescaledStencil xCenter v h) *
          (h ^ ρ • (polyScaleMatrix d m h)⁻¹))
        ((polyScaleMatrix d m h)⁻¹ *
          (shiftedPolyMatrix d m xCenter (rescaledStencil xCenter v h))ᵀ)
        0 := by
  rw [rescaledSaddleMatrix_def, rescaledSaddleLeft_def, shiftedSaddleMatrix_def,
    rescaledSaddleRight_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.smul_mul, Matrix.mul_smul]

/-- **Scale-independence of $\tilde{S}_{k,n,m}$ (Remark 2)**: for odd `ρ` and `0 < h`, the
rescaled saddle-point matrix equals the unscaled saddle-point matrix `shiftedSaddleMatrix d ρ m 0 v`
and is therefore independent of `h` and `xCenter`. -/
theorem rescaledSaddleMatrix_eq_unscaled {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) :
    rescaledSaddleMatrix d ρ m xCenter v h = shiftedSaddleMatrix d ρ m 0 v := by
  rw [rescaledSaddleMatrix_eq_blocks, shiftedSaddleMatrix_def]
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
        shiftedKernelMatrix_def, RadialBasis.phsKernelMatrix_apply, rescaledStencil_apply]
      have hdiff : RadialBasis.polyharmonicKernel ρ (xCenter + h • v i) (xCenter + h • v j) =
          h ^ ρ * RadialBasis.polyharmonicKernel ρ (v i) (v j) := by
        rw [← RadialBasis.polyharmonicKernel_smul_of_odd hρ hh (v i) (v j),
          RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicKernel_def]
        congr 1
        rw [add_sub_add_left_eq_sub]
      rw [hdiff, inv_mul_cancel_left₀ (pow_ne_zero ρ hh.ne')]
    | inr l =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        polyScaleMatrix_inv d m hh.ne', Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, shiftedPolyMatrix_def, Matrix.of_apply,
        shiftedMonomial_rescaledStencil]
      have hp1 : h ^ ρ ≠ 0 := pow_ne_zero ρ hh.ne'
      have hp2 : h ^ multiIndexOrder (gradedMultiIndexEquiv d m l).1 ≠ 0 := pow_ne_zero _ hh.ne'
      field_simp [hp1, hp2]
  | inr l =>
    cases b with
    | inl i =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, polyScaleMatrix_inv d m hh.ne',
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.transpose_apply, shiftedPolyMatrix_def, Matrix.of_apply,
        shiftedMonomial_rescaledStencil]
      have hp : h ^ multiIndexOrder (gradedMultiIndexEquiv d m l).1 ≠ 0 := pow_ne_zero _ hh.ne'
      field_simp [hp]
    | inr l' =>
      simp

/-- **Equivalence of rescaled and unscaled saddle systems (`eq:weightrelationshipscaled`)**:
for `h ≠ 0`, solving the preconditioned system with $\tilde{S}_{k,n,m}$ is equivalent to solving
the original system with $S_{k,n,m}$. -/
theorem weightRelationshipScaled_iff {d ρ m n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : h ≠ 0)
    (ψOp φOp : Fin n → ℝ) (ξOp πOp : Fin (multiIndexCount d m) → ℝ) :
    rescaledSaddleMatrix d ρ m xCenter v h *ᵥ
        Sum.elim ψOp ((h ^ ρ)⁻¹ • (polyScaleMatrix d m h *ᵥ ξOp)) =
      Sum.elim ((h ^ ρ)⁻¹ • φOp) ((polyScaleMatrix d m h)⁻¹ *ᵥ πOp) ↔
    shiftedSaddleMatrix d ρ m xCenter (rescaledStencil xCenter v h) *ᵥ Sum.elim ψOp ξOp =
      Sum.elim φOp πOp := by
  let L := rescaledSaddleLeft d ρ m n h
  let S := shiftedSaddleMatrix d ρ m xCenter (rescaledStencil xCenter v h)
  let R := rescaledSaddleRight d ρ m n h
  have hR_vec : R *ᵥ Sum.elim ψOp ((h ^ ρ)⁻¹ • (polyScaleMatrix d m h *ᵥ ξOp)) =
      Sum.elim ψOp ξOp := by
    rw [show R = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
      (h ^ ρ • (polyScaleMatrix d m h)⁻¹) from rescaledSaddleRight_def d ρ m n h,
      Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add]
    congr 1
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero ρ hh), one_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_polyScaleMatrix d m hh)),
      Matrix.one_mulVec]
  have hL_vec : L *ᵥ Sum.elim φOp πOp =
      Sum.elim ((h ^ ρ)⁻¹ • φOp) ((polyScaleMatrix d m h)⁻¹ *ᵥ πOp) := by
    rw [show L = Matrix.fromBlocks ((h ^ ρ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (polyScaleMatrix d m h)⁻¹ from rescaledSaddleLeft_def d ρ m n h,
      Matrix.fromBlocks_mulVec]
    simp [Matrix.smul_mulVec]
  change (L * S * R) *ᵥ Sum.elim ψOp ((h ^ ρ)⁻¹ • (polyScaleMatrix d m h *ᵥ ξOp)) =
      Sum.elim ((h ^ ρ)⁻¹ • φOp) ((polyScaleMatrix d m h)⁻¹ *ᵥ πOp) ↔
    S *ᵥ Sum.elim ψOp ξOp = Sum.elim φOp πOp
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR_vec, ← hL_vec]
  have hL_unit : IsUnit L := isUnit_rescaledSaddleLeft d ρ m n hh
  constructor
  · intro hEq
    have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp hL_unit
    calc
      S *ᵥ Sum.elim ψOp ξOp
          = (L⁻¹ * L) *ᵥ (S *ᵥ Sum.elim ψOp ξOp) := by
            rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mulVec]
      _ = L⁻¹ *ᵥ (L *ᵥ (S *ᵥ Sum.elim ψOp ξOp)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = L⁻¹ *ᵥ (L *ᵥ Sum.elim φOp πOp) := by rw [hEq]
      _ = (L⁻¹ * L) *ᵥ Sum.elim φOp πOp := Matrix.mulVec_mulVec _ _ _
      _ = Sum.elim φOp πOp := by
            rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mulVec]
  · intro hEq
    exact congrArg (L *ᵥ ·) hEq

/-- The operator-applied cardinal weights $(\mathcal{L}\boldsymbol{\psi}_{k,n,m})(\mathbf{x}_k)$
and associated polynomial multipliers satisfy the rescaled saddle-point system
`\eqref{eq:weightrelationshipscaled}`. -/
theorem cardinalRelationship_linearDiffOp_rescaled {d ρ m n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v)) {h : ℝ} (hh : 0 < h)
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v) :
    ∃ ξOp : Fin (multiIndexCount d m) → ℝ,
      rescaledSaddleMatrix d ρ m xCenter v h *ᵥ
          Sum.elim
            (fun j ↦ linearDiffOp c m
              (cardinalBasis d ρ m xCenter (rescaledStencil xCenter v h) j) xCenter)
            ((h ^ ρ)⁻¹ • (polyScaleMatrix d m h *ᵥ ξOp)) =
        Sum.elim
          ((h ^ ρ)⁻¹ • fun i ↦
            linearDiffOp c m (kernelBasis ρ (rescaledStencil xCenter v h i)) xCenter)
          ((polyScaleMatrix d m h)⁻¹ *ᵥ fun l ↦
            linearDiffOp c m
              (shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1) xCenter) := by
  let xLoc := rescaledStencil xCenter v h
  let S := shiftedSaddleMatrix d ρ m xCenter xLoc
  have hS_unit : IsUnit S :=
    (isUnit_shiftedSaddleMatrix_rescaledStencil_iff hρ xCenter v hh).mpr hunit
  let rhs : EuclideanSpace ℝ (Fin d) → Fin n ⊕ Fin (multiIndexCount d m) → ℝ :=
    fun z ↦ Sum.elim (fun i ↦ kernelBasis ρ (xLoc i) z)
      (fun l ↦ shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 z)
  let ξFun : Fin (multiIndexCount d m) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun l z ↦ ∑ b : Fin n ⊕ Fin (multiIndexCount d m), S⁻¹ (Sum.inr l) b * rhs z b
  have hS_mul : ∀ z : EuclideanSpace ℝ (Fin d),
      S *ᵥ Sum.elim (fun j ↦ cardinalBasis d ρ m xCenter xLoc j z) (fun l ↦ ξFun l z) =
        rhs z := fun z ↦ by
    obtain ⟨ψ, ξ, hsol, hψ⟩ := cardinalRelationship xCenter hS_unit z
    change S *ᵥ Sum.elim ψ ξ = rhs z at hsol
    have hsol_inv : Sum.elim ψ ξ = S⁻¹ *ᵥ rhs z := by
      have h1 := congrArg (S⁻¹ *ᵥ ·) hsol
      simpa only [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit),
        Matrix.one_mulVec] using h1
    have hψ_eq : ∀ j : Fin n, cardinalBasis d ρ m xCenter xLoc j z = (S⁻¹ *ᵥ rhs z) (Sum.inl j) :=
      fun j ↦ by
        rw [← hψ j]
        exact congrFun hsol_inv (Sum.inl j)
    have helim_eq :
        Sum.elim (fun j ↦ cardinalBasis d ρ m xCenter xLoc j z) (fun l ↦ ξFun l z) =
          S⁻¹ *ᵥ rhs z := by
      ext b
      cases b with
      | inl j => exact hψ_eq j
      | inr l => rfl
    rw [helim_eq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit), Matrix.one_mulVec]
  have hker_cd : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ∀ i : Fin n, ContDiffAt ℝ (multiIndexOrder α'.1) (kernelBasis ρ (xLoc i)) xCenter :=
    fun α' hc i ↦ by
      have hfun : kernelBasis ρ (xLoc i) = fun z ↦ RadialBasis.polyharmonicKernel ρ z (xLoc i) :=
        funext (kernelBasis_def ρ (xLoc i))
      rw [hfun]
      rcases hord α' hc with hlt | hnot
      · exact (contDiff_polyharmonicKernel_pred hρ (xLoc i)).contDiffAt.of_le
          (by exact_mod_cast Nat.le_sub_one_of_lt hlt)
      · have hx_not : xCenter ∉ Set.range xLoc :=
          (not_mem_range_rescaledStencil_iff xCenter v hh.ne').mpr hnot
        exact RadialBasis.contDiffAt_polyharmonicKernel ρ (multiIndexOrder α'.1)
          fun heq ↦ hx_not ⟨i, heq.symm⟩
  have hmon_cd : ∀ α' : MvPolynomial.PrincipalLattice d m,
      ∀ l : Fin (multiIndexCount d m),
        ContDiffAt ℝ (multiIndexOrder α'.1)
          (shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1) xCenter := fun α' l ↦ by
    have hfn : shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 =
        fun z ↦ RadialBasis.euclideanMonomial d (gradedMultiIndexEquiv d m l).1 (z - xCenter) :=
      funext fun z ↦ by rw [shiftedMonomial_def, RadialBasis.centeredMonomial_def]
    rw [hfn]
    exact ((RadialBasis.contDiff_euclideanMonomial d _ _).comp
      (contDiff_id.sub contDiff_const)).contDiffAt
  have hcard_cd : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ∀ j : Fin n,
        ContDiffAt ℝ (multiIndexOrder α'.1) (cardinalBasis d ρ m xCenter xLoc j) xCenter :=
    fun α' hc j ↦ by
      have hreg : multiIndexOrder α'.1 < ρ ∨ xCenter ∉ Set.range xLoc :=
        (hord α' hc).imp_right fun hnot ↦
          (not_mem_range_rescaledStencil_iff xCenter v hh.ne').mpr hnot
      exact contDiffAt_cardinalBasis_of_lt_or_not_mem hρ xCenter j hreg
  have hξ_cd : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 xCenter ≠ 0 →
      ∀ l : Fin (multiIndexCount d m), ContDiffAt ℝ (multiIndexOrder α'.1) (ξFun l) xCenter :=
    fun α' hc l ↦ ContDiffAt.sum fun b _ ↦ contDiffAt_const.mul (by
      cases b with
      | inl i => exact hker_cd α' hc i
      | inr k => exact hmon_cd α' k)
  let ξOp : Fin (multiIndexCount d m) → ℝ := fun l ↦ linearDiffOp c m (ξFun l) xCenter
  refine ⟨ξOp, ?_⟩
  rw [weightRelationshipScaled_iff xCenter v hh.ne']
  ext a
  have hrow : (fun z ↦ (S *ᵥ Sum.elim (fun j ↦ cardinalBasis d ρ m xCenter xLoc j z)
      (fun l ↦ ξFun l z)) a) = fun z ↦ rhs z a := funext fun z ↦ congrFun (hS_mul z) a
  have hop := congrArg (fun F : EuclideanSpace ℝ (Fin d) → ℝ ↦ linearDiffOp c m F xCenter) hrow
  have hlin : linearDiffOp c m (fun z ↦ (S *ᵥ Sum.elim
      (fun j ↦ cardinalBasis d ρ m xCenter xLoc j z) (fun l ↦ ξFun l z)) a) xCenter =
      (S *ᵥ Sum.elim (fun j ↦ linearDiffOp c m (cardinalBasis d ρ m xCenter xLoc j) xCenter)
        ξOp) a := by
    simp only [Matrix.mulVec, dotProduct]
    rw [linearDiffOp_finset_sum]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [linearDiffOp_smul]
      · cases b <;> rfl
      · intro α' hc
        cases b with
        | inl j => exact hcard_cd α' hc j
        | inr l => exact hξ_cd α' hc l
    · intro α' hc b _
      refine contDiffAt_const.mul ?_
      cases b with
      | inl j => exact hcard_cd α' hc j
      | inr l => exact hξ_cd α' hc l
  rw [hlin] at hop
  rw [hop]
  cases a <;> rfl

end RescaledSaddleSystem

/-! ### 5. Section 5.2: Row-Preconditioned Residual and Matrix Scaling -/

section RowPreconditioning

/-- Row action of `rowScaleMatrix`:
$(G_n \mathbf{r})_k = h_k^{|\boldsymbol{\alpha}_{k,*}|} r_k$. -/
@[simp]
theorem rowScaleMatrix_mulVec_apply {d N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (hVec : Fin N → ℝ) (r : Fin N → ℝ) (k : Fin N) :
    (rowScaleMatrix c m xNodes hVec *ᵥ r) k =
      hVec k ^ maxActiveOrder c m (xNodes k) * r k := by
  rw [rowScaleMatrix_def, Matrix.mulVec_diagonal]

/-- Algebraic row-preconditioned bound for any family `r h` satisfying an
$O(h^{m + 1 - |\boldsymbol{\alpha}_{k,*}|})$ bound on `Set.Ioc 0 1`. -/
theorem rowScale_truncation_bound_of_bound {d m N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (r : ℝ → Fin N → ℝ) (k : Fin N)
    {C : ℝ} (hC : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |r h k| ≤ C * h ^ (m + 1 - maxActiveOrder c m (xNodes k))) :
    ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |(rowScaleMatrix c m xNodes (fun _ ↦ h) *ᵥ r h) k| ≤ C * h ^ (m + 1) := by
  intro h hh
  have hle : maxActiveOrder c m (xNodes k) ≤ m + 1 :=
    Nat.le_succ_of_le (maxActiveOrder_le c m (xNodes k))
  rw [rowScaleMatrix_mulVec_apply, abs_mul, abs_of_nonneg (pow_nonneg hh.1.le _)]
  calc
    h ^ maxActiveOrder c m (xNodes k) * |r h k|
        ≤ h ^ maxActiveOrder c m (xNodes k) *
            (C * h ^ (m + 1 - maxActiveOrder c m (xNodes k))) :=
          mul_le_mul_of_nonneg_left (hC h hh) (pow_nonneg hh.1.le _)
    _ = C * (h ^ maxActiveOrder c m (xNodes k) *
          h ^ (m + 1 - maxActiveOrder c m (xNodes k))) := by ring
    _ = C * h ^ (m + 1) := by rw [← pow_add, Nat.add_sub_of_le hle]

/-- Algebraic row-preconditioned `IsBigO` on `𝓝[>] 0`. -/
theorem rowScale_truncation_isBigO_of_isBigO {d m N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (r : ℝ → Fin N → ℝ) (k : Fin N)
    (hr : (fun h ↦ r h k) =O[𝓝[>] (0 : ℝ)]
      fun h ↦ h ^ (m + 1 - maxActiveOrder c m (xNodes k))) :
    (fun h ↦ (rowScaleMatrix c m xNodes (fun _ ↦ h) *ᵥ r h) k)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (m + 1) := by
  have hle : maxActiveOrder c m (xNodes k) ≤ m + 1 :=
    Nat.le_succ_of_le (maxActiveOrder_le c m (xNodes k))
  have hmul : (fun h : ℝ ↦ h ^ maxActiveOrder c m (xNodes k) * r h k)
      =O[𝓝[>] (0 : ℝ)]
      fun h : ℝ ↦ h ^ maxActiveOrder c m (xNodes k) *
        h ^ (m + 1 - maxActiveOrder c m (xNodes k)) :=
    (Asymptotics.isBigO_refl _ _).mul hr
  simpa only [rowScaleMatrix_mulVec_apply, ← pow_add, Nat.add_sub_of_le hle] using hmul

/-- **Row-preconditioned truncation residual bound (Section 5.2)**:
$|[G_n \mathbf{r}_{n,m}(h)]_k| \le C \, h^{m + 1}$ for $h \in (0, 1]$. -/
theorem rowScale_truncation_bound {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv : ∀ j, v j ∈ Metric.closedBall 0 R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall (xNodes k) R₀))
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |(rowScaleMatrix c m xNodes (fun _ ↦ h) *ᵥ
          globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u) k| ≤
        C * h ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ :=
    globalTruncationVec_rescaled_bound hρ c xNodes xNodesOf stencilIdx k hunit hord hR₀ hv hu hx
  exact ⟨C, hC0, rowScale_truncation_bound_of_bound c xNodes
    (fun h ↦ globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u) k hC⟩

/-- **Row-preconditioned truncation residual decay (Section 5.2)**:
$[G_n \mathbf{r}_{n,m}(h)]_k = O(h^{m + 1})$ as $h \to 0^+$. -/
theorem rowScale_truncation_isBigO {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hv : ∀ j, v j ∈ Metric.closedBall 0 R₀)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (m + 1) u (Metric.closedBall (xNodes k) R₀))
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    (fun h ↦ (rowScaleMatrix c m xNodes (fun _ ↦ h) *ᵥ
        globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u) k)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (m + 1) :=
  rowScale_truncation_isBigO_of_isBigO c xNodes
    (fun h ↦ globalTruncationVec (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx u) k
    (globalTruncationVec_rescaled_isBigO hρ c xNodes xNodesOf stencilIdx k hunit hord hR₀ hv hu hx)

/-- Entrywise formula for `(rowScaleMatrix c m xNodes hVec * globalCollocMatrix ...) k i`. -/
theorem rowScaleMatrix_mul_globalCollocMatrix_apply {d ρ m N n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes xNodesH : Fin N → EuclideanSpace ℝ (Fin d))
    (hVec : Fin N → ℝ) (stencilIdx : Fin N → Fin n → Fin N) (k i : Fin N) :
    (rowScaleMatrix c m xNodes hVec * globalCollocMatrix (ρ := ρ) (m := m) c xNodesH stencilIdx)
        k i =
      hVec k ^ maxActiveOrder c m (xNodes k) *
        globalCollocMatrix (ρ := ρ) (m := m) c xNodesH stencilIdx k i := by
  rw [rowScaleMatrix_def, Matrix.diagonal_mul]

/-- Explicit $O(1)$ bound on the `(k, i)` entry of the row-preconditioned collocation matrix
$G_n D_{n,m}(h)$ for $h \in (0, 1]$. -/
theorem rowScale_globalCollocMatrix_bound {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k i : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |(rowScaleMatrix c m xNodes (fun _ ↦ h) *
          globalCollocMatrix (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx) k i| ≤ C := by
  let C : ℝ := ∑ j : Fin n, ∑ α' : MvPolynomial.PrincipalLattice d m,
    |c α'.1 (xNodes k) * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun h hh ↦ ?_⟩
  obtain ⟨hxk, hst⟩ := hx h hh
  rw [rowScaleMatrix_mul_globalCollocMatrix_apply, globalCollocMatrix_def, Matrix.of_apply,
    abs_mul, abs_of_nonneg (pow_nonneg hh.1.le _)]
  have hsum :
      |∑ j : Fin n, if stencilIdx k j = i then
          linearDiffOp c m
            (cardinalBasis d ρ m (xNodesOf h k) (fun a ↦ xNodesOf h (stencilIdx k a)) j)
            (xNodesOf h k)
        else 0| ≤
        C * h ^ (-(maxActiveOrder c m (xNodes k) : ℤ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : stencilIdx k j = i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), hxk, hst]
      exact iske_cardinalBasis_op_bound hρ c (xNodes k) hunit j hord h hh
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (zpow_nonneg hh.1.le _)
  have hpow : h ^ maxActiveOrder c m (xNodes k) *
      h ^ (-(maxActiveOrder c m (xNodes k) : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hh.1.ne')]
  calc
    h ^ maxActiveOrder c m (xNodes k) *
        |∑ j : Fin n, if stencilIdx k j = i then
            linearDiffOp c m
              (cardinalBasis d ρ m (xNodesOf h k) (fun a ↦ xNodesOf h (stencilIdx k a)) j)
              (xNodesOf h k)
          else 0|
        ≤ h ^ maxActiveOrder c m (xNodes k) *
            (C * h ^ (-(maxActiveOrder c m (xNodes k) : ℤ))) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hh.1.le _)
    _ = C * (h ^ maxActiveOrder c m (xNodes k) *
          h ^ (-(maxActiveOrder c m (xNodes k) : ℤ))) := by ring
    _ = C := by rw [hpow, mul_one]

/-- Asymptotic $O(1)$ boundedness of the row-preconditioned collocation matrix $G_n D_{n,m}(h)$
as $h \to 0^+$. -/
theorem rowScale_globalCollocMatrix_isBigO {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k i : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    (fun h ↦ (rowScaleMatrix c m xNodes (fun _ ↦ h) *
        globalCollocMatrix (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx) k i)
      =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, _, hC⟩ :=
    rowScale_globalCollocMatrix_bound hρ c xNodes xNodesOf stencilIdx k i hunit hord hx
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  simpa [Real.norm_eq_abs] using hC h hh

/-- Explicit $O(h^{-|\boldsymbol{\alpha}_{k,*}|})$ bound on the `(k, i)` entry of the global
collocation matrix $D_{n,m}(h)$ for $h \in (0, 1]$ (`main.tex:545`). -/
theorem globalCollocMatrix_rescaled_bound {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k i : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |globalCollocMatrix (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx k i| ≤
        C * h ^ (-(maxActiveOrder c m (xNodes k) : ℤ)) := by
  let C : ℝ := ∑ j : Fin n, ∑ α' : MvPolynomial.PrincipalLattice d m,
    |c α'.1 (xNodes k) * partialDeriv α'.1 (cardinalBasis d ρ m 0 v j) 0|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun h hh ↦ ?_⟩
  obtain ⟨hxk, hst⟩ := hx h hh
  rw [globalCollocMatrix_def, Matrix.of_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : stencilIdx k j = i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), hxk, hst]
    exact iske_cardinalBasis_op_bound hρ c (xNodes k) hunit j hord h hh
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (zpow_nonneg hh.1.le _)

/-- Asymptotic scaling $[D_{n,m}(h)]_{ki} = O(h^{-|\boldsymbol{\alpha}_{k,*}|})$ as $h \to 0^+$
(`main.tex:545`). -/
theorem globalCollocMatrix_rescaled_isBigO {d ρ m N n : ℕ} (hρ : Odd ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (xNodesOf : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k i : Fin N)
    {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m v))
    (hord : ∀ α' : MvPolynomial.PrincipalLattice d m, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ (0 : EuclideanSpace ℝ (Fin d)) ∉ Set.range v)
    (hx : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      xNodesOf h k = xNodes k ∧
        (fun j ↦ xNodesOf h (stencilIdx k j)) = rescaledStencil (xNodes k) v h) :
    (fun h ↦ globalCollocMatrix (ρ := ρ) (m := m) c (xNodesOf h) stencilIdx k i)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (-(maxActiveOrder c m (xNodes k) : ℤ)) := by
  obtain ⟨C, _, hC⟩ :=
    globalCollocMatrix_rescaled_bound hρ c xNodes xNodesOf stencilIdx k i hunit hord hx
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hh.1 _)]
  exact hC h hh

end RowPreconditioning

end Papers.arxiv_2607_14057

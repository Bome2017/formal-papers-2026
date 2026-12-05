module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus M. Noack, Maher B. Alghalayini, Mark
   D. Risser, "A General Kernel Framework for Non-CND Distance Measures Using |D|-Dimensional
   Sparse Landmark Embeddings", arXiv:2609.19083 (v2), https://arxiv.org/abs/2609.19083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19083.Defs
public import Papers.arxiv_2609_19083.KernelPSD
public import Papers.arxiv_2609_19083.FidelityAndSmoothness
public import Papers.arxiv_2609_19083.SparsityAndScaling
public import PaperLib.Analysis.PositiveDefinite.Universal
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Expressivity, Distance-Concentration Mitigation, and Stationary Kernel Reduction

Formalization of Theorems 3, 6, and 7 of Noack, Alghalayini, and Risser (`arXiv:2609.19083v2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Expressivity and universal approximation (Appendix A.4, Theorem 3, `thm:express`)**:
   universality of `rbfKernel σ ℓ` on compact subsets of inner product spaces
   (`isUniversalKernel_rbfKernel_of_isCompact`), pullback universality along continuous injective
   embeddings (`isUniversalKernel_composed_rbfKernel`), uniform approximation in `RKHS.OfKernel`
   (`exists_rkhs_ofKernel_uniform_approx`), exact isometric equivalence with `RKHS.PullbackSpace`
   (`rkhs_composed_rbfKernel_equiv_pullbackSpace`, `exists_pullback_rkhs_uniform_approx`), and
   specialization to `sleRbfKernel` under local distance-profile separation
   (`isUniversalKernel_sleRbfKernel`, `exists_sleRbfKernel_rkhs_uniform_approx`).
2. **Mitigation of distance concentration (Appendix A.7, Theorem 6, `thm:concentration`)**:
   exact inner-product locality (`inner_bumpEmbedding_ne_zero_iff`, `inner_sleEmbedding_pos_iff`,
   `inner_sleEmbedding_ne_zero_iff`), disjoint-support orthogonality and kernel factorization
   (`inner_eq_zero_of_disjoint_support`, `norm_sub_sq_eq_add_of_disjoint_support`,
   `sleRbfKernel_eq_of_disjoint_support`, `sleRbfKernel_le_of_disjoint_support_of_norm_sq_ge`),
   product-measure overlap vanishing (`prob_overlap_le_sum_sq`, `tendsto_prob_overlap_zero`), and
   local discrimination (`sleRbfKernel_gt_disjoint_iff`, `sleRbfKernel_local_discrimination`).
3. **Reducibility to stationary RBF kernels (Appendix A.8, Theorem 7, `thm:reduce`)**:
   dense support and exact distance-profile dependence inside all bump radii
   (`activeSupport_sleEmbedding_eq_univ_of_lt_radii`, `l0Norm_sleEmbedding_eq_of_lt_radii`,
   `sleRbfKernel_eq_distance_profile_of_lt_radii`), large-radius scaling
   (`tendsto_sleBump_const_beta`, `tendsto_sleBump_quadratic_beta`), CND stationary RBF positivity
   (`posSemidef_stationary_rbf_of_cnd_sq`), general squared-distance convergence
   (`tendsto_composed_rbfKernel_of_sq_dist_tendsto`), and an explicit constructive sequence of
   `sleRbfKernel`s on `ℝ` converging to the stationary RBF kernel
   (`exists_sle_sequence_tendsto_stationary_rbf_real`).

## Source correspondence

`sle_paper_revised.tex` (`arXiv:2609.19083v2`):
* Appendix A.4, Theorem 3 (`thm:express`, lines 739–768).
* Appendix A.7, Theorem 6 (`thm:concentration`, lines 854–880).
* Appendix A.8, Theorem 7 (`thm:reduce`, lines 883–911).

## Formalization notes

In Theorem 7, taking `r_i → ∞` with fixed `a_i, β_i` gives `sleBump a r β d → a`
(`tendsto_sleBump_const_beta`), whereas the quadratic scaling `β = r ^ 2 / (2 * s ^ 2)` recovers
`a * exp (-d ^ 2 / (2 * s ^ 2))` (`tendsto_sleBump_quadratic_beta`). General squared-distance
convergence to the stationary RBF kernel is proved in
`tendsto_composed_rbfKernel_of_sq_dist_tendsto`,
and an explicit constructive sequence of `sleRbfKernel`s on `ℝ` with `d(u, v) = |u - v|` is given in
`exists_sle_sequence_tendsto_stationary_rbf_real`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_19083

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Expressivity and Universal Approximation -/

section Expressivity

/-- Universality of `rbfKernel σ ℓ` on any compact subset `K : Set E` of a real inner product
space `E` when `σ ≠ 0` and `ℓ ≠ 0`. -/
theorem isUniversalKernel_rbfKernel_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsCompact K) {σ ℓ : ℝ}
    (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) :
    TauCeti.IsUniversalKernel (fun z z' : K ↦ rbfKernel σ ℓ (z : E) (z' : E)) := by
  have hc : 0 < 1 / (2 * ℓ ^ 2) := by positivity
  have huniv := (TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact hK hc).const_mul
    (pow_ne_zero 2 hσ)
  have heq : (fun z z' : K ↦ σ ^ 2 * Real.exp (-(1 / (2 * ℓ ^ 2)) * ‖(z : E) - (z' : E)‖ ^ 2)) =
      fun z z' : K ↦ rbfKernel σ ℓ (z : E) (z' : E) := by
    ext z z'
    rw [rbfKernel_def]
    congr 2
    ring
  rwa [heq] at huniv

/-- Universality of `composedKernel (rbfKernel σ ℓ) φ` on any compact space `X` when
`φ : X → E` is continuous and injective into a real inner product space `E`, with `σ ≠ 0` and
`ℓ ≠ 0`. -/
theorem isUniversalKernel_composed_rbfKernel {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : X → E}
    (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) {σ ℓ : ℝ}
    (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) :
    TauCeti.IsUniversalKernel (composedKernel (rbfKernel σ ℓ) φ) := by
  let Z : Set E := Set.range φ
  have hZ_comp : IsCompact Z := isCompact_range hφ_cont
  let emb : Topology.IsClosedEmbedding φ := hφ_cont.isClosedEmbedding hφ_inj
  let e : X ≃ₜ Z := emb.toIsEmbedding.toHomeomorph
  have hrbf : TauCeti.IsUniversalKernel (fun z z' : Z ↦ rbfKernel σ ℓ (z : E) (z' : E)) :=
    isUniversalKernel_rbfKernel_of_isCompact hZ_comp hσ hℓ
  have htrans := (TauCeti.isUniversalKernel_comp_homeomorph_iff
    (fun z z' : Z ↦ rbfKernel σ ℓ (z : E) (z' : E)) e).mpr hrbf
  have heq : (fun x x' : X ↦ rbfKernel σ ℓ ((e x : Z) : E) ((e x' : Z) : E)) =
      composedKernel (rbfKernel σ ℓ) φ := by
    ext x x'
    have hx : ((e x : Z) : E) = φ x := emb.toIsEmbedding.toHomeomorph_apply_coe x
    have hx' : ((e x' : Z) : E) = φ x' := emb.toIsEmbedding.toHomeomorph_apply_coe x'
    rw [hx, hx', composedKernel_def]
  rwa [heq] at htrans

private lemma exists_rkhs_ofKernel_coe_eq_of_mem_span {X : Type*} [TopologicalSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    [Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef]
    {g : C(X, ℝ)} (hg : g ∈ Submodule.span ℝ {h : C(X, ℝ) | ∃ x, ⇑h = k x}) :
    ∃ u : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k), ∀ y : X, u y = g y := by
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k)
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, hgx⟩ := hx
    refine ⟨RKHS.kerFun H x 1, fun y ↦ ?_⟩
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
    have hsymm : k y x = k x y := by
      simpa using (hk.isHermitian.apply y x).symm
    rw [hsymm]
    exact (congrFun hgx y).symm
  | zero => exact ⟨0, fun y ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁
    obtain ⟨u₂, hu₂⟩ := ih₂
    exact ⟨u₁ + u₂, fun y ↦ by simp [hu₁ y, hu₂ y]⟩
  | smul c _ _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨c • u, fun y ↦ by simp [hu y]⟩

private lemma exists_pullback_coe_eq_of_mem_span {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {φ : X → E} {σ ℓ : ℝ}
    [Fact (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)).PosSemidef]
    {g : C(X, ℝ)}
    (hg : g ∈ Submodule.span ℝ {h : C(X, ℝ) | ∃ x, ⇑h = composedKernel (rbfKernel σ ℓ) φ x}) :
    ∃ h : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)),
      ∀ y : X, h (φ y) = g y := by
  let H_rbf := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ))
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, hgx⟩ := hx
    refine ⟨RKHS.kerFun H_rbf (φ x) 1, fun y ↦ ?_⟩
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply, mul_one, rbfKernel_symm]
    have hxy := congrFun hgx y
    rw [composedKernel_def] at hxy
    exact hxy.symm
  | zero => exact ⟨0, fun y ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁
    obtain ⟨u₂, hu₂⟩ := ih₂
    exact ⟨u₁ + u₂, fun y ↦ by simp [hu₁ y, hu₂ y]⟩
  | smul c _ _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨c • u, fun y ↦ by simp [hu y]⟩

private lemma iSup_abs_sub_lt_of_dist_lt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f g : C(X, ℝ)} {ε : ℝ} (hε : 0 < ε) (hdist : dist f g < ε) :
    ⨆ x : X, |f x - g x| < ε := by
  by_cases hX : Nonempty X
  · have hle : ⨆ x : X, |f x - g x| ≤ dist f g := by
      refine ciSup_le fun x ↦ ?_
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist x
    exact hle.trans_lt hdist
  · have : IsEmpty X := not_nonempty_iff.mp hX
    rw [Real.iSup_of_isEmpty]
    exact hε

/-- Uniform approximation in `RKHS.OfKernel` for `composedKernel (rbfKernel σ ℓ) φ` when `X` is
compact and `φ : X → E` is continuous and injective with `σ ≠ 0` and `ℓ ≠ 0`. -/
theorem exists_rkhs_ofKernel_uniform_approx {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : X → E}
    (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) {σ ℓ : ℝ}
    (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    [Fact (TauCeti.positiveDefiniteKernelOperator
      (composedKernel (rbfKernel σ ℓ) φ)).PosSemidef]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : RKHS.OfKernel
        (TauCeti.positiveDefiniteKernelOperator (composedKernel (rbfKernel σ ℓ) φ)),
      (∀ x : X, |f x - g x| < ε) ∧ ⨆ x : X, |f x - g x| < ε := by
  let k := composedKernel (rbfKernel σ ℓ) φ
  have hk_psd : Matrix.PosSemidef k := posSemidef_composedKernel (posSemidef_rbfKernel σ ℓ) φ
  have hk_univ : TauCeti.IsUniversalKernel k :=
    isUniversalKernel_composed_rbfKernel hφ_cont hφ_inj hσ hℓ
  obtain ⟨gC, hgC_mem, hgC_dist⟩ := Metric.mem_closure_iff.mp
    (((TauCeti.isUniversalKernel_def k).mp hk_univ).closure_eq ▸ Set.mem_univ f) ε hε
  obtain ⟨g, hg_coe⟩ := exists_rkhs_ofKernel_coe_eq_of_mem_span hk_psd hgC_mem
  refine ⟨g, fun x ↦ ?_, ?_⟩
  · rw [hg_coe x, ← Real.dist_eq]
    exact (ContinuousMap.dist_lt_iff hε).mp hgC_dist x
  · simpa only [hg_coe] using iSup_abs_sub_lt_of_dist_lt hε hgC_dist

/-- Exact isometric equivalence between the pullback RKHS `RKHS.PullbackSpace H_rbf φ` and
`RKHS.OfKernel` of `composedKernel (rbfKernel σ ℓ) φ`, preserving underlying functions `X → ℝ`. -/
theorem rkhs_composed_rbfKernel_equiv_pullbackSpace {X E : Type*} [NormedAddCommGroup E]
    (φ : X → E) (σ ℓ : ℝ)
    [Fact (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)).PosSemidef]
    [Fact (TauCeti.positiveDefiniteKernelOperator
      (composedKernel (rbfKernel σ ℓ) φ)).PosSemidef] :
    ∃ U :
        RKHS.PullbackSpace
            (RKHS.OfKernel
              (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ))) φ ≃ₗᵢ[ℝ]
          RKHS.OfKernel
            (TauCeti.positiveDefiniteKernelOperator (composedKernel (rbfKernel σ ℓ) φ)),
      ∀ (q : RKHS.PullbackSpace
          (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ))) φ)
        (x : X), U q x = q x := by
  refine (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℝ)).mpr ?_
  funext x₁ x₂
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [RKHS.kernel_pullbackSpace, RKHS.OfKernel.kernel_ofKernel, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, TauCeti.positiveDefiniteKernelOperator_apply,
    composedKernel_def]

/-- Exact function-space characterization: functions in the RKHS of
`composedKernel (rbfKernel σ ℓ) φ` are precisely compositions `h ∘ φ` with `h ∈ H_rbf`. -/
theorem rkhs_composed_rbfKernel_eq_comp {X E : Type*} [NormedAddCommGroup E]
    (φ : X → E) (σ ℓ : ℝ)
    [Fact (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)).PosSemidef]
    [Fact (TauCeti.positiveDefiniteKernelOperator
      (composedKernel (rbfKernel σ ℓ) φ)).PosSemidef] :
    (∀ g : RKHS.OfKernel
        (TauCeti.positiveDefiniteKernelOperator (composedKernel (rbfKernel σ ℓ) φ)),
      ∃ h : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)),
        ∀ x : X, g x = h (φ x)) ∧
    (∀ h : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)),
      ∃ g : RKHS.OfKernel
          (TauCeti.positiveDefiniteKernelOperator (composedKernel (rbfKernel σ ℓ) φ)),
        ∀ x : X, g x = h (φ x)) := by
  obtain ⟨U, hU⟩ := rkhs_composed_rbfKernel_equiv_pullbackSpace φ σ ℓ
  constructor
  · intro g
    obtain ⟨h, hh⟩ := Submodule.Quotient.mk_surjective _ (U.symm g)
    refine ⟨h, fun x ↦ ?_⟩
    have hq := hU (U.symm g) x
    rw [U.apply_symm_apply] at hq
    rw [hq, ← hh, RKHS.pullbackSpace_mk_apply]
  · intro h
    refine ⟨U (Submodule.Quotient.mk h), fun x ↦ ?_⟩
    rw [hU, RKHS.pullbackSpace_mk_apply]

/-- Uniform approximation via elements `h : H_rbf` (defining `[h] : RKHS.PullbackSpace H_rbf φ`)
for every `f : C(X, ℝ)` and `ε > 0`. -/
theorem exists_pullback_rkhs_uniform_approx {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : X → E}
    (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) {σ ℓ : ℝ}
    (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    [Fact (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)).PosSemidef]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (rbfKernel (E := E) σ ℓ)),
      (∀ x : X, |f x - h (φ x)| < ε) ∧ ⨆ x : X, |f x - h (φ x)| < ε := by
  let k := composedKernel (rbfKernel σ ℓ) φ
  have hk_univ : TauCeti.IsUniversalKernel k :=
    isUniversalKernel_composed_rbfKernel hφ_cont hφ_inj hσ hℓ
  obtain ⟨gC, hgC_mem, hgC_dist⟩ := Metric.mem_closure_iff.mp
    (((TauCeti.isUniversalKernel_def k).mp hk_univ).closure_eq ▸ Set.mem_univ f) ε hε
  obtain ⟨h, hh⟩ := exists_pullback_coe_eq_of_mem_span hgC_mem
  refine ⟨h, fun x ↦ ?_, ?_⟩
  · rw [hh x, ← Real.dist_eq]
    exact (ContinuousMap.dist_lt_iff hε).mp hgC_dist x
  · simpa only [hh] using iSup_abs_sub_lt_of_dist_lt hε hgC_dist

/-- Universality of `sleRbfKernel` on a compact space `X` when bump parameters are positive,
landmark distance profiles are continuous and nonnegative, and local distance profiles separate
points. -/
theorem isUniversalKernel_sleRbfKernel {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i)
    (hd_nonneg : ∀ x i, 0 ≤ d x (landmarks i))
    (hd_cont : ∀ i, Continuous (fun x ↦ d x (landmarks i)))
    (hsep : ∀ x x' : X,
      (∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r i →
          d x (landmarks i) = d x' (landmarks i)) →
      x = x')
    {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) :
    TauCeti.IsUniversalKernel (sleRbfKernel d landmarks a r β σ ℓ) := by
  have heq : sleRbfKernel d landmarks a r β σ ℓ =
      composedKernel (rbfKernel σ ℓ) (sleEmbedding d landmarks a r β) := by
    ext x x'
    rw [sleRbfKernel_def, composedKernel_def]
  rw [heq]
  exact isUniversalKernel_composed_rbfKernel
    (continuous_sleEmbedding d landmarks a r β hr hβ hd_cont)
    (sleEmbedding_injective_of_local_dist_separates d landmarks a r β ha hr hβ hd_nonneg hsep)
    hσ hℓ

/-- Full SLE-RBF uniform approximation theorem: under positive bump parameters, continuous
nonnegative distance profiles, and local distance-profile separation on a compact space `X`, both
`RKHS.OfKernel (positiveDefiniteKernelOperator (sleRbfKernel ...))` and
`RKHS.PullbackSpace H_rbf (sleEmbedding ...)` uniformly approximate every `f : C(X, ℝ)` within
`< ε`. -/
theorem exists_sleRbfKernel_rkhs_uniform_approx {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i)
    (hd_nonneg : ∀ x i, 0 ≤ d x (landmarks i))
    (hd_cont : ∀ i, Continuous (fun x ↦ d x (landmarks i)))
    (hsep : ∀ x x' : X,
      (∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r i →
          d x (landmarks i) = d x' (landmarks i)) →
      x = x')
    {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    [Fact (TauCeti.positiveDefiniteKernelOperator
      (sleRbfKernel d landmarks a r β σ ℓ)).PosSemidef]
    [Fact (TauCeti.positiveDefiniteKernelOperator
      (rbfKernel (E := EuclideanSpace ℝ (Fin m)) σ ℓ)).PosSemidef]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (∃ g : RKHS.OfKernel
        (TauCeti.positiveDefiniteKernelOperator (sleRbfKernel d landmarks a r β σ ℓ)),
      (∀ x : X, |f x - g x| < ε) ∧ ⨆ x : X, |f x - g x| < ε) ∧
    (∃ h : RKHS.OfKernel
        (TauCeti.positiveDefiniteKernelOperator
          (rbfKernel (E := EuclideanSpace ℝ (Fin m)) σ ℓ)),
      (∀ x : X, |f x - h (sleEmbedding d landmarks a r β x)| < ε) ∧
      ⨆ x : X, |f x - h (sleEmbedding d landmarks a r β x)| < ε) := by
  have hcont := continuous_sleEmbedding d landmarks a r β hr hβ hd_cont
  have hinj := sleEmbedding_injective_of_local_dist_separates
    d landmarks a r β ha hr hβ hd_nonneg hsep
  have hk_eq : sleRbfKernel d landmarks a r β σ ℓ =
      composedKernel (rbfKernel σ ℓ) (sleEmbedding d landmarks a r β) := by
    ext x x'
    rw [sleRbfKernel_def, composedKernel_def]
  refine ⟨?_, exists_pullback_rkhs_uniform_approx hcont hinj hσ hℓ f hε⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (composedKernel (rbfKernel σ ℓ) (sleEmbedding d landmarks a r β))).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_rbfKernel_embedding _ σ ℓ)⟩
  obtain ⟨g₀, hg₀_pt, hg₀_sup⟩ := exists_rkhs_ofKernel_uniform_approx hcont hinj hσ hℓ f hε
  have hker_eq :
      RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator
        (composedKernel (rbfKernel σ ℓ) (sleEmbedding d landmarks a r β)))) =
      RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator
        (sleRbfKernel d landmarks a r β σ ℓ))) := by
    rw [RKHS.OfKernel.kernel_ofKernel, RKHS.OfKernel.kernel_ofKernel, ← hk_eq]
  refine ⟨RKHS.equiv hker_eq g₀, fun x ↦ ?_, ?_⟩
  · have hcoe := congrFun (RKHS.coe_equiv hker_eq g₀) x
    rw [hcoe]
    exact hg₀_pt x
  · have hcoe : (fun x : X ↦ (RKHS.equiv hker_eq g₀) x) = fun x : X ↦ g₀ x :=
      RKHS.coe_equiv hker_eq g₀
    simp_rw [hcoe]
    exact hg₀_sup

end Expressivity

/-! ### Mitigation of Distance Concentration in High Dimensions -/

section Concentration

/-- Nonnegativity of the embedding inner product `⟪bumpEmbedding ..., bumpEmbedding ...⟫_ℝ` for
nonnegative bump functions on nonnegative distances. -/
theorem inner_bumpEmbedding_nonneg {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i)) (hdx' : ∀ i, 0 ≤ d x' (landmarks i))
    (hb_nonneg : ∀ i t, 0 ≤ t → 0 ≤ b i t) :
    0 ≤ ⟪bumpEmbedding d landmarks b x, bumpEmbedding d landmarks b x'⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, bumpEmbedding_apply, bumpEmbedding_apply]
  exact mul_nonneg (hb_nonneg i _ (hdx' i)) (hb_nonneg i _ (hdx i))

/-- Locality characterization for general bump embeddings: `⟪φ(x), φ(x')⟫ ≠ 0` if and only if
`x` and `x'` share at least one active landmark support `d x x_i < r_i ∧ d x' x_i < r_i`. -/
theorem inner_bumpEmbedding_ne_zero_iff {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (r : Fin m → ℝ) (b : Fin m → ℝ → ℝ) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i)) (hdx' : ∀ i, 0 ≤ d x' (landmarks i))
    (hb_nonneg : ∀ i t, 0 ≤ t → 0 ≤ b i t)
    (hb_ne_zero : ∀ i t, 0 ≤ t → (b i t ≠ 0 ↔ t < r i)) :
    ⟪bumpEmbedding d landmarks b x, bumpEmbedding d landmarks b x'⟫_ℝ ≠ 0 ↔
      ∃ i : Fin m, d x (landmarks i) < r i ∧ d x' (landmarks i) < r i := by
  rw [PiLp.inner_apply]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ⟪bumpEmbedding d landmarks b x i, bumpEmbedding d landmarks b x' i⟫_ℝ := fun i _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, bumpEmbedding_apply, bumpEmbedding_apply]
    exact mul_nonneg (hb_nonneg i _ (hdx' i)) (hb_nonneg i _ (hdx i))
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg, not_forall]
  refine exists_congr fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, RCLike.inner_apply, conj_trivial,
    bumpEmbedding_apply, mul_eq_zero, not_or, hb_ne_zero i _ (hdx' i), hb_ne_zero i _ (hdx i)]
  tauto

/-- Strict positivity equivalence for `⟪bumpEmbedding ..., bumpEmbedding ...⟫_ℝ`. -/
theorem inner_bumpEmbedding_pos_iff {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (r : Fin m → ℝ) (b : Fin m → ℝ → ℝ) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i)) (hdx' : ∀ i, 0 ≤ d x' (landmarks i))
    (hb_nonneg : ∀ i t, 0 ≤ t → 0 ≤ b i t)
    (hb_ne_zero : ∀ i t, 0 ≤ t → (b i t ≠ 0 ↔ t < r i)) :
    0 < ⟪bumpEmbedding d landmarks b x, bumpEmbedding d landmarks b x'⟫_ℝ ↔
      ∃ i : Fin m, d x (landmarks i) < r i ∧ d x' (landmarks i) < r i := by
  rw [← inner_bumpEmbedding_ne_zero_iff d landmarks r b hdx hdx' hb_nonneg hb_ne_zero]
  exact ⟨ne_of_gt, fun hne ↦
    lt_of_le_of_ne (inner_bumpEmbedding_nonneg d landmarks b hdx hdx' hb_nonneg) hne.symm⟩

/-- Locality characterization for `sleEmbedding` (`⟪φ(x), φ(x')⟫ ≠ 0`). -/
theorem inner_sleEmbedding_ne_zero_iff {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i)) (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    ⟪sleEmbedding d landmarks a r β x, sleEmbedding d landmarks a r β x'⟫_ℝ ≠ 0 ↔
      ∃ i : Fin m, d x (landmarks i) < r i ∧ d x' (landmarks i) < r i := by
  simp only [sleEmbedding_def]
  exact inner_bumpEmbedding_ne_zero_iff d landmarks r (fun i t ↦ sleBump (a i) (r i) (β i) t)
    hdx hdx' (fun i t _ ↦ sleBump_nonneg (ha i).le (r i) (β i) t)
    (fun i t ht ↦ sleBump_ne_zero_iff_of_nonneg t (ha i).ne' ht)

/-- Strict positivity characterization for `⟪sleEmbedding ..., sleEmbedding ...⟫_ℝ`. -/
theorem inner_sleEmbedding_pos_iff {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i)) (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    0 < ⟪sleEmbedding d landmarks a r β x, sleEmbedding d landmarks a r β x'⟫_ℝ ↔
      ∃ i : Fin m, d x (landmarks i) < r i ∧ d x' (landmarks i) < r i := by
  simp only [sleEmbedding_def]
  exact inner_bumpEmbedding_pos_iff d landmarks r (fun i t ↦ sleBump (a i) (r i) (β i) t)
    hdx hdx' (fun i t _ ↦ sleBump_nonneg (ha i).le (r i) (β i) t)
    (fun i t ht ↦ sleBump_ne_zero_iff_of_nonneg t (ha i).ne' ht)

/-- Disjoint active supports imply orthogonality `⟪u, v⟫_ℝ = 0`. -/
theorem inner_eq_zero_of_disjoint_support {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hdisj : Disjoint (activeSupport u) (activeSupport v)) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  by_cases hu : i ∈ activeSupport u
  · have hv : i ∉ activeSupport v := Finset.disjoint_left.mp hdisj hu
    rw [mem_activeSupport, not_not] at hv
    simp [hv]
  · rw [mem_activeSupport, not_not] at hu
    simp [hu]

/-- Disjoint active supports satisfy the Pythagorean decomposition `‖u - v‖² = ‖u‖² + ‖v‖²`. -/
theorem norm_sub_sq_eq_add_of_disjoint_support {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hdisj : Disjoint (activeSupport u) (activeSupport v)) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_eq_zero_of_disjoint_support hdisj, mul_zero, sub_zero]

/-- If `x` and `x'` share no landmark balls `{i | d x x_i < r_i}`, their SLE embeddings have
disjoint active supports. -/
theorem disjoint_activeSupport_sleEmbedding_of_disjoint_balls {X : Type*} {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ) {x x' : X}
    (hdisj : ∀ i : Fin m, ¬ (d x (landmarks i) < r i ∧ d x' (landmarks i) < r i)) :
    Disjoint (activeSupport (sleEmbedding d landmarks a r β x))
      (activeSupport (sleEmbedding d landmarks a r β x')) := by
  rw [Finset.disjoint_left]
  intro i hx hx'
  rw [mem_activeSupport, sleEmbedding_apply] at hx hx'
  have h1 : d x (landmarks i) < r i := by
    by_contra hnot
    exact hx (sleBump_of_le _ (not_lt.mp hnot))
  have h2 : d x' (landmarks i) < r i := by
    by_contra hnot
    exact hx' (sleBump_of_le _ (not_lt.mp hnot))
  exact hdisj i ⟨h1, h2⟩

/-- Exact disjoint-support formula for `sleRbfKernel`. -/
theorem sleRbfKernel_eq_of_disjoint_support {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) {x x' : X}
    (hdisj : ∀ i : Fin m, ¬ (d x (landmarks i) < r i ∧ d x' (landmarks i) < r i)) :
    sleRbfKernel d landmarks a r β σ ℓ x x' =
      σ ^ 2 * Real.exp
        (-((‖sleEmbedding d landmarks a r β x‖ ^ 2 +
            ‖sleEmbedding d landmarks a r β x'‖ ^ 2) / (2 * ℓ ^ 2))) := by
  have hs : Disjoint (activeSupport (sleEmbedding d landmarks a r β x))
      (activeSupport (sleEmbedding d landmarks a r β x')) :=
    disjoint_activeSupport_sleEmbedding_of_disjoint_balls d landmarks a r β hdisj
  rw [sleRbfKernel_def, rbfKernel_def, norm_sub_sq_eq_add_of_disjoint_support hs]

/-- Quantitative suppression bound on disjoint-support pairs: whenever the combined squared
embedding norm is at least `c > 0`, `sleRbfKernel` is bounded strictly below `σ ^ 2` by
`σ ^ 2 * exp (-c / (2 * ℓ ^ 2))`. -/
theorem sleRbfKernel_le_of_disjoint_support_of_norm_sq_ge {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) {σ ℓ c : ℝ}
    (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) (hc : 0 < c) {x x' : X}
    (hdisj : ∀ i : Fin m, ¬ (d x (landmarks i) < r i ∧ d x' (landmarks i) < r i))
    (hnorm : c ≤ ‖sleEmbedding d landmarks a r β x‖ ^ 2 +
      ‖sleEmbedding d landmarks a r β x'‖ ^ 2) :
    sleRbfKernel d landmarks a r β σ ℓ x x' ≤ σ ^ 2 * Real.exp (-(c / (2 * ℓ ^ 2))) ∧
      σ ^ 2 * Real.exp (-(c / (2 * ℓ ^ 2))) < σ ^ 2 := by
  rw [sleRbfKernel_eq_of_disjoint_support d landmarks a r β σ ℓ hdisj]
  have hden : 0 < 2 * ℓ ^ 2 := by positivity
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  constructor
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hσ2.le
    exact neg_le_neg (div_le_div_of_nonneg_right hnorm hden.le)
  · have hexp : Real.exp (-(c / (2 * ℓ ^ 2))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hden))
    simpa only [mul_one] using mul_lt_mul_of_pos_left hexp hσ2

/-- Product-measure union bound on the overlap event `{p : X × X | ∃ i, ...}`. -/
theorem prob_overlap_le_sum_sq {X : Type*} {m : ℕ} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ) (landmarks : Fin m → X)
    (r : Fin m → ℝ) :
    (μ.prod μ).real
        {p : X × X | ∃ i : Fin m, d p.1 (landmarks i) < r i ∧ d p.2 (landmarks i) < r i} ≤
      ∑ i : Fin m, (μ.real {x | d x (landmarks i) < r i}) ^ 2 := by
  let B : Fin m → Set X := fun i ↦ {x | d x (landmarks i) < r i}
  have hev : {p : X × X | ∃ i : Fin m, d p.1 (landmarks i) < r i ∧ d p.2 (landmarks i) < r i} =
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), B i ×ˢ B i := by
    ext ⟨x, x'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_prod,
      B]
  rw [hev]
  refine (measureReal_biUnion_finset_le Finset.univ (fun i ↦ B i ×ˢ B i)).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_prod_prod, sq]

/-- Asymptotic vanishing of the product-measure overlap probability as the number of landmarks
`m + 1 → ∞` when individual ball probabilities scale as `O(1 / (m + 1))`. -/
theorem tendsto_prob_overlap_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → X → ℝ)
    (landmarks : (m : ℕ) → Fin (m + 1) → X) (r : (m : ℕ) → Fin (m + 1) → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hball : ∀ m i, μ.real {x | d x (landmarks m i) < r m i} ≤ C / ((m + 1 : ℕ) : ℝ)) :
    Tendsto
      (fun m : ℕ ↦
        (μ.prod μ).real
          {p : X × X | ∃ i : Fin (m + 1), d p.1 (landmarks m i) < r m i ∧
            d p.2 (landmarks m i) < r m i})
      atTop (nhds 0) := by
  have hlim_rhs : Tendsto (fun m : ℕ ↦ C ^ 2 / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_const_nhds (x := C ^ 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs ?_ ?_
  · intro m
    exact measureReal_nonneg
  · intro m
    have hM_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsum : ∑ i : Fin (m + 1), (μ.real {x | d x (landmarks m i) < r m i}) ^ 2 ≤
        C ^ 2 / ((m + 1 : ℕ) : ℝ) := by
      calc ∑ i : Fin (m + 1), (μ.real {x | d x (landmarks m i) < r m i}) ^ 2
          ≤ ∑ _ : Fin (m + 1), (C / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (sq_le_sq₀ measureReal_nonneg (div_nonneg hC hM_pos.le)).mpr (hball m i)
        _ = ((m + 1 : ℕ) : ℝ) * (C / ((m + 1 : ℕ) : ℝ)) ^ 2 := by simp
        _ = C ^ 2 / ((m + 1 : ℕ) : ℝ) := by
            field_simp [hM_pos.ne']
    exact (prob_overlap_le_sum_sq μ d (landmarks m) (r m)).trans hsum

/-- Exact factorization of `sleRbfKernel` into its disjoint-support baseline multiplied by the
overlap factor `exp (⟪φ(x), φ(x')⟫ / ℓ ^ 2)`. -/
theorem sleRbfKernel_eq_disjoint_mul_exp_inner {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) (hℓ : ℓ ≠ 0) (x x' : X) :
    sleRbfKernel d landmarks a r β σ ℓ x x' =
      (σ ^ 2 * Real.exp
        (-((‖sleEmbedding d landmarks a r β x‖ ^ 2 +
            ‖sleEmbedding d landmarks a r β x'‖ ^ 2) / (2 * ℓ ^ 2)))) *
        Real.exp
          (⟪sleEmbedding d landmarks a r β x, sleEmbedding d landmarks a r β x'⟫_ℝ / ℓ ^ 2) := by
  rw [sleRbfKernel_def, rbfKernel_def, norm_sub_sq_real, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hℓ]
  ring

/-- Local discrimination equivalence: when `0 < a i`, `σ ≠ 0`, and `ℓ ≠ 0`, `sleRbfKernel`
strictly exceeds the disjoint-support value if and only if `x` and `x'` share at least one
active landmark support. -/
theorem sleRbfKernel_gt_disjoint_iff {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (ha : ∀ i, 0 < a i) (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i)) (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    σ ^ 2 * Real.exp
        (-((‖sleEmbedding d landmarks a r β x‖ ^ 2 +
            ‖sleEmbedding d landmarks a r β x'‖ ^ 2) / (2 * ℓ ^ 2))) <
        sleRbfKernel d landmarks a r β σ ℓ x x' ↔
      ∃ i : Fin m, d x (landmarks i) < r i ∧ d x' (landmarks i) < r i := by
  rw [sleRbfKernel_eq_disjoint_mul_exp_inner d landmarks a r β σ ℓ hℓ x x']
  have hbase_pos : 0 < σ ^ 2 * Real.exp
      (-((‖sleEmbedding d landmarks a r β x‖ ^ 2 +
          ‖sleEmbedding d landmarks a r β x'‖ ^ 2) / (2 * ℓ ^ 2))) :=
    mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _)
  rw [lt_mul_iff_one_lt_right hbase_pos, Real.one_lt_exp_iff,
    div_pos_iff_of_pos_right (sq_pos_of_ne_zero hℓ)]
  exact inner_sleEmbedding_pos_iff d landmarks a r β ha hdx hdx'

/-- Preservation of informative local structure: any pair `(x, x')` whose `sleRbfKernel` value
strictly exceeds the disjoint-support baseline must share at least one landmark support
`{i | d x x_i < r_i ∧ d x' x_i < r_i}` (even without `0 < a i` or `ℓ ≠ 0`). -/
theorem sleRbfKernel_local_discrimination {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) {x x' : X}
    (hlt :
      σ ^ 2 * Real.exp
          (-((‖sleEmbedding d landmarks a r β x‖ ^ 2 +
              ‖sleEmbedding d landmarks a r β x'‖ ^ 2) / (2 * ℓ ^ 2))) <
        sleRbfKernel d landmarks a r β σ ℓ x x') :
    ∃ i : Fin m, d x (landmarks i) < r i ∧ d x' (landmarks i) < r i := by
  by_contra hnot
  have hdisj : ∀ i : Fin m, ¬ (d x (landmarks i) < r i ∧ d x' (landmarks i) < r i) :=
    fun i hi ↦ hnot ⟨i, hi⟩
  rw [sleRbfKernel_eq_of_disjoint_support d landmarks a r β σ ℓ hdisj] at hlt
  exact lt_irrefl _ hlt

end Concentration

/-! ### Reducibility to Standard Stationary Kernels -/

section Reduction

/-- In the dense regime (`∀ i, d x x_i < r_i` with `a_i ≠ 0`), every coordinate of `sleEmbedding`
is active (`activeSupport = Finset.univ`). -/
theorem activeSupport_sleEmbedding_eq_univ_of_lt_radii {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (x : X)
    (ha : ∀ i, a i ≠ 0) (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdr : ∀ i, d x (landmarks i) < r i) :
    activeSupport (sleEmbedding d landmarks a r β x) = Finset.univ := by
  rw [activeSupport_sleEmbedding_eq d landmarks a r β x ha hdx]
  ext i
  simp [hdr i]

/-- In the dense regime (`∀ i, d x x_i < r_i` with `a_i ≠ 0`), `l0Norm (sleEmbedding ...) = m`.
-/
theorem l0Norm_sleEmbedding_eq_of_lt_radii {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (x : X)
    (ha : ∀ i, a i ≠ 0) (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdr : ∀ i, d x (landmarks i) < r i) :
    l0Norm (sleEmbedding d landmarks a r β x) = m := by
  rw [l0Norm_def, activeSupport_sleEmbedding_eq_univ_of_lt_radii d landmarks a r β x ha hdx hdr,
    Finset.card_univ, Fintype.card_fin]

/-- Strict positivity of every coordinate of `sleEmbedding` inside all bump radii (`0 < a_i`). -/
theorem sleEmbedding_pos_of_lt_radii {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (x : X)
    (ha : ∀ i, 0 < a i) (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdr : ∀ i, d x (landmarks i) < r i) (i : Fin m) :
    0 < sleEmbedding d landmarks a r β x i := by
  rw [sleEmbedding_apply]
  exact sleBump_pos_of_lt_of_nonneg _ (ha i) (hdx i) (hdr i)

/-- Explicit dependence of `sleRbfKernel` on the full distance profiles `{d(x, x_i)}` and
`{d(x', x_i)}` inside all bump radii. -/
theorem sleRbfKernel_eq_distance_profile_of_lt_radii {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ) {x x' : X}
    (hdx : ∀ i, 0 ≤ d x (landmarks i) ∧ d x (landmarks i) < r i)
    (hdx' : ∀ i, 0 ≤ d x' (landmarks i) ∧ d x' (landmarks i) < r i) :
    sleRbfKernel d landmarks a r β σ ℓ x x' =
      σ ^ 2 * Real.exp
        (-(∑ i : Fin m,
            (a i * Real.exp (-(β i) / (1 - (d x (landmarks i) / r i) ^ 2) + β i) -
              a i * Real.exp (-(β i) / (1 - (d x' (landmarks i) / r i) ^ 2) + β i)) ^ 2) /
          (2 * ℓ ^ 2)) := by
  have hsum :
      ∑ i : Fin m, (sleEmbedding d landmarks a r β x - sleEmbedding d landmarks a r β x') i ^ 2 =
        ∑ i : Fin m,
          (a i * Real.exp (-(β i) / (1 - (d x (landmarks i) / r i) ^ 2) + β i) -
            a i * Real.exp (-(β i) / (1 - (d x' (landmarks i) / r i) ^ 2) + β i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (sleEmbedding d landmarks a r β x i - sleEmbedding d landmarks a r β x' i) ^ 2 = _
    rw [sleEmbedding_apply, sleEmbedding_apply,
      sleBump_of_lt_of_nonneg _ (hdx i).1 (hdx i).2,
      sleBump_of_lt_of_nonneg _ (hdx' i).1 (hdx' i).2]
  rw [sleRbfKernel_def, rbfKernel_def, EuclideanSpace.real_norm_sq_eq, hsum, neg_div]

/-- With fixed amplitude `a` and fixed shape `β`, sending `r → ∞` causes `sleBump a r β d` to
collapse to the constant `a`. -/
theorem tendsto_sleBump_const_beta (a β d : ℝ) :
    Tendsto (fun r : ℝ ↦ sleBump a r β d) atTop (nhds a) := by
  have hev : ∀ᶠ r : ℝ in atTop, sleBump a r β d = a * Real.exp (-β / (1 - (d / r) ^ 2) + β) := by
    filter_upwards [eventually_gt_atTop |d|] with r hr
    exact sleBump_of_abs_lt d hr
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hdiv : Tendsto (fun r : ℝ ↦ d / r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun r : ℝ ↦ 1 - (d / r) ^ 2) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hdiv.pow 2)
  have hexp_arg : Tendsto (fun r : ℝ ↦ -β / (1 - (d / r) ^ 2) + β) atTop (nhds 0) := by
    have hdiv_arg : Tendsto (fun r : ℝ ↦ -β / (1 - (d / r) ^ 2)) atTop (nhds (-β)) := by
      have h := (tendsto_const_nhds (x := -β)).div hden one_ne_zero
      rw [div_one] at h
      exact h
    simpa using hdiv_arg.add (tendsto_const_nhds (x := β))
  simpa using (tendsto_const_nhds (x := a)).mul (Real.continuous_exp.continuousAt.tendsto.comp
    hexp_arg)

/-- Under quadratic shape scaling `β = r ^ 2 / (2 * s ^ 2)` (`s ≠ 0`), `sleBump` converges
pointwise as `r → ∞` to the Gaussian profile `a * exp (-d ^ 2 / (2 * s ^ 2))`. -/
theorem tendsto_sleBump_quadratic_beta (a : ℝ) {s : ℝ} (hs : s ≠ 0) (d : ℝ) :
    Tendsto (fun r : ℝ ↦ sleBump a r (r ^ 2 / (2 * s ^ 2)) d) atTop
      (nhds (a * Real.exp (-(d ^ 2 / (2 * s ^ 2))))) := by
  have hev : ∀ᶠ r : ℝ in atTop,
      sleBump a r (r ^ 2 / (2 * s ^ 2)) d =
        a * Real.exp (-(d ^ 2 / (2 * s ^ 2)) / (1 - (d / r) ^ 2)) := by
    filter_upwards [eventually_gt_atTop |d|, eventually_gt_atTop (0 : ℝ)] with r hdr hr0
    rw [sleBump_of_abs_lt d hdr]
    have hdiv_abs : |d / r| < 1 := by
      rw [abs_div, abs_of_pos hr0]
      exact (div_lt_one hr0).mpr hdr
    have hsq_lt : (d / r) ^ 2 < 1 := by
      have h1 : |d / r| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hdiv_abs)
      simpa [sq_abs] using h1
    have hden_ne : 1 - (d / r) ^ 2 ≠ 0 := (sub_pos.mpr hsq_lt).ne'
    have hr2d2 : r ^ 2 - d ^ 2 ≠ 0 := by
      have hrew : r ^ 2 - d ^ 2 = r ^ 2 * (1 - (d / r) ^ 2) := by
        field_simp [hr0.ne']
      rw [hrew]
      exact mul_ne_zero (pow_ne_zero 2 hr0.ne') hden_ne
    congr 2
    field_simp [hr0.ne', hs, hden_ne, hr2d2]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hdiv : Tendsto (fun r : ℝ ↦ d / r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun r : ℝ ↦ 1 - (d / r) ^ 2) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hdiv.pow 2)
  have hexp_arg : Tendsto (fun r : ℝ ↦ -(d ^ 2 / (2 * s ^ 2)) / (1 - (d / r) ^ 2)) atTop
      (nhds (-(d ^ 2 / (2 * s ^ 2)))) := by
    have h := (tendsto_const_nhds (x := -(d ^ 2 / (2 * s ^ 2)))).div hden one_ne_zero
    rw [div_one] at h
    exact h
  exact (tendsto_const_nhds (x := a)).mul (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg)

/-- Positive semi-definiteness of the stationary RBF kernel
`exp (-d(x, x') ^ 2 / (2 * lTilde ^ 2))` when `d(x, x') ^ 2` is conditionally negative definite
and `0 < lTilde`. -/
theorem posSemidef_stationary_rbf_of_cnd_sq {X : Type*} {d : X → X → ℝ}
    (hd : TauCeti.IsConditionallyNegDef (fun x x' ↦ d x x' ^ 2))
    {lTilde : ℝ} (hlTilde : 0 < lTilde) :
    Matrix.PosSemidef (fun x x' : X ↦ Real.exp (-(d x x' ^ 2 / (2 * lTilde ^ 2)))) := by
  have h := posSemidef_rbf_of_sq_isConditionallyNegDef hd 1 hlTilde
  simpa using h

/-- General convergence to a stationary RBF kernel: whenever embeddings `φ m : X → E m` satisfy
`‖φ m x - φ m x'‖ ^ 2 → (ℓ ^ 2 / lTilde ^ 2) * d x x' ^ 2`, `rbfKernel 1 ℓ (φ m x) (φ m x')`
converges to `exp (-d x x' ^ 2 / (2 * lTilde ^ 2))`. -/
theorem tendsto_composed_rbfKernel_of_sq_dist_tendsto {X : Type*} {E : ℕ → Type*}
    [∀ m, SeminormedAddCommGroup (E m)] (d : X → X → ℝ) (φ : (m : ℕ) → X → E m)
    {ℓ lTilde : ℝ} (hℓ : ℓ ≠ 0) (hlTilde : lTilde ≠ 0) {x x' : X}
    (hlim : Tendsto (fun m : ℕ ↦ ‖φ m x - φ m x'‖ ^ 2) atTop
      (nhds ((ℓ ^ 2 / lTilde ^ 2) * d x x' ^ 2))) :
    Tendsto (fun m : ℕ ↦ rbfKernel 1 ℓ (φ m x) (φ m x')) atTop
      (nhds (Real.exp (-(d x x' ^ 2 / (2 * lTilde ^ 2))))) := by
  have heq : (fun m : ℕ ↦ rbfKernel 1 ℓ (φ m x) (φ m x')) =
      fun m : ℕ ↦ Real.exp (-(‖φ m x - φ m x'‖ ^ 2 / (2 * ℓ ^ 2))) := by
    ext m
    rw [rbfKernel_def, one_pow, one_mul]
  rw [heq]
  have harg : Tendsto (fun m : ℕ ↦ -(‖φ m x - φ m x'‖ ^ 2 / (2 * ℓ ^ 2))) atTop
      (nhds (-(((ℓ ^ 2 / lTilde ^ 2) * d x x' ^ 2) / (2 * ℓ ^ 2)))) :=
    (hlim.div_const (2 * ℓ ^ 2)).neg
  have hlim_eq : -(((ℓ ^ 2 / lTilde ^ 2) * d x x' ^ 2) / (2 * ℓ ^ 2)) =
      -(d x x' ^ 2 / (2 * lTilde ^ 2)) := by
    field_simp [hℓ, hlTilde]
  rw [hlim_eq] at harg
  exact Real.continuous_exp.continuousAt.tendsto.comp harg

private lemma tendsto_scaled_bump_shift (x : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) *
          (Real.exp
              (1 / 2 -
                (((m + 1 : ℕ) : ℝ) ^ 2 / 2) /
                    (1 - ((|x - ((m + 1 : ℕ) : ℝ)| / ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2)) +
                  ((m + 1 : ℕ) : ℝ) ^ 2 / 2) -
            1))
      atTop (nhds x) := by
  let M : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)
  let E : ℕ → ℝ := fun m ↦
    1 / 2 - (M m ^ 2 / 2) / (1 - (|x - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2
  change Tendsto (fun m ↦ M m * (Real.exp (E m) - 1)) atTop (nhds x)
  have hM_top : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv_M : Tendsto (fun m ↦ (1 : ℝ) / M m) atTop (nhds 0) := by
    simpa only [M, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hM_E_form : ∀ᶠ m : ℕ in atTop,
      M m * E m =
        (x - x ^ 2 / (2 * M m) - (M m - x) ^ 2 / (2 * M m ^ 3)) /
          (1 - (M m - x) ^ 2 / M m ^ 4) := by
    filter_upwards [hM_top.eventually_gt_atTop (|x| + 2)] with m hMgt
    have hM_pos : 0 < M m := lt_of_le_of_lt (by positivity) hMgt
    have hx_le : x < M m := (le_abs_self x).trans_lt (by linarith)
    have habs : |x - M m| = M m - x := by
      rw [abs_of_neg (sub_neg.mpr hx_le), neg_sub]
    have hdx_nonneg : 0 ≤ M m - x := sub_nonneg.mpr hx_le.le
    have hdx_lt : M m - x < M m ^ 2 := by
      have h1 : M m - x < 2 * M m := by
        have hnx : -x ≤ |x| := neg_le_abs x
        linarith
      have h2 : 2 * M m < M m ^ 2 := by nlinarith [abs_nonneg x]
      exact h1.trans h2
    have hratio_lt : ((M m - x) / M m ^ 2) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      nlinarith
    have hden_ne : 1 - ((M m - x) / M m ^ 2) ^ 2 ≠ 0 := by
      linarith
    have hden4_ne : 1 - (M m - x) ^ 2 / M m ^ 4 ≠ 0 := by
      have : ((M m - x) / M m ^ 2) ^ 2 = (M m - x) ^ 2 / M m ^ 4 := by ring
      linarith
    have hD_pos : 0 < M m ^ 4 - (M m - x) ^ 2 := by
      have hsub_sq : (M m - x) ^ 2 < (M m ^ 2) ^ 2 := by nlinarith
      linarith
    have hD_rew : 1 - ((M m - x) / M m ^ 2) ^ 2 = (M m ^ 4 - (M m - x) ^ 2) / M m ^ 4 := by
      field_simp [hM_pos.ne']
    have hD4_rew : 1 - (M m - x) ^ 2 / M m ^ 4 = (M m ^ 4 - (M m - x) ^ 2) / M m ^ 4 := by
      field_simp [hM_pos.ne']
    dsimp only [E]
    rw [habs, hD_rew, hD4_rew]
    field_simp [hM_pos.ne', hD_pos.ne']
    ring
  have hM_sub_div : Tendsto (fun m ↦ (M m - x) / M m) atTop (nhds 1) := by
    have hev : ∀ᶠ m : ℕ in atTop, (M m - x) / M m = 1 - x * (1 / M m) := by
      filter_upwards [hM_top.eventually_gt_atTop 0] with m hm
      field_simp [hm.ne']
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_M)
  have h_term1 : Tendsto (fun m ↦ x ^ 2 / (2 * M m)) atTop (nhds 0) := by
    have heq : (fun m ↦ x ^ 2 / (2 * M m)) = fun m ↦ (x ^ 2 / 2) * (1 / M m) := by
      ext m; ring
    rw [heq]
    simpa using tendsto_const_nhds.mul hinv_M
  have h_term2 : Tendsto (fun m ↦ (M m - x) ^ 2 / (2 * M m ^ 3)) atTop (nhds 0) := by
    have heq : (fun m ↦ (M m - x) ^ 2 / (2 * M m ^ 3)) =
        fun m ↦ ((M m - x) / M m) ^ 2 * ((1 / 2) * (1 / M m)) := by
      ext m; ring
    rw [heq]
    simpa using (hM_sub_div.pow 2).mul (tendsto_const_nhds.mul hinv_M)
  have h_den4 : Tendsto (fun m ↦ 1 - (M m - x) ^ 2 / M m ^ 4) atTop (nhds 1) := by
    have heq : (fun m ↦ 1 - (M m - x) ^ 2 / M m ^ 4) =
        fun m ↦ 1 - ((M m - x) / M m) ^ 2 * (1 / M m) ^ 2 := by
      ext m; ring
    rw [heq]
    simpa using tendsto_const_nhds.sub ((hM_sub_div.pow 2).mul (hinv_M.pow 2))
  have hME_lim : Tendsto (fun m ↦ M m * E m) atTop (nhds x) := by
    refine Tendsto.congr' (EventuallyEq.symm hM_E_form) ?_
    have hnum : Tendsto (fun m ↦ x - x ^ 2 / (2 * M m) - (M m - x) ^ 2 / (2 * M m ^ 3))
        atTop (nhds x) := by
      simpa using (tendsto_const_nhds.sub h_term1).sub h_term2
    have hdiv_lim := hnum.div h_den4 one_ne_zero
    rw [div_one] at hdiv_lim
    exact hdiv_lim
  have hE_lim : Tendsto E atTop (nhds 0) := by
    have hev : ∀ᶠ m : ℕ in atTop, E m = (M m * E m) * (1 / M m) := by
      filter_upwards [hM_top.eventually_gt_atTop 0] with m hm
      field_simp [hm.ne']
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using hME_lim.mul hinv_M
  have hdiff_lim : Tendsto (fun m ↦ (M m * E m) * E m) atTop (nhds 0) := by
    simpa using hME_lim.mul hE_lim
  have hbound : ∀ᶠ m : ℕ in atTop,
      ‖M m * (Real.exp (E m) - 1) - M m * E m‖ ≤ |(M m * E m) * E m| := by
    filter_upwards [hE_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      hM_top.eventually_gt_atTop 0] with m hmE hmM
    have hE_abs : |E m| ≤ 1 := by
      simpa [Real.dist_eq] using hmE.le
    have h1 := Real.abs_exp_sub_one_sub_id_le hE_abs
    have hrew : M m * (Real.exp (E m) - 1) - M m * E m =
        M m * (Real.exp (E m) - 1 - E m) := by ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos hmM]
    calc M m * |Real.exp (E m) - 1 - E m|
        ≤ M m * (E m ^ 2) := mul_le_mul_of_nonneg_left h1 hmM.le
      _ = (M m * E m) * E m := by ring
      _ ≤ |(M m * E m) * E m| := le_abs_self _
  have hdiff_zero : Tendsto (fun m ↦ M m * (Real.exp (E m) - 1) - M m * E m) atTop (nhds 0) :=
    squeeze_zero_norm' hbound (by simpa only [abs_zero] using hdiff_lim.abs)
  have hsum : (fun m ↦ M m * (Real.exp (E m) - 1)) =
      fun m ↦ (M m * (Real.exp (E m) - 1) - M m * E m) + M m * E m := by
    ext m; ring
  rw [hsum]
  simpa using hdiff_zero.add hME_lim

/-- Constructive realization of large-radius stationary RBF convergence on `ℝ`
(`d(x, y) = |x - y|`): there exist positive sequences `(landmarks_m, a_m, r_m, β_m)` on
`Fin (m + 1)` with `r_m i ≥ (m + 1)^2 → ∞` such that
`sleRbfKernel (fun u v ↦ |u - v|) ... 1 ℓ x x'` converges pointwise for all `x, x' : ℝ` to the
stationary RBF kernel `exp (-(x - x')^2 / (2 * lTilde^2))`. -/
theorem exists_sle_sequence_tendsto_stationary_rbf_real {ℓ lTilde : ℝ}
    (hℓ : ℓ ≠ 0) (hlTilde : lTilde ≠ 0) :
    ∃ (landmarks : (m : ℕ) → Fin (m + 1) → ℝ)
      (a r β : (m : ℕ) → Fin (m + 1) → ℝ),
      (∀ m i, 0 < a m i) ∧ (∀ m i, 0 < r m i) ∧ (∀ m i, 0 < β m i) ∧
      (∀ m i, ((m + 1 : ℕ) : ℝ) ^ 2 ≤ r m i) ∧
      ∀ x x' : ℝ,
        Tendsto
          (fun m : ℕ ↦
            sleRbfKernel (fun u v : ℝ ↦ |u - v|) (landmarks m) (a m) (r m) (β m) 1 ℓ x x')
          atTop (nhds (Real.exp (-((x - x') ^ 2 / (2 * lTilde ^ 2))))) := by
  let M : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)
  let landmarks : (m : ℕ) → Fin (m + 1) → ℝ := fun m i ↦ if i = 0 then M m else 0
  let a : (m : ℕ) → Fin (m + 1) → ℝ :=
    fun m i ↦ if i = 0 then M m * Real.exp (1 / 2) * |ℓ / lTilde| else 1 / M m ^ 2
  let r : (m : ℕ) → Fin (m + 1) → ℝ := fun m _ ↦ M m ^ 2
  let β : (m : ℕ) → Fin (m + 1) → ℝ := fun m i ↦ if i = 0 then M m ^ 2 / 2 else 1
  refine ⟨landmarks, a, r, β, ?_, ?_, ?_, ?_, ?_⟩
  · intro m i
    dsimp [a]
    split_ifs
    · have hM : 0 < M m := by positivity
      have hr : 0 < |ℓ / lTilde| := abs_pos.mpr (div_ne_zero hℓ hlTilde)
      positivity
    · positivity
  · intro m i
    dsimp [r]
    positivity
  · intro m i
    dsimp [β]
    split_ifs <;> positivity
  · intro m i
    exact le_rfl
  · intro x x'
    let φ : (m : ℕ) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun m ↦ sleEmbedding (fun u v : ℝ ↦ |u - v|) (landmarks m) (a m) (r m) (β m)
    have hker : ∀ m,
        sleRbfKernel (fun u v : ℝ ↦ |u - v|) (landmarks m) (a m) (r m) (β m) 1 ℓ x x' =
          rbfKernel 1 ℓ (φ m x) (φ m x') :=
      fun m ↦ sleRbfKernel_def _ _ _ _ _ _ _ _ _
    simp_rw [hker]
    have hgoal : Real.exp (-((x - x') ^ 2 / (2 * lTilde ^ 2))) =
        Real.exp (-(|x - x'| ^ 2 / (2 * lTilde ^ 2))) := by
      rw [sq_abs]
    rw [hgoal]
    refine tendsto_composed_rbfKernel_of_sq_dist_tendsto (fun u v : ℝ ↦ |u - v|) φ hℓ hlTilde ?_
    have hsq_eq : (ℓ ^ 2 / lTilde ^ 2) * |x - x'| ^ 2 = (ℓ ^ 2 / lTilde ^ 2) * (x - x') ^ 2 := by
      rw [sq_abs]
    rw [hsq_eq]
    have hhead_pt : ∀ m : ℕ, ∀ u : ℝ,
        ∀ (_ : |u - M m| < M m ^ 2),
          φ m u 0 =
            |ℓ / lTilde| * (M m + M m * (Real.exp
              (1 / 2 - (M m ^ 2 / 2) / (1 - (|u - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2) - 1)) := by
      intro m u hu
      simp only [φ, sleEmbedding_apply, landmarks, a, r, β, ↓reduceIte]
      rw [sleBump_of_abs_lt |u - M m| (by simpa only [abs_abs] using hu)]
      have he1 : Real.exp (1 / 2) *
          Real.exp (-(M m ^ 2 / 2) / (1 - (|u - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2) =
          Real.exp (1 / 2 - (M m ^ 2 / 2) / (1 - (|u - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc M m * Real.exp (1 / 2) * |ℓ / lTilde| *
            Real.exp (-(M m ^ 2 / 2) / (1 - (|u - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2)
          = |ℓ / lTilde| * (M m * (Real.exp (1 / 2) *
              Real.exp (-(M m ^ 2 / 2) / (1 - (|u - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2))) := by
            ring
        _ = |ℓ / lTilde| * (M m + M m * (Real.exp
              (1 / 2 - (M m ^ 2 / 2) / (1 - (|u - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2) - 1)) := by
            rw [he1]; ring
    have hM_top : Tendsto M atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hev_diff : ∀ᶠ m : ℕ in atTop,
        φ m x 0 - φ m x' 0 =
          |ℓ / lTilde| *
            (M m * (Real.exp
                (1 / 2 - (M m ^ 2 / 2) / (1 - (|x - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2) - 1) -
              M m * (Real.exp
                (1 / 2 - (M m ^ 2 / 2) / (1 - (|x' - M m| / M m ^ 2) ^ 2) + M m ^ 2 / 2) -
                1)) := by
      filter_upwards [hM_top.eventually_gt_atTop (max |x| |x'| + 2)] with m hMgt
      have h2lt : 2 < M m :=
        lt_of_le_of_lt (by linarith [le_max_left |x| |x'|, abs_nonneg x]) hMgt
      have hx_rad : |x - M m| < M m ^ 2 := by
        have h1 : |x - M m| ≤ |x| + M m := by
          simpa [abs_of_pos (lt_trans zero_lt_two h2lt)] using abs_sub x (M m)
        have h2 : |x| + M m < 2 * M m := by
          have := le_max_left |x| |x'|
          linarith
        have h3 : 2 * M m < M m ^ 2 := by nlinarith
        linarith
      have hx'_rad : |x' - M m| < M m ^ 2 := by
        have h1 : |x' - M m| ≤ |x'| + M m := by
          simpa [abs_of_pos (lt_trans zero_lt_two h2lt)] using abs_sub x' (M m)
        have h2 : |x'| + M m < 2 * M m := by
          have := le_max_right |x| |x'|
          linarith
        have h3 : 2 * M m < M m ^ 2 := by nlinarith
        linarith
      rw [hhead_pt m x hx_rad, hhead_pt m x' hx'_rad]
      ring
    have hhead_lim : Tendsto (fun m : ℕ ↦ (φ m x 0 - φ m x' 0) ^ 2) atTop
        (nhds ((ℓ ^ 2 / lTilde ^ 2) * (x - x') ^ 2)) := by
      have hdiff_lim : Tendsto (fun m : ℕ ↦ φ m x 0 - φ m x' 0) atTop
          (nhds (|ℓ / lTilde| * (x - x'))) := by
        refine Tendsto.congr' (EventuallyEq.symm hev_diff) ?_
        exact tendsto_const_nhds.mul
          ((tendsto_scaled_bump_shift x).sub (tendsto_scaled_bump_shift x'))
      have hsq : (|ℓ / lTilde| * (x - x')) ^ 2 = (ℓ ^ 2 / lTilde ^ 2) * (x - x') ^ 2 := by
        rw [mul_pow, sq_abs, div_pow]
      simpa only [hsq] using hdiff_lim.pow 2
    have htail_lim : Tendsto
        (fun m : ℕ ↦ ∑ j : Fin m, (φ m x j.succ - φ m x' j.succ) ^ 2) atTop (nhds 0) := by
      have hinv3 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / M m ^ 3) atTop (nhds 0) := by
        have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / M m) atTop (nhds 0) := by
          simpa only [M, Nat.cast_add, Nat.cast_one] using
            tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [one_pow, one_div, inv_pow, zero_pow (by decide : 3 ≠ 0)] using hinv.pow 3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv3 ?_ ?_
      · intro m
        exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      · intro m
        have hM_pos : 0 < M m := by positivity
        have hterm : ∀ j : Fin m, (φ m x j.succ - φ m x' j.succ) ^ 2 ≤ 1 / M m ^ 4 := by
          intro j
          have hj_ne : j.succ ≠ 0 := Fin.succ_ne_zero j
          have ha_pos : 0 ≤ a m j.succ := by
            simp only [a, hj_ne, ↓reduceIte]
            positivity
          have hβ_pos : 0 < β m j.succ := by
            simp only [β, hj_ne, ↓reduceIte]
            exact zero_lt_one
          have hx_ge : 0 ≤ φ m x j.succ := by
            rw [sleEmbedding_apply]
            exact sleBump_nonneg ha_pos _ _ _
          have hx_le : φ m x j.succ ≤ 1 / M m ^ 2 := by
            rw [sleEmbedding_apply]
            have hle :=
              sleBump_le_self (r := r m j.succ) |x - landmarks m j.succ| ha_pos hβ_pos
            simpa only [a, hj_ne, ↓reduceIte] using hle
          have hx'_ge : 0 ≤ φ m x' j.succ := by
            rw [sleEmbedding_apply]
            exact sleBump_nonneg ha_pos _ _ _
          have hx'_le : φ m x' j.succ ≤ 1 / M m ^ 2 := by
            rw [sleEmbedding_apply]
            have hle :=
              sleBump_le_self (r := r m j.succ) |x' - landmarks m j.succ| ha_pos hβ_pos
            simpa only [a, hj_ne, ↓reduceIte] using hle
          have habs : |φ m x j.succ - φ m x' j.succ| ≤ 1 / M m ^ 2 :=
            abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          calc (φ m x j.succ - φ m x' j.succ) ^ 2
              = |φ m x j.succ - φ m x' j.succ| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / M m ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 1 / M m ^ 4 := by ring
        calc ∑ j : Fin m, (φ m x j.succ - φ m x' j.succ) ^ 2
            ≤ ∑ _ : Fin m, (1 / M m ^ 4) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (m : ℝ) * (1 / M m ^ 4) := by simp
          _ ≤ M m * (1 / M m ^ 4) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp [M]
              norm_cast
              omega
          _ = 1 / M m ^ 3 := by
              field_simp [hM_pos.ne']
    have hnorm_split : (fun m : ℕ ↦ ‖φ m x - φ m x'‖ ^ 2) =
        fun m ↦ (φ m x 0 - φ m x' 0) ^ 2 +
          ∑ j : Fin m, (φ m x j.succ - φ m x' j.succ) ^ 2 := by
      ext m
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i : Fin (m + 1), (φ m x - φ m x') i ^ 2 = (φ m x i - φ m x' i) ^ 2 :=
        fun _ ↦ rfl
      simp_rw [hcoord, Fin.sum_univ_succ]
    rw [hnorm_split]
    simpa only [add_zero] using hhead_lim.add htail_lim

end Reduction

end Papers.arxiv_2609_19083

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Cattafesta, Scott T. M. Dawson, Ankit
   Srivastava, "Correlation-induced suppression of Granger causality and Gaussian transfer
   entropy", arXiv:2610.32867 (v1), https://arxiv.org/abs/2610.32867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32867.LinearOperatorCausality
public import Papers.arxiv_2610_32867.MultivariatePenalty
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Full-History Granger Causality and Geweke Transfer Entropy Bounds

Formalizes Appendix D.5 (`\label{si:fullhistory}`) and main-text remarks (`main.tex:128-129`,
`main.tex:197`) of Cattafesta, Dawson, and Srivastava (`arXiv:2610.32867v1`), under standard Lean
axioms: `L²` projection residuals and covariances (`l2ProjResidual`, `predErrorCov`), VAR(1)
predictor subspaces (`histSubspace` and finite/full-history specializations), Markov invariance
and Loewner contraction (`var1_predErrorCov_loewner_sandwich`), trace Granger causality
(`fullHistoryGranger_proposition`), Geweke transfer entropy (`fullHistoryGeweke_inequality`),
attenuation penalty bounds (`fullHistory_trace_attenuation_ge`,
`fullHistory_geweke_attenuation_ge`), and a strict witness
(`exists_fullHistory_strict_hierarchy_witness`).

## Source correspondence & errata

`main.tex` lines 128–129, 197, and 447–460 (`\label{si:fullhistory}`). Errata: None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology MatrixOrder

namespace Papers.arxiv_2610_32867

section L2LinearPrediction
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Optimal linear prediction residual `f - P_K f` in `L²(Ω, P)` onto closed subspace `K`. -/
def l2ProjResidual (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection] (f : Lp ℝ 2 P) :
    Lp ℝ 2 P := f - K.starProjection f
/-- Definitional unfolding of `l2ProjResidual`. -/
theorem l2ProjResidual_def (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection]
    (f : Lp ℝ 2 P) : l2ProjResidual K f = f - K.starProjection f := by rw [l2ProjResidual.eq_1]
/-- `l2ProjResidual K f` equals the orthogonal projection onto `Kᗮ`. -/
theorem l2ProjResidual_eq_starProjection_orthogonal (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (f : Lp ℝ 2 P) : l2ProjResidual K f = Kᗮ.starProjection f := by
  rw [l2ProjResidual_def, Submodule.starProjection_orthogonal_val]
/-- The prediction residual `l2ProjResidual K f` is orthogonal to every vector in `K`. -/
theorem l2ProjResidual_inner_eq_zero (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection]
    (f : Lp ℝ 2 P) {g : Lp ℝ 2 P} (hg : g ∈ K) : ⟪l2ProjResidual K f, g⟫_ℝ = 0 := by
  rw [l2ProjResidual_def]; exact K.starProjection_inner_eq_zero f g hg
/-- If `u ∈ K` and `e ⟂ K`, then `l2ProjResidual K (u + e) = e`. -/
theorem l2ProjResidual_add_eq_of_mem_of_inner_eq_zero (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] {u e : Lp ℝ 2 P} (hu : u ∈ K) (horth : ∀ g ∈ K, ⟪e, g⟫_ℝ = 0) :
    l2ProjResidual K (u + e) = e := by
  rw [l2ProjResidual_def, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu
    (fun g hg ↦ by simpa [add_sub_cancel_left] using horth g hg), add_sub_cancel_left]
/-- Variational optimality in `L²`: `‖l2ProjResidual K f‖² = inf_{g ∈ K} ‖f - g‖²`. -/
theorem norm_sq_l2ProjResidual_eq_iInf (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection]
    (f : Lp ℝ 2 P) : ‖l2ProjResidual K f‖ ^ 2 = ⨅ g : K, ‖f - (g : Lp ℝ 2 P)‖ ^ 2 := by
  refine le_antisymm (le_ciInf fun g ↦ ?_) ?_
  · have hd : f - (g : Lp ℝ 2 P) = l2ProjResidual K f + (K.starProjection f - g) := by
      rw [l2ProjResidual_def]; abel
    have hpyth : ‖f - (g : Lp ℝ 2 P)‖ ^ 2 = ‖l2ProjResidual K f‖ ^ 2 +
        ‖K.starProjection f - g‖ ^ 2 := by rw [hd, norm_add_sq_real, l2ProjResidual_inner_eq_zero
      K f (K.sub_mem (K.starProjection_apply_mem f) g.2), mul_zero, add_zero]
    linarith [sq_nonneg ‖K.starProjection f - g‖]
  · simpa [l2ProjResidual_def, K.coe_orthogonalProjectionOnto_apply] using ciInf_le
      (⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ :
        BddBelow (Set.range fun g : K ↦ ‖f - (g : Lp ℝ 2 P)‖ ^ 2)) (K.orthogonalProjectionOnto f)
/-- Monotonic contraction of squared `L²` prediction error when `K₁ ≤ K₂`. -/
theorem norm_sq_l2ProjResidual_le_of_le {K₁ K₂ : Submodule ℝ (Lp ℝ 2 P)}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (hK : K₁ ≤ K₂) (f : Lp ℝ 2 P) :
    ‖l2ProjResidual K₂ f‖ ^ 2 ≤ ‖l2ProjResidual K₁ f‖ ^ 2 := by
  have hd : l2ProjResidual K₁ f = l2ProjResidual K₂ f + (K₂.starProjection f -
      K₁.starProjection f) := by rw [l2ProjResidual_def, l2ProjResidual_def]; abel
  have hpyth : ‖l2ProjResidual K₁ f‖ ^ 2 = ‖l2ProjResidual K₂ f‖ ^ 2 +
      ‖K₂.starProjection f - K₁.starProjection f‖ ^ 2 := by
    rw [hd, norm_add_sq_real, l2ProjResidual_inner_eq_zero K₂ f
      (K₂.sub_mem (K₂.starProjection_apply_mem f) (hK (K₁.starProjection_apply_mem f))),
      mul_zero, add_zero]
  linarith [sq_nonneg ‖K₂.starProjection f - K₁.starProjection f‖]
/-- Prediction-error covariance matrix of target vector `Y : r → Lp ℝ 2 P` given subspace `K`. -/
def predErrorCov {r : Type*} (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection]
    (Y : r → Lp ℝ 2 P) : Matrix r r ℝ :=
  Matrix.of fun i j ↦ ⟪l2ProjResidual K (Y i), l2ProjResidual K (Y j)⟫_ℝ
/-- Definitional unfolding of `predErrorCov`. -/
theorem predErrorCov_def {r : Type*} (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection]
    (Y : r → Lp ℝ 2 P) : predErrorCov K Y =
      Matrix.of fun i j ↦ ⟪l2ProjResidual K (Y i), l2ProjResidual K (Y j)⟫_ℝ := by
  rw [predErrorCov.eq_1]
/-- Entrywise evaluation of `predErrorCov`. -/
@[simp] theorem predErrorCov_apply {r : Type*} (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (Y : r → Lp ℝ 2 P) (i j : r) :
    predErrorCov K Y i j = ⟪l2ProjResidual K (Y i), l2ProjResidual K (Y j)⟫_ℝ := by
  rw [predErrorCov_def, Matrix.of_apply]
/-- Congruence of `predErrorCov` under subspace equality. -/
theorem predErrorCov_congr {r : Type*} {K₁ K₂ : Submodule ℝ (Lp ℝ 2 P)}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (hK : K₁ = K₂)
    (Y : r → Lp ℝ 2 P) : predErrorCov K₁ Y = predErrorCov K₂ Y := by subst hK; rfl
/-- Hermiticity of `predErrorCov K Y`. -/
theorem isHermitian_predErrorCov {r : Type*} (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (Y : r → Lp ℝ 2 P) : (predErrorCov K Y).IsHermitian := by
  ext i j; simp [real_inner_comm]
/-- Symmetry of `predErrorCov K Y`. -/
theorem isSymm_predErrorCov {r : Type*} (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection]
    (Y : r → Lp ℝ 2 P) : (predErrorCov K Y).IsSymm := (isHermitian_predErrorCov K Y).isSymm
/-- Quadratic-form identity: `vᴴ (predErrorCov K Y) v = ‖l2ProjResidual K (∑ i, v i • Y i)‖²`. -/
theorem dotProduct_predErrorCov_mulVec {r : Type*} [Fintype r] (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (Y : r → Lp ℝ 2 P) (v : r → ℝ) :
    star v ⬝ᵥ (predErrorCov K Y *ᵥ v) = ‖l2ProjResidual K (∑ i, v i • Y i)‖ ^ 2 := by
  have hl : l2ProjResidual K (∑ i, v i • Y i) = ∑ i, v i • l2ProjResidual K (Y i) := by
    simp only [l2ProjResidual_def, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
  rw [← real_inner_self_eq_norm_sq, hl]; simp only [inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, dotProduct, Matrix.mulVec,
    predErrorCov_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Variational identity: `vᴴ (predErrorCov K Y) v = inf_{g ∈ K} ‖∑ v_i Y_i - g‖²`. -/
theorem dotProduct_predErrorCov_mulVec_eq_iInf {r : Type*} [Fintype r]
    (K : Submodule ℝ (Lp ℝ 2 P)) [K.HasOrthogonalProjection] (Y : r → Lp ℝ 2 P) (v : r → ℝ) :
    star v ⬝ᵥ (predErrorCov K Y *ᵥ v) = ⨅ g : K, ‖(∑ i, v i • Y i) - (g : Lp ℝ 2 P)‖ ^ 2 := by
  rw [dotProduct_predErrorCov_mulVec, norm_sq_l2ProjResidual_eq_iInf]
/-- Positive semidefiniteness of `predErrorCov K Y`. -/
theorem posSemidef_predErrorCov {r : Type*} [Finite r] (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (Y : r → Lp ℝ 2 P) : (predErrorCov K Y).PosSemidef := by
  let : Fintype r := Fintype.ofFinite r
  exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_predErrorCov K Y, fun v ↦ by
    rw [dotProduct_predErrorCov_mulVec]; exact sq_nonneg _⟩
/-- **Monotonic subspace contraction**: `K₁ ≤ K₂ → predErrorCov K₂ Y ≤ predErrorCov K₁ Y`. -/
theorem predErrorCov_le_of_le {r : Type*} [Finite r] {K₁ K₂ : Submodule ℝ (Lp ℝ 2 P)}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (hK : K₁ ≤ K₂)
    (Y : r → Lp ℝ 2 P) : predErrorCov K₂ Y ≤ predErrorCov K₁ Y := by
  let : Fintype r := Fintype.ofFinite r
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_predErrorCov K₁ Y).sub (isHermitian_predErrorCov K₂ Y), fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_predErrorCov_mulVec,
    dotProduct_predErrorCov_mulVec]; exact sub_nonneg.mpr (norm_sq_l2ProjResidual_le_of_le hK _)
/-- **Orthogonality invariance**: `Y i = U i + E i` (`U i ∈ K`, `E i ⟂ K`) gives `Gram(E)`. -/
theorem predErrorCov_eq_gram_of_mem_of_inner_eq_zero {r : Type*} (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] {Y U E : r → Lp ℝ 2 P} (hsplit : ∀ i, Y i = U i + E i)
    (hU : ∀ i, U i ∈ K) (hE : ∀ i, ∀ g ∈ K, ⟪E i, g⟫_ℝ = 0) :
    predErrorCov K Y = Matrix.of fun i j ↦ ⟪E i, E j⟫_ℝ := by
  ext i j; rw [predErrorCov_apply, Matrix.of_apply, hsplit i, hsplit j,
    l2ProjResidual_add_eq_of_mem_of_inner_eq_zero K (hU i) (hE i),
    l2ProjResidual_add_eq_of_mem_of_inner_eq_zero K (hU j) (hE j)]
/-- **Markov invariance across nested subspaces**: `K₁ ≤ K₂`, `U i ∈ K₁`, `E i ⟂ K₂` gives equal
error covariances `predErrorCov K₂ Y = predErrorCov K₁ Y = Gram(E)`. -/
theorem predErrorCov_eq_of_le_of_mem_of_inner_eq_zero {r : Type*} {K₁ K₂ : Submodule ℝ (Lp ℝ 2 P)}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (hK : K₁ ≤ K₂)
    {Y U E : r → Lp ℝ 2 P} (hsplit : ∀ i, Y i = U i + E i) (hU : ∀ i, U i ∈ K₁)
    (hE : ∀ i, ∀ g ∈ K₂, ⟪E i, g⟫_ℝ = 0) :
    predErrorCov K₂ Y = predErrorCov K₁ Y ∧ predErrorCov K₂ Y = Matrix.of fun i j ↦ ⟪E i, E j⟫_ℝ :=
  let h1 := predErrorCov_eq_gram_of_mem_of_inner_eq_zero K₁ hsplit hU fun i g hg ↦ hE i g (hK hg)
  let h2 := predErrorCov_eq_gram_of_mem_of_inner_eq_zero K₂ hsplit (fun i ↦ hK (hU i)) hE
  ⟨h2.trans h1.symm, h2⟩
end L2LinearPrediction

section VAR1HistorySubspaces
private lemma memLp_coord_euclid {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ ι} (hV : MemLp V 2 P) (i : ι) : MemLp (fun ω ↦ V ω i) 2 P := by
  simpa [EuclideanSpace.coe_proj] using hV.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
private lemma memLp_snd_sumEquiv {Ω s r o : Type*} [MeasurableSpace Ω] [Fintype s] [Fintype r]
    [Fintype o] {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ (EuclideanSpace.sumEquivProd (V ω)).2) 2 P :=
  hV.continuousLinearMap_comp (𝕜 := ℝ) ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ s)
    (EuclideanSpace ℝ (r ⊕ o))).comp (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).toContinuousLinearMap)
private lemma inner_toLp_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hωf hωg; simp [hωf, hωg, mul_comm]
private lemma inner_toLp_eq_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hf0 : ∫ ω, f ω ∂P = 0) (hg0 : ∫ ω, g ω ∂P = 0) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = cov[f, g; P] := by
  rw [inner_toLp_eq_integral hf hg, covariance_eq_sub hf hg, hf0, hg0]; simp
private lemma inner_eq_zero_of_mem_topologicalClosure_span {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Set (Lp ℝ 2 P)} {e : Lp ℝ 2 P} (horth : ∀ s ∈ S, ⟪e, s⟫_ℝ = 0) :
    ∀ g ∈ (Submodule.span ℝ S).topologicalClosure, ⟪e, g⟫_ℝ = 0 := fun g hg ↦ by
  have hspan : ∀ g ∈ Submodule.span ℝ S, ⟪e, g⟫_ℝ = 0 := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem x hx => exact horth x hx | zero => exact inner_zero_right e
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hg
  exact closure_minimal (fun g hg ↦ hspan g hg)
    (isClosed_singleton.preimage (innerSL ℝ e).continuous) hg
private lemma sum_smul_toLp_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (c : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P) :
    ((∑ i : ι, c i • (hf i).toLp (f i) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ i : ι, c i * f i ω := by
  classical
  have hsum : ∀ t : Finset ι, ((∑ i ∈ t, c i • (hf i).toLp (f i) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ i ∈ t, c i * f i ω := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa [Pi.zero_apply] using hω
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]; filter_upwards [Lp.coeFn_add (c a • (hf a).toLp (f a))
        (∑ i ∈ t, c i • (hf i).toLp (f i)), Lp.coeFn_smul (c a) ((hf a).toLp (f a)),
        (hf a).coeFn_toLp, ih] with ω h1 h2 h3 h4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2; rw [h1, h2, h3, h4]
  exact hsum Finset.univ

/-- Canonical `L²(Ω, P)` element for coordinate `j` of process `X` at time `m`. -/
def procCoordLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (hX : ∀ m : ℤ, MemLp (X m) 2 P) (m : ℤ) (j : ι) :
    Lp ℝ 2 P := (memLp_coord_euclid (hX m) j).toLp (fun ω ↦ X m ω j)
/-- Definitional unfolding of `procCoordLp` for any `MemLp` proof. -/
theorem procCoordLp_eq_toLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (hX : ∀ m : ℤ, MemLp (X m) 2 P) (m : ℤ) (j : ι)
    (hmem : MemLp (fun ω ↦ X m ω j) 2 P) :
    procCoordLp P X hX m j = hmem.toLp (fun ω ↦ X m ω j) := by rw [procCoordLp.eq_1]
/-- Almost-everywhere equality `(procCoordLp P X hX m j : Ω → ℝ) =ᵐ[P] fun ω ↦ X m ω j`. -/
theorem procCoordLp_coeFn_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (hX : ∀ m : ℤ, MemLp (X m) 2 P) (m : ℤ) (j : ι) :
    (procCoordLp P X hX m j : Ω → ℝ) =ᵐ[P] fun ω ↦ X m ω j := by
  rw [procCoordLp_eq_toLp P X hX m j (memLp_coord_euclid (hX m) j)]
  exact (memLp_coord_euclid (hX m) j).coeFn_toLp
private lemma sum_smul_procCoordLp_ae {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} (X : ℤ → Ω → EuclideanSpace ℝ ι) (hX : ∀ m : ℤ, MemLp (X m) 2 P)
    (m : ℤ) (c : κ → ℝ) (f : κ → ι) :
    ((∑ l : κ, c l • procCoordLp P X hX m (f l) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ l : κ, c l * X m ω (f l) := by
  simp_rw [procCoordLp_eq_toLp P X hX m _ (memLp_coord_euclid (hX m) _)]
  exact sum_smul_toLp_ae c _ fun l ↦ memLp_coord_euclid (hX m) (f l)
private lemma predErrorCov_ratio_nonneg {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {P : Measure Ω} {K₁ K₂ : Submodule ℝ (Lp ℝ 2 P)} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (hK : K₁ ≤ K₂) (Y : r → Lp ℝ 2 P) :
    0 ≤ ((predErrorCov K₁ Y).trace - (predErrorCov K₂ Y).trace) / (predErrorCov K₂ Y).trace := by
  refine div_nonneg (sub_nonneg.mpr ?_) ?_
  · rw [← sub_nonneg, ← Matrix.trace_sub]; simpa [Matrix.trace] using Finset.sum_nonneg fun i _ ↦
      (Matrix.le_iff.mp (predErrorCov_le_of_le hK Y)).diag_nonneg (i := i)
  · simpa [Matrix.trace] using
      Finset.sum_nonneg fun i _ ↦ (posSemidef_predErrorCov K₂ Y).diag_nonneg (i := i)

section PredictorSubspaces
variable {Ω s r o : Type*} [MeasurableSpace Ω] [Fintype s] [Fintype r] [Fintype o]
  (P : Measure Ω) (X : ℤ → Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))) (hX : ∀ m : ℤ, MemLp (X m) 2 P)
  (k : ℤ)
/-- Target receiver vector in `L²(Ω, P)` at time `k + 1`: `i ↦ X_{r, k+1, i}`. -/
def receiverTargets (i : r) : Lp ℝ 2 P := procCoordLp P X hX (k + 1) (Sum.inr (Sum.inl i))
/-- Definitional unfolding of `receiverTargets`. -/
theorem receiverTargets_def (i : r) :
    receiverTargets P X hX k i = procCoordLp P X hX (k + 1) (Sum.inr (Sum.inl i)) := by
  rw [receiverTargets.eq_1]
/-- Closed linear subspace of `L²(Ω, P)` spanned by `{X_{m, j} : m ∈ T, j ∈ J}`. -/
def histSubspace (T : Set ℤ) (J : Set (s ⊕ (r ⊕ o))) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ {f | ∃ m ∈ T, ∃ j ∈ J, f = procCoordLp P X hX m j}).topologicalClosure
/-- Definitional unfolding of `histSubspace`. -/
theorem histSubspace_def (T : Set ℤ) (J : Set (s ⊕ (r ⊕ o))) : histSubspace P X hX T J =
    (Submodule.span ℝ {f | ∃ m ∈ T, ∃ j ∈ J, f = procCoordLp P X hX m j}).topologicalClosure := by
  rw [histSubspace.eq_1]
/-- Orthogonal projection instance for `histSubspace`. -/
instance instHasOrthogonalProjectionHistSubspace (T : Set ℤ) (J : Set (s ⊕ (r ⊕ o))) :
    (histSubspace P X hX T J).HasOrthogonalProjection := by
  rw [histSubspace_def]
  exact Submodule.hasOrthogonalProjection_iff_isClosed.mpr (Submodule.isClosed_topologicalClosure _)
/-- One-lag restricted predictor subspace `span{Z_k}` in `L²(Ω, P)`. -/
abbrev oneLagRestrictedSubspace := histSubspace P X hX {k} (Set.range Sum.inr)
/-- Finite-`p`-lag restricted predictor subspace `span{Z_m : k - p < m ≤ k}`. -/
abbrev finiteLagRestrictedSubspace (p : ℕ) :=
  histSubspace P X hX {m | k - (p : ℤ) < m ∧ m ≤ k} (Set.range Sum.inr)
/-- Full-history restricted predictor subspace `span{Z_m : m ≤ k}`. -/
abbrev fullHistoryRestrictedSubspace := histSubspace P X hX {m | m ≤ k} (Set.range Sum.inr)
/-- One-lag full-state predictor subspace `span{X_k}` in `L²(Ω, P)`. -/
abbrev oneLagFullSubspace := histSubspace P X hX {k} Set.univ
/-- Finite-`p`-lag full-state predictor subspace `span{X_m : k - p < m ≤ k}`. -/
abbrev finiteLagFullSubspace (p : ℕ) := histSubspace P X hX {m | k - (p : ℤ) < m ∧ m ≤ k} Set.univ
/-- Full-history full-state predictor subspace `span{X_m : m ≤ k}`. -/
abbrev fullHistoryFullSubspace := histSubspace P X hX {m | m ≤ k} Set.univ
/-- Membership of generators in `histSubspace`. -/
theorem procCoordLp_mem_histSubspace {T : Set ℤ} {J : Set (s ⊕ (r ⊕ o))} {m : ℤ} (hm : m ∈ T)
    {j : s ⊕ (r ⊕ o)} (hj : j ∈ J) : procCoordLp P X hX m j ∈ histSubspace P X hX T J := by
  rw [histSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, hm, j, hj, rfl⟩)
/-- Monotonicity of `histSubspace` in both index sets. -/
theorem histSubspace_mono {T₁ T₂ : Set ℤ} {J₁ J₂ : Set (s ⊕ (r ⊕ o))} (hT : T₁ ⊆ T₂)
    (hJ : J₁ ⊆ J₂) : histSubspace P X hX T₁ J₁ ≤ histSubspace P X hX T₂ J₂ := by
  rw [histSubspace_def, histSubspace_def]; exact Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ ⟨m, hm, j, hj, h⟩ ↦ ⟨m, hT hm, j, hJ hj, h⟩)
/-- For `p = 1`, `finiteLagRestrictedSubspace` equals `oneLagRestrictedSubspace`. -/
theorem finiteLagRestrictedSubspace_one : finiteLagRestrictedSubspace P X hX k 1 =
    oneLagRestrictedSubspace P X hX k := congrArg (fun T ↦ histSubspace P X hX T _)
  (by ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_one]; omega)
/-- For `p = 1`, `finiteLagFullSubspace` equals `oneLagFullSubspace`. -/
theorem finiteLagFullSubspace_one : finiteLagFullSubspace P X hX k 1 =
    oneLagFullSubspace P X hX k := congrArg (fun T ↦ histSubspace P X hX T _)
  (by ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_one]; omega)
/-- Monotonicity of `finiteLagRestrictedSubspace` in `p`. -/
theorem finiteLagRestrictedSubspace_mono {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    finiteLagRestrictedSubspace P X hX k p₁ ≤ finiteLagRestrictedSubspace P X hX k p₂ :=
  histSubspace_mono P X hX (fun _ ⟨h1, h2⟩ ↦
    ⟨by have : (p₁ : ℤ) ≤ (p₂ : ℤ) := Int.ofNat_le.mpr hp; omega, h2⟩) Set.Subset.rfl
/-- `oneLagRestrictedSubspace ≤ finiteLagRestrictedSubspace p` for `1 ≤ p`. -/
theorem oneLagRestrictedSubspace_le_finiteLagRestrictedSubspace {p : ℕ} (hp : 1 ≤ p) :
    oneLagRestrictedSubspace P X hX k ≤ finiteLagRestrictedSubspace P X hX k p := by
  rw [← finiteLagRestrictedSubspace_one]; exact finiteLagRestrictedSubspace_mono P X hX k hp
/-- `finiteLagRestrictedSubspace p ≤ fullHistoryRestrictedSubspace`. -/
theorem finiteLagRestrictedSubspace_le_fullHistoryRestrictedSubspace (p : ℕ) :
    finiteLagRestrictedSubspace P X hX k p ≤ fullHistoryRestrictedSubspace P X hX k :=
  histSubspace_mono P X hX (fun _ ⟨_, h⟩ ↦ h) Set.Subset.rfl
/-- `fullHistoryRestrictedSubspace ≤ fullHistoryFullSubspace`. -/
theorem fullHistoryRestrictedSubspace_le_fullHistoryFullSubspace :
    fullHistoryRestrictedSubspace P X hX k ≤ fullHistoryFullSubspace P X hX k :=
  histSubspace_mono P X hX Set.Subset.rfl (Set.subset_univ _)
/-- `oneLagFullSubspace ≤ finiteLagFullSubspace p` for `1 ≤ p`. -/
theorem oneLagFullSubspace_le_finiteLagFullSubspace {p : ℕ} (hp : 1 ≤ p) :
    oneLagFullSubspace P X hX k ≤ finiteLagFullSubspace P X hX k p := histSubspace_mono P X hX
  (fun _ (hm : _ = k) ↦ ⟨by have : (1 : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr hp; omega, hm.le⟩)
  Set.Subset.rfl
/-- `finiteLagFullSubspace p ≤ fullHistoryFullSubspace`. -/
theorem finiteLagFullSubspace_le_fullHistoryFullSubspace (p : ℕ) :
    finiteLagFullSubspace P X hX k p ≤ fullHistoryFullSubspace P X hX k :=
  histSubspace_mono P X hX (fun _ ⟨_, h⟩ ↦ h) Set.Subset.rfl
/-- `oneLagFullSubspace ≤ fullHistoryFullSubspace`. -/
theorem oneLagFullSubspace_le_fullHistoryFullSubspace :
    oneLagFullSubspace P X hX k ≤ fullHistoryFullSubspace P X hX k :=
  histSubspace_mono P X hX (fun _ (hm : _ = k) ↦ hm.le) (Set.subset_univ _)
/-- `finiteLagRestrictedSubspace p ≤ finiteLagFullSubspace p`. -/
theorem finiteLagRestrictedSubspace_le_finiteLagFullSubspace (p : ℕ) :
    finiteLagRestrictedSubspace P X hX k p ≤ finiteLagFullSubspace P X hX k p :=
  histSubspace_mono P X hX Set.Subset.rfl (Set.subset_univ _)
/-- **Full-history trace Granger causality** `F^{GC,∞}_{s → r | o}` (`\label{si:fullhistory}`). -/
def fullHistoryGranger : ℝ :=
  ((predErrorCov (fullHistoryRestrictedSubspace P X hX k) (receiverTargets P X hX k)).trace -
    (predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k)).trace) /
    (predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k)).trace
/-- Definitional unfolding of `fullHistoryGranger`. -/
theorem fullHistoryGranger_def : fullHistoryGranger P X hX k =
    ((predErrorCov (fullHistoryRestrictedSubspace P X hX k) (receiverTargets P X hX k)).trace -
      (predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k)).trace) /
      (predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k)).trace := by
  rw [fullHistoryGranger.eq_1]
/-- **Finite-`p`-lag trace Granger causality** `F^{GC,p}_{s → r | o}`. -/
def finiteLagGranger (p : ℕ) : ℝ :=
  ((predErrorCov (finiteLagRestrictedSubspace P X hX k p) (receiverTargets P X hX k)).trace -
    (predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k)).trace) /
    (predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k)).trace
/-- Definitional unfolding of `finiteLagGranger`. -/
theorem finiteLagGranger_def (p : ℕ) : finiteLagGranger P X hX k p =
    ((predErrorCov (finiteLagRestrictedSubspace P X hX k p) (receiverTargets P X hX k)).trace -
      (predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k)).trace) /
      (predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k)).trace := by
  rw [finiteLagGranger.eq_1]
/-- Nonnegativity of `fullHistoryGranger`. -/
theorem fullHistoryGranger_nonneg : 0 ≤ fullHistoryGranger P X hX k := by
  rw [fullHistoryGranger_def]
  exact predErrorCov_ratio_nonneg (fullHistoryRestrictedSubspace_le_fullHistoryFullSubspace
    _ _ _ _) _
/-- Nonnegativity of `finiteLagGranger`. -/
theorem finiteLagGranger_nonneg (p : ℕ) : 0 ≤ finiteLagGranger P X hX k p := by
  rw [finiteLagGranger_def]; exact predErrorCov_ratio_nonneg
    (finiteLagRestrictedSubspace_le_finiteLagFullSubspace _ _ _ _ p) _
/-- **Full-history Geweke / Gaussian transfer entropy** (bits). -/
def fullHistoryGeweke [DecidableEq r] : ℝ := (1 / 2 : ℝ) * Real.logb 2
  ((predErrorCov (fullHistoryRestrictedSubspace P X hX k) (receiverTargets P X hX k)).det /
    (predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k)).det)
/-- Definitional unfolding of `fullHistoryGeweke`. -/
theorem fullHistoryGeweke_def [DecidableEq r] : fullHistoryGeweke P X hX k = (1 / 2 : ℝ) *
    Real.logb 2 ((predErrorCov (fullHistoryRestrictedSubspace P X hX k)
      (receiverTargets P X hX k)).det /
      (predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k)).det) := by
  rw [fullHistoryGeweke.eq_1]
/-- **Finite-`p`-lag Geweke / Gaussian transfer entropy** (bits). -/
def finiteLagGeweke [DecidableEq r] (p : ℕ) : ℝ := (1 / 2 : ℝ) * Real.logb 2
  ((predErrorCov (finiteLagRestrictedSubspace P X hX k p) (receiverTargets P X hX k)).det /
    (predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k)).det)
/-- Definitional unfolding of `finiteLagGeweke`. -/
theorem finiteLagGeweke_def [DecidableEq r] (p : ℕ) : finiteLagGeweke P X hX k p = (1 / 2 : ℝ) *
    Real.logb 2 ((predErrorCov (finiteLagRestrictedSubspace P X hX k p)
      (receiverTargets P X hX k)).det /
      (predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k)).det) := by
  rw [finiteLagGeweke.eq_1]
end PredictorSubspaces
end VAR1HistorySubspaces

section MatrixHelpers
private lemma condSourceCov_le_covS {s r o : Type*} [Finite s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hcovZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    condSourceCov S ≤ S.submatrix Sum.inl Sum.inl := by
  rw [Matrix.le_iff, condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, sub_sub_cancel]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hcovZ.inv.posSemidef.mul_mul_conjTranspose_same (S.submatrix Sum.inl Sum.inr)
private lemma posSemidef_covMatrix_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → EuclideanSpace ℝ ι} (hV : MemLp V 2 P) :
    (TauCeti.covMatrix (P.map V)).PosSemidef := TauCeti.posSemidef_covMatrix (P.map V)
  ((memLp_map_measure_iff aestronglyMeasurable_id hV.aestronglyMeasurable.aemeasurable).2 hV)
private lemma trace_le_trace_of_le {r : Type*} [Fintype r] {A B : Matrix r r ℝ}
    (hAB : A ≤ B) : A.trace ≤ B.trace := by
  refine sub_nonneg.mp ?_; rw [← Matrix.trace_sub]; simpa [Matrix.trace] using
    Finset.sum_nonneg fun i _ ↦ (Matrix.le_iff.mp hAB).diag_nonneg (i := i)
private lemma groupGranger_eq_groupLoca_mul_one_sub_penalty_of_le {s r : Type*}
    [Fintype s] [Fintype r] (A_rs : Matrix r s ℝ) {covS covS_cond : Matrix s s ℝ}
    (hcond : covS_cond.PosSemidef) (hle : covS_cond ≤ covS) (covEpsR : Matrix r r ℝ) :
    groupGranger A_rs covS_cond covEpsR =
      groupLoca A_rs covS covEpsR * (1 - groupPenalty A_rs covS covS_cond) := by
  have htr_cond := trace_mul_mul_transpose_nonneg A_rs hcond
  have htr_diff := trace_mul_mul_transpose_nonneg A_rs (Matrix.le_iff.mp hle)
  have htr_le : (A_rs * covS_cond * A_rsᵀ).trace ≤ (A_rs * covS * A_rsᵀ).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr_diff; exact htr_diff
  rcases eq_or_lt_of_le (htr_cond.trans htr_le) with h0 | hpos
  · simp [groupGranger_def, groupLoca_def, le_antisymm (htr_le.trans h0.symm.le) htr_cond, ← h0]
  · exact groupGranger_eq_groupLoca_mul_one_sub_penalty A_rs covS covS_cond covEpsR hpos
private lemma geweke_nonneg_of_le {r : Type*} [Fintype r] [DecidableEq r]
    {E A : Matrix r r ℝ} (hE : E.PosDef) (hEA : E ≤ A) :
    0 ≤ (1 / 2 : ℝ) * Real.logb 2 (A.det / E.det) := mul_nonneg (by norm_num)
  (Real.logb_nonneg (by norm_num) ((one_le_div hE.det_pos).mpr (hE.posSemidef.det_le_det hEA)))
private lemma geweke_le_geweke_of_le {r : Type*} [Fintype r] [DecidableEq r]
    {E A B : Matrix r r ℝ} (hE : E.PosDef) (hEA : E ≤ A) (hAB : A ≤ B) :
    (1 / 2 : ℝ) * Real.logb 2 (A.det / E.det) ≤ (1 / 2 : ℝ) * Real.logb 2 (B.det / E.det) := by
  have hA : A.PosDef := by
    simpa only [add_sub_cancel] using hE.add_posSemidef (Matrix.le_iff.mp hEA)
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
    (div_pos hA.det_pos hE.det_pos)
    (div_le_div_of_nonneg_right (hA.posSemidef.det_le_det hAB) hE.det_pos.le)) (by norm_num)
/-- Determinant ratio equivalence for `eq:TE_Ndim`:
`det (B + Σ_{ε_r}) / det Σ_{ε_r} = det (I + Σ_{ε_r}⁻¹ B)`. -/
theorem det_add_div_det_eq_det_one_add_inv_mul {r : Type*} [Fintype r] [DecidableEq r]
    {B covEpsR : Matrix r r ℝ} (hcovEpsR : covEpsR.PosDef) :
    (B + covEpsR).det / covEpsR.det = (1 + covEpsR⁻¹ * B).det := by
  have hdet : covEpsR.det * (1 + covEpsR⁻¹ * B).det = (B + covEpsR).det := by
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv covEpsR hcovEpsR.det_pos.ne'.isUnit, Matrix.one_mul, add_comm]
  exact (eq_div_of_mul_eq hcovEpsR.det_pos.ne' ((mul_comm _ covEpsR.det).trans hdet)).symm
end MatrixHelpers

section VAR1ModelAndBounds
variable {Ω s r o : Type*} [MeasurableSpace Ω] [Fintype s] [DecidableEq s] [Fintype r]
  [DecidableEq r] [Fintype o] [DecidableEq o] {P : Measure Ω} [IsProbabilityMeasure P]
  {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ} {X : ℤ → Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))}
  (hX : ∀ m : ℤ, MemLp (X m) 2 P) (hX_mean : ∀ (m : ℤ) (j : s ⊕ (r ⊕ o)), ∫ ω, X m ω j ∂P = 0)
  {k : ℤ} {ε_r : Ω → EuclideanSpace ℝ r} (hε : MemLp ε_r 2 P)
  (hε_mean : ∀ i : r, ∫ ω, ε_r ω i ∂P = 0)
  (huncorr : ∀ m ≤ k, ∀ (i : r) (j : s ⊕ (r ⊕ o)),
    cov[fun ω ↦ ε_r ω i, fun ω ↦ X m ω j; P] = 0)
  (hmodel : ∀ᵐ ω ∂P,
    (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (X (k + 1) ω)).2).1 =
      A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X k ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X k ω)).1 + ε_r ω)
include P A_rz A_rs X hX hX_mean k ε_r hε hε_mean huncorr hmodel

private lemma fullHistoryFullSubspace_split :
    let U : r → Lp ℝ 2 P := fun i ↦ (∑ l : r ⊕ o, A_rz i l • procCoordLp P X hX k (Sum.inr l))
      + (∑ j : s, A_rs i j • procCoordLp P X hX k (Sum.inl j))
    let E : r → Lp ℝ 2 P := fun i ↦ (memLp_coord_euclid hε i).toLp (fun ω ↦ ε_r ω i)
    (∀ i, receiverTargets P X hX k i = U i + E i) ∧ (∀ i, U i ∈ oneLagFullSubspace P X hX k) ∧
      (∀ i, ∀ g ∈ fullHistoryFullSubspace P X hX k, ⟪E i, g⟫_ℝ = 0) ∧
      Matrix.of (fun i j ↦ ⟪E i, E j⟫_ℝ) = TauCeti.covMatrix (P.map ε_r) := by
  intro U E; refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i g hg ↦ ?_, ?_⟩
  · apply Lp.ext; filter_upwards [procCoordLp_coeFn_ae P X hX (k + 1) (Sum.inr (Sum.inl i)),
      Lp.coeFn_add (U i) (E i), Lp.coeFn_add (∑ l : r ⊕ o, A_rz i l • procCoordLp P X hX k
        (Sum.inr l)) (∑ j : s, A_rs i j • procCoordLp P X hX k (Sum.inl j)),
      sum_smul_procCoordLp_ae X hX k (A_rz i) Sum.inr, sum_smul_procCoordLp_ae X hX k (A_rs i)
        Sum.inl, (memLp_coord_euclid hε i).coeFn_toLp, hmodel] with ω hY hUE hU hZω hSω hE hmod
    have hm := congrArg (fun v : EuclideanSpace ℝ r ↦ v i) hmod
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hm
    dsimp only [U] at hUE; rw [hUE, Pi.add_apply, hU, Pi.add_apply, hZω, hSω, hE,
      show (receiverTargets P X hX k i : Ω → ℝ) ω = X (k + 1) ω (Sum.inr (Sum.inl i)) by
        simpa [receiverTargets_def] using hY]; exact hm
  · let K1 := oneLagFullSubspace P X hX k
    exact K1.add_mem (K1.sum_mem fun _ _ ↦ K1.smul_mem _ (procCoordLp_mem_histSubspace P X hX rfl
      (Set.mem_univ _))) (K1.sum_mem fun _ _ ↦ K1.smul_mem _ (procCoordLp_mem_histSubspace
      P X hX rfl (Set.mem_univ _)))
  · dsimp only [fullHistoryFullSubspace] at hg; rw [histSubspace_def] at hg
    refine inner_eq_zero_of_mem_topologicalClosure_span (fun w hw ↦ ?_) g hg
    rcases hw with ⟨m, hm, j, _, rfl⟩
    rw [procCoordLp_eq_toLp P X hX m j (memLp_coord_euclid (hX m) j)]; dsimp only [E]
    rw [inner_toLp_eq_cov (memLp_coord_euclid hε i) (memLp_coord_euclid (hX m) j)
      (hε_mean i) (hX_mean m j)]; exact huncorr m hm i j
  · ext i j; rw [Matrix.of_apply]; dsimp only [E]; rw [inner_toLp_eq_cov (memLp_coord_euclid hε i)
      (memLp_coord_euclid hε j) (hε_mean i) (hε_mean j), covMatrix_map_apply hε i j]

/-- **Unrestricted Markov invariance** (`\label{si:fullhistory}`): adding history to the
unrestricted VAR(1) model leaves the prediction-error covariance equal to `Σ_{ε_r}`. -/
theorem predErrorCov_fullHistoryFullSubspace_eq :
    predErrorCov (fullHistoryFullSubspace P X hX k) (receiverTargets P X hX k) =
        TauCeti.covMatrix (P.map ε_r) ∧
      predErrorCov (oneLagFullSubspace P X hX k) (receiverTargets P X hX k) =
        TauCeti.covMatrix (P.map ε_r) := by
  obtain ⟨hsplit, hU, hE, hGram⟩ :=
    fullHistoryFullSubspace_split hX hX_mean hε hε_mean huncorr hmodel
  have hinv := predErrorCov_eq_of_le_of_mem_of_inner_eq_zero
    (oneLagFullSubspace_le_fullHistoryFullSubspace P X hX k) hsplit hU hE
  exact ⟨hinv.2.trans hGram, hinv.1.symm.trans (hinv.2.trans hGram)⟩
/-- Unrestricted `p`-lag Markov invariance (`1 ≤ p`). -/
theorem predErrorCov_finiteLagFullSubspace_eq {p : ℕ} (hp : 1 ≤ p) :
    predErrorCov (finiteLagFullSubspace P X hX k p) (receiverTargets P X hX k) =
      TauCeti.covMatrix (P.map ε_r) := by
  obtain ⟨hsplit, hU, hE, hGram⟩ :=
    fullHistoryFullSubspace_split hX hX_mean hε hε_mean huncorr hmodel
  exact (predErrorCov_eq_gram_of_mem_of_inner_eq_zero (finiteLagFullSubspace P X hX k p) hsplit
    (fun i ↦ oneLagFullSubspace_le_finiteLagFullSubspace P X hX k hp (hU i)) (fun i g hg ↦
      hE i g (finiteLagFullSubspace_le_fullHistoryFullSubspace P X hX k p hg))).trans hGram

/-- **One-lag restricted covariance match**: `predErrorCov oneLagRestrictedSubspace` equals
`A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ + Σ_{ε_r}`. -/
theorem predErrorCov_oneLagRestrictedSubspace_eq
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef) :
    let S := TauCeti.covMatrix (P.map (X k))
    predErrorCov (oneLagRestrictedSubspace P X hX k) (receiverTargets P X hX k) =
      A_rs * condSourceCov S * A_rsᵀ + TauCeti.covMatrix (P.map ε_r) := by
  intro S
  let A_tilde := restrictedCoeff A_rz A_rs (S.submatrix Sum.inl Sum.inr)
    (S.submatrix Sum.inr Sum.inr)
  let resFn : Ω → EuclideanSpace ℝ r := fun ω ↦
    (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (X (k + 1) ω)).2).1 -
      A_tilde.toEuclideanLin (EuclideanSpace.sumEquivProd (X k ω)).2
  have hres_mem : MemLp resFn 2 P :=
    ((memLp_snd_sumEquiv (hX (k + 1))).continuousLinearMap_comp (𝕜 := ℝ)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ r) (EuclideanSpace ℝ o)).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).toContinuousLinearMap)).sub
      ((memLp_snd_sumEquiv (hX k)).continuousLinearMap_comp (𝕜 := ℝ)
        A_tilde.toEuclideanLin.toContinuousLinearMap)
  have hres_mean : ∀ i : r, ∫ ω, resFn ω i ∂P = 0 := fun i ↦ by
    have hint m j : Integrable (fun ω ↦ X m ω j) P :=
      (memLp_coord_euclid (hX m) j).integrable one_le_two
    rw [show (fun ω ↦ resFn ω i) = fun ω ↦ X (k + 1) ω (Sum.inr (Sum.inl i)) -
        ∑ l : r ⊕ o, A_tilde i l * X k ω (Sum.inr l) by
      ext ω; simp [resFn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct],
      integral_sub (hint _ _) (integrable_finsetSum _ fun l _ ↦ (hint k (Sum.inr l)).const_mul _),
      hX_mean (k + 1) _, integral_finsetSum _ fun l _ ↦ (hint k (Sum.inr l)).const_mul _]
    simp [integral_const_mul, hX_mean]
  let U : r → Lp ℝ 2 P := fun i ↦ ∑ l : r ⊕ o, A_tilde i l • procCoordLp P X hX k (Sum.inr l)
  let E : r → Lp ℝ 2 P := fun i ↦ (memLp_coord_euclid hres_mem i).toLp (fun ω ↦ resFn ω i)
  have hsplit : ∀ i, receiverTargets P X hX k i = U i + E i := fun i ↦ by
    apply Lp.ext; filter_upwards [procCoordLp_coeFn_ae P X hX (k + 1) (Sum.inr (Sum.inl i)),
      Lp.coeFn_add (U i) (E i), sum_smul_procCoordLp_ae X hX k (A_tilde i) Sum.inr,
      (memLp_coord_euclid hres_mem i).coeFn_toLp] with ω hY hUE hZω hE
    rw [hUE, Pi.add_apply, hZω, hE, show (receiverTargets P X hX k i : Ω → ℝ) ω =
      X (k + 1) ω (Sum.inr (Sum.inl i)) by simpa [receiverTargets_def] using hY]
    simp [resFn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hnorm := (normal_equations_iff (hX k) (hX_mean k) hε hε_mean (huncorr k le_rfl)
    hmodel hcovZ A_tilde).mpr rfl
  have hE : ∀ i, ∀ g ∈ oneLagRestrictedSubspace P X hX k, ⟪E i, g⟫_ℝ = 0 := fun i g hg ↦ by
    dsimp only [oneLagRestrictedSubspace] at hg; rw [histSubspace_def] at hg
    refine inner_eq_zero_of_mem_topologicalClosure_span (fun w hw ↦ ?_) g hg
    rcases hw with ⟨m, hm, j, ⟨l, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hm, procCoordLp_eq_toLp P X hX k (Sum.inr l)
      (memLp_coord_euclid (hX k) (Sum.inr l))]; dsimp only [E]
    rw [inner_toLp_eq_integral (memLp_coord_euclid hres_mem i)
      (memLp_coord_euclid (hX k) (Sum.inr l))]; exact hnorm i l
  rw [predErrorCov_eq_gram_of_mem_of_inner_eq_zero (oneLagRestrictedSubspace P X hX k) hsplit
    (fun i ↦ (oneLagRestrictedSubspace P X hX k).sum_mem fun _ _ ↦ (oneLagRestrictedSubspace P X
      hX k).smul_mem _ (procCoordLp_mem_histSubspace P X hX rfl ⟨_, rfl⟩)) hE,
    show Matrix.of (fun i j ↦ ⟪E i, E j⟫_ℝ) = TauCeti.covMatrix (P.map resFn) by
      ext i j; rw [Matrix.of_apply]; dsimp only [E]; rw [inner_toLp_eq_cov
        (memLp_coord_euclid hres_mem i) (memLp_coord_euclid hres_mem j) (hres_mean i) (hres_mean j),
        covMatrix_map_apply hres_mem i j]]
  exact covMatrix_map_restricted_residual (hX k) hε (huncorr k le_rfl) hmodel hcovZ

/-- **Covariance Loewner sandwich** (`\label{si:fullhistory}`):
`Σ_{ε_r} ≤ Σ^∞_{ε̃_r} ≤ Σ^{(p)}_{ε̃_r} ≤ Σ_{ε̃_r} = A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ + Σ_{ε_r} ≤
A_{rs} Σ_s A_{rs}ᵀ + Σ_{ε_r}`. -/
theorem var1_predErrorCov_loewner_sandwich {p : ℕ} (hp : 1 ≤ p)
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef) :
    let S := TauCeti.covMatrix (P.map (X k)); let covS := S.submatrix Sum.inl Sum.inl
    let covEpsR := TauCeti.covMatrix (P.map ε_r); let Y := receiverTargets P X hX k
    let covInf := predErrorCov (fullHistoryRestrictedSubspace P X hX k) Y
    let covP := predErrorCov (finiteLagRestrictedSubspace P X hX k p) Y
    let cov1 := predErrorCov (oneLagRestrictedSubspace P X hX k) Y
    covEpsR ≤ covInf ∧ covInf ≤ covP ∧ covP ≤ cov1 ∧
      cov1 = A_rs * condSourceCov S * A_rsᵀ + covEpsR ∧ cov1 ≤ A_rs * covS * A_rsᵀ + covEpsR := by
  intro S covS covEpsR Y covInf covP cov1
  have hfull : predErrorCov (fullHistoryFullSubspace P X hX k) Y = covEpsR :=
    (predErrorCov_fullHistoryFullSubspace_eq hX hX_mean hε hε_mean huncorr hmodel).1
  have h1 : cov1 = A_rs * condSourceCov S * A_rsᵀ + covEpsR :=
    predErrorCov_oneLagRestrictedSubspace_eq hX hX_mean hε hε_mean huncorr hmodel hcovZ
  refine ⟨hfull ▸ predErrorCov_le_of_le (fullHistoryRestrictedSubspace_le_fullHistoryFullSubspace
      P X hX k) Y, predErrorCov_le_of_le
      (finiteLagRestrictedSubspace_le_fullHistoryRestrictedSubspace P X hX k p) Y,
    predErrorCov_le_of_le (oneLagRestrictedSubspace_le_finiteLagRestrictedSubspace P X hX k hp) Y,
    h1, ?_⟩
  rw [h1, Matrix.le_iff, add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.le_iff.mp (condSourceCov_le_covS hcovZ)).mul_mul_conjTranspose_same A_rs

/-- Trace-ratio form of `fullHistoryGranger` and `finiteLagGranger` under a VAR(1) model. -/
theorem fullHistoryGranger_eq_trace_ratio {p : ℕ} (hp : 1 ≤ p) :
    let Y := receiverTargets P X hX k; let covEpsR := TauCeti.covMatrix (P.map ε_r)
    fullHistoryGranger P X hX k = ((predErrorCov (fullHistoryRestrictedSubspace P X hX k) Y).trace
        - covEpsR.trace) / covEpsR.trace ∧
      finiteLagGranger P X hX k p = ((predErrorCov (finiteLagRestrictedSubspace P X hX k p)
        Y).trace - covEpsR.trace) / covEpsR.trace := by
  rw [fullHistoryGranger_def, finiteLagGranger_def,
    (predErrorCov_fullHistoryFullSubspace_eq hX hX_mean hε hε_mean huncorr hmodel).1,
    predErrorCov_finiteLagFullSubspace_eq hX hX_mean hε hε_mean huncorr hmodel hp]; exact ⟨rfl, rfl⟩
/-- Monotonicity of `finiteLagGranger` in lag order `1 ≤ p₁ ≤ p₂`. -/
theorem finiteLagGranger_le_of_le {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) :
    finiteLagGranger P X hX k p₂ ≤ finiteLagGranger P X hX k p₁ := by
  rw [(fullHistoryGranger_eq_trace_ratio hX hX_mean hε hε_mean huncorr hmodel (hp₁.trans hp₁₂)).2,
    (fullHistoryGranger_eq_trace_ratio hX hX_mean hε hε_mean huncorr hmodel hp₁).2]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (trace_le_trace_of_le (predErrorCov_le_of_le
    (finiteLagRestrictedSubspace_mono P X hX k hp₁₂) (receiverTargets P X hX k))) _)
    (by simpa [Matrix.trace] using Finset.sum_nonneg fun i _ ↦
      (posSemidef_covMatrix_map hε).diag_nonneg (i := i))
/-- For `p = 1`, `finiteLagGranger` coincides with the one-lag `groupGranger` statistic. -/
theorem finiteLagGranger_one_eq_groupGranger
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef) :
    finiteLagGranger P X hX k 1 = groupGranger A_rs (condSourceCov (TauCeti.covMatrix
      (P.map (X k)))) (TauCeti.covMatrix (P.map ε_r)) := by
  rw [(fullHistoryGranger_eq_trace_ratio hX hX_mean hε hε_mean huncorr hmodel le_rfl).2,
    predErrorCov_congr (finiteLagRestrictedSubspace_one P X hX k) _,
    predErrorCov_oneLagRestrictedSubspace_eq hX hX_mean hε hε_mean huncorr hmodel hcovZ,
    groupGranger_eq_restricted_ratio]

/-- **Main Proposition (`\label{si:fullhistory}`)**:
`0 ≤ F^{GC,∞}_{s → r | o} ≤ F^{GC,p}_{s → r | o} ≤ F^{GC}_{s → r | o} =
F^{op}_{s → r} (1 - 𝒫_{s → r | o}) ≤ F^{op}_{s → r}`. -/
theorem fullHistoryGranger_proposition {p : ℕ} (hp : 1 ≤ p)
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef) :
    let S := TauCeti.covMatrix (P.map (X k)); let covS := S.submatrix Sum.inl Sum.inl
    let covEpsR := TauCeti.covMatrix (P.map ε_r)
    0 ≤ fullHistoryGranger P X hX k ∧ fullHistoryGranger P X hX k ≤ finiteLagGranger P X hX k p ∧
      finiteLagGranger P X hX k p ≤ groupGranger A_rs (condSourceCov S) covEpsR ∧
      groupGranger A_rs (condSourceCov S) covEpsR =
        groupLoca A_rs covS covEpsR * (1 - groupPenalty A_rs covS (condSourceCov S)) ∧
      groupLoca A_rs covS covEpsR * (1 - groupPenalty A_rs covS (condSourceCov S)) ≤
        groupLoca A_rs covS covEpsR := by
  intro S covS covEpsR
  obtain ⟨_, hinf_p, hp_1, h1_eq, _⟩ :=
    var1_predErrorCov_loewner_sandwich hX hX_mean hε hε_mean huncorr hmodel hp hcovZ
  obtain ⟨hrat_inf, hrat_p⟩ :=
    fullHistoryGranger_eq_trace_ratio hX hX_mean hε hε_mean huncorr hmodel hp
  have hε_tr : 0 ≤ covEpsR.trace := by
    dsimp only [covEpsR]
    simpa [Matrix.trace] using
      Finset.sum_nonneg fun i _ ↦ (posSemidef_covMatrix_map hε).diag_nonneg (i := i)
  have hpen := groupGranger_eq_groupLoca_mul_one_sub_penalty_of_le A_rs
    (posSemidef_condSourceCov (posSemidef_covMatrix_map (hX k)) hcovZ)
    (condSourceCov_le_covS hcovZ) covEpsR
  refine ⟨fullHistoryGranger_nonneg P X hX k, ?_, ?_, hpen,
    hpen ▸ groupGranger_le_groupLoca A_rs hcovZ hε_tr⟩
  · rw [hrat_inf, hrat_p]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (trace_le_trace_of_le hinf_p) _) hε_tr
  · rw [hrat_p, ← groupGranger_eq_restricted_ratio A_rs (condSourceCov S) covEpsR, ← h1_eq]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (trace_le_trace_of_le hp_1) _) hε_tr

/-- **Trace attenuation bound** (`main.tex:460`): the single-lag correlation penalty lower-bounds
the full-history attenuation `1 - F^{GC,∞}_{s → r | o} / F^{op}_{s → r}`. -/
theorem fullHistory_trace_attenuation_ge
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef)
    (hloca : 0 < groupLoca A_rs ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inl Sum.inl)
      (TauCeti.covMatrix (P.map ε_r))) :
    let S := TauCeti.covMatrix (P.map (X k)); let covS := S.submatrix Sum.inl Sum.inl
    let covEpsR := TauCeti.covMatrix (P.map ε_r)
    groupPenalty A_rs covS (condSourceCov S) ≤
      1 - fullHistoryGranger P X hX k / groupLoca A_rs covS covEpsR := by
  intro S covS covEpsR
  obtain ⟨_, h1, h2, hpen, _⟩ :=
    fullHistoryGranger_proposition hX hX_mean hε hε_mean huncorr hmodel le_rfl hcovZ
  have hdiv : fullHistoryGranger P X hX k / groupLoca A_rs covS covEpsR ≤
      1 - groupPenalty A_rs covS (condSourceCov S) := by
    calc fullHistoryGranger P X hX k / groupLoca A_rs covS covEpsR
        ≤ groupGranger A_rs (condSourceCov S) covEpsR / groupLoca A_rs covS covEpsR :=
          div_le_div_of_nonneg_right (h1.trans h2) hloca.le
      _ = 1 - groupPenalty A_rs covS (condSourceCov S) := by
          rw [hpen, mul_div_cancel_left₀ _ hloca.ne']
  linarith

/-- **Log-determinant (Geweke / Gaussian TE) full-history inequality** (`\label{si:fullhistory}`,
`main.tex:197`): `0 ≤ TE^∞ ≤ TE^{(p)} ≤ TE_{s → r | o} ≤ TE^{op}_{s → r}`. -/
theorem fullHistoryGeweke_inequality {p : ℕ} (hp : 1 ≤ p)
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef)
    (hcovEpsR : (TauCeti.covMatrix (P.map ε_r)).PosDef) :
    let S := TauCeti.covMatrix (P.map (X k)); let covS := S.submatrix Sum.inl Sum.inl
    let covEpsR := TauCeti.covMatrix (P.map ε_r); let Y := receiverTargets P X hX k
    let covInf := predErrorCov (fullHistoryRestrictedSubspace P X hX k) Y
    let covP := predErrorCov (finiteLagRestrictedSubspace P X hX k p) Y
    let cov1 := predErrorCov (oneLagRestrictedSubspace P X hX k) Y
    0 ≤ (1 / 2 : ℝ) * Real.logb 2 (covInf.det / covEpsR.det) ∧
      (1 / 2 : ℝ) * Real.logb 2 (covInf.det / covEpsR.det) ≤
        (1 / 2 : ℝ) * Real.logb 2 (covP.det / covEpsR.det) ∧
      (1 / 2 : ℝ) * Real.logb 2 (covP.det / covEpsR.det) ≤
        (1 / 2 : ℝ) * Real.logb 2 (cov1.det / covEpsR.det) ∧
      (1 / 2 : ℝ) * Real.logb 2 (cov1.det / covEpsR.det) ≤
        (1 / 2 : ℝ) * Real.logb 2 ((A_rs * covS * A_rsᵀ + covEpsR).det / covEpsR.det) ∧
      fullHistoryGeweke P X hX k = (1 / 2 : ℝ) * Real.logb 2 (covInf.det / covEpsR.det) ∧
      finiteLagGeweke P X hX k p = (1 / 2 : ℝ) * Real.logb 2 (covP.det / covEpsR.det) := by
  intro S covS covEpsR Y covInf covP cov1
  obtain ⟨hle_eps, hle_p, hle_1, _, hle_op⟩ :=
    var1_predErrorCov_loewner_sandwich hX hX_mean hε hε_mean huncorr hmodel hp hcovZ
  refine ⟨geweke_nonneg_of_le hcovEpsR hle_eps, geweke_le_geweke_of_le hcovEpsR hle_eps hle_p,
    geweke_le_geweke_of_le hcovEpsR (hle_eps.trans hle_p) hle_1,
    geweke_le_geweke_of_le hcovEpsR (hle_eps.trans (hle_p.trans hle_1)) hle_op,
    by rw [fullHistoryGeweke_def,
      (predErrorCov_fullHistoryFullSubspace_eq hX hX_mean hε hε_mean huncorr hmodel).1],
    by rw [finiteLagGeweke_def,
      predErrorCov_finiteLagFullSubspace_eq hX hX_mean hε hε_mean huncorr hmodel hp]⟩

/-- **Geweke / TE attenuation bound** (`main.tex:460`): the one-lag log-determinant penalty
lower-bounds the full-history Geweke attenuation `1 - TE^∞ / TE^{op}`. -/
theorem fullHistory_geweke_attenuation_ge
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef)
    (hcovEpsR : (TauCeti.covMatrix (P.map ε_r)).PosDef)
    (hTE_op : 0 < (1 / 2 : ℝ) * Real.logb 2 ((A_rs *
      ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inl Sum.inl) * A_rsᵀ +
      TauCeti.covMatrix (P.map ε_r)).det / (TauCeti.covMatrix (P.map ε_r)).det)) :
    let S := TauCeti.covMatrix (P.map (X k)); let covS := S.submatrix Sum.inl Sum.inl
    let covEpsR := TauCeti.covMatrix (P.map ε_r)
    let cov1 := predErrorCov (oneLagRestrictedSubspace P X hX k) (receiverTargets P X hX k)
    let TE_op := (1 / 2 : ℝ) * Real.logb 2 ((A_rs * covS * A_rsᵀ + covEpsR).det / covEpsR.det)
    1 - ((1 / 2 : ℝ) * Real.logb 2 (cov1.det / covEpsR.det)) / TE_op ≤
      1 - fullHistoryGeweke P X hX k / TE_op := by
  obtain ⟨_, h1, h2, _, hinf_eq, _⟩ :=
    fullHistoryGeweke_inequality hX hX_mean hε hε_mean huncorr hmodel le_rfl hcovZ hcovEpsR
  exact sub_le_sub_left (div_le_div_of_nonneg_right (hinf_eq ▸ h1.trans h2) hTE_op.le) 1

/-- Equivalence of one-lag and operator Geweke ratios with `eq:TE_Ndim`
`(1/2) log₂ det(I + Σ_{ε_r}⁻¹ A_{rs} Σ A_{rs}ᵀ)`. -/
theorem geweke_oneLag_and_op_eq_det_one_add_inv
    (hcovZ : ((TauCeti.covMatrix (P.map (X k))).submatrix Sum.inr Sum.inr).PosDef)
    (hcovEpsR : (TauCeti.covMatrix (P.map ε_r)).PosDef) :
    let S := TauCeti.covMatrix (P.map (X k)); let covS := S.submatrix Sum.inl Sum.inl
    let covEpsR := TauCeti.covMatrix (P.map ε_r)
    let cov1 := predErrorCov (oneLagRestrictedSubspace P X hX k) (receiverTargets P X hX k)
    (1 / 2 : ℝ) * Real.logb 2 (cov1.det / covEpsR.det) =
        (1 / 2 : ℝ) * Real.logb 2 (1 + covEpsR⁻¹ * (A_rs * condSourceCov S * A_rsᵀ)).det ∧
      (1 / 2 : ℝ) * Real.logb 2 ((A_rs * covS * A_rsᵀ + covEpsR).det / covEpsR.det) =
        (1 / 2 : ℝ) * Real.logb 2 (1 + covEpsR⁻¹ * (A_rs * covS * A_rsᵀ)).det := by
  intro S covS covEpsR cov1; dsimp only [cov1]
  rw [predErrorCov_oneLagRestrictedSubspace_eq hX hX_mean hε hε_mean huncorr hmodel hcovZ]
  dsimp only [S, covS, covEpsR]; rw [det_add_div_det_eq_det_one_add_inv_mul hcovEpsR,
    det_add_div_det_eq_det_one_add_inv_mul hcovEpsR]; exact ⟨rfl, rfl⟩
end VAR1ModelAndBounds

section FullHistoryWitness
private abbrev WitnessProbSpace := (Bool × Bool) × (Bool × Bool)
private abbrev witnessMeasure4 : Measure WitnessProbSpace :=
  (fairBoolMeasure.prod fairBoolMeasure).prod (fairBoolMeasure.prod fairBoolMeasure)
private def coordFactor (i k : Fin 4) (b : Bool) : ℝ := if i = k then rademacherBool b else 1
private def witnessCoord (i : Fin 4) (p : WitnessProbSpace) : ℝ :=
  (coordFactor i 0 p.1.1 * coordFactor i 1 p.1.2) * (coordFactor i 2 p.2.1 * coordFactor i 3 p.2.2)
private lemma memLp_witness4_any {β : Type*} [NormedAddCommGroup β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β] (f : WitnessProbSpace → β) :
    MemLp f 2 witnessMeasure4 := let ⟨C, hC⟩ := Finite.exists_le fun p ↦ ‖f p‖
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C (.of_forall hC)
private lemma integral_witnessMeasure4_mul (f₁ f₂ g₁ g₂ : Bool → ℝ) :
    ∫ p : WitnessProbSpace, (f₁ p.1.1 * f₂ p.1.2) * (g₁ p.2.1 * g₂ p.2.2) ∂witnessMeasure4 =
      ((∫ b, f₁ b ∂fairBoolMeasure) * (∫ b, f₂ b ∂fairBoolMeasure)) *
        ((∫ b, g₁ b ∂fairBoolMeasure) * (∫ b, g₂ b ∂fairBoolMeasure)) := by
  rw [integral_prod_mul (fun q : Bool × Bool ↦ f₁ q.1 * f₂ q.2)
    (fun q : Bool × Bool ↦ g₁ q.1 * g₂ q.2), integral_prod_mul f₁ f₂, integral_prod_mul g₁ g₂]
private lemma integral_witnessCoord (i : Fin 4) : ∫ p, witnessCoord i p ∂witnessMeasure4 = 0 := by
  have h1 : ∫ _ : Bool, (1 : ℝ) ∂fairBoolMeasure = 1 := by rw [integral_fairBoolMeasure]; norm_num
  simp_rw [witnessCoord]; rw [integral_witnessMeasure4_mul]; fin_cases i <;> simp [coordFactor, h1]
private lemma cov_witnessCoord (i j : Fin 4) :
    cov[witnessCoord i, witnessCoord j; witnessMeasure4] = if i = j then 1 else 0 := by
  let f (k : Fin 4) (b : Bool) : ℝ := coordFactor i k b * coordFactor j k b
  rw [covariance_eq_sub (memLp_witness4_any _) (memLp_witness4_any _), integral_witnessCoord,
    integral_witnessCoord, mul_zero, sub_zero, show ∫ p, (witnessCoord i * witnessCoord j) p
      ∂witnessMeasure4 = ∫ p, (f 0 p.1.1 * f 1 p.1.2) * (f 2 p.2.1 * f 3 p.2.2) ∂witnessMeasure4
      by congr 1; ext p; simp only [Pi.mul_apply, witnessCoord, f]; ring,
    integral_witnessMeasure4_mul (f 0) (f 1) (f 2) (f 3)]
  fin_cases i <;> fin_cases j <;> simp [f, coordFactor, integral_fairBoolMeasure, -integral_const]
private def witnessLin4 (c : Fin 4 → ℝ) (p : WitnessProbSpace) : ℝ :=
  ∑ i : Fin 4, c i * witnessCoord i p
private def witnessLin4Lp (c : Fin 4 → ℝ) : Lp ℝ 2 witnessMeasure4 :=
  (memLp_witness4_any _).toLp (witnessLin4 c)
private lemma witnessLin4Lp_comb (a b : ℝ) (u v : Fin 4 → ℝ) :
    a • witnessLin4Lp u + b • witnessLin4Lp v = witnessLin4Lp (a • u + b • v) := by
  rw [witnessLin4Lp, witnessLin4Lp, witnessLin4Lp, ← MemLp.toLp_const_smul,
    ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  congr 1; ext p; simp [witnessLin4, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
private lemma integral_witnessLin4 (c : Fin 4 → ℝ) : ∫ p, witnessLin4 c p ∂witnessMeasure4 = 0 := by
  rw [show witnessLin4 c = fun p ↦ ∑ i : Fin 4, c i * witnessCoord i p from rfl,
    integral_finsetSum _ fun i _ ↦ ((memLp_witness4_any _).integrable one_le_two).const_mul _]
  simp [integral_const_mul, integral_witnessCoord]
private lemma cov_witnessLin4 (a b : Fin 4 → ℝ) :
    cov[witnessLin4 a, witnessLin4 b; witnessMeasure4] = ∑ i : Fin 4, a i * b i := by
  have hm (u : Fin 4 → ℝ) i : MemLp (fun p ↦ u i * witnessCoord i p) 2 witnessMeasure4 :=
    (memLp_witness4_any _).const_mul _
  rw [show witnessLin4 a = fun p ↦ ∑ i : Fin 4, a i * witnessCoord i p from rfl, show witnessLin4 b
    = fun p ↦ ∑ i : Fin 4, b i * witnessCoord i p from rfl, covariance_fun_sum_left (hm a)
    (memLp_witness4_any _), Finset.sum_congr rfl fun i _ ↦ covariance_fun_sum_right (hm b) (hm a i)]
  simp [covariance_const_mul_left, covariance_const_mul_right, cov_witnessCoord, mul_comm]
private lemma witnessLin4Lp_inner (a b : Fin 4 → ℝ) :
    ⟪witnessLin4Lp a, witnessLin4Lp b⟫_ℝ = ∑ i : Fin 4, a i * b i := by
  rw [witnessLin4Lp, witnessLin4Lp, inner_toLp_eq_cov (memLp_witness4_any _)
    (memLp_witness4_any _) (integral_witnessLin4 _) (integral_witnessLin4 _), cov_witnessLin4]
private def witnessState (c_s c_r : Fin 4 → ℝ) (p : WitnessProbSpace) :
    EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Empty)) := WithLp.toLp 2 fun
  | Sum.inl _ => witnessLin4 c_s p | Sum.inr (Sum.inl _) => witnessLin4 c_r p
  | Sum.inr (Sum.inr e) => Empty.elim e
private def witnessProcess (m : ℤ) (p : WitnessProbSpace) :
    EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Empty)) :=
  if m = -1 then witnessState ![0, 2, 0, 0] ![2, 0, 0, 0] p
  else if m = 0 then witnessState ![0, 1, 0, 0] ![1, 1, 1, 0] p
  else if m = 1 then witnessState ![0, 1 / 2, 0, 0] ![1 / 2, 1, 1 / 2, 1] p else 0
private lemma witnessProc_r_lp (m : ℤ) :
    procCoordLp witnessMeasure4 witnessProcess (fun k ↦ memLp_witness4_any (witnessProcess k)) m
      (Sum.inr (Sum.inl 0)) = witnessLin4Lp (if m = -1 then ![2, 0, 0, 0] else
        if m = 0 then ![1, 1, 1, 0] else if m = 1 then ![1 / 2, 1, 1 / 2, 1] else 0) := by
  apply Lp.ext; let c := if m = -1 then ![2, 0, 0, 0] else if m = 0 then ![1, 1, 1, 0] else
    if m = 1 then ![1 / 2, 1, 1 / 2, 1] else (0 : Fin 4 → ℝ)
  filter_upwards [procCoordLp_coeFn_ae witnessMeasure4 witnessProcess
      (fun k ↦ memLp_witness4_any (witnessProcess k)) m (Sum.inr (Sum.inl 0)),
    (memLp_witness4_any (witnessLin4 c)).coeFn_toLp] with p h1 h2
  dsimp only [witnessLin4Lp] at h2 ⊢; rw [h1, h2]; dsimp only [witnessProcess, c]
  split_ifs <;> simp [witnessState, witnessLin4]
private lemma fin1_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) (c : ℝ) (h : M 0 0 = c) :
    M = c • 1 := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [h]
private lemma fin1_geweke_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (1 / 2 : ℝ) * Real.logb 2 ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det / (1 : Matrix (Fin 1)
      (Fin 1) ℝ).det) < (1 / 2 : ℝ) * Real.logb 2 ((b • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det /
      (1 : Matrix (Fin 1) (Fin 1) ℝ).det) := by
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, div_one, pow_one]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) ha hab) (by norm_num)

/-- **Non-vacuous finite-probability-space witness** (`\label{si:fullhistory}`): on
`WitnessProbSpace` with bivariate state (`s = Fin 1`, `r = Fin 1`, `o = Empty`),
`0 < F^{GC,∞} = 1/8 < F^{GC} = 1/6 < F^{op} = 1/4` and
`0 < TE^∞ = (1/2) log₂(9/8) < TE = (1/2) log₂(7/6) < TE^{op} = (1/2) log₂(5/4)`. -/
theorem exists_fullHistory_strict_hierarchy_witness :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (X : ℤ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Empty))) (hX : ∀ m : ℤ, MemLp (X m) 2 P)
        (ε_r : Ω → EuclideanSpace ℝ (Fin 1)) (A_rz : Matrix (Fin 1) (Fin 1 ⊕ Empty) ℝ)
        (A_rs : Matrix (Fin 1) (Fin 1) ℝ),
        let S := TauCeti.covMatrix (P.map (X 0)); let covS := S.submatrix Sum.inl Sum.inl
        let covEpsR := TauCeti.covMatrix (P.map ε_r)
        let covInf := predErrorCov (fullHistoryRestrictedSubspace P X hX 0)
          (receiverTargets P X hX 0)
        let cov1 := predErrorCov (oneLagRestrictedSubspace P X hX 0) (receiverTargets P X hX 0)
        (∀ m j, ∫ ω, X m ω j ∂P = 0) ∧ MemLp ε_r 2 P ∧ (∀ i, ∫ ω, ε_r ω i ∂P = 0) ∧
          (∀ m ≤ 0, ∀ i j, cov[fun ω ↦ ε_r ω i, fun ω ↦ X m ω j; P] = 0) ∧ (∀ᵐ ω ∂P,
            (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd (X 1 ω)).2).1 =
              A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X 0 ω)).2 +
                A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X 0 ω)).1 + ε_r ω) ∧
          (S.submatrix Sum.inr Sum.inr).PosDef ∧ covEpsR.PosDef ∧
          0 < fullHistoryGranger P X hX 0 ∧
          fullHistoryGranger P X hX 0 < groupGranger A_rs (condSourceCov S) covEpsR ∧
          groupGranger A_rs (condSourceCov S) covEpsR < groupLoca A_rs covS covEpsR ∧
          fullHistoryGranger P X hX 0 = 1 / 8 ∧
          groupGranger A_rs (condSourceCov S) covEpsR = 1 / 6 ∧
          groupLoca A_rs covS covEpsR = 1 / 4 ∧
          0 < (1 / 2 : ℝ) * Real.logb 2 (covInf.det / covEpsR.det) ∧
          (1 / 2 : ℝ) * Real.logb 2 (covInf.det / covEpsR.det) <
            (1 / 2 : ℝ) * Real.logb 2 (cov1.det / covEpsR.det) ∧
          (1 / 2 : ℝ) * Real.logb 2 (cov1.det / covEpsR.det) < (1 / 2 : ℝ) *
            Real.logb 2 ((A_rs * covS * A_rsᵀ + covEpsR).det / covEpsR.det) := by
  let hX := fun k ↦ memLp_witness4_any (witnessProcess k)
  let A_rz : Matrix (Fin 1) (Fin 1 ⊕ Empty) ℝ :=
    Matrix.of fun _ j ↦ match j with | Sum.inl _ => 1 / 2 | Sum.inr e => Empty.elim e
  let A_rs : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let ε_r : WitnessProbSpace → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ WithLp.toLp 2 ![witnessLin4 ![0, 0, 0, 1] p]
  have hε := memLp_witness4_any ε_r
  have hX_mean : ∀ m j, ∫ p, witnessProcess m p j ∂witnessMeasure4 = 0 := fun m j ↦ by
    rcases j with _ | _ | e <;> first | exact Empty.elim e |
      (simp only [witnessProcess]; split_ifs <;> simp [witnessState, integral_witnessLin4])
  have hε_mean : ∀ i, ∫ p, ε_r p i ∂witnessMeasure4 = 0 := fun i ↦ by
    rw [Subsingleton.elim i 0]; simpa [ε_r] using integral_witnessLin4 ![0, 0, 0, 1]
  have huncorr : ∀ m ≤ 0, ∀ i j, cov[fun p ↦ ε_r p i, fun p ↦ witnessProcess m p j;
      witnessMeasure4] = 0 := fun m hm i j ↦ by
    rw [Subsingleton.elim i 0]; rcases j with _ | _ | e <;> first | exact Empty.elim e |
      (simp only [witnessProcess]; split_ifs <;>
        first | omega | simp [ε_r, witnessState, cov_witnessLin4, Fin.sum_univ_four])
  have hmodel : ∀ᵐ p ∂witnessMeasure4, (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd
      (witnessProcess 1 p)).2).1 = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd
      (witnessProcess 0 p)).2 + A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd
      (witnessProcess 0 p)).1 + ε_r p := .of_forall fun p ↦ by
    ext i; rw [Subsingleton.elim i 0]; simp [witnessProcess, witnessState, ε_r, A_rz, A_rs,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, witnessLin4, Fin.sum_univ_four]; ring
  let S := TauCeti.covMatrix (witnessMeasure4.map (witnessProcess 0))
  have hS : S (Sum.inl 0) (Sum.inl 0) = 1 ∧ S (Sum.inl 0) (Sum.inr (Sum.inl 0)) = 1 ∧
      S (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [S] <;> rw [covMatrix_map_apply (hX 0)] <;>
      simp [witnessProcess, witnessState, cov_witnessLin4, Fin.sum_univ_four]; norm_num
  have hcovZ : (S.submatrix Sum.inr Sum.inr).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(TauCeti.isHermitian_covMatrix _).submatrix Sum.inr, fun x hx ↦ by
      have hx0 : x (Sum.inl 0) ≠ 0 := fun h ↦ hx (funext fun | Sum.inl 0 => h | Sum.inr e => e.elim)
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Matrix.submatrix_apply, hS.2.2]; linarith [mul_self_pos.mpr hx0]⟩
  have hcovEpsR_eq : TauCeti.covMatrix (witnessMeasure4.map ε_r) = 1 := by
    simpa using fin1_eq_smul_one _ 1 (by rw [covMatrix_map_apply hε]; simp [ε_r, cov_witnessLin4,
      Fin.sum_univ_four])
  have hcovInf_eq : predErrorCov (fullHistoryRestrictedSubspace witnessMeasure4 witnessProcess hX 0)
      (receiverTargets witnessMeasure4 witnessProcess hX 0) = (9 / 8 : ℝ) • 1 := by
    let K := fullHistoryRestrictedSubspace witnessMeasure4 witnessProcess hX 0
    let U_inf := witnessLin4Lp ![1 / 2, 3 / 4, 3 / 4, 0]
    let E_inf := witnessLin4Lp ![0, 1 / 4, -(1 / 4), 1]
    have hsplit : receiverTargets witnessMeasure4 witnessProcess hX 0 0 = U_inf + E_inf := by
      rw [receiverTargets_def, witnessProc_r_lp, ← one_smul ℝ U_inf, ← one_smul ℝ E_inf]
      simp only [Int.reduceAdd, Int.reduceNeg, Int.reduceEq, ↓reduceIte]
      dsimp only [U_inf, E_inf]; rw [witnessLin4Lp_comb]; congr 1; ext i; fin_cases i <;> norm_num
    have hU : U_inf ∈ K := by
      convert K.add_mem (K.smul_mem (-(1 / 8 : ℝ)) (procCoordLp_mem_histSubspace _ _ _
        (by simp : (-1 : ℤ) ∈ _) ⟨Sum.inl 0, rfl⟩)) (K.smul_mem (3 / 4 : ℝ)
        (procCoordLp_mem_histSubspace _ _ _ (by simp : (0 : ℤ) ∈ _) ⟨Sum.inl 0, rfl⟩)) using 1
      rw [witnessProc_r_lp, witnessProc_r_lp]; simp only [Int.reduceNeg, Int.reduceEq, ↓reduceIte,
        witnessLin4Lp_comb]; dsimp only [U_inf]; congr 1; ext i; fin_cases i <;> norm_num
    have hE : ∀ g ∈ K, ⟪E_inf, g⟫_ℝ = 0 := fun g hg ↦ by
      dsimp only [K, fullHistoryRestrictedSubspace] at hg; rw [histSubspace_def] at hg
      refine inner_eq_zero_of_mem_topologicalClosure_span (fun w hw ↦ ?_) g hg
      rcases hw with ⟨m, hm, _, ⟨j | e, rfl⟩, rfl⟩
      · rw [Subsingleton.elim j 0, witnessProc_r_lp]; have : m ≤ 0 := hm
        split_ifs <;> first | omega | (rw [witnessLin4Lp_inner, Fin.sum_univ_four]; norm_num)
      · exact Empty.elim e
    change predErrorCov K _ = _
    rw [predErrorCov_eq_gram_of_mem_of_inner_eq_zero K (fun i ↦ Subsingleton.elim i 0 ▸ hsplit)
      (fun _ ↦ hU) (fun _ ↦ hE)]
    exact fin1_eq_smul_one _ (9 / 8) (by
      rw [Matrix.of_apply, witnessLin4Lp_inner, Fin.sum_univ_four]
      simp
      norm_num)
  have hinf_val : fullHistoryGranger witnessMeasure4 witnessProcess hX 0 = 1 / 8 := by
    rw [fullHistoryGranger_def, hcovInf_eq, (predErrorCov_fullHistoryFullSubspace_eq hX hX_mean hε
      hε_mean huncorr hmodel).1, hcovEpsR_eq]; simp [Matrix.trace]; norm_num
  have hZ_inv : (S.submatrix Sum.inr Sum.inr)⁻¹ = (1 / 3 : ℝ) • 1 := Matrix.inv_eq_right_inv
    (by ext (i | e1) (j | e2) <;> first | exact Empty.elim e1 | exact Empty.elim e2 |
      (rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply, hS.2.2]))
  have hcovS_eq : S.submatrix Sum.inl Sum.inl = 1 := by
    simpa using fin1_eq_smul_one _ 1 (by simp [hS.1])
  have hcond_eq : condSourceCov S = (2 / 3 : ℝ) • 1 := by
    rw [condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, hZ_inv]
    exact fin1_eq_smul_one _ (2 / 3) (by simp [Matrix.mul_apply, hS.1, hS.2.1]; norm_num)
  have hgc_val : groupGranger A_rs (condSourceCov S) (TauCeti.covMatrix (witnessMeasure4.map ε_r)) =
      1 / 6 := by rw [groupGranger_def, hcond_eq, hcovEpsR_eq]; simp [Matrix.trace, A_rs]; norm_num
  have hloca_val : groupLoca A_rs (S.submatrix Sum.inl Sum.inl)
      (TauCeti.covMatrix (witnessMeasure4.map ε_r)) = 1 / 4 := by
    rw [groupLoca_def, hcovS_eq, hcovEpsR_eq]; simp [Matrix.trace, A_rs]; norm_num
  have hcov1_eq : predErrorCov (oneLagRestrictedSubspace witnessMeasure4 witnessProcess hX 0)
      (receiverTargets witnessMeasure4 witnessProcess hX 0) = (7 / 6 : ℝ) • 1 := by
    rw [predErrorCov_oneLagRestrictedSubspace_eq hX hX_mean hε hε_mean huncorr hmodel hcovZ,
      hcond_eq, hcovEpsR_eq]; exact fin1_eq_smul_one _ (7 / 6) (by simp [A_rs]; norm_num)
  have hop_mat_eq : A_rs * S.submatrix Sum.inl Sum.inl * A_rsᵀ +
      TauCeti.covMatrix (witnessMeasure4.map ε_r) = (5 / 4 : ℝ) • 1 := by
    rw [hcovS_eq, hcovEpsR_eq]; exact fin1_eq_smul_one _ (5 / 4) (by simp [A_rs]; norm_num)
  refine ⟨WitnessProbSpace, _, witnessMeasure4, inferInstance, witnessProcess, hX, ε_r, A_rz,
    A_rs, hX_mean, hε, hε_mean, huncorr, hmodel, hcovZ, hcovEpsR_eq ▸ Matrix.PosDef.one,
    (by rw [hinf_val]; norm_num), (by rw [hinf_val, hgc_val]; norm_num),
    (by rw [hgc_val, hloca_val]; norm_num), hinf_val, hgc_val, hloca_val, (by
      rw [hcovInf_eq, hcovEpsR_eq]; simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one, div_one, pow_one]; exact mul_pos (by norm_num) (Real.logb_pos (by norm_num)
        (by norm_num))),
    (by rw [hcovInf_eq, hcov1_eq, hcovEpsR_eq]; exact fin1_geweke_lt (by norm_num) (by norm_num)),
    (by rw [hcov1_eq, hop_mat_eq, hcovEpsR_eq]; exact fin1_geweke_lt (by norm_num) (by norm_num))⟩
end FullHistoryWitness
end Papers.arxiv_2610_32867

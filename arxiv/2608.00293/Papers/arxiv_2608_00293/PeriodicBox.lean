module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Derivatives and Periodic-Box Analysis

Shared spatial differential operators (`spatialGradMatrix`, `spatialLaplacian`), periodic-square
integration by parts, and the periodic fundamental lemma of the calculus of variations used by the
energy-dissipation and minimizing-movement modules of `arXiv:2608.00293`.

## Main declarations

- `spatialGradMatrix`, `spatialLaplacian`: spatial gradient matrix and Laplacian on $\mathbb{R}^2$.
- `periodic_box_ibp_component`: divergence-theorem integration by parts on periodic squares
  $[-L, L]^2$.
- `periodic_weak_eq_zero`: du Bois-Reymond lemma on the periodic square $[-L, L]^2$ via smooth
  bump functions lifted along the torus embedding $T(x_1, x_2) \in S^1 \times S^1 \subset
  \mathbb{R}^4$.

## Source correspondence

- `4-ourmodel.tex` (`\eqref{eq:energydissipation}`, `\eqref{eq:mm}`).
- `6-variational.tex` (`\eqref{eq:acminmov}`, lines 78--87).
-/

@[expose] public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix Gradient

/-! ### Spatial Operators and Matrix-Vector Linear Algebra -/

/-- Spatial gradient matrix `G_f(x) = [∂_{x_0} f(x), ∂_{x_1} f(x)]` of a map `f : ℝ² → ℝᵈ`. -/
noncomputable def spatialGradMatrix {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ f x (EuclideanSpace.single b 1) a

/-- Defining formula for `spatialGradMatrix`. -/
@[simp]
theorem spatialGradMatrix_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) (a : Fin d) (b : Fin 2) :
    spatialGradMatrix f x a b = fderiv ℝ f x (EuclideanSpace.single b 1) a := rfl

/-- Spatial Laplacian `Δ f(x) = ∂_{x_0}^2 f(x) + ∂_{x_1}^2 f(x)` of a map `f : ℝ² → ℝᵈ`. -/
noncomputable def spatialLaplacian {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin d) :=
  ∑ b : Fin 2,
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1)) x (EuclideanSpace.single b 1)

/-- Defining formula for `spatialLaplacian`. -/
theorem spatialLaplacian_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialLaplacian f x =
      ∑ b : Fin 2,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1)) x
          (EuclideanSpace.single b 1) := rfl

/-- Entrywise expansion of `Matrix.toEuclideanLin` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanLin_apply_eq_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (a : Fin m) :
    M.toEuclideanLin v a = ∑ b : Fin n, M a b * v b := by
  rw [Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct]

/-- Composition compatibility `(A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v)`. -/
theorem toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext a
  exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) a).symm

/-- Identity matrix acts trivially under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext a
  exact congrFun (Matrix.one_mulVec v.ofLp) a

/-- Inner-product expansion `⟨u, M v⟩ = ∑ a b, u_a M_{ab} v_b`. -/
theorem inner_toEuclideanLin_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (M.toEuclideanLin v) = ∑ a : Fin d, ∑ b : Fin d, u a * M a b * v b := by
  simp [PiLp.inner_apply, toEuclideanLin_apply_eq_mulVec, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm]

/-! ### Periodic Box Geometry, Continuity, and Integration by Parts -/

/-- Continuity of the coordinate embedding `(x₁, x₂) ↦ !₂[x₁, x₂]`. -/
theorem toLp_pair_continuous :
    Continuous (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) := by
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hpi : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact e.continuous.comp hpi

/-- Compactness of the closed square $[-L, L]^2 \subset \mathbb{R}^2$. -/
theorem box_isCompact (L : ℝ) :
    IsCompact ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) :=
  (isCompact_Icc.prod isCompact_Icc).image toLp_pair_continuous

private lemma ofLp_box_preimage (L : ℝ) :
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))) ⁻¹'
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) =
      (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := by
  ext x
  simp only [Set.mem_preimage, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinTwo_apply,
    Set.mem_prod, Set.mem_Icc, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, x 1, ⟨h0, h1⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨ha, hb⟩

/-- Measurability of the closed square $[-L, L]^2 \subset \mathbb{R}^2$. -/
theorem box_measurableSet (L : ℝ) :
    MeasurableSet ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) :=
  (box_isCompact L).measurableSet

/-- Finite Lebesgue volume of the closed square $[-L, L]^2 \subset \mathbb{R}^2$. -/
theorem box_volume_ne_top (L : ℝ) :
    MeasureTheory.volume ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) ≠ ⊤ :=
  (box_isCompact L).measure_lt_top.ne

private lemma box_setIntegral_eq_iterated {L : ℝ} (hL : 0 ≤ L) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : MeasureTheory.IntegrableOn f
      ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) MeasureTheory.volume) :
    ∫ x in ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)), f x ∂MeasureTheory.volume =
      ∫ x₁ in (-L)..L, ∫ x₂ in (-L)..L, f !₂[x₁, x₂] := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = !₂[p.1, p.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  have hpre : e ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) =
      (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := ofLp_box_preimage L
  have hcov : ∫ x in e ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L), f (e.symm (e x))
        ∂MeasureTheory.volume =
      ∫ p in Set.Icc (-L) L ×ˢ Set.Icc (-L) L, f (e.symm p) ∂MeasureTheory.volume :=
    hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ f (e.symm p))
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
  have hcongr1 :
      ∫ x in e ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L), f (e.symm (e x)) ∂MeasureTheory.volume =
        ∫ x in ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
          (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)), f x ∂MeasureTheory.volume := by
    rw [hpre]
    simp only [MeasurableEquiv.symm_apply_apply]
  have hf_prod : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ f (e.symm p))
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have h1 : MeasureTheory.IntegrableOn ((fun p : ℝ × ℝ ↦ f (e.symm p)) ∘ e)
        (e ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) MeasureTheory.volume := by
      rw [hpre]
      simpa [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp h1
  have hprod := MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ ↦ f (e.symm p)) hf_prod
  rw [← hcongr1, hcov]
  change (∫ p in Set.Icc (-L) L ×ˢ Set.Icc (-L) L, f (e.symm p)
      ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = _
  rw [hprod]
  have hL_le : -L ≤ L := by linarith
  simp_rw [he_symm]
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hL_le]
  refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hL_le]

private noncomputable def pairToEuclid2CLM : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    ((ContinuousLinearEquiv.piFinTwo ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap)

private lemma pairToEuclid2CLM_apply (p : ℝ × ℝ) :
    pairToEuclid2CLM p = !₂[p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma fderiv_pair_toLp (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ × ℝ) {df : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hf : HasFDerivAt f df !₂[x.1, x.2]) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ f !₂[q.1, q.2]) (df.comp pairToEuclid2CLM) x := by
  have hc := hf.comp x (pairToEuclid2CLM.hasFDerivAt (x := x))
  have heq : (f ∘ ⇑pairToEuclid2CLM) = fun q : ℝ × ℝ ↦ f !₂[q.1, q.2] := by
    funext q
    simp [pairToEuclid2CLM_apply q]
  rwa [heq] at hc

private lemma pair_clm_unit_zero :
    pairToEuclid2CLM (1, 0) = EuclideanSpace.single (0 : Fin 2) 1 := by
  rw [pairToEuclid2CLM_apply]
  ext i
  fin_cases i <;> simp

private lemma pair_clm_unit_one :
    pairToEuclid2CLM (0, 1) = EuclideanSpace.single (1 : Fin 2) 1 := by
  rw [pairToEuclid2CLM_apply]
  ext i
  fin_cases i <;> simp

/-- Continuity of `x ↦ gradient W (u x)` when `W` is `C¹` and `u` is continuous. -/
theorem continuous_gradient_comp {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ContDiff ℝ 1 W) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hu : Continuous u) : Continuous (fun x ↦ gradient W (u x)) := by
  have h1 : Continuous (fun x ↦ fderiv ℝ W (u x)) := (hW.continuous_fderiv (by norm_num)).comp hu
  change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ W (u x)))
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp h1

/-- Continuity of finite `Fin n`-indexed sums of continuous functions. -/
theorem continuous_sum_univ {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {n : ℕ} (f : Fin n → α → β)
    (hf : ∀ i : Fin n, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ))

/-- Continuity of the second directional derivative `x ↦ ∂_v^2 u(x)` for `u ∈ C²`. -/
theorem continuous_snd_dir_deriv {d : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) (hu : ContDiff ℝ 2 u)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v) := by
  have hfd : fderiv ℝ (fun y ↦ fderiv ℝ u y v) =
      fun x ↦ (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    funext x
    have hcd := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt.comp x
      hcd.hasFDerivAt).fderiv
  rw [hfd]
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ((hf2.clm_apply continuous_const).clm_apply continuous_const)

/-- Integration by parts on the periodic square $\Omega = [-L, L]^2$: for $2L$-periodic
$u \in C^2(\mathbb{R}^2; \mathbb{R}^d)$ and $v \in C^1(\mathbb{R}^2; \mathbb{R}^d)$,
$$\int_\Omega \langle \nabla u, \nabla v \rangle_F\,dx =
  -\int_\Omega \langle \Delta u, v \rangle\,dx.$$ -/
theorem periodic_box_ibp_component {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hper_u : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      u (x + (2 * L) • EuclideanSpace.single b 1) = u x)
    (hper_v : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      v (x + (2 * L) • EuclideanSpace.single b 1) = v x) :
    ∫ x in ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)),
      (∑ a : Fin d, ∑ b : Fin 2,
        spatialGradMatrix u x a b * spatialGradMatrix v x a b) ∂MeasureTheory.volume =
    -∫ x in ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)),
      inner ℝ (spatialLaplacian u x) (v x) ∂MeasureTheory.volume := by
  let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
    (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun b ↦ EuclideanSpace.single b 1
  have hu_diff1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv_diff1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hfu_diff : Differentiable ℝ (fderiv ℝ u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
  have hdu_diff : ∀ b : Fin 2, Differentiable ℝ (fun x ↦ fderiv ℝ u x (e b)) := fun b ↦
    hfu_diff.clm_apply (differentiable_const (e b))
  have hdu_cont : ∀ b : Fin 2, Continuous (fun x ↦ fderiv ℝ u x (e b)) := fun b ↦
    (hdu_diff b).continuous
  have hlap_cont : Continuous (spatialLaplacian u) :=
    continuous_sum_univ _ fun b ↦ continuous_snd_dir_deriv u hu (EuclideanSpace.single b 1)
  have hfv_cont : Continuous (fun x ↦ fderiv ℝ v x) := hv.continuous_fderiv (by norm_num)
  have hdv_cont : ∀ b : Fin 2, Continuous (fun x ↦ fderiv ℝ v x (e b)) := fun b ↦
    hfv_cont.clm_apply continuous_const
  have hgrad_cont : Continuous (fun x ↦ ∑ a : Fin d, ∑ b : Fin 2,
      spatialGradMatrix u x a b * spatialGradMatrix v x a b) :=
    continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
      ((EuclideanSpace.proj a).continuous.comp (hdu_cont b)).mul
        ((EuclideanSpace.proj a).continuous.comp (hdv_cont b))
  have hlap_v_cont : Continuous (fun x ↦ inner ℝ (spatialLaplacian u x) (v x)) :=
    hlap_cont.inner hv_diff1.continuous
  have hgrad_int : MeasureTheory.IntegrableOn (fun x ↦ ∑ a : Fin d, ∑ b : Fin 2,
      spatialGradMatrix u x a b * spatialGradMatrix v x a b) Ω MeasureTheory.volume :=
    hgrad_cont.continuousOn.integrableOn_compact (box_isCompact L)
  have hlap_int : MeasureTheory.IntegrableOn
      (fun x ↦ inner ℝ (spatialLaplacian u x) (v x)) Ω MeasureTheory.volume :=
    hlap_v_cont.continuousOn.integrableOn_compact (box_isCompact L)
  rw [box_setIntegral_eq_iterated hL _ hgrad_int, box_setIntegral_eq_iterated hL _ hlap_int]
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun b x ↦ inner ℝ (fderiv ℝ u x (e b)) (v x)
  have hF_sum : ∀ b x, F b x = ∑ a : Fin d, (fderiv ℝ u x (e b) a) * (v x a) := by
    intro b x
    simp [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  let dF : Fin 2 → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun b x ↦
    ∑ a : Fin d,
      (v x a • ((EuclideanSpace.proj a).comp (fderiv ℝ (fun y ↦ fderiv ℝ u y (e b)) x)) +
        fderiv ℝ u x (e b) a • ((EuclideanSpace.proj a).comp (fderiv ℝ v x)))
  have hF_deriv : ∀ b : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (F b) (dF b x) x := by
    intro b x
    have hcongr : F b = fun y ↦ ∑ a : Fin d, (fderiv ℝ u y (e b) a) * (v y a) :=
      funext (hF_sum b)
    rw [hcongr]
    refine HasFDerivAt.fun_sum fun a _ ↦ ?_
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ u y (e b) a)
        ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ (fun y ↦ fderiv ℝ u y (e b)) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x (hdu_diff b x).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ v y a)
        ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ v x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x (hv_diff1 x).hasFDerivAt
    have hm := h1.mul h2
    rw [add_comm] at hm
    exact hm
  have hF_dir : ∀ b : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      dF b x (e b) =
        inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e b)) x (e b)) (v x) +
          ∑ a : Fin d, spatialGradMatrix u x a b * spatialGradMatrix v x a b := by
    intro b x
    simp only [dF, sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, EuclideanSpace.coe_proj, smul_eq_mul, Finset.sum_add_distrib]
    have hsum1 :
        ∑ a : Fin d, (v x).ofLp a * ((fderiv ℝ (fun y ↦ fderiv ℝ u y (e b)) x) (e b)).ofLp a =
          inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e b)) x (e b)) (v x) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial]
    have hsum2 :
        ∑ a : Fin d, (fderiv ℝ u x (e b)).ofLp a * ((fderiv ℝ v x) (e b)).ofLp a =
          ∑ a : Fin d, spatialGradMatrix u x a b * spatialGradMatrix v x a b := rfl
    rw [hsum1, hsum2]
  have hF_per : ∀ b k : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      F b (x + (2 * L) • e k) = F b x := by
    intro b k x
    have hdx : HasFDerivAt (fun y ↦ u (y + (2 * L) • e k))
        ((fderiv ℝ u (x + (2 * L) • e k)).comp (ContinuousLinearMap.id ℝ _)) x := by
      have htrans : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + (2 * L) • e k)
          (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).add_const ((2 * L) • e k)
      exact (hu_diff1 (x + (2 * L) • e k)).hasFDerivAt.comp x htrans
    have heq : (fun y ↦ u (y + (2 * L) • e k)) = u := funext fun y ↦ hper_u y k
    rw [heq] at hdx
    have hfd_eq : fderiv ℝ u (x + (2 * L) • e k) = fderiv ℝ u x := by
      simpa using hdx.fderiv.symm
    change inner ℝ (fderiv ℝ u (x + (2 * L) • e k) (e b)) (v (x + (2 * L) • e k)) =
      inner ℝ (fderiv ℝ u x (e b)) (v x)
    rw [hfd_eq, hper_v x k]
  let f0 : ℝ × ℝ → ℝ := fun p ↦ F 0 !₂[p.1, p.2]
  let g0 : ℝ × ℝ → ℝ := fun p ↦ F 1 !₂[p.1, p.2]
  let f0' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ (dF 0 !₂[p.1, p.2]).comp pairToEuclid2CLM
  let g0' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ (dF 1 !₂[p.1, p.2]).comp pairToEuclid2CLM
  have hF0_cont : Continuous f0 :=
    ((hdu_cont 0).inner hv_diff1.continuous).comp toLp_pair_continuous
  have hg0_cont : Continuous g0 :=
    ((hdu_cont 1).inner hv_diff1.continuous).comp toLp_pair_continuous
  have hf0_diff : ∀ p : ℝ × ℝ, HasFDerivAt f0 (f0' p) p := fun p ↦
    fderiv_pair_toLp (F 0) p (hF_deriv 0 !₂[p.1, p.2])
  have hg0_diff : ∀ p : ℝ × ℝ, HasFDerivAt g0 (g0' p) p := fun p ↦
    fderiv_pair_toLp (F 1) p (hF_deriv 1 !₂[p.1, p.2])
  have hf0_dir : ∀ p : ℝ × ℝ,
      f0' p (1, 0) + g0' p (0, 1) =
        inner ℝ (spatialLaplacian u !₂[p.1, p.2]) (v !₂[p.1, p.2]) +
          ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix u !₂[p.1, p.2] a b * spatialGradMatrix v !₂[p.1, p.2] a b := by
    intro p
    simp only [f0', g0', ContinuousLinearMap.comp_apply, pair_clm_unit_zero, pair_clm_unit_one]
    change dF 0 !₂[p.1, p.2] (e 0) + dF 1 !₂[p.1, p.2] (e 1) = _
    rw [hF_dir 0, hF_dir 1]
    simp only [spatialLaplacian, Fin.sum_univ_two, inner_add_left]
    rw [Finset.sum_add_distrib]
    change inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e 0)) !₂[p.1, p.2] (e 0))
          (v !₂[p.1, p.2]) +
        ∑ a : Fin d, spatialGradMatrix u !₂[p.1, p.2] a 0 * spatialGradMatrix v !₂[p.1, p.2] a 0 +
        (inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e 1)) !₂[p.1, p.2] (e 1))
          (v !₂[p.1, p.2]) +
        ∑ a : Fin d, spatialGradMatrix u !₂[p.1, p.2] a 1 * spatialGradMatrix v !₂[p.1, p.2] a 1) =
      inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e 0)) !₂[p.1, p.2] (e 0))
          (v !₂[p.1, p.2]) +
        inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (e 1)) !₂[p.1, p.2] (e 1))
          (v !₂[p.1, p.2]) +
        (∑ a : Fin d, spatialGradMatrix u !₂[p.1, p.2] a 0 * spatialGradMatrix v !₂[p.1, p.2] a 0 +
          ∑ a : Fin d, spatialGradMatrix u !₂[p.1, p.2] a 1 * spatialGradMatrix v !₂[p.1, p.2] a 1)
    ring
  have hdiv_cont : Continuous (fun p : ℝ × ℝ ↦ f0' p (1, 0) + g0' p (0, 1)) := by
    have hcongr : (fun p : ℝ × ℝ ↦ f0' p (1, 0) + g0' p (0, 1)) =
        fun p : ℝ × ℝ ↦ inner ℝ (spatialLaplacian u !₂[p.1, p.2]) (v !₂[p.1, p.2]) +
          ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix u !₂[p.1, p.2] a b * spatialGradMatrix v !₂[p.1, p.2] a b :=
      funext hf0_dir
    rw [hcongr]
    exact (hlap_v_cont.add hgrad_cont).comp toLp_pair_continuous
  have hdiv := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt f0 g0 f0' g0'
    (-L) (-L) L L hF0_cont.continuousOn hg0_cont.continuousOn
    (fun p _ ↦ hf0_diff p) (fun p _ ↦ hg0_diff p)
    (hdiv_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hbdy1 : ∀ x : ℝ, g0 (x, L) = g0 (x, -L) := by
    intro x
    have hstep : (!₂[x, -L] : EuclideanSpace ℝ (Fin 2)) + (2 * L) • e 1 = !₂[x, L] := by
      ext i
      fin_cases i <;> simp [e]; ring
    simpa [g0, hstep] using hF_per 1 1 !₂[x, -L]
  have hbdy2 : ∀ y : ℝ, f0 (L, y) = f0 (-L, y) := by
    intro y
    have hstep : (!₂[-L, y] : EuclideanSpace ℝ (Fin 2)) + (2 * L) • e 0 = !₂[L, y] := by
      ext i
      fin_cases i <;> simp [e]; ring
    simpa [f0, hstep] using hF_per 0 0 !₂[-L, y]
  have hzero :
      ∫ x₁ in (-L)..L, ∫ x₂ in (-L)..L, f0' (x₁, x₂) (1, 0) + g0' (x₁, x₂) (0, 1) = 0 := by
    rw [hdiv]
    simp_rw [hbdy1, hbdy2]
    ring
  have hadd :
      (∫ x₁ in (-L)..L, ∫ x₂ in (-L)..L, f0' (x₁, x₂) (1, 0) + g0' (x₁, x₂) (0, 1)) =
        (∫ x₁ in (-L)..L, ∫ x₂ in (-L)..L,
          inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂])) +
        ∫ x₁ in (-L)..L, ∫ x₂ in (-L)..L,
          ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b := by
    have hcontA : Continuous (fun p : ℝ × ℝ ↦
        inner ℝ (spatialLaplacian u !₂[p.1, p.2]) (v !₂[p.1, p.2])) :=
      hlap_v_cont.comp toLp_pair_continuous
    have hcontB : Continuous (fun p : ℝ × ℝ ↦
        ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix u !₂[p.1, p.2] a b * spatialGradMatrix v !₂[p.1, p.2] a b) :=
      hgrad_cont.comp toLp_pair_continuous
    have hsliceA : ∀ x₁ : ℝ, IntervalIntegrable
        (fun x₂ ↦ inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂]))
        MeasureTheory.volume (-L) L := fun x₁ ↦
      (hcontA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hsliceB : ∀ x₁ : ℝ, IntervalIntegrable
        (fun x₂ ↦ ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b)
        MeasureTheory.volume (-L) L := fun x₁ ↦
      (hcontB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hinter : (∫ x₁ in (-L)..L, ∫ x₂ in (-L)..L,
        (inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂]) +
          ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b)) =
        (∫ x₁ in (-L)..L,
          ((∫ x₂ in (-L)..L, inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂])) +
            ∫ x₂ in (-L)..L, ∑ a : Fin d, ∑ b : Fin 2,
              spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b)) := by
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_add (hsliceA x₁) (hsliceB x₁)
    have houtA : IntervalIntegrable
        (fun x₁ ↦ ∫ x₂ in (-L)..L, inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂]))
        MeasureTheory.volume (-L) L := by
      have hcA : Continuous (fun x₁ : ℝ ↦
          ∫ x₂ in (-L)..L, inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂])) := by
        rw [continuous_iff_continuousAt]
        intro x₁₀
        have hF_lim : ∀ᵐ x₂ ∂(MeasureTheory.volume.restrict (Set.uIoc (-L) L)),
            Filter.Tendsto
              (fun x₁ : ℝ ↦ inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂]))
              (nhds x₁₀)
              (nhds (inner ℝ (spatialLaplacian u !₂[x₁₀, x₂]) (v !₂[x₁₀, x₂]))) :=
          Filter.Eventually.of_forall fun x₂ ↦
            (hcontA.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
        have hF_m : ∀ᶠ x₁ in nhds x₁₀, MeasureTheory.AEStronglyMeasurable
            (fun x₂ ↦ inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂]))
            (MeasureTheory.volume.restrict (Set.uIoc (-L) L)) :=
          Filter.Eventually.of_forall fun x₁ ↦
            (hcontA.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        obtain ⟨C_A, hC_A⟩ := (isCompact_Icc (a := x₁₀ - 1) (b := x₁₀ + 1)).prod
          isCompact_uIcc |>.image hcontA.abs |>.bddAbove
        have h_bnd : ∀ᶠ x₁ in nhds x₁₀,
            ∀ᵐ x₂ ∂(MeasureTheory.volume.restrict (Set.uIoc (-L) L)),
              ‖inner ℝ (spatialLaplacian u !₂[x₁, x₂]) (v !₂[x₁, x₂])‖ ≤ max C_A 0 := by
          filter_upwards [Icc_mem_nhds (by linarith : x₁₀ - 1 < x₁₀)
            (by linarith : x₁₀ < x₁₀ + 1)] with x₁ hx₁
          refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun x₂ hx₂ ↦ ?_
          exact le_trans
            (hC_A ⟨(x₁, x₂), ⟨hx₁, Set.uIoc_subset_uIcc hx₂⟩, rfl⟩) (le_max_left _ _)
        have h_bi : MeasureTheory.Integrable (fun _ : ℝ ↦ max C_A 0)
            (MeasureTheory.volume.restrict (Set.uIoc (-L) L)) :=
          MeasureTheory.integrableOn_const
            ((MeasureTheory.measure_mono Set.uIoc_subset_uIcc).trans_lt
              isCompact_uIcc.measure_lt_top).ne (by finiteness)
        have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ ↦ max C_A 0) hF_m h_bnd h_bi hF_lim
        simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
        by_cases hle : -L ≤ L
        · simpa [ContinuousAt, hle] using hdom
        · simpa [ContinuousAt, hle] using hdom.neg
      exact hcA.intervalIntegrable (-L) L
    have houtB : IntervalIntegrable
        (fun x₁ ↦ ∫ x₂ in (-L)..L, ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b)
        MeasureTheory.volume (-L) L := by
      have hcB : Continuous (fun x₁ : ℝ ↦
          ∫ x₂ in (-L)..L, ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b) := by
        rw [continuous_iff_continuousAt]
        intro x₁₀
        have hF_lim : ∀ᵐ x₂ ∂(MeasureTheory.volume.restrict (Set.uIoc (-L) L)),
            Filter.Tendsto
              (fun x₁ : ℝ ↦ ∑ a : Fin d, ∑ b : Fin 2,
                spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b)
              (nhds x₁₀)
              (nhds (∑ a : Fin d, ∑ b : Fin 2,
                spatialGradMatrix u !₂[x₁₀, x₂] a b * spatialGradMatrix v !₂[x₁₀, x₂] a b)) :=
          Filter.Eventually.of_forall fun x₂ ↦
            (hcontB.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
        have hF_m : ∀ᶠ x₁ in nhds x₁₀, MeasureTheory.AEStronglyMeasurable
            (fun x₂ ↦ ∑ a : Fin d, ∑ b : Fin 2,
              spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b)
            (MeasureTheory.volume.restrict (Set.uIoc (-L) L)) :=
          Filter.Eventually.of_forall fun x₁ ↦
            (hcontB.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        obtain ⟨C_B, hC_B⟩ := (isCompact_Icc (a := x₁₀ - 1) (b := x₁₀ + 1)).prod
          isCompact_uIcc |>.image hcontB.abs |>.bddAbove
        have h_bnd : ∀ᶠ x₁ in nhds x₁₀,
            ∀ᵐ x₂ ∂(MeasureTheory.volume.restrict (Set.uIoc (-L) L)),
              ‖∑ a : Fin d, ∑ b : Fin 2,
                spatialGradMatrix u !₂[x₁, x₂] a b * spatialGradMatrix v !₂[x₁, x₂] a b‖ ≤
                max C_B 0 := by
          filter_upwards [Icc_mem_nhds (by linarith : x₁₀ - 1 < x₁₀)
            (by linarith : x₁₀ < x₁₀ + 1)] with x₁ hx₁
          refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun x₂ hx₂ ↦ ?_
          exact le_trans
            (hC_B ⟨(x₁, x₂), ⟨hx₁, Set.uIoc_subset_uIcc hx₂⟩, rfl⟩) (le_max_left _ _)
        have h_bi : MeasureTheory.Integrable (fun _ : ℝ ↦ max C_B 0)
            (MeasureTheory.volume.restrict (Set.uIoc (-L) L)) :=
          MeasureTheory.integrableOn_const
            ((MeasureTheory.measure_mono Set.uIoc_subset_uIcc).trans_lt
              isCompact_uIcc.measure_lt_top).ne (by finiteness)
        have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ ↦ max C_B 0) hF_m h_bnd h_bi hF_lim
        simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
        by_cases hle : -L ≤ L
        · simpa [ContinuousAt, hle] using hdom
        · simpa [ContinuousAt, hle] using hdom.neg
      exact hcB.intervalIntegrable (-L) L
    simp_rw [hf0_dir]
    rw [hinter, intervalIntegral.integral_add houtA houtB]
  linarith

/-! ### Torus Embedding and Periodic Fundamental Lemma of Calculus of Variations -/

private lemma continuous_torus_map (L : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (!₂[Real.cos (Real.pi * x 0 / L), Real.sin (Real.pi * x 0 / L),
          Real.cos (Real.pi * x 1 / L), Real.sin (Real.pi * x 1 / L)] :
        EuclideanSpace ℝ (Fin 4))) := by
  let e : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  have hpi : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (![Real.cos (Real.pi * x 0 / L), Real.sin (Real.pi * x 0 / L),
         Real.cos (Real.pi * x 1 / L), Real.sin (Real.pi * x 1 / L)] : Fin 4 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).div_const L)
    · exact Real.continuous_sin.comp
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).div_const L)
    · exact Real.continuous_cos.comp
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).div_const L)
    · exact Real.continuous_sin.comp
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).div_const L)
  exact e.continuous.comp hpi

private lemma contDiff_torus_map (L : ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (!₂[Real.cos (Real.pi * x 0 / L), Real.sin (Real.pi * x 0 / L),
          Real.cos (Real.pi * x 1 / L), Real.sin (Real.pi * x 1 / L)] :
        EuclideanSpace ℝ (Fin 4))) := by
  let e : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (![Real.cos (Real.pi * x 0 / L), Real.sin (Real.pi * x 0 / L),
         Real.cos (Real.pi * x 1 / L), Real.sin (Real.pi * x 1 / L)] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * x 0 / L) :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const L)
    have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * x 1 / L) :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const L)
    fin_cases i
    · exact Real.contDiff_cos.comp h0
    · exact Real.contDiff_sin.comp h0
    · exact Real.contDiff_cos.comp h1
    · exact Real.contDiff_sin.comp h1
  exact e.contDiff.comp hpi

private lemma torus_map_periodic {L : ℝ} (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) (b : Fin 2) :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun y ↦
      !₂[Real.cos (Real.pi * y 0 / L), Real.sin (Real.pi * y 0 / L),
         Real.cos (Real.pi * y 1 / L), Real.sin (Real.pi * y 1 / L)]
    T (x + (2 * L) • EuclideanSpace.single b 1) = T x := by
  intro T
  fin_cases b
  · have h0 :
        (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 = x 0 + 2 * L := by
      simp
    have h1 : (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1 = x 1 := by
      simp
    have ha :
        Real.pi * (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 / L =
          Real.pi * x 0 / L + 2 * Real.pi := by
      rw [h0]
      field_simp [hL]
    have hb :
        Real.pi * (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1 / L =
          Real.pi * x 1 / L := by
      rw [h1]
    ext i
    fin_cases i
    · change Real.cos
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 / L) =
        Real.cos (Real.pi * x 0 / L)
      rw [ha, Real.cos_add_two_pi]
    · change Real.sin
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 / L) =
        Real.sin (Real.pi * x 0 / L)
      rw [ha, Real.sin_add_two_pi]
    · change Real.cos
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1 / L) =
        Real.cos (Real.pi * x 1 / L)
      rw [hb]
    · change Real.sin
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1 / L) =
        Real.sin (Real.pi * x 1 / L)
      rw [hb]
  · have h0 : (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 = x 0 := by
      simp
    have h1 :
        (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 = x 1 + 2 * L := by
      simp
    have ha :
        Real.pi * (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 / L =
          Real.pi * x 0 / L := by
      rw [h0]
    have hb :
        Real.pi * (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 / L =
          Real.pi * x 1 / L + 2 * Real.pi := by
      rw [h1]
      field_simp [hL]
    ext i
    fin_cases i
    · change Real.cos
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 / L) =
        Real.cos (Real.pi * x 0 / L)
      rw [ha]
    · change Real.sin
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 / L) =
        Real.sin (Real.pi * x 0 / L)
      rw [ha]
    · change Real.cos
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 / L) =
        Real.cos (Real.pi * x 1 / L)
      rw [hb, Real.cos_add_two_pi]
    · change Real.sin
          (Real.pi * (x + (2 * L) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 / L) =
        Real.sin (Real.pi * x 1 / L)
      rw [hb, Real.sin_add_two_pi]

private lemma cos_sin_eq_of_mem_Ioo_Icc {a b : ℝ}
    (ha : a ∈ Set.Ioo (-Real.pi) Real.pi) (hb : b ∈ Set.Icc (-Real.pi) Real.pi)
    (hcos : Real.cos a = Real.cos b) (hsin : Real.sin a = Real.sin b) : a = b := by
  rw [Real.cos_eq_cos_iff] at hcos
  rcases hcos with ⟨k, hk | hk⟩
  · have hk0 : k = 0 := by
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, ha.2, hb.1, hk]
      have hk2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, ha.1, hb.2, hk]
      have hi1 : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using hk1)
      have hi2 : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hk2)
      omega
    subst hk0
    have hzero : (2 : ℝ) * (0 : ℤ) * Real.pi = 0 := by simp
    linarith
  · have hk0 : k = 0 := by
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, ha.1, hb.1, hk]
      have hk2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, ha.2, hb.2, hk]
      have hi1 : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using hk1)
      have hi2 : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hk2)
      omega
    subst hk0
    have hzero : (2 : ℝ) * (0 : ℤ) * Real.pi = 0 := by simp
    have hba : b = -a := by linarith
    rw [hba, Real.sin_neg] at hsin
    have hsin0 : Real.sin a = 0 := by linarith
    rw [Real.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨m, hm⟩
    have hm0 : m = 0 := by
      have hm1 : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos, ha.1, hm]
      have hm2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, ha.2, hm]
      have hi1 : (-1 : ℤ) < m := Int.cast_lt.mp (by simpa using hm1)
      have hi2 : m < (1 : ℤ) := Int.cast_lt.mp (by simpa using hm2)
      omega
    subst hm0
    have ha0 : a = 0 := by simpa using hm.symm
    linarith

private lemma torus_map_inj_on_interior_box {L : ℝ} (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hx₀ : x₀ ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L))
    (y : EuclideanSpace ℝ (Fin 2))
    (hy : y ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun z ↦
      !₂[Real.cos (Real.pi * z 0 / L), Real.sin (Real.pi * z 0 / L),
         Real.cos (Real.pi * z 1 / L), Real.sin (Real.pi * z 1 / L)]
    T y = T x₀ → y = x₀ := by
  intro T hT
  rcases hx₀ with ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
  rcases hy with ⟨⟨y1, y2⟩, ⟨hy1, hy2⟩, rfl⟩
  have hc0 : Real.cos (Real.pi * x1 / L) = Real.cos (Real.pi * y1 / L) := by
    simpa [T] using (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hT).symm
  have hs0 : Real.sin (Real.pi * x1 / L) = Real.sin (Real.pi * y1 / L) := by
    simpa [T] using (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hT).symm
  have hc1 : Real.cos (Real.pi * x2 / L) = Real.cos (Real.pi * y2 / L) := by
    simpa [T] using (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hT).symm
  have hs1 : Real.sin (Real.pi * x2 / L) = Real.sin (Real.pi * y2 / L) := by
    simpa [T] using (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hT).symm
  have hax1 : Real.pi * x1 / L ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.mem_Ioo]
    constructor
    · rw [lt_div_iff₀ hL]; nlinarith [Real.pi_pos, hx1.1]
    · rw [div_lt_iff₀ hL]; nlinarith [Real.pi_pos, hx1.2]
  have hay1 : Real.pi * y1 / L ∈ Set.Icc (-Real.pi) Real.pi := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hL]; nlinarith [Real.pi_pos, hy1.1]
    · rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos, hy1.2]
  have hax2 : Real.pi * x2 / L ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.mem_Ioo]
    constructor
    · rw [lt_div_iff₀ hL]; nlinarith [Real.pi_pos, hx2.1]
    · rw [div_lt_iff₀ hL]; nlinarith [Real.pi_pos, hx2.2]
  have hay2 : Real.pi * y2 / L ∈ Set.Icc (-Real.pi) Real.pi := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hL]; nlinarith [Real.pi_pos, hy2.1]
    · rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos, hy2.2]
  have eq1 := cos_sin_eq_of_mem_Ioo_Icc hax1 hay1 hc0 hs0
  have eq2 := cos_sin_eq_of_mem_Ioo_Icc hax2 hay2 hc1 hs1
  have hyx1 : y1 = x1 := by
    have hmul : Real.pi * x1 = Real.pi * y1 := by
      have := congrArg (· * L) eq1
      simpa [div_mul_cancel₀ _ hL.ne'] using this
    exact (mul_left_cancel₀ Real.pi_pos.ne' hmul).symm
  have hyx2 : y2 = x2 := by
    have hmul : Real.pi * x2 = Real.pi * y2 := by
      have := congrArg (· * L) eq2
      simpa [div_mul_cancel₀ _ hL.ne'] using this
    exact (mul_left_cancel₀ Real.pi_pos.ne' hmul).symm
  rw [hyx1, hyx2]

/-- Shift invariance of the first Fréchet derivative for $2L$-periodic $C^1$ maps. -/
theorem periodic_first_order_shift {d : ℕ} {L : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) (hu : ContDiff ℝ 1 u)
    (hper : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      u (x + (2 * L) • EuclideanSpace.single b 1) = u x)
    (x : EuclideanSpace ℝ (Fin 2)) (b : Fin 2) :
    fderiv ℝ u (x + (2 * L) • EuclideanSpace.single b 1) = fderiv ℝ u x := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have ht : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      z + (2 * L) • EuclideanSpace.single b 1) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const _
  have hc := (hu1 _).hasFDerivAt.comp x ht
  have hfun : (u ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
      z + (2 * L) • EuclideanSpace.single b 1) = u := funext fun z ↦ hper z b
  rw [hfun] at hc
  simpa using hc.fderiv.symm

/-- Shift invariance of the first derivative and `spatialLaplacian` for $2L$-periodic $C^2$ maps. -/
theorem periodic_second_order_shift {d : ℕ} {L : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      u (x + (2 * L) • EuclideanSpace.single b 1) = u x)
    (x : EuclideanSpace ℝ (Fin 2)) (b : Fin 2) :
    fderiv ℝ u (x + (2 * L) • EuclideanSpace.single b 1) = fderiv ℝ u x ∧
      spatialLaplacian u (x + (2 * L) • EuclideanSpace.single b 1) = spatialLaplacian u x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hd1 : ∀ y, fderiv ℝ u (y + (2 * L) • EuclideanSpace.single b 1) = fderiv ℝ u y :=
    fun y ↦ periodic_first_order_shift u hu1 hper y b
  refine ⟨hd1 x, ?_⟩
  have hfu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hd2 : fderiv ℝ (fderiv ℝ u) (x + (2 * L) • EuclideanSpace.single b 1) =
      fderiv ℝ (fderiv ℝ u) x := by
    have ht : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        z + (2 * L) • EuclideanSpace.single b 1) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).add_const _
    have hc := (hfu _).hasFDerivAt.comp x ht
    have hfun : ((fderiv ℝ u) ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
        z + (2 * L) • EuclideanSpace.single b 1) = fderiv ℝ u := funext hd1
    rw [hfun] at hc
    simpa using hc.fderiv.symm
  dsimp [spatialLaplacian]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpt : ∀ y, fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single k 1)) y =
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single k (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) y)) := fun y ↦ by
    have ha := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp y (hfu y).hasFDerivAt)
    exact ha.fderiv
  rw [hpt, hpt, hd2]

/-- Periodic du Bois-Reymond lemma: if $R : \mathbb{R}^2 \to \mathbb{R}^d$ is continuous,
$2L$-periodic ($L > 0$), and satisfies $\int_{[-L, L]^2} \langle R(x), \varphi(x) \rangle\,dx = 0$
for every $2L$-periodic $C^1$ test function $\varphi$, then $R(x) = 0$ everywhere. -/
theorem periodic_weak_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hR_cont : Continuous R)
    (hR_per : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      R (x + (2 * L) • EuclideanSpace.single b 1) = R x)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 φ →
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
        φ (x + (2 * L) • EuclideanSpace.single b 1) = φ x) →
      ∫ x in ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
          (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)),
        inner ℝ (R x) (φ x) ∂MeasureTheory.volume = 0) :
    ∀ x : EuclideanSpace ℝ (Fin 2), R x = 0 := by
  let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
    (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
  have hR_zero_box : ∀ x ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L), R x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < inner ℝ (R x) (R x) := real_inner_self_pos.mpr hne
    rcases hx with ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun z ↦
      !₂[Real.cos (Real.pi * z 0 / L), Real.sin (Real.pi * z 0 / L),
         Real.cos (Real.pi * z 1 / L), Real.sin (Real.pi * z 1 / L)]
    have hT_cont : Continuous T := continuous_torus_map L
    have hT_cd : ContDiff ℝ 1 T := contDiff_torus_map L
    have hT_per : ∀ z b, T (z + (2 * L) • EuclideanSpace.single b 1) = T z :=
      torus_map_periodic hL.ne'
    have hcont_inner : Continuous (fun y ↦ inner ℝ (R y) (R !₂[x1, x2])) :=
      hR_cont.inner continuous_const
    obtain ⟨δ', hδ'0, hδ'⟩ :=
      Metric.continuousAt_iff.mp (hcont_inner.continuousAt (x := !₂[x1, x2]))
        (inner ℝ (R !₂[x1, x2]) (R !₂[x1, x2]) / 2) (by linarith)
    let U := Ω \ Metric.ball !₂[x1, x2] δ'
    have hU_compact : IsCompact U := (box_isCompact L).diff Metric.isOpen_ball
    have hT_pos_on_U : ∀ y ∈ U, 0 < ‖T y - T !₂[x1, x2]‖ := by
      intro y hy
      refine norm_pos_iff.mpr fun heq ↦ hy.2 ?_
      have hy_eq : y = !₂[x1, x2] :=
        torus_map_inj_on_interior_box hL !₂[x1, x2] ⟨(x1, x2), ⟨hx1, hx2⟩, rfl⟩ y hy.1
          (sub_eq_zero.mp heq)
      rw [hy_eq]
      exact Metric.mem_ball_self hδ'0
    obtain ⟨r_T, hrT0, hrT_le⟩ : ∃ r_T > 0, ∀ y ∈ U, r_T ≤ ‖T y - T !₂[x1, x2]‖ := by
      by_cases hUne : U.Nonempty
      · obtain ⟨y₀, hy₀, hmin_U⟩ := hU_compact.exists_isMinOn hUne
          (hT_cont.sub continuous_const).norm.continuousOn
        refine ⟨‖T y₀ - T !₂[x1, x2]‖, hT_pos_on_U y₀ hy₀, fun y hy ↦ hmin_U hy⟩
      · exact ⟨1, one_pos, fun y hy ↦ absurd ⟨y, hy⟩ hUne⟩
    let χ : ContDiffBump (T !₂[x1, x2]) := ⟨r_T / 2, r_T, by linarith, by linarith⟩
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ χ (T y) • R !₂[x1, x2]
    have hφ_cd : ContDiff ℝ 1 φ := (χ.contDiff.comp hT_cd).smul contDiff_const
    have hφ_per : ∀ y b, φ (y + (2 * L) • EuclideanSpace.single b 1) = φ y := by
      intro y b
      simp [φ, hT_per y b]
    have hweak_φ := hweak φ hφ_cd hφ_per
    have hsupp_in_ball : ∀ y ∈ Ω, χ (T y) ≠ 0 → y ∈ Metric.ball !₂[x1, x2] δ' := by
      intro y hyΩ hnz
      by_contra hnot
      have hyU : y ∈ U := ⟨hyΩ, hnot⟩
      have hrle : χ.rOut ≤ dist (T y) (T !₂[x1, x2]) := by
        simpa [χ, dist_eq_norm] using hrT_le y hyU
      exact hnz (χ.zero_of_le_dist hrle)
    have hint_nonneg : ∀ y ∈ Ω, 0 ≤ inner ℝ (R y) (φ y) := by
      intro y hyΩ
      have hmul : inner ℝ (R y) (φ y) = χ (T y) * inner ℝ (R y) (R !₂[x1, x2]) := by
        simp [φ, inner_smul_right]
      rw [hmul]
      by_cases hnz : χ (T y) = 0
      · simp [hnz]
      · have hyB := hsupp_in_ball y hyΩ hnz
        have hdist := hδ' hyB
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist
        exact mul_nonneg χ.nonneg (by linarith)
    have hInt_cont : Continuous (fun y ↦ inner ℝ (R y) (φ y)) := hR_cont.inner hφ_cd.continuous
    let c := inner ℝ (R !₂[x1, x2]) (R !₂[x1, x2])
    have hc_at : inner ℝ (R !₂[x1, x2]) (φ !₂[x1, x2]) = c := by
      have hchi1 : χ (T !₂[x1, x2]) = 1 :=
        χ.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt χ.rIn_pos))
      simp [φ, hchi1, c]
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp
      (hInt_cont.continuousAt (x := !₂[x1, x2])) (c / 2) (by linarith)
    let η_box := min (min (L + x1) (L - x1)) (min (L + x2) (L - x2))
    have hη_box : 0 < η_box := by
      have hx1a : 0 < L + x1 := by linarith [hx1.1]
      have hx1b : 0 < L - x1 := by linarith [hx1.2]
      have hx2a : 0 < L + x2 := by linarith [hx2.1]
      have hx2b : 0 < L - x2 := by linarith [hx2.2]
      positivity
    let η := min η₁ η_box
    have hη : 0 < η := lt_min hη₁_pos hη_box
    have hB_sub_Ω : Metric.ball !₂[x1, x2] η ⊆ Ω := by
      intro y hy
      have hy1 : ‖y - !₂[x1, x2]‖ < η := hy
      have hcoord : ∀ i : Fin 2,
          |y i - (!₂[x1, x2] : EuclideanSpace ℝ (Fin 2)) i| ≤ ‖y - !₂[x1, x2]‖ :=
        fun i ↦ by simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (y - !₂[x1, x2]) i
      have h0 : |y 0 - x1| < η_box := (hcoord 0).trans_lt (hy1.trans_le (min_le_right _ _))
      have h1 : |y 1 - x2| < η_box := (hcoord 1).trans_lt (hy1.trans_le (min_le_right _ _))
      have hy0_mem : y 0 ∈ Set.Icc (-L) L := by
        rw [abs_lt] at h0
        have hmin1 : η_box ≤ L + x1 := (min_le_left _ _).trans (min_le_left _ _)
        have hmin2 : η_box ≤ L - x1 := (min_le_left _ _).trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hy1_mem : y 1 ∈ Set.Icc (-L) L := by
        rw [abs_lt] at h1
        have hmin1 : η_box ≤ L + x2 := (min_le_right _ _).trans (min_le_left _ _)
        have hmin2 : η_box ≤ L - x2 := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      refine ⟨(y 0, y 1), ⟨hy0_mem, hy1_mem⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    have hB_pos : ∀ y ∈ Metric.ball !₂[x1, x2] η, c / 2 ≤ inner ℝ (R y) (φ y) := by
      intro y hy
      have hy1 : dist y !₂[x1, x2] < η₁ := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
      have hdist := hη₁ hy1
      rw [hc_at, Real.dist_eq, abs_sub_lt_iff] at hdist
      linarith
    have hInt_Ω : MeasureTheory.IntegrableOn (fun y ↦ inner ℝ (R y) (φ y)) Ω
        MeasureTheory.volume :=
      hInt_cont.continuousOn.integrableOn_compact (box_isCompact L)
    have hEvSub : Metric.ball !₂[x1, x2] η ≤ᶠ[MeasureTheory.ae MeasureTheory.volume] Ω := by
      change ∀ᵐ y ∂MeasureTheory.volume, y ∈ Metric.ball !₂[x1, x2] η → y ∈ Ω
      exact Filter.Eventually.of_forall hB_sub_Ω
    have hmono :
        ∫ y in Metric.ball !₂[x1, x2] η, inner ℝ (R y) (φ y) ∂MeasureTheory.volume ≤
          ∫ y in Ω, inner ℝ (R y) (φ y) ∂MeasureTheory.volume :=
      MeasureTheory.setIntegral_mono_set hInt_Ω
        ((MeasureTheory.ae_restrict_mem (box_measurableSet L)).mono fun y hy ↦ hint_nonneg y hy)
        hEvSub
    have hlow : (c / 2) * (MeasureTheory.volume.real (Metric.ball !₂[x1, x2] η)) ≤
        ∫ y in Metric.ball !₂[x1, x2] η, inner ℝ (R y) (φ y) ∂MeasureTheory.volume := by
      have hInt_B : MeasureTheory.IntegrableOn (fun y ↦ inner ℝ (R y) (φ y))
          (Metric.ball !₂[x1, x2] η) MeasureTheory.volume := hInt_Ω.mono_set hB_sub_Ω
      have hInt_c : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c / 2)
          (Metric.ball !₂[x1, x2] η) MeasureTheory.volume :=
        MeasureTheory.integrableOn_const
          (lt_of_le_of_lt (MeasureTheory.measure_mono hB_sub_Ω)
            (box_isCompact L).measure_lt_top).ne (by finiteness)
      have hle := MeasureTheory.setIntegral_mono_on hInt_c hInt_B
        Metric.isOpen_ball.measurableSet (fun y hy ↦ hB_pos y hy)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    have hvol_pos : 0 < MeasureTheory.volume.real (Metric.ball !₂[x1, x2] η) := by
      have hm_pos : 0 < MeasureTheory.volume (Metric.ball !₂[x1, x2] η) :=
        Metric.measure_ball_pos MeasureTheory.volume !₂[x1, x2] hη
      have hm_ne_top : MeasureTheory.volume (Metric.ball !₂[x1, x2] η) ≠ ⊤ :=
        (lt_of_le_of_lt (MeasureTheory.measure_mono hB_sub_Ω)
          (box_isCompact L).measure_lt_top).ne
      exact ENNReal.toReal_pos hm_pos.ne' hm_ne_top
    have hpos_int : 0 < (c / 2) * (MeasureTheory.volume.real (Metric.ball !₂[x1, x2] η)) :=
      mul_pos (by linarith) hvol_pos
    linarith
  have hR_zero_closed : ∀ x ∈ Ω, R x = 0 := by
    intro x hx
    rcases hx with ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      !₂[(1 - 1 / ((n : ℝ) + 2)) * x1, (1 - 1 / ((n : ℝ) + 2)) * x2]
    have hs_in : ∀ n, s n ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) := by
      intro n
      have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hr0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos_den]
          linarith
        linarith
      have hr1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      refine ⟨((1 - 1 / ((n : ℝ) + 2)) * x1, (1 - 1 / ((n : ℝ) + 2)) * x2), ⟨?_, ?_⟩, rfl⟩
      · rw [Set.mem_Ioo]
        constructor <;> nlinarith [hx1.1, hx1.2, hL]
      · rw [Set.mem_Ioo]
        constructor <;> nlinarith [hx2.1, hx2.2, hL]
    have hs_lim : Filter.Tendsto s Filter.atTop (nhds !₂[x1, x2]) := by
      have hcoeff : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * x1) Filter.atTop
          (nhds x1) := by
        simpa using hcoeff.mul_const x1
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * x2) Filter.atTop
          (nhds x2) := by
        simpa using hcoeff.mul_const x2
      exact toLp_pair_continuous.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
    have hRs_lim : Filter.Tendsto (fun n ↦ R (s n)) Filter.atTop (nhds (R !₂[x1, x2])) :=
      hR_cont.continuousAt.tendsto.comp hs_lim
    have hRs_0 : ∀ n, R (s n) = 0 := fun n ↦ hR_zero_box (s n) (hs_in n)
    have h0_lim : Filter.Tendsto (fun n ↦ R (s n)) Filter.atTop (nhds 0) := by
      simp_rw [hRs_0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hRs_lim h0_lim
  have hR_shift : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ k₀ k₁ : ℤ,
      R (x + (k₀ : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1) +
        (k₁ : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1)) = R x := by
    have hshift0 : ∀ k₀ : ℤ, ∀ y : EuclideanSpace ℝ (Fin 2),
        R (y + (k₀ : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1)) = R y := by
      intro k₀ y
      induction k₀ using Int.induction_on generalizing y with
      | zero => simp
      | succ n ih =>
        have hstep : y + ((n + 1 : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1) =
            (y + (n : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1)) +
              (2 * L) • EuclideanSpace.single (0 : Fin 2) 1 := by
          push_cast
          module
        rw [hstep, hR_per _ 0]
        exact ih y
      | pred n ih =>
        have hstep : y + ((-n : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1) =
            (y + ((-n - 1 : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1)) +
              (2 * L) • EuclideanSpace.single (0 : Fin 2) 1 := by
          push_cast
          module
        have heq := hR_per
          (y + ((-n - 1 : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1)) 0
        rw [← hstep] at heq
        exact heq.symm.trans (ih y)
    have hshift1 : ∀ k₁ : ℤ, ∀ y : EuclideanSpace ℝ (Fin 2),
        R (y + (k₁ : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1)) = R y := by
      intro k₁ y
      induction k₁ using Int.induction_on generalizing y with
      | zero => simp
      | succ n ih =>
        have hstep : y + ((n + 1 : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1) =
            (y + (n : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1)) +
              (2 * L) • EuclideanSpace.single (1 : Fin 2) 1 := by
          push_cast
          module
        rw [hstep, hR_per _ 1]
        exact ih y
      | pred n ih =>
        have hstep : y + ((-n : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1) =
            (y + ((-n - 1 : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1)) +
              (2 * L) • EuclideanSpace.single (1 : Fin 2) 1 := by
          push_cast
          module
        have heq := hR_per
          (y + ((-n - 1 : ℤ) : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1)) 1
        rw [← hstep] at heq
        exact heq.symm.trans (ih y)
    intro x k₀ k₁
    rw [hshift1 k₁, hshift0 k₀]
  intro x
  let k₀ : ℤ := -⌊(x 0 + L) / (2 * L)⌋
  let k₁ : ℤ := -⌊(x 1 + L) / (2 * L)⌋
  let y := x + (k₀ : ℝ) • ((2 * L) • EuclideanSpace.single (0 : Fin 2) 1) +
    (k₁ : ℝ) • ((2 * L) • EuclideanSpace.single (1 : Fin 2) 1)
  have h2L : 0 < 2 * L := by linarith
  have hy0_mem : y 0 ∈ Set.Icc (-L) L := by
    have hy0 : y 0 = x 0 - (⌊(x 0 + L) / (2 * L)⌋ : ℝ) * (2 * L) := by
      simp [y, k₀, k₁]
      ring
    have hfl := Int.floor_le ((x 0 + L) / (2 * L))
    have hlt := Int.lt_floor_add_one ((x 0 + L) / (2 * L))
    have h1 : (⌊(x 0 + L) / (2 * L)⌋ : ℝ) * (2 * L) ≤ x 0 + L := by
      rwa [← le_div_iff₀ h2L]
    have h2 : x 0 + L < ((⌊(x 0 + L) / (2 * L)⌋ : ℝ) + 1) * (2 * L) := by
      rwa [← div_lt_iff₀ h2L]
    rw [hy0, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hy1_mem : y 1 ∈ Set.Icc (-L) L := by
    have hy1 : y 1 = x 1 - (⌊(x 1 + L) / (2 * L)⌋ : ℝ) * (2 * L) := by
      simp [y, k₀, k₁]
      ring
    have hfl := Int.floor_le ((x 1 + L) / (2 * L))
    have hlt := Int.lt_floor_add_one ((x 1 + L) / (2 * L))
    have h1 : (⌊(x 1 + L) / (2 * L)⌋ : ℝ) * (2 * L) ≤ x 1 + L := by
      rwa [← le_div_iff₀ h2L]
    have h2 : x 1 + L < ((⌊(x 1 + L) / (2 * L)⌋ : ℝ) + 1) * (2 * L) := by
      rwa [← div_lt_iff₀ h2L]
    rw [hy1, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hy_mem : y ∈ Ω := by
    refine ⟨(y 0, y 1), ⟨hy0_mem, hy1_mem⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  rw [← hR_shift x k₀ k₁]
  exact hR_zero_closed y hy_mem

end Papers.arxiv_2608_00293

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Bychkov, V. V. Ryzhikov, "Singular
   geometric averages for ergodic multiflows", arXiv:2605.12695,
   https://arxiv.org/abs/2605.12695v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2605_12695.ConvolutionPowers

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Singular Averages along Smooth Curves and the Moment Curve (Theorem 4)

Absolute continuity of $d$-fold convolution powers and universality for probability measures
supported on smooth curves $\Gamma \subset \mathbb{R}^d$ in general position, following I. V.
Bychkov and V. V. Ryzhikov, *Singular geometric averages for ergodic multiflows*,
`arXiv:2605.12695v1`:

1. **Multivariable $C^1$ pushforward absolute continuity**
   (`map_restrict_absolutelyContinuous_volume_of_ae_det_fderiv_ne_zero`): if $U \subseteq H$ is
   open and $f : H \to H$ is $C^1$ on $U$ with $\det(f'(x)) \ne 0$ for $\mathrm{volume}$-a.e.
   $x \in U$, then $((\mathrm{volume}|_U).\mathrm{map}\,f) \ll \mathrm{volume}$.
2. **Convolution powers of pushforwards** (`convolutionPower_map_eq_map_sum`): the $k$-fold
   convolution power $(\mu.\mathrm{map}\,\gamma)^{\ast k}$ equals the pushforward of the $k$-fold
   product measure $\mu^{\otimes k}$ under $(r_1, \dots, r_k) \mapsto \sum_{i=1}^k \gamma(r_i)$.
3. **Theorem 4** (`univ11111.tex`, lines 73 / 169): if $\gamma : I
   \to \mathbb{R}^d$ is a $C^1$ curve on an open set $I \subseteq \mathbb{R}$ whose tangent
   vectors $\gamma'(r_1), \dots, \gamma'(r_d)$ are linearly independent for almost every
   $(r_1, \dots, r_d) \in I^d$, and $\nu$ is a Borel probability measure on $\mathbb{R}^d$
   absolutely continuous with respect to $\gamma_\#(\mathrm{volume}|_I)$ (or arc-length measure
   $\gamma_\#(\|\gamma'\|\,\mathrm{d}r|_I)$), then $\nu^{\ast d} \ll \mathrm{volume}$ and $\nu$ is
   universal for ergodic multiflows.
4. **Concrete Example: The Moment Curve** (lines 76–79 / 172–176): for
   $\gamma(r) = (r, r^2, \dots, r^d)$ on $(0, 1)$, Vandermonde non-singularity implies linear
   independence of $\gamma'(r_1), \dots, \gamma'(r_d)$ whenever $r_1, \dots, r_d$ are pairwise
   distinct, yielding $\nu^{\ast d} \ll \mathrm{volume}$ and universality of $\nu$; we also record
   a concrete counterexample (`momentCurve_printed_vector_not_collinear`) for the printed
   $(d - 1) r^{d - 1}$ last-coordinate coefficient in `univ11111.tex:78`.
-/

public section

namespace Papers.arxiv_2605_12695

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

universe u

/-! ### 1. Multivariable $C^1$ Pushforward Absolute Continuity -/

section PushforwardAC

private lemma continuous_clm_det {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] :
    Continuous (fun A : H →L[ℝ] H ↦ A.det) := by
  let b := Module.Free.chooseBasis ℝ H
  have h_eq : (fun A : H →L[ℝ] H ↦ A.det) =
      fun A : H →L[ℝ] H ↦ (Matrix.of fun i j ↦ b.repr (A (b j)) i).det := by
    ext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [h_eq]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hcoord : Continuous (b.coord i : H →ₗ[ℝ] ℝ) :=
    LinearMap.continuous_of_finiteDimensional _
  exact hcoord.comp ((ContinuousLinearMap.apply ℝ H (b j)).continuous)

private lemma clm_det_ne_zero_of_injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {L : H →L[ℝ] H}
    (hinj : Injective L) : L.det ≠ 0 := by
  have hbij : Bijective (L : H →ₗ[ℝ] H) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective (L : H →ₗ[ℝ] H) hbij
  rw [ContinuousLinearMap.det, show (L : H →ₗ[ℝ] H) = (e : H →ₗ[ℝ] H) from rfl,
    ← LinearEquiv.coe_det]
  exact e.det.ne_zero

/-- If $U \subseteq H$ is an open subset of a finite-dimensional real inner product space,
$f : H \to H$ is $C^1$ on $U$ with Fréchet derivative $f'$, and $\det(f'(x)) \ne 0$ for
$\mathrm{volume}$-a.e. $x \in U$, then the pushforward $((\mathrm{volume}|_U).\mathrm{map}\,f)$
is absolutely continuous with respect to $\mathrm{volume}$. -/
theorem map_restrict_absolutelyContinuous_volume_of_ae_det_fderiv_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {U : Set H} (hU : IsOpen U) {f : H → H} {f' : H → H →L[ℝ] H}
    (hf : ContDiffOn ℝ 1 f U) (hf' : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hdet : ∀ᵐ x ∂(volume.restrict U), (f' x).det ≠ 0) :
    ((volume.restrict U).map f) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA_meas hA_vol ↦ ?_
  have hf_meas : AEMeasurable f (volume.restrict U) :=
    hf.continuousOn.aemeasurable hU.measurableSet
  rw [Measure.map_apply_of_aemeasurable hf_meas hA_meas,
    Measure.restrict_apply₀ (hf_meas.nullMeasurableSet_preimage hA_meas)]
  let S : Set H := {x ∈ U | (f' x).det ≠ 0}
  have hUS_null : volume (U \ S) = 0 := by
    have hae := (ae_restrict_iff' hU.measurableSet).mp hdet
    have hsub : U \ S ⊆ {x | ¬ (x ∈ U → (f' x).det ≠ 0)} := fun x hx h ↦ hx.2 ⟨hx.1, h hx.1⟩
    exact measure_mono_null hsub (ae_iff.mp hae)
  have hf'_cont : ContinuousOn f' U := by
    refine (hf.continuousOn_fderiv_of_isOpen hU le_rfl).congr fun x hx ↦ ?_
    exact (hf' x hx).fderiv.symm
  obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis H
  let ℬ' : Set (Set H) := {W ∈ ℬ | W ⊆ U ∧ InjOn f W}
  have hℬ'_cnt : ℬ'.Countable := hℬ_cnt.mono fun _ hW ↦ hW.1
  have hS_cover : S ⊆ ⋃ W ∈ ℬ', W := by
    intro x hx
    have hstrict : HasStrictFDerivAt f (f' x) x :=
      (hf.contDiffAt (hU.mem_nhds hx.1)).hasStrictFDerivAt (hf' x hx.1) one_ne_zero
    let e : H ≃L[ℝ] H := (f' x).toContinuousLinearEquivOfDetNeZero hx.2
    have hstrict_e : HasStrictFDerivAt f (e : H →L[ℝ] H) x := by
      have hcoe : (e : H →L[ℝ] H) = f' x :=
        ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (f' x) hx.2
      exact hcoe.symm ▸ hstrict
    let φ := hstrict_e.toOpenPartialHomeomorph f
    let V : Set H := U ∩ φ.source
    have hV_open : IsOpen V := hU.inter φ.open_source
    have hxV : x ∈ V := ⟨hx.1, hstrict_e.mem_toOpenPartialHomeomorph_source⟩
    obtain ⟨W, hWℬ, hxW, hWV⟩ := hℬ_basis.exists_subset_of_mem_open hxV hV_open
    exact mem_biUnion
      ⟨hWℬ, hWV.trans inter_subset_left, φ.injOn.mono (hWV.trans inter_subset_right)⟩ hxW
  have h_piece : ∀ W ∈ ℬ', volume (S ∩ (W ∩ f ⁻¹' A)) = 0 := by
    intro W hW
    have hW_open : IsOpen W := hℬ_basis.isOpen hW.1
    have hpre_U_null : NullMeasurableSet (f ⁻¹' A ∩ U) volume :=
      (nullMeasurableSet_restrict hU.nullMeasurableSet).mp
        (hf_meas.nullMeasurableSet_preimage hA_meas)
    have hW_eq : f ⁻¹' A ∩ U ∩ W = W ∩ f ⁻¹' A := by
      ext y
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h3, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2, hW.2.1 h1⟩, h1⟩⟩
    have hW_null : NullMeasurableSet (W ∩ f ⁻¹' A) volume :=
      hW_eq ▸ hpre_U_null.inter hW_open.nullMeasurableSet
    have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar (μ := volume)
      hW_open.nullMeasurableSet (fun y hy ↦ (hf' y (hW.2.1 hy)).hasFDerivWithinAt) hW.2.2
    have hWf_meas : AEMeasurable f ((volume.restrict W).withDensity
        fun y ↦ ENNReal.ofReal |(f' y).det|) :=
      (hf_meas.mono_ac (Measure.restrict_mono hW.2.1 le_rfl).absolutelyContinuous).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have h_int_zero : ∫⁻ y in W ∩ f ⁻¹' A, ENNReal.ofReal |(f' y).det| ∂volume = 0 := by
      have h_eval := congrArg (fun ν : Measure H ↦ ν A) hjac
      have hpre_null : NullMeasurableSet (f ⁻¹' A) (volume.restrict W) :=
        (hf_meas.nullMeasurableSet_preimage hA_meas).mono_ac
          (Measure.restrict_mono hW.2.1 le_rfl).absolutelyContinuous
      rw [Measure.map_apply_of_aemeasurable hWf_meas hA_meas,
        withDensity_apply₀ _ hpre_null, Measure.restrict_restrict₀ hpre_null,
        Measure.restrict_apply hA_meas, inter_comm (f ⁻¹' A) W] at h_eval
      exact h_eval.trans (measure_mono_null inter_subset_left hA_vol)
    have hdet_cont_W : ContinuousOn (fun y ↦ ENNReal.ofReal |(f' y).det|) (W ∩ f ⁻¹' A) :=
      ((ENNReal.continuous_ofReal.comp continuous_abs).comp_continuousOn
        (continuous_clm_det.comp_continuousOn (hf'_cont.mono hW.2.1))).mono inter_subset_left
    have hae_zero : ∀ᵐ y ∂(volume.restrict (W ∩ f ⁻¹' A)), ENNReal.ofReal |(f' y).det| = 0 :=
      (lintegral_eq_zero_iff' (hdet_cont_W.aemeasurable₀ hW_null)).mp h_int_zero
    have hsub_rest : S ∩ (W ∩ f ⁻¹' A) ⊆ {y | ¬ ENNReal.ofReal |(f' y).det| = 0} := by
      intro y hy h0
      have hle : |(f' y).det| ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
      exact hy.1.2 (abs_nonpos_iff.mp hle)
    have hrest_null : (volume.restrict (W ∩ f ⁻¹' A)) (S ∩ (W ∩ f ⁻¹' A)) = 0 :=
      measure_mono_null (μ := volume.restrict (W ∩ f ⁻¹' A)) hsub_rest (ae_iff.mp hae_zero)
    rw [Measure.restrict_apply₀' hW_null] at hrest_null
    have hinter_self : (S ∩ (W ∩ f ⁻¹' A)) ∩ (W ∩ f ⁻¹' A) = S ∩ (W ∩ f ⁻¹' A) :=
      inter_eq_left.mpr inter_subset_right
    rwa [hinter_self] at hrest_null
  have hS_null : volume (S ∩ f ⁻¹' A) = 0 := by
    have hsub : S ∩ f ⁻¹' A ⊆ ⋃ W ∈ ℬ', (S ∩ (W ∩ f ⁻¹' A)) := by
      intro x hx
      obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (hS_cover hx.1)
      exact mem_biUnion hW ⟨hx.1, hxW, hx.2⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hℬ'_cnt).mpr h_piece)
  have hunion_sub : f ⁻¹' A ∩ U ⊆ (U \ S) ∪ (S ∩ f ⁻¹' A) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨hxS, hx.1⟩
    · exact Or.inl ⟨hx.2, hxS⟩
  exact measure_mono_null hunion_sub (measure_union_null hUS_null hS_null)

end PushforwardAC

/-! ### 2. Convolution Powers of Pushforward Measures -/

section ConvolutionPowerPushforward

/-- Convolution powers preserve absolute continuity with respect to an s-finite measure. -/
theorem convolutionPower_mono_ac {M : Type*} [MeasurableSpace M] [AddMonoid M] [MeasurableAdd₂ M]
    {μ ν : Measure M} [SFinite ν] (h : μ ≪ ν) (k : ℕ) :
    μ.convolutionPower k ≪ ν.convolutionPower k := by
  induction k with
  | zero => rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero]
  | succ k ih =>
      rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, Measure.conv, Measure.conv]
      exact (ih.prod h).map measurable_add

/-- The $k$-fold convolution power of a pushforward measure $\mu.\mathrm{map}\,\gamma$ on an
additive measurable commutative monoid equals the pushforward of the $k$-fold product measure
$\prod_{i : \mathrm{Fin}\,k} \mu$ under the sum map
$r \mapsto \sum_{i : \mathrm{Fin}\,k} \gamma(r_i)$. -/
theorem convolutionPower_map_eq_map_sum
    {α M : Type*} [MeasurableSpace α] [MeasurableSpace M] [AddCommMonoid M] [MeasurableAdd₂ M]
    (μ : Measure α) [SigmaFinite μ] {γ : α → M} (hγ : Measurable γ) (k : ℕ) :
    (μ.map γ).convolutionPower k =
      (Measure.pi fun _ : Fin k ↦ μ).map (fun r : Fin k → α ↦ ∑ i : Fin k, γ (r i)) := by
  induction k with
  | zero =>
      rw [Measure.convolutionPower_zero, Measure.pi_of_empty]
      simp [Measure.map_dirac' (measurable_const : Measurable fun _ : Fin 0 → α ↦ (0 : M))]
  | succ k ih =>
      let S : (Fin k → α) → M := fun r ↦ ∑ i : Fin k, γ (r i)
      have hS_meas : Measurable S :=
        Finset.measurable_sum Finset.univ fun i _ ↦ hγ.comp (measurable_pi_apply i)
      rw [Measure.convolutionPower_succ, ih, Measure.conv]
      change Measure.map (fun p : M × M ↦ p.1 + p.2)
          (((Measure.pi fun _ : Fin k ↦ μ).map S).prod (μ.map γ)) =
        (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (fun r : Fin (k + 1) → α ↦ ∑ i, γ (r i))
      have hprod : (((Measure.pi fun _ : Fin k ↦ μ).map S).prod (μ.map γ)) =
          ((Measure.pi fun _ : Fin k ↦ μ).prod μ).map (Prod.map S γ) :=
        Measure.map_prod_map (Measure.pi fun _ : Fin k ↦ μ) μ hS_meas hγ
      rw [hprod, Measure.map_map measurable_add (hS_meas.prodMap hγ)]
      let e : (Fin k → α) × α ≃ᵐ (Fin (k + 1) → α) :=
        (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin k) ↦ α)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ α) finSuccEquivLast.symm)
      have hmp1 : MeasurePreserving
          (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin k) ↦ α)).symm
          ((Measure.pi fun _ : Fin k ↦ μ).prod μ)
          (Measure.pi fun _ : Option (Fin k) ↦ μ) :=
        ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
          Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin k) ↦ μ)⟩
      have hmp2 : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ α) finSuccEquivLast.symm)
          (Measure.pi fun _ : Option (Fin k) ↦ μ)
          (Measure.pi fun _ : Fin (k + 1) ↦ μ) :=
        ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
          Measure.pi_map_piCongrLeft finSuccEquivLast.symm (fun _ : Fin (k + 1) ↦ μ)⟩
      have he_pi : ((Measure.pi fun _ : Fin k ↦ μ).prod μ).map e =
          Measure.pi fun _ : Fin (k + 1) ↦ μ :=
        (hmp1.trans hmp2).map_eq
      have hsum_meas : Measurable (fun r : Fin (k + 1) → α ↦ ∑ i : Fin (k + 1), γ (r i)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ hγ.comp (measurable_pi_apply i)
      rw [← he_pi, Measure.map_map hsum_meas e.measurable]
      congr 1; ext ⟨r, x⟩
      let g := (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin k) ↦ α)).symm (r, x)
      have hopt : (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin k) ↦ α)) g = (r, x) :=
        MeasurableEquiv.apply_symm_apply _ _
      have hopt1 : (fun i : Fin k ↦ g (some i)) = r := (Prod.mk.inj hopt).1
      have hopt2 : g none = x := (Prod.mk.inj hopt).2
      simp only [Function.comp_apply, Prod.map_apply, S]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : e (r, x) i.castSucc = g (some i) := by
          simpa [e, g, MeasurableEquiv.coe_piCongrLeft, finSuccEquivLast_symm_some] using
            Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) ↦ α) finSuccEquivLast.symm g (some i)
        rw [hi, ← hopt1]
      · have hlast : e (r, x) (Fin.last k) = g none := by
          simpa [e, g, MeasurableEquiv.coe_piCongrLeft, finSuccEquivLast_symm_none] using
            Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) ↦ α) finSuccEquivLast.symm g none
        rw [hlast, hopt2]

end ConvolutionPowerPushforward

/-! ### 3. Theorem 4: General-Position Smooth Curves in $\mathbb{R}^d$ -/

section Theorem4

private noncomputable def curveSumMap {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, γ (x i)

private noncomputable def curveSumDeriv {d : ℕ} (γ' : ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (γ' (x i))

private lemma curveSumDeriv_apply {d : ℕ} (γ' : ℝ → EuclideanSpace ℝ (Fin d))
    (x v : EuclideanSpace ℝ (Fin d)) :
    curveSumDeriv γ' x v = ∑ i : Fin d, v i • γ' (x i) := by
  simp [curveSumDeriv]

private lemma contDiffOn_curveSumMap {d : ℕ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiffOn ℝ 1 γ I) :
    ContDiffOn ℝ 1 (curveSumMap γ) {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ I} := by
  refine ContDiffOn.sum fun i _ ↦ ?_
  change ContDiffOn ℝ 1 (γ ∘ (EuclideanSpace.proj (𝕜 := ℝ) i)) _
  exact hγ.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn (fun x hx ↦ hx i)

private lemma hasFDerivAt_curveSumMap {d : ℕ} {I : Set ℝ}
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin d)} (hγ' : ∀ r ∈ I, HasDerivAt γ (γ' r) r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, x i ∈ I) :
    HasFDerivAt (curveSumMap γ) (curveSumDeriv γ' x) x := by
  have hterm : ∀ i : Fin d, HasFDerivAt (γ ∘ (EuclideanSpace.proj (𝕜 := ℝ) i))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (γ' (x i))) x := by
    intro i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
    have hγ_fderiv : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (γ' (x i)))
        ((EuclideanSpace.proj (𝕜 := ℝ) i) x) := by
      simpa using (hγ' (x i) (hx i)).hasFDerivAt
    have hcomp := hγ_fderiv.comp x hproj
    convert hcomp using 1
    ext v
    simp
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  convert hsum
  · ext y
    simp [curveSumMap]
  · rfl

private lemma curveSumDeriv_det_ne_zero_of_linearIndependent {d : ℕ}
    {γ' : ℝ → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun i : Fin d ↦ γ' (x i))) :
    (curveSumDeriv γ' x).det ≠ 0 := by
  refine clm_det_ne_zero_of_injective ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [curveSumDeriv_apply] at hv
  rw [Fintype.linearIndependent_iff] at hli
  ext i
  exact hli v hv i

/-- **Theorem 4** (`arXiv:2605.12695v1`, lines 73 / 169, absolute continuity of $\nu^{\ast d}$):
if $\gamma : I \to \mathbb{R}^d$ is a $C^1$ curve on an open set $I \subseteq \mathbb{R}$ in
general position—meaning that for $\mathrm{volume}^{\otimes d}$-almost every
$(r_1, \dots, r_d) \in I^d$, the tangent vectors $\gamma'(r_1), \dots, \gamma'(r_d)$ are
linearly independent—and $\nu$ is a Borel measure on $\mathbb{R}^d$ absolutely continuous with
respect to the pushforward of $\mathrm{volume}|_I$ under $\gamma$, then the $d$-fold convolution
power $\nu^{\ast d}$ is absolutely continuous with respect to Lebesgue measure on $\mathbb{R}^d$. -/
theorem convolutionPower_absolutelyContinuous_of_curve_generalPosition {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiffOn ℝ 1 γ I)
    {γ' : ℝ → EuclideanSpace ℝ (Fin d)} (hγ' : ∀ r ∈ I, HasDerivAt γ (γ' r) r)
    (hgp : ∀ᵐ r ∂(Measure.pi fun _ : Fin d ↦ volume.restrict I),
      LinearIndependent ℝ (fun i : Fin d ↦ γ' (r i)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : ν ≪ (volume.restrict I).map γ) :
    ν.convolutionPower d ≪ volume := by
  have hγ_meas : AEMeasurable γ (volume.restrict I) :=
    hγ.continuousOn.aemeasurable hI.measurableSet
  obtain ⟨γ₀, hγ₀_meas, hγ₀_ae⟩ := hγ_meas
  have hmap_eq : (volume.restrict I).map γ = (volume.restrict I).map γ₀ :=
    Measure.map_congr hγ₀_ae
  have hpow_ac : ν.convolutionPower d ≪ ((volume.restrict I).map γ₀).convolutionPower d :=
    convolutionPower_mono_ac (hmap_eq ▸ hν) d
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ I}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' I := by
      ext x; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦
      hI.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he_mp : MeasurePreserving e
      (Measure.pi fun _ : Fin d ↦ volume.restrict I) (volume.restrict U) := by
    have hpi : (Measure.pi fun _ : Fin d ↦ (volume.restrict I : Measure ℝ)) =
        (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi fun _ : Fin d ↦ I) := by
      rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    have hpre : e ⁻¹' U = Set.univ.pi fun _ : Fin d ↦ I := by
      ext r; simp [U, e]
    refine ⟨e.measurable, ?_⟩
    rw [hpi, ← hpre, ← e.measurableEmbedding.restrict_map,
      MeasurableEquiv.coe_toLp, (PiLp.volume_preserving_toLp (Fin d)).map_eq]
  have hae_U : ∀ᵐ x ∂(volume.restrict U), (curveSumDeriv γ' x).det ≠ 0 := by
    obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hgp)
    rw [ae_iff]
    refine measure_mono_null (μ := volume.restrict U) (t := e.symm ⁻¹' Z) (fun x hx ↦ ?_) ?_
    · simp only [mem_ofPred_eq, Classical.not_not] at hx
      exact hZ_sub fun hli ↦
        curveSumDeriv_det_ne_zero_of_linearIndependent (by simpa [e] using hli) hx
    · rw [← he_mp.map_eq, Measure.map_apply e.measurable (hZ_meas.preimage e.symm.measurable)]
      have hpreZ : e ⁻¹' (e.symm ⁻¹' Z) = Z := by ext r; simp
      rw [hpreZ]
      exact hZ_null
  have hsum_meas : AEMeasurable (curveSumMap γ) (volume.restrict U) :=
    (contDiffOn_curveSumMap hγ).continuousOn.aemeasurable hU_open.measurableSet
  have hpush_eq : ((volume.restrict I).map γ₀).convolutionPower d =
      (volume.restrict U).map (curveSumMap γ) := by
    rw [convolutionPower_map_eq_map_sum _ hγ₀_meas d]
    have hae_sum : (fun r : Fin d → ℝ ↦ ∑ i : Fin d, γ₀ (r i)) =ᵐ[
        Measure.pi fun _ : Fin d ↦ volume.restrict I]
        (fun r : Fin d → ℝ ↦ ∑ i : Fin d, γ (r i)) := by
      have hae_pi := Measure.ae_eq_pi (fun _ : Fin d ↦ hγ₀_ae.symm)
      exact hae_pi.mono fun r hr ↦ Finset.sum_congr rfl fun i _ ↦ congrFun hr i
    rw [Measure.map_congr hae_sum, ← he_mp.map_eq,
      AEMeasurable.map_map_of_aemeasurable
        (he_mp.map_eq.symm ▸ hsum_meas) e.measurable.aemeasurable]
    rfl
  have htarget_ac : ((volume.restrict U).map (curveSumMap γ)) ≪ volume :=
    map_restrict_absolutelyContinuous_volume_of_ae_det_fderiv_ne_zero hU_open
      (contDiffOn_curveSumMap hγ) (fun x hx ↦ hasFDerivAt_curveSumMap hγ' hx) hae_U
  exact hpow_ac.trans (hpush_eq ▸ htarget_ac)

/-- **Theorem 4** (`arXiv:2605.12695v1`, lines 73 / 169, universality): a Borel probability
measure $\nu$ on $\mathbb{R}^d$ absolutely continuous with respect to the pushforward of
$\mathrm{volume}|_I$ under a $C^1$ curve $\gamma : I \to \mathbb{R}^d$ in general position is
universal for ergodic measure-preserving multiflows. -/
theorem isUniversalMeasure_of_curve_generalPosition {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiffOn ℝ 1 γ I)
    {γ' : ℝ → EuclideanSpace ℝ (Fin d)} (hγ' : ∀ r ∈ I, HasDerivAt γ (γ' r) r)
    (hgp : ∀ᵐ r ∂(Measure.pi fun _ : Fin d ↦ volume.restrict I),
      LinearIndependent ℝ (fun i : Fin d ↦ γ' (r i)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν : ν ≪ (volume.restrict I).map γ) :
    IsUniversalMeasure.{u} ν :=
  isUniversalMeasure_of_convolutionPower ν (n := d)
    (isUniversalMeasure_of_absolutelyContinuous (ν.convolutionPower d)
      (convolutionPower_absolutelyContinuous_of_curve_generalPosition hI hγ hγ' hgp ν hν))

/-- **Theorem 4** (`arXiv:2605.12695v1`, lines 73 / 169, arc-length formulation): a Borel
probability measure $\nu$ on $\mathbb{R}^d$ absolutely continuous with respect to the
arc-length measure $\gamma_\#(\|\gamma'(r)\|\,\mathrm{d}r|_I)$ along a $C^1$ curve
$\gamma : I \to \mathbb{R}^d$ in general position is universal for ergodic multiflows. -/
theorem isUniversalMeasure_of_curve_arcLength_generalPosition {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiffOn ℝ 1 γ I)
    {γ' : ℝ → EuclideanSpace ℝ (Fin d)} (hγ' : ∀ r ∈ I, HasDerivAt γ (γ' r) r)
    (hgp : ∀ᵐ r ∂(Measure.pi fun _ : Fin d ↦ volume.restrict I),
      LinearIndependent ℝ (fun i : Fin d ↦ γ' (r i)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν : ν ≪ ((volume.restrict I).withDensity (fun r ↦ ENNReal.ofReal ‖γ' r‖)).map γ) :
    IsUniversalMeasure.{u} ν := by
  have hγ_meas : AEMeasurable γ (volume.restrict I) :=
    hγ.continuousOn.aemeasurable hI.measurableSet
  have hwd_ac : ((volume.restrict I).withDensity (fun r ↦ ENNReal.ofReal ‖γ' r‖)).map γ ≪
      (volume.restrict I).map γ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [Measure.map_apply_of_aemeasurable
      (hγ_meas.mono_ac (withDensity_absolutelyContinuous _ _)) hs]
    rw [Measure.map_apply_of_aemeasurable hγ_meas hs] at h0
    exact withDensity_absolutelyContinuous _ _ h0
  exact isUniversalMeasure_of_curve_generalPosition hI hγ hγ' hgp ν (hν.trans hwd_ac)

end Theorem4

/-! ### 4. Concrete Example: The Moment Curve -/

section MomentCurve

/-- The standard moment curve $\gamma(r) = (r, r^2, \dots, r^d) \in \mathbb{R}^d$. -/
@[expose] noncomputable def momentCurve (d : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ r ^ (i.1 + 1))

/-- The tangent vector $\gamma'(r) = (1, 2r, \dots, d r^{d-1}) \in \mathbb{R}^d$ of the
moment curve. -/
@[expose] noncomputable def momentCurveDeriv (d : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ((i.1 + 1 : ℕ) : ℝ) * r ^ i.1)

@[simp]
theorem momentCurve_apply (d : ℕ) (r : ℝ) (i : Fin d) :
    momentCurve d r i = r ^ (i.1 + 1) := rfl

@[simp]
theorem momentCurveDeriv_apply (d : ℕ) (r : ℝ) (i : Fin d) :
    momentCurveDeriv d r i = ((i.1 + 1 : ℕ) : ℝ) * r ^ i.1 := rfl

/-- The moment curve $\gamma(r) = (r, r^2, \dots, r^d)$ has derivative
$\gamma'(r) = (1, 2r, \dots, d r^{d-1})$ at every $r \in \mathbb{R}$. -/
theorem hasDerivAt_momentCurve (d : ℕ) (r : ℝ) :
    HasDerivAt (momentCurve d) (momentCurveDeriv d r) r := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have hpi : HasDerivAt (fun t : ℝ ↦ fun i : Fin d ↦ t ^ (i.1 + 1))
      (fun i : Fin d ↦ ((i.1 + 1 : ℕ) : ℝ) * r ^ i.1) r := by
    have hfd := hasFDerivAt_pi.2 fun i : Fin d ↦ by
      simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (i.1 + 1) r).hasFDerivAt
    convert hfd.hasDerivAt using 1
    ext i
    simp
  have hcomp : HasDerivAt (e ∘ fun t : ℝ ↦ fun i : Fin d ↦ t ^ (i.1 + 1))
      (e (fun i : Fin d ↦ ((i.1 + 1 : ℕ) : ℝ) * r ^ i.1)) r := by
    simpa using e.hasFDerivAt.comp_hasDerivAt r hpi
  convert hcomp using 1
  · ext t; simp [momentCurve, e]
  · ext i; simp [momentCurveDeriv, e]

/-- The moment curve $\gamma : \mathbb{R} \to \mathbb{R}^d$ is smooth ($C^n$ for every $n$). -/
theorem contDiff_momentCurve (d : ℕ) (n : WithTop ℕ∞) : ContDiff ℝ n (momentCurve d) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_id.pow (i.1 + 1))

/-- For any pairwise distinct scalars $r_1, \dots, r_d \in \mathbb{R}$, the tangent vectors
$\gamma'(r_1), \dots, \gamma'(r_d)$ of the moment curve are linearly independent. -/
theorem linearIndependent_momentCurveDeriv_of_injective {d : ℕ} {r : Fin d → ℝ}
    (hr : Injective r) :
    LinearIndependent ℝ (fun i : Fin d ↦ momentCurveDeriv d (r i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.transpose (Matrix.vandermonde r)
  have hmul : V.mulVec c = 0 := by
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      momentCurveDeriv_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hj
    have hfac : ((j.1 + 1 : ℕ) : ℝ) * ∑ i : Fin d, c i * r i ^ j.1 = 0 := by
      calc ((j.1 + 1 : ℕ) : ℝ) * ∑ i : Fin d, c i * r i ^ j.1
          = ∑ i : Fin d, ((j.1 + 1 : ℕ) : ℝ) * (c i * r i ^ j.1) := Finset.mul_sum _ _ _
        _ = ∑ i : Fin d, c i * (((j.1 + 1 : ℕ) : ℝ) * r i ^ j.1) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := hj
    have hpos : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using
      (mul_eq_zero.mp hfac).resolve_left hpos
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  intro i
  exact congrFun hc0 i

private lemma pi_measure_eq_apply_zero {d : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] {i j : Fin d} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin d ↦ μ) {r : Fin d → ℝ | r i = r j} = 0 := by
  let e : Option {k : Fin d // k ≠ i} ≃ Fin d := Equiv.optionSubtypeNe i
  let pe : ({k : Fin d // k ≠ i} → ℝ) × ℝ ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option {k : Fin d // k ≠ i} ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e)
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option {k : Fin d // k ≠ i} ↦ ℝ)).symm
      ((Measure.pi fun _ : {k : Fin d // k ≠ i} ↦ μ).prod μ)
      (Measure.pi fun _ : Option {k : Fin d // k ≠ i} ↦ μ) :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ : Option {k : Fin d // k ≠ i} ↦ μ)⟩
  have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e)
      (Measure.pi fun _ : Option {k : Fin d // k ≠ i} ↦ μ)
      (Measure.pi fun _ : Fin d ↦ μ) :=
    ⟨(MeasurableEquiv.piCongrLeft _ e).measurable,
      Measure.pi_map_piCongrLeft e (fun _ : Fin d ↦ μ)⟩
  have hpe_mp : MeasurePreserving pe
      ((Measure.pi fun _ : {k : Fin d // k ≠ i} ↦ μ).prod μ)
      (Measure.pi fun _ : Fin d ↦ μ) :=
    hmp1.trans hmp2
  let j' : {k : Fin d // k ≠ i} := ⟨j, hij.symm⟩
  have hset_meas : MeasurableSet {r : Fin d → ℝ | r i = r j} :=
    isClosed_eq (continuous_apply i) (continuous_apply j) |>.measurableSet
  have hpre : pe ⁻¹' {r : Fin d → ℝ | r i = r j} =
      {p : ({k : Fin d // k ≠ i} → ℝ) × ℝ | p.2 = p.1 j'} := by
    ext ⟨r_rest, x⟩
    let g := (MeasurableEquiv.piOptionEquivProd (fun _ : Option {k : Fin d // k ≠ i} ↦ ℝ)).symm
      (r_rest, x)
    have hopt : (MeasurableEquiv.piOptionEquivProd (fun _ : Option {k : Fin d // k ≠ i} ↦ ℝ)) g =
        (r_rest, x) :=
      MeasurableEquiv.apply_symm_apply _ _
    have hopt1 : (fun k : {k : Fin d // k ≠ i} ↦ g (some k)) = r_rest := (Prod.mk.inj hopt).1
    have hopt2 : g none = x := (Prod.mk.inj hopt).2
    have hi : (Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e g) i = g none := by
      simpa [e] using Equiv.piCongrLeft_apply_apply (fun _ : Fin d ↦ ℝ) e g none
    have hj : (Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e g) j = g (some j') := by
      simpa [e, j'] using Equiv.piCongrLeft_apply_apply (fun _ : Fin d ↦ ℝ) e g (some j')
    change (Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e g) i =
      (Equiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e g) j ↔ x = r_rest j'
    rw [hi, hj, hopt2, ← hopt1]
  rw [← hpe_mp.measure_preimage hset_meas.nullMeasurableSet, hpre, Measure.prod_apply]
  · simp [measure_singleton]
  · exact isClosed_eq continuous_snd ((continuous_apply j').comp continuous_fst) |>.measurableSet

/-- For any $\sigma$-finite atomless measure $\mu$ on $\mathbb{R}$, $\mu^{\otimes d}$-almost
every tuple $(r_1, \dots, r_d)$ has pairwise distinct coordinates, so the tangent vectors
$\gamma'(r_1), \dots, \gamma'(r_d)$ of the moment curve are $\mu^{\otimes d}$-a.e. linearly
independent. -/
theorem ae_linearIndependent_momentCurveDeriv {d : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] :
    ∀ᵐ r ∂(Measure.pi fun _ : Fin d ↦ μ),
      LinearIndependent ℝ (fun i : Fin d ↦ momentCurveDeriv d (r i)) := by
  have hae_inj : ∀ᵐ r ∂(Measure.pi fun _ : Fin d ↦ μ), Injective r := by
    rw [ae_iff]
    let pairs : Set (Fin d × Fin d) := {p | p.1 ≠ p.2}
    have hsub : {r : Fin d → ℝ | ¬ Injective r} ⊆
        ⋃ p ∈ pairs, {r : Fin d → ℝ | r p.1 = r p.2} := by
      intro r hr
      simp only [Injective, not_forall] at hr
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hr
      exact mem_biUnion (show (⟨i, j⟩ : Fin d × Fin d) ∈ pairs from hij_ne) hij_eq
    exact measure_mono_null hsub ((measure_biUnion_null_iff pairs.toFinite.countable).mpr
      fun p hp ↦ pi_measure_eq_apply_zero μ hp)
  exact hae_inj.mono fun _ hr ↦ linearIndependent_momentCurveDeriv_of_injective hr

/-- **Concrete Example (Moment Curve)** (`arXiv:2605.12695v1`, lines 76–79 / 172–176): if $\nu$
is a Borel measure on $\mathbb{R}^d$ absolutely continuous with respect to Lebesgue measure
pushed forward along $\gamma(r) = (r, r^2, \dots, r^d)$ ($0 < r < 1$), then
$\nu^{\ast d} \ll \mathrm{volume}$ on $\mathbb{R}^d$. -/
theorem convolutionPower_absolutelyContinuous_of_momentCurve {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : ν ≪ (volume.restrict (Ioo (0 : ℝ) 1)).map (momentCurve d)) :
    ν.convolutionPower d ≪ volume :=
  convolutionPower_absolutelyContinuous_of_curve_generalPosition isOpen_Ioo
    (contDiff_momentCurve d 1).contDiffOn (fun r _ ↦ hasDerivAt_momentCurve d r)
    (ae_linearIndependent_momentCurveDeriv (volume.restrict (Ioo (0 : ℝ) 1))) ν hν

/-- **Concrete Example (Moment Curve)** (`arXiv:2605.12695v1`, lines 76–79 / 172–176): every
Borel probability measure $\nu$ on $\mathbb{R}^d$ absolutely continuous with respect to Lebesgue
measure pushed forward along $\gamma(r) = (r, r^2, \dots, r^d)$ ($0 < r < 1$) is universal for
ergodic multiflows. -/
theorem isUniversalMeasure_of_momentCurve {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν : ν ≪ (volume.restrict (Ioo (0 : ℝ) 1)).map (momentCurve d)) :
    IsUniversalMeasure.{u} ν :=
  isUniversalMeasure_of_curve_generalPosition isOpen_Ioo
    (contDiff_momentCurve d 1).contDiffOn (fun r _ ↦ hasDerivAt_momentCurve d r)
    (ae_linearIndependent_momentCurveDeriv (volume.restrict (Ioo (0 : ℝ) 1))) ν hν

/-- Counterexample for the printed last-coordinate coefficient $(d - 1) r^{d - 1}$ in the
moment-curve tangent vector formula (`arXiv:2605.12695v1`, lines 78 / 174): for $d = 2$ and
$r = 1/2 \in (0, 1)$, the printed vector $(1, (2 - 1)(1/2)^{2 - 1}) = (1, 1/2)$ is not a
scalar multiple of the true tangent vector $\gamma'(1/2) = (1, 1)$. -/
theorem momentCurve_printed_vector_not_collinear :
    let r : ℝ := 1 / 2
    let v_printed : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1, ((2 - 1 : ℕ) : ℝ) * r ^ (2 - 1)]
    r ∈ Ioo (0 : ℝ) 1 ∧ ¬ ∃ c : ℝ, c • momentCurveDeriv 2 r = v_printed := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
  simp [momentCurveDeriv] at h0 h1
  linarith

end MomentCurve

end Papers.arxiv_2605_12695

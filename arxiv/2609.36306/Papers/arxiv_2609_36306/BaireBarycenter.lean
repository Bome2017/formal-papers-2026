module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.WithDensityBaire

import PaperLib.Topology.Compactification.Realcompact
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Barycenters of Baire Probability Measures and Weak*-Closed Convex Hulls

Formalizes the barycenter construction and closed-convex-hull identification on
`WeakSignedMeasure X` from Section 2 (*"Convexly analytic sets of measures"*) of David Preiss's
note *"A note on Rainwater's Theorem"* (`arXiv:2609.36306`, lines 243–254):

- Baire measurability of setwise evaluation $\mu \mapsto \mu(E)$
  (`measurable_baire_signedMeasure_apply`), uniform norm boundedness of weak*-compact subsets
  (`exists_radonNorm_le_of_isCompact`), and weak* compactness of `probMeasures K` on compact
  Hausdorff spaces (`isCompact_probMeasures`).
- Barycenters `baireMeasureBarycenter` and `baireBarycenter` of probability (and norm-integrable
  finite) Baire measures on subsets of `WeakSignedMeasure X`.
- Hahn–Banach identification of `closure (convexHull ℝ M)` with the barycenter image of
  `probMeasures M` (`closure_convexHull_eq_baireBarycenter`) and weak* compactness of
  `closure (convexHull ℝ M)` (`isCompact_closure_convexHull_weakSignedMeasure`).

## Main declarations

- `measurable_baire_signedMeasure_apply`, `exists_radonNorm_le_of_isCompact`,
  `isCompact_probMeasures`: measurability and compactness prerequisites.
- `baireMeasureBarycenter`, `baireBarycenter`, `evalBCF_baireBarycenter`,
  `continuous_baireBarycenter`: Baire barycenters.
- `closure_convexHull_eq_baireBarycenter`, `isCompact_closure_convexHull_weakSignedMeasure`:
  Hahn–Banach characterization and compactness of weak*-closed convex hulls.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:243-254` (Section 2): `baireMeasureBarycenter`,
  `baireBarycenter`, `evalBCF_baireBarycenter`, `continuous_baireBarycenter`,
  `exists_mem_evalBCF_baireBarycenter_le`, `closure_convexHull_eq_baireBarycenter`,
  `isCompact_closure_convexHull_weakSignedMeasure`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

/-! ### 4. Barycenters of Baire probability measures and closed convex hulls -/

section Barycenter

variable {X : Type*} [TopologicalSpace X]

private lemma integrable_finset_sum_local {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k F hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k F)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k F hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [integral_add (hf k (Finset.mem_insert_self k F))
        (integrable_finset_sum_local μ F fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma abs_signedMeasure_apply_le_radonNorm
    (σ : @SignedMeasure X (TauCeti.baire X)) (E : Set X) :
    |σ E| ≤ @SignedMeasure.radonNorm X (TauCeti.baire X) σ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  by_cases hE : MeasurableSet E
  · rw [σ.apply_eq_posPart_real_sub_negPart_real hE, SignedMeasure.radonNorm_def,
      SignedMeasure.totalVariation, measureReal_add_apply]
    have hp : σ.toJordanDecomposition.posPart.real E ≤
        σ.toJordanDecomposition.posPart.real Set.univ :=
      measureReal_mono (subset_univ E) (measure_ne_top _ _)
    have hn : σ.toJordanDecomposition.negPart.real E ≤
        σ.toJordanDecomposition.negPart.real Set.univ :=
      measureReal_mono (subset_univ E) (measure_ne_top _ _)
    have hp0 : 0 ≤ σ.toJordanDecomposition.posPart.real E := measureReal_nonneg
    have hn0 : 0 ≤ σ.toJordanDecomposition.negPart.real E := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  · rw [VectorMeasure.not_measurable σ hE, abs_zero]
    exact SignedMeasure.radonNorm_nonneg σ

private lemma finset_sum_signedMeasure_apply (σ : @SignedMeasure X (TauCeti.baire X))
    {f : ℕ → Set X} (hf_meas : ∀ i, MeasurableSet[TauCeti.baire X] (f i))
    (hf_disj : Pairwise (Function.onFun Disjoint f)) (G : Finset ℕ) :
    (∑ i ∈ G, σ (f i)) = σ (⋃ i ∈ G, f i) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | @insert k F hk ih =>
    have hdisj : Disjoint (f k) (⋃ i ∈ F, f i) :=
      disjoint_iUnion₂_right.mpr fun i hi ↦ hf_disj fun hki ↦ hk (hki ▸ hi)
    have hF_meas : MeasurableSet (⋃ i ∈ F, f i) :=
      F.measurableSet_biUnion fun i _ ↦ hf_meas i
    rw [Finset.sum_insert hk, ih, Finset.set_biUnion_insert,
      VectorMeasure.of_union hdisj (hf_meas k) hF_meas]

/-- Setwise evaluation $\mu \mapsto \mu(E)$ at any Baire set $E \subseteq X$ is Baire measurable on
`WeakSignedMeasure X`. -/
theorem measurable_baire_signedMeasure_apply {E : Set X} (hE : MeasurableSet[TauCeti.baire X] E) :
    Measurable[TauCeti.baire (WeakSignedMeasure X)]
      (fun μ : WeakSignedMeasure X ↦ (toSignedMeasureEquiv X μ) E) := by
  have hzero : ∀ Z ∈ TopologicalSpace.zeroSets X,
      Measurable[TauCeti.baire (WeakSignedMeasure X)]
        (fun μ : WeakSignedMeasure X ↦ (toSignedMeasureEquiv X μ) Z) := fun Z hZ ↦ by
    obtain ⟨f, hf⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ
    let g : ℕ → X →ᵇ ℝ := fun n ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * (f x : ℝ)),
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (continuous_subtype_val.comp f.continuous)))⟩
        1 fun x y ↦ by
          dsimp only [ContinuousMap.coe_mk]
          have h1 := (f x).2.1; have h2 := (f y).2.1
          have hx_nn : 0 ≤ max (0 : ℝ) (1 - ((n : ℝ) + 1) * f x) := le_max_left _ _
          have hy_nn : 0 ≤ max (0 : ℝ) (1 - ((n : ℝ) + 1) * f y) := le_max_left _ _
          have hx_le : max (0 : ℝ) (1 - ((n : ℝ) + 1) * f x) ≤ 1 :=
            max_le zero_le_one (by nlinarith)
          have hy_le : max (0 : ℝ) (1 - ((n : ℝ) + 1) * f y) ≤ 1 :=
            max_le zero_le_one (by nlinarith)
          rw [Real.dist_eq, abs_le]; constructor <;> linarith
    have hg_bound : ∀ (n : ℕ) (x : X), ‖g n x‖ ≤ (1 : ℝ) := fun n x ↦ by
      dsimp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by have := (f x).2.1; nlinarith)
    have htend_pt : ∀ x : X, Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 (Z.indicator 1 x)) := fun x ↦ by
      by_cases hx : x ∈ Z
      · have hfx : (f x : ℝ) = 0 := by
          rw [hf, mem_preimage, mem_singleton_iff] at hx
          exact congrArg Subtype.val hx
        rw [indicator_of_mem hx, Pi.one_apply]
        have heq : (fun n : ℕ ↦ g n x) = fun _ ↦ (1 : ℝ) := by ext n; simp [g, hfx]
        rw [heq]; exact tendsto_const_nhds
      · have hfx : 0 < (f x : ℝ) := lt_of_le_of_ne (f x).2.1 fun h0 ↦
          hx (by rw [hf]; exact Subtype.ext h0.symm)
        rw [indicator_of_notMem hx]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (f x : ℝ))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have h1 : 1 < ((n : ℝ) + 1) * (f x : ℝ) :=
          (div_lt_iff₀ hfx).mp (hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n)))
        simp [g, max_eq_left (by linarith : 1 - ((n : ℝ) + 1) * (f x : ℝ) ≤ 0)]
    have hZ_meas : MeasurableSet[TauCeti.baire X] Z := measurableSet_baire_of_mem_zeroSets hZ
    refine @measurable_of_tendsto_metrizable _ _ (TauCeti.baire (WeakSignedMeasure X))
      _ _ _ _ (fun n μ ↦ evalBCF μ (g n)) _
      (fun n ↦ (⟨fun μ ↦ evalBCF μ (g n), continuous_evalBCF (g n)⟩ :
        C(WeakSignedMeasure X, ℝ)).measurable_baire)
      (tendsto_pi_nhds.mpr fun μ ↦ ?_)
    let _ : MeasurableSpace X := TauCeti.baire X
    let σ := toSignedMeasureEquiv X μ
    have hlim_pos := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (⟨g n, (g n).continuous⟩ : C(X, ℝ)).measurable_baire.aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ (hg_bound n)) (ae_of_all _ htend_pt)
      (μ := σ.toJordanDecomposition.posPart)
    have hlim_neg := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (⟨g n, (g n).continuous⟩ : C(X, ℝ)).measurable_baire.aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ (hg_bound n)) (ae_of_all _ htend_pt)
      (μ := σ.toJordanDecomposition.negPart)
    have hsub := hlim_pos.sub hlim_neg
    rw [integral_indicator_one hZ_meas, integral_indicator_one hZ_meas,
      ← σ.apply_eq_posPart_real_sub_negPart_real hZ_meas] at hsub
    exact hsub
  have huniv_meas : Measurable[TauCeti.baire (WeakSignedMeasure X)]
      (fun μ : WeakSignedMeasure X ↦ (toSignedMeasureEquiv X μ) Set.univ) :=
    hzero Set.univ TopologicalSpace.univ_mem_zeroSets
  have hpi : IsPiSystem (TopologicalSpace.zeroSets X) := fun _ hA _ hB _ ↦
    TopologicalSpace.inter_mem_zeroSets hA hB
  refine @MeasurableSpace.induction_on_inter X (TauCeti.baire X)
    (fun T _ ↦ Measurable[TauCeti.baire (WeakSignedMeasure X)]
      (fun μ : WeakSignedMeasure X ↦ (toSignedMeasureEquiv X μ) T))
    (TopologicalSpace.zeroSets X) (generateFrom_zeroSets_eq_baire X).symm hpi ?_ hzero ?_ ?_ E hE
  · simpa only [VectorMeasure.empty] using
      (@measurable_const ℝ (WeakSignedMeasure X) _ (TauCeti.baire _) 0)
  · intro T hTm hT
    have heq : (fun μ : WeakSignedMeasure X ↦ (toSignedMeasureEquiv X μ) Tᶜ) =
        fun μ ↦ (toSignedMeasureEquiv X μ) Set.univ - (toSignedMeasureEquiv X μ) T := by
      ext μ
      let _ : MeasurableSpace X := TauCeti.baire X
      have hunion : (toSignedMeasureEquiv X μ) (T ∪ Tᶜ) =
          (toSignedMeasureEquiv X μ) T + (toSignedMeasureEquiv X μ) Tᶜ :=
        VectorMeasure.of_union disjoint_compl_right hTm hTm.compl
      rw [union_compl_self] at hunion
      linarith
    rw [heq]
    let _ : MeasurableSpace (WeakSignedMeasure X) := TauCeti.baire (WeakSignedMeasure X)
    exact huniv_meas.sub hT
  · intro f hf_disj hf_meas hf
    refine @measurable_of_tendsto_metrizable _ _ (TauCeti.baire (WeakSignedMeasure X))
      _ _ _ _ (fun N μ ↦ ∑ i ∈ Finset.range N, (toSignedMeasureEquiv X μ) (f i)) _
      (fun N ↦ @Finset.measurable_sum _ _ _ _ _ _ (TauCeti.baire _) _ (Finset.range N)
        fun i _ ↦ hf i)
      (tendsto_pi_nhds.mpr fun μ ↦ ?_)
    let _ : MeasurableSpace X := TauCeti.baire X
    exact ((toSignedMeasureEquiv X μ).m_iUnion hf_meas hf_disj).tendsto_sum_nat

/-- Every weak*-compact subset $M \subseteq \mathcal{M}_s(X)$ is uniformly bounded in total
variation norm. -/
theorem exists_radonNorm_le_of_isCompact {M : Set (WeakSignedMeasure X)} (hM : IsCompact M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : M, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ C := by
  let T : M → (X →ᵇ ℝ) →L[ℝ] ℝ := fun m ↦
    LinearMap.mkContinuous (bairePairing X (toSignedMeasureEquiv X m.1))
      (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1))
      fun g ↦ by
        simpa only [Real.norm_eq_abs, bairePairing_apply] using
          abs_baireSignedIntegral_le (toSignedMeasureEquiv X m.1) g
  have hpt : ∀ g : X →ᵇ ℝ, ∃ Cg : ℝ, ∀ m : M, ‖T m g‖ ≤ Cg := fun g ↦ by
    have hcomp : IsCompact ((fun μ : WeakSignedMeasure X ↦ evalBCF μ g) '' M) :=
      hM.image (continuous_evalBCF g)
    obtain ⟨Cg, hCg⟩ := hcomp.isBounded.exists_norm_le
    exact ⟨Cg, fun m ↦ hCg _ ⟨m.1, m.2, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine ⟨max 0 C', le_max_left 0 C', fun m ↦ ?_⟩
  have hle : @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤
      ‖T m‖ := by
    refine (isLUB_evalBCF_unitBall m.1).2 ?_
    rintro y ⟨h, hh, rfl⟩
    have hnorm_h : ‖h‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr
      fun x ↦ by rw [Real.norm_eq_abs, abs_le]; exact hh x
    calc evalBCF m.1 h ≤ ‖T m h‖ := le_abs_self _
      _ ≤ ‖T m‖ * ‖h‖ := (T m).le_opNorm h
      _ ≤ ‖T m‖ * 1 := mul_le_mul_of_nonneg_left hnorm_h (norm_nonneg _)
      _ = ‖T m‖ := mul_one _
  exact hle.trans ((hC' m).trans (le_max_right 0 C'))

/-- On any compact Hausdorff space $K$, the set $\mathcal{P}(K)$ of Baire probability measures is
weak*-compact in `WeakSignedMeasure K`. -/
theorem isCompact_probMeasures (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    IsCompact (probMeasures K) := by
  let Φ : WeakSignedMeasure K → WeakDual ℝ (K →ᵇ ℝ) := fun ξ ↦
    LinearMap.mkContinuous (bairePairing K (toSignedMeasureEquiv K ξ))
      (@SignedMeasure.radonNorm K (TauCeti.baire K) (toSignedMeasureEquiv K ξ))
      fun g ↦ by
        simpa only [Real.norm_eq_abs, bairePairing_apply] using
          abs_baireSignedIntegral_le (toSignedMeasureEquiv K ξ) g
  have hΦ_cont : Continuous Φ :=
    WeakBilin.continuous_of_continuous_eval _ fun g ↦ continuous_evalBCF g
  let e₂ : WeakDual ℝ (K →ᵇ ℝ) → (K →ᵇ ℝ) → ℝ := fun L g ↦ L g
  have he₂_cont : Continuous e₂ := continuous_pi fun g ↦ WeakDual.eval_continuous g
  have hemb : Topology.IsEmbedding Φ :=
    Topology.IsEmbedding.of_comp hΦ_cont he₂_cont (WeakBilin.isEmbedding bairePairing_injective)
  let S : Set (WeakDual ℝ (K →ᵇ ℝ)) :=
    {L | L 1 = 1 ∧ ∀ g : K →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ L g}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {L : WeakDual ℝ (K →ᵇ ℝ) | L 1 = 1} :=
      isClosed_eq (WeakDual.eval_continuous 1) continuous_const
    have h2 : IsClosed {L : WeakDual ℝ (K →ᵇ ℝ) | ∀ g : K →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ L g} := by
      have heq : {L : WeakDual ℝ (K →ᵇ ℝ) | ∀ g : K →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ L g} =
          ⋂ p : {g : K →ᵇ ℝ // ∀ x, 0 ≤ g x}, {L : WeakDual ℝ (K →ᵇ ℝ) | 0 ≤ L p.1} := by
        ext L; simp
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (WeakDual.eval_continuous p.1)
    exact h1.inter h2
  have hS_ball : S ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    rintro L ⟨hL1, hLpos⟩
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    change |L g| ≤ 1 * ‖g‖
    rw [one_mul, abs_le]
    have hg_le : ∀ x, g x ≤ ‖g‖ := fun x ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x)
    have hg_ge : ∀ x, -‖g‖ ≤ g x := fun x ↦ by
      have := (abs_le.mp (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x)).1
      linarith
    have h_up : 0 ≤ L (‖g‖ • 1 - g) := hLpos _ fun x ↦ by simp [sub_nonneg, hg_le x]
    have h_lo : 0 ≤ L (g + ‖g‖ • 1) := hLpos _ fun x ↦ by
      change 0 ≤ g x + ‖g‖ * 1; linarith [hg_ge x]
    rw [map_sub, map_smul, hL1, smul_eq_mul, mul_one] at h_up
    rw [map_add, map_smul, hL1, smul_eq_mul, mul_one] at h_lo
    exact ⟨by linarith, by linarith⟩
  have hS_comp : IsCompact S :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (K →ᵇ ℝ)) 1).of_isClosed_subset
      hS_closed hS_ball
  have himg_eq : Φ '' probMeasures K = S := by
    ext L
    constructor
    · rintro ⟨ξ, ⟨hξ_nn, hξ_one⟩, rfl⟩
      refine ⟨?_, fun g hg ↦ evalBCF_nonneg_of_nonneg hξ_nn hg⟩
      change baireSignedIntegral (toSignedMeasureEquiv K ξ) 1 = 1
      rwa [baireSignedIntegral_const_one]
    · rintro ⟨hL1, hLpos⟩
      let L₀ : C(K, ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun h ↦ L (BoundedContinuousFunction.mkOfCompact h)
          map_add' := fun h₁ h₂ ↦ by
            have heq : BoundedContinuousFunction.mkOfCompact (h₁ + h₂) =
                BoundedContinuousFunction.mkOfCompact h₁ +
                  BoundedContinuousFunction.mkOfCompact h₂ := by ext x; rfl
            rw [heq, map_add]
          map_smul' := fun c h ↦ by
            have heq : BoundedContinuousFunction.mkOfCompact (c • h) =
                c • BoundedContinuousFunction.mkOfCompact h := by ext x; rfl
            simp [heq] }
      have hL₀1 : L₀ 1 = 1 := by
        have heq : BoundedContinuousFunction.mkOfCompact (1 : C(K, ℝ)) = 1 := by ext x; rfl
        change L (BoundedContinuousFunction.mkOfCompact 1) = 1
        rw [heq, hL1]
      let _ : MeasurableSpace K := borel K
      have : BorelSpace K := ⟨rfl⟩
      obtain ⟨ν, hν_prob, _, hν_int⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div L₀
        (by rw [hL₀1]; exact zero_lt_one)
        (fun h hh ↦ hLpos (BoundedContinuousFunction.mkOfCompact h) hh)
      let νb : @Measure K (TauCeti.baire K) := MeasureTheory.baireMeasureRestrict ν
      have hνb_prob : @IsProbabilityMeasure K (TauCeti.baire K) νb :=
        MeasureTheory.isProbabilityMeasure_baireMeasureRestrict ν
      have hνb_fin : @IsFiniteMeasure K (TauCeti.baire K) νb := by
        let _ : MeasurableSpace K := TauCeti.baire K; infer_instance
      refine ⟨@ofFiniteBaireMeasure K _ νb hνb_fin,
        ⟨@ofFiniteBaireMeasure_mem_nonnegMeasures K _ νb hνb_fin, ?_⟩, ?_⟩
      · change (toSignedMeasureEquiv K (@ofFiniteBaireMeasure K _ νb hνb_fin)) Set.univ = 1
        rw [ofFiniteBaireMeasure_def, LinearEquiv.apply_symm_apply,
          @Measure.toSignedMeasure_apply_measurable K (TauCeti.baire K) νb hνb_fin Set.univ
            (@MeasurableSet.univ K (TauCeti.baire K)),
          measureReal_def, @IsProbabilityMeasure.measure_univ K (TauCeti.baire K) νb hνb_prob]
        simp
      · refine DFunLike.ext _ _ fun g ↦ ?_
        change evalBCF (@ofFiniteBaireMeasure K _ νb hνb_fin) g = L g
        rw [@evalBCF_ofFiniteBaireMeasure K _ νb hνb_fin g]
        have htrim : @MeasureTheory.integral K ℝ _ _ (TauCeti.baire K) νb g =
            ∫ x, g x ∂ν := by
          rw [show νb = ν.trim (TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le) from
            MeasureTheory.baireMeasureRestrict_def ν]
          exact (MeasureTheory.integral_trim _
            ((⟨g, g.continuous⟩ : C(K, ℝ)).measurable_baire.stronglyMeasurable)).symm
        let hg_cont : C(K, ℝ) := ⟨g, g.continuous⟩
        rw [htrim]
        change ∫ x, hg_cont x ∂ν = L g
        rw [hν_int hg_cont, hL₀1, div_one]
        have hmk : BoundedContinuousFunction.mkOfCompact hg_cont = g := by
          ext x; rfl
        exact congrArg L hmk
  rw [hemb.isCompact_iff, himg_eq]
  exact hS_comp

/-- General Baire barycenter of a finite Baire measure $\rho$ on a subset
$S \subseteq \mathcal{M}_s(X)$ admitting an integrable majorant of the total-variation norm. -/
noncomputable def baireMeasureBarycenter {S : Set (WeakSignedMeasure X)}
    (ρ : @Measure S (TauCeti.baire S))
    (hB : ∃ B : S → ℝ, @Integrable ℝ _ _ S (TauCeti.baire S) B ρ ∧
      ∀ m : S, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m) :
    WeakSignedMeasure X := by
  classical
  refine (toSignedMeasureEquiv X).symm
    (@VectorMeasure.mk X (TauCeti.baire X) ℝ _ _
      (fun E ↦ if MeasurableSet[TauCeti.baire X] E then
        @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) ρ
          (fun m : S ↦ (toSignedMeasureEquiv X m.1) E)
      else 0) ?_ ?_ ?_)
  · simp [@MeasurableSet.empty X (TauCeti.baire X)]
  · intro E hE; simp [hE]
  · intro f hf_meas hf_disj
    let _ : MeasurableSpace S := TauCeti.baire S
    obtain ⟨B, hB_int, hB_le⟩ := hB
    have hmeas_E : ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
        Measurable (fun m : S ↦ (toSignedMeasureEquiv X m.1) E) := fun E hE ↦
      (measurable_baire_signedMeasure_apply hE).comp continuous_subtype_val.measurable_baire
    have hint_E : ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
        Integrable (fun m : S ↦ (toSignedMeasureEquiv X m.1) E) ρ := fun E hE ↦
      hB_int.mono' (hmeas_E E hE).aestronglyMeasurable (ae_of_all _ fun m ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_signedMeasure_apply_le_radonNorm _ E).trans (hB_le m))
    let a : ℕ → ℝ := fun i ↦ ∫ m : S, (toSignedMeasureEquiv X m.1) (f i) ∂ρ
    have ha_eq : (fun i ↦ if MeasurableSet[TauCeti.baire X] (f i) then
        ∫ m : S, (toSignedMeasureEquiv X m.1) (f i) ∂ρ else 0) = a := by
      ext i; exact ite_eq_left_iff.mpr fun h ↦ absurd (hf_meas i) h
    have hunion_meas : MeasurableSet[TauCeti.baire X] (⋃ i, f i) := by
      let _ : MeasurableSpace X := TauCeti.baire X
      exact MeasurableSet.iUnion hf_meas
    rw [ha_eq, ite_eq_left_iff.mpr fun h ↦ absurd hunion_meas h]
    have hfin_bound : ∀ G : Finset ℕ, |∑ i ∈ G, a i| ≤ ∫ m : S, B m ∂ρ := fun G ↦ by
      rw [← integral_finset_sum_aux ρ G fun i _ ↦ hint_E (f i) (hf_meas i)]
      have heq_fn : (fun m : S ↦ ∑ i ∈ G, (toSignedMeasureEquiv X m.1) (f i)) =
          fun m : S ↦ (toSignedMeasureEquiv X m.1) (⋃ i ∈ G, f i) := by
        ext m; exact finset_sum_signedMeasure_apply _ hf_meas hf_disj G
      have hG_meas : MeasurableSet[TauCeti.baire X] (⋃ i ∈ G, f i) := by
        let _ : MeasurableSpace X := TauCeti.baire X
        exact G.measurableSet_biUnion fun i _ ↦ hf_meas i
      rw [heq_fn]
      calc |∫ m : S, (toSignedMeasureEquiv X m.1) (⋃ i ∈ G, f i) ∂ρ|
          ≤ ∫ m : S, |(toSignedMeasureEquiv X m.1) (⋃ i ∈ G, f i)| ∂ρ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ m : S, B m ∂ρ :=
            integral_mono (hint_E _ hG_meas).abs hB_int fun m ↦
              (abs_signedMeasure_apply_le_radonNorm _ _).trans (hB_le m)
    have ha_abs_sum : Summable (fun i ↦ ‖a i‖) := by
      refine summable_of_sum_range_le (fun i ↦ norm_nonneg _) (c := 2 * ∫ m : S, B m ∂ρ) fun N ↦ ?_
      let Fpos := (Finset.range N).filter fun i ↦ 0 ≤ a i
      let Fneg := (Finset.range N).filter fun i ↦ ¬ 0 ≤ a i
      have hsplit : (∑ i ∈ Finset.range N, ‖a i‖) =
          (∑ i ∈ Fpos, a i) + (-(∑ i ∈ Fneg, a i)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i ↦ 0 ≤ a i)]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.mem_filter.mp hi).2]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.norm_eq_abs, abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)]
      have h1 : ∑ i ∈ Fpos, a i ≤ ∫ m : S, B m ∂ρ := (le_abs_self _).trans (hfin_bound Fpos)
      have h2 : -(∑ i ∈ Fneg, a i) ≤ ∫ m : S, B m ∂ρ := (neg_le_abs _).trans (hfin_bound Fneg)
      linarith
    refine (Summable.of_norm ha_abs_sum).hasSum_iff_tendsto_nat.mpr ?_
    have hsum_int : (fun N ↦ ∑ i ∈ Finset.range N, a i) =
        fun N ↦ ∫ m : S, (∑ i ∈ Finset.range N, (toSignedMeasureEquiv X m.1) (f i)) ∂ρ := by
      ext N
      exact (integral_finset_sum_aux ρ (Finset.range N) fun i _ ↦ hint_E (f i) (hf_meas i)).symm
    rw [hsum_int]
    refine tendsto_integral_of_dominated_convergence B
      (fun N ↦
        ((Finset.range N).measurable_sum fun i _ ↦ hmeas_E (f i) (hf_meas i)).aestronglyMeasurable)
      hB_int (fun N ↦ ae_of_all _ fun m ↦ ?_) (ae_of_all _ fun m ↦ ?_)
    · rw [Real.norm_eq_abs, finset_sum_signedMeasure_apply _ hf_meas hf_disj]
      exact (abs_signedMeasure_apply_le_radonNorm _ _).trans (hB_le m)
    · let _ : MeasurableSpace X := TauCeti.baire X
      exact ((toSignedMeasureEquiv X m.1).m_iUnion hf_meas hf_disj).tendsto_sum_nat

/-- Setwise evaluation of `baireMeasureBarycenter` on any Baire set $E \subseteq X$. -/
theorem baireMeasureBarycenter_apply {S : Set (WeakSignedMeasure X)}
    (ρ : @Measure S (TauCeti.baire S))
    (hB : ∃ B : S → ℝ, @Integrable ℝ _ _ S (TauCeti.baire S) B ρ ∧
      ∀ m : S, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m)
    {E : Set X} (hE : MeasurableSet[TauCeti.baire X] E) :
    (toSignedMeasureEquiv X (baireMeasureBarycenter ρ hB)) E =
      @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) ρ
        (fun m : S ↦ (toSignedMeasureEquiv X m.1) E) := by
  classical
  change (toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm _)) E = _
  rw [LinearEquiv.apply_symm_apply]
  change (if MeasurableSet[TauCeti.baire X] E then _ else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hE h

private lemma integrable_bounded_baire (σ : @SignedMeasure X (TauCeti.baire X))
    {u : X → ℝ} (hu_meas : Measurable[TauCeti.baire X] u) {K : ℝ} (hu_bd : ∀ x, |u x| ≤ K) :
    @Integrable ℝ _ _ X (TauCeti.baire X) u
      (@SignedMeasure.totalVariation X (TauCeti.baire X) σ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  refine Integrable.of_bound hu_meas.aestronglyMeasurable K (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hu_bd x

private lemma baireSignedIntegral_linear_bounded (σ : @SignedMeasure X (TauCeti.baire X))
    {u v : X → ℝ} (hu_meas : Measurable[TauCeti.baire X] u)
    (hv_meas : Measurable[TauCeti.baire X] v) {K : ℝ}
    (hu_bd : ∀ x, |u x| ≤ K) (hv_bd : ∀ x, |v x| ≤ K) (a b : ℝ) :
    baireSignedIntegral σ (fun x ↦ a * u x + b * v x) =
      a * baireSignedIntegral σ u + b * baireSignedIntegral σ v := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hu_tv := integrable_bounded_baire σ hu_meas hu_bd
  have hv_tv := integrable_bounded_baire σ hv_meas hv_bd
  have htv : σ.totalVariation =
      σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := rfl
  rw [htv] at hu_tv hv_tv
  rw [baireSignedIntegral_def, baireSignedIntegral_def, baireSignedIntegral_def,
    integral_add (hu_tv.left_of_add_measure.const_mul a) (hv_tv.left_of_add_measure.const_mul b),
    integral_add (hu_tv.right_of_add_measure.const_mul a) (hv_tv.right_of_add_measure.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma tendsto_geom_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / (2 : ℝ) ^ n) * c) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)
  simpa using hg.mul_const c

/-- Fubini identity for `baireMeasureBarycenter` on every bounded Baire measurable function
$f : X \to \mathbb{R}$. -/
theorem baireSignedIntegral_baireMeasureBarycenter {S : Set (WeakSignedMeasure X)}
    (ρ : @Measure S (TauCeti.baire S))
    (hB : ∃ B : S → ℝ, @Integrable ℝ _ _ S (TauCeti.baire S) B ρ ∧
      ∀ m : S, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m)
    {f : X → ℝ} (hf_meas : Measurable[TauCeti.baire X] f)
    {K : ℝ} (hf_bd : ∀ x, |f x| ≤ K) :
    baireSignedIntegral (toSignedMeasureEquiv X (baireMeasureBarycenter ρ hB)) f =
      @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) ρ
        (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) f) := by
  let _ : MeasurableSpace S := TauCeti.baire S
  obtain ⟨B, hB_int, hB_le⟩ := hB
  let s := toSignedMeasureEquiv X (baireMeasureBarycenter ρ ⟨B, hB_int, hB_le⟩)
  have hs_apply : ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
      s E = ∫ m : S, (toSignedMeasureEquiv X m.1) E ∂ρ :=
    fun E hE ↦ baireMeasureBarycenter_apply ρ ⟨B, hB_int, hB_le⟩ hE
  have hunit : ∀ u : X → ℝ, Measurable[TauCeti.baire X] u → (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) →
      Measurable (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) u) ∧
        baireSignedIntegral s u =
          ∫ m : S, baireSignedIntegral (toSignedMeasureEquiv X m.1) u ∂ρ := by
    intro u hu_meas hu_icc
    let E : ℕ → ℕ → Set X := fun n k ↦ {x : X | ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ u x}
    have hE_meas : ∀ n k, MeasurableSet[TauCeti.baire X] (E n k) := fun n k ↦ by
      let _ : MeasurableSpace X := TauCeti.baire X
      exact hu_meas measurableSet_Ici
    let step : ℕ → X → ℝ := fun n x ↦
      ∑ k ∈ Finset.range (2 ^ n), ((1 : ℝ) / (2 : ℝ) ^ n) * (E n k).indicator 1 x
    have hstep_meas : ∀ n, Measurable[TauCeti.baire X] (step n) := fun n ↦ by
      let _ : MeasurableSpace X := TauCeti.baire X
      exact (Finset.range (2 ^ n)).measurable_sum fun k _ ↦
        measurable_const.mul (measurable_const.indicator (hE_meas n k))
    have hstep_eval : ∀ (σ : @SignedMeasure X (TauCeti.baire X)) (n : ℕ),
        baireSignedIntegral σ (step n) =
          ∑ k ∈ Finset.range (2 ^ n), ((1 : ℝ) / (2 : ℝ) ^ n) * σ (E n k) := fun σ n ↦ by
      let _ : MeasurableSpace X := TauCeti.baire X
      have hp : ∀ k ∈ Finset.range (2 ^ n),
          Integrable (fun x ↦ ((1 : ℝ) / (2 : ℝ) ^ n) * (E n k).indicator 1 x)
            σ.toJordanDecomposition.posPart := fun k _ ↦
        ((integrable_const (1 : ℝ)).indicator (hE_meas n k)).const_mul _
      have hn : ∀ k ∈ Finset.range (2 ^ n),
          Integrable (fun x ↦ ((1 : ℝ) / (2 : ℝ) ^ n) * (E n k).indicator 1 x)
            σ.toJordanDecomposition.negPart := fun k _ ↦
        ((integrable_const (1 : ℝ)).indicator (hE_meas n k)).const_mul _
      rw [baireSignedIntegral_def]
      dsimp only [step]
      rw [integral_finset_sum_aux _ _ hp, integral_finset_sum_aux _ _ hn,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, ← mul_sub,
        integral_indicator_one (hE_meas n k), integral_indicator_one (hE_meas n k),
        ← σ.apply_eq_posPart_real_sub_negPart_real (hE_meas n k)]
    have hstep_fubini : ∀ n, baireSignedIntegral s (step n) =
        ∫ m : S, baireSignedIntegral (toSignedMeasureEquiv X m.1) (step n) ∂ρ := fun n ↦ by
      rw [hstep_eval s n]
      have hfn : (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) (step n)) =
          fun m : S ↦ ∑ k ∈ Finset.range (2 ^ n),
            ((1 : ℝ) / (2 : ℝ) ^ n) * (toSignedMeasureEquiv X m.1) (E n k) := by
        ext m; exact hstep_eval _ n
      rw [hfn, integral_finset_sum_aux ρ _ fun k _ ↦ ?_]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, hs_apply (E n k) (hE_meas n k)]
      · refine (hB_int.mono'
          (((measurable_baire_signedMeasure_apply (hE_meas n k)).comp
            continuous_subtype_val.measurable_baire).aestronglyMeasurable)
          (ae_of_all _ fun m ↦ ?_)).const_mul _
        rw [Real.norm_eq_abs]
        exact (abs_signedMeasure_apply_le_radonNorm _ _).trans (hB_le m)
    have hstep_err : ∀ (n : ℕ) (x : X), |step n x - u x| ≤ 1 / (2 : ℝ) ^ n := fun n x ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hy0 : 0 ≤ u x := (hu_icc x).1; have hy1 : u x ≤ 1 := (hu_icc x).2
      let q : ℕ := Nat.floor ((2 : ℝ) ^ n * u x)
      have hq_le : q ≤ 2 ^ n := Nat.floor_le_of_le <| by
        push_cast; exact mul_le_of_le_one_right hpos.le hy1
      have hq_lo : (q : ℝ) ≤ (2 : ℝ) ^ n * u x := Nat.floor_le (by positivity)
      have hq_hi : (2 : ℝ) ^ n * u x < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hval : step n x = (q : ℝ) / (2 : ℝ) ^ n := by
        dsimp only [step]
        rw [← Finset.mul_sum]
        have hsum_ind : (∑ k ∈ Finset.range (2 ^ n), (E n k).indicator (1 : X → ℝ) x) =
            (q : ℝ) := by
          have hcongr : ∀ k ∈ Finset.range (2 ^ n),
              (E n k).indicator (1 : X → ℝ) x = if k < q then 1 else 0 := fun k _ ↦ by
            by_cases hkq : k < q
            · have hmem : x ∈ E n k := by
                change ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ u x
                rw [div_le_iff₀ hpos]
                have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
                push_cast at hk1
                linarith
              simp [hmem, hkq]
            · have hnmem : x ∉ E n k := by
                change ¬ ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ u x
                rw [div_le_iff₀ hpos, not_le]
                have hqk : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hkq
                linarith
              simp [hnmem, hkq]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
          have hfilt : ((Finset.range (2 ^ n)).filter fun k ↦ k < q) = Finset.range q := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.trans_le hq_le, h⟩⟩
          rw [hfilt, Finset.card_range]
        rw [hsum_ind, one_div_mul_eq_div]
      rw [hval, abs_le]
      have hlo : (2 : ℝ) ^ n * u x - 1 ≤ (q : ℝ) := by linarith
      have hhi : (q : ℝ) ≤ (2 : ℝ) ^ n * u x := hq_lo
      have hdiv_lo : ((2 : ℝ) ^ n * u x - 1) / (2 : ℝ) ^ n ≤ (q : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hlo hpos.le
      have hdiv_hi : (q : ℝ) / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n * u x) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hhi hpos.le
      have hrew1 : ((2 : ℝ) ^ n * u x - 1) / (2 : ℝ) ^ n = u x - 1 / (2 : ℝ) ^ n := by
        rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']
      have hrew2 : ((2 : ℝ) ^ n * u x) / (2 : ℝ) ^ n = u x :=
        mul_div_cancel_left₀ _ hpos.ne'
      rw [hrew1] at hdiv_lo; rw [hrew2] at hdiv_hi
      exact ⟨by linarith, by linarith⟩
    have herr_int : ∀ (σ : @SignedMeasure X (TauCeti.baire X)) (n : ℕ),
        |baireSignedIntegral σ (step n) - baireSignedIntegral σ u| ≤
          (1 / (2 : ℝ) ^ n) * @SignedMeasure.radonNorm X (TauCeti.baire X) σ := fun σ n ↦ by
      let _ : MeasurableSpace X := TauCeti.baire X
      have h2le1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 := div_le_one_of_le₀
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
      have hstep_bd : ∀ x, |step n x| ≤ 2 := fun x ↦ by
        have h1 := abs_le.mp (hstep_err n x)
        have hu0 := (hu_icc x).1; have hu1 := (hu_icc x).2
        rw [abs_le]; constructor <;> linarith
      have hu_bd2 : ∀ x, |u x| ≤ 2 := fun x ↦ by
        rw [abs_of_nonneg (hu_icc x).1]; linarith [(hu_icc x).2]
      have hdiff_eq : baireSignedIntegral σ (step n) - baireSignedIntegral σ u =
          baireSignedIntegral σ (fun x ↦ step n x - u x) := by
        have := (baireSignedIntegral_linear_bounded σ (hstep_meas n) hu_meas
          hstep_bd hu_bd2 1 (-1)).symm
        simpa [sub_eq_add_neg] using this
      have hdiff_int : Integrable (fun x ↦ step n x - u x) σ.totalVariation :=
        integrable_bounded_baire σ (hstep_meas n |>.sub hu_meas) fun x ↦
          (hstep_err n x).trans h2le1
      rw [hdiff_eq]
      calc |baireSignedIntegral σ (fun x ↦ step n x - u x)|
          ≤ ∫ x, |step n x - u x| ∂σ.totalVariation :=
            abs_baireSignedIntegral_le_totalVariation σ hdiff_int
        _ ≤ ∫ _ : X, (1 / (2 : ℝ) ^ n) ∂σ.totalVariation :=
            integral_mono hdiff_int.abs (integrable_const _) (hstep_err n)
        _ = (1 / (2 : ℝ) ^ n) * σ.radonNorm := by
            rw [integral_const, smul_eq_mul, SignedMeasure.radonNorm_def, mul_comm]
    have htend_σ : ∀ σ : @SignedMeasure X (TauCeti.baire X),
        Tendsto (fun n ↦ baireSignedIntegral σ (step n)) atTop
          (𝓝 (baireSignedIntegral σ u)) := fun σ ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
        (tendsto_geom_mul_const (@SignedMeasure.radonNorm X (TauCeti.baire X) σ))) ε hε
      refine ⟨N, fun n hn ↦ (herr_int σ n).trans_lt ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
        (@SignedMeasure.radonNorm_nonneg X (TauCeti.baire X) _))] at hlt
      exact hlt
    have hmeas_step_S : ∀ n,
        Measurable (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) (step n)) :=
      fun n ↦ by
        have hfn : (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) (step n)) =
            fun m : S ↦ ∑ k ∈ Finset.range (2 ^ n),
              ((1 : ℝ) / (2 : ℝ) ^ n) * (toSignedMeasureEquiv X m.1) (E n k) := by
          ext m; exact hstep_eval _ n
        rw [hfn]
        exact (Finset.range (2 ^ n)).measurable_sum fun k _ ↦
          measurable_const.mul ((measurable_baire_signedMeasure_apply (hE_meas n k)).comp
            continuous_subtype_val.measurable_baire)
    refine ⟨measurable_of_tendsto_metrizable hmeas_step_S
      (tendsto_pi_nhds.mpr fun m ↦ htend_σ _), ?_⟩
    have hlim_rhs : Tendsto
        (fun n ↦ ∫ m : S, baireSignedIntegral (toSignedMeasureEquiv X m.1) (step n) ∂ρ) atTop
        (𝓝 (∫ m : S, baireSignedIntegral (toSignedMeasureEquiv X m.1) u ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun m ↦ 2 * B m)
        (fun n ↦ (hmeas_step_S n).aestronglyMeasurable) (hB_int.const_mul 2)
        (fun n ↦ ae_of_all _ fun m ↦ ?_) (ae_of_all _ fun m ↦ htend_σ _)
      rw [Real.norm_eq_abs]
      have h2le1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 := div_le_one_of_le₀
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
      have hstep_bd : ∀ x, |step n x| ≤ 2 := fun x ↦ by
        have h1 := abs_le.mp (hstep_err n x)
        rw [abs_le]; constructor <;> linarith [(hu_icc x).1, (hu_icc x).2]
      let _ : MeasurableSpace X := TauCeti.baire X
      calc |baireSignedIntegral (toSignedMeasureEquiv X m.1) (step n)|
          ≤ ∫ x, |step n x| ∂(toSignedMeasureEquiv X m.1).totalVariation :=
            abs_baireSignedIntegral_le_totalVariation _
              (integrable_bounded_baire _ (hstep_meas n) hstep_bd)
        _ ≤ ∫ _ : X, (2 : ℝ) ∂(toSignedMeasureEquiv X m.1).totalVariation :=
            integral_mono (integrable_bounded_baire _ (hstep_meas n) hstep_bd).abs
              (integrable_const 2) hstep_bd
        _ = 2 * (toSignedMeasureEquiv X m.1).radonNorm := by
            rw [integral_const, smul_eq_mul, SignedMeasure.radonNorm_def, mul_comm]
        _ ≤ 2 * B m := mul_le_mul_of_nonneg_left (hB_le m) zero_le_two
    exact tendsto_nhds_unique (htend_σ s) (by simpa only [hstep_fubini] using hlim_rhs)
  let M_bd : ℝ := max K 0 + 1
  have hM_pos : 0 < M_bd := by positivity
  have hf_M : ∀ x, |f x| ≤ M_bd := fun x ↦
    (hf_bd x).trans ((le_max_left K 0).trans (lt_add_one _).le)
  let u : X → ℝ := fun x ↦ (f x + M_bd) / (2 * M_bd)
  have hu_meas : Measurable[TauCeti.baire X] u := by
    let _ : MeasurableSpace X := TauCeti.baire X
    exact (hf_meas.add measurable_const).div_const _
  have hu_icc : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    have hfx := abs_le.mp (hf_M x)
    refine ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have h1_meas : Measurable[TauCeti.baire X] (fun _ : X ↦ (1 : ℝ)) :=
    @measurable_const ℝ X _ (TauCeti.baire X) 1
  obtain ⟨hu_S_meas, hu_eq⟩ := hunit u hu_meas hu_icc
  obtain ⟨h1_S_meas, h1_eq⟩ := hunit (fun _ ↦ 1) h1_meas (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hf_decomp : f = fun x ↦ (2 * M_bd) * u x + (-M_bd) * (1 : ℝ) := by
    ext x; dsimp only [u]; field_simp; ring
  have hu_bd1 : ∀ x, |u x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hu_icc x).1]; exact (hu_icc x).2
  have h1_bd1 : ∀ _ : X, |(1 : ℝ)| ≤ 1 := fun _ ↦ by simp
  rw [hf_decomp, baireSignedIntegral_linear_bounded s hu_meas h1_meas hu_bd1 h1_bd1, hu_eq, h1_eq]
  have hfn_S : (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1)
      (fun x ↦ 2 * M_bd * u x + -M_bd * 1)) =
      fun m : S ↦ (2 * M_bd) * baireSignedIntegral (toSignedMeasureEquiv X m.1) u +
        (-M_bd) * baireSignedIntegral (toSignedMeasureEquiv X m.1) (fun _ ↦ 1) := by
    ext m
    exact baireSignedIntegral_linear_bounded _ hu_meas h1_meas hu_bd1 h1_bd1 _ _
  have hu_S_int : Integrable (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) u) ρ :=
    hB_int.mono' hu_S_meas.aestronglyMeasurable (ae_of_all _ fun m ↦ by
      rw [Real.norm_eq_abs]
      let _ : MeasurableSpace X := TauCeti.baire X
      calc |baireSignedIntegral (toSignedMeasureEquiv X m.1) u|
          ≤ ∫ x, |u x| ∂(toSignedMeasureEquiv X m.1).totalVariation :=
            abs_baireSignedIntegral_le_totalVariation _ (integrable_bounded_baire _ hu_meas hu_bd1)
        _ ≤ ∫ _ : X, (1 : ℝ) ∂(toSignedMeasureEquiv X m.1).totalVariation :=
            integral_mono (integrable_bounded_baire _ hu_meas hu_bd1).abs
              (integrable_const 1) hu_bd1
        _ = (toSignedMeasureEquiv X m.1).radonNorm := by
            rw [integral_const, smul_eq_mul, mul_one, SignedMeasure.radonNorm_def]
        _ ≤ B m := hB_le m)
  have h1_S_int : Integrable
      (fun m : S ↦ baireSignedIntegral (toSignedMeasureEquiv X m.1) (fun _ ↦ 1)) ρ :=
    hB_int.mono' h1_S_meas.aestronglyMeasurable (ae_of_all _ fun m ↦ by
      rw [Real.norm_eq_abs]
      let _ : MeasurableSpace X := TauCeti.baire X
      calc |baireSignedIntegral (toSignedMeasureEquiv X m.1) (fun _ ↦ 1)|
          ≤ ∫ x, |(1 : ℝ)| ∂(toSignedMeasureEquiv X m.1).totalVariation :=
            abs_baireSignedIntegral_le_totalVariation _ (integrable_bounded_baire _ h1_meas h1_bd1)
        _ = (toSignedMeasureEquiv X m.1).radonNorm := by
            simp [SignedMeasure.radonNorm_def]
        _ ≤ B m := hB_le m)
  rw [hfn_S, integral_add (hu_S_int.const_mul _) (h1_S_int.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Weak* evaluation of `baireMeasureBarycenter` on bounded continuous functions. -/
theorem evalBCF_baireMeasureBarycenter {S : Set (WeakSignedMeasure X)}
    (ρ : @Measure S (TauCeti.baire S))
    (hB : ∃ B : S → ℝ, @Integrable ℝ _ _ S (TauCeti.baire S) B ρ ∧
      ∀ m : S, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m)
    (g : X →ᵇ ℝ) :
    evalBCF (baireMeasureBarycenter ρ hB) g =
      @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) ρ (fun m : S ↦ evalBCF m.1 g) :=
  baireSignedIntegral_baireMeasureBarycenter ρ hB
    (⟨g, g.continuous⟩ : C(X, ℝ)).measurable_baire
    fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x

/-- Norm bound $\|\hat\rho\| \le \int B\, d\rho$ for `baireMeasureBarycenter`. -/
theorem radonNorm_baireMeasureBarycenter_le {S : Set (WeakSignedMeasure X)}
    (ρ : @Measure S (TauCeti.baire S))
    (hB : ∃ B : S → ℝ, @Integrable ℝ _ _ S (TauCeti.baire S) B ρ ∧
      ∀ m : S, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m)
    {B : S → ℝ} (hB_int : @Integrable ℝ _ _ S (TauCeti.baire S) B ρ)
    (hB_le : ∀ m : S,
      @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m) :
    @SignedMeasure.radonNorm X (TauCeti.baire X)
        (toSignedMeasureEquiv X (baireMeasureBarycenter ρ hB)) ≤
      @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) ρ B := by
  let _ : MeasurableSpace S := TauCeti.baire S
  refine (isLUB_evalBCF_unitBall _).2 ?_
  rintro y ⟨h, hh, rfl⟩
  rw [evalBCF_baireMeasureBarycenter]
  have hnorm_h : ‖h‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr
    fun x ↦ by rw [Real.norm_eq_abs, abs_le]; exact hh x
  have hpt_le : ∀ m : S, evalBCF m.1 h ≤ B m := fun m ↦ by
    have h1 : |evalBCF m.1 h| ≤
        @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) * ‖h‖ :=
      abs_baireSignedIntegral_le (toSignedMeasureEquiv X m.1) h
    have h2 : @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) * ‖h‖ ≤
        @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) * 1 :=
      mul_le_mul_of_nonneg_left hnorm_h (@SignedMeasure.radonNorm_nonneg X (TauCeti.baire X) _)
    have h3 := hB_le m
    have h4 : evalBCF m.1 h ≤ |evalBCF m.1 h| := le_abs_self _
    linarith
  have hint_h : Integrable (fun m : S ↦ evalBCF m.1 h) ρ :=
    hB_int.mono'
      ((⟨fun m : S ↦ evalBCF m.1 h,
        (continuous_evalBCF h).comp continuous_subtype_val⟩ :
          C(S, ℝ)).measurable_baire.aestronglyMeasurable)
      (ae_of_all _ fun m ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h1 : |evalBCF m.1 h| ≤
            @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) * ‖h‖ :=
          abs_baireSignedIntegral_le (toSignedMeasureEquiv X m.1) h
        have h2 : @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) * ‖h‖ ≤
            @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) * 1 :=
          mul_le_mul_of_nonneg_left hnorm_h (@SignedMeasure.radonNorm_nonneg X (TauCeti.baire X) _)
        have h3 := hB_le m
        have h4 := abs_le.mp h1
        exact ⟨by linarith, by linarith⟩)
  exact integral_mono hint_h hB_int hpt_le

private lemma exists_radonNorm_integrable_of_isCompact {M : Set (WeakSignedMeasure X)}
    (hM : IsCompact M) {ξ : WeakSignedMeasure M} (hξ : ξ ∈ probMeasures M) :
    ∃ B : M → ℝ, @Integrable ℝ _ _ M (TauCeti.baire M) B (nonnegToMeasure hξ.1) ∧
      ∀ m : M, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m := by
  let _ : MeasurableSpace M := TauCeti.baire M
  let _ : IsFiniteMeasure (nonnegToMeasure hξ.1) := isFiniteMeasure_nonnegToMeasure hξ.1
  obtain ⟨C, _, hC⟩ := exists_radonNorm_le_of_isCompact hM
  exact ⟨fun _ ↦ C, integrable_const C, hC⟩

/-- Barycenter $\hat\xi \in \mathcal{M}_s(X)$ of a Baire probability measure
$\xi \in \mathcal{P}(M)$ supported on a weak*-compact subset $M \subseteq \mathcal{M}_s(X)$. -/
noncomputable def baireBarycenter {M : Set (WeakSignedMeasure X)} (hM : IsCompact M)
    {ξ : WeakSignedMeasure M} (hξ : ξ ∈ probMeasures M) : WeakSignedMeasure X :=
  baireMeasureBarycenter (nonnegToMeasure hξ.1) (exists_radonNorm_integrable_of_isCompact hM hξ)

/-- Setwise evaluation of `baireBarycenter` on any Baire set $E \subseteq X$. -/
theorem baireBarycenter_apply {M : Set (WeakSignedMeasure X)} (hM : IsCompact M)
    {ξ : WeakSignedMeasure M} (hξ : ξ ∈ probMeasures M) {E : Set X}
    (hE : MeasurableSet[TauCeti.baire X] E) :
    (toSignedMeasureEquiv X (baireBarycenter hM hξ)) E =
      @MeasureTheory.integral M ℝ _ _ (TauCeti.baire M) (nonnegToMeasure hξ.1)
        (fun m : M ↦ (toSignedMeasureEquiv X m.1) E) :=
  baireMeasureBarycenter_apply (nonnegToMeasure hξ.1)
    (exists_radonNorm_integrable_of_isCompact hM hξ) hE

/-- Weak* evaluation of `baireBarycenter` on bounded continuous functions:
$\hat\xi(g) = \int_M m(g)\, d\xi(m)$. -/
@[simp]
theorem evalBCF_baireBarycenter {M : Set (WeakSignedMeasure X)} (hM : IsCompact M)
    {ξ : WeakSignedMeasure M} (hξ : ξ ∈ probMeasures M) (g : X →ᵇ ℝ) :
    evalBCF (baireBarycenter hM hξ) g =
      @MeasureTheory.integral M ℝ _ _ (TauCeti.baire M) (nonnegToMeasure hξ.1)
        (fun m : M ↦ evalBCF m.1 g) :=
  evalBCF_baireMeasureBarycenter (nonnegToMeasure hξ.1)
    (exists_radonNorm_integrable_of_isCompact hM hξ) g

private noncomputable def evalOnCompact {M : Set (WeakSignedMeasure X)} (hM : IsCompact M)
    (g : X →ᵇ ℝ) : M →ᵇ ℝ :=
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM
  BoundedContinuousFunction.mkOfCompact
    ⟨fun m : M ↦ evalBCF m.1 g, (continuous_evalBCF g).comp continuous_subtype_val⟩

private lemma evalBCF_baireBarycenter_eq_evalOnCompact {M : Set (WeakSignedMeasure X)}
    (hM : IsCompact M) {ξ : WeakSignedMeasure M} (hξ : ξ ∈ probMeasures M) (g : X →ᵇ ℝ) :
    evalBCF (baireBarycenter hM hξ) g = evalBCF ξ (evalOnCompact hM g) := by
  rw [evalBCF_baireBarycenter, evalBCF_apply, baireSignedIntegral_def,
    mem_nonnegMeasures_iff_negPart_eq_zero.mp hξ.1, ← nonnegToMeasure_def hξ.1]
  let _ : MeasurableSpace M := TauCeti.baire M
  rw [integral_zero_measure, sub_zero]
  rfl

/-- The barycenter map $\xi \in \mathcal{P}(M) \mapsto \hat\xi \in \mathcal{M}_s(X)$ is
weak*-continuous when $M \subseteq \mathcal{M}_s(X)$ is weak*-compact. -/
theorem continuous_baireBarycenter {M : Set (WeakSignedMeasure X)} (hM : IsCompact M) :
    Continuous (fun p : probMeasures M ↦ baireBarycenter hM p.2) := by
  rw [continuous_weakSignedMeasure_iff]
  intro g
  have heq : (fun p : probMeasures M ↦ evalBCF (baireBarycenter hM p.2) g) =
      fun p : probMeasures M ↦ evalBCF p.1 (evalOnCompact hM g) := by
    ext p; exact evalBCF_baireBarycenter_eq_evalOnCompact hM p.2 g
  rw [heq]
  exact (continuous_evalBCF (evalOnCompact hM g)).comp continuous_subtype_val

/-- For nonempty compact $M \subseteq \mathcal{M}_s(X)$, $\hat\xi(g) \le \max_{\mu \in M} \mu(g)$
for every $g \in C_b(X, \mathbb{R})$ and $\xi \in \mathcal{P}(M)$. -/
theorem exists_mem_evalBCF_baireBarycenter_le {M : Set (WeakSignedMeasure X)} (hM : IsCompact M)
    (hne : M.Nonempty) {ξ : WeakSignedMeasure M} (hξ : ξ ∈ probMeasures M) (g : X →ᵇ ℝ) :
    ∃ μ ∈ M, evalBCF (baireBarycenter hM hξ) g ≤ evalBCF μ g := by
  obtain ⟨μ₀, hμ₀M, hmax⟩ := hM.exists_isMaxOn hne (continuous_evalBCF g).continuousOn
  refine ⟨μ₀, hμ₀M, ?_⟩
  rw [evalBCF_baireBarycenter_eq_evalOnCompact]
  have hle : evalBCF ξ (evalOnCompact hM g) ≤ evalBCF ξ (evalBCF μ₀ g • (1 : M →ᵇ ℝ)) :=
    evalBCF_mono_of_nonneg hξ.1 fun m ↦ by
      change evalBCF m.1 g ≤ evalBCF μ₀ g * 1
      rw [mul_one]
      exact hmax m.2
  have hone : evalBCF ξ (1 : M →ᵇ ℝ) = 1 := by
    change baireSignedIntegral (toSignedMeasureEquiv M ξ) 1 = 1
    rw [baireSignedIntegral_const_one, hξ.2]
  rw [evalBCF_smul_bcf, hone, mul_one] at hle
  exact hle

/-- Hahn–Banach identification of the weak*-closed convex hull of a compact set
$M \subseteq \mathcal{M}_s(X)$ with the set of barycenters of Baire probability measures on $M$. -/
theorem closure_convexHull_eq_baireBarycenter {M : Set (WeakSignedMeasure X)} (hM : IsCompact M) :
    closure (convexHull ℝ M) =
      {μ : WeakSignedMeasure X |
        ∃ (ξ : WeakSignedMeasure M) (hξ : ξ ∈ probMeasures M), baireBarycenter hM hξ = μ} := by
  let Bset : Set (WeakSignedMeasure X) :=
    {μ | ∃ (ξ : WeakSignedMeasure M) (hξ : ξ ∈ probMeasures M), baireBarycenter hM hξ = μ}
  have hM_compactSpace : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have hP_comp : IsCompact (probMeasures M) := isCompact_probMeasures M
  have hP_compactSpace : CompactSpace (probMeasures M) := isCompact_iff_compactSpace.mp hP_comp
  have hB_range : Bset = Set.range (fun p : probMeasures M ↦ baireBarycenter hM p.2) := by
    ext μ; simp [Bset]
  have hB_comp : IsCompact Bset := by
    rw [hB_range]
    exact isCompact_range (continuous_baireBarycenter hM)
  have hB_conv : Convex ℝ Bset := by
    rintro _ ⟨ξ₁, hξ₁, rfl⟩ _ ⟨ξ₂, hξ₂, rfl⟩ a b ha hb hab
    have hcomb : a • ξ₁ + b • ξ₂ ∈ probMeasures M := by
      refine ⟨fun E hE ↦ ?_, ?_⟩
      · change 0 ≤ (a • toSignedMeasureEquiv M ξ₁ + b • toSignedMeasureEquiv M ξ₂) E
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hξ₁.1 E hE)) (mul_nonneg hb (hξ₂.1 E hE))
      · change (a • toSignedMeasureEquiv M ξ₁ + b • toSignedMeasureEquiv M ξ₂) Set.univ = 1
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hξ₁.2, hξ₂.2, mul_one, mul_one, hab]
    refine ⟨a • ξ₁ + b • ξ₂, hcomb, ?_⟩
    apply bairePairing_injective
    ext g
    change evalBCF (baireBarycenter hM hcomb) g =
      evalBCF (a • baireBarycenter hM hξ₁ + b • baireBarycenter hM hξ₂) g
    rw [evalBCF_add, evalBCF_smul, evalBCF_smul, evalBCF_baireBarycenter_eq_evalOnCompact,
      evalBCF_baireBarycenter_eq_evalOnCompact, evalBCF_baireBarycenter_eq_evalOnCompact,
      evalBCF_add, evalBCF_smul, evalBCF_smul]
  have hM_sub_B : M ⊆ Bset := fun μ₀ hμ₀ ↦ by
    let m₀ : M := ⟨μ₀, hμ₀⟩
    let δ : @Measure M (TauCeti.baire M) := @Measure.dirac M (TauCeti.baire M) m₀
    have hδ_prob : @IsProbabilityMeasure M (TauCeti.baire M) δ := by
      let _ : MeasurableSpace M := TauCeti.baire M; infer_instance
    have hδ_fin : @IsFiniteMeasure M (TauCeti.baire M) δ := by
      let _ : MeasurableSpace M := TauCeti.baire M; infer_instance
    have hξ_prob : @ofFiniteBaireMeasure M _ δ hδ_fin ∈ probMeasures M := by
      refine ⟨@ofFiniteBaireMeasure_mem_nonnegMeasures M _ δ hδ_fin, ?_⟩
      change (toSignedMeasureEquiv M (@ofFiniteBaireMeasure M _ δ hδ_fin)) Set.univ = 1
      rw [ofFiniteBaireMeasure_def, LinearEquiv.apply_symm_apply,
        @Measure.toSignedMeasure_apply_measurable M (TauCeti.baire M) δ hδ_fin Set.univ
          (@MeasurableSet.univ M (TauCeti.baire M)),
        measureReal_def, @IsProbabilityMeasure.measure_univ M (TauCeti.baire M) δ hδ_prob]
      simp
    refine ⟨@ofFiniteBaireMeasure M _ δ hδ_fin, hξ_prob, ?_⟩
    apply bairePairing_injective
    ext g
    change evalBCF (baireBarycenter hM hξ_prob) g = evalBCF μ₀ g
    rw [evalBCF_baireBarycenter_eq_evalOnCompact,
      @evalBCF_ofFiniteBaireMeasure M _ δ hδ_fin (evalOnCompact hM g)]
    let _ : MeasurableSpace M := TauCeti.baire M
    rw [MeasureTheory.integral_dirac' (evalOnCompact hM g) m₀
      (⟨evalOnCompact hM g, (evalOnCompact hM g).continuous⟩ :
        C(M, ℝ)).measurable_baire.stronglyMeasurable]
    rfl
  refine Subset.antisymm (closure_minimal (convexHull_min hM_sub_B hB_conv) hB_comp.isClosed) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hM_ne : M.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hset_empty : (Set.univ : Set M) = ∅ :=
      Set.eq_empty_of_forall_notMem fun m ↦ False.elim (Set.notMem_empty m.1 (hempty ▸ m.2))
    have h01 := hξ.2
    rw [hset_empty, VectorMeasure.empty] at h01
    exact zero_ne_one h01
  by_contra hnotmem
  have : LocallyConvexSpace ℝ (WeakSignedMeasure X) :=
    (LinearMap.weakBilin_withSeminorms (bairePairing X)).toLocallyConvexSpace
  obtain ⟨L, u, hL_lt, hL_gt⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ M).closure isClosed_closure hnotmem
  obtain ⟨g, hg⟩ := LinearMap.dualEmbedding_surjective (bairePairing X) L
  have hL_eq : ∀ ν : WeakSignedMeasure X, L ν = evalBCF ν g := fun ν ↦ by
    rw [← hg]; rfl
  obtain ⟨μ₁, hμ₁M, hmax_neg⟩ := exists_mem_evalBCF_baireBarycenter_le hM hM_ne hξ (-g)
  have hμ₁_cl : μ₁ ∈ closure (convexHull ℝ M) := subset_closure (subset_convexHull ℝ M hμ₁M)
  have hu_lt : u < evalBCF μ₁ g := by simpa only [hL_eq] using hL_gt μ₁ hμ₁_cl
  have hlt_u : evalBCF (baireBarycenter hM hξ) g < u := by simpa only [hL_eq] using hL_lt
  have hneg1 : evalBCF (baireBarycenter hM hξ) (-g) = -evalBCF (baireBarycenter hM hξ) g := by
    simpa using evalBCF_smul_bcf (baireBarycenter hM hξ) (-1) g
  have hneg2 : evalBCF μ₁ (-g) = -evalBCF μ₁ g := by
    simpa using evalBCF_smul_bcf μ₁ (-1) g
  linarith

/-- For every weak*-compact set $M \subseteq \mathcal{M}_s(X)$, its weak*-closed convex hull
$\overline{\mathrm{conv}}\, M$ is weak*-compact. -/
theorem isCompact_closure_convexHull_weakSignedMeasure {M : Set (WeakSignedMeasure X)}
    (hM : IsCompact M) :
    IsCompact (closure (convexHull ℝ M)) := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have : CompactSpace (probMeasures M) :=
    isCompact_iff_compactSpace.mp (isCompact_probMeasures M)
  rw [closure_convexHull_eq_baireBarycenter hM]
  have heq : {μ : WeakSignedMeasure X |
      ∃ (ξ : WeakSignedMeasure M) (hξ : ξ ∈ probMeasures M), baireBarycenter hM hξ = μ} =
      Set.range (fun p : probMeasures M ↦ baireBarycenter hM p.2) := by
    ext μ; simp
  rw [heq]
  exact isCompact_range (continuous_baireBarycenter hM)


end Barycenter

end Papers.arxiv_2609_36306

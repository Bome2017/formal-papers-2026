module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
public import Papers.arxiv_2605_02791.TrackingDiffAndRisk

/-!
# Pointwise BV Adjoint State, Measure Equation, and Integration by Parts

This module formalizes the pointwise backward adjoint equation (`eq:dual_adjoint_eq`,
`main.tex:1188-1190`), bounded variation regularity (`main.tex:1212`), Lebesgue–Stieltjes
integration by parts identity (`eq:P_star_y`, `main.tex:1213-1217`), and pointwise adjoint duality
identity (`main.tex:1228`) for `arXiv:2605.02791`.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### Part 2: Pointwise BV Adjoint State $P^\star_t(\theta)$, Measure Equation & IBP -/

section PointwiseAdjoint

variable {Θ : Type*} {n k : ℕ}

private lemma integrable_finset_sum_gen {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- General BV criterion: if `‖f d - f c‖ ≤ μ_tot.real (Ico c d)` for a finite measure `μ_tot`
on `ℝ`, then `f` has bounded variation on `univ`. -/
private lemma boundedVariationOn_of_norm_sub_le_measureReal {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {μ_tot : Measure ℝ} [IsFiniteMeasure μ_tot]
    (hstep : ∀ ⦃c d : ℝ⦄, c ≤ d → ‖f d - f c‖ ≤ μ_tot.real (Ico c d)) :
    BoundedVariationOn f univ := by
  have hle : eVariationOn f univ ≤ μ_tot univ := by
    refine iSup_le fun ⟨m, u, hmono, _⟩ ↦ ?_
    have hdisj : Pairwise (Disjoint on fun i : ℕ ↦ Ico (u i) (u (i + 1))) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have hmid : u (i + 1) ≤ u j := hmono (Nat.succ_le_of_lt hlt)
      linarith [hxi.2, hxj.1]
    have hsum_le : ∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i)) ≤
        ∑ i ∈ Finset.range m, μ_tot (Ico (u i) (u (i + 1))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist, dist_eq_norm]
      have hle_i := hstep (hmono (Nat.le_succ i))
      exact (ENNReal.ofReal_le_ofReal hle_i).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top μ_tot _))
    refine hsum_le.trans ?_
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun _ _ ↦ measurableSet_Ico)]
    exact measure_mono (subset_univ _)
  exact ne_of_lt (lt_of_le_of_lt hle (measure_lt_top μ_tot univ))

/-- Clamped inverse fundamental matrix $t \mapsto (M_u^\theta(\mathrm{clamp}_{[0, T]}(t)))^\top$
defined globally on $\mathbb{R}$, constant outside $[0, T]$. -/
def fundMatInvAdjClamped (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) :
    StateVec n →L[ℝ] StateVec n :=
  ContinuousLinearMap.adjoint (fundMatInv T F x₀ u θ (max 0 (min t T)))

/-- Definitional unfolding of `fundMatInvAdjClamped`. -/
theorem fundMatInvAdjClamped_apply (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) :
    fundMatInvAdjClamped T F x₀ u θ t =
      ContinuousLinearMap.adjoint (fundMatInv T F x₀ u θ (max 0 (min t T))) := by
  rfl

/-- Pointwise adjoint integrand $s \mapsto (M_u^\theta(s))^\top \nabla_x a(s, x_u^\theta(s),
\theta)$
appearing in the variation-of-constants representation of $P_t^\star(\theta)$. -/
def adjointForce (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ℝ → ControlVec k) (θ : Θ) (s : ℝ) : StateVec n :=
  ContinuousLinearMap.adjoint (fundMat T F x₀ u θ s)
    (stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s))

/-- Definitional unfolding of `adjointForce`. -/
theorem adjointForce_apply (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ℝ → ControlVec k) (θ : Θ) (s : ℝ) :
    adjointForce T F x₀ a u θ s =
      ContinuousLinearMap.adjoint (fundMat T F x₀ u θ s)
        (stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)) := by rfl

/-- Tail Radon integral $G^\theta(t) = \int_{[t, \infty) \cap [0, T]} (M_u^\theta(s))^\top
\nabla_x a(s, x_u^\theta(s), \theta)\,d\nu(s)$. -/
def adjointTailIntegral (T : ℝ) (ν : Measure ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : StateVec n :=
  ∫ s in Ici t ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν

/-- Definitional unfolding of `adjointTailIntegral`. -/
theorem adjointTailIntegral_apply (T : ℝ) (ν : Measure ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) :
    adjointTailIntegral T ν F x₀ a u θ t =
      ∫ s in Ici t ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν := by rfl

/-- Explicit pointwise BV adjoint state $P_t^\star(\theta) =
(M_u^\theta(\mathrm{clamp}_{[0, T]}(t))^{-1})^\top
\int_{[t, \infty) \cap [0, T]} (M_u^\theta(s))^\top \nabla_x a(s, x_u^\theta(s), \theta)\,d\nu(s)$
solving the backward measure differential equation (`eq:dual_adjoint_eq`) with $P^\star_{T^+} = 0$.
-/
def pointwiseAdjoint (T : ℝ) (ν : Measure ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) : StateVec n :=
  fundMatInvAdjClamped T F x₀ u θ t (adjointTailIntegral T ν F x₀ a u θ t)

/-- Definitional unfolding of `pointwiseAdjoint`. -/
theorem pointwiseAdjoint_def (T : ℝ) (ν : Measure ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ℝ → ControlVec k) (θ : Θ) (t : ℝ) :
    pointwiseAdjoint T ν F x₀ a u θ t =
      fundMatInvAdjClamped T F x₀ u θ t (adjointTailIntegral T ν F x₀ a u θ t) := by rfl

/-- Vanishing of the pointwise adjoint strictly past the terminal horizon $T$. -/
theorem pointwiseAdjoint_of_gt {T : ℝ} (ν : Measure ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (a : ℝ → StateVec n → Θ → ℝ)
    (u : ℝ → ControlVec k) (θ : Θ) {t : ℝ} (ht : T < t) :
    pointwiseAdjoint T ν F x₀ a u θ t = 0 := by
  have hemp : Ici t ∩ Icc 0 T = ∅ := by
    ext s; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h3; linarith
  simp [pointwiseAdjoint_def, adjointTailIntegral, hemp]

/-- Terminal condition $P^\star_{T^+}(\theta) = 0$ (`eq:dual_adjoint_eq`, `main.tex:1189`). -/
theorem rightLim_pointwiseAdjoint_T {T : ℝ} (ν : Measure ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) (θ : Θ) :
    Function.rightLim (pointwiseAdjoint T ν F x₀ a u θ) T = 0 := by
  have h : Tendsto (pointwiseAdjoint T ν F x₀ a u θ) (𝓝[>] T) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : T < t) ↦
      (pointwiseAdjoint_of_gt ν F x₀ a u θ ht).symm)
  exact rightLim_eq_of_tendsto h

/-- Continuity of the clamped inverse fundamental matrix adjoint on $\mathbb{R}$. -/
theorem continuous_fundMatInvAdjClamped {T q L C L' : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {θ : Θ} (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    Continuous (fundMatInvAdjClamped T F x₀ u θ) := by
  have hclamp : Continuous (fun t : ℝ ↦ max 0 (min t T)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hmem : ∀ t : ℝ, max 0 (min t T) ∈ Icc 0 T := fun t ↦
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hN : Continuous (fun t : ℝ ↦ fundMatInv T F x₀ u θ (max 0 (min t T))) :=
    (continuousOn_fundMatInv (x₀ := x₀) hT hL hθ hs hq u).comp_continuous hclamp hmem
  exact ContinuousLinearMap.adjoint.continuous.comp hN

/-- Continuity of the pointwise adjoint forcing term on $[0, T]$. -/
theorem continuousOn_adjointForce {T q L C L' : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q) :
    ContinuousOn (adjointForce T F x₀ a u θ) (Icc 0 T) := by
  have hM : ContinuousOn (fun s ↦ ContinuousLinearMap.adjoint (fundMat T F x₀ u θ s)) (Icc 0 T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_fundMat (x₀ := x₀) hT hL hθ hs hq u)
  have hX := continuousOn_pointwiseTraj hT x₀ hθ hq u
  have hg : ContinuousOn (fun s ↦ stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s))
      (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hpair : Continuous (fun s : Icc (0 : ℝ) T ↦ (s, pointwiseTraj T F x₀ u θ s.1)) :=
      continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hX)
    have hc := (InnerProductSpace.toDual ℝ (StateVec n)).symm.continuous.comp (hda.comp hpair)
    convert hc using 1
    funext s
    exact stateGrad_def _ _
  exact hM.clm_apply hg

/-- Integrability of the pointwise adjoint forcing term with respect to $\nu$ on $[0, T]$. -/
theorem integrableOn_adjointForce {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q) :
    IntegrableOn (adjointForce T F x₀ a u θ) (Icc 0 T) ν := by
  have hc := continuousOn_adjointForce (x₀ := x₀) hT hL hθ hs hda hq u
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hM s hs)

private lemma fundMatInvAdjClamped_sub_eq_integral {T q L C L' : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {θ : Θ} (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q)
    {c d : ℝ} (hcd : c ≤ d) :
    fundMatInvAdjClamped T F x₀ u θ c - fundMatInvAdjClamped T F x₀ u θ d =
      ∫ r in Icc c d ∩ Icc 0 T,
        (linMatrix T F x₀ u θ r).adjoint.comp (fundMatInvAdjClamped T F x₀ u θ r) ∂volume := by
  set c' := max 0 (min c T); set d' := max 0 (min d T)
  have hc' : c' ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hd' : d' ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcd' : c' ≤ d' := max_le_max_left 0 (min_le_min_right T hcd)
  have hN_int : IntegrableOn (fun r ↦ (fundMatInv T F x₀ u θ r).comp (linMatrix T F x₀ u θ r))
      (Icc 0 T) volume := by
    have hNc := continuousOn_fundMatInv (x₀ := x₀) hT hL hθ hs hq u
    have hA_int : IntegrableOn (linMatrix T F x₀ u θ) (Icc 0 T) volume := by
      have hu := integrableOn_control hq u
      have hsub : ∀ i : Fin k, IntegrableOn (fun r ↦ u r i •
          fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r)) (Icc 0 T) volume := by
        intro i
        have hfc : ContinuousOn (fun r ↦ fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r))
            (Icc 0 T) :=
          (((goodSmoothParam_iff.mp hs).1 i).continuous_fderiv one_ne_zero).comp_continuousOn
            (continuousOn_pointwiseTraj hT x₀ hθ hq u)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
        have hui : IntegrableOn (fun r ↦ u r i) (Icc 0 T) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu
        refine (hui.norm.const_mul (max M 0)).mono'
          (hui.aestronglyMeasurable.smul (hfc.aestronglyMeasurable measurableSet_Icc))
          ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ ?_)
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _)
      have hsum : IntegrableOn (fun r ↦ ∑ i : Fin k, u r i •
          fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r)) (Icc 0 T) volume :=
        integrable_finset_sum_gen Finset.univ _ fun i _ ↦ hsub i
      exact hsum.congr_fun (fun r _ ↦ (linMatrix_apply ..).symm) measurableSet_Icc
    let compL := ContinuousLinearMap.compL ℝ (StateVec n) (StateVec n) (StateVec n)
    exact intOn_clm_apply (compL.continuous.comp_continuousOn hNc) hA_int
  have hsubN : fundMatInv T F x₀ u θ c' - fundMatInv T F x₀ u θ d' =
      ∫ r in c'..d', (fundMatInv T F x₀ u θ r).comp (linMatrix T F x₀ u θ r) := by
    have h1 := fundMatInv_eq_sub_intervalIntegral (x₀ := x₀) hT hL hθ hs hq u c' hc'
    have h2 := fundMatInv_eq_sub_intervalIntegral (x₀ := x₀) hT hL hθ hs hq u d' hd'
    have hi0c : IntervalIntegrable (fun r ↦ (fundMatInv T F x₀ u θ r).comp
        (linMatrix T F x₀ u θ r)) volume 0 c' :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc'.1).mpr
        (hN_int.mono_set (Icc_subset_Icc_right hc'.2))
    have hicd : IntervalIntegrable (fun r ↦ (fundMatInv T F x₀ u θ r).comp
        (linMatrix T F x₀ u θ r)) volume c' d' :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd').mpr
        (hN_int.mono_set (Icc_subset_Icc hc'.1 hd'.2))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi0c hicd
    rw [h1, h2, ← hadd]; abel
  let adjCLM : (StateVec n →L[ℝ] StateVec n) →L[ℝ] (StateVec n →L[ℝ] StateVec n) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec n) (F := StateVec n)).toContinuousLinearMap
  have hadj_map := congrArg adjCLM hsubN
  have hcomm := adjCLM.intervalIntegral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hcd').mpr
      (hN_int.mono_set (Icc_subset_Icc hc'.1 hd'.2)))
  rw [map_sub, ← hcomm] at hadj_map
  change fundMatInvAdjClamped T F x₀ u θ c - fundMatInvAdjClamped T F x₀ u θ d = _
  rw [show fundMatInvAdjClamped T F x₀ u θ c - fundMatInvAdjClamped T F x₀ u θ d =
      adjCLM (fundMatInv T F x₀ u θ c') - adjCLM (fundMatInv T F x₀ u θ d') from rfl,
    hadj_map, intervalIntegral.integral_of_le hcd']
  have hset_oo : Ioo c d ∩ Ioo 0 T = Ioo c' d' := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, c', d', max_lt_iff, lt_max_iff, min_lt_iff,
      lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h3, Or.inl h1⟩, Or.inr ⟨h2, h4⟩⟩
    · rintro ⟨⟨h3, h1 | h1⟩, h2 | ⟨h2a, h2b⟩⟩
      · linarith
      · exact ⟨⟨h1, h2a⟩, ⟨h3, h2b⟩⟩
      · linarith
      · linarith
  have hset_ae : (Icc c d ∩ Icc 0 T : Set ℝ) =ᵐ[volume] Ioc c' d' := by
    calc (Icc c d ∩ Icc 0 T : Set ℝ)
      _ =ᵐ[volume] Ioo c d ∩ Ioo 0 T := Ioo_ae_eq_Icc.symm.inter Ioo_ae_eq_Icc.symm
      _ = Ioo c' d' := hset_oo
      _ =ᵐ[volume] Ioc c' d' := Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set hset_ae.symm]
  refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc) fun r hr ↦ ?_
  have hrI : r ∈ Icc 0 T := hr.2
  have hcl : max 0 (min r T) = r := by rw [min_eq_left hrI.2, max_eq_right hrI.1]
  change ContinuousLinearMap.adjoint ((fundMatInv T F x₀ u θ r).comp (linMatrix T F x₀ u θ r)) = _
  rw [ContinuousLinearMap.adjoint_comp, fundMatInvAdjClamped, hcl]

/-- Pointwise norm bound on $P_t^\star(\theta)$ uniform in $t \in \mathbb{R}$. -/
theorem norm_pointwiseAdjoint_le {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hq : 1 < q) (u : ControlLp T k q) {Bda : ℝ} (hBda0 : 0 ≤ Bda)
    (hBda : ∀ s ∈ Icc 0 T, ‖stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)‖ ≤ Bda)
    (t : ℝ) :
    ‖pointwiseAdjoint T ν F x₀ a u θ t‖ ≤
      Real.exp (2 * L * controlCoordL1 T u) * ν.real (Icc 0 T) * Bda := by
  set E := Real.exp (L * controlCoordL1 T u)
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hcl : max 0 (min t T) ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hN : ‖fundMatInvAdjClamped T F x₀ u θ t‖ ≤ E := by
    rw [fundMatInvAdjClamped, LinearIsometryEquiv.norm_map]
    exact norm_fundMatInv_le (x₀ := x₀) hT hL hθ hs hq u hcl
  have hG : ‖adjointTailIntegral T ν F x₀ a u θ t‖ ≤ ν.real (Icc 0 T) * (E * Bda) := by
    rw [adjointTailIntegral]
    calc ‖∫ s in Ici t ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν‖
      _ ≤ ∫ s in Ici t ∩ Icc 0 T, ‖adjointForce T F x₀ a u θ s‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ici t ∩ Icc 0 T, E * Bda ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ici.inter measurableSet_Icc)] with s hsI
          rw [adjointForce]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul (norm_fundMat_le (x₀ := x₀) hT hL hθ hs hq u hsI.2)
            (hBda s hsI.2) (norm_nonneg _) hE0
      _ = ν.real (Ici t ∩ Icc 0 T) * (E * Bda) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ν.real (Icc 0 T) * (E * Bda) :=
          mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right) (mul_nonneg hE0 hBda0)
  rw [pointwiseAdjoint_def]
  calc ‖fundMatInvAdjClamped T F x₀ u θ t (adjointTailIntegral T ν F x₀ a u θ t)‖
    _ ≤ ‖fundMatInvAdjClamped T F x₀ u θ t‖ * ‖adjointTailIntegral T ν F x₀ a u θ t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ E * (ν.real (Icc 0 T) * (E * Bda)) :=
        mul_le_mul hN hG (norm_nonneg _) hE0
    _ = Real.exp (2 * L * controlCoordL1 T u) * ν.real (Icc 0 T) * Bda := by
        have hre : E * (ν.real (Icc 0 T) * (E * Bda)) = (E * E) * ν.real (Icc 0 T) * Bda := by ring
        rw [hre]; dsimp only [E]; rw [← Real.exp_add]; ring_nf

/-- Increment bound for the pointwise adjoint $P_t^\star(\theta)$ over $[c, d)$. -/
theorem norm_pointwiseAdjoint_sub_le {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q) {Bda : ℝ} (hBda0 : 0 ≤ Bda)
    (hBda : ∀ s ∈ Icc 0 T, ‖stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)‖ ≤ Bda)
    {c d : ℝ} (hcd : c ≤ d) :
    ‖pointwiseAdjoint T ν F x₀ a u θ d - pointwiseAdjoint T ν F x₀ a u θ c‖ ≤
      (Real.exp (2 * L * controlCoordL1 T u) * Bda) *
        (L * ν.real (Icc 0 T) * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume +
          ν.real (Ico c d ∩ Icc 0 T)) := by
  have hg_int := integrableOn_adjointForce (ν := ν) (x₀ := x₀) hT hL hθ hs hda hq u
  set E := Real.exp (L * controlCoordL1 T u)
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  set N := fundMatInvAdjClamped T F x₀ u θ
  set G := adjointTailIntegral T ν F x₀ a u θ
  have hN_le (t : ℝ) : ‖N t‖ ≤ E := by
    rw [show N t = ContinuousLinearMap.adjoint (fundMatInv T F x₀ u θ (max 0 (min t T))) from rfl,
      LinearIsometryEquiv.norm_map]
    exact norm_fundMatInv_le (x₀ := x₀) hT hL hθ hs hq u
      ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hG_le (t : ℝ) : ‖G t‖ ≤ ν.real (Icc 0 T) * (E * Bda) := by
    calc ‖∫ s in Ici t ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν‖
      _ ≤ ∫ s in Ici t ∩ Icc 0 T, ‖adjointForce T F x₀ a u θ s‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ici t ∩ Icc 0 T, E * Bda ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ici.inter measurableSet_Icc)] with s hsI
          rw [adjointForce]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul (norm_fundMat_le (x₀ := x₀) hT hL hθ hs hq u hsI.2)
            (hBda s hsI.2) (norm_nonneg _) hE0
      _ = ν.real (Ici t ∩ Icc 0 T) * (E * Bda) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ν.real (Icc 0 T) * (E * Bda) :=
          mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right) (mul_nonneg hE0 hBda0)
  have hsplit : N d (G d) - N c (G c) = (N d - N c) (G d) + N c (G d - G c) := by
    simp only [sub_apply, map_sub]; abel
  have hNdiff : ‖N d - N c‖ ≤ L * E * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume := by
    rw [norm_sub_rev, fundMatInvAdjClamped_sub_eq_integral hT hL hθ hs hq u hcd]
    have hset_ae : (Icc c d ∩ Icc 0 T : Set ℝ) =ᵐ[volume] Ico c d ∩ Icc 0 T :=
      Ico_ae_eq_Icc.symm.inter (Ioo_ae_eq_Icc.symm.trans Ioo_ae_eq_Icc)
    rw [setIntegral_congr_set hset_ae]
    have hint_u : IntegrableOn (fun r ↦ ∑ i : Fin k, |u r i|) (Ico c d ∩ Icc 0 T) volume :=
      (integrableOn_control_coord hq u).mono_set inter_subset_right
    calc ‖∫ r in Ico c d ∩ Icc 0 T,
            (linMatrix T F x₀ u θ r).adjoint.comp (N r) ∂volume‖
      _ ≤ ∫ r in Ico c d ∩ Icc 0 T,
            ‖(linMatrix T F x₀ u θ r).adjoint.comp (N r)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ico c d ∩ Icc 0 T, (L * E) * ∑ i : Fin k, |u r i| ∂volume := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_u.const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Icc)] with r hr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          have hlin : ‖linMatrix T F x₀ u θ r‖ ≤ L * ∑ i : Fin k, |u r i| := by
            rw [linMatrix_apply]
            exact norm_sum_smul_le Finset.univ (fun i ↦ u r i)
              (fun i ↦ fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r))
              fun i _ ↦ hθ.norm_fderiv_le hL i _
          calc ‖linMatrix T F x₀ u θ r‖ * ‖N r‖
            _ ≤ (L * ∑ i : Fin k, |u r i|) * E :=
                mul_le_mul hlin (hN_le r) (norm_nonneg _) (mul_nonneg hL
                  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            _ = L * E * ∑ i : Fin k, |u r i| := by ring
      _ = L * E * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume :=
          integral_const_mul _ _
  have hGdiff : ‖G d - G c‖ ≤ ν.real (Ico c d ∩ Icc 0 T) * (E * Bda) := by
    have hunion : Ici c ∩ Icc 0 T = (Ico c d ∩ Icc 0 T) ∪ (Ici d ∩ Icc 0 T) := by
      ext s; simp only [mem_inter_iff, mem_union, mem_Ici, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨hsc, hsT⟩
        rcases lt_or_ge s d with hlt | hge
        · exact Or.inl ⟨⟨hsc, hlt⟩, hsT⟩
        · exact Or.inr ⟨hge, hsT⟩
      · rintro (⟨⟨hsc, _⟩, hsT⟩ | ⟨hsd, hsT⟩)
        · exact ⟨hsc, hsT⟩
        · exact ⟨hcd.trans hsd, hsT⟩
    have hdisj : Disjoint (Ico c d ∩ Icc 0 T) (Ici d ∩ Icc 0 T) := by
      rw [Set.disjoint_left]
      rintro s ⟨⟨_, hlt⟩, _⟩ ⟨hge, _⟩
      exact not_le_of_gt hlt (mem_Ici.mp hge)
    have hG_add : G c = (∫ s in Ico c d ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν) + G d := by
      dsimp only [G, adjointTailIntegral]
      rw [hunion, setIntegral_union hdisj (measurableSet_Ici.inter measurableSet_Icc)
        (hg_int.mono_set inter_subset_right) (hg_int.mono_set inter_subset_right)]
    have hsub : G d - G c = - ∫ s in Ico c d ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν := by
      rw [hG_add]; abel
    rw [hsub, norm_neg]
    calc ‖∫ s in Ico c d ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν‖
      _ ≤ ∫ s in Ico c d ∩ Icc 0 T, ‖adjointForce T F x₀ a u θ s‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ico c d ∩ Icc 0 T, E * Bda ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Icc)] with s hsI
          rw [adjointForce]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul (norm_fundMat_le (x₀ := x₀) hT hL hθ hs hq u hsI.2)
            (hBda s hsI.2) (norm_nonneg _) hE0
      _ = ν.real (Ico c d ∩ Icc 0 T) * (E * Bda) := by rw [setIntegral_const, smul_eq_mul]
  rw [pointwiseAdjoint_def, pointwiseAdjoint_def, hsplit]
  have h1 : ‖(N d - N c) (G d)‖ ≤
      (L * E * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume) *
        (ν.real (Icc 0 T) * (E * Bda)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hNdiff (hG_le d) (norm_nonneg _) (by positivity))
  have h2 : ‖N c (G d - G c)‖ ≤ E * (ν.real (Ico c d ∩ Icc 0 T) * (E * Bda)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hN_le c) hGdiff (norm_nonneg _) hE0)
  have hE2 : E * E = Real.exp (2 * L * controlCoordL1 T u) := by
    dsimp only [E]; rw [← Real.exp_add]; ring_nf
  calc ‖(N d - N c) (G d) + N c (G d - G c)‖
    _ ≤ ‖(N d - N c) (G d)‖ + ‖N c (G d - G c)‖ := norm_add_le _ _
    _ ≤ (L * E * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume) *
          (ν.real (Icc 0 T) * (E * Bda)) +
        E * (ν.real (Ico c d ∩ Icc 0 T) * (E * Bda)) := add_le_add h1 h2
    _ = (E * E * Bda) *
          (L * ν.real (Icc 0 T) * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume +
            ν.real (Ico c d ∩ Icc 0 T)) := by ring
    _ = (Real.exp (2 * L * controlCoordL1 T u) * Bda) *
          (L * ν.real (Icc 0 T) * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume +
            ν.real (Ico c d ∩ Icc 0 T)) := by rw [hE2]

/-- Bounded variation criterion for functions controlled by $\sum_i |u_i|\,dt + d\nu$. -/
theorem boundedVariationOn_of_coord_and_nu {E : Type*} [NormedAddCommGroup E]
    {T q L : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] (hL : 0 ≤ L) (hq : 1 < q)
    (u : ControlLp T k q) {M : ℝ} (hM : 0 ≤ M) {f : ℝ → E}
    (hstep : ∀ ⦃c d : ℝ⦄, c ≤ d →
      ‖f d - f c‖ ≤ M * (L * ν.real (Icc 0 T) *
        ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume + ν.real (Ico c d ∩ Icc 0 T))) :
    BoundedVariationOn f univ := by
  let w : ℝ → ℝ := fun r ↦ M * L * ν.real (Icc 0 T) * ∑ i : Fin k, |u r i|
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦
    mul_nonneg (mul_nonneg (mul_nonneg hM hL) measureReal_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hw_int : Integrable w (timeMeasure T) :=
    (integrableOn_control_coord hq u).const_mul _
  let μ₁ : Measure ℝ := (timeMeasure T).withDensity (fun r ↦ ENNReal.ofReal (w r))
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw_nn)).mp hw_int.hasFiniteIntegral
  let μ₂ : Measure ℝ := ENNReal.ofReal M • (ν.restrict (Icc 0 T))
  have hμ₂_fin : IsFiniteMeasure μ₂ := by
    constructor
    simp only [μ₂, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let μ_tot : Measure ℝ := μ₁ + μ₂
  have _ : IsFiniteMeasure μ_tot := ⟨by
    simp only [μ_tot, add_apply]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩
  refine boundedVariationOn_of_norm_sub_le_measureReal (μ_tot := μ_tot) fun c d hcd ↦ ?_
  have hμ₁_val : μ₁.real (Ico c d) =
      M * L * ν.real (Icc 0 T) * ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume := by
    rw [Measure.real, withDensity_apply _ measurableSet_Ico,
      ← ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn (Eventually.of_forall hw_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun r _ ↦ hw_nn r),
      Measure.restrict_restrict measurableSet_Ico]
    change ∫ r in Ico c d ∩ Icc 0 T,
      (M * L * ν.real (Icc 0 T)) * ∑ i : Fin k, |u r i| ∂volume = _
    rw [integral_const_mul]
  have hμ₂_val : μ₂.real (Ico c d) = M * ν.real (Ico c d ∩ Icc 0 T) := by
    simp only [μ₂, Measure.real, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  have htot : μ_tot.real (Ico c d) = μ₁.real (Ico c d) + μ₂.real (Ico c d) := by
    simp only [μ_tot, Measure.real, add_apply,
      ENNReal.toReal_add (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)]
  rw [htot, hμ₁_val, hμ₂_val]
  exact (hstep hcd).trans_eq (by ring)

/-- Bounded variation on $\mathbb{R}$ of the pointwise adjoint trajectory $t \mapsto P_t^\star(
\theta)$ (`main.tex:1212`). -/
theorem boundedVariationOn_pointwiseAdjoint {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q) :
    BoundedVariationOn (pointwiseAdjoint T ν F x₀ a u θ) univ := by
  have hg_cont : ContinuousOn (fun s ↦ stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s))
      (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := (InnerProductSpace.toDual ℝ (StateVec n)).symm.continuous.comp
      (hda.comp (continuous_id.prodMk
        (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pointwiseTraj hT x₀ hθ hq u))))
    convert hc using 1
    funext s
    exact stateGrad_def _ _
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set Bda := max B 0
  have hBda0 : 0 ≤ Bda := le_max_right B 0
  refine boundedVariationOn_of_coord_and_nu hL hq u (by positivity) fun c d hcd ↦
    norm_pointwiseAdjoint_sub_le hT hL hθ hs hda hq u hBda0
      (fun s hsI ↦ (hB s hsI).trans (le_max_left B 0)) hcd

/-- Left-continuity of the tail Radon integral $G^\theta(t)$ at every $c \in \mathbb{R}$. -/
theorem tendsto_adjointTailIntegral_left {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q) (c : ℝ) :
    Tendsto (adjointTailIntegral T ν F x₀ a u θ) (𝓝[<] c)
      (𝓝 (adjointTailIntegral T ν F x₀ a u θ c)) := by
  have hg_int := integrableOn_adjointForce (ν := ν) (x₀ := x₀) hT hL hθ hs hda hq u
  set g := adjointForce T F x₀ a u θ
  have hrew (t : ℝ) : adjointTailIntegral T ν F x₀ a u θ t =
      ∫ s in Icc 0 T, (Ici t).indicator g s ∂ν := by
    rw [adjointTailIntegral, ← Measure.restrict_restrict measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
  rw [show adjointTailIntegral T ν F x₀ a u θ =
      fun t ↦ ∫ s in Icc 0 T, (Ici t).indicator g s ∂ν from funext hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
    (Eventually.of_forall fun t ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ by
      by_cases hst : s ∈ Ici t
      · simp [Set.indicator_of_mem hst]
      · simp [Set.indicator_of_notMem hst])
    hg_int.norm (Eventually.of_forall fun s ↦ ?_)
  by_cases hsc : c ≤ s
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < c)
    rw [Set.indicator_of_mem (mem_Ici.mpr (ht.le.trans hsc)),
      Set.indicator_of_mem (mem_Ici.mpr hsc)]
  · push Not at hsc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hsc] with t ht
    rw [Set.indicator_of_notMem (show s ∉ Ici t from not_le.mpr ht.1),
      Set.indicator_of_notMem (show s ∉ Ici c from not_le.mpr hsc)]

private lemma tendsto_adjointTailIntegral_right {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q) (d : ℝ) :
    Tendsto (adjointTailIntegral T ν F x₀ a u θ) (𝓝[>] d)
      (𝓝 (∫ s in Ioi d ∩ Icc 0 T, adjointForce T F x₀ a u θ s ∂ν)) := by
  have hg_int := integrableOn_adjointForce (ν := ν) (x₀ := x₀) hT hL hθ hs hda hq u
  set g := adjointForce T F x₀ a u θ
  have hrew (t : ℝ) : adjointTailIntegral T ν F x₀ a u θ t =
      ∫ s in Icc 0 T, (Ici t).indicator g s ∂ν := by
    rw [adjointTailIntegral, ← Measure.restrict_restrict measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
  have hrew_lim : ∫ s in Ioi d ∩ Icc 0 T, g s ∂ν =
      ∫ s in Icc 0 T, (Ioi d).indicator g s ∂ν := by
    rw [← Measure.restrict_restrict measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [show adjointTailIntegral T ν F x₀ a u θ =
      fun t ↦ ∫ s in Icc 0 T, (Ici t).indicator g s ∂ν from funext hrew, hrew_lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
    (Eventually.of_forall fun t ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ by
      by_cases hst : s ∈ Ici t
      · simp [Set.indicator_of_mem hst]
      · simp [Set.indicator_of_notMem hst])
    hg_int.norm (Eventually.of_forall fun s ↦ ?_)
  by_cases hsd : d < s
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hsd] with t ht
    rw [Set.indicator_of_mem (mem_Ici.mpr ht.2.le), Set.indicator_of_mem (mem_Ioi.mpr hsd)]
  · push Not at hsd
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : d < t)
    rw [Set.indicator_of_notMem (show s ∉ Ici t from not_le.mpr (hsd.trans_lt ht)),
      Set.indicator_of_notMem (show s ∉ Ioi d from not_lt.mpr hsd)]

/-- **Measure-sense backward linear adjoint equation** (`eq:dual_adjoint_eq`, `main.tex:1188-1190`):
for every closed interval $[c, d] \subseteq \mathbb{R}$,
$$-\,dP^\star(\theta)([c, d]) =
  \int_{[c, d] \cap [0, T]} \left(\sum_{i=1}^k u_i(r) \nabla_x F_i^\theta(x_u^\theta(r))\right)^\top
    P_r^\star(\theta)\,dr
  + \int_{[c, d] \cap [0, T]} \nabla_x a(s, x_u^\theta(s), \theta)\,d\nu(s).$$ -/
theorem adjoint_vectorMeasure_Icc {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u : ControlLp T k q)
    (hP : BoundedVariationOn (pointwiseAdjoint T ν F x₀ a u θ) univ)
    {c d : ℝ} (hcd : c ≤ d) :
    -(hP.vectorMeasure (Icc c d)) =
      (∫ r in Icc c d ∩ Icc 0 T,
        (linMatrix T F x₀ u θ r).adjoint (pointwiseAdjoint T ν F x₀ a u θ r) ∂volume) +
      ∫ s in Icc c d ∩ Icc 0 T,
        stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s) ∂ν := by
  have hg_int := integrableOn_adjointForce (ν := ν) (x₀ := x₀) hT hL hθ hs hda hq u
  set N := fundMatInvAdjClamped T F x₀ u θ
  set g := adjointForce T F x₀ a u θ
  set G := adjointTailIntegral T ν F x₀ a u θ
  have hN_cont : Continuous N := continuous_fundMatInvAdjClamped hT hL hθ hs hq u
  have hleft : Function.leftLim (pointwiseAdjoint T ν F x₀ a u θ) c = N c (G c) := by
    have ht : Tendsto (pointwiseAdjoint T ν F x₀ a u θ) (𝓝[<] c) (𝓝 (N c (G c))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (N c, G c)).comp
        ((hN_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
          (tendsto_adjointTailIntegral_left (ν := ν) hT hL hθ hs hda hq u c))
    exact leftLim_eq_of_tendsto ht
  have hright : Function.rightLim (pointwiseAdjoint T ν F x₀ a u θ) d =
      N d (∫ s in Ioi d ∩ Icc 0 T, g s ∂ν) := by
    have ht : Tendsto (pointwiseAdjoint T ν F x₀ a u θ) (𝓝[>] d)
        (𝓝 (N d (∫ s in Ioi d ∩ Icc 0 T, g s ∂ν))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto
        (N d, ∫ s in Ioi d ∩ Icc 0 T, g s ∂ν)).comp
        ((hN_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
          (tendsto_adjointTailIntegral_right (ν := ν) hT hL hθ hs hda hq u d))
    exact rightLim_eq_of_tendsto ht
  rw [hP.vectorMeasure_Icc hcd, neg_sub, hleft, hright]
  have hunion : Ici c ∩ Icc 0 T = (Icc c d ∩ Icc 0 T) ∪ (Ioi d ∩ Icc 0 T) := by
    ext s; simp only [mem_inter_iff, mem_union, mem_Ici, mem_Icc, mem_Ioi]
    constructor
    · rintro ⟨hsc, hsT⟩
      rcases le_or_gt s d with hle | hgt
      · exact Or.inl ⟨⟨hsc, hle⟩, hsT⟩
      · exact Or.inr ⟨hgt, hsT⟩
    · rintro (⟨⟨hsc, _⟩, hsT⟩ | ⟨hgt, hsT⟩)
      · exact ⟨hsc, hsT⟩
      · exact ⟨hcd.trans hgt.le, hsT⟩
  have hdisj : Disjoint (Icc c d ∩ Icc 0 T) (Ioi d ∩ Icc 0 T) := by
    rw [Set.disjoint_left]
    rintro s ⟨⟨_, hle⟩, _⟩ ⟨hgt, _⟩
    exact not_lt_of_ge hle (mem_Ioi.mp hgt)
  have hG_split : G c =
      (∫ s in Icc c d ∩ Icc 0 T, g s ∂ν) + ∫ s in Ioi d ∩ Icc 0 T, g s ∂ν := by
    dsimp only [G, adjointTailIntegral]
    rw [hunion, setIntegral_union hdisj (measurableSet_Ioi.inter measurableSet_Icc)
      (hg_int.mono_set inter_subset_right) (hg_int.mono_set inter_subset_right)]
  -- Express `N c (G c) - N d (∫_{Ioi d} g)` as `N c (∫_{Icc c d} g) + (N c - N d) (∫_{Ioi d} g)`.
  have hstep1 : N c (G c) - N d (∫ s in Ioi d ∩ Icc 0 T, g s ∂ν) =
      N c (∫ s in Icc c d ∩ Icc 0 T, g s ∂ν) +
        (N c - N d) (∫ s in Ioi d ∩ Icc 0 T, g s ∂ν) := by
    rw [hG_split, map_add, sub_apply]; abel
  rw [hstep1]
  -- Prepare joint integrability of `K r s := (A r)ᵀ (N r (g s))` on the product.
  let μ_r : Measure ℝ := volume.restrict (Icc c d ∩ Icc 0 T)
  let μ_s : Measure ℝ := ν.restrict (Ici c ∩ Icc 0 T)
  let B_op (r : ℝ) : StateVec n →L[ℝ] StateVec n :=
    (linMatrix T F x₀ u θ r).adjoint.comp (N r)
  have hB_int : Integrable B_op μ_r := by
    have hA_int : IntegrableOn (linMatrix T F x₀ u θ) (Icc 0 T) volume := by
      have hu := integrableOn_control hq u
      have hsub : ∀ i : Fin k, IntegrableOn (fun r ↦ u r i •
          fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r)) (Icc 0 T) volume := by
        intro i
        have hfc : ContinuousOn (fun r ↦ fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r))
            (Icc 0 T) :=
          (((goodSmoothParam_iff.mp hs).1 i).continuous_fderiv one_ne_zero).comp_continuousOn
            (continuousOn_pointwiseTraj hT x₀ hθ hq u)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
        have hui : IntegrableOn (fun r ↦ u r i) (Icc 0 T) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu
        refine (hui.norm.const_mul (max M 0)).mono'
          (hui.aestronglyMeasurable.smul (hfc.aestronglyMeasurable measurableSet_Icc))
          ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ ?_)
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _)
      have hsum : IntegrableOn (fun r ↦ ∑ i : Fin k, u r i •
          fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ u θ r)) (Icc 0 T) volume :=
        integrable_finset_sum_gen Finset.univ _ fun i _ ↦ hsub i
      exact hsum.congr_fun (fun r _ ↦ (linMatrix_apply ..).symm) measurableSet_Icc
    have hA_adj : IntegrableOn (fun r ↦ (linMatrix T F x₀ u θ r).adjoint) (Icc 0 T) volume :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := StateVec n)
        (F := StateVec n)).toContinuousLinearMap.integrable_comp hA_int
    let compL := ContinuousLinearMap.compL ℝ (StateVec n) (StateVec n) (StateVec n)
    have hcomp_int := intOn_clm_apply (A := fun r ↦ compL.flip (N r))
      ((compL.flip.continuous.comp hN_cont).continuousOn) hA_adj
    exact hcomp_int.mono_set inter_subset_right
  have hg_s_int : Integrable g μ_s := hg_int.mono_set inter_subset_right
  let K : ℝ → ℝ → StateVec n := fun r s ↦ if r ≤ s then B_op r (g s) else 0
  have hK_int : Integrable (Function.uncurry K) (μ_r.prod μ_s) := by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ B_op p.1 (g p.2)) (μ_r.prod μ_s) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((AEStronglyMeasurable.comp_fst hB_int.aestronglyMeasurable).prodMk
          (AEStronglyMeasurable.comp_snd hg_s_int.aestronglyMeasurable))
    have hle_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      isClosed_le continuous_fst continuous_snd |>.measurableSet
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ_r.prod μ_s) := by
      have heq : Function.uncurry K = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator
          (fun p : ℝ × ℝ ↦ B_op p.1 (g p.2)) := by
        ext ⟨r, s⟩; by_cases h : r ≤ s <;> simp [K, h]
      rw [heq]; exact hprod_meas.indicator hle_set
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖B_op p.1‖ * ‖g p.2‖) (μ_r.prod μ_s) :=
      hB_int.norm.mul_prod hg_s_int.norm
    refine hdom.mono' hK_meas (Eventually.of_forall fun ⟨r, s⟩ ↦ ?_)
    dsimp only [Function.uncurry, K]
    split_ifs
    · exact ContinuousLinearMap.le_opNorm _ _
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  -- Compute the `r`-outer Fubini integral: `∫ r, ∫ s, K r s dμ_s dμ_r = ∫ r, A(r)ᵀ P★(r) dr`.
  have hFub_r : (∫ r, ∫ s, K r s ∂μ_s ∂μ_r) =
      ∫ r in Icc c d ∩ Icc 0 T,
        (linMatrix T F x₀ u θ r).adjoint (pointwiseAdjoint T ν F x₀ a u θ r) ∂volume := by
    refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc) fun r hr ↦ ?_
    have hind : (fun s ↦ K r s) = (Ici r).indicator (fun s ↦ B_op r (g s)) := by
      ext s; by_cases h : r ≤ s <;> simp [K, h]
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici r ∩ (Ici c ∩ Icc 0 T) = Ici r ∩ Icc 0 T := by
      ext s; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hr.1.1.trans h1, h3⟩⟩
    rw [hset, ContinuousLinearMap.integral_comp_comm _ (hg_int.mono_set inter_subset_right)]
    rfl
  -- Compute the `s`-outer Fubini integral on `Icc c d ∩ Icc 0 T` and `Ioi d ∩ Icc 0 T`.
  have hFub_s : (∫ s, ∫ r, K r s ∂μ_r ∂μ_s) =
      (∫ s in Icc c d ∩ Icc 0 T, (N c - N s) (g s) ∂ν) +
        (N c - N d) (∫ s in Ioi d ∩ Icc 0 T, g s ∂ν) := by
    have hinner (s : ℝ) (hsI : s ∈ Ici c ∩ Icc 0 T) :
        (∫ r, K r s ∂μ_r) = (N c - N (min s d)) (g s) := by
      have hind : (fun r ↦ K r s) = (Iic s).indicator (fun r ↦ B_op r (g s)) := by
        ext r; by_cases h : r ≤ s <;> simp [K, h]
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hset : Iic s ∩ (Icc c d ∩ Icc 0 T) = Icc c (min s d) ∩ Icc 0 T := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
        tauto
      rw [hset]
      have hB_eval := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.apply ℝ (StateVec n) (g s))
        (IntegrableOn.mono_set (s := Icc c (min s d) ∩ Icc 0 T) hB_int (by
          intro r hr; exact ⟨⟨hr.1.1, hr.1.2.trans (min_le_right s d)⟩, hr.2⟩))
      change ∫ r in Icc c (min s d) ∩ Icc 0 T,
        (ContinuousLinearMap.apply ℝ (StateVec n) (g s)) (B_op r) ∂volume = _
      rw [hB_eval]
      change (∫ r in Icc c (min s d) ∩ Icc 0 T, B_op r ∂volume) (g s) = _
      rw [← fundMatInvAdjClamped_sub_eq_integral hT hL hθ hs hq u (le_min hsI.1 hcd)]
    have hOuter_int : Integrable (fun s ↦ ∫ r, K r s ∂μ_r) μ_s := hK_int.integral_prod_right
    have h1 : (∫ s, ∫ r, K r s ∂μ_r ∂μ_s) =
        (∫ s in Icc c d ∩ Icc 0 T, ∫ r, K r s ∂μ_r ∂ν) +
          ∫ s in Ioi d ∩ Icc 0 T, ∫ r, K r s ∂μ_r ∂ν := by
      dsimp only [μ_s]
      rw [hunion, setIntegral_union hdisj (measurableSet_Ioi.inter measurableSet_Icc)
        (IntegrableOn.mono_set hOuter_int (by rw [hunion]; exact subset_union_left))
        (IntegrableOn.mono_set hOuter_int (by rw [hunion]; exact subset_union_right))]
    rw [h1]
    congr 1
    · refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc) fun s hsI ↦ ?_
      rw [hinner s ⟨hsI.1.1, hsI.2⟩, min_eq_left hsI.1.2]
    · have h2 : (∫ s in Ioi d ∩ Icc 0 T, ∫ r, K r s ∂μ_r ∂ν) =
          ∫ s in Ioi d ∩ Icc 0 T, (N c - N d) (g s) ∂ν := by
        refine setIntegral_congr_fun (measurableSet_Ioi.inter measurableSet_Icc) fun s hsI ↦ ?_
        rw [hinner s ⟨hcd.trans hsI.1.le, hsI.2⟩, min_eq_right hsI.1.le]
      rw [h2, ContinuousLinearMap.integral_comp_comm _ (hg_int.mono_set inter_subset_right)]
  -- Also `N s (g s) = stateGrad (a s · θ) (x(s))` for `s ∈ Icc 0 T` since `M(s) N(s) = id`.
  have hNs_gs : ∀ s ∈ Icc c d ∩ Icc 0 T,
      N s (g s) = stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s) := by
    intro s hsI
    have hcl : max 0 (min s T) = s := by rw [min_eq_left hsI.2.2, max_eq_right hsI.2.1]
    change (fundMatInv T F x₀ u θ (max 0 (min s T))).adjoint
      ((fundMat T F x₀ u θ s).adjoint _) = _
    rw [hcl, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      fundMat_comp_fundMatInv (x₀ := x₀) hT hL hθ hs hq u hsI.2,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hNc_split : N c (∫ s in Icc c d ∩ Icc 0 T, g s ∂ν) =
      (∫ s in Icc c d ∩ Icc 0 T, (N c - N s) (g s) ∂ν) +
        ∫ s in Icc c d ∩ Icc 0 T,
          stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s) ∂ν := by
    have h1 : N c (∫ s in Icc c d ∩ Icc 0 T, g s ∂ν) =
        ∫ s in Icc c d ∩ Icc 0 T, N c (g s) ∂ν :=
      (ContinuousLinearMap.integral_comp_comm _ (hg_int.mono_set inter_subset_right)).symm
    have h2_int : IntegrableOn (fun s ↦ N s (g s)) (Icc c d ∩ Icc 0 T) ν := by
      have hc : ContinuousOn (fun s ↦ N s (g s)) (Icc 0 T) :=
        hN_cont.continuousOn.clm_apply (continuousOn_adjointForce hT hL hθ hs hda hq u)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact IntegrableOn.mono_set
        (Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Icc) M
          ((ae_restrict_mem measurableSet_Icc).mono fun s hsI ↦ hM s hsI))
        inter_subset_right
    have h1_int : IntegrableOn (fun s ↦ N c (g s)) (Icc c d ∩ Icc 0 T) ν :=
      (N c).integrable_comp (hg_int.mono_set inter_subset_right)
    have hsub_int : IntegrableOn (fun s ↦ (N c - N s) (g s)) (Icc c d ∩ Icc 0 T) ν :=
      (h1_int.sub h2_int).congr_fun (fun s _ ↦ by simp [sub_apply])
        (measurableSet_Icc.inter measurableSet_Icc)
    rw [h1, ← setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc) hNs_gs,
      ← integral_add hsub_int h2_int]
    refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Icc) fun s _ ↦ ?_
    simp only [sub_apply, sub_add_cancel]
  have hswap := integral_integral_swap hK_int
  rw [hFub_r, hFub_s] at hswap
  rw [hNc_split, add_right_comm, ← hswap]

/-- **Lebesgue–Stieltjes integration by parts identity** (`eq:P_star_y`, `main.tex:1213-1217`):
direct instantiation of Mathlib's `BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub`
for the BV adjoint $P^\star(\theta)$ and clamped linearized trajectory $y^\theta_{u, \delta u}$,
whose boundary terms vanish because $P^\star_{T^+}(\theta) = 0$ and $y^\theta(0) = 0$. -/
theorem adjoint_lebesgue_stieltjes_ibp {T : ℝ} {ν : Measure ℝ}
    (hT : 0 ≤ T) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (u δu : ℝ → ControlVec k)
    (hP : BoundedVariationOn (pointwiseAdjoint T ν F x₀ a u θ) univ)
    (hy : BoundedVariationOn (fun t ↦ pointwiseLinTraj T F x₀ u δu θ (max 0 (min t T))) univ) :
    ∫ᵛ t in Icc 0 T,
        (fun t ↦ pointwiseLinTraj T F x₀ u δu θ (max 0 (min t T))).leftLim t
        ∂[innerSL ℝ; hP.vectorMeasure] =
      - ∫ᵛ t in Icc 0 T, (pointwiseAdjoint T ν F x₀ a u θ).rightLim t
          ∂[(innerSL ℝ).flip; hy.vectorMeasure] := by
  have hibp := BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub
    (B := innerSL ℝ) hy hP hT
  have hPT : Function.rightLim (pointwiseAdjoint T ν F x₀ a u θ) T = 0 :=
    rightLim_pointwiseAdjoint_T ν F x₀ a u θ
  have hy0 : Function.leftLim (fun t ↦ pointwiseLinTraj T F x₀ u δu θ (max 0 (min t T))) 0 = 0 := by
    have h : Tendsto (fun t ↦ pointwiseLinTraj T F x₀ u δu θ (max 0 (min t T))) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have hmin : min t T = t := min_eq_left (ht.le.trans hT)
      have hmax : max 0 t = 0 := max_eq_left ht.le
      rw [hmin, hmax, pointwiseLinTraj_zero]
    exact leftLim_eq_of_tendsto h
  rw [hPT, hy0, map_zero, map_zero, zero_apply, sub_zero, zero_sub] at hibp
  exact hibp

/-- **Pointwise adjoint duality identity** (`main.tex:1228`):
$$\int_{[0, T]} \langle \nabla_x a(t, x_u^\theta(t), \theta), y_{u, \delta u}^\theta(t) \rangle
  \,d\nu(t)
  = \int_{[0, T]} \left\langle P_t^\star(\theta),
      \sum_{i=1}^k \delta u_i(t) F_i^\theta(x_u^\theta(t)) \right\rangle dt.$$ -/
theorem adjoint_duality_identity {T q L C L' : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hL : 0 ≤ L) {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {a : ℝ → StateVec n → Θ → ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (hda : Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
      fderiv ℝ (fun z ↦ a p.1.1 z θ) p.2))
    (hq : 1 < q) (u δu : ControlLp T k q) :
    ∫ s in Icc 0 T,
        ⟪stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s),
          pointwiseLinTraj T F x₀ u δu θ s⟫_ℝ ∂ν =
      ∫ r in Icc 0 T,
        ⟪pointwiseAdjoint T ν F x₀ a u θ r,
          ∑ i : Fin k, δu r i • F i (pointwiseTraj T F x₀ u θ r) θ⟫_ℝ ∂volume := by
  have hg_int := integrableOn_adjointForce (ν := ν) (x₀ := x₀) hT hL hθ hs hda hq u
  set g := adjointForce T F x₀ a u θ
  set N := fundMatInv T F x₀ u θ
  set b := linForcing T F x₀ u δu θ
  have hNb_int : IntegrableOn (fun r ↦ N r (b r)) (Icc 0 T) volume :=
    intOn_clm_apply (continuousOn_fundMatInv (x₀ := x₀) hT hL hθ hs hq u)
      (integrableOn_linForcing hT x₀ hθ (integrableOn_control hq u) (integrableOn_control hq δu))
  let μ_s : Measure ℝ := ν.restrict (Icc 0 T)
  let μ_r : Measure ℝ := volume.restrict (Icc 0 T)
  let H : ℝ → ℝ → ℝ := fun s r ↦ if r ≤ s then ⟪g s, N r (b r)⟫_ℝ else 0
  have hH_int : Integrable (Function.uncurry H) (μ_s.prod μ_r) := by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪g p.1, N p.2 (b p.2)⟫_ℝ)
        (μ_s.prod μ_r) :=
      continuous_inner.comp_aestronglyMeasurable
        ((AEStronglyMeasurable.comp_fst hg_int.aestronglyMeasurable).prodMk
          (AEStronglyMeasurable.comp_snd hNb_int.aestronglyMeasurable))
    have hle_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ_s.prod μ_r) := by
      have heq : Function.uncurry H = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun p : ℝ × ℝ ↦ ⟪g p.1, N p.2 (b p.2)⟫_ℝ) := by
        ext ⟨s, r⟩; by_cases h : r ≤ s <;> simp [H, h]
      rw [heq]; exact hprod_meas.indicator hle_set
    refine (hg_int.norm.mul_prod hNb_int.norm).mono' hH_meas (Eventually.of_forall fun ⟨s, r⟩ ↦ ?_)
    dsimp only [Function.uncurry, H]
    split_ifs
    · exact norm_inner_le_norm _ _
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hLHS : (∫ s, ∫ r, H s r ∂μ_r ∂μ_s) =
      ∫ s in Icc 0 T,
        ⟪stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s),
          pointwiseLinTraj T F x₀ u δu θ s⟫_ℝ ∂ν := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hsI ↦ ?_
    have hind : (fun r ↦ H s r) = (Iic s).indicator (fun r ↦ ⟪g s, N r (b r)⟫_ℝ) := by
      ext r; by_cases h : r ≤ s <;> simp [H, h]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic s ∩ Icc 0 T = Icc 0 s := by
      ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hsI.2⟩⟩
    rw [hset]
    change ∫ r in Icc 0 s, (innerSL ℝ (g s)) (N r (b r)) ∂volume = _
    rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ (g s))
      (hNb_int.mono_set (Icc_subset_Icc_right hsI.2))]
    change ⟪g s, ∫ r in Icc 0 s, N r (b r) ∂volume⟫_ℝ = _
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsI.1,
      pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u δu hsI,
      show g s = ContinuousLinearMap.adjoint (fundMat T F x₀ u θ s)
        (stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)) from rfl,
      ContinuousLinearMap.adjoint_inner_left]
  have hRHS : (∫ r, ∫ s, H s r ∂μ_s ∂μ_r) =
      ∫ r in Icc 0 T,
        ⟪pointwiseAdjoint T ν F x₀ a u θ r,
          ∑ i : Fin k, δu r i • F i (pointwiseTraj T F x₀ u θ r) θ⟫_ℝ ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hrI ↦ ?_
    have hind : (fun s ↦ H s r) = (Ici r).indicator (fun s ↦ ⟪g s, N r (b r)⟫_ℝ) := by
      ext s; by_cases h : r ≤ s <;> simp [H, h]
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hcomm := ContinuousLinearMap.integral_comp_comm
      ((innerSL ℝ).flip (N r (b r)))
      (hg_int.mono_set (s := Ici r ∩ Icc 0 T) inter_subset_right)
    change ∫ s in Ici r ∩ Icc 0 T, ((innerSL ℝ).flip (N r (b r))) (g s) ∂ν = _
    rw [hcomm]
    change ⟪adjointTailIntegral T ν F x₀ a u θ r, N r (b r)⟫_ℝ = _
    have hcl : max 0 (min r T) = r := by rw [min_eq_left hrI.2, max_eq_right hrI.1]
    rw [pointwiseAdjoint_def, fundMatInvAdjClamped, hcl,
      ContinuousLinearMap.adjoint_inner_left]
    dsimp only [N, b]
    rw [linForcing_apply]
  rw [← hLHS, integral_integral_swap hH_int, hRHS]

end PointwiseAdjoint

end Papers.arxiv_2605_02791

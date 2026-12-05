module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_25427.DysonIntegration
public import Papers.arxiv_2607_25427.InteractionPicture
public import Papers.arxiv_2607_25427.PhysicalModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Dyson Evolution, Theorem 2.1, Auxiliary ODE, and Spin--Boson Regularity

Formalization of componentwise time evolution (`\eqref{eq:component_evolution}`), Theorem 2.1
(`thm_solution`), the reconstruction of `\eqref{eq:NMQSD_reduced}`
(`reconstruct_nmqsd_reduced_of_components`), the auxiliary-state ODE (`\eqref{eq:aux_states}`),
the Schrödinger-picture analytical solution (`\eqref{eq:NMQSD_linear}`), and Assumption 3.1
(`nmqsdRegularity_of_continuousOn` and non-commuting spin--boson instantiations
`spinBoson_expBath_nmqsdRegularity`, `spinBoson_ohmicDiscrete_nmqsdRegularity`,
`exists_thm_solution_witness`) from Zhenning Cai and Quanhui Zhu, *A General First- and
Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`),
proved under standard Lean axioms.

## Main declarations

* `hasDerivAt_dysonInsertedComponent`, `hasDerivAt_dysonComponent`,
  `hasDerivAt_dysonInsertedSolution`, `thm_solution`,
  `reconstruct_nmqsd_reduced_of_components`.
* `hasDerivAt_continuousAuxState`, `schrodingerNmqsdSolution`,
  `schrodingerNmqsdSolution_def`, `schrodingerNmqsdSolution_zero`, `schrodinger_nmqsdSolution`.
* `nmqsdRegularity_of_continuousOn`, `spinBosonHamOp`, `spinBosonHamOp_def`,
  `spinBosonHamOp_isSelfAdjoint`, `spinBosonCouplingOp`, `spinBosonCouplingOp_def`,
  `spinBosonCouplingOp_isSelfAdjoint`, `spinBoson_noncommuting`,
  `spinBoson_expBath_nmqsdRegularity`, `spinBoson_ohmicDiscrete_nmqsdRegularity`,
  `exists_thm_solution_witness`.

## Source correspondence

Sections 2.1, 3.1, 5.1, and Appendix A of `arXiv:2607.25427v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology VolterraCalculus intervalIntegral
open scoped BigOperators ComplexConjugate ENNReal Nat

namespace Papers.arxiv_2607_25427

/-! ### 1. Right-Variable Evolution of the Decoupled Double-Simplex Integral -/

section RightDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma continuousOn_dysonSliceB [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k : ℕ} (σ : Fin k → ℝ) (n m' : ℕ)
    {t T a₀ : ℝ} (ht : t ∈ Ioo 0 T) (ha₀_nn : 0 ≤ a₀) (hσT : ∀ a : Fin k, σ a ∈ Icc 0 T)
    (hσ_Ioo : ∀ u ∈ Ioo a₀ T, ∀ a : Fin k, 0 ≤ σ a ∧ σ a < u) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    ContinuousOn (fun w ↦ ∑ P : Pairing (m' + 1), orderedSimplexIntegral (2 * m' + 1) w
      fun s'' ↦ orderedSimplexIntegral n t fun τ ↦
        dysonIntegrand L α z ψ₀ σ P τ (Fin.snoc s'' w)) (Ioo a₀ T) := by
  have hT := ht.1.le.trans ht.2.le
  obtain ⟨C_L, C_α, C_z, hCL_nn, hCα_nn, hCz_nn, hCL, hCα, hCz⟩ := exists_dyson_bounds hT hL hα hz
  let F_P : Pairing (m' + 1) → (Fin (2 * m' + 2) → ℝ) → H :=
    fun P s' ↦ orderedSimplexIntegral n t fun τ ↦ dysonIntegrand L α z ψ₀ σ P τ s'
  have hsnoc : ∀ {u : ℝ} {s'' : Fin (2 * m' + 1) → ℝ}, u ∈ Ioo a₀ T →
      s'' ∈ orderedSimplex (2 * m' + 1) u →
      (Fin.snoc s'' u : Fin (2 * (m' + 1)) → ℝ) ∈ orderedSimplex (2 * (m' + 1)) T :=
    fun hu hs'' ↦ orderedSimplex_succ_snoc_iff.2 ⟨hs'', ha₀_nn.trans_lt hu.1, hu.2⟩
  refine continuousOn_finsetSum Finset.univ fun P _ u₀ hu₀ ↦ ContinuousAt.continuousWithinAt ?_
  let K_s : Set (Fin (2 * m' + 1) → ℝ) := pi univ fun _ ↦ Icc 0 T
  have hKs_m : MeasurableSet K_s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict K_s) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
  let _ := isFiniteMeasure_orderedSimplex n t
  have hG_eq : ∀ u ∈ Ioo a₀ T, orderedSimplexIntegral (2 * m' + 1) u
      (fun s'' ↦ F_P P (Fin.snoc s'' u)) = ∫ s'', (orderedSimplex (2 * m' + 1) u).indicator
        (fun s'' ↦ F_P P (Fin.snoc s'' u)) s'' ∂(volume.restrict K_s) := fun u hu ↦ by
    rw [orderedSimplexIntegral_def, setIntegral_indicator (measurableSet_orderedSimplex _ u),
      inter_eq_self_of_subset_right ((orderedSimplex_subset_Icc (2 * m' + 1) u).trans
        (pi_mono fun _ _ ↦ Icc_subset_Icc_right hu.2.le))]
  have hev_Ioo : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo a₀ T := eventually_mem_set.2 (Ioo_mem_nhds hu₀.1 hu₀.2)
  rw [ContinuousAt, hG_eq u₀ hu₀]
  refine (tendsto_integral_filter_of_norm_le_const (l := 𝓝 u₀) (hev_Ioo.mono fun u hu ↦ by
      rw [aestronglyMeasurable_indicator_iff (measurableSet_orderedSimplex _ u),
        Measure.restrict_restrict (measurableSet_orderedSimplex _ u),
        inter_eq_self_of_subset_left ((orderedSimplex_subset_Icc (2 * m' + 1) u).trans
          (pi_mono fun _ _ ↦ Icc_subset_Icc_right hu.2.le))]
      refine aestronglyMeasurable_dyson_integral ψ₀ (m := m' + 1) P ht.2.le hL hα hz
        (measurableSet_orderedSimplex _ u) (fun _ ↦ σ)
        (fun s'' ↦ (Fin.snoc s'' u : Fin (2 * (m' + 1)) → ℝ)) continuous_const
        (continuous_snoc_pair.comp (Continuous.prodMk_left u)) (fun _ _ a ↦ hσT a)
        (fun _ hs'' i ↦ mem_Icc_of_simplex le_rfl (hsnoc hu hs'') i)
        (fun _ hs'' ↦ (hsnoc hu hs'').2.2) fun a i ↦ ?_
      rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
      · exact measure_mono_null inter_subset_right ((ext fun _ ↦ by
          simp [Fin.snoc_castSucc, eq_comm] : {s'' : Fin (2 * m' + 1) → ℝ |
            σ a = (Fin.snoc s'' u : Fin (2 * (m' + 1)) → ℝ) j.castSucc} = {s'' | s'' j = σ a}) ▸
          volume_coord_eq_zero' j (σ a))
      · exact measure_mono_null (inter_subset_right.trans fun _ hx ↦
          False.elim ((hσ_Ioo u hu a).2.ne (by simpa using hx))) measure_empty)
    ⟨(C_z ^ n * C_α ^ (m' + 1) * C_L ^ (k + n + 2 * (m' + 1)) * ‖ψ₀‖) * (T ^ n / (n ! : ℝ)),
      hev_Ioo.mono fun u hu ↦ ?_⟩ ?_).congr' (hev_Ioo.mono fun u hu ↦ (hG_eq u hu).symm)
  · filter_upwards [ae_restrict_mem hKs_m] with s'' _
    by_cases hs'' : s'' ∈ orderedSimplex (2 * m' + 1) u
    · rw [indicator_of_mem hs'']
      exact norm_orderedSimplex_dysonIntegrand_le ψ₀ (m := m' + 1) σ P (Fin.snoc s'' u) ht.1.le
        ht.2.le hCL_nn hCα_nn hCz_nn hσT (fun i ↦ mem_Icc_of_simplex le_rfl (hsnoc hu hs'') i)
        (fun _ hP ↦ ((hsnoc hu hs'').2.2 hP).le) hCL hCα hCz
    · rw [indicator_of_notMem hs'', norm_zero]; positivity
  · filter_upwards [ae_restrict_mem hKs_m, ae_avoid_tuple_on (d := 2 * m' + 1) σ K_s,
        ae_avoid_tuple_on (d := 2 * m' + 1) (fun _ : Fin 1 ↦ u₀) K_s] with s'' _ hne_sσ hne_su
    by_cases hs₀ : s'' ∈ orderedSimplex (2 * m' + 1) u₀
    · let S_u : Set ℝ := {u : ℝ | u ∈ Ioo a₀ T ∧ ∀ i, s'' i < u}
      have hSu : S_u ∈ 𝓝 u₀ := Filter.inter_mem (Ioo_mem_nhds hu₀.1 hu₀.2)
        (eventually_all.2 fun i ↦ eventually_gt_nhds (hs₀.2.1 i))
      have hev_b : ∀ᶠ u in 𝓝 u₀, u ∈ S_u := eventually_mem_set.2 hSu
      have hsu : ∀ {u}, u ∈ S_u →
          (Fin.snoc s'' u : Fin (2 * (m' + 1)) → ℝ) ∈ orderedSimplex (2 * (m' + 1)) T :=
        fun hu ↦ hsnoc hu.1 ⟨hs₀.1, hu.2, hs₀.2.2⟩
      have hlim : Tendsto (fun u ↦ F_P P (Fin.snoc s'' u)) (𝓝 u₀)
          (𝓝 (F_P P (Fin.snoc s'' u₀))) := by
        refine tendsto_integral_filter_of_norm_le_const (l := 𝓝 u₀)
          (hev_b.mono fun u hu ↦ aestronglyMeasurable_dyson_tau ψ₀ (m := m' + 1) P ht.2.le hL hα
            hz σ hσT (Fin.snoc s'' u) (fun i ↦ mem_Icc_of_simplex le_rfl (hsu hu) i)
            (hsu hu).2.2.injective (fun _ hP ↦ ((hsu hu).2.2 hP).le)
            (fun a ↦ forall_snoc (fun i ↦ (hne_sσ i a).symm) (hσ_Ioo u hu.1 a).2.ne))
          ⟨C_z ^ n * C_α ^ (m' + 1) * C_L ^ (k + n + 2 * (m' + 1)) * ‖ψ₀‖,
            hev_b.mono fun u hu ↦ ?_⟩ ?_
        · filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex n t)] with τ hτ
          exact norm_dysonIntegrand_le ψ₀ (m := m' + 1) σ P τ (Fin.snoc s'' u) hCL_nn hCα_nn hσT
            (fun j ↦ mem_Icc_of_simplex ht.2.le hτ j)
            (fun i ↦ mem_Icc_of_simplex le_rfl (hsu hu) i) (fun _ hP ↦ ((hsu hu).2.2 hP).le)
            hCL hCα hCz
        · filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex n t),
              ae_avoid_tuple_on (d := n) s'' (orderedSimplex n t),
              ae_avoid_tuple_on (d := n) (fun _ : Fin 1 ↦ u₀) (orderedSimplex n t)]
              with τ hτ hne_τs hne_τu
          refine (continuousWithinAt_dysonIntegrand ψ₀ (m := m' + 1) P S_u (fun _ ↦ σ)
            (fun _ ↦ τ) (fun u ↦ (Fin.snoc s'' u : Fin (2 * (m' + 1)) → ℝ)) u₀ ⟨hu₀, hs₀.2.1⟩
            hL hα hz (fun _ ↦ continuousWithinAt_const) (fun _ ↦ continuousWithinAt_const)
            (Fin.lastCases (by simp only [Fin.snoc_last]; exact continuousWithinAt_id)
              fun _ ↦ by simp only [Fin.snoc_castSucc]; exact continuousWithinAt_const)
            (fun _ _ ↦ hσT) (fun _ _ j ↦ mem_Icc_of_simplex ht.2.le hτ j)
            (fun _ hu i ↦ mem_Icc_of_simplex le_rfl (hsu hu) i)
            (fun _ hu _ hP ↦ ((hsu hu).2.2 hP).le) (hsnoc hu₀ hs₀).2.2.injective
            (fun a ↦ forall_snoc (fun i ↦ (hne_sσ i a).symm) (hσ_Ioo u₀ hu₀ a).2.ne)
            (fun j ↦ forall_snoc (fun i ↦ hne_τs j i) (hne_τu j 0))).tendsto.mono_left
            (le_of_eq (nhdsWithin_eq_nhds.2 hSu).symm)
      rw [indicator_of_mem hs₀]
      exact hlim.congr' ((hev_b.mono fun _ hu ↦ ⟨hs₀.1, hu.2, hs₀.2.2⟩).mono
        fun _ hu ↦ (indicator_of_mem hu _).symm)
    · rw [indicator_of_notMem hs₀]
      have hev_not : ∀ᶠ u in 𝓝 u₀, s'' ∉ orderedSimplex (2 * m' + 1) u := by
        by_cases hbase : (∀ i, 0 < s'' i) ∧ StrictMono s''
        · have hnotlt : ¬ ∀ i, s'' i < u₀ := fun hlt ↦ hs₀ ⟨hbase.1, hlt, hbase.2⟩
          push Not at hnotlt; rcases hnotlt with ⟨i₀, hi₀⟩
          exact (eventually_lt_nhds (lt_of_le_of_ne hi₀ (hne_su i₀ 0).symm)).mono
            fun _ hu hmem ↦ hu.not_gt (hmem.2.1 i₀)
        · exact Eventually.of_forall fun _ hmem ↦ hbase ⟨hmem.1, hmem.2.2⟩
      exact tendsto_const_nhds.congr' (hev_not.mono fun _ hu ↦ (indicator_of_notMem hu _).symm)

private lemma integrableOn_dysonGQ [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k : ℕ} (σ : Fin k → ℝ) (n m' : ℕ) (Q : Pairing m')
    {t T : ℝ} (ht : t ∈ Ioo 0 T) (hσT : ∀ a : Fin k, σ a ∈ Icc 0 T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    IntegrableOn (fun p : ℝ × (Fin (2 * m') → ℝ) ↦ α t p.1 •
        orderedSimplexIntegral n t fun τ ↦ dysonIntegrand L α z ψ₀ (Fin.snoc σ p.1) Q τ p.2)
      (Ioo 0 t ×ˢ orderedSimplex (2 * m') t) (volume.prod volume) := by
  obtain ⟨C_L, C_α, C_z, hCL_nn, hCα_nn, hCz_nn, hCL, hCα, hCz⟩ :=
    exists_dyson_bounds (ht.1.le.trans ht.2.le) hL hα hz
  let S_p := Ioo 0 t ×ˢ orderedSimplex (2 * m') t
  have hSm : MeasurableSet S_p := measurableSet_Ioo.prod (measurableSet_orderedSimplex (2 * m') t)
  have : IsFiniteMeasure ((volume.prod volume).restrict S_p) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (orderedSimplex_subset_Icc
      (2 * m') t)).trans_lt (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top)⟩
  let _ := isFiniteMeasure_orderedSimplex n t
  have hmeas := aestronglyMeasurable_dyson_integral ψ₀ (μ := volume.prod volume) (n := n)
    Q ht.2.le hL hα hz hSm (fun p ↦ Fin.snoc σ p.1) Prod.snd
    (continuous_snoc_pair.comp (continuous_const.prodMk continuous_fst)) continuous_snd
    (fun _ hp ↦ forall_snoc hσT ⟨hp.1.1.le, hp.1.2.le.trans ht.2.le⟩)
    (fun _ hp i ↦ mem_Icc_of_simplex ht.2.le hp.2 i) (fun _ hp ↦ hp.2.2.2)
    (Fin.lastCases (fun i ↦ measure_mono_null inter_subset_right <| (ext fun _ ↦ by
        simp : {p : ℝ × (Fin (2 * m') → ℝ) | (Fin.snoc σ p.1 : Fin (k + 1) → ℝ)
          (Fin.last k) = p.2 i} = {p | p.1 = p.2 i}) ▸ volume_prod_fst_eq_snd i)
      fun b i ↦ measure_mono_null inter_subset_right <| (ext fun _ ↦ by
        simp [eq_comm] : {p : ℝ × (Fin (2 * m') → ℝ) | (Fin.snoc σ p.1 : Fin (k + 1) → ℝ)
          b.castSucc = p.2 i} = {p | p.2 i = σ b}) ▸ volume_prod_snd_coord_eq i (σ b))
  refine Integrable.of_bound (((hα.comp (s := S_p) (continuous_const.prodMk
      continuous_fst).continuousOn fun _ hp ↦ ⟨hp.1.1.le, hp.1.2.le⟩).aestronglyMeasurable
      hSm).smul hmeas) (C_α * ((C_z ^ n * C_α ^ m' * C_L ^ (k + 1 + n + 2 * m') * ‖ψ₀‖) *
        (T ^ n / (n ! : ℝ)))) ?_
  filter_upwards [ae_restrict_mem hSm] with ⟨s, q⟩ ⟨hs, hq⟩
  rw [norm_smul]
  exact mul_le_mul (hCα t s hs.1.le hs.2.le ht.2.le) (norm_orderedSimplex_dysonIntegrand_le ψ₀
    (Fin.snoc σ s) Q q ht.1.le ht.2.le hCL_nn hCα_nn hCz_nn
    (forall_snoc hσT ⟨hs.1.le, hs.2.le.trans ht.2.le⟩) (fun i ↦ mem_Icc_of_simplex ht.2.le hq i)
    (fun _ hQ ↦ (hq.2.2 hQ).le) hCL hCα hCz) (norm_nonneg _) hCα_nn

private lemma orderedSimplex_removeNth_mem {m' : ℕ} {t : ℝ} {s'' : Fin (2 * m' + 1) → ℝ}
    (l : Fin (2 * m' + 1)) (hs'' : s'' ∈ orderedSimplex (2 * m' + 1) t) :
    Fin.removeNth l s'' ∈ orderedSimplex (2 * m') t :=
  ⟨fun _ ↦ hs''.1 _, fun _ ↦ hs''.2.1 _, fun _ _ hab ↦ hs''.2.2 ((Fin.strictMono_succAbove l) hab)⟩

private lemma hasDerivAt_dysonDecoupled_right [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k : ℕ} (σ : Fin k → ℝ) (n m : ℕ)
    {t T : ℝ} (ht : t ∈ Ioo 0 T) (hσ : ∀ a : Fin k, 0 ≤ σ a ∧ σ a < t)
    (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    HasDerivAt (fun v ↦ dysonDecoupled L α z ψ₀ k σ n m t v)
      (-(ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
        dysonInsertedComponentInt L α z ψ₀ (k + 1) (Fin.snoc σ s) (n : ℤ) ((m : ℤ) - 1) t))
      t := by
  cases m with
  | zero =>
    simp only [dysonInsertedComponentInt_of_neg_right _ _ _ _ _ _ _ _
      (by omega : ((0 : ℕ) : ℤ) - 1 < 0), smul_zero, intervalIntegral.integral_zero, map_zero,
      neg_zero]
    exact (hasDerivAt_const t (dysonDecoupled L α z ψ₀ k σ n 0 t t)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ dysonDecoupled_zero_right L α z ψ₀ k σ n t v)
  | succ m' =>
    rw [show (((m' + 1 : ℕ) : ℤ) - 1) = (m' : ℤ) by omega]
    simp_rw [dysonInsertedComponentInt_natCast]
    obtain ⟨C_L, C_α, C_z, hCL_nn, hCα_nn, hCz_nn, hCL, hCα, hCz⟩ :=
      exists_dyson_bounds (ht.1.le.trans ht.2.le) hL hα hz
    have hσT : ∀ a : Fin k, σ a ∈ Icc 0 T := fun a ↦ ⟨(hσ a).1, (hσ a).2.le.trans ht.2.le⟩
    let F_P : Pairing (m' + 1) → (Fin (2 * m' + 2) → ℝ) → H :=
      fun P s' ↦ orderedSimplexIntegral n t fun τ ↦ dysonIntegrand L α z ψ₀ σ P τ s'
    have hF_int : ∀ P v, v ∈ Icc 0 T →
        IntegrableOn (F_P P) (orderedSimplex (2 * (m' + 1)) v) volume := fun P v hv ↦ by
      let _ := isFiniteMeasure_orderedSimplex (2 * (m' + 1)) v
      refine Integrable.of_bound (integrableOn_dysonIntegrand_prod ψ₀ σ P
          ⟨ht.1.le, ht.2.le⟩ hv hL hα hz (n := n)).integral_prod_right.aestronglyMeasurable
        ((C_z ^ n * C_α ^ (m' + 1) * C_L ^ (k + n + 2 * (m' + 1)) * ‖ψ₀‖) *
          (T ^ n / (n ! : ℝ))) ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex (2 * (m' + 1)) v)] with s' hs'
      exact norm_orderedSimplex_dysonIntegrand_le ψ₀ σ P s' ht.1.le ht.2.le hCL_nn hCα_nn hCz_nn
        hσT (fun i ↦ mem_Icc_of_simplex hv.2 hs' i) (fun _ hP ↦ (hs'.2.2 hP).le) hCL hCα hCz
    have hsub := fun P {v} (hv : v ∈ Icc 0 T) ↦
      orderedSimplexIntegral_succ_eq_iterated_of_integrableOn hv.1 (hF_int P v hv)
    let sliceB : ℝ → H := fun w ↦ ∑ P : Pairing (m' + 1),
      orderedSimplexIntegral (2 * m' + 1) w fun s'' ↦ F_P P (Fin.snoc s'' w)
    have hslice_int : ∀ {v : ℝ}, v ∈ Icc 0 T →
        dysonDecoupled L α z ψ₀ k σ n (m' + 1) t v = ∫ w in (0 : ℝ)..v, sliceB w := fun {v} hv ↦ by
      have hsum_eq : (∑ P : Pairing (m' + 1), orderedSimplexIntegral (2 * (m' + 1)) v fun s' ↦
          orderedSimplexIntegral n t fun τ ↦ dysonIntegrand L α z ψ₀ σ P τ s') =
          ∑ P : Pairing (m' + 1), ∫ w in (0 : ℝ)..v,
            orderedSimplexIntegral (2 * m' + 1) w fun y ↦ F_P P (Fin.snoc y w) :=
        Finset.sum_congr rfl fun P _ ↦ (hsub P hv).2
      rw [dysonDecoupled_fubini_eq ψ₀ σ n (m' + 1) ⟨ht.1.le, ht.2.le⟩ hv hL hα hz, hsum_eq,
        ← integral_finsetSum fun P _ ↦ (hsub P hv).1]
    have hsliceB_int : IntervalIntegrable sliceB volume 0 t := by
      rw [show sliceB = ∑ P : Pairing (m' + 1), fun w ↦ orderedSimplexIntegral (2 * m' + 1) w
        fun s'' ↦ F_P P (Fin.snoc s'' w) from funext fun _ ↦ by simp [sliceB]]
      exact IntervalIntegrable.sum Finset.univ fun P _ ↦ (hsub P ⟨ht.1.le, ht.2.le⟩).1
    obtain ⟨a₀, ha₀_nn, ha₀_lt, hσ_Ioo⟩ := exists_strict_lower_bound σ ht hσ
    have hsliceB_c := continuousOn_dysonSliceB ψ₀ σ n m' ht ha₀_nn hσT hσ_Ioo hL hα hz
    refine ((integral_hasDerivAt_right hsliceB_int
      (hsliceB_c.stronglyMeasurableAtFilter isOpen_Ioo t ⟨ha₀_lt, ht.2⟩)
      (hsliceB_c.continuousAt (Ioo_mem_nhds ha₀_lt ht.2))).congr_of_eventuallyEq
      (Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun _ hv ↦ hslice_int hv)).congr_deriv ?_
    let _ := isFiniteMeasure_orderedSimplex n t
    let G_Q : Pairing m' → (Fin (2 * m') → ℝ) → ℝ → H := fun Q q s ↦
      α t s • orderedSimplexIntegral n t fun τ ↦ dysonIntegrand L α z ψ₀ (Fin.snoc σ s) Q τ q
    have hint_G := fun Q ↦ integrableOn_dysonGQ ψ₀ σ n m' Q ht hσT hL hα hz
    have hGQ_fub : ∀ (Q : Pairing m') {s : ℝ},
        orderedSimplexIntegral (2 * m') t (fun q ↦ G_Q Q q s) = α t s •
          orderedSimplexIntegral n t fun τ ↦ (∏ j : Fin n, starRingEnd ℂ (z (τ j))) •
            dysonKernel L α ψ₀ (k + 1) (Fin.snoc σ s) n m' Q t τ := fun Q {s} ↦ by
      dsimp only [G_Q]; rw [orderedSimplexIntegral_def, MeasureTheory.integral_smul,
        ← orderedSimplexIntegral_def, ← dyson_fubini_eq ψ₀ (Fin.snoc σ s) Q
          ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hL hα hz]
    have hterm_l : ∀ Q l, orderedSimplexIntegral (2 * m' + 1) t (fun s'' ↦
        F_P ((pairingSuccEquiv m').symm (l, Q)) (Fin.snoc s'' t)) =
        -(ContinuousLinearMap.adjoint (L t)) (orderedSimplexIntegral (2 * m' + 1) t
          fun s'' ↦ G_Q Q (Fin.removeNth l s'') (s'' l)) := fun Q l ↦ by
      have hint_rhs : IntegrableOn (fun s'' ↦ G_Q Q (Fin.removeNth l s'') (s'' l))
          (orderedSimplex (2 * m' + 1) t) volume :=
        (((volume_preserving_piFinSuccAbove (fun _ : Fin (2 * m' + 1) ↦ ℝ)
          l).integrableOn_comp_preimage (MeasurableEquiv.piFinSuccAbove _ l
          ).measurableEmbedding).2 (hint_G Q)).mono_set fun s'' hs'' ↦
            ⟨⟨hs''.1 l, hs''.2.1 l⟩, orderedSimplex_removeNth_mem l hs''⟩
      rw [clm_orderedSimplexIntegral_comp (ContinuousLinearMap.adjoint (L t)) hint_rhs,
        orderedSimplexIntegral_def, orderedSimplexIntegral_def, ← MeasureTheory.integral_neg]
      refine setIntegral_congr_ae (measurableSet_orderedSimplex (2 * m' + 1) t) ?_
      filter_upwards [ae_avoid_tuple (d := 2 * m' + 1) σ] with s'' hne_σ hs''
      dsimp only [F_P, G_Q]; have hq_m := orderedSimplex_removeNth_mem l hs''
      have hsn_σ := forall_snoc hσT (mem_Icc_of_simplex ht.2.le hs'' l)
      have hint_r : IntegrableOn
          (fun τ ↦ dysonIntegrand L α z ψ₀ (Fin.snoc σ (s'' l)) Q τ (Fin.removeNth l s''))
          (orderedSimplex n t) volume := Integrable.of_bound
        (aestronglyMeasurable_dyson_tau ψ₀ Q ht.2.le hL hα hz (Fin.snoc σ (s'' l)) hsn_σ
          (Fin.removeNth l s'') (fun i ↦ mem_Icc_of_simplex ht.2.le hq_m i) hq_m.2.2.injective
          (fun _ hQ ↦ (hq_m.2.2 hQ).le) (forall_snoc (P := fun x ↦ ∀ i, x ≠ Fin.removeNth l s'' i)
            (fun a i h ↦ hne_σ (l.succAbove i) a h.symm)
            fun i h ↦ hs''.2.2.injective.ne (Fin.succAbove_ne l i) h.symm))
        (C_z ^ n * C_α ^ m' * C_L ^ (k + 1 + n + 2 * m') * ‖ψ₀‖)
        ((ae_restrict_mem (measurableSet_orderedSimplex n t)).mono fun τ hτ ↦
          norm_dysonIntegrand_le ψ₀ (Fin.snoc σ (s'' l)) Q τ (Fin.removeNth l s'') hCL_nn hCα_nn
            hsn_σ (fun j ↦ mem_Icc_of_simplex ht.2.le hτ j)
            (fun i ↦ mem_Icc_of_simplex ht.2.le hq_m i) (fun _ hQ ↦ (hq_m.2.2 hQ).le) hCL hCα hCz)
      rw [(ContinuousLinearMap.adjoint (L t)).map_smul, clm_orderedSimplexIntegral_comp
        (ContinuousLinearMap.adjoint (L t)) hint_r, orderedSimplexIntegral_def,
        orderedSimplexIntegral_def, ← MeasureTheory.integral_smul, ← MeasureTheory.integral_neg]
      refine setIntegral_congr_ae (measurableSet_orderedSimplex n t) ?_
      filter_upwards [ae_avoid_tuple (d := n) s''] with τ hne_τs hτ
      simp only [dysonIntegrand_def]
      have hstep := dysonIntegrand_snoc_pairing_eq (L := L) (α := α) ψ₀ σ l Q hs''.2.2 hs''.2.1
        hτ.2.1 (fun a ↦ (hσ a).2) hne_σ (fun i j h ↦ hne_τs j i h.symm)
      simpa only [smul_smul, smul_neg, map_smul, mul_assoc, mul_left_comm] using
        congrArg ((∏ j : Fin n, starRingEnd ℂ (z (τ j))) • ·) hstep
    have h_int_swap : ∀ Q : Pairing m',
        (∑ l : Fin (2 * m' + 1), orderedSimplexIntegral (2 * m' + 1) t fun s'' ↦
          F_P ((pairingSuccEquiv m').symm (l, Q)) (Fin.snoc s'' t)) =
        -(ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          orderedSimplexIntegral n t fun τ ↦ (∏ j : Fin n, starRingEnd ℂ (z (τ j))) •
            dysonKernel L α ψ₀ (k + 1) (Fin.snoc σ s) n m' Q t τ) := fun Q ↦ by
      rw [Finset.sum_congr rfl fun l _ ↦ hterm_l Q l, Finset.sum_neg_distrib, ← map_sum,
        sum_orderedSimplexIntegral_removeNth_of_integrableOn ht.1.le (hint_G Q)]
      congr 2; exact integral_congr fun _ _ ↦ hGQ_fub Q
    have hint_P_s : ∀ Q : Pairing m', IntervalIntegrable (fun s ↦ α t s •
        orderedSimplexIntegral n t fun τ ↦ (∏ j : Fin n, starRingEnd ℂ (z (τ j))) •
          dysonKernel L α ψ₀ (k + 1) (Fin.snoc σ s) n m' Q t τ) volume 0 t := fun Q ↦
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (by
        simpa only [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] using
          (by simpa [IntegrableOn, ← Measure.prod_restrict] using hint_G Q
            : Integrable _ ((volume.restrict (Ioo 0 t)).prod _)).integral_prod_left)).congr
        fun _ _ ↦ by rw [← orderedSimplexIntegral_def]; exact hGQ_fub Q
    have hsum_P : sliceB t = ∑ Q : Pairing m', ∑ l : Fin (2 * m' + 1), orderedSimplexIntegral
        (2 * m' + 1) t fun s'' ↦ F_P ((pairingSuccEquiv m').symm (l, Q)) (Fin.snoc s'' t) := by
      dsimp only [sliceB]; rw [Fintype.sum_equiv (pairingSuccEquiv m') _ (fun x ↦
        orderedSimplexIntegral (2 * m' + 1) t fun s'' ↦
          F_P ((pairingSuccEquiv m').symm x) (Fin.snoc s'' t)) (fun _ ↦ by simp),
        Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsum_P, Finset.sum_congr rfl fun Q _ ↦ h_int_swap Q, Finset.sum_neg_distrib, ← map_sum,
      ← integral_finsetSum fun Q _ ↦ hint_P_s Q]
    congr 2; exact integral_congr fun _ _ ↦ by
      rw [← Finset.smul_sum, dysonInsertedComponent_eq_kernel]

end RightDerivative

/-! ### 2. Componentwise Evolution, Theorem 2.1, Auxiliary ODE, and Schrödinger Solution -/

section ComponentEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Time evolution of the `k`-inserted `(n, m)` Dyson component (`\eqref{eq:component_evolution}`
with `k` fixed prior insertions `σ_a < t`). -/
theorem hasDerivAt_dysonInsertedComponent [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ)
    {t T : ℝ} (ht : t ∈ Set.Ioo 0 T) (hσ : ∀ a : Fin k, 0 ≤ σ a ∧ σ a < t)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasDerivAt (dysonInsertedComponent L α z ψ₀ k σ n m)
      ((starRingEnd ℂ (z t)) •
        L t (dysonInsertedComponentInt L α z ψ₀ k σ ((n : ℤ) - 1) (m : ℤ) t) -
        (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          dysonInsertedComponentInt L α z ψ₀ (k + 1) (Fin.snoc σ s) (n : ℤ) ((m : ℤ) - 1) t))
      t := by
  have hsum := (tendsto_dysonDecoupled_left ψ₀ σ n m ht (fun a ↦ ⟨(hσ a).1, (hσ a).2.le⟩) hL hα
    hz).add ((hasDerivAt_iff_tendsto_slope_zero (𝕜 := ℝ)).1
      (hasDerivAt_dysonDecoupled_right ψ₀ σ n m ht hσ hL hα hz))
  rw [← sub_eq_add_neg] at hsum
  refine (hasDerivAt_iff_tendsto_slope_zero (𝕜 := ℝ)).2 (hsum.congr fun _ ↦ ?_)
  rw [← smul_add, sub_add_sub_cancel]; simp only [dysonDecoupled_diag_eq]

/-- Componentwise time evolution (`\eqref{eq:component_evolution}`) of `dysonComponent`. -/
theorem hasDerivAt_dysonComponent [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (n m : ℕ)
    {t T : ℝ} (ht : t ∈ Set.Ioo 0 T) (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasDerivAt (dysonComponent L α z ψ₀ n m)
      ((starRingEnd ℂ (z t)) • L t (dysonComponentInt L α z ψ₀ ((n : ℤ) - 1) (m : ℤ) t) -
        (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          dysonInsertedComponentInt L α z ψ₀ 1 (Fin.snoc Fin.elim0 s) (n : ℤ) ((m : ℤ) - 1) t))
      t := by
  simpa only [← dysonComponentInt_def,
    show dysonInsertedComponent L α z ψ₀ 0 Fin.elim0 n m = dysonComponent L α z ψ₀ n m from
      funext fun r ↦ (dysonComponent_eq_inserted L α z ψ₀ n m r).symm] using
    hasDerivAt_dysonInsertedComponent L α z ψ₀ 0 Fin.elim0 n m ht (fun i ↦ Fin.elim0 i) hL hα hz

private lemma hasDerivAt_dysonInsertedSolution_with_sums [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ)
    {t T : ℝ} (ht : t ∈ Set.Ioo 0 T) (hσ : ∀ a : Fin k, 0 ≤ σ a ∧ σ a < t)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasDerivAt (dysonInsertedSolution L α z ψ₀ k σ)
      (stochPropOp L z t (dysonInsertedSolution L α z ψ₀ k σ t) -
        (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          dysonInsertedSolution L α z ψ₀ (k + 1) (Fin.snoc σ s) t))
      t ∧
    (Summable (fun p : ℕ × ℕ ↦ (starRingEnd ℂ (z t)) •
        L t (dysonInsertedComponentInt L α z ψ₀ k σ ((p.1 : ℤ) - 1) (p.2 : ℤ) t)) ∧
      (∑' p : ℕ × ℕ, (starRingEnd ℂ (z t)) •
          L t (dysonInsertedComponentInt L α z ψ₀ k σ ((p.1 : ℤ) - 1) (p.2 : ℤ) t)) =
        stochPropOp L z t (dysonInsertedSolution L α z ψ₀ k σ t)) ∧
    (Summable (fun p : ℕ × ℕ ↦ (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t,
        α t s • dysonInsertedComponentInt L α z ψ₀ (k + 1) (Fin.snoc σ s)
          (p.1 : ℤ) ((p.2 : ℤ) - 1) t)) ∧
      (∑' p : ℕ × ℕ, (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t,
          α t s • dysonInsertedComponentInt L α z ψ₀ (k + 1) (Fin.snoc σ s)
            (p.1 : ℤ) ((p.2 : ℤ) - 1) t)) =
        (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          dysonInsertedSolution L α z ψ₀ (k + 1) (Fin.snoc σ s) t)) := by
  obtain ⟨a₀, ha₀_nn, ha₀_lt, hσ_Ioo⟩ := exists_strict_lower_bound σ ht hσ
  have hT := ht.1.le.trans ht.2.le
  obtain ⟨C_L, C_α, C_z, hCL_nn, hCα_nn, hCz_nn, hCL, hCα, hCz⟩ := exists_dyson_bounds hT hL hα hz
  have hσT : ∀ a : Fin k, σ a ∈ Icc 0 T := fun a ↦ ⟨(hσ a).1, (hσ a).2.le.trans ht.2.le⟩
  let A := C_z * C_L * T; let B := C_α * C_L ^ 2 * T ^ 2 / 2
  let T₁ : ℕ × ℕ → ℝ → H := fun p u ↦ (starRingEnd ℂ (z u)) •
    L u (dysonInsertedComponentInt L α z ψ₀ k σ ((p.1 : ℤ) - 1) (p.2 : ℤ) u)
  let T₂ : ℕ × ℕ → ℝ → H := fun p u ↦ (ContinuousLinearMap.adjoint (L u)) (∫ s in (0 : ℝ)..u,
    α u s • dysonInsertedComponentInt L α z ψ₀ (k + 1) (Fin.snoc σ s) (p.1 : ℤ) ((p.2 : ℤ) - 1) u)
  let M₁ : ℕ × ℕ → ℝ := fun p ↦ match p.1 with
    | 0 => 0
    | n' + 1 => (C_z * C_L * ‖ψ₀‖ * C_L ^ k) * (A ^ n' / (n' ! : ℝ)) * (B ^ p.2 / (p.2 ! : ℝ))
  let M₂ : ℕ × ℕ → ℝ := fun p ↦ match p.2 with
    | 0 => 0
    | m' + 1 =>
      (C_L * C_α * T * ‖ψ₀‖ * C_L ^ (k + 1)) * (A ^ p.1 / (p.1 ! : ℝ)) * (B ^ m' / (m' ! : ℝ))
  have hM₁_sum : Summable M₁ := summable_shift_fst (fun _ ↦ rfl)
    (summable_dyson_majorant (A := A) (B := B) (by positivity) (by positivity) _)
  have hM₂_sum : Summable M₂ := summable_shift_snd (fun _ ↦ rfl)
    (summable_dyson_majorant (A := A) (B := B) (by positivity) (by positivity) _)
  have hα_le : ∀ {u s : ℝ}, 0 ≤ s → s ≤ u → u ≤ T → ∀ n m : ℕ,
      ‖α u s • dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc σ s) n m u‖ ≤
        C_α * (‖ψ₀‖ * C_L ^ (k + 1) * (A ^ n / (n ! : ℝ)) * (B ^ m / (m ! : ℝ))) :=
    fun {u s} hs hsu huT n m ↦ (norm_smul _ _).trans_le <| mul_le_mul (hCα u s hs hsu huT)
      (norm_dysonInsertedComponent_le L α z ψ₀ (k + 1) (Fin.snoc σ s) n m (hs.trans hsu) huT
        hCL_nn hCα_nn hCz_nn (forall_snoc (P := fun r ↦ ‖L r‖ ≤ C_L)
          (fun a ↦ hCL (σ a) (hσT a)) (hCL s ⟨hs, hsu.trans huT⟩)) hCL hCα hCz)
      (norm_nonneg _) hCα_nn
  have hint_le : ∀ {u : ℝ}, 0 ≤ u → u ≤ T → ∀ n m : ℕ, ‖∫ s in (0 : ℝ)..u,
      α u s • dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc σ s) n m u‖ ≤
        (C_α * (‖ψ₀‖ * C_L ^ (k + 1) * (A ^ n / (n ! : ℝ)) * (B ^ m / (m ! : ℝ)))) * T :=
    fun {u} hu huT n m ↦ (norm_integral_le_of_norm_le_const fun s hs ↦
      hα_le (uIoc_of_le hu ▸ hs).1.le (uIoc_of_le hu ▸ hs).2 huT n m).trans
      (mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg hu]; exact huT) (by positivity))
  have hT₁_le : ∀ p u, u ∈ Ioo a₀ T → ‖T₁ p u‖ ≤ M₁ p := fun ⟨n, m⟩ u hu ↦ by
    have huI : u ∈ Icc 0 T := ⟨ha₀_nn.trans hu.1.le, hu.2.le⟩
    cases n with | zero => simp [T₁, M₁] | succ n' =>
      dsimp only [T₁, M₁]; rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by omega,
        dysonInsertedComponentInt_natCast, norm_smul, Complex.norm_conj]
      exact (mul_le_mul (hCz u huI) ((ContinuousLinearMap.le_opNorm (L u) _).trans (mul_le_mul
        (hCL u huI) (norm_dysonInsertedComponent_le L α z ψ₀ k σ n' m huI.1 huI.2 hCL_nn hCα_nn
          hCz_nn (fun a ↦ hCL _ (hσT a)) hCL hCα hCz) (norm_nonneg _) hCL_nn))
        (norm_nonneg _) hCz_nn).trans_eq (by ring)
  have hT₂_le : ∀ p u, u ∈ Ioo a₀ T → ‖T₂ p u‖ ≤ M₂ p := fun ⟨n, m⟩ u hu ↦ by
    have huI : u ∈ Icc 0 T := ⟨ha₀_nn.trans hu.1.le, hu.2.le⟩
    cases m with | zero => simp [T₂, M₂] | succ m' =>
      dsimp only [T₂, M₂]; rw [show (((m' + 1 : ℕ) : ℤ) - 1) = (m' : ℤ) by omega]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]; simp_rw [dysonInsertedComponentInt_natCast]
      exact (mul_le_mul (hCL u huI) (hint_le huI.1 huI.2 n m') (norm_nonneg _)
        hCL_nn).trans_eq (by ring)
  have ht_sum := summable_dysonInsertedComponent L α z ψ₀ k σ ht.1.le
    (hL.mono (Icc_subset_Icc_right ht.2.le)) hα (hz.mono (Icc_subset_Icc_right ht.2.le))
  have htsum : HasDerivAt (fun u ↦ ∑' p : ℕ × ℕ, dysonInsertedComponent L α z ψ₀ k σ p.1 p.2 u)
      (∑' p : ℕ × ℕ, (T₁ p t - T₂ p t)) t :=
    hasDerivAt_tsum_of_isPreconnected (g' := fun p u ↦ T₁ p u - T₂ p u)
      (hM₁_sum.add hM₂_sum) isOpen_Ioo isPreconnected_Ioo
      (fun p u hu ↦ hasDerivAt_dysonInsertedComponent L α z ψ₀ k σ p.1 p.2
        ⟨ha₀_nn.trans_lt hu.1, hu.2⟩ (hσ_Ioo u hu) hL hα hz)
      (fun p u hu ↦ (norm_sub_le _ _).trans (add_le_add (hT₁_le p u hu) (hT₂_le p u hu)))
      ⟨ha₀_lt, ht.2⟩ ht_sum ⟨ha₀_lt, ht.2⟩
  have hsum₁ : (∑' p : ℕ × ℕ, T₁ p t) =
      stochPropOp L z t (dysonInsertedSolution L α z ψ₀ k σ t) := by
    rw [← tsum_shift_fst (f := fun p ↦ T₁ p t) (fun _ ↦ by simp [T₁])]
    simp only [T₁, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      dysonInsertedComponentInt_natCast]
    have hmap := ((starRingEnd ℂ (z t)) • L t).map_tsum ht_sum
    simp only [smul_apply] at hmap; rw [stochPropOp_apply, dysonInsertedSolution_def, ← hmap]
  have hsum₂ : (∑' p : ℕ × ℕ, T₂ p t) = (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t,
      α t s • dysonInsertedSolution L α z ψ₀ (k + 1) (Fin.snoc σ s) t) := by
    rw [← tsum_shift_snd (f := fun p ↦ T₂ p t) (fun _ ↦ by simp [T₂])]
    simp only [T₂, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      dysonInsertedComponentInt_natCast]
    rw [← (ContinuousLinearMap.adjoint (L t)).map_tsum (Summable.of_norm_bounded
      (summable_dyson_majorant (A := A) (B := B) (by positivity) (by positivity)
        (C_α * T * ‖ψ₀‖ * C_L ^ (k + 1)))
      fun ⟨n, m'⟩ ↦ (hint_le ht.1.le ht.2.le n m').trans_eq (by ring))]
    congr 1; simp_rw [integral_of_le ht.1.le]
    have hint_n : ∀ p : ℕ × ℕ, Integrable (fun s ↦ α t s • dysonInsertedComponent L α z ψ₀
        (k + 1) (Fin.snoc σ s) p.1 p.2 t) (volume.restrict (Ioc 0 t)) := fun p ↦
      ((hα.comp (s := Icc 0 t) (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
          ⟨hs.1, hs.2⟩).smul (hasVolterraDerivAt_dysonInsertedComponent_succ L α z ψ₀ k σ p.1 p.2
          ht.1.le ht.2.le hσT hL hα hz).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_norm : Summable fun p : ℕ × ℕ ↦ ∫ s in Ioc 0 t,
        ‖α t s • dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc σ s) p.1 p.2 t‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦
        (setIntegral_mono_on (hint_n p).norm (integrableOn_const (C := C_α *
            (‖ψ₀‖ * C_L ^ (k + 1) * (A ^ p.1 / (p.1 ! : ℝ)) * (B ^ p.2 / (p.2 ! : ℝ))))
          (hs := by simp)) measurableSet_Ioc fun s hs ↦
          hα_le hs.1.le hs.2 ht.2.le p.1 p.2).trans_eq
          (by rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.1.le, smul_eq_mul]; ring))
        (summable_dyson_majorant (A := A) (B := B) (by positivity) (by positivity)
          (C_α * t * ‖ψ₀‖ * C_L ^ (k + 1)))
    rw [integral_tsum_of_summable_integral_norm hint_n hint_norm]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      ((α t s • ContinuousLinearMap.id ℂ H).map_tsum
        (summable_dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc σ s) ht.1.le
          (hL.mono (Icc_subset_Icc_right ht.2.le)) hα
          (hz.mono (Icc_subset_Icc_right ht.2.le)))).symm
  have hs₁ : Summable fun p : ℕ × ℕ ↦ T₁ p t :=
    Summable.of_norm_bounded hM₁_sum fun p ↦ hT₁_le p t ⟨ha₀_lt, ht.2⟩
  have hs₂ : Summable fun p : ℕ × ℕ ↦ T₂ p t :=
    Summable.of_norm_bounded hM₂_sum fun p ↦ hT₂_le p t ⟨ha₀_lt, ht.2⟩
  refine ⟨htsum.congr_deriv ?_, ⟨hs₁, hsum₁⟩, ⟨hs₂, hsum₂⟩⟩
  rw [hs₁.tsum_sub hs₂, hsum₁, hsum₂]

/-- Time evolution of the `k`-inserted Dyson series `dysonInsertedSolution` for `t ∈ (a₀, T)`
strictly past all insertion times `σ_a` (`\eqref{eq:aux_states}`, `\eqref{eq:NMQSD_reduced}`). -/
theorem hasDerivAt_dysonInsertedSolution [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ)
    {t T : ℝ} (ht : t ∈ Set.Ioo 0 T) (hσ : ∀ a : Fin k, 0 ≤ σ a ∧ σ a < t)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasDerivAt (dysonInsertedSolution L α z ψ₀ k σ)
      (stochPropOp L z t (dysonInsertedSolution L α z ψ₀ k σ t) -
        (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          dysonInsertedSolution L α z ψ₀ (k + 1) (Fin.snoc σ s) t))
      t :=
  (hasDerivAt_dysonInsertedSolution_with_sums L α z ψ₀ k σ ht hσ hL hα hz).1

/-- **Theorem 2.1**: Dyson-series expansion, initial conditions,
componentwise evolution (`\eqref{eq:component_evolution}`), and interaction-picture linear NMQSD
solution (`\eqref{eq:NMQSD_reduced}`). -/
theorem thm_solution [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {T : ℝ}
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    (∀ t ∈ Set.Icc 0 T,
      nmqsdSolution L α z ψ₀ t = ∑' n : ℕ, ∑' m : ℕ, dysonComponent L α z ψ₀ n m t) ∧
    (nmqsdSolution L α z ψ₀ 0 = ψ₀ ∧ ∀ t, dysonComponent L α z ψ₀ 0 0 t = ψ₀) ∧
    (∀ (n m : ℕ) (t : ℝ), t ∈ Set.Ioo 0 T →
      let dψnm := fun s ↦
        dysonInsertedComponentInt L α z ψ₀ 1 (Fin.snoc Fin.elim0 s) (n : ℤ) ((m : ℤ) - 1) t
      HasDerivAt (dysonComponent L α z ψ₀ n m)
        ((starRingEnd ℂ (z t)) • L t (dysonComponentInt L α z ψ₀ ((n : ℤ) - 1) (m : ℤ) t) -
          (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s • dψnm s)) t ∧
      HasVolterraDerivAt
        (fun z' ↦ dysonComponentInt L α z' ψ₀ ((n : ℤ) + 1) ((m : ℤ) - 1) t) z t dψnm) ∧
    (∀ t ∈ Set.Ioo 0 T,
      let dψ := fun s ↦ continuousAuxState L α z ψ₀ 1 (Fin.snoc Fin.elim0 s) t
      HasDerivAt (nmqsdSolution L α z ψ₀)
        (stochPropOp L z t (nmqsdSolution L α z ψ₀ t) -
          (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s • dψ s)) t ∧
      HasVolterraDerivAt (fun z' ↦ nmqsdSolution L α z' ψ₀ t) z t dψ) := by
  refine ⟨fun t ht ↦ ?_, ⟨nmqsdSolution_zero L α z ψ₀, dysonComponent_zero_zero L α z ψ₀⟩,
    fun n m t ht ↦ ⟨hasDerivAt_dysonComponent L α z ψ₀ n m ht hL hα hz, by
      simpa only [← dysonComponentInt_def] using
        hasVolterraDerivAt_dysonInsertedComponentInt L α z ψ₀ 0 Fin.elim0 n m ht.1.le ht.2.le
          (fun i ↦ Fin.elim0 i) hL hα hz⟩, fun t ht ↦ ?_⟩
  · have hsum := summable_dysonComponent L α z ψ₀ ht.1 (hL.mono (Icc_subset_Icc_right ht.2)) hα
      (hz.mono (Icc_subset_Icc_right ht.2))
    rw [nmqsdSolution_def, hsum.tsum_prod' fun n ↦ hsum.prod_factor n]
  · have hd :=
      hasDerivAt_dysonInsertedSolution L α z ψ₀ 0 Fin.elim0 ht (fun i ↦ Fin.elim0 i) hL hα hz
    rw [show dysonInsertedSolution L α z ψ₀ 0 Fin.elim0 = nmqsdSolution L α z ψ₀ from
      funext fun r ↦ (nmqsdSolution_eq_inserted L α z ψ₀ r).symm] at hd
    exact ⟨by simpa only [continuousAuxState_def] using hd,
      hasVolterraDerivAt_nmqsdSolution L α z ψ₀ ht.1.le ht.2.le hL hα hz⟩

/-- Reconstruction of `\eqref{eq:NMQSD_reduced}` (`doc_arxiv.tex:314-316`): summing the
componentwise evolution equation `\eqref{eq:component_evolution}` over all `(n, m) : ℕ × ℕ`
reconstructs the derivative, stochastic drift, and memory integral of `nmqsdSolution`. -/
theorem reconstruct_nmqsd_reduced_of_components [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {T : ℝ}
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    ∀ t ∈ Set.Ioo 0 T,
      (Summable (fun p : ℕ × ℕ ↦ deriv (dysonComponent L α z ψ₀ p.1 p.2) t) ∧
        (∑' p : ℕ × ℕ, deriv (dysonComponent L α z ψ₀ p.1 p.2) t) =
          deriv (nmqsdSolution L α z ψ₀) t) ∧
      (Summable (fun p : ℕ × ℕ ↦ (starRingEnd ℂ (z t)) •
          L t (dysonComponentInt L α z ψ₀ ((p.1 : ℤ) - 1) (p.2 : ℤ) t)) ∧
        (∑' p : ℕ × ℕ, (starRingEnd ℂ (z t)) •
            L t (dysonComponentInt L α z ψ₀ ((p.1 : ℤ) - 1) (p.2 : ℤ) t)) =
          stochPropOp L z t (nmqsdSolution L α z ψ₀ t)) ∧
      (Summable (fun p : ℕ × ℕ ↦ (ContinuousLinearMap.adjoint (L t))
          (∫ s in (0 : ℝ)..t, α t s •
            dysonInsertedComponentInt L α z ψ₀ 1 (Fin.snoc Fin.elim0 s)
              (p.1 : ℤ) ((p.2 : ℤ) - 1) t)) ∧
        (∑' p : ℕ × ℕ, (ContinuousLinearMap.adjoint (L t))
            (∫ s in (0 : ℝ)..t, α t s •
              dysonInsertedComponentInt L α z ψ₀ 1 (Fin.snoc Fin.elim0 s)
                (p.1 : ℤ) ((p.2 : ℤ) - 1) t)) =
          (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
            continuousAuxState L α z ψ₀ 1 (Fin.snoc Fin.elim0 s) t)) := by
  intro t ht
  obtain ⟨hd_sol, ⟨hs₁, heq₁⟩, ⟨hs₂, heq₂⟩⟩ :=
    hasDerivAt_dysonInsertedSolution_with_sums L α z ψ₀ 0 Fin.elim0 ht (fun i ↦ Fin.elim0 i)
      hL hα hz
  have hsol_fn : dysonInsertedSolution L α z ψ₀ 0 Fin.elim0 = nmqsdSolution L α z ψ₀ :=
    funext fun r ↦ (nmqsdSolution_eq_inserted L α z ψ₀ r).symm
  rw [hsol_fn] at hd_sol heq₁
  simp only [← dysonComponentInt_def] at hs₁ heq₁
  simp only [← continuousAuxState_def] at hd_sol heq₂
  have hd_comp : ∀ p : ℕ × ℕ, deriv (dysonComponent L α z ψ₀ p.1 p.2) t =
      (starRingEnd ℂ (z t)) • L t (dysonComponentInt L α z ψ₀ ((p.1 : ℤ) - 1) (p.2 : ℤ) t) -
        (ContinuousLinearMap.adjoint (L t)) (∫ s in (0 : ℝ)..t, α t s •
          dysonInsertedComponentInt L α z ψ₀ 1 (Fin.snoc Fin.elim0 s)
            (p.1 : ℤ) ((p.2 : ℤ) - 1) t) :=
    fun p ↦ (hasDerivAt_dysonComponent L α z ψ₀ p.1 p.2 ht hL hα hz).deriv
  refine ⟨⟨(hs₁.sub hs₂).congr (fun p ↦ (hd_comp p).symm), ?_⟩, ⟨hs₁, heq₁⟩, ⟨hs₂, heq₂⟩⟩
  rw [tsum_congr hd_comp, hs₁.tsum_sub hs₂, heq₁, heq₂, hd_sol.deriv]

/-- Auxiliary-state evolution ODE (`\eqref{eq:aux_states}`, `doc_arxiv.tex:670-678`): for any
monotone non-negative insertion tuple `σ : Fin k → ℝ` and `t` strictly past `σ_{k-1}` (or `0`
when `k = 0`), `continuousAuxState L α z ψ₀ k σ` satisfies the reduced linear NMQSD equation. -/
theorem hasDerivAt_continuousAuxState [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ)
    {t T : ℝ} (hσ₀ : ∀ i : Fin k, 0 ≤ σ i) (hσ_mono : Monotone σ)
    (ht : t ∈ Set.Ioo (if h : 0 < k then σ ⟨k - 1, Nat.sub_lt h one_pos⟩ else 0) T)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasDerivAt (continuousAuxState L α z ψ₀ k σ)
      (stochPropOp L z t (continuousAuxState L α z ψ₀ k σ t) -
        (ContinuousLinearMap.adjoint (L t)) (∫ u in (0 : ℝ)..t, α t u •
          continuousAuxState L α z ψ₀ (k + 1) (Fin.snoc σ u) t)) t := by
  have hσ_lt : ∀ i : Fin k, 0 ≤ σ i ∧ σ i < t := fun i ↦ ⟨hσ₀ i, lt_of_le_of_lt (by
    have hk : 0 < k := Fin.pos i; simp only [hk, ↓reduceDIte]
    exact hσ_mono (Fin.le_iff_val_le_val.2 (Nat.le_pred_of_lt i.isLt))) ht.1⟩
  have ht0 : 0 < t := if hk : 0 < k then
    (hσ₀ ⟨k - 1, Nat.sub_lt hk one_pos⟩).trans_lt (by simpa [hk] using ht.1)
    else by simpa [hk] using ht.1
  have hd := hasDerivAt_dysonInsertedSolution L α z ψ₀ k σ ⟨ht0, ht.2⟩ hσ_lt hL hα hz
  rw [show dysonInsertedSolution L α z ψ₀ k σ = continuousAuxState L α z ψ₀ k σ from
    funext fun r ↦ (continuousAuxState_def L α z ψ₀ k σ r).symm] at hd
  simpa only [← continuousAuxState_def] using hd

/-- Schrödinger-picture analytical Dyson solution
`ψ_t = exp(-i H t) ψ̃_t` (`\eqref{eq:NMQSD_linear}`). -/
def schrodingerNmqsdSolution [CompleteSpace H] (Ham L₀ : H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) : H :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • Ham) (nmqsdSolution (interactionOp Ham L₀) α z ψ₀ t)

/-- Definitional unfolding of `schrodingerNmqsdSolution`. -/
theorem schrodingerNmqsdSolution_def [CompleteSpace H] (Ham L₀ : H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) :
    schrodingerNmqsdSolution Ham L₀ α z ψ₀ t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • Ham)
      (nmqsdSolution (interactionOp Ham L₀) α z ψ₀ t) := by unfold schrodingerNmqsdSolution; rfl

/-- Initial value `schrodingerNmqsdSolution Ham L₀ α z ψ₀ 0 = ψ₀`. -/
@[simp]
theorem schrodingerNmqsdSolution_zero [CompleteSpace H] (Ham L₀ : H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) : schrodingerNmqsdSolution Ham L₀ α z ψ₀ 0 = ψ₀ := by
  simp [schrodingerNmqsdSolution_def]

private lemma continuousOn_interactionOp [CompleteSpace H] (Ham L₀ : H →L[ℂ] H) (T : ℝ) :
    ContinuousOn (interactionOp Ham L₀) (Icc 0 T) :=
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℂ] H)
  let cExp (c : ℂ) : Continuous (fun t : ℝ ↦ NormedSpace.exp ((c * (t : ℂ)) • Ham)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.mul Complex.continuous_ofReal).smul
      continuous_const)
  (((cExp Complex.I).mul continuous_const).mul (cExp (-Complex.I))).continuousOn

/-- Schrödinger-picture linear NMQSD solution theorem (`\eqref{eq:NMQSD_linear}`): combining
`thm_solution` with `interaction_to_schrodinger_nmqsd`. -/
theorem schrodinger_nmqsdSolution [CompleteSpace H] (Ham L₀ : H →L[ℂ] H)
    (hHam : IsSelfAdjoint Ham) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {T : ℝ}
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    schrodingerNmqsdSolution Ham L₀ α z ψ₀ 0 = ψ₀ ∧
    ∀ t ∈ Set.Ioo 0 T,
      let dψ_int := fun s ↦
        continuousAuxState (interactionOp Ham L₀) α z ψ₀ 1 (Fin.snoc Fin.elim0 s) t
      let dψ := fun s ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • Ham) (dψ_int s)
      HasDerivAt (schrodingerNmqsdSolution Ham L₀ α z ψ₀)
        (-(Complex.I • Ham (schrodingerNmqsdSolution Ham L₀ α z ψ₀ t)) +
          (starRingEnd ℂ (z t)) • L₀ (schrodingerNmqsdSolution Ham L₀ α z ψ₀ t) -
          (ContinuousLinearMap.adjoint L₀) (∫ s in (0 : ℝ)..t, α t s • dψ s)) t ∧
      HasVolterraDerivAt (fun z' ↦ schrodingerNmqsdSolution Ham L₀ α z' ψ₀ t) z t dψ := by
  refine ⟨schrodingerNmqsdSolution_zero Ham L₀ α z ψ₀, fun t ht ↦ ?_⟩
  have hsol := (thm_solution (interactionOp Ham L₀) α z ψ₀
    (continuousOn_interactionOp Ham L₀ T) hα hz).2.2.2 t ht
  have hint_eq : ∀ z' r, interactionState Ham (schrodingerNmqsdSolution Ham L₀ α z' ψ₀) r =
      nmqsdSolution (interactionOp Ham L₀) α z' ψ₀ r := fun z' r ↦ by
    rw [interactionState_def, schrodingerNmqsdSolution_def]
    let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℂ] H)
    have hexp : NormedSpace.exp ((Complex.I * (r : ℂ)) • Ham) *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • Ham) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl Ham).smul_left _).smul_right _),
        ← add_smul, neg_mul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    exact congrArg (fun f : H →L[ℂ] H ↦ f _) hexp
  exact interaction_to_schrodinger_nmqsd Ham L₀ hHam α z
    (fun z' r ↦ schrodingerNmqsdSolution Ham L₀ α z' ψ₀ r) _ t ht.1.le
    (hα.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hs.1, hs.2⟩)
    (by simpa only [hint_eq, stochPropOp_apply] using hsol.1) (by simpa only [hint_eq] using hsol.2)

end ComponentEvolution

/-! ### 3. Continuity Criterion for Assumption 3.1 and Spin-Boson Instantiations -/

section RegularityAndModels

/-- **Assumption 3.1 from continuity**: on any finite horizon `T > 0`,
continuous `L`, `α`, and `z` guarantee `NmqsdRegularity L α z ψ₀ T`. -/
theorem nmqsdRegularity_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {T : ℝ} (hT : 0 < T)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) (Set.Icc 0 T ×ˢ Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) : NmqsdRegularity L α z ψ₀ T := by
  obtain ⟨C_L0, hCL0⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_z0, hCz0⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨C_α0, hCα0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hα
  let C_L := max C_L0 1; let C_z := max C_z0 1; let C_α := max C_α0 1
  have hCLp : 0 < C_L := zero_lt_one.trans_le (le_max_right _ _)
  have hCzp : 0 < C_z := zero_lt_one.trans_le (le_max_right _ _)
  have hCαp : 0 < C_α := zero_lt_one.trans_le (le_max_right _ _)
  have hCL : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ C_L := fun t ht ↦ (hCL0 t ht).trans (le_max_left _ _)
  have hCz : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ C_z := fun t ht ↦ (hCz0 t ht).trans (le_max_left _ _)
  have hCα : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖α t s‖ ≤ C_α :=
    fun t ht s hs ↦ (hCα0 (t, s) ⟨ht, hs⟩).trans (le_max_left _ _)
  let A := C_z * C_L * T; let B := C_α * C_L ^ 2 * T ^ 2 / 2
  rw [nmqsdRegularity_iff]
  refine ⟨hT, ⟨C_z * C_L, mul_pos hCzp hCLp, fun t ht ↦ (norm_stochPropOp L z t).symm ▸
      mul_le_mul (hCz t ht) (hCL t ht) (norm_nonneg _) hCzp.le⟩,
    ⟨C_L, hCLp, hCL⟩, ⟨C_α, hCαp, hCα⟩,
    ⟨max ‖ψ₀‖ 1 * Real.exp A * Real.exp B, by positivity, C_L, hCLp, fun k σ t ht hσ _ ↦ ?_⟩⟩
  have hmaj := summable_dyson_majorant (by positivity) (by positivity) (‖ψ₀‖ * C_L ^ k)
    (A := A) (B := B)
  have hle : ∀ p : ℕ × ℕ, ‖dysonInsertedComponent L α z ψ₀ k σ p.1 p.2 t‖ ≤
      ‖ψ₀‖ * C_L ^ k * (A ^ p.1 / (p.1 ! : ℝ)) * (B ^ p.2 / (p.2 ! : ℝ)) := fun p ↦
    norm_dysonInsertedComponent_le L α z ψ₀ k σ p.1 p.2 ht.1 ht.2 hCLp.le hCαp.le hCzp.le
      (fun i ↦ hCL (σ i) ⟨(hσ i).1, (hσ i).2.trans ht.2⟩) hCL
      (fun u v hv hvu huT ↦ hCα u ⟨hv.trans hvu, huT⟩ v ⟨hv, hvu.trans huT⟩) hCz
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj
  rw [continuousAuxState_def, dysonInsertedSolution_def]
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hle hmaj).trans ?_)
  rw [hmaj.tsum_prod' fun n ↦ hmaj.prod_factor n]
  have hexp : ∀ x : ℝ, (∑' n : ℕ, x ^ n / (n ! : ℝ)) = Real.exp x := fun x ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [mul_assoc, tsum_mul_left, tsum_mul_right, hexp]
  exact (mul_le_mul_of_nonneg_right (le_max_left ‖ψ₀‖ 1) (by positivity)).trans_eq (by ring)

/-- Bounded Hamiltonian operator on `EuclideanSpace ℂ (Fin 2)` for the spin-boson benchmark. -/
def spinBosonHamOp (ε Δ : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonHamiltonian ε Δ)

/-- Definitional unfolding of `spinBosonHamOp`. -/
theorem spinBosonHamOp_def (ε Δ : ℝ) : spinBosonHamOp ε Δ =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonHamiltonian ε Δ) := by unfold spinBosonHamOp; rfl

/-- Self-adjointness of `spinBosonHamOp ε Δ`. -/
theorem spinBosonHamOp_isSelfAdjoint (ε Δ : ℝ) : IsSelfAdjoint (spinBosonHamOp ε Δ) :=
  (spinBosonHamOp_def ε Δ).symm ▸ isSelfAdjoint_iff.2 ((map_star _ _).symm.trans
    (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (spinBosonHamiltonian_isHermitian ε Δ).eq))

/-- Bounded coupling operator on `EuclideanSpace ℂ (Fin 2)` for the spin-boson benchmark. -/
def spinBosonCouplingOp (lam : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonCoupling lam)

/-- Definitional unfolding of `spinBosonCouplingOp`. -/
theorem spinBosonCouplingOp_def (lam : ℝ) : spinBosonCouplingOp lam =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonCoupling lam) := by unfold spinBosonCouplingOp; rfl

/-- Self-adjointness of `spinBosonCouplingOp lam`. -/
theorem spinBosonCouplingOp_isSelfAdjoint (lam : ℝ) : IsSelfAdjoint (spinBosonCouplingOp lam) :=
  (spinBosonCouplingOp_def lam).symm ▸ isSelfAdjoint_iff.2 ((map_star _ _).symm.trans
    (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (spinBosonCoupling_isHermitian lam).eq))

/-- Non-commutativity of the spin-boson Hamiltonian and coupling operators when `Δ ≠ 0` and
`lam ≠ 0`. -/
theorem spinBoson_noncommuting {ε Δ lam : ℝ} (hΔ : Δ ≠ 0) (hlam : lam ≠ 0) :
    spinBosonHamOp ε Δ * spinBosonCouplingOp lam ≠
      spinBosonCouplingOp lam * spinBosonHamOp ε Δ := by
  intro heq; rw [spinBosonHamOp_def, spinBosonCouplingOp_def, ← map_mul, ← map_mul] at heq
  have hsub : spinBosonHamiltonian ε Δ * spinBosonCoupling lam -
      spinBosonCoupling lam * spinBosonHamiltonian ε Δ = 0 :=
    sub_eq_zero.mpr ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective heq)
  rw [spinBosonHamiltonian_def, spinBosonCoupling_def, TauCeti.pauli_mul_sub_mul_pauli] at hsub
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsub
  simp only [Matrix.smul_apply, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.zero_apply, smul_eq_mul, crossProduct,
    LinearMap.mk₂_apply, Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_neg,
    Complex.ofReal_mul, sub_zero, neg_mul] at h01
  have h01' : (2 : ℂ) * (Δ * lam) = 0 := by
    linear_combination -h01 + 2 * (Δ : ℂ) * lam * Complex.I_sq
  exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.2 hΔ)
    (Complex.ofReal_ne_zero.2 hlam)) h01'

/-- Concrete non-vacuous instantiation of `NmqsdRegularity` for the interaction-picture spin-boson
model with exponential bath correlation kernel `expBathKernel γ`. -/
theorem spinBoson_expBath_nmqsdRegularity (ε Δ lam γ : ℝ) (z : ℝ → ℂ)
    (ψ₀ : EuclideanSpace ℂ (Fin 2)) {T : ℝ} (hT : 0 < T) (hz : ContinuousOn z (Set.Icc 0 T)) :
    NmqsdRegularity (interactionOp (spinBosonHamOp ε Δ) (spinBosonCouplingOp lam))
      (expBathKernel γ) z ψ₀ T :=
  nmqsdRegularity_of_continuousOn _ _ z ψ₀ hT (continuousOn_interactionOp _ _ T)
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd)))))
      : Continuous fun p : ℝ × ℝ ↦ expBathKernel γ p.1 p.2).continuousOn hz

/-- Concrete non-vacuous instantiation of `NmqsdRegularity` for the interaction-picture spin-boson
model with `L_modes`-mode discretized Ohmic bath kernel `ohmicDiscreteKernel`. -/
theorem spinBoson_ohmicDiscrete_nmqsdRegularity (ε Δ lam ξ ωc β ωmax : ℝ) (L_modes : ℕ)
    (z : ℝ → ℂ) (ψ₀ : EuclideanSpace ℂ (Fin 2)) {T : ℝ} (hT : 0 < T)
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    NmqsdRegularity (interactionOp (spinBosonHamOp ε Δ) (spinBosonCouplingOp lam))
      (ohmicDiscreteKernel ξ ωc β ωmax L_modes) z ψ₀ T :=
  nmqsdRegularity_of_continuousOn _ _ z ψ₀ hT (continuousOn_interactionOp _ _ T)
    (continuous_finsetSum (Finset.univ : Finset (Fin L_modes)) fun _ _ ↦
      (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))))).sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_fst.sub continuous_snd))))))).continuousOn hz

private lemma spinBoson_interaction_noncommuting :
    interactionOp (spinBosonHamOp (1 / 2) 1) (spinBosonCouplingOp 1) 0 *
        interactionOp (spinBosonHamOp (1 / 2) 1) (spinBosonCouplingOp 1) 1 ≠
      interactionOp (spinBosonHamOp (1 / 2) 1) (spinBosonCouplingOp 1) 1 *
        interactionOp (spinBosonHamOp (1 / 2) 1) (spinBosonCouplingOp 1) 0 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let Ham := spinBosonHamOp (1 / 2) 1
  let L₀ := spinBosonCouplingOp 1
  let x : Fin 3 → ℝ := ![1, 0, 1 / 2]
  let r : ℝ := Real.sqrt (5 / 4)
  have hr_sq : r ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_lt_pi : r < Real.pi := by
    have hlt2 : r < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hlt2.trans_le Real.two_le_pi
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt_pi
  have hmul_apply : ∀ (A B : E →L[ℂ] E) (v : E), (A * B) v = A (B v) := fun _ _ _ ↦ rfl
  have rsmul_E : ∀ (a : ℝ) (w : E), a • w = (a : ℂ) • w := fun a w ↦ by
    ext i; simp
  have rsmul_clm : ∀ (a : ℝ) (A : E →L[ℂ] E), a • A = (a : ℂ) • A := fun a A ↦
    ContinuousLinearMap.ext fun w ↦ rsmul_E a (A w)
  have hHam_sq : Ham * Ham = ((5 / 4 : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
    have hpauli : spinBosonHamiltonian (1 / 2) 1 = TauCeti.pauli x := rfl
    have hdot : x ⬝ᵥ x = 5 / 4 := by
      simp [x, dotProduct, Fin.sum_univ_three]
      norm_num
    rw [show Ham = Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonHamiltonian (1 / 2) 1) from
        spinBosonHamOp_def _ _, ← map_mul, hpauli, TauCeti.pauli_mul_self x, hdot, map_smul,
      map_one]
  let J : E →L[ℂ] E := r⁻¹ • Ham
  have hJ_sq : J * J = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hHam_v : Ham (Ham v) = ((5 / 4 : ℝ) : ℂ) • v := by
      rw [← hmul_apply, hHam_sq]; rfl
    dsimp only [J]
    rw [hmul_apply, smul_apply, smul_apply, rsmul_E, rsmul_E, map_smul, hHam_v,
      one_apply_eq_self, smul_smul, smul_smul]
    have hcoeff : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((5 / 4 : ℝ) : ℂ) = 1 := by
      have hreal : r⁻¹ * r⁻¹ * (5 / 4) = 1 := by rw [← hr_sq, sq]; field_simp [hr_ne]
      exact_mod_cast hreal
    rw [hcoeff, one_smul]
  have hHam_eq : Ham = r • J := by
    dsimp only [J]
    rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  let f : ℝ → (E →L[ℂ] E) := fun t ↦
    Real.cos (r * t) • (1 : E →L[ℂ] E) + Real.sin (r * t) • (Complex.I • J)
  let g : ℝ → (E →L[ℂ] E) := fun t ↦ NormedSpace.exp (t • ((-Complex.I) • Ham)) * f t
  have hg_const : ∀ t : ℝ, g t = 1 := by
    have hg0 : g 0 = 1 := by simp [g, f, zero_smul, NormedSpace.exp_zero]
    have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have hexp := hasDerivAt_exp_smul_const ((-Complex.I) • Ham) t
      have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      have hf_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (r * s) • (1 : E →L[ℂ] E))
          ((-Real.sin (r * t) * r) • (1 : E →L[ℂ] E)) t :=
        ((Real.hasDerivAt_cos (r * t)).comp t hlin).smul_const (1 : E →L[ℂ] E)
      have hf_sin : HasDerivAt (fun s : ℝ ↦ Real.sin (r * s) • (Complex.I • J))
          ((Real.cos (r * t) * r) • (Complex.I • J)) t :=
        ((Real.hasDerivAt_sin (r * t)).comp t hlin).smul_const (Complex.I • J)
      refine (hexp.mul (hf_cos.add hf_sin)).congr_deriv ?_
      rw [show ((fun s : ℝ ↦ Real.cos (r * s) • (1 : E →L[ℂ] E)) +
            fun s : ℝ ↦ Real.sin (r * s) • (Complex.I • J)) t = f t from rfl]
      rw [mul_assoc, ← mul_add]
      have hJv : ∀ v : E, J (J v) = v := fun v ↦ by rw [← hmul_apply, hJ_sq]; rfl
      have hzero : ((-Complex.I) • Ham) * f t +
          ((-Real.sin (r * t) * r) • (1 : E →L[ℂ] E) +
            (Real.cos (r * t) * r) • (Complex.I • J)) = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [f, hHam_eq, add_apply, hmul_apply, smul_apply, one_apply_eq_self, zero_apply,
          rsmul_E, map_add, map_smul, hJv, smul_smul]
        have hJv_sum : (((Real.cos (r * t) : ℂ) * (-Complex.I * (r : ℂ))) • J v +
            (((Real.cos (r * t) * r : ℝ) : ℂ) * Complex.I) • J v) = 0 := by
          rw [← add_smul, show ((Real.cos (r * t) : ℂ) * (-Complex.I * (r : ℂ)) +
            ((Real.cos (r * t) * r : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring, zero_smul]
        have hv_sum : (((Real.sin (r * t) : ℂ) * Complex.I * (-Complex.I * (r : ℂ))) • v +
            ((-Real.sin (r * t) * r : ℝ) : ℂ) • v) = 0 := by
          rw [← add_smul]
          have hc2 : (Real.sin (r * t) : ℂ) * Complex.I * (-Complex.I * (r : ℂ)) +
              ((-Real.sin (r * t) * r : ℝ) : ℂ) = 0 := by
            calc
              (Real.sin (r * t) : ℂ) * Complex.I * (-Complex.I * (r : ℂ)) +
                  ((-Real.sin (r * t) * r : ℝ) : ℂ)
                = -(Complex.I * Complex.I) * ((Real.sin (r * t) : ℂ) * (r : ℂ)) -
                    (Real.sin (r * t) : ℂ) * (r : ℂ) := by push_cast; ring
              _ = 0 := by rw [Complex.I_mul_I]; ring
          rw [hc2, zero_smul]
        calc
          ((Real.cos (r * t) : ℂ) * (-Complex.I * (r : ℂ))) • J v +
                ((Real.sin (r * t) : ℂ) * Complex.I * (-Complex.I * (r : ℂ))) • v +
              (((-Real.sin (r * t) * r : ℝ) : ℂ) • v +
                (((Real.cos (r * t) * r : ℝ) : ℂ) * Complex.I) • J v)
            = (((Real.cos (r * t) : ℂ) * (-Complex.I * (r : ℂ))) • J v +
                  (((Real.cos (r * t) * r : ℝ) : ℂ) * Complex.I) • J v) +
                (((Real.sin (r * t) : ℂ) * Complex.I * (-Complex.I * (r : ℂ))) • v +
                  ((-Real.sin (r * t) * r : ℝ) : ℂ) • v) := by abel
          _ = 0 := by rw [hJv_sum, hv_sum, add_zero]
      rw [hzero, mul_zero]
    intro t
    rw [is_const_of_deriv_eq_zero (fun x ↦ (hderiv x).differentiableAt)
      (fun x ↦ (hderiv x).deriv) t 0, hg0]
  have hcomm_exp : ∀ c : ℂ, NormedSpace.exp (c • Ham) * NormedSpace.exp ((-c) • Ham) = 1 := by
    intro c
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℂ] E)
    have hcomm : Commute (c • Ham) ((-c) • Ham) := by
      rw [Commute, SemiconjBy]; ext v; simp [hmul_apply]
    rw [← NormedSpace.exp_add_of_commute hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
  have hexp_pos : NormedSpace.exp ((Complex.I * (1 : ℂ)) • Ham) = f 1 := by
    have hg1 : NormedSpace.exp ((-Complex.I) • Ham) * f 1 = 1 := by
      simpa [g] using hg_const 1
    have hmul := congrArg (NormedSpace.exp (Complex.I • Ham) * ·) hg1
    rw [← mul_assoc, hcomm_exp Complex.I, one_mul, mul_one] at hmul
    simpa [mul_one] using hmul.symm
  have hexp_neg : NormedSpace.exp ((-Complex.I * (1 : ℂ)) • Ham) = f (-1) := by
    have hneg : (-1 : ℝ) • ((-Complex.I) • Ham) = Complex.I • Ham := by
      rw [rsmul_clm, smul_smul]; simp
    have hgn1 : NormedSpace.exp (Complex.I • Ham) * f (-1) = 1 := by
      simpa [g, hneg] using hg_const (-1)
    have hmul := congrArg (NormedSpace.exp ((-Complex.I) • Ham) * ·) hgn1
    have hcancel := hcomm_exp (-Complex.I)
    rw [neg_neg] at hcancel
    rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
    simpa [neg_mul, mul_one] using hmul.symm
  let c : ℂ := (Real.cos r : ℂ)
  let s : ℂ := (Real.sin r : ℂ)
  let ri : ℂ := (r⁻¹ : ℂ)
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    c • 1 + (Complex.I * s * ri) • spinBosonHamiltonian (1 / 2) 1
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    c • 1 - (Complex.I * s * ri) • spinBosonHamiltonian (1 / 2) 1
  have hf1_mat : f 1 = Matrix.toEuclideanCLM (𝕜 := ℂ) M₁ := by
    dsimp only [f, J, M₁, c, s, ri]
    rw [mul_one, rsmul_clm, rsmul_clm, rsmul_clm,
      show Ham = Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonHamiltonian (1 / 2) 1) from
        spinBosonHamOp_def _ _,
      map_add, map_smul, map_one, map_smul, smul_smul, smul_smul]
    congr 2; push_cast; ring
  have hfn1_mat : f (-1) = Matrix.toEuclideanCLM (𝕜 := ℂ) M₂ := by
    dsimp only [f, J, M₂, c, s, ri]
    rw [mul_neg, mul_one, Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg,
      rsmul_clm, rsmul_clm, rsmul_clm,
      show Ham = Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonHamiltonian (1 / 2) 1) from
        spinBosonHamOp_def _ _,
      map_sub, map_smul, map_one, map_smul, smul_smul, smul_smul]
    congr 2; push_cast; ring
  have hL0 : interactionOp Ham L₀ 0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonCoupling 1) := by
    simp [interactionOp_def, L₀, spinBosonCouplingOp_def]
  have hL1 : interactionOp Ham L₀ 1 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M₁ * spinBosonCoupling 1 * M₂) := by
    rw [interactionOp_def, Complex.ofReal_one, hexp_pos, hexp_neg, hf1_mat, hfn1_mat,
      show L₀ = Matrix.toEuclideanCLM (𝕜 := ℂ) (spinBosonCoupling 1) from
        spinBosonCouplingOp_def 1, ← map_mul, ← map_mul]
  intro heq
  change interactionOp Ham L₀ 0 * interactionOp Ham L₀ 1 =
    interactionOp Ham L₀ 1 * interactionOp Ham L₀ 0 at heq
  rw [hL0, hL1, ← map_mul, ← map_mul] at heq
  have hsub : spinBosonCoupling 1 * (M₁ * spinBosonCoupling 1 * M₂) -
      (M₁ * spinBosonCoupling 1 * M₂) * spinBosonCoupling 1 = 0 :=
    sub_eq_zero.mpr ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective heq)
  have hre : ((M₁ * spinBosonCoupling 1 * M₂) 0 1).re = Real.sin r ^ 2 * r⁻¹ ^ 2 := by
    have hentry : (M₁ * spinBosonCoupling 1 * M₂) 0 1 =
        (s ^ 2 * ri ^ 2 : ℂ) - Complex.I * (2 * c * s * ri) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, spinBosonCoupling_def,
        spinBosonHamiltonian_def, TauCeti.pauli_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, M₁, M₂, smul_eq_mul]
      norm_num
      ring_nf; rw [Complex.I_sq]; ring
    have hreal : (s ^ 2 * ri ^ 2 : ℂ) = (((Real.sin r ^ 2 * r⁻¹ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [s, ri]; push_cast; rfl
    have himag : (2 * c * s * ri : ℂ) = (((2 * Real.cos r * Real.sin r * r⁻¹ : ℝ) : ℂ)) := by
      dsimp only [c, s, ri]; push_cast; rfl
    rw [hentry, hreal, himag, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hσ01 : (spinBosonCoupling 1 * (M₁ * spinBosonCoupling 1 * M₂) -
      (M₁ * spinBosonCoupling 1 * M₂) * spinBosonCoupling 1) 0 1 =
      2 * (M₁ * spinBosonCoupling 1 * M₂) 0 1 := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, spinBosonCoupling_def,
      TauCeti.pauli_apply]
    norm_num; ring
  have hpos : 0 < 2 * (Real.sin r ^ 2 * r⁻¹ ^ 2) := by positivity
  have hzero : 2 * (Real.sin r ^ 2 * r⁻¹ ^ 2) = 0 := by
    have := congrArg (fun z : ℂ ↦ z.re)
      ((congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsub).symm.trans hσ01)
    simpa [hre] using this.symm
  exact hpos.ne' hzero

/-- Standing-hypothesis non-vacuity witness for Theorem 2.1 (`thm_solution`),
`schrodinger_nmqsdSolution`, and `NmqsdRegularity` on a non-commuting, non-autonomous
spin--boson system (`ε = 1/2`, `Δ = 1`, `λ = 1`, exponential bath `γ = 1`). -/
theorem exists_thm_solution_witness :
    let Ham := spinBosonHamOp (1 / 2) 1
    let L₀ := spinBosonCouplingOp 1
    let L := interactionOp Ham L₀
    let α := expBathKernel 1
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ohmicExampleInitialState
    let T : ℝ := 1
    0 < T ∧ IsSelfAdjoint Ham ∧ Ham * L₀ ≠ L₀ * Ham ∧ L 0 * L 1 ≠ L 1 * L 0 ∧ ψ₀ ≠ 0 ∧
      ContinuousOn L (Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} ∧
      ContinuousOn (Function.uncurry α) (Set.Icc 0 T ×ˢ Set.Icc 0 T) ∧
      ContinuousOn z (Set.Icc 0 T) ∧ NmqsdRegularity L α z ψ₀ T := by
  intro Ham L₀ L α z ψ₀ T
  have hα_cont : Continuous fun p : ℝ × ℝ ↦ α p.1 p.2 :=
    Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd)))))
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hψ₀ : ψ₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    have h00 : ohmicExampleInitialState 0 = 1 := rfl
    change ohmicExampleInitialState 0 = 0 at h
    exact one_ne_zero (h00.symm.trans h)
  exact ⟨one_pos, spinBosonHamOp_isSelfAdjoint (1 / 2) 1,
    spinBoson_noncommuting one_ne_zero one_ne_zero, spinBoson_interaction_noncommuting, hψ₀,
    continuousOn_interactionOp Ham L₀ T, hα_cont.continuousOn, hα_cont.continuousOn,
    hz_cont, spinBoson_expBath_nmqsdRegularity (1 / 2) 1 1 1 z ψ₀ one_pos hz_cont⟩

end RegularityAndModels

end Papers.arxiv_2607_25427

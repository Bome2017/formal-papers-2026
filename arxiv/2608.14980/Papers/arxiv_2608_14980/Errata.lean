module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.ConalOrder.Stability
public import Papers.arxiv_2608_14980.BirkhoffCenterDichotomy
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Non-Vacuity Witness and Proposition `\ref{notin}` Counterexample

This module provides a concrete non-degenerate 2-dimensional `IsHomogeneousSDPSystem` witness and
the formal counterexample showing that Proposition `\ref{notin}` of `arXiv:2608.14980v1` requires
the hypothesis $z \ne x$:

1. **Damped planar hyperbolic mixing system**: on $M = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`)
   acted upon smoothly and transitively by translations $G = \mathrm{Multiplicative}(\mathbb{R}^2)$
   with the constant nonnegative orthant cone field `nonnegOrthantConeField`, the flow
   $\varphi_t(x) = e^{-2t} \cdot \mathrm{hyperbolicMixingFlow}_t(x)$ is $C^\infty$, strongly
   differentially positive, has continuous chronological sets, and satisfies
   $\|\varphi_t(x)\| \le e^{-t} \|x\|$ for all $t \ge 0$, so every positive semiorbit has compact
   closure.
2. **Non-vacuity witness** (`dampedHyperbolicSDP`, `dampedHyperbolicSDP_nonvacuity`): packages all
   standing hypotheses **(H1)–(H4)** (`IsHomogeneousSDPSystem`) on this 2-dimensional system and
   verifies that the origin $0 \in \mathcal{R}(\varphi)$ lies on its own chronological boundary
   $0 \in \partial I^+(0)$ while $0 \in \omega_\varphi(0)$.
3. **Disproof of unguarded Proposition `\ref{notin}`** (`erratum_notin_counterexample`): formally
   disproves the literal universal statement of Proposition `\ref{notin}` without $z \ne x$, at
   $x = z = 0$.

## Main declarations

* `dampedHyperbolicMixingCLM`, `dampedHyperbolicMixingFlow`,
  `dampedHyperbolicMixingFlow_apply`.
* `hasContinuousChronologicalSets_nonnegOrthantConeField`.
* `isStronglyDiffPositive_dampedHyperbolicMixingFlow`.
* `isCompact_closure_posSemiorbit_dampedHyperbolicMixingFlow`.
* `dampedHyperbolicSDP`, `dampedHyperbolicSDP_nonvacuity`.
* `erratum_notin_counterexample`.

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`), Subsection 4.1 (`\label{s3.1}`), Proposition
  `\ref{notin}`: counterexample demonstrating necessity of $z \ne x$ (sharp repaired form is
  `IsHomogeneousSDPSystem.notMem_omegaLimitPt_of_mem_chronologicalBoundary`).
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

section DampedHyperbolicPlanar

/-- The damped planar hyperbolic mixing operator $e^{-2t} e^{t A}$ on `EuclideanSpace ℝ (Fin 2)`
with $A = [[0, 1], [1, 0]]$. -/
noncomputable def dampedHyperbolicMixingCLM (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-2 * t) • hyperbolicMixingCLM t

@[simp]
theorem dampedHyperbolicMixingCLM_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dampedHyperbolicMixingCLM t x = Real.exp (-2 * t) • hyperbolicMixingCLM t x := rfl

/-- The smooth damped hyperbolic mixing flow
$\varphi_t(x) = e^{-2t} \mathrm{hyperbolicMixingFlow}_t(x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dampedHyperbolicMixingFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := dampedHyperbolicMixingCLM t x
  cont' := by
    have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-2 * p.1) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        hyperbolicMixingFlow p.1 p.2 :=
      hyperbolicMixingFlow.continuous continuous_fst continuous_snd
    exact h1.smul h2
  map_zero' x := by
    change Real.exp (-2 * 0) • hyperbolicMixingFlow 0 x = x
    rw [mul_zero (-2 : ℝ), Real.exp_zero, one_smul, hyperbolicMixingFlow.map_zero_apply]
  map_add' s t x := by
    change Real.exp (-2 * (s + t)) • hyperbolicMixingFlow (s + t) x =
      Real.exp (-2 * s) • hyperbolicMixingCLM s (Real.exp (-2 * t) • hyperbolicMixingFlow t x)
    rw [map_smul, smul_smul, show (-2 : ℝ) * (s + t) = (-2 * s) + (-2 * t) by ring, Real.exp_add]
    change (Real.exp (-2 * s) * Real.exp (-2 * t)) • hyperbolicMixingFlow (s + t) x =
      (Real.exp (-2 * s) * Real.exp (-2 * t)) • hyperbolicMixingFlow s (hyperbolicMixingFlow t x)
    rw [hyperbolicMixingFlow.map_add]

@[simp]
theorem dampedHyperbolicMixingFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dampedHyperbolicMixingFlow t x = Real.exp (-2 * t) • hyperbolicMixingFlow t x := rfl

private lemma fromTangentSpace_mfderiv_clm_planar
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    NormedSpace.fromTangentSpace (L x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) L x v) =
      L (NormedSpace.fromTangentSpace x v) := by
  rw [mfderiv_eq_fderiv]
  simp [ContinuousLinearMap.fderiv]

/-- `dampedHyperbolicMixingFlow` is strongly differentially positive with respect to
`nonnegOrthantConeField`. -/
theorem isStronglyDiffPositive_dampedHyperbolicMixingFlow :
    IsStronglyDiffPositive nonnegOrthantConeField dampedHyperbolicMixingFlow := by
  refine IsStronglyDiffPositive.of_forall_pos isPointedSolid_nonnegOrthantConeField
    (fun x ↦ congrFun dampedHyperbolicMixingFlow.map_zero x) fun t ht x ↦
    ⟨(dampedHyperbolicMixingCLM t).contDiff.contMDiff.mdifferentiable one_ne_zero x, ?_⟩
  rintro _ ⟨v, ⟨hv_cone, hv_ne⟩, rfl⟩
  change NormedSpace.fromTangentSpace (dampedHyperbolicMixingCLM t x)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (dampedHyperbolicMixingCLM t) x v) ∈ interior nonnegOrthantCone
  rw [fromTangentSpace_mfderiv_clm_planar, interior_nonnegOrthantCone]
  let v' : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
  have hv_cone' : ∀ i : Fin 2, 0 ≤ v' i := by
    change NormedSpace.fromTangentSpace x v ∈ nonnegOrthantCone at hv_cone
    exact hv_cone
  have hv_ne' : v' ≠ 0 := fun h0 ↦
    hv_ne ((NormedSpace.fromTangentSpace x).injective (h0.trans (map_zero _).symm))
  have hv0 : 0 ≤ v' 0 := hv_cone' 0
  have hv1 : 0 ≤ v' 1 := hv_cone' 1
  have hsum_pos : 0 < v' 0 + v' 1 := by
    by_contra hle
    refine hv_ne' ?_
    have h0 : v' 0 = 0 := by linarith
    have h1 : v' 1 = 0 := by linarith
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hcosh_gt : Real.sinh t < Real.cosh t := by
    linarith [Real.cosh_sub_sinh t, Real.exp_pos (-t)]
  have hexp : 0 < Real.exp (-2 * t) := Real.exp_pos (-2 * t)
  intro i
  rw [dampedHyperbolicMixingCLM_apply, PiLp.smul_apply, smul_eq_mul, hyperbolicMixingCLM_apply]
  refine mul_pos hexp ?_
  fin_cases i <;> simp <;> nlinarith

/-- Forward norm contraction bound: for $t \ge 0$, $\|\varphi_t(x)\| \le e^{-t} \|x\|$. -/
theorem norm_dampedHyperbolicMixingFlow_le {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖dampedHyperbolicMixingFlow t x‖ ≤ Real.exp (-t) * ‖x‖ := by
  have hsinh_nonneg : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  have hcosh_nonneg : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have hcs_eq : Real.cosh t + Real.sinh t = Real.exp t := Real.cosh_add_sinh t
  have hsq_mix : ‖hyperbolicMixingFlow t x‖ ^ 2 ≤ (Real.exp t * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, hyperbolicMixingFlow_apply]
    simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hxy : 2 * (x 0 * x 1) ≤ x 0 ^ 2 + x 1 ^ 2 := by nlinarith [sq_nonneg (x 0 - x 1)]
    have hcs_nonneg : 0 ≤ 2 * (Real.cosh t * Real.sinh t) := by positivity
    calc
      (Real.cosh t * x 0 + Real.sinh t * x 1) ^ 2 +
          (Real.sinh t * x 0 + Real.cosh t * x 1) ^ 2
        = (Real.cosh t ^ 2 + Real.sinh t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) +
            2 * (Real.cosh t * Real.sinh t) * (2 * (x 0 * x 1)) := by ring
      _ ≤ (Real.cosh t ^ 2 + Real.sinh t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) +
            2 * (Real.cosh t * Real.sinh t) * (x 0 ^ 2 + x 1 ^ 2) := by
          gcongr
      _ = (Real.cosh t + Real.sinh t) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = Real.exp t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by rw [hcs_eq]
  have hnorm_mix : ‖hyperbolicMixingFlow t x‖ ≤ Real.exp t * ‖x‖ :=
    le_of_sq_le_sq (by simpa [mul_pow] using hsq_mix) (by positivity)
  rw [dampedHyperbolicMixingFlow_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-2 * t))]
  calc
    Real.exp (-2 * t) * ‖hyperbolicMixingFlow t x‖
      ≤ Real.exp (-2 * t) * (Real.exp t * ‖x‖) := by gcongr
    _ = (Real.exp (-2 * t) * Real.exp t) * ‖x‖ := by ring
    _ = Real.exp (-t) * ‖x‖ := by
        rw [← Real.exp_add, show (-2 * t) + t = -t by ring]

/-- Every positive semiorbit of `dampedHyperbolicMixingFlow` is bounded in `closedBall 0 ‖x‖`, hence
has compact closure. -/
theorem isCompact_closure_posSemiorbit_dampedHyperbolicMixingFlow
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (closure (posSemiorbit dampedHyperbolicMixingFlow x)) := by
  have hsub : posSemiorbit dampedHyperbolicMixingFlow x ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖x‖ := by
    rintro y ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    calc
      ‖dampedHyperbolicMixingFlow t x‖ ≤ Real.exp (-t) * ‖x‖ :=
        norm_dampedHyperbolicMixingFlow_le ht x
      _ ≤ 1 * ‖x‖ := by gcongr
      _ = ‖x‖ := one_mul ‖x‖
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖x‖).of_isClosed_subset
    isClosed_closure (isClosed_closedBall.closure_subset_iff.mpr hsub)

private lemma closure_chronologicalFuture_nonnegOrthantConeField
    (p : EuclideanSpace ℝ (Fin 2)) :
    closure (chronologicalFuture nonnegOrthantConeField p) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ≤ y i} := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ≤ y i} := by
    rw [show {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ≤ y i} =
        ⋂ i : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | p i ≤ y i} by ext; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
  apply subset_antisymm
  · refine hclosed.closure_subset_iff.mpr ?_
    intro y hy i
    rw [mem_chronologicalFuture_iff, conalSLe_nonnegOrthantConeField_iff] at hy
    exact (hy i).le
  · intro y hy
    rw [mem_closure_iff_seq_limit]
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      y + (1 / ((n : ℝ) + 1)) • (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    refine ⟨u, fun n ↦ ?_, ?_⟩
    · rw [mem_chronologicalFuture_iff, conalSLe_nonnegOrthantConeField_iff]
      intro j
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : (((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] :
          EuclideanSpace ℝ (Fin 2)) j) = 1 := by
        fin_cases j <;> simp
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, mul_one]
      linarith [hy j]
    · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add
        (hinv.smul (tendsto_const_nhds (x := ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] :
          EuclideanSpace ℝ (Fin 2)))))

private lemma closure_chronologicalPast_nonnegOrthantConeField
    (p : EuclideanSpace ℝ (Fin 2)) :
    closure (chronologicalPast nonnegOrthantConeField p) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ≤ p i} := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ≤ p i} := by
    rw [show {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ≤ p i} =
        ⋂ i : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | y i ≤ p i} by ext; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i) continuous_const
  apply subset_antisymm
  · refine hclosed.closure_subset_iff.mpr ?_
    intro y hy i
    rw [mem_chronologicalPast_iff, conalSLe_nonnegOrthantConeField_iff] at hy
    exact (hy i).le
  · intro y hy
    rw [mem_closure_iff_seq_limit]
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      y - (1 / ((n : ℝ) + 1)) • (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    refine ⟨u, fun n ↦ ?_, ?_⟩
    · rw [mem_chronologicalPast_iff, conalSLe_nonnegOrthantConeField_iff]
      intro j
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : (((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] :
          EuclideanSpace ℝ (Fin 2)) j) = 1 := by
        fin_cases j <;> simp
      simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1, mul_one]
      linarith [hy j]
    · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.sub
        (hinv.smul (tendsto_const_nhds (x := ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] :
          EuclideanSpace ℝ (Fin 2)))))

/-- `nonnegOrthantConeField` has continuous chronological future and past sets (hypothesis
**(H3)**). -/
theorem hasContinuousChronologicalSets_nonnegOrthantConeField :
    HasContinuousChronologicalSets nonnegOrthantConeField := by
  refine ⟨fun p ↦ ⟨isInnerContinuousAt_chronologicalFuture
      isPointedSolid_nonnegOrthantConeField
      isContinuous_nonnegOrthantConeField.isLowerSemicontinuous p, ?_⟩,
    fun p ↦ ⟨isInnerContinuousAt_chronologicalPast
      isPointedSolid_nonnegOrthantConeField
      isContinuous_nonnegOrthantConeField.isLowerSemicontinuous p, ?_⟩⟩
  · intro K hK hKsub
    by_cases hKne : K.Nonempty
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ max (p 0 - y 0) (p 1 - y 1)
      have hf_cont : Continuous f :=
        (continuous_const.sub (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).max
          (continuous_const.sub (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
      obtain ⟨m, hmK, hm_min⟩ := hK.exists_isMinOn hKne hf_cont.continuousOn
      have hm_not : m ∉ closure (chronologicalFuture nonnegOrthantConeField p) := hKsub hmK
      rw [closure_chronologicalFuture_nonnegOrthantConeField] at hm_not
      simp only [mem_ofPred_eq, not_forall, not_le] at hm_not
      have hm_pos : 0 < f m := by
        rcases hm_not with ⟨i, hi⟩
        fin_cases i
        · exact lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)
        · exact lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right _ _)
      refine eventually_nhds_iff.mpr ⟨Metric.ball p (f m / 2), fun q hq y hyK ↦ ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (half_pos hm_pos)⟩
      rw [mem_compl_iff, closure_chronologicalFuture_nonnegOrthantConeField, mem_ofPred_eq,
        not_forall]
      have hy_ge : f m ≤ f y := hm_min hyK
      have hqp_coord : ∀ i : Fin 2, |q i - p i| < f m / 2 := fun i ↦ by
        have hpi : |q i - p i| ≤ ‖q - p‖ := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (x := q - p) i
        exact hpi.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
      rcases le_max_iff.mp hy_ge with h0 | h1
      · refine ⟨0, fun hle ↦ ?_⟩
        have hlt := (abs_lt.mp (hqp_coord 0)).1
        linarith
      · refine ⟨1, fun hle ↦ ?_⟩
        have hlt := (abs_lt.mp (hqp_coord 1)).1
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim h
  · intro K hK hKsub
    by_cases hKne : K.Nonempty
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ max (y 0 - p 0) (y 1 - p 1)
      have hf_cont : Continuous f :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).sub continuous_const).max
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).sub continuous_const)
      obtain ⟨m, hmK, hm_min⟩ := hK.exists_isMinOn hKne hf_cont.continuousOn
      have hm_not : m ∉ closure (chronologicalPast nonnegOrthantConeField p) := hKsub hmK
      rw [closure_chronologicalPast_nonnegOrthantConeField] at hm_not
      simp only [mem_ofPred_eq, not_forall, not_le] at hm_not
      have hm_pos : 0 < f m := by
        rcases hm_not with ⟨i, hi⟩
        fin_cases i
        · exact lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)
        · exact lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right _ _)
      refine eventually_nhds_iff.mpr ⟨Metric.ball p (f m / 2), fun q hq y hyK ↦ ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (half_pos hm_pos)⟩
      rw [mem_compl_iff, closure_chronologicalPast_nonnegOrthantConeField, mem_ofPred_eq,
        not_forall]
      have hy_ge : f m ≤ f y := hm_min hyK
      have hqp_coord : ∀ i : Fin 2, |q i - p i| < f m / 2 := fun i ↦ by
        have hpi : |q i - p i| ≤ ‖q - p‖ := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (x := q - p) i
        exact hpi.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
      rcases le_max_iff.mp hy_ge with h0 | h1
      · refine ⟨0, fun hle ↦ ?_⟩
        have hlt := (abs_lt.mp (hqp_coord 0)).2
        linarith
      · refine ⟨1, fun hle ↦ ?_⟩
        have hlt := (abs_lt.mp (hqp_coord 1)).2
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim h

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is recurrent under `dampedHyperbolicMixingFlow`. -/
theorem zero_mem_recurrentSet_dampedHyperbolicMixingFlow :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ recurrentSet dampedHyperbolicMixingFlow := by
  rw [mem_recurrentSet_iff, isRecurrentPt_iff, Flow.mem_omegaLimitPt_iff_mapClusterPt]
  have hconst : (fun t : ℝ ↦ dampedHyperbolicMixingFlow t (0 : EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ 0 :=
    funext fun t ↦ map_zero (dampedHyperbolicMixingCLM t)
  rw [hconst]
  exact tendsto_const_nhds.mapClusterPt

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` lies in its own future chronological boundary
$\partial I^+(0)$ for `nonnegOrthantConeField`. -/
theorem zero_mem_chronologicalFutureBoundary_nonnegOrthantConeField :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      chronologicalFutureBoundary nonnegOrthantConeField (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_chronologicalFutureBoundary_iff]
  refine ⟨?_, ?_⟩
  · rw [closure_chronologicalFuture_nonnegOrthantConeField]
    intro _; exact le_rfl
  · rw [mem_chronologicalFuture_iff, conalSLe_nonnegOrthantConeField_iff]
    push Not
    exact ⟨0, le_rfl⟩

end DampedHyperbolicPlanar

section HomogeneousWitnessAndCounterexample

local instance instConnectedSpaceMultiplicativePlanar :
    ConnectedSpace (Multiplicative (EuclideanSpace ℝ (Fin 2))) :=
  inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 2)))

/-- Translation action of `Multiplicative ℝ²` on `ℝ²`. -/
local instance instMulActionMultiplicativePlanar :
    MulAction (Multiplicative (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2)) where
  smul g x := g.toAdd + x
  one_smul x := by
    change (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))).toAdd + x = x
    rw [toAdd_one, zero_add]
  mul_smul g₁ g₂ x := by
    change (g₁ * g₂).toAdd + x = g₁.toAdd + (g₂.toAdd + x)
    rw [toAdd_mul, add_assoc]

local instance instIsPretransitiveMultiplicativePlanar :
    MulAction.IsPretransitive (Multiplicative (EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace ℝ (Fin 2)) where
  exists_smul_eq x y := ⟨Multiplicative.ofAdd (y - x), sub_add_cancel y x⟩

local instance instContMDiffSMulMultiplicativePlanar :
    ContMDiffSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Multiplicative (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2)) where
  contMDiff_smul := by
    change ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2)
    exact contMDiff_add (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)

/-- Standard Euclidean Riemannian bundle pulled back to `Multiplicative ℝ²`. -/
noncomputable local instance instRiemannianBundleMultiplicativePlanar :
    RiemannianBundle (fun g : Multiplicative (EuclideanSpace ℝ (Fin 2)) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g) :=
  ⟨{ inner := fun g ↦ (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).inner g.toAdd
     symm := fun g ↦ (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).symm g.toAdd
     pos := fun g ↦ (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).pos g.toAdd
     continuousAt := fun g ↦
       (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).toRiemannianMetric.continuousAt
         g.toAdd
     isVonNBounded := fun g ↦
       (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).isVonNBounded g.toAdd }⟩

private lemma norm_tangentSpace_multiplicativePlanar
    {g : Multiplicative (EuclideanSpace ℝ (Fin 2))}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g} :
    ‖v‖ = ‖NormedSpace.fromTangentSpace g.toAdd v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

private lemma nnnorm_tangentSpace_multiplicativePlanar
    {g : Multiplicative (EuclideanSpace ℝ (Fin 2))}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g} :
    ‖v‖₊ = ‖NormedSpace.fromTangentSpace g.toAdd v‖₊ := by
  rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
  exact norm_tangentSpace_multiplicativePlanar

private lemma enorm_tangentSpace_multiplicativePlanar
    {g : Multiplicative (EuclideanSpace ℝ (Fin 2))}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g} :
    ‖v‖ₑ = ‖NormedSpace.fromTangentSpace g.toAdd v‖ₑ := by
  change (‖v‖₊ : ℝ≥0∞) = (‖NormedSpace.fromTangentSpace g.toAdd v‖₊ : ℝ≥0∞)
  rw [nnnorm_tangentSpace_multiplicativePlanar]

private lemma hasMFDerivAt_toAdd_planar (x : Multiplicative (EuclideanSpace ℝ (Fin 2))) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Multiplicative.toAdd : Multiplicative (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2))
      x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨continuous_id.continuousAt, (hasFDerivAt_id x.toAdd).hasFDerivWithinAt⟩

private lemma hasMFDerivAt_ofAdd_planar (x : EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Multiplicative.ofAdd : EuclideanSpace ℝ (Fin 2) →
        Multiplicative (EuclideanSpace ℝ (Fin 2)))
      x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨continuous_id.continuousAt, (hasFDerivAt_id x).hasFDerivWithinAt⟩

private lemma contMDiff_toAdd_planar :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (Multiplicative.toAdd : Multiplicative (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2)) :=
  contMDiff_id

private lemma contMDiff_ofAdd_planar :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (Multiplicative.ofAdd : EuclideanSpace ℝ (Fin 2) →
        Multiplicative (EuclideanSpace ℝ (Fin 2))) :=
  contMDiff_id

local instance instIsRiemannianManifoldMultiplicativePlanar :
    @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Multiplicative (EuclideanSpace ℝ (Fin 2)))
      _
      (inferInstance :
        PseudoMetricSpace (Multiplicative (EuclideanSpace ℝ (Fin 2)))).toPseudoEMetricSpace
      _ _ := by
  refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
  · simp only [riemannianEDist_def, le_iInf_iff]
    intro γ hγ
    let γ₀ : ℝ → Multiplicative (EuclideanSpace ℝ (Fin 2)) := γ ∘ projIcc 0 1 zero_le_one
    let e : ℝ → EuclideanSpace ℝ (Fin 2) := Multiplicative.toAdd ∘ γ₀
    have hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 γ₀ (Icc 0 1) :=
      hγ.comp_contMDiffOn contMDiffOn_projIcc
    have he_cmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 e (Icc 0 1) :=
      contMDiff_toAdd_planar.comp_contMDiffOn hγ₀
    have D : ContDiffOn ℝ 1 e (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp he_cmd
    rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc,
      pathELength_eq_lintegral_mfderivWithin_Icc]
    have hlint :
        (∫⁻ t in Icc (0 : ℝ) 1,
            ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ₀ (Icc 0 1) t 1‖ₑ) =
          ∫⁻ t in Icc (0 : ℝ) 1, ‖fderivWithin ℝ e (Icc 0 1) t 1‖ₑ := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) t
        (hasMFDerivAt_toAdd_planar (γ₀ t)).mdifferentiableAt
        (hγ₀.mdifferentiableOn one_ne_zero t ht)
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
      rw [(hasMFDerivAt_toAdd_planar (γ₀ t)).mfderiv] at hcomp
      have hv :
          NormedSpace.fromTangentSpace (γ₀ t).toAdd
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ₀ (Icc 0 1) t 1) =
            fderivWithin ℝ e (Icc 0 1) t 1 := by
        have h1 := DFunLike.congr_fun hcomp 1
        rw [mfderivWithin_eq_fderivWithin] at h1
        exact h1.symm
      rw [enorm_tangentSpace_multiplicativePlanar, hv]
    rw [hlint]
    conv_lhs =>
      change edist x.toAdd y.toAdd
      rw [edist_comm, eDist_eq_eNorm_sub, show x.toAdd = e 0 by simp [e, γ₀],
        show y.toAdd = e 1 by simp [e, γ₀]]
    exact (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc D zero_le_one).trans_eq rfl
  · let e : ℝ → EuclideanSpace ℝ (Fin 2) :=
      ContinuousAffineMap.lineMap (R := ℝ) x.toAdd y.toAdd
    let γ : ℝ → Multiplicative (EuclideanSpace ℝ (Fin 2)) := Multiplicative.ofAdd ∘ e
    have he_cmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 e (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr
        (ContinuousAffineMap.lineMap (R := ℝ) x.toAdd y.toAdd).contDiff.contDiffOn
    have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 γ (Icc 0 1) :=
      contMDiff_ofAdd_planar.comp_contMDiffOn he_cmd
    have hle : riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x y ≤
        pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ 0 1 :=
      riemannianEDist_le_pathELength hγ_cmd (by simp [γ, e, ContinuousAffineMap.coe_lineMap_eq])
        (by simp [γ, e, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
    refine hle.trans_eq ?_
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    have hlint :
        (∫⁻ t in Icc (0 : ℝ) 1,
            ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Icc 0 1) t 1‖ₑ) =
          ∫⁻ t in Icc (0 : ℝ) 1, ‖fderivWithin ℝ e (Icc 0 1) t 1‖ₑ := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) t
        (hasMFDerivAt_ofAdd_planar (e t)).mdifferentiableAt
        (he_cmd.mdifferentiableOn one_ne_zero t ht)
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
      rw [(hasMFDerivAt_ofAdd_planar (e t)).mfderiv] at hcomp
      have hv :
          NormedSpace.fromTangentSpace (γ t).toAdd
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (Icc 0 1) t 1) =
            fderivWithin ℝ e (Icc 0 1) t 1 := by
        have h1 := DFunLike.congr_fun hcomp 1
        rw [mfderivWithin_eq_fderivWithin] at h1
        exact h1
      rw [enorm_tangentSpace_multiplicativePlanar, hv]
    rw [hlint]
    exact lintegral_fderiv_lineMap_eq_edist

/-- The concrete 2-dimensional homogeneous strongly differentially positive system
`(Multiplicative ℝ², ℝ², nonnegOrthantConeField, dampedHyperbolicMixingFlow)`. -/
theorem dampedHyperbolicSDP :
    IsHomogeneousSDPSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Multiplicative (EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      nonnegOrthantConeField dampedHyperbolicMixingFlow where
  hMetricG a x v w := by
    have hm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (a * ·) x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      have h' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ a.toAdd + y) x.toAdd
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
        ((hasFDerivAt_id x.toAdd).const_add a.toAdd).hasMFDerivAt
      exact h'
    rw [hm.mfderiv]
    rfl
  hMetricM g x v w := by
    have hm : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (g • ·) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g.toAdd + y) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      exact ((hasFDerivAt_id x).const_add g.toAdd).fderiv
    rw [hm]
    rfl
  hSolid := isPointedSolid_nonnegOrthantConeField
  hHomog g x := by
    have hm : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (g • ·) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g.toAdd + y) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      exact ((hasFDerivAt_id x).const_add g.toAdd).fderiv
    rw [hm]
    exact Set.ext fun v ↦ ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  hQuasiClosed := isQuasiClosedConalOrder_nonnegOrthantConeField
  hChronoCont := hasContinuousChronologicalSets_nonnegOrthantConeField
  hFlowC1 t := (dampedHyperbolicMixingCLM t).contDiff.contMDiff
  hSDP := isStronglyDiffPositive_dampedHyperbolicMixingFlow
  hCompactOrbit := isCompact_closure_posSemiorbit_dampedHyperbolicMixingFlow

/-- **Non-vacuity witness**: the 2-dimensional system `dampedHyperbolicSDP` satisfies all
standing hypotheses **(H1)–(H4)** (`IsHomogeneousSDPSystem`), its origin $0$ is recurrent, lies
on $\partial I^+(0)$, satisfies $0 \in \omega_\varphi(0)$, and satisfies the intersection and
component-dichotomy conclusions of Lemma `\ref{endpoint}` and Theorem `\ref{Thm_2.1}`. -/
theorem dampedHyperbolicSDP_nonvacuity :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ recurrentSet dampedHyperbolicMixingFlow ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      chronologicalFutureBoundary nonnegOrthantConeField (0 : EuclideanSpace ℝ (Fin 2)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      dampedHyperbolicMixingFlow.omegaLimitPt (0 : EuclideanSpace ℝ (Fin 2)) ∧
    (IsStronglyConalOrderedSet nonnegOrthantConeField
        (connectedComponentIn (birkhoffCenter dampedHyperbolicMixingFlow) 0) ∨
      IsConalUnorderedSet nonnegOrthantConeField
        (connectedComponentIn (birkhoffCenter dampedHyperbolicMixingFlow) 0)) :=
  ⟨zero_mem_recurrentSet_dampedHyperbolicMixingFlow,
   zero_mem_chronologicalFutureBoundary_nonnegOrthantConeField,
   zero_mem_recurrentSet_dampedHyperbolicMixingFlow,
   dampedHyperbolicSDP.birkhoffCenter_connectedComponent_dichotomy 0⟩

/-- **Formal disproof of unguarded Proposition `\ref{notin}`**: the literal universal claim of
Proposition `\ref{notin}` in `arXiv:2608.14980v1`—stating that $x, z \in \mathcal{R}(\varphi)$
with $z \in \partial I^+(x) \cup \partial I^-(x)$ implies $x \notin \omega_\varphi(z)$ without
assuming $z \ne x$—is false, as witnessed at $x = z = 0$ by `dampedHyperbolicSDP`. -/
theorem erratum_notin_counterexample :
    ¬ (∀ {E_G : Type} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
        {H_G : Type} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
        {G : Type} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
        [ConnectedSpace G]
        [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
        {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
        {C : ConeField I M} {φ : Flow ℝ M},
        IsHomogeneousSDPSystem I_G G I M C φ →
        ∀ {x z : M}, x ∈ recurrentSet φ → z ∈ recurrentSet φ →
          z ∈ chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x →
          x ∉ φ.omegaLimitPt z) := by
  intro hclaim
  exact hclaim dampedHyperbolicSDP
    zero_mem_recurrentSet_dampedHyperbolicMixingFlow
    zero_mem_recurrentSet_dampedHyperbolicMixingFlow
    (Or.inl zero_mem_chronologicalFutureBoundary_nonnegOrthantConeField)
    zero_mem_recurrentSet_dampedHyperbolicMixingFlow

end HomogeneousWitnessAndCounterexample

end Papers.arxiv_2608_14980

end

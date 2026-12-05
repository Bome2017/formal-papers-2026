module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.SocialNetworkModel
public import Papers.arxiv_2610_34433.Convergence
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Verification of Assumptions 3.1–3.5 and Convergence in Probability for Opinion Dynamics

Formalizes Appendix A.2 of `arXiv:2610.34433` under standard Lean axioms, together with the
concrete `p = 2, b_min = 1 / 3` two-node network witness:
- Primal `ℓ₁` norm (`l1Seminorm` wrapping `EuclideanSpace.l1Norm`), dual `ℓ∞` norm
  (`dualNorm_l1Seminorm`), simplex diameters `R = 2`, `RStar = 1`, and relative interior
  `intrinsicInterior ℝ (stdSimplex (Fin (p + 1)))`;
- Negative entropy (`Convex.negEntropy`), KL-divergence Bregman divergence, Pinsker's inequality,
  `1`-strong convexity (`isStronglyConvexWrt_negEntropy`), and entropic mirror descent closed form
  (`entropicStep`);
- Node objective `fNodeM`, stochastic gradient `gNodeM`, subgradient bounds `A₁, A₂`, standing
  assumptions 3.1–3.5, convergence in probability (`O(T⁻¹/²)` / `O(log T / √T)`), and the
  `p = 2, b_min = 1 / 3` directed 2-node network instantiation.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace Gradient BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2610_34433

/-! ### Primal `ℓ₁` norm, dual `ℓ∞` norm, simplex diameters, and relative interior -/

/-- Primal `ℓ₁` seminorm on `EuclideanSpace ℝ (Fin d)`, wrapping `EuclideanSpace.l1Norm`. -/
noncomputable def l1Seminorm (d : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
  Seminorm.of (EuclideanSpace.l1Norm (ι := Fin d)) EuclideanSpace.l1Norm_add_le
    fun a x ↦ by rw [EuclideanSpace.l1Norm_smul, Real.norm_eq_abs]

/-- Unapplied definitional equality for `l1Seminorm`. -/
theorem l1Seminorm_def (d : ℕ) :
    l1Seminorm d =
      Seminorm.of (EuclideanSpace.l1Norm (ι := Fin d)) EuclideanSpace.l1Norm_add_le
        fun a x ↦ by rw [EuclideanSpace.l1Norm_smul, Real.norm_eq_abs] := by rfl

/-- Evaluation formula for `l1Seminorm`. -/
@[simp]
theorem l1Seminorm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    l1Seminorm d x = EuclideanSpace.l1Norm x := by rfl

/-- `l1Seminorm d` is a genuine norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem isNormSeminorm_l1Seminorm (d : ℕ) : IsNormSeminorm (l1Seminorm d) :=
  fun x hx ↦ (EuclideanSpace.l1Norm_eq_zero_iff x).mp (by simpa [l1Seminorm_apply] using hx)

/-- Exact computation of the dual norm of `l1Seminorm (p + 1)` as the `ℓ∞` norm
`sup_k |y k|`. -/
theorem dualNorm_l1Seminorm (p : ℕ) (y : EuclideanSpace ℝ (Fin (p + 1))) :
    dualNorm (l1Seminorm (p + 1)) y = Finset.univ.sup' Finset.univ_nonempty fun k ↦ |y k| := by
  let supY : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |y k|
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ∑ k : Fin (p + 1), |z k| ≤ 1 := by
      simpa [l1Seminorm_apply, EuclideanSpace.l1Norm_def] using hz
    have hsup_nn : 0 ≤ supY :=
      (abs_nonneg (y 0)).trans (Finset.le_sup' (fun k : Fin (p + 1) ↦ |y k|) (Finset.mem_univ 0))
    calc
      ⟪y, z⟫_ℝ = ∑ k : Fin (p + 1), z k * y k := by
        simp [PiLp.inner_apply, RCLike.inner_apply]
      _ ≤ ∑ k : Fin (p + 1), |z k| * |y k| :=
        Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq (abs_mul (z k) (y k))
      _ ≤ ∑ k : Fin (p + 1), |z k| * supY :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ k)) (abs_nonneg (z k))
      _ = (∑ k : Fin (p + 1), |z k|) * supY := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * supY := mul_le_mul_of_nonneg_right hz1 hsup_nn
      _ = supY := one_mul _
  · refine Finset.sup'_le _ _ fun k _ ↦ le_csSup
      (bddAbove_dualNorm_image (isNormSeminorm_l1Seminorm (p + 1)) y) ?_
    let s : ℝ := if 0 ≤ y k then 1 else -1
    let z : EuclideanSpace ℝ (Fin (p + 1)) := WithLp.toLp 2 fun j ↦ if j = k then s else 0
    refine ⟨z, ?_, ?_⟩
    · have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      simp [l1Seminorm_apply, EuclideanSpace.l1Norm_def, z, apply_ite abs, hs]
    · have hsy : s * y k = |y k| := by
        dsimp [s]
        split_ifs with hy
        · rw [one_mul, abs_of_nonneg hy]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hy)]
      simp [PiLp.inner_apply, RCLike.inner_apply, z, hsy]

/-- Primal `ℓ₁` diameter `R = 2` on `Optimization.stdSimplex (Fin d)`. -/
theorem l1Seminorm_sub_le_two {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Optimization.stdSimplex (Fin d)) (hv : v ∈ Optimization.stdSimplex (Fin d)) :
    l1Seminorm d (u - v) ≤ 2 := by
  rw [Optimization.mem_stdSimplex_iff] at hu hv
  have hnorm (w : EuclideanSpace ℝ (Fin d)) (hw : (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1) :
      l1Seminorm d w = 1 := by
    rw [l1Seminorm_apply, EuclideanSpace.l1Norm_def]
    simpa [abs_of_nonneg (hw.1 _)] using
      (Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hw.1 k)).trans hw.2
  calc
    l1Seminorm d (u - v) ≤ l1Seminorm d u + l1Seminorm d (-v) := map_add_le_add _ u (-v)
    _ = l1Seminorm d u + l1Seminorm d v := by rw [map_neg_eq_map]
    _ = 2 := by rw [hnorm u hu, hnorm v hv]; norm_num

/-- Dual `ℓ∞` diameter `RStar = 1` on `Optimization.stdSimplex (Fin (p + 1))`. -/
theorem dualNorm_l1Seminorm_sub_le_one {p : ℕ} {u v : EuclideanSpace ℝ (Fin (p + 1))}
    (hu : u ∈ Optimization.stdSimplex (Fin (p + 1)))
    (hv : v ∈ Optimization.stdSimplex (Fin (p + 1))) :
    dualNorm (l1Seminorm (p + 1)) (u - v) ≤ 1 := by
  rw [Optimization.mem_stdSimplex_iff] at hu hv
  rw [dualNorm_l1Seminorm]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hu1 : u k ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ k)).trans_eq hu.2
  have hv1 : v k ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ k)).trans_eq hv.2
  rw [PiLp.sub_apply]
  exact abs_le.mpr ⟨by linarith [hu.1 k, hv1], by linarith [hv.1 k, hu1]⟩

private theorem sum_eq_one_of_mem_affineSpan_stdSimplex {p : ℕ}
    {z : EuclideanSpace ℝ (Fin (p + 1))}
    (hz : z ∈ affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1)))) :
    ∑ k : Fin (p + 1), z k = 1 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (p + 1))) :=
    { carrier := {x | ∑ k, x k = 1}
      smul_vsub_vadd_mem' := fun c x y w hx hy hw ↦ by
        simp only [mem_ofPred_eq, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul] at hx hy hw ⊢
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx, hy, hw]
        ring }
  have hle : affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1))) ≤ H :=
    affineSpan_le.mpr fun x hx ↦ (Optimization.mem_stdSimplex_iff.mp hx).2
  exact hle hz

/-- Relative interior of the standard simplex `Δ`: points of `stdSimplex` with strictly positive
coordinates everywhere. -/
theorem intrinsicInterior_stdSimplex (p : ℕ) :
    intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1))) =
      {u ∈ Optimization.stdSimplex (Fin (p + 1)) | ∀ k, 0 < u k} := by
  ext u
  constructor
  · intro hu
    have hu_mem : u ∈ Optimization.stdSimplex (Fin (p + 1)) := intrinsicInterior_subset hu
    refine ⟨hu_mem, fun k ↦ ?_⟩
    obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hu
    by_contra hle
    have hu0 : (y : EuclideanSpace ℝ (Fin (p + 1))) k = 0 :=
      le_antisymm (not_lt.mp hle) ((Optimization.mem_stdSimplex_iff.mp hu_mem).1 k)
    let e : EuclideanSpace ℝ (Fin (p + 1)) :=
      WithLp.toLp 2 fun j ↦ if j = k then (1 : ℝ) else 0
    have he : e ∈ Optimization.stdSimplex (Fin (p + 1)) := by
      rw [Optimization.mem_stdSimplex_iff]
      refine ⟨fun j ↦ by dsimp [e]; split_ifs <;> norm_num, by simp [e]⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    let t : ℝ := -min (1 / 2 : ℝ) (δ / (2 * (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1)))
    have ht_neg : t < 0 := by
      have hmin_pos : 0 < min (1 / 2 : ℝ)
          (δ / (2 * (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1))) :=
        lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      linarith
    have hpt_mem : (y : EuclideanSpace ℝ (Fin (p + 1))) + t • (e - y) ∈
        affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1))) := by
      have heq : (y : EuclideanSpace ℝ (Fin (p + 1))) + t • (e - y) =
          t • (e -ᵥ (y : EuclideanSpace ℝ (Fin (p + 1)))) +ᵥ
            (y : EuclideanSpace ℝ (Fin (p + 1))) := by
        rw [vsub_eq_sub, vadd_eq_add]; abel
      rw [heq]
      exact AffineSubspace.smul_vsub_vadd_mem _ t (subset_affineSpan _ _ he) y.2 y.2
    let z : affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1))) := ⟨_, hpt_mem⟩
    have hdist : dist z y < δ := by
      rw [Subtype.dist_eq, dist_eq_norm, show (z : EuclideanSpace ℝ (Fin (p + 1))) - y =
          t • (e - y) by simp [z], norm_smul, Real.norm_eq_abs, abs_of_neg ht_neg]
      have h1 : -t ≤ δ / (2 * (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1)) := by
        dsimp [t]; linarith [min_le_right (1 / 2 : ℝ)
          (δ / (2 * (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1)))]
      have hden : 0 < ‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1 := by positivity
      calc
        (-t) * ‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖
            ≤ (δ / (2 * (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1))) *
              ‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < (δ / (2 * (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1))) *
              (‖e - (y : EuclideanSpace ℝ (Fin (p + 1)))‖ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hδ_pos (by positivity))
        _ = δ / 2 := by field_simp [hden.ne']
        _ < δ := half_lt_self hδ_pos
    have hz_mem : (z : EuclideanSpace ℝ (Fin (p + 1))) ∈ Optimization.stdSimplex (Fin (p + 1)) :=
      mem_preimage.mp (interior_subset (hδ_ball hdist))
    have hzk_nn : 0 ≤ (z : EuclideanSpace ℝ (Fin (p + 1))) k :=
      (Optimization.mem_stdSimplex_iff.mp hz_mem).1 k
    have hzk_eq : (z : EuclideanSpace ℝ (Fin (p + 1))) k = t := by
      simp [z, e, hu0]
    linarith
  · rintro ⟨hu_mem, hu_pos⟩
    rw [mem_intrinsicInterior]
    refine ⟨⟨u, subset_affineSpan _ _ hu_mem⟩, ?_, rfl⟩
    let U : Set (affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1)))) :=
      ⋂ k : Fin (p + 1), (fun z : affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1))) ↦
        (z : EuclideanSpace ℝ (Fin (p + 1))) k) ⁻¹' Set.Ioi 0
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp continuous_subtype_val)
    have hu_U : (⟨u, subset_affineSpan _ _ hu_mem⟩ :
        affineSpan ℝ (Optimization.stdSimplex (Fin (p + 1)))) ∈ U := by
      simp [U, hu_pos]
    have hU_sub : U ⊆ (↑) ⁻¹' Optimization.stdSimplex (Fin (p + 1)) := fun z hz ↦ by
      rw [mem_preimage, Optimization.mem_stdSimplex_iff]
      refine ⟨fun k ↦ (mem_Ioi.mp ((mem_iInter.mp hz) k)).le,
        sum_eq_one_of_mem_affineSpan_stdSimplex z.2⟩
    exact interior_maximal hU_sub hU_open hu_U

/-! ### Negative entropy, Bregman divergence, Pinsker's inequality, and strong convexity -/

private lemma mem_probSimplexInt_of_mem_relint {p : ℕ} {v : EuclideanSpace ℝ (Fin (p + 1))}
    (hv : v ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1)))) :
    v ∈ Convex.probSimplexInt (Fin (p + 1)) := by
  rw [Convex.mem_probSimplexInt_iff, Convex.mem_probSimplex_iff]
  exact ⟨Optimization.mem_stdSimplex_iff.mp (intrinsicInterior_subset hv),
    ((intrinsicInterior_stdSimplex p ▸ hv)).2⟩

/-- Identification of the Bregman divergence of `Convex.negEntropy` with
`InformationTheory.discreteKLDiv` on `stdSimplex` × `relint(stdSimplex)`. -/
theorem bregmanDivergence_negEntropy_eq_discreteKLDiv {p : ℕ}
    {u v : EuclideanSpace ℝ (Fin (p + 1))} (hu : u ∈ Optimization.stdSimplex (Fin (p + 1)))
    (hv : v ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1)))) :
    bregmanDivergence Convex.negEntropy u v = InformationTheory.discreteKLDiv u v := by
  have hv_mem := Optimization.mem_stdSimplex_iff.mp (intrinsicInterior_subset hv)
  have hu_mem := Optimization.mem_stdSimplex_iff.mp hu
  have hv_pos : ∀ k, 0 < v k := ((intrinsicInterior_stdSimplex p ▸ hv)).2
  rw [(Convex.hasFDerivAt_negEntropy_of_mem_probSimplexInt
      (mem_probSimplexInt_of_mem_relint hv)).bregmanDivergence_eq u,
    innerSL_apply_apply, Convex.negEntropy_def, Convex.negEntropy_def,
    InformationTheory.discreteKLDiv_eq_sum]
  have hinner :
      ⟪WithLp.toLp 2 (fun k ↦ Real.log (v k) + 1), u - v⟫_ℝ =
        ∑ k : Fin (p + 1), (u k - v k) * (Real.log (v k) + 1) := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hinner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsum0 : ∑ k : Fin (p + 1), (u k - v k) = 0 := by
    rw [Finset.sum_sub_distrib, hu_mem.2, hv_mem.2, sub_self]
  rw [← sub_zero (∑ k : Fin (p + 1), u k * Real.log (u k / v k)), ← hsum0,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases huk : u k = 0
  · simp [huk]; ring
  · rw [Real.log_div huk (hv_pos k).ne']
    ring

/-- Discrete Pinsker's inequality via `TauCeti.two_mul_sq_measureReal_sub_le_klDiv` and
`TauCeti.klDiv_eq_ofReal_sum_log_singleton`: `(1 / 2) ‖u - v‖_1^2 ≤ discreteKLDiv u v`. -/
theorem discreteKLDiv_ge_half_sq_l1Seminorm {p : ℕ} {u v : EuclideanSpace ℝ (Fin (p + 1))}
    (hu : u ∈ Optimization.stdSimplex (Fin (p + 1)))
    (hv : v ∈ Optimization.stdSimplex (Fin (p + 1)))
    (hsupp : ∀ k, v k = 0 → u k = 0) :
    (1 / 2 : ℝ) * l1Seminorm (p + 1) (u - v) ^ 2 ≤ InformationTheory.discreteKLDiv u v := by
  classical
  have hu_mem := Optimization.mem_stdSimplex_iff.mp hu
  have hv_mem := Optimization.mem_stdSimplex_iff.mp hv
  let α := {k : Fin (p + 1) // v k ≠ 0}
  have hsum_u : ∑ k : α, u k.1 = 1 := by
    have h0 : ∑ k : {k : Fin (p + 1) // ¬ v k ≠ 0}, u k.1 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hsupp k.1 (not_not.mp k.2)
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k ↦ v k ≠ 0) (fun k ↦ u k)
    linarith [hu_mem.2]
  have hsum_v : ∑ k : α, v k.1 = 1 := by
    have h0 : ∑ k : {k : Fin (p + 1) // ¬ v k ≠ 0}, v k.1 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ not_not.mp k.2
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k ↦ v k ≠ 0) (fun k ↦ v k)
    linarith [hv_mem.2]
  have hpmf_u : ∑ k : α, ENNReal.ofReal (u k.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hu_mem.1 k.1), hsum_u, ENNReal.ofReal_one]
  have hpmf_v : ∑ k : α, ENNReal.ofReal (v k.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hv_mem.1 k.1), hsum_v, ENNReal.ofReal_one]
  let μ : Measure α := (PMF.ofFintype (fun k : α ↦ ENNReal.ofReal (u k.1)) hpmf_u).toMeasure
  let ν : Measure α := (PMF.ofFintype (fun k : α ↦ ENNReal.ofReal (v k.1)) hpmf_v).toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  have hμ_sing (k : α) : μ.real {k} = u k.1 := by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hu_mem.1 k.1)]
  have hν_sing (k : α) : ν.real {k} = v k.1 := by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv_mem.1 k.1)]
  have hν_ne (k : α) : ν {k} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), PMF.ofFintype_apply,
      ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_le_of_ne (hv_mem.1 k.1) k.2.symm
  have hkl :
      InformationTheory.klDiv μ ν = ENNReal.ofReal (InformationTheory.discreteKLDiv u v) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    congr 1
    simp_rw [hμ_sing, hν_sing, InformationTheory.discreteKLDiv_eq_sum]
    have h0 : ∑ k : {k : Fin (p + 1) // ¬ v k ≠ 0}, u k.1 * Real.log (u k.1 / v k.1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hsupp k.1 (not_not.mp k.2)]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k ↦ v k ≠ 0)
      (fun k ↦ u k * Real.log (u k / v k))
    linarith
  let sFin : Finset α := Finset.univ.filter fun k : α ↦ v k.1 ≤ u k.1
  let s : Set α := (sFin : Set α)
  have hs_diff : 2 * (μ.real s - ν.real s) = l1Seminorm (p + 1) (u - v) := by
    have hμs : μ.real s = ∑ k : α, if v k.1 ≤ u k.1 then u k.1 else 0 := by
      rw [← sum_measureReal_singleton sFin]
      simp [sFin, hμ_sing, Finset.sum_filter]
    have hνs : ν.real s = ∑ k : α, if v k.1 ≤ u k.1 then v k.1 else 0 := by
      rw [← sum_measureReal_singleton sFin]
      simp [sFin, hν_sing, Finset.sum_filter]
    have hsum0 : ∑ k : α, (u k.1 - v k.1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_u, hsum_v, sub_self]
    have hsub : μ.real s - ν.real s = ∑ k : α, if v k.1 ≤ u k.1 then u k.1 - v k.1 else 0 := by
      rw [hμs, hνs, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hl1_α : l1Seminorm (p + 1) (u - v) = ∑ k : α, |u k.1 - v k.1| := by
      rw [l1Seminorm_apply, EuclideanSpace.l1Norm_def]; simp_rw [PiLp.sub_apply]
      have h0 : ∑ k : {k : Fin (p + 1) // ¬ v k ≠ 0}, |u k.1 - v k.1| = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [not_not.mp k.2, hsupp k.1 (not_not.mp k.2)]
      have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k ↦ v k ≠ 0) (fun k ↦ |u k - v k|)
      linarith
    have htot : (∑ k : α, 2 * (if v k.1 ≤ u k.1 then u k.1 - v k.1 else 0)) -
        ∑ k : α, (u k.1 - v k.1) = ∑ k : α, |u k.1 - v k.1| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [abs_of_nonneg (sub_nonneg.mpr hk)]; ring
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hk))]; ring
    rw [hl1_α, hsub, Finset.mul_sum, ← htot, hsum0, sub_zero]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν)
    (MeasurableSet.of_discrete (s := s))
  have hsq_eq : 2 * (μ.real s - ν.real s) ^ 2 = (1 / 2 : ℝ) * l1Seminorm (p + 1) (u - v) ^ 2 := by
    rw [← hs_diff]; ring
  rw [hsq_eq, hkl] at hpinsker
  exact (ENNReal.ofReal_le_ofReal_iff (InformationTheory.discreteKLDiv_nonneg hu_mem.1 hv_mem.1
    hu_mem.2 hv_mem.2 hsupp)).mp hpinsker

/-- Strong convexity of `Convex.negEntropy` with modulus `μ = 1` with respect to
`l1Seminorm (p + 1)` on `Optimization.stdSimplex (Fin (p + 1))`. -/
theorem isStronglyConvexWrt_negEntropy (p : ℕ) :
    TauCeti.IsStronglyConvexWrt (Optimization.stdSimplex (Fin (p + 1))) (l1Seminorm (p + 1)) 1
      Convex.negEntropy := by
  rw [TauCeti.isStronglyConvexWrt_iff]
  refine ⟨Optimization.convex_stdSimplex, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp [zero_mul, one_mul]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp [zero_mul, one_mul]
  let w : EuclideanSpace ℝ (Fin (p + 1)) := a • u₁ + b • u₂
  have hw_mem : w ∈ Optimization.stdSimplex (Fin (p + 1)) :=
    Optimization.convex_stdSimplex hu₁ hu₂ ha hb hab
  have hsupp₁ : ∀ k, w k = 0 → u₁ k = 0 := fun k hk ↦ by
    have h1 := (Optimization.mem_stdSimplex_iff.mp hu₁).1 k
    have h2 := (Optimization.mem_stdSimplex_iff.mp hu₂).1 k
    have hcomb : a * u₁ k + b * u₂ k = 0 := by simpa [w] using hk
    nlinarith
  have hsupp₂ : ∀ k, w k = 0 → u₂ k = 0 := fun k hk ↦ by
    have h1 := (Optimization.mem_stdSimplex_iff.mp hu₁).1 k
    have h2 := (Optimization.mem_stdSimplex_iff.mp hu₂).1 k
    have hcomb : a * u₁ k + b * u₂ k = 0 := by simpa [w] using hk
    nlinarith
  have hkl₁ := discreteKLDiv_ge_half_sq_l1Seminorm hu₁ hw_mem hsupp₁
  have hkl₂ := discreteKLDiv_ge_half_sq_l1Seminorm hu₂ hw_mem hsupp₂
  have hw₁ : u₁ - w = b • (u₁ - u₂) := by
    ext k; simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show u₁ k - (a * u₁ k + b * u₂ k) = (a + b) * u₁ k - (a * u₁ k + b * u₂ k) by
      rw [hab, one_mul]]; ring
  have hw₂ : u₂ - w = (-a) • (u₁ - u₂) := by
    ext k; simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show u₂ k - (a * u₁ k + b * u₂ k) = (a + b) * u₂ k - (a * u₁ k + b * u₂ k) by
      rw [hab, one_mul]]; ring
  have hnorm₁ : l1Seminorm (p + 1) (u₁ - w) = b * l1Seminorm (p + 1) (u₁ - u₂) := by
    rw [hw₁, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hb_pos]
  have hnorm₂ : l1Seminorm (p + 1) (u₂ - w) = a * l1Seminorm (p + 1) (u₁ - u₂) := by
    rw [hw₂, map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos ha_pos]
  have hid : a * InformationTheory.discreteKLDiv u₁ w + b * InformationTheory.discreteKLDiv u₂ w =
      a * Convex.negEntropy u₁ + b * Convex.negEntropy u₂ - Convex.negEntropy w := by
    simp only [InformationTheory.discreteKLDiv_eq_sum, Convex.negEntropy_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hwk : w k = 0
    · simp [hwk, hsupp₁ k hwk, hsupp₂ k hwk]
    · have hw_eq : w k = a * u₁ k + b * u₂ k := rfl
      have hterm (x : ℝ) :
          a * (x * Real.log (x / w k)) = a * (x * Real.log x) - a * x * Real.log (w k) := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.log_div hx hwk]; ring
      have ht₁ := hterm (u₁ k)
      have ht₂ : b * (u₂ k * Real.log (u₂ k / w k)) =
          b * (u₂ k * Real.log (u₂ k)) - b * u₂ k * Real.log (w k) := by
        by_cases hx : u₂ k = 0
        · simp [hx]
        · rw [Real.log_div hx hwk]; ring
      rw [ht₁, ht₂]
      calc
        a * (u₁ k * Real.log (u₁ k)) - a * u₁ k * Real.log (w k) +
            (b * (u₂ k * Real.log (u₂ k)) - b * u₂ k * Real.log (w k))
            = a * (u₁ k * Real.log (u₁ k)) + b * (u₂ k * Real.log (u₂ k)) -
              (a * u₁ k + b * u₂ k) * Real.log (w k) := by ring
        _ = a * (u₁ k * Real.log (u₁ k)) + b * (u₂ k * Real.log (u₂ k)) -
              w k * Real.log (w k) := by rw [← hw_eq]
  rw [hnorm₁] at hkl₁
  rw [hnorm₂] at hkl₂
  have hmul := add_le_add (mul_le_mul_of_nonneg_left hkl₁ ha) (mul_le_mul_of_nonneg_left hkl₂ hb)
  have hquad : a * ((1 / 2 : ℝ) * (b * l1Seminorm (p + 1) (u₁ - u₂)) ^ 2) +
      b * ((1 / 2 : ℝ) * (a * l1Seminorm (p + 1) (u₁ - u₂)) ^ 2) =
      (1 / 2 : ℝ) * a * b * l1Seminorm (p + 1) (u₁ - u₂) ^ 2 := by
    calc
      a * ((1 / 2 : ℝ) * (b * l1Seminorm (p + 1) (u₁ - u₂)) ^ 2) +
          b * ((1 / 2 : ℝ) * (a * l1Seminorm (p + 1) (u₁ - u₂)) ^ 2)
          = (1 / 2 : ℝ) * a * b * (a + b) * l1Seminorm (p + 1) (u₁ - u₂) ^ 2 := by ring
      _ = (1 / 2 : ℝ) * a * b * l1Seminorm (p + 1) (u₁ - u₂) ^ 2 := by rw [hab, mul_one]
  change Convex.negEntropy w ≤ a * Convex.negEntropy u₁ + b * Convex.negEntropy u₂ -
    a * b * ((1 : ℝ) / 2 * l1Seminorm (p + 1) (u₁ - u₂) ^ 2)
  linarith

/-- `Convex.simplexBarycenter (Fin (p + 1))` lies in the relative interior of
`Optimization.stdSimplex (Fin (p + 1))`. -/
theorem simplexBarycenter_mem_relint (p : ℕ) :
    Convex.simplexBarycenter (Fin (p + 1)) ∈
      intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1))) := by
  have h := Convex.simplexBarycenter_mem_probSimplexInt (ι := Fin (p + 1))
  rw [Convex.mem_probSimplexInt_iff, Convex.mem_probSimplex_iff] at h
  rw [intrinsicInterior_stdSimplex, mem_ofPred_eq, Optimization.mem_stdSimplex_iff]
  exact h

/-- Uniform KL-divergence bound `bregmanDivergence Convex.negEntropy u u₀ ≤ log (p + 1)` on
`stdSimplex`. -/
theorem bregmanDivergence_negEntropy_simplexBarycenter_le (p : ℕ)
    {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : u ∈ Optimization.stdSimplex (Fin (p + 1))) :
    bregmanDivergence Convex.negEntropy u (Convex.simplexBarycenter (Fin (p + 1))) ≤
      Real.log ((p : ℝ) + 1) := by
  rw [bregmanDivergence_negEntropy_eq_discreteKLDiv hu (simplexBarycenter_mem_relint p),
    InformationTheory.discreteKLDiv_eq_sum]
  have hu_mem := Optimization.mem_stdSimplex_iff.mp hu
  have hpos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hsplit : ∑ k : Fin (p + 1), u k * Real.log (u k / ((p : ℝ) + 1)⁻¹) =
      Convex.negEntropy u + Real.log ((p : ℝ) + 1) := by
    have hterm : ∀ k : Fin (p + 1),
        u k * Real.log (u k / ((p : ℝ) + 1)⁻¹) =
          u k * Real.log (u k) + u k * Real.log ((p : ℝ) + 1) := fun k ↦ by
      by_cases huk : u k = 0
      · simp [huk]
      · rw [div_inv_eq_mul, Real.log_mul huk hpos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hu_mem.2, one_mul,
      Convex.negEntropy_def]
  have hne : Convex.negEntropy u ≤ 0 :=
    Convex.negEntropy_le_zero (Convex.mem_probSimplex_iff.mpr hu_mem)
  simp only [Convex.simplexBarycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    at hsplit ⊢
  linarith

/-! ### Entropic mirror descent closed form `(136)` / `(738)` -/

/-- Closed-form entropic mirror descent update `(uCurr_k exp(-ε gVec_k)) / Z`. -/
noncomputable def entropicStep {d : ℕ} (gVec : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (uCurr : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let w : Fin d → ℝ := fun k ↦ uCurr k * Real.exp (-ε * gVec k)
  WithLp.toLp 2 fun k ↦ w k / ∑ j : Fin d, w j

/-- Definitional formula for `entropicStep`. -/
theorem entropicStep_def {d : ℕ} (gVec : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    entropicStep gVec ε = fun uCurr ↦
      let w : Fin d → ℝ := fun k ↦ uCurr k * Real.exp (-ε * gVec k)
      WithLp.toLp 2 fun k ↦ w k / ∑ j : Fin d, w j := by rfl

/-- Coordinate evaluation for `entropicStep`. -/
@[simp]
theorem entropicStep_apply {d : ℕ} (gVec : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (uCurr : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    entropicStep gVec ε uCurr k =
      (uCurr k * Real.exp (-ε * gVec k)) / ∑ j : Fin d, uCurr j * Real.exp (-ε * gVec j) := by rfl

/-- `entropicStep` remains in the relative interior of `Optimization.stdSimplex (Fin (p + 1))`. -/
theorem entropicStep_mem_relint {p : ℕ} (gVec : EuclideanSpace ℝ (Fin (p + 1))) (ε : ℝ)
    {uCurr : EuclideanSpace ℝ (Fin (p + 1))}
    (hu : uCurr ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1)))) :
    entropicStep gVec ε uCurr ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1))) := by
  have hu_pos : ∀ k, 0 < uCurr k := ((intrinsicInterior_stdSimplex p ▸ hu)).2
  have hw_pos : ∀ k : Fin (p + 1), 0 < uCurr k * Real.exp (-ε * gVec k) :=
    fun k ↦ mul_pos (hu_pos k) (Real.exp_pos _)
  have hZ : 0 < ∑ j : Fin (p + 1), uCurr j * Real.exp (-ε * gVec j) :=
    Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  rw [intrinsicInterior_stdSimplex, mem_ofPred_eq, Optimization.mem_stdSimplex_iff]
  refine ⟨⟨fun k ↦ (div_pos (hw_pos k) hZ).le, ?_⟩, fun k ↦ div_pos (hw_pos k) hZ⟩
  simp only [entropicStep_apply, ← Finset.sum_div, div_self hZ.ne']

/-- Exact three-point identity for `entropicStep`:
`mmdStepObj gVec Convex.negEntropy ε uCurr u -`
`mmdStepObj gVec Convex.negEntropy ε uCurr (entropicStep ...) = (1 / ε) * discreteKLDiv ...`. -/
theorem mmdStepObj_sub_entropicStep {p : ℕ} (gVec : EuclideanSpace ℝ (Fin (p + 1))) {ε : ℝ}
    (hε : 0 < ε) {uCurr u : EuclideanSpace ℝ (Fin (p + 1))}
    (huCurr : uCurr ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1))))
    (hu : u ∈ Optimization.stdSimplex (Fin (p + 1))) :
    mmdStepObj gVec Convex.negEntropy ε uCurr u -
        mmdStepObj gVec Convex.negEntropy ε uCurr (entropicStep gVec ε uCurr) =
      (1 / ε) * InformationTheory.discreteKLDiv u (entropicStep gVec ε uCurr) := by
  let uNext := entropicStep gVec ε uCurr
  have huNext : uNext ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1))) :=
    entropicStep_mem_relint gVec ε huCurr
  have hu_mem := Optimization.mem_stdSimplex_iff.mp hu
  have huNext_mem := Optimization.mem_stdSimplex_iff.mp (intrinsicInterior_subset huNext)
  have huCurr_pos : ∀ k, 0 < uCurr k := ((intrinsicInterior_stdSimplex p ▸ huCurr)).2
  have huNext_pos : ∀ k, 0 < uNext k := ((intrinsicInterior_stdSimplex p ▸ huNext)).2
  let Z : ℝ := ∑ j : Fin (p + 1), uCurr j * Real.exp (-ε * gVec j)
  have hZ : 0 < Z := Finset.sum_pos
    (fun j _ ↦ mul_pos (huCurr_pos j) (Real.exp_pos _)) Finset.univ_nonempty
  have hlog_ratio : ∀ k, Real.log (uNext k / uCurr k) = -ε * gVec k - Real.log Z := fun k ↦ by
    have hdiv : uNext k / uCurr k = Real.exp (-ε * gVec k) / Z := by
      change (uCurr k * Real.exp (-ε * gVec k) / Z) / uCurr k = Real.exp (-ε * gVec k) / Z
      field_simp [(huCurr_pos k).ne', hZ.ne']
    rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  rw [mmdStepObj_apply, mmdStepObj_apply,
    bregmanDivergence_negEntropy_eq_discreteKLDiv hu huCurr,
    bregmanDivergence_negEntropy_eq_discreteKLDiv (intrinsicInterior_subset huNext) huCurr,
    InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
    InformationTheory.discreteKLDiv_eq_sum]
  have hinner (w : EuclideanSpace ℝ (Fin (p + 1))) :
      ⟪gVec, w⟫_ℝ = (1 / ε) * ∑ k : Fin (p + 1), w k * (ε * gVec k) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp; field_simp [hε.ne']
  rw [hinner u, hinner uNext]
  have hZ_cancel : ∑ k : Fin (p + 1), (u k * Real.log Z - uNext k * Real.log Z) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hu_mem.2, huNext_mem.2,
      sub_self]
  have hbody : (∑ k : Fin (p + 1), u k * (ε * gVec k) +
        ∑ k : Fin (p + 1), u k * Real.log (u k / uCurr k)) -
      (∑ k : Fin (p + 1), uNext k * (ε * gVec k) +
        ∑ k : Fin (p + 1), uNext k * Real.log (uNext k / uCurr k)) =
      ∑ k : Fin (p + 1), u k * Real.log (u k / uNext k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← sub_zero (∑ k, u k * Real.log (u k / uNext k)), ← hZ_cancel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hlog_ratio k]
    by_cases huk : u k = 0
    · simp [huk]; ring
    · have hratio : Real.log (u k / uCurr k) - Real.log (uNext k / uCurr k) =
          Real.log (u k / uNext k) := by
        rw [Real.log_div huk (huCurr_pos k).ne', Real.log_div (huNext_pos k).ne' (huCurr_pos k).ne',
          Real.log_div huk (huNext_pos k).ne']
        ring
      have hr : u k * (ε * gVec k) + u k * Real.log (u k / uCurr k) =
          u k * Real.log (u k / uNext k) - u k * Real.log Z := by
        calc u k * (ε * gVec k) + u k * Real.log (u k / uCurr k)
            = u k * (Real.log (u k / uCurr k) - (-ε * gVec k - Real.log Z)) -
              u k * Real.log Z := by ring
          _ = u k * (Real.log (u k / uCurr k) - Real.log (uNext k / uCurr k)) -
              u k * Real.log Z := by rw [hlog_ratio k]
          _ = u k * Real.log (u k / uNext k) - u k * Real.log Z := by rw [hratio]
      rw [hr]; ring
  calc
    (1 / ε) * ∑ k, u k * (ε * gVec k) + (1 / ε) * ∑ k, u k * Real.log (u k / uCurr k) -
        ((1 / ε) * ∑ k, uNext k * (ε * gVec k) +
          (1 / ε) * ∑ k, uNext k * Real.log (uNext k / uCurr k))
        = (1 / ε) * ((∑ k, u k * (ε * gVec k) + ∑ k, u k * Real.log (u k / uCurr k)) -
          (∑ k, uNext k * (ε * gVec k) + ∑ k, uNext k * Real.log (uNext k / uCurr k))) := by ring
    _ = (1 / ε) * ∑ k, u k * Real.log (u k / uNext k) := by rw [hbody]

/-- `entropicStep gVec ε uCurr` minimizes `mmdStepObj gVec Convex.negEntropy ε uCurr` over
`stdSimplex`. -/
theorem isMinOn_entropicStep {p : ℕ} (gVec : EuclideanSpace ℝ (Fin (p + 1))) {ε : ℝ} (hε : 0 < ε)
    {uCurr : EuclideanSpace ℝ (Fin (p + 1))}
    (huCurr : uCurr ∈ intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1)))) :
    IsMinOn (mmdStepObj gVec Convex.negEntropy ε uCurr) (Optimization.stdSimplex (Fin (p + 1)))
      (entropicStep gVec ε uCurr) := by
  rw [isMinOn_iff]
  intro u hu
  have huNext := Optimization.mem_stdSimplex_iff.mp
    (intrinsicInterior_subset (entropicStep_mem_relint gVec ε huCurr))
  have hu_mem := Optimization.mem_stdSimplex_iff.mp hu
  have huNext_pos := ((intrinsicInterior_stdSimplex p ▸ entropicStep_mem_relint gVec ε huCurr)).2
  have hkl : 0 ≤ InformationTheory.discreteKLDiv u (entropicStep gVec ε uCurr) :=
    InformationTheory.discreteKLDiv_nonneg hu_mem.1 huNext.1 hu_mem.2 huNext.2
      fun k hk ↦ absurd hk (huNext_pos k).ne'
  have hdiff := mmdStepObj_sub_entropicStep gVec hε huCurr hu
  have hnn : 0 ≤ (1 / ε) * InformationTheory.discreteKLDiv u (entropicStep gVec ε uCurr) :=
    mul_nonneg (div_nonneg zero_le_one hε.le) hkl
  linarith

/-! ### Reparameterized objective `fNodeM`, stochastic gradient `gNodeM`, and bounds -/

private noncomputable def featVec {p : ℕ} (x : Fin p → Bool) : EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 fun k : Fin (p + 1) ↦ k.lastCases (1 / 2 : ℝ) fun j ↦ if x j then (1 : ℝ) else 0

private theorem featVec_dualNorm_le_one {p : ℕ} (x : Fin p → Bool) :
    dualNorm (l1Seminorm (p + 1)) (featVec x) ≤ 1 := by
  rw [dualNorm_l1Seminorm]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  cases k using Fin.lastCases with
  | last => simp [featVec]; norm_num
  | cast j => dsimp [featVec]; rw [Fin.lastCases_castSucc]; split_ifs <;> norm_num

private theorem featVec_l1Seminorm_le {p : ℕ} (x : Fin p → Bool) :
    l1Seminorm (p + 1) (featVec x) ≤ (p : ℝ) + 1 / 2 := by
  rw [l1Seminorm_apply, EuclideanSpace.l1Norm_def, Fin.sum_univ_castSucc]
  have hlast : |featVec x (Fin.last p)| = 1 / 2 := by simp [featVec]
  have hsum : ∑ j : Fin p, |featVec x j.castSucc| ≤ (p : ℝ) := by
    have hle : ∀ j : Fin p, |featVec x j.castSucc| ≤ 1 := fun j ↦ by
      dsimp [featVec]; rw [Fin.lastCases_castSucc]; split_ifs <;> norm_num
    exact (Finset.sum_le_sum fun j _ ↦ hle j).trans_eq (by simp)
  linarith

private theorem nodeCondProb_phiInvTransform_true {p : ℕ} (b_min : ℝ)
    (u : EuclideanSpace ℝ (Fin (p + 1))) (x : Fin p → Bool) :
    nodeCondProb (phiInvTransform p b_min u) x true =
      (1 - b_min) * ⟪u, featVec x⟫_ℝ + b_min / 2 := by
  have hinner : ⟪u, featVec x⟫_ℝ =
      (∑ j : Fin p, u j.castSucc * (if x j then (1 : ℝ) else 0)) + u (Fin.last p) * (1 / 2) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_castSucc, featVec]; ring
  have hsum :
      (∑ j : Fin p, phiInvTransform p b_min u j.castSucc * (if x j then (1 : ℝ) else 0)) =
        (1 - b_min) * ∑ j : Fin p, u j.castSucc * (if x j then (1 : ℝ) else 0) := by
    simp_rw [phiInvTransform_apply, Fin.castSucc_ne_last, ite_false, mul_assoc]
    rw [← Finset.mul_sum]
  rw [nodeCondProb_true, hinner, hsum, phiInvTransform_apply]; simp only [↓reduceIte]; ring

private theorem nodeCondProb_phiInvTransform_sub {p : ℕ} (b_min : ℝ)
    (u' u : EuclideanSpace ℝ (Fin (p + 1))) (y : (Fin p → Bool) × Bool) :
    nodeCondProb (phiInvTransform p b_min u') y.1 y.2 -
        nodeCondProb (phiInvTransform p b_min u) y.1 y.2 =
      (if y.2 then (1 - b_min) else -(1 - b_min)) * ⟪featVec y.1, u' - u⟫_ℝ := by
  have htrue : nodeCondProb (phiInvTransform p b_min u') y.1 true -
      nodeCondProb (phiInvTransform p b_min u) y.1 true =
      (1 - b_min) * ⟪featVec y.1, u' - u⟫_ℝ := by
    rw [nodeCondProb_phiInvTransform_true, nodeCondProb_phiInvTransform_true,
      inner_sub_right, real_inner_comm (featVec y.1) u', real_inner_comm (featVec y.1) u]
    ring
  cases y.2
  · simp only [nodeCondProb_false, Bool.false_eq_true, ↓reduceIte]
    linarith [htrue]
  · simpa using htrue

/-- Reparameterized node log-likelihood objective `f_M^{(i)}(u, y) = f^{(i)}(Φ⁻¹(u), y)`. -/
noncomputable def fNodeM (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) : ℝ :=
  fNode (phiInvTransform p b_min u) y

/-- Definitional formula for `fNodeM`. -/
theorem fNodeM_def (p : ℕ) (b_min : ℝ) :
    fNodeM p b_min = fun u y ↦ fNode (phiInvTransform p b_min u) y := by rfl

/-- Evaluation formula for `fNodeM`. -/
@[simp]
theorem fNodeM_apply (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) :
    fNodeM p b_min u y = fNode (phiInvTransform p b_min u) y := by rfl

/-- Reparameterized stationary objective `f̄_M^{(i)}(u) = E_{π_Y}[f_M^{(i)}(u, Y)]`. -/
noncomputable def fBarNodeM {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (u : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  stationaryObj (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb i)) (fNodeM p b_min) u

/-- Definitional formula for `fBarNodeM`. -/
theorem fBarNodeM_def {p : ℕ} {b_min : ℝ} {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (hb : 0 < b_min) (i : Fin p) :
    fBarNodeM hω₀ hb i = stationaryObj (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb i))
      (fNodeM p b_min) := by rfl

/-- Evaluation formula for `fBarNodeM`. -/
@[simp]
theorem fBarNodeM_apply {p : ℕ} {b_min : ℝ} {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (hb : 0 < b_min) (i : Fin p)
    (u : EuclideanSpace ℝ (Fin (p + 1))) :
    fBarNodeM hω₀ hb i u =
      stationaryObj (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb i))
        (fNodeM p b_min) u := by rfl

/-- Reparameterized stochastic gradient `g_M^{(i)}(u, y)` from `(745)–(746)`. -/
noncomputable def gNodeM (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) : EuclideanSpace ℝ (Fin (p + 1)) :=
  (if y.2 then -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2)
    else (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2) • featVec y.1

/-- Definitional formula for `gNodeM`. -/
theorem gNodeM_def (p : ℕ) (b_min : ℝ) :
    gNodeM p b_min = fun u y ↦
      (if y.2 then -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2)
        else (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2) •
          WithLp.toLp 2 (fun k : Fin (p + 1) ↦
            k.lastCases (1 / 2 : ℝ) fun j ↦ if y.1 j then (1 : ℝ) else 0) := by rfl

/-- Evaluation formula for `gNodeM`. -/
@[simp]
theorem gNodeM_apply (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) :
    gNodeM p b_min u y =
      (if y.2 then -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2)
        else (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2) •
          WithLp.toLp 2 (fun k : Fin (p + 1) ↦
            k.lastCases (1 / 2 : ℝ) fun j ↦ if y.1 j then (1 : ℝ) else 0) := by rfl

private theorem gNodeM_eq_smul_featVec (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) :
    gNodeM p b_min u y =
      (if y.2 then -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2)
        else (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2) •
          featVec y.1 := by rfl

/-- Relationship `fBarNodeM hω₀ hb i u = fBarNode hω₀ hb i (phiInvTransform p b_min u)`. -/
theorem fBarNodeM_eq_fBarNode {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (u : EuclideanSpace ℝ (Fin (p + 1))) :
    fBarNodeM hω₀ hb i u = fBarNode hω₀ hb i (phiInvTransform p b_min u) := by
  rw [fBarNodeM_apply, stationaryObj_apply, unichainStationaryMeasure_integral, fBarNode_eq_sum]
  simp [fNodeM_apply, smul_eq_mul]

/-- Gradient of `u ↦ fNodeM p b_min u y` on `Optimization.stdSimplex (Fin (p + 1))` when
`0 < b_min ≤ 1`. -/
theorem hasGradientAt_fNodeM {p : ℕ} {b_min : ℝ} (hb0 : 0 < b_min) (hb1 : b_min ≤ 1)
    {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : u ∈ Optimization.stdSimplex (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) :
    HasGradientAt (fun w ↦ fNodeM p b_min w y) (gNodeM p b_min u y) u := by
  have hP_pos : 0 < nodeCondProb (phiInvTransform p b_min u) y.1 y.2 :=
    nodeCondProb_pos (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu) hb0 y.1 y.2
  let sgn : ℝ := if y.2 then 1 else -1
  let P : EuclideanSpace ℝ (Fin (p + 1)) → ℝ := fun w ↦
    nodeCondProb (phiInvTransform p b_min w) y.1 y.2
  have hP_fderiv : HasFDerivAt P ((sgn * (1 - b_min)) •
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (p + 1))) (featVec y.1)) u := by
    have hc : P = fun w ↦ P u + (sgn * (1 - b_min)) * ⟪featVec y.1, w - u⟫_ℝ := funext fun w ↦ by
      have hdiff := nodeCondProb_phiInvTransform_sub b_min w u y
      dsimp [P, sgn]; split_ifs at hdiff ⊢ <;> linarith
    have h1 : HasFDerivAt (fun w ↦ ⟪featVec y.1, w - u⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (p + 1))) (featVec y.1)) u := by
      have h2 := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (p + 1)))
        (featVec y.1)).hasFDerivAt (x := u)).sub_const ⟪featVec y.1, u⟫_ℝ
      have hfn : (fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (p + 1)))
          (featVec y.1)) w - ⟪featVec y.1, u⟫_ℝ) = fun w ↦ ⟪featVec y.1, w - u⟫_ℝ :=
        funext fun w ↦ by rw [InnerProductSpace.toDual_apply_apply, inner_sub_right]
      exact hfn ▸ h2
    exact hc ▸ (h1.const_mul (sgn * (1 - b_min))).const_add (P u)
  have hlog := (hP_fderiv.log hP_pos.ne').neg
  have hL : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (p + 1))) (gNodeM p b_min u y) =
      -((P u)⁻¹ • (sgn * (1 - b_min)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (p + 1))) (featVec y.1)) := by
    rw [gNodeM_eq_smul_featVec, map_smul, ← neg_smul, smul_smul]; congr 1
    dsimp [P, sgn]; split_ifs <;> ring
  have hfn : (fun w ↦ fNodeM p b_min w y) = -fun x ↦ Real.log (P x) :=
    funext fun w ↦ by simp [P, fNodeM_apply, fNode_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hfn, hL]
  exact hlog

/-- Convexity of `fNodeM p b_min · y` on `Optimization.stdSimplex (Fin (p + 1))`. -/
theorem convexOn_fNodeM {p : ℕ} {b_min : ℝ} (hb0 : 0 < b_min) (hb1 : b_min ≤ 1)
    (y : (Fin p → Bool) × Bool) :
    ConvexOn ℝ (Optimization.stdSimplex (Fin (p + 1))) (fun u ↦ fNodeM p b_min u y) := by
  refine ⟨Optimization.convex_stdSimplex, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have h1 : 0 < nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2 :=
    nodeCondProb_pos (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu₁) hb0 y.1 y.2
  have h2 : 0 < nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2 :=
    nodeCondProb_pos (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu₂) hb0 y.1 y.2
  have hcomb : nodeCondProb (phiInvTransform p b_min (a • u₁ + b • u₂)) y.1 y.2 =
      a * nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2 +
        b * nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2 := by
    rw [phiInvTransform_affine p b_min u₁ u₂ hab, nodeCondProb_affine _ _ _ _ hab]
  let M : ℝ := a * nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2 +
    b * nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2
  have hm : 0 < M := by
    rw [show M = nodeCondProb (phiInvTransform p b_min (a • u₁ + b • u₂)) y.1 y.2 from hcomb.symm]
    exact nodeCondProb_pos (phiInvTransform_mem_nodeParamSet hb0.le hb1
      (Optimization.convex_stdSimplex hu₁ hu₂ ha hb hab)) hb0 y.1 y.2
  have l1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h1 hm)) ha
  have l2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h2 hm)) hb
  rw [Real.log_div h1.ne' hm.ne'] at l1
  rw [Real.log_div h2.ne' hm.ne'] at l2
  have hfrac :
      a * (nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2 / M - 1) +
        b * (nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2 / M - 1) = 0 := by
    calc
      a * (nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2 / M - 1) +
          b * (nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2 / M - 1)
          = (a * nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2 +
            b * nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2) / M - (a + b) := by ring
      _ = M / M - (a + b) := rfl
      _ = 1 - 1 := by rw [div_self hm.ne', hab]
      _ = 0 := sub_self 1
  have hlogm : a * Real.log M + b * Real.log M = Real.log M := by
    rw [← add_mul, hab, one_mul]
  simp only [fNodeM_apply, fNode_apply, smul_eq_mul, hcomb]
  change -Real.log M ≤
    a * -Real.log (nodeCondProb (phiInvTransform p b_min u₁) y.1 y.2) +
      b * -Real.log (nodeCondProb (phiInvTransform p b_min u₂) y.1 y.2)
  linarith [add_le_add l1 l2]

/-- Convexity of `fBarNodeM hω₀ hb i` on `Optimization.stdSimplex (Fin (p + 1))`. -/
theorem convexOn_fBarNodeM {p : ℕ} {b_min : ℝ} (hb1 : b_min ≤ 1)
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb0 : 0 < b_min) (i : Fin p) :
    ConvexOn ℝ (Optimization.stdSimplex (Fin (p + 1))) (fBarNodeM hω₀ hb0 i) := by
  refine ⟨Optimization.convex_stdSimplex, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hconv := fun y ↦ (convexOn_fNodeM hb0 hb1 y).2 hu₁ hu₂ ha hb hab
  simp only [fBarNodeM_apply, stationaryObj_apply, unichainStationaryMeasure_integral, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hπ := (isUnichain_pairMatrix hω₀ hb0 i).isProbDist_stationary.nonneg y
  have hy := mul_le_mul_of_nonneg_left (hconv y) hπ
  simp only [smul_eq_mul] at hy ⊢
  exact hy.trans_eq (by ring)

/-- Stationary stochastic gradient `stationarySubgrad π_Y (gNodeM p b_min) u` belongs to the
constrained subdifferential of `fBarNodeM hω₀ hb i` on `stdSimplex` at every `u ∈ stdSimplex`. -/
theorem stationarySubgrad_mem_subdifferentialOn_fBarNodeM {p : ℕ} {b_min : ℝ}
    (hb0 : 0 < b_min) (hb1 : b_min ≤ 1) {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (i : Fin p)
    {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : u ∈ Optimization.stdSimplex (Fin (p + 1))) :
    stationarySubgrad (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb0 i))
        (gNodeM p b_min) u ∈
      subdifferentialOn (Optimization.stdSimplex (Fin (p + 1))) (fBarNodeM hω₀ hb0 i) u := by
  rw [mem_subdifferentialOn_iff hu]
  intro u' hu'
  have hpt : ∀ y : (Fin p → Bool) × Bool,
      fNodeM p b_min u y + ⟪gNodeM p b_min u y, u' - u⟫_ℝ ≤ fNodeM p b_min u' y := fun y ↦ by
    have hP : 0 < nodeCondProb (phiInvTransform p b_min u) y.1 y.2 :=
      nodeCondProb_pos (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu) hb0 y.1 y.2
    have hP' : 0 < nodeCondProb (phiInvTransform p b_min u') y.1 y.2 :=
      nodeCondProb_pos (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu') hb0 y.1 y.2
    have hlog := Real.log_le_sub_one_of_pos (div_pos hP' hP)
    rw [Real.log_div hP'.ne' hP.ne'] at hlog
    have hinner : ⟪gNodeM p b_min u y, u' - u⟫_ℝ =
        1 - nodeCondProb (phiInvTransform p b_min u') y.1 y.2 /
          nodeCondProb (phiInvTransform p b_min u) y.1 y.2 := by
      rw [gNodeM_eq_smul_featVec, real_inner_smul_left]
      have hdiff := nodeCondProb_phiInvTransform_sub b_min u' u y
      cases hy2 : y.2 <;> simp only [hy2, Bool.false_eq_true, ↓reduceIte] at hP hdiff ⊢
      · rw [show (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 false *
            ⟪featVec y.1, u' - u⟫_ℝ = -(-(1 - b_min) * ⟪featVec y.1, u' - u⟫_ℝ) /
              nodeCondProb (phiInvTransform p b_min u) y.1 false by ring, ← hdiff]
        field_simp [hP.ne']; ring
      · rw [show -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 true) *
            ⟪featVec y.1, u' - u⟫_ℝ = -((1 - b_min) * ⟪featVec y.1, u' - u⟫_ℝ) /
              nodeCondProb (phiInvTransform p b_min u) y.1 true by ring, ← hdiff]
        field_simp [hP.ne']; ring
    simp only [fNodeM_apply, fNode_apply, hinner]
    linarith
  simp only [fBarNodeM_apply, stationaryObj_apply, stationarySubgrad_apply,
    unichainStationaryMeasure_integral, smul_eq_mul, sum_inner, real_inner_smul_left]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hπ := (isUnichain_pairMatrix hω₀ hb0 i).isProbDist_stationary.nonneg y
  have hy := mul_le_mul_of_nonneg_left (hpt y) hπ
  linarith

/-- Dual `ℓ∞` norm bound `(749)–(750)`: `dualNorm (l1Seminorm (p + 1)) (gNodeM p b_min u y) ≤ A₁`
for `A₁ = 2 * (1 - b_min) / b_min`. -/
theorem dualNorm_gNodeM_le {p : ℕ} {b_min : ℝ} (hb0 : 0 < b_min) (hb1 : b_min ≤ 1)
    {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : u ∈ Optimization.stdSimplex (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) :
    dualNorm (l1Seminorm (p + 1)) (gNodeM p b_min u y) ≤ 2 * (1 - b_min) / b_min := by
  have hP : b_min / 2 ≤ nodeCondProb (phiInvTransform p b_min u) y.1 y.2 :=
    nodeCondProb_ge_half_b_min (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu) y.1 y.2
  have hP_pos : 0 < nodeCondProb (phiInvTransform p b_min u) y.1 y.2 :=
    lt_of_lt_of_le (half_pos hb0) hP
  have hden : 0 ≤ (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2 :=
    div_nonneg (sub_nonneg.mpr hb1) hP_pos.le
  rw [gNodeM_eq_smul_featVec, dualNorm_smul (isNormSeminorm_l1Seminorm (p + 1))]
  have hc_abs : |if y.2 then -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2)
      else (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2| =
      (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2 := by
    split_ifs <;> simp [abs_of_nonneg hden]
  have hdiv_le : (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2 ≤
      2 * (1 - b_min) / b_min := by
    calc (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2
        ≤ (1 - b_min) / (b_min / 2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hb1)
          (half_pos hb0) hP
      _ = 2 * (1 - b_min) / b_min := by ring
  rw [hc_abs]
  calc (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2 *
        dualNorm (l1Seminorm (p + 1)) (featVec y.1)
      ≤ (2 * (1 - b_min) / b_min) * 1 := mul_le_mul hdiv_le (featVec_dualNorm_le_one y.1)
        (dualNorm_nonneg _ _) (div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hb1)) hb0.le)
    _ = 2 * (1 - b_min) / b_min := mul_one _

/-- Primal `ℓ₁` Lipschitz bound `(749)–(750)`:
`l1Seminorm (p + 1) (gNodeM p b_min u' y - gNodeM p b_min u y) ≤ A₂ * l1Seminorm (p + 1) (u' - u)`
for `A₂ = 4 * (1 - b_min) ^ 2 * ((p : ℝ) + 1 / 2) / b_min ^ 2`. -/
theorem l1Seminorm_gNodeM_sub_le {p : ℕ} {b_min : ℝ} (hb0 : 0 < b_min) (hb1 : b_min ≤ 1)
    {u u' : EuclideanSpace ℝ (Fin (p + 1))}
    (hu : u ∈ Optimization.stdSimplex (Fin (p + 1)))
    (hu' : u' ∈ Optimization.stdSimplex (Fin (p + 1))) (y : (Fin p → Bool) × Bool) :
    l1Seminorm (p + 1) (gNodeM p b_min u' y - gNodeM p b_min u y) ≤
      (4 * (1 - b_min) ^ 2 * ((p : ℝ) + 1 / 2) / b_min ^ 2) * l1Seminorm (p + 1) (u' - u) := by
  let P := nodeCondProb (phiInvTransform p b_min u) y.1 y.2
  let P' := nodeCondProb (phiInvTransform p b_min u') y.1 y.2
  have hP : b_min / 2 ≤ P :=
    nodeCondProb_ge_half_b_min (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu) y.1 y.2
  have hP' : b_min / 2 ≤ P' :=
    nodeCondProb_ge_half_b_min (phiInvTransform_mem_nodeParamSet hb0.le hb1 hu') y.1 y.2
  have hP_pos : 0 < P := lt_of_lt_of_le (half_pos hb0) hP
  have hP'_pos : 0 < P' := lt_of_lt_of_le (half_pos hb0) hP'
  have hdiff_sub : gNodeM p b_min u' y - gNodeM p b_min u y =
      ((if y.2 then -1 else (1 : ℝ)) * (1 - b_min) * (1 / P' - 1 / P)) • featVec y.1 := by
    simp only [gNodeM_eq_smul_featVec, ← sub_smul]
    congr 1
    split_ifs <;> ring
  have hc_abs : |(if y.2 then -1 else (1 : ℝ)) * (1 - b_min) * (1 / P' - 1 / P)| =
      (1 - b_min) * |P - P'| / (P' * P) := by
    have hs : |(if y.2 then -1 else (1 : ℝ))| = 1 := by split_ifs <;> norm_num
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (sub_nonneg.mpr hb1),
      show (1 / P' - 1 / P) = (P - P') / (P' * P) by field_simp [hP'_pos.ne', hP_pos.ne'],
      abs_div, abs_of_pos (mul_pos hP'_pos hP_pos), mul_div_assoc]
  have hPdiff : |P - P'| ≤ (1 - b_min) * l1Seminorm (p + 1) (u' - u) := by
    have hsub := nodeCondProb_phiInvTransform_sub b_min u' u y
    have hs : |if y.2 then 1 - b_min else -(1 - b_min)| = 1 - b_min := by
      split_ifs
      · exact abs_of_nonneg (sub_nonneg.mpr hb1)
      · rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hb1)]
    have hPP' : |P - P'| = |P' - P| := abs_sub_comm P P'
    rw [hPP', show P' - P = (if y.2 then 1 - b_min else -(1 - b_min)) *
        ⟪featVec y.1, u' - u⟫_ℝ from hsub, abs_mul, hs]
    calc (1 - b_min) * |⟪featVec y.1, u' - u⟫_ℝ|
        ≤ (1 - b_min) * (dualNorm (l1Seminorm (p + 1)) (featVec y.1) *
          l1Seminorm (p + 1) (u' - u)) := mul_le_mul_of_nonneg_left
          (abs_inner_le_dualNorm_mul (isNormSeminorm_l1Seminorm (p + 1)) _ _)
          (sub_nonneg.mpr hb1)
      _ ≤ (1 - b_min) * (1 * l1Seminorm (p + 1) (u' - u)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (featVec_dualNorm_le_one y.1) (apply_nonneg _ _))
          (sub_nonneg.mpr hb1)
      _ = (1 - b_min) * l1Seminorm (p + 1) (u' - u) := by rw [one_mul]
  have hPP_ge : b_min ^ 2 / 4 ≤ P' * P := by
    nlinarith [mul_le_mul hP' hP (half_pos hb0).le hP'_pos.le]
  have hcoeff : (1 - b_min) * |P - P'| / (P' * P) ≤
      (4 * (1 - b_min) ^ 2 / b_min ^ 2) * l1Seminorm (p + 1) (u' - u) := by
    have h1 := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hb1) (abs_nonneg (P - P')))
      (by positivity : 0 < b_min ^ 2 / 4) hPP_ge
    have h2 : (1 - b_min) * |P - P'| / (b_min ^ 2 / 4) ≤
        (1 - b_min) * ((1 - b_min) * l1Seminorm (p + 1) (u' - u)) / (b_min ^ 2 / 4) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPdiff (sub_nonneg.mpr hb1))
        (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  rw [hdiff_sub, map_smul_eq_mul, Real.norm_eq_abs, hc_abs]
  calc ((1 - b_min) * |P - P'| / (P' * P)) * l1Seminorm (p + 1) (featVec y.1)
      ≤ ((4 * (1 - b_min) ^ 2 / b_min ^ 2) * l1Seminorm (p + 1) (u' - u)) * ((p : ℝ) + 1 / 2) :=
        mul_le_mul hcoeff (featVec_l1Seminorm_le y.1) (apply_nonneg _ _) (by positivity)
    _ = (4 * (1 - b_min) ^ 2 * ((p : ℝ) + 1 / 2) / b_min ^ 2) * l1Seminorm (p + 1) (u' - u) := by
        ring

/-! ### Standing assumptions 3.1–3.5 and convergence in probability `(753)–(755)` -/

private theorem measurable_uncurry_of_finite {E Y F : Type*}
    [MeasurableSpace E] [MeasurableSpace Y] [MeasurableSpace F]
    [Finite Y] [MeasurableSingletonClass Y] {φ : E → Y → F}
    (hφ : ∀ y : Y, Measurable fun u ↦ φ u y) :
    Measurable (Function.uncurry φ) := by
  intro s hs
  have heq : Function.uncurry φ ⁻¹' s = ⋃ y : Y, ((fun u ↦ φ u y) ⁻¹' s) ×ˢ {y} := by
    ext ⟨u, y'⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦ (hφ y hs).prod (measurableSet_singleton y)

/-- Verification of Assumption 3.2 (`IsMirrorDescentRegular`) for node `i` of the social network
problem under `hω₀ : ω₀ ∈ networkParamSet p b_min`, `0 < b_min < 1`, and `1 ≤ p`. -/
theorem isMirrorDescentRegular_socialNetwork {p : ℕ} {b_min : ℝ} (hp : 1 ≤ p)
    (hb0 : 0 < b_min) (hb1 : b_min < 1)
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (i : Fin p) :
    IsMirrorDescentRegular (Optimization.stdSimplex (Fin (p + 1)))
      (intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1)))) (l1Seminorm (p + 1))
      (fNodeM p b_min) (gNodeM p b_min) Convex.negEntropy
      (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb0 i))
      1 2 1 (Real.log ((p : ℝ) + 1)) (Convex.simplexBarycenter (Fin (p + 1)))
      (phiTransform p b_min (ω₀ i)) := by
  refine
    { convex_Θ := Optimization.convex_stdSimplex
      compact_Θ := Optimization.isCompact_stdSimplex
      norm_p := isNormSeminorm_l1Seminorm (p + 1)
      pos_R := two_pos
      pos_RStar := one_pos
      diam_primal := fun _ h₁ _ h₂ ↦ l1Seminorm_sub_le_two h₂ h₁
      diam_dual := fun _ h₁ _ h₂ ↦ dualNorm_l1Seminorm_sub_le_one h₂ h₁
      measurable_f := measurable_uncurry_of_finite fun y ↦ by
        simp_rw [fNodeM_apply, fNode_apply]
        exact ((continuous_nodeCondProb y.1 y.2).comp
          (continuous_phiInvTransform p b_min)).measurable.log.neg
      measurable_g := measurable_uncurry_of_finite fun y ↦ by
        simp_rw [gNodeM_eq_smul_featVec]
        have hP_meas : Measurable fun u : EuclideanSpace ℝ (Fin (p + 1)) ↦
            nodeCondProb (phiInvTransform p b_min u) y.1 y.2 :=
          ((continuous_nodeCondProb y.1 y.2).comp (continuous_phiInvTransform p b_min)).measurable
        have hc : Measurable fun u : EuclideanSpace ℝ (Fin (p + 1)) ↦
            if y.2 then -((1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2)
              else (1 - b_min) / nodeCondProb (phiInvTransform p b_min u) y.1 y.2 := by
          split_ifs
          · exact (measurable_const.div hP_meas).neg
          · exact measurable_const.div hP_meas
        exact hc.smul measurable_const
      pos_μ := one_pos
      strongConvex_h := isStronglyConvexWrt_negEntropy p
      relint_subset := Subset.rfl
      θTilde_subset := intrinsicInterior_subset
      diffAt_h := fun _ hu ↦
        (Convex.hasFDerivAt_negEntropy_of_mem_probSimplexInt
          (mem_probSimplexInt_of_mem_relint hu)).differentiableAt
      integrable_f := fun _ _ ↦ Integrable.of_finite
      integrable_g := fun _ _ ↦ Integrable.of_finite
      convex_fBar := convexOn_fBarNodeM hb1.le hω₀ hb0 i
      subgrad_gBar := fun _ hu ↦ stationarySubgrad_mem_subdifferentialOn_fBarNodeM hb0 hb1.le hω₀ i
        (intrinsicInterior_subset hu)
      θStar_mem := phiTransform_mem_stdSimplex hb1 (mem_networkParamSet_iff.mp hω₀ i)
      isMinOn_θStar := fun u hu ↦ by
        change fBarNodeM hω₀ hb0 i (phiTransform p b_min (ω₀ i)) ≤ fBarNodeM hω₀ hb0 i u
        rw [fBarNodeM_eq_fBarNode, fBarNodeM_eq_fBarNode,
          phiInvTransform_phiTransform hb1.ne (ω₀ i)]
        exact isMinOn_fBarNode hω₀ hb0 i (phiInvTransform_mem_nodeParamSet hb0.le hb1.le hu)
      exists_step_mem := fun uCurr huCurr y _ hε ↦
        ⟨entropicStep (gNodeM p b_min uCurr y) _ uCurr,
          entropicStep_mem_relint _ _ huCurr, isMinOn_entropicStep _ hε huCurr⟩
      θ₀_mem := simplexBarycenter_mem_relint p
      pos_M := Real.log_pos (by exact_mod_cast (by omega : 1 < p + 1))
      bregman_θ₀_le := fun _ hu ↦ bregmanDivergence_negEntropy_simplexBarycenter_le p hu }

/-- Verification of Assumption 3.3 (`IsSubgradDecomposableBounded`) with `A₁, A₂` from `(750)`. -/
theorem isSubgradDecomposableBounded_socialNetwork (p : ℕ) {b_min : ℝ} (hb0 : 0 < b_min)
    (hb1 : b_min ≤ 1) :
    IsSubgradDecomposableBounded
      (intrinsicInterior ℝ (Optimization.stdSimplex (Fin (p + 1)))) (l1Seminorm (p + 1))
      (gNodeM p b_min)
      (fun _ : (Fin p → Bool) × Bool ↦ 2 * (1 - b_min) / b_min)
      (fun _ : (Fin p → Bool) × Bool ↦
        4 * (1 - b_min) ^ 2 * ((p : ℝ) + 1 / 2) / b_min ^ 2) :=
  { nonneg_A₁ := fun _ ↦ div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hb1)) hb0.le
    nonneg_A₂ := fun _ ↦ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (by positivity)) (sq_nonneg _)
    dualNorm_le := fun _ hu y ↦ dualNorm_gNodeM_le hb0 hb1 (intrinsicInterior_subset hu) y
    exists_decomp := ⟨fun _ ↦ 0, fun _ hu _ hu' y ↦ by
      simpa only [sub_zero] using
        l1Seminorm_gNodeM_sub_le hb0 hb1 (intrinsicInterior_subset hu)
          (intrinsicInterior_subset hu') y⟩ }

/-- Combined verification of Assumptions 3.1–3.5 for node `i` via `Theorem 5.1.3`. -/
theorem assumptions_socialNetwork {p : ℕ} {b_min : ℝ} (hp : 1 ≤ p) (hb0 : 0 < b_min)
    (hb1 : b_min < 1) {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (i : Fin p) :
    let hPair := isUnichain_pairMatrix hω₀ hb0 i
    let κ := unichainKernel hPair
    let π := unichainStationaryMeasure hPair
    let Θ := Optimization.stdSimplex (Fin (p + 1))
    let θTilde := intrinsicInterior ℝ Θ
    let A₁ : (Fin p → Bool) × Bool → ℝ := fun _ ↦ 2 * (1 - b_min) / b_min
    let A₂ : (Fin p → Bool) × Bool → ℝ :=
      fun _ ↦ 4 * (1 - b_min) ^ 2 * ((p : ℝ) + 1 / 2) / b_min ^ 2
    IsUniqueStationary κ π ∧
      IsMirrorDescentRegular Θ θTilde (l1Seminorm (p + 1)) (fNodeM p b_min) (gNodeM p b_min)
        Convex.negEntropy π 1 2 1 (Real.log ((p : ℝ) + 1))
        (Convex.simplexBarycenter (Fin (p + 1))) (phiTransform p b_min (ω₀ i)) ∧
      IsSubgradDecomposableBounded θTilde (l1Seminorm (p + 1)) (gNodeM p b_min) A₁ A₂ ∧
      IsPoissonRegular κ π θTilde (l1Seminorm (p + 1)) (gNodeM p b_min)
        (finitePoissonPotential hPair (gNodeM p b_min)) (finitePoissonBound hPair A₁)
        (finitePoissonBound hPair A₂) ∧
      HasCrossMomentBounds κ A₁ (finitePoissonBound hPair A₁) (finitePoissonBound hPair A₂)
        (finiteCrossBoundC₁ hPair A₁) (finiteCrossBoundC₂ A₁) (finiteCrossBoundC₃ hPair A₁)
        (finiteCrossBoundC₄ hPair A₁ A₂) := by
  dsimp only
  have hr := isMirrorDescentRegular_socialNetwork hp hb0 hb1 hω₀ i
  have hsub := isSubgradDecomposableBounded_socialNetwork p hb0 hb1.le
  obtain ⟨hpoiss, hcross⟩ := finiteIrreducible_assumptions_3_4_3_5
    (isStochasticMatrix_pairMatrix hω₀ hb0.le i) (isIrreducible_pairMatrix hω₀ hb0 i) hr hsub
  exact ⟨isUniqueStationary_unichainKernel (isUnichain_pairMatrix hω₀ hb0 i),
    hr, hsub, hpoiss, hcross⟩

private theorem continuousOn_fBarNodeM {p : ℕ} {b_min : ℝ} (hb0 : 0 < b_min)
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (i : Fin p) :
    ContinuousOn (fBarNodeM hω₀ hb0 i) (Optimization.stdSimplex (Fin (p + 1))) := by
  have heq : fBarNodeM hω₀ hb0 i = fun u ↦
      ∑ y : (Fin p → Bool) × Bool,
        (isUnichain_pairMatrix hω₀ hb0 i).stationary y *
          fNode (phiInvTransform p b_min u) y := funext fun u ↦ by
    simp only [fBarNodeM_apply, stationaryObj_apply, unichainStationaryMeasure_integral,
      smul_eq_mul, fNodeM_apply]
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun y _ ↦ continuousOn_const.mul
    ((continuousOn_fNode hb0 y).comp (continuous_phiInvTransform p b_min).continuousOn
      fun u hu ↦ phiInvTransform_mem_nodeParamSet hb0.le
        (le_one_of_mem_nodeParamSet (mem_networkParamSet_iff.mp hω₀ i)) hu)

/-- Compactness positivity `(755)`: whenever `S_ε = {u ∈ Δ | ε ≤ ‖u - uStar‖_1}` is nonempty
for `ε > 0`, the minimum excess objective `δ_ε = min_{u ∈ S_ε} f̄_M(u) - f̄_M(uStar)` is strictly
positive. -/
theorem exists_pos_margin_on_norm_ge {p : ℕ} {b_min : ℝ} (hb0 : 0 < b_min) (hb1 : b_min < 1)
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (i : Fin p) {ε : ℝ} (hε : 0 < ε)
    (hne : {u ∈ Optimization.stdSimplex (Fin (p + 1)) |
      ε ≤ l1Seminorm (p + 1) (u - phiTransform p b_min (ω₀ i))}.Nonempty) :
    ∃ δ > 0, ∀ u ∈ Optimization.stdSimplex (Fin (p + 1)),
      ε ≤ l1Seminorm (p + 1) (u - phiTransform p b_min (ω₀ i)) →
        δ ≤ fBarNodeM hω₀ hb0 i u - fBarNodeM hω₀ hb0 i (phiTransform p b_min (ω₀ i)) := by
  let uStar := phiTransform p b_min (ω₀ i)
  let S : Set (EuclideanSpace ℝ (Fin (p + 1))) :=
    {u ∈ Optimization.stdSimplex (Fin (p + 1)) | ε ≤ l1Seminorm (p + 1) (u - uStar)}
  have hS_sub : S ⊆ Optimization.stdSimplex (Fin (p + 1)) := fun _ hu ↦ hu.1
  have hS_closed : IsClosed S :=
    Optimization.isClosed_stdSimplex.inter (isClosed_Ici.preimage
      ((continuous_seminorm (l1Seminorm (p + 1))).comp (continuous_sub_right uStar)))
  have hS_compact : IsCompact S :=
    Optimization.isCompact_stdSimplex.of_isClosed_subset hS_closed hS_sub
  have hcont : ContinuousOn (fun u ↦ fBarNodeM hω₀ hb0 i u - fBarNodeM hω₀ hb0 i uStar) S :=
    ((continuousOn_fBarNodeM hb0 hω₀ i).mono hS_sub).sub continuousOn_const
  obtain ⟨uMin, huMin_mem, huMin_min⟩ := hS_compact.exists_isMinOn hne hcont
  refine ⟨fBarNodeM hω₀ hb0 i uMin - fBarNodeM hω₀ hb0 i uStar, ?_, fun u hu huε ↦
    huMin_min ⟨hu, huε⟩⟩
  have hge : 0 ≤ fBarNodeM hω₀ hb0 i uMin - fBarNodeM hω₀ hb0 i uStar := by
    rw [sub_nonneg, fBarNodeM_eq_fBarNode, fBarNodeM_eq_fBarNode,
      phiInvTransform_phiTransform hb1.ne (ω₀ i)]
    exact isMinOn_fBarNode hω₀ hb0 i (phiInvTransform_mem_nodeParamSet hb0.le hb1.le huMin_mem.1)
  refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
  have hle : fBarNode hω₀ hb0 i (phiInvTransform p b_min uMin) ≤ fBarNode hω₀ hb0 i (ω₀ i) := by
    have heq := h0.symm
    rw [fBarNodeM_eq_fBarNode, fBarNodeM_eq_fBarNode,
      phiInvTransform_phiTransform hb1.ne (ω₀ i)] at heq
    linarith
  have heq_ω := eq_of_fBarNode_le hω₀ hb0 i
    (phiInvTransform_mem_nodeParamSet hb0.le hb1.le huMin_mem.1) hle
  have heq_u : uMin = uStar := by
    simpa [uStar, phiTransform_phiInvTransform hb1.ne] using
      congrArg (phiTransform p b_min) heq_ω
  have hnorm0 : l1Seminorm (p + 1) (uMin - uStar) = 0 := by rw [heq_u, sub_self, map_zero]
  linarith [huMin_mem.2]

private theorem tendsto_log_div_sqrt_atTop :
    Tendsto (fun T : ℕ ↦ Real.log T / Real.sqrt T) atTop (𝓝 0) := by
  have hupper : ∀ᶠ T : ℕ in atTop,
      0 ≤ Real.log T / Real.sqrt T ∧ Real.log T / Real.sqrt T ≤
        4 * (Real.sqrt (Real.sqrt T))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hq_pos : 0 < Real.sqrt (Real.sqrt T) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hlog_le : Real.log T ≤ 4 * Real.sqrt (Real.sqrt T) := by
      have hT_eq : (T : ℝ) = (Real.sqrt (Real.sqrt T)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos hq_pos
      calc Real.log T = Real.log ((Real.sqrt (Real.sqrt T)) ^ 4) := congrArg Real.log hT_eq
        _ = 4 * Real.log (Real.sqrt (Real.sqrt T)) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * (Real.sqrt (Real.sqrt T) - 1) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 4 * Real.sqrt (Real.sqrt T) := by linarith
    have hsq_eq : Real.sqrt T = Real.sqrt (Real.sqrt T) * Real.sqrt (Real.sqrt T) :=
      (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    have hmul : 4 * Real.sqrt (Real.sqrt T) =
        4 * (Real.sqrt (Real.sqrt T))⁻¹ * Real.sqrt T := by
      calc 4 * Real.sqrt (Real.sqrt T)
          = 4 * (Real.sqrt (Real.sqrt T))⁻¹ *
              (Real.sqrt (Real.sqrt T) * Real.sqrt (Real.sqrt T)) := by field_simp [hq_pos.ne']
        _ = 4 * (Real.sqrt (Real.sqrt T))⁻¹ * Real.sqrt T := by rw [← hsq_eq]
    refine ⟨div_nonneg (Real.log_nonneg hT1) (Real.sqrt_nonneg _), ?_⟩
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← hmul]
    exact hlog_le
  have hrhs : Tendsto (fun T : ℕ ↦ 4 * (Real.sqrt (Real.sqrt T))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
  exact squeeze_zero' (hupper.mono fun _ h ↦ h.1) (hupper.mono fun _ h ↦ h.2) hrhs

private theorem prob_dist_ge_isBigO_of_rate {p : ℕ} {b_min : ℝ} (hp : 1 ≤ p)
    (hb0 : 0 < b_min) (hb1 : b_min < 1) {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (i : Fin p)
    (y₀ : (Fin p → Bool) × Bool) (sched : ℕ → ℕ → ℝ) (hsched : ∀ T t, 0 < sched T t)
    {rate : ℕ → ℝ} (hrate : ∀ T, 0 ≤ rate T)
    (hE : (fun T : ℕ ↦ ∫ ω, fBarNodeM hω₀ hb0 i (ergodicAvgIterate
        (Optimization.stdSimplex (Fin (p + 1))) (gNodeM p b_min) Convex.negEntropy (sched T)
        (Convex.simplexBarycenter (Fin (p + 1))) T ω) ∂(markovChainLaw (Measure.dirac y₀)
          (unichainKernel (isUnichain_pairMatrix hω₀ hb0 i))) -
        fBarNodeM hω₀ hb0 i (phiTransform p b_min (ω₀ i))) =O[atTop] rate)
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℕ ↦ (markovChainLaw (Measure.dirac y₀)
      (unichainKernel (isUnichain_pairMatrix hω₀ hb0 i))).real {ω | ε ≤ l1Seminorm (p + 1)
        (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1))) (gNodeM p b_min)
          Convex.negEntropy (sched T) (Convex.simplexBarycenter (Fin (p + 1))) T ω -
          phiTransform p b_min (ω₀ i))}) =O[atTop] rate := by
  let hPair := isUnichain_pairMatrix hω₀ hb0 i
  let P := markovChainLaw (Measure.dirac y₀) (unichainKernel hPair)
  let uStar := phiTransform p b_min (ω₀ i)
  let Θ := Optimization.stdSimplex (Fin (p + 1))
  let θTilde := intrinsicInterior ℝ Θ
  have hr := isMirrorDescentRegular_socialNetwork hp hb0 hb1 hω₀ i
  have hsub := isSubgradDecomposableBounded_socialNetwork p hb0 hb1.le
  obtain ⟨hpoiss, hcross⟩ := finiteIrreducible_assumptions_3_4_3_5
    (isStochasticMatrix_pairMatrix hω₀ hb0.le i) (isIrreducible_pairMatrix hω₀ hb0 i) hr hsub
  have hus := isUniqueStationary_unichainKernel hPair
  have hμ := hus.isProb
  by_cases hne : {u ∈ Θ | ε ≤ l1Seminorm (p + 1) (u - uStar)}.Nonempty
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_margin_on_norm_ge hb0 hb1 hω₀ i hε hne
    obtain ⟨C, hC⟩ := hE.bound
    refine Asymptotics.IsBigO.of_bound (C / δ) ?_
    filter_upwards [hC] with T hCT
    let uBar := ergodicAvgIterate Θ (gNodeM p b_min) Convex.negEntropy (sched T)
      (Convex.simplexBarycenter (Fin (p + 1))) T
    have huBar_mem : ∀ ω, uBar ω ∈ Θ := fun ω ↦
      ergodicAvgIterate_mem_of_convex hr.convex_Θ (hsched T)
        fun t ↦ hr.mmdIterates_mem_Θ (hsched T) ω t
    let Z : (ℕ → (Fin p → Bool) × Bool) → ℝ := fun ω ↦ fBarNodeM hω₀ hb0 i (uBar ω) -
      fBarNodeM hω₀ hb0 i uStar
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
      sub_nonneg.mpr (by simpa [fBarNodeM_apply] using hr.isMinOn_θStar (huBar_mem ω))
    have hInt := integrable_stationaryObj_ergodicAvgIterate hus hr hsub
      hpoiss (hcross y₀) (hsched T) T
    have hIntBar : Integrable (fun ω ↦ fBarNodeM hω₀ hb0 i (uBar ω)) P := by
      simpa only [fBarNodeM_apply] using hInt
    have hZ_int : Integrable Z P := hIntBar.sub (integrable_const _)
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ_nn) hZ_int δ
    have hset : {ω | ε ≤ l1Seminorm (p + 1) (uBar ω - uStar)} ⊆ {ω | δ ≤ Z ω} :=
      fun ω hω ↦ hδ (uBar ω) (huBar_mem ω) hω
    have hmono : P.real {ω | ε ≤ l1Seminorm (p + 1) (uBar ω - uStar)} ≤ P.real {ω | δ ≤ Z ω} :=
      measureReal_mono hset
    have hint_eq : ∫ ω, Z ω ∂P = (∫ ω, fBarNodeM hω₀ hb0 i (uBar ω) ∂P) -
        fBarNodeM hω₀ hb0 i uStar := by
      rw [integral_sub hIntBar (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hle : P.real {ω | ε ≤ l1Seminorm (p + 1) (uBar ω - uStar)} ≤
        (∫ ω, Z ω ∂P) / δ := by
      rw [le_div_iff₀ hδ_pos]
      exact (mul_le_mul_of_nonneg_right hmono hδ_pos.le).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs,
      abs_of_nonneg (hrate T)]
    rw [hint_eq] at hle
    have hZ_nonneg : 0 ≤ (∫ ω, fBarNodeM hω₀ hb0 i (uBar ω) ∂P) - fBarNodeM hω₀ hb0 i uStar :=
      (mul_nonneg hδ_pos.le measureReal_nonneg).trans (hint_eq ▸ hmarkov)
    rw [Real.norm_eq_abs, abs_of_nonneg hZ_nonneg, Real.norm_eq_abs, abs_of_nonneg (hrate T)] at hCT
    exact hle.trans ((div_le_div_of_nonneg_right hCT hδ_pos.le).trans_eq (by ring))
  · refine Asymptotics.IsBigO.of_bound 0 (.of_forall fun T ↦ ?_)
    have hemp : {ω | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate Θ (gNodeM p b_min)
        Convex.negEntropy (sched T) (Convex.simplexBarycenter (Fin (p + 1))) T ω - uStar)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hmem
      exact hne ⟨_, ergodicAvgIterate_mem_of_convex hr.convex_Θ (hsched T)
        fun t ↦ hr.mmdIterates_mem_Θ (hsched T) ω t, hmem⟩
    rw [hemp, measureReal_empty, norm_zero, zero_mul]

/-- **Convergence in probability `(755)`** under known horizon `ε_t = α / √(T + 1)`:
`ℙ(‖ū_T^{(i)} - u^*‖_1 ≥ ε) = O(T⁻¹/²)` and tends to `0`. -/
theorem tendsto_prob_dist_ge_knownHorizon {p : ℕ} {b_min : ℝ} (hp : 1 ≤ p) (hb0 : 0 < b_min)
    (hb1 : b_min < 1) {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (i : Fin p) (y₀ : (Fin p → Bool) × Bool)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    let hPair := isUnichain_pairMatrix hω₀ hb0 i
    let sched : ℕ → ℕ → ℝ := fun T _ ↦ α / Real.sqrt ((T : ℝ) + 1)
    let prob := fun T : ℕ ↦ (markovChainLaw (Measure.dirac y₀) (unichainKernel hPair)).real
      {ω | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1)))
        (gNodeM p b_min) Convex.negEntropy (sched T) (Convex.simplexBarycenter (Fin (p + 1))) T ω -
        phiTransform p b_min (ω₀ i))}
    prob =O[atTop] (fun T : ℕ ↦ (Real.sqrt T)⁻¹) ∧ Tendsto prob atTop (𝓝 0) := by
  dsimp only
  have hr := isMirrorDescentRegular_socialNetwork hp hb0 hb1 hω₀ i
  have hsub := isSubgradDecomposableBounded_socialNetwork p hb0 hb1.le
  obtain ⟨hpoiss, hcross⟩ := finiteIrreducible_assumptions_3_4_3_5
    (isStochasticMatrix_pairMatrix hω₀ hb0.le i) (isIrreducible_pairMatrix hω₀ hb0 i) hr hsub
  have hE_raw := mmd_knownHorizon_isBigO (isUniqueStationary_unichainKernel _) hr hsub hpoiss
    (hcross y₀) hα
  have hO := prob_dist_ge_isBigO_of_rate hp hb0 hb1 hω₀ i y₀
    (fun T _ ↦ α / Real.sqrt ((T : ℝ) + 1))
    (fun _ _ ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity)))
    (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by simpa only [fBarNodeM_apply] using hE_raw) hε
  have hlim : Tendsto (fun T : ℕ ↦ (Real.sqrt T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact ⟨hO, hO.trans_tendsto hlim⟩

/-- **Convergence in probability `(755)`** under fixed horizon-free schedule `ε_t = α / √(t + 1)`:
`ℙ(‖ū_T^{(i)} - u^*‖_1 ≥ ε) = O(log T / √T)` and tends to `0`. -/
theorem tendsto_prob_dist_ge_unknownHorizon {p : ℕ} {b_min : ℝ} (hp : 1 ≤ p) (hb0 : 0 < b_min)
    (hb1 : b_min < 1) {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (i : Fin p) (y₀ : (Fin p → Bool) × Bool)
    {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    let hPair := isUnichain_pairMatrix hω₀ hb0 i
    let sched : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
    let prob := fun T : ℕ ↦ (markovChainLaw (Measure.dirac y₀) (unichainKernel hPair)).real
      {ω | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1)))
        (gNodeM p b_min) Convex.negEntropy sched (Convex.simplexBarycenter (Fin (p + 1))) T ω -
        phiTransform p b_min (ω₀ i))}
    prob =O[atTop] (fun T : ℕ ↦ Real.log T / Real.sqrt T) ∧ Tendsto prob atTop (𝓝 0) := by
  dsimp only
  have hr := isMirrorDescentRegular_socialNetwork hp hb0 hb1 hω₀ i
  have hsub := isSubgradDecomposableBounded_socialNetwork p hb0 hb1.le
  obtain ⟨hpoiss, hcross⟩ := finiteIrreducible_assumptions_3_4_3_5
    (isStochasticMatrix_pairMatrix hω₀ hb0.le i) (isIrreducible_pairMatrix hω₀ hb0 i) hr hsub
  have hE_raw := mmd_unknownHorizon_isBigO (isUniqueStationary_unichainKernel _) hr hsub hpoiss
    (hcross y₀) hα
  have hO := prob_dist_ge_isBigO_of_rate hp hb0 hb1 hω₀ i y₀
    (fun _ t ↦ α / Real.sqrt ((t : ℝ) + 1))
    (fun _ _ ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity)))
    (rate := fun T : ℕ ↦ Real.log T / Real.sqrt T)
    (fun T ↦ by
      rcases T with _ | T
      · simp
      · exact div_nonneg (Real.log_nonneg (by simp)) (Real.sqrt_nonneg _))
    (by simpa only [fBarNodeM_apply] using hE_raw) hε
  exact ⟨hO, hO.trans_tendsto tendsto_log_div_sqrt_atTop⟩

/-- End-to-end opinion-chain trajectory convergence in probability: under the true opinion-dynamics
chain `{X_t}` initialized at `μ₀`, feeding the pair observations `t ↦ (X_t, X_{t+1}(i))` into
mirror descent yields `ℙ(‖ū_T^{(i)} - Φ((ω₀)_i)‖_1 ≥ ε) → 0`. -/
theorem tendsto_prob_dist_ge_opinionChain {p : ℕ} {b_min : ℝ} (hp : 1 ≤ p) (hb0 : 0 < b_min)
    (hb1 : b_min < 1) {μ₀ : Measure (Fin p → Bool)} [IsProbabilityMeasure μ₀]
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (i : Fin p) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    let hX := isUnichain_opinionMatrix hω₀ hb0
    let sched : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
    Tendsto (fun T : ℕ ↦ (markovChainLaw μ₀ (unichainKernel hX)).real
      {η | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1)))
        (gNodeM p b_min) Convex.negEntropy sched (Convex.simplexBarycenter (Fin (p + 1))) T
        (fun t ↦ (η t, η (t + 1) i)) - phiTransform p b_min (ω₀ i))})
      atTop (𝓝 0) := by
  dsimp only
  let hX := isUnichain_opinionMatrix hω₀ hb0
  let hPair := isUnichain_pairMatrix hω₀ hb0 i
  let μ_pair := pairInitMeasure μ₀ ω₀ i
  have : IsProbabilityMeasure μ_pair := isProbabilityMeasure_pairInitMeasure hω₀ hb0.le i
  have hr := isMirrorDescentRegular_socialNetwork hp hb0 hb1 hω₀ i
  let sched : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
  have hsched : ∀ t, 0 < sched t := fun _ ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity))
  let Y_proj : (ℕ → Fin p → Bool) → ℕ → (Fin p → Bool) × Bool := fun η t ↦ (η t, η (t + 1) i)
  have hY_meas : Measurable Y_proj := measurable_pi_iff.mpr fun t ↦
    (measurable_pi_apply t).prodMk ((measurable_pi_apply i).comp (measurable_pi_apply (t + 1)))
  have hmap_eq : (markovChainLaw μ₀ (unichainKernel hX)).map Y_proj =
      markovChainLaw μ_pair (unichainKernel hPair) := markovChainLaw_pair_eq hω₀ hb0 i
  have heq : ∀ T : ℕ,
      (markovChainLaw μ₀ (unichainKernel hX)).real
        {η | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1)))
          (gNodeM p b_min) Convex.negEntropy sched (Convex.simplexBarycenter (Fin (p + 1))) T
          (fun t ↦ (η t, η (t + 1) i)) - phiTransform p b_min (ω₀ i))} =
      ∑ y₀ : (Fin p → Bool) × Bool, μ_pair.real {y₀} *
        (markovChainLaw (Measure.dirac y₀) (unichainKernel hPair)).real
          {ω | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1)))
            (gNodeM p b_min) Convex.negEntropy sched (Convex.simplexBarycenter (Fin (p + 1))) T ω -
            phiTransform p b_min (ω₀ i))} := by
    intro T
    let E_T : Set (ℕ → (Fin p → Bool) × Bool) :=
      {ω | ε ≤ l1Seminorm (p + 1) (ergodicAvgIterate (Optimization.stdSimplex (Fin (p + 1)))
        (gNodeM p b_min) Convex.negEntropy sched (Convex.simplexBarycenter (Fin (p + 1))) T ω -
        phiTransform p b_min (ω₀ i))}
    have hE_meas : MeasurableSet E_T := measurableSet_le measurable_const
      ((continuous_seminorm (l1Seminorm (p + 1))).measurable.comp
        ((hr.measurable_ergodicAvgIterate hsched T).sub measurable_const))
    have hm1 : (markovChainLaw μ₀ (unichainKernel hX)) (Y_proj ⁻¹' E_T) =
        markovChainLaw μ_pair (unichainKernel hPair) E_T := by
      rw [← Measure.map_apply hY_meas hE_meas, hmap_eq]
    have hm2 : markovChainLaw μ_pair (unichainKernel hPair) E_T =
        ∑ y₀ : (Fin p → Bool) × Bool, μ_pair {y₀} *
          markovChainLaw (Measure.dirac y₀) (unichainKernel hPair) E_T := by
      rw [Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hE_meas (unichainKernel hPair).markovChainKernel.aemeasurable,
        lintegral_fintype]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
      rw [(unichainKernel hPair).markovChainKernel_apply y₀, mul_comm]
    change (markovChainLaw μ₀ (unichainKernel hX)).real (Y_proj ⁻¹' E_T) = _
    rw [Measure.real_def, hm1, hm2, ENNReal.toReal_sum fun y₀ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    rw [ENNReal.toReal_mul, Measure.real_def, Measure.real_def]
  rw [funext heq]
  have hzero : (0 : ℝ) = ∑ y₀ : (Fin p → Bool) × Bool, μ_pair.real {y₀} * 0 := by simp
  rw [hzero]
  exact tendsto_finsetSum Finset.univ fun y₀ _ ↦ tendsto_const_nhds.mul
    (tendsto_prob_dist_ge_unknownHorizon hp hb0 hb1 hω₀ i y₀ hα hε).2

/-! ### Concrete `p = 2, b_min = 1 / 3` two-node social network witness -/

/-- Row `0` parameter vector `[1/3, 1/3, 1/3]` for the `p = 2, b_min = 1/3` witness. -/
noncomputable def twoNodeRow0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 3, 1 / 3]

/-- Definitional formula for `twoNodeRow0`. -/
theorem twoNodeRow0_def :
    twoNodeRow0 = WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by rfl

/-- Coordinate evaluation for `twoNodeRow0`. -/
@[simp]
theorem twoNodeRow0_apply (k : Fin 3) :
    twoNodeRow0 k = ![(1 / 3 : ℝ), 1 / 3, 1 / 3] k := by rfl

/-- Row `1` parameter vector `[1/6, 1/2, 1/3]` for the `p = 2, b_min = 1/3` witness. -/
noncomputable def twoNodeRow1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 2, 1 / 3]

/-- Definitional formula for `twoNodeRow1`. -/
theorem twoNodeRow1_def :
    twoNodeRow1 = WithLp.toLp 2 ![(1 / 6 : ℝ), 1 / 2, 1 / 3] := by rfl

/-- Coordinate evaluation for `twoNodeRow1`. -/
@[simp]
theorem twoNodeRow1_apply (k : Fin 3) :
    twoNodeRow1 k = ![(1 / 6 : ℝ), 1 / 2, 1 / 3] k := by rfl

/-- Directed 2-node social network parameter `ω₀` with `p = 2` and `b_min = 1 / 3`. -/
noncomputable def twoNodeNetwork : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![twoNodeRow0, twoNodeRow1]

/-- Definitional formula for `twoNodeNetwork`. -/
theorem twoNodeNetwork_def :
    twoNodeNetwork = ![twoNodeRow0, twoNodeRow1] := by rfl

/-- Coordinate evaluation for `twoNodeNetwork`. -/
@[simp]
theorem twoNodeNetwork_apply (i : Fin 2) :
    twoNodeNetwork i = ![twoNodeRow0, twoNodeRow1] i := by rfl

/-- Joint satisfiability: `twoNodeNetwork ∈ networkParamSet 2 (1 / 3)` with `0 < 1 / 3 < 1`,
and all standing assumptions + convergence in probability hold simultaneously. -/
theorem twoNodeNetwork_mem_networkParamSet :
    twoNodeNetwork ∈ networkParamSet 2 (1 / 3) := by
  rw [mem_networkParamSet_iff]
  intro i
  fin_cases i
  · rw [mem_nodeParamSet_iff]
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · fin_cases k <;> simp
    · simp
    · simp [Fin.sum_univ_three]; norm_num
  · rw [mem_nodeParamSet_iff]
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · fin_cases k <;> simp
    · simp
    · simp [Fin.sum_univ_three]; norm_num

/-- Concrete `p = 2, b_min = 1 / 3` convergence-in-probability instantiation: non-degenerate
initialization `u₀ ≠ uStar`, `O(T⁻¹/²)` known-horizon rate, `O(log T / √T)` unknown-horizon rate,
and end-to-end opinion-chain convergence for any initial law `μ₀`. -/
theorem twoNodeNetwork_convergence (μ₀ : Measure (Fin 2 → Bool)) [IsProbabilityMeasure μ₀]
    (i : Fin 2) (y₀ : (Fin 2 → Bool) × Bool) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    let hX := isUnichain_opinionMatrix twoNodeNetwork_mem_networkParamSet (by norm_num)
    let hPair := isUnichain_pairMatrix twoNodeNetwork_mem_networkParamSet (by norm_num) i
    let schedKnown : ℕ → ℕ → ℝ := fun T _ ↦ α / Real.sqrt ((T : ℝ) + 1)
    let schedFixed : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
    let u₀ := Convex.simplexBarycenter (Fin 3)
    let uStar := phiTransform 2 (1 / 3) (twoNodeNetwork i)
    let probKnown := fun T : ℕ ↦ (markovChainLaw (Measure.dirac y₀) (unichainKernel hPair)).real
      {ω | ε ≤ l1Seminorm 3 (ergodicAvgIterate (Optimization.stdSimplex (Fin 3))
        (gNodeM 2 (1 / 3)) Convex.negEntropy (schedKnown T) u₀ T ω - uStar)}
    let probFixed := fun T : ℕ ↦ (markovChainLaw (Measure.dirac y₀) (unichainKernel hPair)).real
      {ω | ε ≤ l1Seminorm 3 (ergodicAvgIterate (Optimization.stdSimplex (Fin 3))
        (gNodeM 2 (1 / 3)) Convex.negEntropy schedFixed u₀ T ω - uStar)}
    u₀ ≠ uStar ∧
      (probKnown =O[atTop] (fun T : ℕ ↦ (Real.sqrt T)⁻¹) ∧ Tendsto probKnown atTop (𝓝 0)) ∧
      (probFixed =O[atTop] (fun T : ℕ ↦ Real.log T / Real.sqrt T) ∧
        Tendsto probFixed atTop (𝓝 0)) ∧
      Tendsto (fun T : ℕ ↦ (markovChainLaw μ₀ (unichainKernel hX)).real
        {η | ε ≤ l1Seminorm 3 (ergodicAvgIterate (Optimization.stdSimplex (Fin 3))
          (gNodeM 2 (1 / 3)) Convex.negEntropy schedFixed u₀ T
          (fun t ↦ (η t, η (t + 1) i)) - uStar)}) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x (Fin.last 2)) heq
    have hlast : phiTransform 2 (1 / 3) (twoNodeNetwork i) (Fin.last 2) = 0 := by
      simp only [phiTransform_apply, ↓reduceIte]
      fin_cases i <;> simp
    have hbar : Convex.simplexBarycenter (Fin 3) (Fin.last 2) = (3 : ℝ)⁻¹ := by
      simp [Convex.simplexBarycenter_apply]
    rw [hbar, hlast] at hcoord
    norm_num at hcoord
  · exact tendsto_prob_dist_ge_knownHorizon (by decide) (by norm_num) (by norm_num)
      twoNodeNetwork_mem_networkParamSet i y₀ hα hε
  · exact tendsto_prob_dist_ge_unknownHorizon (by decide) (by norm_num) (by norm_num)
      twoNodeNetwork_mem_networkParamSet i y₀ hα hε
  · exact tendsto_prob_dist_ge_opinionChain (by decide) (by norm_num) (by norm_num)
      twoNodeNetwork_mem_networkParamSet i hα hε

end Papers.arxiv_2610_34433

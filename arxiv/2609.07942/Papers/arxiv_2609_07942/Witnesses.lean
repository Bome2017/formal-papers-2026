module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala,
   "Universal approximation of continuous maps between topological vector spaces",
   arXiv:2609.07942 (v2), https://arxiv.org/abs/2609.07942v2. Original paper copyright (c) 2026
   Emanuele Zappala, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_2.NeighborhoodBasis
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2609_07942.LocallyConvex
public import Papers.arxiv_2609_07942.NonLocallyConvex

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.UniformSpace.KatetovExtension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Intended-Domain Witnesses and Joint Non-Vacuity Verification

Concrete, non-degenerate, infinite-dimensional intended-domain witnesses verifying that every
theorem in Sections 3 and 4 of Emanuele Zappala, *Universal approximation of continuous maps between
topological vector spaces* (`arXiv:2609.07942v2`) is jointly satisfiable on genuine functional and
sequence spaces:

1. **Infinite-dimensional Hilbert space** `lp (fun _ : ℕ ↦ ℝ) 2` ($\ell^2(\mathbb{N}, \mathbb{R})$)
   on a compact Hilbert cube, witnessing `thm:Universal`
   (`universal_approximation_locallyConvex_paracompact`).
2. **Uncountable non-metrizable product space** `ℝ → ℝ` on the compact Tychonoff cube
   `[0, 1]^ℝ` with nonlinear operator `f ↦ (t ↦ f t * f (t + 1))`, witnessing
   `thm:Universal_no-paracompact` (`universal_approximation_locallyConvex`).
3. **Non-locally-convex paracompact Hausdorff TVS** `LpHalfSeq ℝ` ($\ell^{1/2}_c(\mathbb{N},
   \mathbb{R})$) on an embedded compact $2$-cube of exact Lebesgue covering dimension $2$,
   witnessing `lem:nonlocal_T_approx` and `thm:Universal_NLC` (`nonlocal_T_approx` and
   `universal_approximation_nonLocallyConvex`).

## Main declarations

* `Papers.arxiv_2609_07942.not_finiteDimensional_l2_nat_real`,
  `Papers.arxiv_2609_07942.hilbertCubeL2`,
  `Papers.arxiv_2609_07942.isCompact_hilbertCubeL2`,
  `Papers.arxiv_2609_07942.witness_universal_l2_paracompact`: infinite-dimensional paracompact
  locally convex Hilbert-space witness for `thm:Universal`.
* `Papers.arxiv_2609_07942.not_finiteDimensional_real_pi`,
  `Papers.arxiv_2609_07942.witness_universal_real_pi_no_paracompact`: uncountable
  non-metrizable locally convex product-space witness for `thm:Universal_no-paracompact` without
  paracompactness.
* `Papers.arxiv_2609_07942.not_finiteDimensional_lpHalfSeq_real`,
  `Papers.arxiv_2609_07942.lpHalfSeqCube`,
  `Papers.arxiv_2609_07942.coveringDim_lpHalfSeqCube`,
  `Papers.arxiv_2609_07942.witness_nonlocal_approx_lpHalfSeq`,
  `Papers.arxiv_2609_07942.witness_universal_lpHalfSeq_nonLocallyConvex`: infinite-dimensional
  non-locally-convex paracompact metric TVS witnesses of covering dimension $2$ for
  `lem:nonlocal_T_approx` and `thm:Universal_NLC`.

## Source correspondence

* `arXiv:2609.07942v2` (`universal_tvs_v2.tex`), Sections 1, 3, and 4:
  concrete Hilbert, non-metrizable locally convex product, and non-locally-convex sequence-space
  instantiations of `thm:Universal`, `thm:Universal_no-paracompact`, `lem:nonlocal_T_approx`, and
  `thm:Universal_NLC`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped Pointwise ENNReal

namespace Papers.arxiv_2609_07942

/-! ### 1. Infinite-Dimensional Hilbert Space Witness (`ℓ²(ℕ, ℝ)`) -/

section L2Witness

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_l2_nat_real : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let N : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  let v : Fin N → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i.1 (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord : (∑ j : Fin N, c j • v j) i.1 = (0 : ℝ) := by
      rw [hc]
      rfl
    have hsum : (∑ j : Fin N, c j • v j) i.1 = ∑ j : Fin N, (c j • v j) i.1 := by
      simp only [lp.coeFn_sum, Finset.sum_apply]
    rw [hsum] at hcoord
    have hterm : ∑ j : Fin N, (c j • v j) i.1 = c i := by
      rw [Finset.sum_eq_single i]
      · simp only [v, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, mul_one]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := (Fin.val_ne_of_ne hji).symm
        have hsingle : (v j) i.1 = 0 :=
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ) hne
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hsingle, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hterm] at hcoord
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Coordinate-wise Hilbert cube $\{x \in \ell^2(\mathbb{N}, \mathbb{R}) \mid \forall n,\,
|x_n| \le (1 / 2)^n\}$. -/
def hilbertCubeL2 : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | ∀ n : ℕ, |x n| ≤ (1 / 2 : ℝ) ^ n}

/-- Definitional formula for `hilbertCubeL2`. -/
theorem hilbertCubeL2_def :
    hilbertCubeL2 = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, |x n| ≤ (1 / 2 : ℝ) ^ n} := rfl

private lemma memLp_two_of_abs_le_half_pow {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, |f n| ≤ (1 / 2 : ℝ) ^ n) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsum : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
  have h1 : |f n| ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hf n) 2
  have h2 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  exact h1.trans_eq h2

/-- The Hilbert cube `hilbertCubeL2` is compact in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompact_hilbertCubeL2 : IsCompact hilbertCubeL2 := by
  let C : Set (ℕ → ℝ) := Set.pi univ fun n : ℕ ↦ Icc (-(1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n)
  let emb : C → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun f ↦ ⟨f.1, memLp_two_of_abs_le_half_pow fun n ↦ abs_le.mpr (f.2 n trivial)⟩
  have hemb_cont : Continuous emb := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have htail_tend :
        Tendsto (fun N : ℕ ↦ 4 * ((1 / 4 : ℝ) ^ N / (1 - 1 / 4))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [zero_div, mul_zero] using (hpow.div_const (1 - 1 / 4 : ℝ)).const_mul 4
    obtain ⟨N, hN⟩ :=
      (htail_tend.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2))).exists
    let δ : ℝ := ε / Real.sqrt (2 * ((N : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    let U : Set (ℕ → ℝ) :=
      Set.pi (Finset.range N : Set ℕ) fun n ↦ Metric.ball (f.1 n) δ
    have hU_open : IsOpen U :=
      isOpen_set_pi (Finset.finite_toSet _) fun n _ ↦ Metric.isOpen_ball
    have hfU : f.1 ∈ U := fun n _ ↦ Metric.mem_ball_self hδ
    have hpre : ((Subtype.val : C → ℕ → ℝ) ⁻¹' U) ∈ 𝓝 f :=
      (hU_open.preimage continuous_subtype_val).mem_nhds hfU
    refine Filter.mem_of_superset hpre fun g hg ↦ ?_
    change dist (emb g) (emb f) < ε
    rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow]
    change Real.sqrt (∑' n : ℕ, ‖(emb g - emb f) n‖ ^ 2) < ε
    rw [Real.sqrt_lt' hε]
    have hsumm : Summable (fun n : ℕ ↦ ‖(emb g - emb f) n‖ ^ 2) := by
      have hmem : Memℓp (emb g - emb f : lp (fun _ : ℕ ↦ ℝ) 2) 2 := (emb g - emb f).2
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem
    have hsplit : (∑' n : ℕ, ‖(emb g - emb f) n‖ ^ 2) =
        (∑ n ∈ Finset.range N, ‖(emb g - emb f) n‖ ^ 2) +
          ∑' n : ℕ, ‖(emb g - emb f) (n + N)‖ ^ 2 := by
      simpa only [Real.rpow_two] using (hsumm.sum_add_tsum_nat_add N).symm
    have hhead : (∑ n ∈ Finset.range N, ‖(emb g - emb f) n‖ ^ 2) ≤ (N : ℝ) * δ ^ 2 := by
      calc (∑ n ∈ Finset.range N, ‖(emb g - emb f) n‖ ^ 2)
          ≤ ∑ _n ∈ Finset.range N, δ ^ 2 := Finset.sum_le_sum fun n hn ↦ by
            have hgn : dist (g.1 n) (f.1 n) < δ := hg n (Finset.mem_coe.mp hn)
            rw [Real.dist_eq] at hgn
            change |(g.1 n - f.1 n)| ^ 2 ≤ δ ^ 2
            exact pow_le_pow_left₀ (abs_nonneg _) hgn.le 2
        _ = (N : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
    have hhead_lt : (N : ℝ) * δ ^ 2 < ε ^ 2 / 2 := by
      have hsq : δ ^ 2 = ε ^ 2 / (2 * ((N : ℝ) + 1)) := by
        dsimp only [δ]
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]
      have hNlt : (N : ℝ) < (N : ℝ) + 1 := lt_add_one _
      calc (N : ℝ) * (ε ^ 2 / (2 * ((N : ℝ) + 1)))
          = ((N : ℝ) / ((N : ℝ) + 1)) * (ε ^ 2 / 2) := by field_simp
        _ < 1 * (ε ^ 2 / 2) := by
          gcongr
          exact (div_lt_one (by positivity)).mpr hNlt
        _ = ε ^ 2 / 2 := one_mul _
    have htail_bound : ∀ n : ℕ,
        ‖(emb g - emb f) (n + N)‖ ^ 2 ≤ 4 * (1 / 4 : ℝ) ^ (n + N) := fun n ↦ by
      change |g.1 (n + N) - f.1 (n + N)| ^ 2 ≤ 4 * (1 / 4 : ℝ) ^ (n + N)
      have hg_bd : |g.1 (n + N)| ≤ (1 / 2 : ℝ) ^ (n + N) := abs_le.mpr (g.2 (n + N) trivial)
      have hf_bd : |f.1 (n + N)| ≤ (1 / 2 : ℝ) ^ (n + N) := abs_le.mpr (f.2 (n + N) trivial)
      have hsub_le : |g.1 (n + N) - f.1 (n + N)| ≤ 2 * (1 / 2 : ℝ) ^ (n + N) := by
        calc |g.1 (n + N) - f.1 (n + N)|
            ≤ |g.1 (n + N)| + |f.1 (n + N)| := abs_sub _ _
          _ ≤ (1 / 2 : ℝ) ^ (n + N) + (1 / 2 : ℝ) ^ (n + N) := add_le_add hg_bd hf_bd
          _ = 2 * (1 / 2 : ℝ) ^ (n + N) := by ring
      calc |g.1 (n + N) - f.1 (n + N)| ^ 2
          ≤ (2 * (1 / 2 : ℝ) ^ (n + N)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub_le 2
        _ = 4 * ((1 / 2 : ℝ) ^ (n + N)) ^ 2 := by ring
        _ = 4 * (1 / 4 : ℝ) ^ (n + N) := by
          rw [← pow_mul, mul_comm (n + N) 2, pow_mul]
          norm_num
    have hgeom : Summable (fun n : ℕ ↦ 4 * (1 / 4 : ℝ) ^ (n + N)) := by
      have h0 : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa only [pow_add, mul_assoc] using (h0.mul_right ((1 / 4 : ℝ) ^ N)).mul_left 4
    have htail_tsum : (∑' n : ℕ, ‖(emb g - emb f) (n + N)‖ ^ 2) < ε ^ 2 / 2 := by
      have hle : (∑' n : ℕ, ‖(emb g - emb f) (n + N)‖ ^ 2) ≤
          ∑' n : ℕ, 4 * (1 / 4 : ℝ) ^ (n + N) :=
        (hsumm.comp_injective (add_left_injective N)).tsum_le_tsum htail_bound hgeom
      have hval : (∑' n : ℕ, 4 * (1 / 4 : ℝ) ^ (n + N)) = 4 * ((1 / 4 : ℝ) ^ N / (1 - 1 / 4)) := by
        simp_rw [pow_add]
        rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      exact (hle.trans_eq hval).trans_lt hN
    linarith
  have hC_comp : CompactSpace C :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have himg : Set.range emb = hilbertCubeL2 := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨f, rfl⟩ n
      exact abs_le.mpr (f.2 n trivial)
    · refine ⟨⟨x, fun n _ ↦ abs_le.mp (hx n)⟩, ?_⟩
      rfl
  rw [← himg]
  exact isCompact_range hemb_cont

/-- Intended-domain witness for `thm:Universal`: on the infinite-dimensional paracompact locally
convex Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, the nonlinear continuous operator
`T x = ‖x‖^2 • e₀ + (x 0 * x 1) • e₁` is uniformly approximated on the compact Hilbert cube
`hilbertCubeL2` within any `ε > 0` by both two-layer `Real.tanh` and `Real.relu` networks. -/
theorem witness_universal_l2_paracompact {ε : ℝ} (hε : 0 < ε) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (n m : ℕ) (E_n E_m : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
        FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
        Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
        ∃ (P_X : C(lp (fun _ : ℕ ↦ ℝ) 2, E_n))
          (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
          (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m))
          (f_tanh : FeedForwardNet Real.tanh n m)
          (f_relu : FeedForwardNet Real.relu n m),
          f_tanh.hiddenDepth = 0 ∧
          ∀ x ∈ hilbertCubeL2,
            dist (‖x‖ ^ 2 • lp.single 2 0 (1 : ℝ) + (x 0 * x 1) • lp.single 2 1 (1 : ℝ))
              (φ_m.symm (f_tanh (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) < ε ∧
            dist (‖x‖ ^ 2 • lp.single 2 0 (1 : ℝ) + (x 0 * x 1) • lp.single 2 1 (1 : ℝ))
              (φ_m.symm (f_relu (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) < ε := by
  let T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun x ↦ ‖x‖ ^ 2 • lp.single 2 0 (1 : ℝ) + (x 0 * x 1) • lp.single 2 1 (1 : ℝ)
  have hT_cont : Continuous T :=
    ((continuous_norm.pow 2).smul continuous_const).add
      ((((continuous_apply 0).comp lp.uniformContinuous_coe.continuous).mul
        ((continuous_apply 1).comp lp.uniformContinuous_coe.continuous)).smul continuous_const)
  have hball_mem : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) (ε / 2) ∈
      𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2) :=
    Metric.ball_mem_nhds 0 (half_pos hε)
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, φ_n, φ_m, f_tanh, hdepth, _, hf_tanh⟩ :=
    universal_approximation_locallyConvex_paracompact_exists hT_cont isCompact_hilbertCubeL2
      hball_mem Real.continuous_tanh
      ⟨1, fun t ↦ abs_le.mpr ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩⟩
      ⟨0, 1, Real.tanh_strictMono.injective.ne zero_ne_one⟩
  let C : Set (EuclideanSpace ℝ (Fin n)) := φ_n '' (P_X '' hilbertCubeL2)
  have hC : IsCompact C := (isCompact_hilbertCubeL2.image P_X.continuous).image φ_n.continuous
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    exists_pos_norm_sub_lt_mem_of_nhds_zero φ_m hball_mem
  obtain ⟨f_relu, hf_relu⟩ :=
    exists_feedForwardNet_relu_norm_sub_lt hC (f_tanh.continuous_eval
      Real.continuous_tanh).continuousOn hδ
  refine ⟨not_finiteDimensional_l2_nat_real, n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X,
    φ_n, φ_m, f_tanh, f_relu, hdepth, fun x hx ↦ ?_⟩
  have htanh_mem : T x - (φ_m.symm (f_tanh (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) (ε / 2) := hf_tanh x hx
  rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at htanh_mem
  have hrelu_diff : ‖f_tanh (φ_n (P_X x)) - f_relu (φ_n (P_X x))‖ < δ :=
    hf_relu (φ_n (P_X x)) ⟨P_X x, ⟨x, hx, rfl⟩, rfl⟩
  have hrelu_mem : (φ_m.symm (f_tanh (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) -
      (φ_m.symm (f_relu (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) (ε / 2) :=
    hδ_ball _ _ hrelu_diff
  rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at hrelu_mem
  refine ⟨htanh_mem.trans (half_lt_self hε), ?_⟩
  have htri : dist (T x) (φ_m.symm (f_relu (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) ≤
      dist (T x) (φ_m.symm (f_tanh (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) +
      dist (φ_m.symm (f_tanh (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2)
        (φ_m.symm (f_relu (φ_n (P_X x))) : lp (fun _ : ℕ ↦ ℝ) 2) :=
    dist_triangle _ _ _
  linarith

end L2Witness

/-! ### 2. Uncountable Non-Metrizable Locally Convex Product Witness (`ℝ → ℝ`) -/

section PiRealWitness

/-- The uncountable product TVS `ℝ → ℝ` is infinite-dimensional. -/
theorem not_finiteDimensional_real_pi : ¬ FiniteDimensional ℝ (ℝ → ℝ) := by
  intro hfin
  let N : ℕ := Module.finrank ℝ (ℝ → ℝ) + 1
  let v : Fin N → (ℝ → ℝ) := fun i t ↦ if t = (i.1 : ℝ) then 1 else 0
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord : (∑ j : Fin N, c j • v j) (i.1 : ℝ) = (0 : ℝ) := by
      rw [hc]
      rfl
    have hsum : (∑ j : Fin N, c j • v j) (i.1 : ℝ) = ∑ j : Fin N, c j * v j (i.1 : ℝ) := by
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum] at hcoord
    have hterm : ∑ j : Fin N, c j * v j (i.1 : ℝ) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji
        have hne : (i.1 : ℝ) ≠ (j.1 : ℝ) := by
          exact_mod_cast (Fin.val_ne_of_ne hji).symm
        simp [v, hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hterm] at hcoord
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Intended-domain witness for `thm:Universal_no-paracompact`: the uncountable locally convex TVS
`ℝ → ℝ` is non-metrizable and infinite-dimensional, and the continuous nonlinear shift-product
operator `f ↦ (t ↦ f t * f (t + 1))` is approximated on the compact Tychonoff cube `[0, 1]^ℝ` on
an open neighborhood `W ⊇ [0, 1]^ℝ` without paracompactness. -/
theorem witness_universal_real_pi_no_paracompact {ε : ℝ} (hε : 0 < ε) :
    ¬ TopologicalSpace.MetrizableSpace (ℝ → ℝ) ∧
      ¬ FiniteDimensional ℝ (ℝ → ℝ) ∧
      ∃ (n m : ℕ) (E_n E_m : Submodule ℝ (ℝ → ℝ)),
        FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
        Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
        ∃ (W : Set (ℝ → ℝ)) (P_X : (ℝ → ℝ) → E_n),
          IsOpen W ∧ (Set.pi univ fun _ : ℝ ↦ Icc (0 : ℝ) 1) ⊆ W ∧ ContinuousOn P_X W ∧
          ∃ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
            (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m))
            (f_tanh : FeedForwardNet Real.tanh n m)
            (f_relu : FeedForwardNet Real.relu n m),
            f_tanh.hiddenDepth = 0 ∧
            ContinuousOn (fun x ↦ (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ)) W ∧
            ContinuousOn (fun x ↦ (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ)) W ∧
            ∀ x ∈ (Set.pi univ fun _ : ℝ ↦ Icc (0 : ℝ) 1),
              |(fun t ↦ x t * x (t + 1)) 0 -
                  (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 0| < ε ∧
              |(fun t ↦ x t * x (t + 1)) 1 -
                  (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 1| < ε ∧
              |(fun t ↦ x t * x (t + 1)) 0 -
                  (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 0| < ε ∧
              |(fun t ↦ x t * x (t + 1)) 1 -
                  (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 1| < ε := by
  let K : Set (ℝ → ℝ) := Set.pi univ fun _ : ℝ ↦ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let T : (ℝ → ℝ) → (ℝ → ℝ) := fun x t ↦ x t * x (t + 1)
  have hT : Continuous T :=
    continuous_pi fun t ↦ (continuous_apply t).mul (continuous_apply (t + 1))
  let U : Set (ℝ → ℝ) := {g : ℝ → ℝ | |g 0| < ε / 2 ∧ |g 1| < ε / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  have hU0 : (0 : ℝ → ℝ) ∈ U := by
    simp [U, half_pos hε]
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, W, P_X, hW_open, hKW, hPX_cont,
    φ_n, φ_m, f_tanh, hdepth, hcont_tanh, hf_tanh⟩ :=
    universal_approximation_locallyConvex_exists hT hK (hU_open.mem_nhds hU0) Real.continuous_tanh
      ⟨1, fun t ↦ abs_le.mpr ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩⟩
      ⟨0, 1, Real.tanh_strictMono.injective.ne zero_ne_one⟩
  let C : Set (EuclideanSpace ℝ (Fin n)) := φ_n '' (P_X '' K)
  have hC : IsCompact C := (hK.image_of_continuousOn (hPX_cont.mono hKW)).image φ_n.continuous
  obtain ⟨δ, hδ, hδ_U⟩ := exists_pos_norm_sub_lt_mem_of_nhds_zero φ_m (hU_open.mem_nhds hU0)
  obtain ⟨f_relu, hf_relu⟩ :=
    exists_feedForwardNet_relu_norm_sub_lt hC (f_tanh.continuous_eval
      Real.continuous_tanh).continuousOn hδ
  have hcont_relu : ContinuousOn (fun x ↦ (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ)) W :=
    continuous_subtype_val.comp_continuousOn
      (φ_m.symm.continuous.comp_continuousOn
        ((f_relu.continuous_eval Real.continuous_relu).comp_continuousOn
          (φ_n.continuous.comp_continuousOn hPX_cont)))
  refine ⟨UniformSpace.not_metrizableSpace_pi_real, not_finiteDimensional_real_pi,
    n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, W, P_X, hW_open, hKW, hPX_cont,
    φ_n, φ_m, f_tanh, f_relu, hdepth, hcont_tanh, hcont_relu, fun x hx ↦ ?_⟩
  have htanh_mem := hf_tanh x hx
  have hrelu_diff : ‖f_tanh (φ_n (P_X x)) - f_relu (φ_n (P_X x))‖ < δ :=
    hf_relu (φ_n (P_X x)) ⟨P_X x, ⟨x, hx, rfl⟩, rfl⟩
  have hrelu_mem := hδ_U _ _ hrelu_diff
  have h0_t : |T x 0 - (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 0| < ε / 2 := htanh_mem.1
  have h1_t : |T x 1 - (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 1| < ε / 2 := htanh_mem.2
  have h0_tr : |(φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 0 -
      (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 0| < ε / 2 := hrelu_mem.1
  have h1_tr : |(φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 1 -
      (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 1| < ε / 2 := hrelu_mem.2
  refine ⟨h0_t.trans (half_lt_self hε), h1_t.trans (half_lt_self hε), ?_, ?_⟩
  · calc |T x 0 - (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 0|
        ≤ |T x 0 - (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 0| +
            |(φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 0 -
              (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 0| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h0_t h0_tr
      _ = ε := add_halves ε
  · calc |T x 1 - (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 1|
        ≤ |T x 1 - (φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 1| +
            |(φ_m.symm (f_tanh (φ_n (P_X x))) : ℝ → ℝ) 1 -
              (φ_m.symm (f_relu (φ_n (P_X x))) : ℝ → ℝ) 1| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_t h1_tr
      _ = ε := add_halves ε

end PiRealWitness

/-! ### 3. Non-Locally Convex Metric TVS Witness (`LpHalfSeq ℝ`, dim 2) -/

section LpHalfSeqWitness

/-- The non-locally-convex Hausdorff metric TVS `LpHalfSeq ℝ` is infinite-dimensional. -/
theorem not_finiteDimensional_lpHalfSeq_real : ¬ FiniteDimensional ℝ (LpHalfSeq ℝ) := by
  intro hfin
  let N : ℕ := Module.finrank ℝ (LpHalfSeq ℝ) + 1
  let v : Fin N → LpHalfSeq ℝ := fun i ↦ LpHalfSeq.single i.1 (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord : (∑ j : Fin N, c j • v j).toFinsupp i.1 = (0 : ℝ) := by
      rw [hc, LpHalfSeq.toFinsupp_zero, Finsupp.zero_apply]
    rw [LpHalfSeq.toFinsupp_sum] at hcoord
    have hsum : (∑ j : Fin N, (c j • v j).toFinsupp) i.1 =
        ∑ j : Fin N, (c j • v j).toFinsupp i.1 :=
      map_sum (Finsupp.applyAddHom i.1) (fun j ↦ (c j • v j).toFinsupp) Finset.univ
    rw [hsum] at hcoord
    have hterm : ∑ j : Fin N, (c j • v j).toFinsupp i.1 = c i := by
      rw [Finset.sum_eq_single i]
      · simp [v, LpHalfSeq.smul_single]
      · intro j _ hji
        dsimp only [v]
        rw [LpHalfSeq.smul_single, LpHalfSeq.toFinsupp_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_of_ne (Fin.val_ne_of_ne hji.symm)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hterm] at hcoord
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Every coordinate evaluation `x ↦ x.toFinsupp k` on `LpHalfSeq ℝ` is continuous. -/
theorem continuous_lpHalfSeq_coord (k : ℕ) :
    Continuous (fun x : LpHalfSeq ℝ ↦ x.toFinsupp k) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, fun y hy ↦ ?_⟩
  have hsqrt : Real.sqrt |y.toFinsupp k - x.toFinsupp k| ≤ dist y x := by
    by_cases h0 : y.toFinsupp k - x.toFinsupp k = 0
    · rw [h0, abs_zero, Real.sqrt_zero]
      exact dist_nonneg
    · have hmem : k ∈ (y.toFinsupp - x.toFinsupp).support := by
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply]
        exact h0
      rw [LpHalfSeq.dist_eq]
      calc Real.sqrt |y.toFinsupp k - x.toFinsupp k|
          = Real.sqrt ‖y.toFinsupp k - x.toFinsupp k‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∑ n ∈ (y.toFinsupp - x.toFinsupp).support,
              Real.sqrt ‖y.toFinsupp n - x.toFinsupp n‖ :=
            Finset.single_le_sum (f := fun n ↦ Real.sqrt ‖y.toFinsupp n - x.toFinsupp n‖)
              (fun _ _ ↦ Real.sqrt_nonneg _) hmem
  have hsq : |y.toFinsupp k - x.toFinsupp k| ≤ (dist y x) ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (abs_nonneg _)] at hpow
  rw [Real.dist_eq]
  have hlt2 : (dist y x) ^ 2 < (Real.sqrt ε) ^ 2 :=
    pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
  rw [Real.sq_sqrt hε.le] at hlt2
  exact hsq.trans_lt hlt2

/-- Embedded compact $2$-cube $[0, 1]^2 \subseteq \ell^{1/2}_c(\mathbb{N}, \mathbb{R})$. -/
def lpHalfSeqCube : Set (LpHalfSeq ℝ) :=
  Set.range fun u : Icc (0 : Fin 2 → ℝ) 1 ↦
    u.1 0 • LpHalfSeq.single 0 1 + u.1 1 • LpHalfSeq.single 1 1

/-- Definitional formula for `lpHalfSeqCube`. -/
theorem lpHalfSeqCube_def :
    lpHalfSeqCube = Set.range fun u : Icc (0 : Fin 2 → ℝ) 1 ↦
      u.1 0 • LpHalfSeq.single 0 1 + u.1 1 • LpHalfSeq.single 1 1 := rfl

private def lpHalfSeqCubeEmb (u : Icc (0 : Fin 2 → ℝ) 1) : LpHalfSeq ℝ :=
  u.1 0 • LpHalfSeq.single 0 1 + u.1 1 • LpHalfSeq.single 1 1

private lemma continuous_lpHalfSeqCubeEmb : Continuous lpHalfSeqCubeEmb := by
  have h0 : Continuous (fun u : Icc (0 : Fin 2 → ℝ) 1 ↦ u.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous (fun u : Icc (0 : Fin 2 → ℝ) 1 ↦ u.1 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

private lemma injective_lpHalfSeqCubeEmb : Function.Injective lpHalfSeqCubeEmb := by
  intro u v huv
  ext j
  have hc (k : ℕ) : (lpHalfSeqCubeEmb u).toFinsupp k = (lpHalfSeqCubeEmb v).toFinsupp k :=
    congrArg (fun z : LpHalfSeq ℝ ↦ z.toFinsupp k) huv
  fin_cases j
  · have h0 := hc 0
    simpa [lpHalfSeqCubeEmb] using h0
  · have h1 := hc 1
    simpa [lpHalfSeqCubeEmb] using h1

private def lpHalfSeqCubeHomeomorph : Icc (0 : Fin 2 → ℝ) 1 ≃ₜ lpHalfSeqCube :=
  have : CompactSpace (Icc (0 : Fin 2 → ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  (continuous_lpHalfSeqCubeEmb.subtype_mk (fun u ↦ Set.mem_range_self u)).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective lpHalfSeqCubeEmb injective_lpHalfSeqCubeEmb)

/-- The embedded $2$-cube `lpHalfSeqCube` is compact in `LpHalfSeq ℝ`. -/
theorem isCompact_lpHalfSeqCube : IsCompact lpHalfSeqCube :=
  show IsCompact (Set.range lpHalfSeqCubeEmb) from isCompact_range continuous_lpHalfSeqCubeEmb

/-- The embedded $2$-cube `lpHalfSeqCube` has exact Lebesgue covering dimension $2$. -/
theorem coveringDim_lpHalfSeqCube : coveringDim lpHalfSeqCube = 2 :=
  lpHalfSeqCubeHomeomorph.symm.coveringDim_congr.trans (coveringDim_unitCube_pi 2)

/-- The embedded $2$-cube `lpHalfSeqCube` has finite Lebesgue covering dimension (`HasCoveringDimLE
lpHalfSeqCube 2`). -/
theorem hasFiniteCoveringDim_lpHalfSeqCube : HasFiniteCoveringDim lpHalfSeqCube :=
  lpHalfSeqCubeHomeomorph.hasFiniteCoveringDim.mp
    (hasCoveringDimLE_unitCube_pi 2).hasFiniteCoveringDim

/-- Intended-domain witness for `lem:nonlocal_T_approx` on the non-locally-convex paracompact metric
TVS `LpHalfSeq ℝ`. -/
theorem witness_nonlocal_approx_lpHalfSeq {ε : ℝ} (hε : 0 < ε) :
    ¬ LocallyConvexSpace ℝ (LpHalfSeq ℝ) ∧
      coveringDim lpHalfSeqCube = 2 ∧
      ∃ (E : Submodule ℝ (LpHalfSeq ℝ)) (F : lpHalfSeqCube → LpHalfSeq ℝ)
        (Fhat : LpHalfSeq ℝ → E),
        FiniteDimensional ℝ E ∧
        Continuous F ∧
        (∀ x : lpHalfSeqCube, F x ∈ E) ∧
        (∀ x : lpHalfSeqCube,
          dist ((x.1.toFinsupp 0 * x.1.toFinsupp 1) • LpHalfSeq.single 0 1 +
            (x.1.toFinsupp 0 ^ 2) • LpHalfSeq.single 1 1) (F x) < ε) ∧
        UniformContinuous Fhat ∧
        ∀ x : lpHalfSeqCube, (Fhat x.1 : LpHalfSeq ℝ) = F x := by
  let T : LpHalfSeq ℝ → LpHalfSeq ℝ := fun x ↦
    (x.toFinsupp 0 * x.toFinsupp 1) • LpHalfSeq.single 0 1 +
      (x.toFinsupp 0 ^ 2) • LpHalfSeq.single 1 1
  have hT : Continuous T :=
    (((continuous_lpHalfSeq_coord 0).mul (continuous_lpHalfSeq_coord 1)).smul continuous_const).add
      ((((continuous_lpHalfSeq_coord 0).pow 2)).smul continuous_const)
  obtain ⟨E, F, Fhat, hfin, hF_cont, hFE, hTF, hFhat_uc, hFhat_eq⟩ :=
    nonlocal_T_approx hT isCompact_lpHalfSeqCube hasFiniteCoveringDim_lpHalfSeqCube
      (Metric.ball_mem_nhds (0 : LpHalfSeq ℝ) hε)
  refine ⟨LpHalfSeq.not_locallyConvexSpace ℝ, coveringDim_lpHalfSeqCube,
    E, F, Fhat, hfin, hF_cont, hFE, fun x ↦ ?_, ?_, hFhat_eq⟩
  · have hmem := hTF x
    rwa [Metric.mem_ball, ← LpHalfSeq.dist_eq_dist_sub_zero] at hmem
  · rw [Metric.uniformContinuous_iff]
    intro η hη
    have hballE : (Subtype.val : E → LpHalfSeq ℝ) ⁻¹' Metric.ball (0 : LpHalfSeq ℝ) η ∈
        𝓝 (0 : E) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : LpHalfSeq ℝ) hη)
    obtain ⟨V', hV', hmod⟩ := (uniformContinuousAddGroup_iff_nhds_zero.mp hFhat_uc) _ hballE
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp hV'
    refine ⟨δ, hδ, fun a b hab ↦ ?_⟩
    have hdiff_mem : a - b ∈ V' :=
      hball_sub (by simpa [Metric.mem_ball, ← LpHalfSeq.dist_eq_dist_sub_zero] using hab)
    have hF_mem := hmod a b hdiff_mem
    simpa [Subtype.dist_eq, LpHalfSeq.dist_eq_dist_sub_zero] using hF_mem

/-- Intended-domain witness for `thm:Universal_NLC`: on the infinite-dimensional non-locally-convex
paracompact metric TVS `LpHalfSeq ℝ`, the nonlinear operator `T x = (x₀ x₁) • e₀ + x₀² • e₁` is
approximated on the $2$-dimensional compact cube `lpHalfSeqCube` within any `ε > 0` by two-layer
`Real.tanh` and `Real.relu` networks. -/
theorem witness_universal_lpHalfSeq_nonLocallyConvex {ε : ℝ} (hε : 0 < ε) :
    ¬ LocallyConvexSpace ℝ (LpHalfSeq ℝ) ∧
      ¬ FiniteDimensional ℝ (LpHalfSeq ℝ) ∧
      coveringDim lpHalfSeqCube = 2 ∧
      ∃ (n m : ℕ) (E_n E_m : Submodule ℝ (LpHalfSeq ℝ)),
        FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
        Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
        ∃ (P_X : C(LpHalfSeq ℝ, E_n))
          (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
          (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m))
          (f_tanh : FeedForwardNet Real.tanh n m)
          (f_relu : FeedForwardNet Real.relu n m),
          f_tanh.hiddenDepth = 0 ∧
          ∀ x ∈ lpHalfSeqCube,
            dist ((x.toFinsupp 0 * x.toFinsupp 1) • LpHalfSeq.single 0 1 +
              (x.toFinsupp 0 ^ 2) • LpHalfSeq.single 1 1)
              (φ_m.symm (f_tanh (φ_n (P_X x))) : LpHalfSeq ℝ) < ε ∧
            dist ((x.toFinsupp 0 * x.toFinsupp 1) • LpHalfSeq.single 0 1 +
              (x.toFinsupp 0 ^ 2) • LpHalfSeq.single 1 1)
              (φ_m.symm (f_relu (φ_n (P_X x))) : LpHalfSeq ℝ) < ε := by
  let T : LpHalfSeq ℝ → LpHalfSeq ℝ := fun x ↦
    (x.toFinsupp 0 * x.toFinsupp 1) • LpHalfSeq.single 0 1 +
      (x.toFinsupp 0 ^ 2) • LpHalfSeq.single 1 1
  have hT : Continuous T :=
    (((continuous_lpHalfSeq_coord 0).mul (continuous_lpHalfSeq_coord 1)).smul continuous_const).add
      ((((continuous_lpHalfSeq_coord 0).pow 2)).smul continuous_const)
  have hball_mem : Metric.ball (0 : LpHalfSeq ℝ) (ε / 2) ∈ 𝓝 (0 : LpHalfSeq ℝ) :=
    Metric.ball_mem_nhds 0 (half_pos hε)
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, hPX⟩ :=
    universal_approximation_nonLocallyConvex hT isCompact_lpHalfSeqCube
      hasFiniteCoveringDim_lpHalfSeqCube hball_mem Real.continuous_tanh
      ⟨1, fun t ↦ abs_le.mpr ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩⟩
      ⟨0, 1, Real.tanh_strictMono.injective.ne zero_ne_one⟩
  obtain ⟨φ_n⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_n n).mpr hn
  obtain ⟨φ_m⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_m m).mpr hm
  obtain ⟨f_tanh, hdepth, _, hf_tanh⟩ := hPX φ_n φ_m
  let C : Set (EuclideanSpace ℝ (Fin n)) := φ_n '' (P_X '' lpHalfSeqCube)
  have hC : IsCompact C := (isCompact_lpHalfSeqCube.image P_X.continuous).image φ_n.continuous
  obtain ⟨δ, hδ, hδ_ball⟩ := exists_pos_norm_sub_lt_mem_of_nhds_zero φ_m hball_mem
  obtain ⟨f_relu, hf_relu⟩ :=
    exists_feedForwardNet_relu_norm_sub_lt hC (f_tanh.continuous_eval
      Real.continuous_tanh).continuousOn hδ
  refine ⟨LpHalfSeq.not_locallyConvexSpace ℝ, not_finiteDimensional_lpHalfSeq_real,
    coveringDim_lpHalfSeqCube, n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, φ_n, φ_m,
    f_tanh, f_relu, hdepth, fun x hx ↦ ?_⟩
  have htanh_mem := hf_tanh x hx
  rw [Metric.mem_ball, ← LpHalfSeq.dist_eq_dist_sub_zero] at htanh_mem
  have hrelu_diff : ‖f_tanh (φ_n (P_X x)) - f_relu (φ_n (P_X x))‖ < δ :=
    hf_relu (φ_n (P_X x)) ⟨P_X x, ⟨x, hx, rfl⟩, rfl⟩
  have hrelu_mem := hδ_ball _ _ hrelu_diff
  rw [Metric.mem_ball, ← LpHalfSeq.dist_eq_dist_sub_zero] at hrelu_mem
  refine ⟨htanh_mem.trans (half_lt_self hε), ?_⟩
  have htri : dist (T x) (φ_m.symm (f_relu (φ_n (P_X x))) : LpHalfSeq ℝ) ≤
      dist (T x) (φ_m.symm (f_tanh (φ_n (P_X x))) : LpHalfSeq ℝ) +
      dist (φ_m.symm (f_tanh (φ_n (P_X x))) : LpHalfSeq ℝ)
        (φ_m.symm (f_relu (φ_n (P_X x))) : LpHalfSeq ℝ) :=
    dist_triangle _ _ _
  linarith

end LpHalfSeqWitness

end Papers.arxiv_2609_07942

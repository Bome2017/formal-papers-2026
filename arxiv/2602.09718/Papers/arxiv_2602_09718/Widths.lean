module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.SobolevBounds
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Module.Quotient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Appendix E: Kolmogorov and Manifold `n`-Widths and Non-Vacuity Witnesses

This module formalizes Appendix E (`main.tex:1335-1368`) of Tang–Zhang–Sun (`arXiv:2602.09718`)
and provides unconditional intended-domain non-vacuity witnesses for the paper's headline
approximation theorems:

- **Kolmogorov `n`-width (`main.tex:1343-1351`)**: `kolmogorovWidth`, its exact identification with
  `ContinuousLinearMap.kolmogorovNumber` on operator images of the closed unit ball, equality with
  the `n`-th approximation number `approxNumber` into any inner product space
  (`kolmogorovNumber_eq_approxNumber_hilbert`), and two-sided asymptotic order `d_n ≍ n^{-s/d}` for
  the periodic Sobolev embedding (`kolmogorovWidth_periodicSobolev_asymp`).
- **Manifold `n`-width (`main.tex:1353-1365`)**:
  - `rawManifoldWidth` formalizes the encoder-free definition written in `main.tex:1353-1358`.
  - `rawManifoldWidth_eq_zero_of_separable` and `rawManifoldWidth_periodicSobolev_eq_zero` prove
    that without a continuous encoder `a : C(K, ℝ^n)`, `rawManifoldWidth K n = 0` for every
    separable subset `K` of a real normed space and every `n ≥ 1` (Discrepancy C in
    `README.md ## Formalization Notes`).
  - `manifoldWidth` formalizes the standard DeVore–Howard–Micchelli definition requiring both a
    continuous encoder `a : C(K, Fin n → ℝ)` and continuous decoder `M : C(Fin n → ℝ, X)`,
    together with the Hilbert comparison bounds `manifoldWidth_le_kolmogorovNumber_hilbert_real`,
    `manifoldWidth_le_kolmogorovNumber_hilbert`, and `manifoldWidth_periodicSobolev_le`.
- **Non-vacuity witnesses**: `witness_theorem1_saqnn_uap`, `witness_theorem2_sobolev_saqnn`,
  `witness_theorem2_sobolev_saqnn_torus`, and `witness_appendixC_chebyshev_uap` instantiate every
  headline theorem on concrete non-degenerate intended-domain functions (`d = 2`).
-/

public section

open scoped NNReal ENNReal ComplexInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2602_09718

/-! ### Kolmogorov `n`-Width and Equality with Approximation Numbers -/

/-- **Kolmogorov `n`-width (`main.tex:1343-1348`)**:
For a subset `K` of a normed `𝕜`-vector space `X`,
`d_n(K, X) := inf_{dim X_n ≤ n} sup_{f ∈ K} inf_{g ∈ X_n} ‖f - g‖_X`. -/
noncomputable def kolmogorovWidth {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (K : Set X) (n : ℕ) : ℝ≥0 :=
  ⨅ V : {V : Submodule 𝕜 X // Module.rank 𝕜 V ≤ n},
    sSup ((fun x ↦ Metric.infNndist x (V.1 : Set X)) '' K)

/-- For a bounded linear operator `T : E →L[𝕜] F` over a densely normed field, the Kolmogorov
`n`-width of the image of the closed unit ball equals `T.kolmogorovNumber n`. -/
theorem kolmogorovWidth_image_unitBall_eq_kolmogorovNumber {𝕜 : Type*} [DenselyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) :
    kolmogorovWidth (𝕜 := 𝕜) (T '' Metric.closedBall 0 1) n = T.kolmogorovNumber n := by
  rw [kolmogorovWidth, ContinuousLinearMap.kolmogorovNumber_eq_iInf_sSup_infNndist]
  refine iInf_congr fun V ↦ ?_
  rw [Set.image_image]

/-- **Kolmogorov `n`-width equals the `n`-th approximation number into an inner product space
(`main.tex:1350`)**: For any bounded linear operator `T : E →L[𝕜] H` into an inner product space
`H` over `𝕜` (`ℝ` or `ℂ`), `T.kolmogorovNumber n = approxNumber T n`. -/
theorem kolmogorovNumber_eq_approxNumber_hilbert {𝕜 : Type*} [RCLike 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (T : E →L[𝕜] H) (n : ℕ) :
    T.kolmogorovNumber n = approxNumber T n := by
  apply le_antisymm
  · rw [approxNumber_def]
    have : Nonempty {R : E →L[𝕜] H // R.rank ≤ n} := ⟨⟨0, by simp⟩⟩
    refine le_ciInf fun R ↦ ?_
    let V : Submodule 𝕜 H := LinearMap.range R.1.toLinearMap
    have hV : Module.rank 𝕜 V ≤ n := R.2
    refine (T.kolmogorovNumber_le hV).trans ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.norm_mkQL_apply]
    have hmem : R.1 x ∈ (V : Set H) := ⟨x, rfl⟩
    calc
      Metric.infDist (T x) (V : Set H) ≤ dist (T x) (R.1 x) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖(T - R.1) x‖ := by rw [dist_eq_norm, sub_apply]
      _ ≤ ‖T - R.1‖ * ‖x‖ := (T - R.1).le_opNorm x
  · rw [ContinuousLinearMap.kolmogorovNumber_def]
    have : Nonempty {V : Submodule 𝕜 H // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
    refine le_ciInf fun V ↦ ?_
    have hlt : Module.rank 𝕜 V.1 < Cardinal.aleph0 :=
      V.2.trans_lt (Cardinal.natCast_lt_aleph0 (n := n))
    have : FiniteDimensional 𝕜 V.1 := (Module.rank_lt_aleph0_iff (R := 𝕜) (M := V.1)).mp hlt
    have : CompleteSpace V.1 := (V.1.isComplete_of_finiteDimensional).completeSpace_coe
    have : V.1.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V.1
    let R : E →L[𝕜] H := V.1.starProjection.comp T
    have hR_rank : R.rank ≤ n := by
      have hrange : LinearMap.range R.toLinearMap ≤ V.1 := by
        rintro y ⟨x, rfl⟩
        exact V.1.starProjection_apply_mem (T x)
      exact (Submodule.rank_mono hrange).trans V.2
    have hle : approxNumber T n ≤ ‖T - R‖₊ := by
      rw [approxNumber_def]
      exact ciInf_le (f := fun S : {S : E →L[𝕜] H // S.rank ≤ n} ↦ ‖T - S.1‖₊)
        (OrderBot.bddBelow _) ⟨R, hR_rank⟩
    refine hle.trans ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hpt : ‖(T - R) x‖ = ‖(V.1.mkQL.comp T) x‖ := by
      rw [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Submodule.norm_mkQL_apply, ← dist_eq_norm,
        ← Metric.coe_infNndist, ← Submodule.nndist_starProjection_eq_infNndist V.1 (T x),
        coe_nndist]
    rw [hpt]
    exact (V.1.mkQL.comp T).le_opNorm x

/-- For the periodic Sobolev embedding, Kolmogorov `n`-width of the unit ball equals `a_n`. -/
theorem kolmogorovWidth_periodicSobolev_eq_approxNumber {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) :
    kolmogorovWidth (𝕜 := ℂ)
        (periodicSobolevEmbedding d hd hs '' Metric.closedBall 0 1) n =
      approxNumber (periodicSobolevEmbedding d hd hs) n := by
  rw [kolmogorovWidth_image_unitBall_eq_kolmogorovNumber,
    kolmogorovNumber_eq_approxNumber_hilbert]

/-- **Kolmogorov `n`-width asymptotic scaling (`main.tex:1361-1365`)**:
For every dimension `d ≥ 1` and smoothness `s > 0`, there exist explicit positive constants
`c₁, c₂ > 0` such that for all `n ≥ 1`,
`c₁ n^{-s/d} ≤ d_n(B(PeriodicSobolev d s), L²(𝕋^d)) ≤ c₂ n^{-s/d}`. -/
theorem kolmogorovWidth_periodicSobolev_asymp {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ (-(s / (d : ℝ))) ≤
            (kolmogorovWidth (𝕜 := ℂ)
              (periodicSobolevEmbedding d hd hs.le '' Metric.closedBall 0 1) n : ℝ) ∧
          (kolmogorovWidth (𝕜 := ℂ)
            (periodicSobolevEmbedding d hd hs.le '' Metric.closedBall 0 1) n : ℝ) ≤
            c₂ * (n : ℝ) ^ (-(s / (d : ℝ))) := by
  let c₁ : ℝ := (1 + (d : ℝ)) ^ (-(s / 2))
  let c₂ : ℝ := max (6 ^ s * (d : ℝ) ^ (-(s / 2))) (2 ^ s)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun n hn ↦ ?_⟩
  rw [kolmogorovWidth_periodicSobolev_eq_approxNumber hd hs.le n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  constructor
  · -- Lower bound via the nonnegative lattice cube `{0, …, ⌊n^{1/d}⌋}^d`
    let K : ℕ := Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))
    let R : ℕ := d * K ^ 2
    let Q : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (K : ℤ)
    have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := Nat.floor_le (by positivity)
    have hn_lt_K1 : (n : ℝ) ^ (1 / (d : ℝ)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hQ_card : Q.card = (K + 1) ^ d := by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htoNat : ((K : ℤ) + 1).toNat = K + 1 := by omega
      rw [htoNat]
    have hn_lt_Q : n < Q.card := by
      have hpow : ((n : ℝ) ^ (1 / (d : ℝ))) ^ d < ((K + 1 : ℕ) : ℝ) ^ d := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
        push_cast
        exact hn_lt_K1
      have hlhs : ((n : ℝ) ^ (1 / (d : ℝ))) ^ d = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      rw [hlhs, ← Nat.cast_pow, Nat.cast_lt] at hpow
      rw [hQ_card]
      exact hpow
    have hQ_sub : Q ⊆ (cubeFreqs d (R + 1)).filter fun j ↦ freqNormSq d j < R + 1 := by
      intro j hj
      rw [Fintype.mem_piFinset] at hj
      have hj_coord : ∀ l : Fin d, (j l).natAbs ≤ K := by
        intro l
        have hl := Finset.mem_Icc.mp (hj l)
        omega
      have hnorm : freqNormSq d j ≤ R := by
        rw [freqNormSq_eq]
        calc
          ∑ l : Fin d, (j l).natAbs ^ 2 ≤ ∑ _l : Fin d, K ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ Nat.pow_le_pow_left (hj_coord l) 2
          _ = d * K ^ 2 := by simp
      rw [Finset.mem_filter, mem_cubeFreqs_iff]
      refine ⟨fun l ↦ ?_, by omega⟩
      have hl := Finset.mem_Icc.mp (hj l)
      have hK_le_R : K ≤ R := by
        have h1 : K ≤ K ^ 2 := by nlinarith
        have h2 : K ^ 2 ≤ d * K ^ 2 := Nat.le_mul_of_pos_left _ hd
        exact h1.trans h2
      constructor <;> omega
    have hn_lt_cum : n < cumCard d (R + 1) := by
      rw [cumCard_eq_card_ball]
      exact lt_of_lt_of_le hn_lt_Q (Finset.card_le_card hQ_sub)
    have hlow := le_approxNumber_periodicSobolev_of_lt_cumCard hd hs.le hn_lt_cum
    refine le_trans ?_ hlow
    have hR_le : 1 + (R : ℝ) ≤ (1 + (d : ℝ)) * (n : ℝ) ^ (2 / (d : ℝ)) := by
      have hK_sq : (K : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / (d : ℝ)) := by
        calc
          (K : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / (d : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
          _ = (n : ℝ) ^ (2 / (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; push_cast; ring
      have hn_pow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (2 / (d : ℝ)) :=
        Real.one_le_rpow h1_le_n (by positivity)
      have hR_cast : (R : ℝ) = (d : ℝ) * (K : ℝ) ^ 2 := by
        dsimp only [R]; push_cast; ring
      rw [hR_cast]
      nlinarith
    have hrpow_le : ((1 + (d : ℝ)) * (n : ℝ) ^ (2 / (d : ℝ))) ^ (-s / 2) ≤
        (1 + (R : ℝ)) ^ (-s / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_le (by linarith)
    have hrpow_eq : ((1 + (d : ℝ)) * (n : ℝ) ^ (2 / (d : ℝ))) ^ (-s / 2) =
        c₁ * (n : ℝ) ^ (-(s / (d : ℝ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
      dsimp only [c₁]
      congr 1
      · congr 1; ring
      · congr 1; field_simp [hd_pos.ne']
    rw [← hrpow_eq]
    exact hrpow_le
  · -- Upper bound: branch split at `n ≥ 2 ^ d`
    by_cases hbig : 2 ^ d ≤ n
    · have hup := lem_error_periodic_branch2 hd hbig hs
      have hle_c₂ : 6 ^ s * (d : ℝ) ^ (-s / 2) ≤ c₂ := by
        have hneg : -s / 2 = -(s / 2) := by ring
        rw [hneg]
        exact le_max_left _ _
      have hexp : -s / (d : ℝ) = -(s / (d : ℝ)) := by ring
      rw [hexp] at hup
      exact hup.trans (mul_le_mul_of_nonneg_right hle_c₂ (by positivity))
    · push Not at hbig
      have ha_le_one : (approxNumber (periodicSobolevEmbedding d hd hs.le) n : ℝ) ≤ 1 := by
        rw [approxNumber_periodicSobolevEmbedding_eq hd hs.le n]
        exact inv_le_one_of_one_le₀ (one_le_sobolevWeight d hs.le _)
      have hn_le_2d : (n : ℝ) ≤ (2 : ℝ) ^ d := by
        have : n ≤ 2 ^ d := hbig.le
        exact_mod_cast this
      have hone_le_div : (1 : ℝ) ≤ (2 : ℝ) ^ d / (n : ℝ) :=
        (one_le_div hn_pos).mpr hn_le_2d
      have h1_le_pow : (1 : ℝ) ≤ ((2 : ℝ) ^ d / (n : ℝ)) ^ (s / (d : ℝ)) :=
        Real.one_le_rpow hone_le_div (by positivity)
      have hpow_eq : ((2 : ℝ) ^ d / (n : ℝ)) ^ (s / (d : ℝ)) =
          (2 : ℝ) ^ s * (n : ℝ) ^ (-(s / (d : ℝ))) := by
        rw [Real.div_rpow (by positivity) hn_pos.le, ← Real.rpow_natCast (2 : ℝ) d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ hd_pos.ne',
          div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      rw [hpow_eq] at h1_le_pow
      exact ha_le_one.trans (h1_le_pow.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-! ### Manifold `n`-Width: Discrepancy C Counterexample and DeVore–Howard–Micchelli Repair -/

/-- **Encoder-free Manifold `n`-width (`main.tex:1353-1358`)**:
`δ_n^raw(K, X) := inf_{R ∈ C(ℝ^n, X)} sup_{f ∈ K} inf_{a ∈ ℝ^n} ‖f - R(a)‖_X`.
Without a continuous parameter-selection map (encoder) `a : C(K, ℝ^n)`, this quantity collapses
to `0` for every separable subset `K` of a real normed space and every `n ≥ 1`; see
`rawManifoldWidth_eq_zero_of_separable`. -/
noncomputable def rawManifoldWidth {X : Type*} [SeminormedAddCommGroup X]
    (K : Set X) (n : ℕ) : ℝ≥0 :=
  ⨅ R : C(Fin n → ℝ, X),
    sSup ((fun x ↦ Metric.infNndist x (Set.range R)) '' K)

private noncomputable def plCurveTrunc {X : Type*} [AddCommGroup X] [Module ℝ X]
    (seq : ℕ → X) (N : ℕ) (t : ℝ) : X :=
  seq 0 + ∑ k ∈ Finset.range N, max (0 : ℝ) (min 1 (t - (k : ℝ))) • (seq (k + 1) - seq k)

private noncomputable def plCurve {X : Type*} [AddCommGroup X] [Module ℝ X]
    (seq : ℕ → X) (t : ℝ) : X :=
  plCurveTrunc seq (Nat.ceil (max t 0)) t

private lemma continuous_plCurveTrunc {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (seq : ℕ → X) (N : ℕ) : Continuous (plCurveTrunc seq N) := by
  unfold plCurveTrunc
  refine continuous_const.add (continuous_finsetSum _ fun k _ ↦ ?_)
  exact (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).smul
    continuous_const

private lemma plCurve_eq_plCurveTrunc_of_lt {X : Type*} [AddCommGroup X] [Module ℝ X]
    (seq : ℕ → X) {M : ℕ} {t : ℝ} (ht : t < (M : ℝ)) :
    plCurve seq t = plCurveTrunc seq M t := by
  unfold plCurve plCurveTrunc
  congr 1
  have hceil_le : Nat.ceil (max t 0) ≤ M :=
    Nat.ceil_le.mpr (max_le ht.le (Nat.cast_nonneg M))
  refine Finset.sum_subset (Finset.range_mono hceil_le) fun k _ hk ↦ ?_
  have hge : Nat.ceil (max t 0) ≤ k := by
    simp only [Finset.mem_range, not_lt] at hk
    exact hk
  have ht_le_k : t ≤ (k : ℝ) :=
    (le_max_left t 0).trans ((Nat.le_ceil (max t 0)).trans (Nat.cast_le.mpr hge))
  have hmin : min (1 : ℝ) (t - (k : ℝ)) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left hmin, zero_smul]

private lemma continuous_plCurve {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (seq : ℕ → X) : Continuous (plCurve seq) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let M : ℕ := Nat.floor (max t₀ 0) + 1
  have ht₀_lt : t₀ < (M : ℝ) := by
    have h1 : t₀ ≤ max t₀ 0 := le_max_left t₀ 0
    have h2 : max t₀ 0 < (Nat.floor (max t₀ 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM : (M : ℝ) = (Nat.floor (max t₀ 0) : ℝ) + 1 := by
      dsimp only [M]; push_cast; ring
    linarith
  have hev : plCurve seq =ᶠ[nhds t₀] plCurveTrunc seq M := by
    filter_upwards [isOpen_Iio.mem_nhds ht₀_lt] with t ht
    exact plCurve_eq_plCurveTrunc_of_lt seq ht
  exact (continuous_plCurveTrunc seq M).continuousAt.congr hev.symm

private lemma plCurve_natCast {X : Type*} [AddCommGroup X] [Module ℝ X]
    (seq : ℕ → X) (m : ℕ) : plCurve seq (m : ℝ) = seq m := by
  have hceil : Nat.ceil (max (m : ℝ) 0) = m := by
    rw [max_eq_left (Nat.cast_nonneg m), Nat.ceil_natCast]
  unfold plCurve plCurveTrunc
  rw [hceil]
  have hsum : ∀ k ∈ Finset.range m,
      max (0 : ℝ) (min 1 ((m : ℝ) - (k : ℝ))) • (seq (k + 1) - seq k) =
        seq (k + 1) - seq k := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have h1 : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_lt
      linarith
    rw [min_eq_left h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), one_smul]
  rw [Finset.sum_congr rfl hsum]
  clear hceil hsum
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, add_sub_cancel]

/-- **Counterexample C (`main.tex:1353-1358`)**:
Without a continuous encoder `a : C(K, Fin n → ℝ)`, the literal Manifold `n`-width
`rawManifoldWidth K n` vanishes identically for every separable subset `K` of a real normed space
`X` and every `n ≥ 1`, via a continuous piecewise-linear curve passing through a countable dense
subset of `K`. -/
theorem rawManifoldWidth_eq_zero_of_separable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (hsep : TopologicalSpace.IsSeparable K) {n : ℕ} (hn : 1 ≤ n) :
    rawManifoldWidth K n = 0 := by
  by_cases hK : K.Nonempty
  · rcases hsep.exists_countable_dense_subset with ⟨t, ht_sub, ht_count, hK_clos⟩
    have ht_nonempty : t.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, closure_empty] at hK_clos
      rcases hK with ⟨x, hx⟩
      exact hK_clos hx
    rcases ht_count.exists_eq_range ht_nonempty with ⟨seq, rfl⟩
    let R : C(Fin n → ℝ, X) :=
      ⟨fun a ↦ plCurve seq (a ⟨0, by omega⟩),
        (continuous_plCurve seq).comp (continuous_apply (⟨0, by omega⟩ : Fin n))⟩
    have hle : rawManifoldWidth K n ≤
        sSup ((fun x ↦ Metric.infNndist x (Set.range R)) '' K) :=
      ciInf_le (OrderBot.bddBelow _) R
    have hzero : sSup ((fun x ↦ Metric.infNndist x (Set.range R)) '' K) ≤ 0 := by
      refine csSup_le (hK.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_clos : x ∈ closure (Set.range R) := by
        refine closure_mono ?_ (hK_clos hx)
        rintro _ ⟨m, rfl⟩
        exact ⟨fun _ ↦ (m : ℝ), plCurve_natCast seq m⟩
      have hdist : Metric.infDist x (Set.range R) = 0 :=
        Metric.infDist_zero_of_mem_closure hx_clos
      rw [← NNReal.coe_le_coe, Metric.coe_infNndist, hdist, NNReal.coe_zero]
    exact le_antisymm (hle.trans hzero) bot_le
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    subst hK
    have hle : rawManifoldWidth (∅ : Set X) n ≤
        sSup ((fun x : X ↦ Metric.infNndist x (Set.range (ContinuousMap.const (Fin n → ℝ) (0 : X))))
          '' ∅) :=
      ciInf_le (OrderBot.bddBelow _) (ContinuousMap.const (Fin n → ℝ) (0 : X))
    rw [Set.image_empty, csSup_empty] at hle
    exact le_antisymm hle bot_le

/-- Specialization of Counterexample C to the periodic Sobolev unit ball in `L²(𝕋^d)`: for every
`d ≥ 1`, `s ≥ 0`, and `n ≥ 1`, the encoder-free `rawManifoldWidth` collapses to `0`, contradicting
the claimed `δ_n ≍ n^{-s/d}` scaling of `main.tex:1361-1365`. -/
theorem rawManifoldWidth_periodicSobolev_eq_zero {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    {n : ℕ} (hn : 1 ≤ n) :
    rawManifoldWidth (periodicSobolevEmbedding d hd hs '' Metric.closedBall 0 1) n = 0 := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (torusHaar d)) :=
    (HilbertBasis.separableSpace_iff_countable (UnitAddTorus.mFourierBasis (d := Fin d))).mpr
      inferInstance
  exact rawManifoldWidth_eq_zero_of_separable _
    (TopologicalSpace.IsSeparable.of_separableSpace _) hn

/-- **Repaired DeVore–Howard–Micchelli Manifold `n`-width (`\cite{devore1989}`)**:
Requires both a continuous encoder `a : C(K, Fin n → ℝ)` and a continuous decoder
`M : C(Fin n → ℝ, X)`:
`δ_n(K, X) := inf_{a, M} sup_{f ∈ K} ‖f - M(a(f))‖_X`. -/
noncomputable def manifoldWidth {X : Type*} [SeminormedAddCommGroup X]
    (K : Set X) (n : ℕ) : ℝ≥0 :=
  ⨅ p : C(K, Fin n → ℝ) × C(Fin n → ℝ, X),
    sSup (Set.range fun x : K ↦ nndist (x : X) (p.2 (p.1 x)))

/-- In a real inner product space `H`, the DeVore–Howard–Micchelli manifold `n`-width of the image
of the closed unit ball under `T : E →L[ℝ] H` is bounded above by the Kolmogorov `n`-width
`T.kolmogorovNumber n`. -/
theorem manifoldWidth_le_kolmogorovNumber_hilbert_real
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : E →L[ℝ] H) (n : ℕ) :
    manifoldWidth (T '' Metric.closedBall 0 1) n ≤ T.kolmogorovNumber n := by
  rw [ContinuousLinearMap.le_kolmogorovNumber_iff]
  intro V hV
  have hlt : Module.rank ℝ V < Cardinal.aleph0 :=
    hV.trans_lt (Cardinal.natCast_lt_aleph0 (n := n))
  have : FiniteDimensional ℝ V := (Module.rank_lt_aleph0_iff (R := ℝ) (M := V)).mp hlt
  have : CompleteSpace V := (V.isComplete_of_finiteDimensional).completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let k : ℕ := Module.finrank ℝ V
  have hk : k ≤ n := Module.finrank_le_of_rank_le hV
  let b : Module.Basis (Fin k) ℝ V := Module.finBasis ℝ V
  let K : Set H := T '' Metric.closedBall 0 1
  have hrepr_cont : Continuous (b.equivFun : V → Fin k → ℝ) :=
    b.equivFun.toLinearMap.continuous_of_finiteDimensional
  let a : C(K, Fin n → ℝ) :=
    ⟨fun x i ↦ if hi : i.1 < k then b.equivFun (V.orthogonalProjectionOnto x.1) ⟨i.1, hi⟩ else 0, by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte]
        exact (continuous_apply ⟨i.1, hi⟩).comp
          (hrepr_cont.comp (V.orthogonalProjectionOnto.continuous.comp continuous_subtype_val))
      · simp only [hi, ↓reduceDIte]
        exact continuous_const⟩
  let M : C(Fin n → ℝ, H) :=
    ⟨fun c ↦ ∑ i : Fin k, c ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • (b i : H), by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact (continuous_apply (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n)).smul continuous_const⟩
  have hMa : ∀ x : K, M (a x) = V.starProjection x.1 := by
    intro x
    have hsum : ∑ i : Fin k, b.equivFun (V.orthogonalProjectionOnto x.1) i • (b i : H) =
        (V.orthogonalProjectionOnto x.1 : H) := by
      have hb := b.sum_equivFun (V.orthogonalProjectionOnto x.1)
      conv_rhs => rw [← hb]
      rw [Submodule.coe_sum]
      rfl
    rw [Submodule.starProjection_apply, ← hsum]
    change (∑ i : Fin k, a x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • (b i : H)) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a, i.2]
  have hle : manifoldWidth K n ≤
      sSup (Set.range fun x : K ↦ nndist (x : H) (M (a x))) :=
    ciInf_le (OrderBot.bddBelow _) (a, M)
  refine hle.trans ?_
  by_cases hne : (Set.range fun x : K ↦ nndist (x : H) (M (a x))).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    rcases x.2 with ⟨e, he, hTe⟩
    rw [hMa x, ← hTe, Submodule.nndist_starProjection_eq_infNndist,
      ← NNReal.coe_le_coe, Metric.coe_infNndist, ← Submodule.norm_mkQL_apply, coe_nnNorm]
    have he1 : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using he
    calc
      ‖(V.mkQL.comp T) e‖ ≤ ‖V.mkQL.comp T‖ * ‖e‖ := (V.mkQL.comp T).le_opNorm e
      _ ≤ ‖V.mkQL.comp T‖ * 1 := mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
      _ = ‖V.mkQL.comp T‖ := mul_one _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- In a complex inner product space `H`, the real-parameter DeVore–Howard–Micchelli manifold
`(2 * n)`-width of the image of the closed unit ball under `T : E →L[ℂ] H` is bounded above by the
complex Kolmogorov `n`-width `T.kolmogorovNumber n` (encoding each complex basis coordinate by its
real and imaginary parts). -/
theorem manifoldWidth_le_kolmogorovNumber_hilbert
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : E →L[ℂ] H) (n : ℕ) :
    manifoldWidth (T '' Metric.closedBall 0 1) (2 * n) ≤ T.kolmogorovNumber n := by
  rw [ContinuousLinearMap.le_kolmogorovNumber_iff]
  intro V hV
  have hlt : Module.rank ℂ V < Cardinal.aleph0 :=
    hV.trans_lt (Cardinal.natCast_lt_aleph0 (n := n))
  have : FiniteDimensional ℂ V := (Module.rank_lt_aleph0_iff (R := ℂ) (M := V)).mp hlt
  have : CompleteSpace V := (V.isComplete_of_finiteDimensional).completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let k : ℕ := Module.finrank ℂ V
  have hk : k ≤ n := Module.finrank_le_of_rank_le hV
  let b : Module.Basis (Fin k) ℂ V := Module.finBasis ℂ V
  let K : Set H := T '' Metric.closedBall 0 1
  have hrepr_cont : Continuous (b.equivFun : V → Fin k → ℂ) :=
    b.equivFun.toLinearMap.continuous_of_finiteDimensional
  let a : C(K, Fin (2 * n) → ℝ) :=
    ⟨fun x i ↦
      if hi : i.1 / 2 < k then
        if i.1 % 2 = 0 then (b.equivFun (V.orthogonalProjectionOnto x.1) ⟨i.1 / 2, hi⟩).re
        else (b.equivFun (V.orthogonalProjectionOnto x.1) ⟨i.1 / 2, hi⟩).im
      else 0, by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i.1 / 2 < k
      · simp only [hi, ↓reduceDIte]
        by_cases hpar : i.1 % 2 = 0
        · simp only [hpar, ↓reduceIte]
          exact Complex.continuous_re.comp ((continuous_apply ⟨i.1 / 2, hi⟩).comp
            (hrepr_cont.comp (V.orthogonalProjectionOnto.continuous.comp continuous_subtype_val)))
        · simp only [hpar, ↓reduceIte]
          exact Complex.continuous_im.comp ((continuous_apply ⟨i.1 / 2, hi⟩).comp
            (hrepr_cont.comp (V.orthogonalProjectionOnto.continuous.comp continuous_subtype_val)))
      · simp only [hi, ↓reduceDIte]
        exact continuous_const⟩
  let M : C(Fin (2 * n) → ℝ, H) :=
    ⟨fun c ↦ ∑ i : Fin k,
        ((c ⟨2 * i.1, by omega⟩ : ℂ) + Complex.I * (c ⟨2 * i.1 + 1, by omega⟩ : ℂ)) • (b i : H),
      by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      have h1 : Continuous fun c : Fin (2 * n) → ℝ ↦ (c ⟨2 * i.1, by omega⟩ : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_apply (⟨2 * i.1, by omega⟩ : Fin (2 * n)))
      have h2 : Continuous fun c : Fin (2 * n) → ℝ ↦
          Complex.I * (c ⟨2 * i.1 + 1, by omega⟩ : ℂ) :=
        continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_apply (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n))))
      exact (h1.add h2).smul continuous_const⟩
  have hMa : ∀ x : K, M (a x) = V.starProjection x.1 := by
    intro x
    have hsum : ∑ i : Fin k, b.equivFun (V.orthogonalProjectionOnto x.1) i • (b i : H) =
        (V.orthogonalProjectionOnto x.1 : H) := by
      have hb := b.sum_equivFun (V.orthogonalProjectionOnto x.1)
      conv_rhs => rw [← hb]
      rw [Submodule.coe_sum]
      rfl
    rw [Submodule.starProjection_apply, ← hsum]
    change (∑ i : Fin k,
      ((a x ⟨2 * i.1, by omega⟩ : ℂ) + Complex.I * (a x ⟨2 * i.1 + 1, by omega⟩ : ℂ)) •
        (b i : H)) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : a x ⟨2 * i.1, by omega⟩ = (b.equivFun (V.orthogonalProjectionOnto x.1) i).re := by
      have hdiv : 2 * i.1 / 2 = i.1 := by omega
      have hmod : 2 * i.1 % 2 = 0 := by omega
      have hi : 2 * i.1 / 2 < k := by omega
      simp only [a, ContinuousMap.coe_mk, hi, ↓reduceDIte, hmod, ↓reduceIte]
      exact congrArg (fun j : Fin k ↦ (b.equivFun (V.orthogonalProjectionOnto x.1) j).re)
        (Fin.ext hdiv)
    have him : a x ⟨2 * i.1 + 1, by omega⟩ =
        (b.equivFun (V.orthogonalProjectionOnto x.1) i).im := by
      have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
      have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hi : (2 * i.1 + 1) / 2 < k := by omega
      simp only [a, ContinuousMap.coe_mk, hi, ↓reduceDIte, hmod, ↓reduceIte]
      exact congrArg (fun j : Fin k ↦ (b.equivFun (V.orthogonalProjectionOnto x.1) j).im)
        (Fin.ext hdiv)
    rw [hre, him, mul_comm Complex.I, Complex.re_add_im]
  have hle : manifoldWidth K (2 * n) ≤
      sSup (Set.range fun x : K ↦ nndist (x : H) (M (a x))) :=
    ciInf_le (OrderBot.bddBelow _) (a, M)
  refine hle.trans ?_
  by_cases hne : (Set.range fun x : K ↦ nndist (x : H) (M (a x))).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    rcases x.2 with ⟨e, he, hTe⟩
    rw [hMa x, ← hTe, Submodule.nndist_starProjection_eq_infNndist,
      ← NNReal.coe_le_coe, Metric.coe_infNndist, ← Submodule.norm_mkQL_apply, coe_nnNorm]
    have he1 : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using he
    calc
      ‖(V.mkQL.comp T) e‖ ≤ ‖V.mkQL.comp T‖ * ‖e‖ := (V.mkQL.comp T).le_opNorm e
      _ ≤ ‖V.mkQL.comp T‖ * 1 := mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
      _ = ‖V.mkQL.comp T‖ := mul_one _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- Upper bound for the repaired DeVore–Howard–Micchelli manifold `(2 * n)`-width of the periodic
Sobolev unit ball: `δ_{2n}(B(PeriodicSobolev d s), L²(𝕋^d)) ≤ c₂ n^{-s/d}`. -/
theorem manifoldWidth_periodicSobolev_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        (manifoldWidth (periodicSobolevEmbedding d hd hs.le '' Metric.closedBall 0 1) (2 * n) : ℝ) ≤
          c₂ * (n : ℝ) ^ (-(s / (d : ℝ))) := by
  rcases kolmogorovWidth_periodicSobolev_asymp hd hs with ⟨_, c₂, _, hc₂, hasymp⟩
  refine ⟨c₂, hc₂, fun n hn ↦ ?_⟩
  have hle := manifoldWidth_le_kolmogorovNumber_hilbert (periodicSobolevEmbedding d hd hs.le) n
  have h1 : (manifoldWidth (periodicSobolevEmbedding d hd hs.le '' Metric.closedBall 0 1)
      (2 * n) : ℝ) ≤
      (kolmogorovWidth (𝕜 := ℂ)
        (periodicSobolevEmbedding d hd hs.le '' Metric.closedBall 0 1) n : ℝ) := by
    rw [kolmogorovWidth_image_unitBall_eq_kolmogorovNumber]
    exact_mod_cast hle
  exact h1.trans (hasymp n hn).2

/-! ### Unconditional Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness for **Theorem 1** (`theorem1_saqnn_uap`) on the non-degenerate 2D
intended-domain function `f(x) = (1 + cos(x₀)) / 2` over `[-\pi, \pi]^2` at accuracy `ε = 1/10`. -/
theorem witness_theorem1_saqnn_uap :
    ∃ (k : ℕ) (m : ℕ) (hn : (2 * k + 1) ^ 2 < 2 ^ m)
      (freqs : Fin ((2 * k + 1) ^ 2) → Fin 2 → ℤ)
      (θ : StatePrepParams m) (φ : Fin ((2 * k + 1) ^ 2) → ℝ) (a : ℝ),
      1 ≤ k ∧
      m = Nat.clog 2 ((2 * k + 1) ^ 2) ∧
      0 < a ∧
      eLpNorm (fun x : Fin 2 → ℝ ↦
        saqnnOutput a (saqnnUnitary (by omega : 1 ≤ 2) hn θ
          (fun r ↦ fourierTargetUnitary (freqs r) x) φ) - (1 + Real.cos (x 0)) / 2)
        2 (volume.restrict (cubePi 2)) ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 + Real.cos (x 0)) / 2
  have hf_cont : Continuous f :=
    (continuous_const.add (Real.continuous_cos.comp (continuous_apply 0))).div_const 2
  have hvol_fin : volume (cubePi 2) < ⊤ := by
    rw [volume_cubePi]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (cubePi 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
  have hf_lp : MemLp f 2 (volume.restrict (cubePi 2)) := by
    refine MemLp.of_bound hf_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hcos := Real.neg_one_le_cos (x 0)
    have hcos' := Real.cos_le_one (x 0)
    dsimp only [f]
    constructor <;> linarith
  have hf_range : ∀ x ∈ cubePi 2, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x _
    dsimp only [f]
    have hcos := Real.neg_one_le_cos (x 0)
    have hcos' := Real.cos_le_one (x 0)
    exact ⟨by linarith, by linarith⟩
  exact theorem1_saqnn_uap (by omega : 1 ≤ 2) f hf_lp hf_range (by norm_num)

private lemma periodicSobolev_witness_data :
    ∃ (u : PeriodicSobolev 2 2),
      (2 * Real.pi) ^ ((2 : ℝ) / 2) * ‖u‖ ≤ 1 ∧
      ‖u‖ ≤ 1 ∧
      AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦ (1 + Real.cos (x 0)) / 20)
        (volume.restrict (cubePi 2)) ∧
      (∀ x ∈ cubePi 2, (1 + Real.cos (x 0)) / 20 ∈ Set.Icc (0 : ℝ) 1) ∧
      ((periodicSobolevEmbedding 2 (by omega) (by norm_num) u : UnitAddTorus (Fin 2) → ℂ)
        =ᵐ[torusHaar 2]
        fun t ↦ (((1 + Real.cos (torusToCubePi 2 t 0)) / 20 : ℝ) : ℂ)) := by
  let e0 : Fin 2 → ℤ := Pi.single 0 (1 : ℤ)
  let ne0 : Fin 2 → ℤ := Pi.single 0 (-1 : ℤ)
  let v : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
    lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 (0 : Fin 2 → ℤ) (1 / 20 : ℂ) +
      lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 e0 (1 / 20 : ℂ) +
      lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 ne0 (1 / 20 : ℂ)
  let u : PeriodicSobolev 2 2 := ⟨v⟩
  have hv_norm : ‖u‖ ≤ 3 / 20 := by
    have hu_eq : ‖u‖ = ‖v‖ := (WeightedTorusSobolev.norm_toℓ2 u).symm
    rw [hu_eq]
    have h1 : ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 (0 : Fin 2 → ℤ) (1 / 20 : ℂ)‖ = 1 / 20 := by
      rw [lp.norm_single (by norm_num)]; norm_num
    have h2 : ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 e0 (1 / 20 : ℂ)‖ = 1 / 20 := by
      rw [lp.norm_single (by norm_num)]; norm_num
    have h3 : ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 ne0 (1 / 20 : ℂ)‖ = 1 / 20 := by
      rw [lp.norm_single (by norm_num)]; norm_num
    calc
      ‖v‖ ≤ ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 (0 : Fin 2 → ℤ) (1 / 20 : ℂ) +
            lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 e0 (1 / 20 : ℂ)‖ +
          ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 ne0 (1 / 20 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 (0 : Fin 2 → ℤ) (1 / 20 : ℂ)‖ +
            ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 e0 (1 / 20 : ℂ)‖ +
          ‖lp.single (E := fun _ : Fin 2 → ℤ ↦ ℂ) 2 ne0 (1 / 20 : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = 3 / 20 := by rw [h1, h2, h3]; norm_num
  have hu_unnorm : (2 * Real.pi) ^ ((2 : ℝ) / 2) * ‖u‖ ≤ 1 := by
    have hpow : (2 * Real.pi) ^ ((2 : ℝ) / 2) = 2 * Real.pi := by
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    rw [hpow]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [norm_nonneg u, Real.pi_pos]
  have hu_norm1 : ‖u‖ ≤ 1 := hv_norm.trans (by norm_num)
  have hf_cont : Continuous fun x : Fin 2 → ℝ ↦ (1 + Real.cos (x 0)) / 20 :=
    (continuous_const.add (Real.continuous_cos.comp (continuous_apply 0))).div_const 20
  have hf_range : ∀ x ∈ cubePi 2, (1 + Real.cos (x 0)) / 20 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x _
    have hcos := Real.neg_one_le_cos (x 0)
    have hcos' := Real.cos_le_one (x 0)
    exact ⟨by linarith, by linarith⟩
  let gLp : Lp ℂ 2 (torusHaar 2) :=
    (1 / 20 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 +
      (1 / 40 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 e0 +
      (1 / 40 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 ne0
  have hw0 : sobolevWeight 2 2 (0 : Fin 2 → ℤ) = 1 := by
    rw [sobolevWeight_eq, freqNormSq_zero]; norm_num
  have hwe0 : sobolevWeight 2 2 e0 = 2 := by
    rw [sobolevWeight_eq, freqNormSq_eq]
    have hfn : ∑ l : Fin 2, (e0 l).natAbs ^ 2 = 1 := by
      rw [Fin.sum_univ_two]; simp [e0]
    rw [hfn]; norm_num
  have hwne0 : sobolevWeight 2 2 ne0 = 2 := by
    rw [sobolevWeight_eq, freqNormSq_eq]
    have hfn : ∑ l : Fin 2, (ne0 l).natAbs ^ 2 = 1 := by
      rw [Fin.sum_univ_two]; simp [ne0]
    rw [hfn]; norm_num
  have h0_ne_e0 : (0 : Fin 2 → ℤ) ≠ e0 := by
    intro h; have := congrFun h 0; simp [e0] at this
  have h0_ne_ne0 : (0 : Fin 2 → ℤ) ≠ ne0 := by
    intro h; have := congrFun h 0; simp [ne0] at this
  have he0_ne_ne0 : e0 ≠ ne0 := by
    intro h; have := congrFun h 0; simp [e0, ne0] at this
  have hemb_eq : periodicSobolevEmbedding 2 (by omega) (by norm_num) u = gLp := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 2)).repr.injective
    ext j
    rw [UnitAddTorus.mFourierBasis_repr, mFourierCoeff_periodicSobolevEmbedding,
      WeightedTorusSobolev.coeff_eq]
    have hu_v : u.toℓ2 j = v j := rfl
    rw [hu_v]
    have hvj : v j =
        (if j = 0 then (1 / 20 : ℂ) else 0) +
          (if j = e0 then (1 / 20 : ℂ) else 0) +
          (if j = ne0 then (1 / 20 : ℂ) else 0) := by
      dsimp only [v]
      simp [lp.single_apply, Pi.single_apply]
    have hbasis_self : ∀ k : Fin 2 → ℤ,
        (UnitAddTorus.mFourierBasis (d := Fin 2)).repr
          (UnitAddTorus.mFourierLp (d := Fin 2) 2 k) j = if k = j then 1 else 0 := by
      intro k
      have hk : UnitAddTorus.mFourierLp (d := Fin 2) 2 k =
          UnitAddTorus.mFourierBasis (d := Fin 2) k := by
        rw [UnitAddTorus.coe_mFourierBasis]
      rw [hk, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    have hgj : (UnitAddTorus.mFourierBasis (d := Fin 2)).repr gLp j =
        (if j = 0 then (1 / 20 : ℂ) else 0) +
          (if j = e0 then (1 / 40 : ℂ) else 0) +
          (if j = ne0 then (1 / 40 : ℂ) else 0) := by
      dsimp only [gLp]
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hbasis_self]
      by_cases hj0 : j = 0 <;> by_cases hje0 : j = e0 <;> by_cases hjne0 : j = ne0 <;>
        simp [hj0, hje0, hjne0, eq_comm]
    rw [hvj, hgj]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, h0_ne_e0, h0_ne_ne0, add_zero, hw0, inv_one, one_smul]
    · by_cases hje0 : j = e0
      · subst hje0
        simp only [h0_ne_e0.symm, ↓reduceIte, he0_ne_ne0, zero_add, add_zero, hwe0,
          Complex.real_smul]
        norm_num
      · by_cases hjne0 : j = ne0
        · subst hjne0
          simp only [h0_ne_ne0.symm, he0_ne_ne0.symm, ↓reduceIte, zero_add, hwne0,
            Complex.real_smul]
          norm_num
        · simp [hj0, hje0, hjne0]
  have hf_eq : (periodicSobolevEmbedding 2 (by omega) (by norm_num) u :
        UnitAddTorus (Fin 2) → ℂ) =ᵐ[torusHaar 2]
      fun t ↦ (((1 + Real.cos (torusToCubePi 2 t 0)) / 20 : ℝ) : ℂ) := by
    rw [hemb_eq]
    filter_upwards [
      Lp.coeFn_add
        ((1 / 20 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 0 +
          (1 / 40 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 e0)
        ((1 / 40 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 ne0),
      Lp.coeFn_add
        ((1 / 20 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 0)
        ((1 / 40 : ℂ) • UnitAddTorus.mFourierLp (d := Fin 2) 2 e0),
      Lp.coeFn_smul (1 / 20 : ℂ) (UnitAddTorus.mFourierLp (d := Fin 2) 2 0),
      Lp.coeFn_smul (1 / 40 : ℂ) (UnitAddTorus.mFourierLp (d := Fin 2) 2 e0),
      Lp.coeFn_smul (1 / 40 : ℂ) (UnitAddTorus.mFourierLp (d := Fin 2) 2 ne0),
      UnitAddTorus.coeFn_mFourierLp (d := Fin 2) 2 0,
      UnitAddTorus.coeFn_mFourierLp (d := Fin 2) 2 e0,
      UnitAddTorus.coeFn_mFourierLp (d := Fin 2) 2 ne0] with
      t hadd1 hadd2 hs0 hse0 hsne0 hf0 hfe0 hfne0
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hs0, Pi.smul_apply, hse0, Pi.smul_apply,
      hsne0, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hf0, hfe0, hfne0,
      mFourier_eq_exp_torusToCubePi, mFourier_eq_exp_torusToCubePi, mFourier_eq_exp_torusToCubePi]
    have hsum0 : (∑ l : Fin 2, (((0 : Fin 2 → ℤ) l : ℝ) * torusToCubePi 2 t l)) = 0 := by
      simp
    have hsume0 : (∑ l : Fin 2, ((e0 l : ℝ) * torusToCubePi 2 t l)) = torusToCubePi 2 t 0 := by
      rw [Fin.sum_univ_two]; simp [e0]
    have hsumne0 : (∑ l : Fin 2, ((ne0 l : ℝ) * torusToCubePi 2 t l)) = -torusToCubePi 2 t 0 := by
      rw [Fin.sum_univ_two]; simp [ne0]
    rw [hsum0, hsume0, hsumne0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cos,
      Complex.ofReal_ofNat]
    rw [Complex.cos]
    have h1 : (torusToCubePi 2 t 0 : ℂ) * Complex.I = Complex.I * (torusToCubePi 2 t 0 : ℂ) :=
      mul_comm _ _
    have h2 : -(torusToCubePi 2 t 0 : ℂ) * Complex.I =
        Complex.I * -(torusToCubePi 2 t 0 : ℂ) := by ring
    rw [h1, h2]
    ring
  exact ⟨u, hu_unnorm, hu_norm1, hf_cont.aestronglyMeasurable, hf_range, hf_eq⟩

/-- Non-vacuity witness for **Theorem 2** (`theorem2_sobolev_saqnn`) on the non-degenerate 2D
periodic Sobolev function `f(x) = (1 + cos(x₀)) / 20 ∈ PeriodicSobolev 2 2` with unnormalized
Sobolev norm `(2π) ‖u‖ ≤ 1` and accuracy `ε = 1/10`. -/
theorem witness_theorem2_sobolev_saqnn :
    ∃ (n m : ℕ) (hm : 1 ≤ m)
      (freqs : Fin n → Fin 2 → ℤ) (θ : StatePrepParams m) (φ : Fin n → ℝ) (a : ℝ),
      1 ≤ n ∧
      n < 2 ^ m ∧
      (n : ℝ) ≤ ((2 : ℝ) + 1 / (1 / 10 : ℝ)) ^ (16 * (1 / (1 / 10 : ℝ)) ^ (2 / (2 : ℝ))) ∧
      m = Nat.clog 2 (n + 1) ∧
      2 ^ m ≤ 2 * n ∧
      0 < a ∧
      (∀ x, (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet) ∧
      (∀ x, (LayeredCircuit.ofSequential (saqnnCompiledCircuit m hm θ freqs φ x)).depth ≤
        n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1) ∧
      (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) + n ≤ 3 * n ∧
      eLpNorm (fun x : Fin 2 → ℝ ↦
          saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix -
            (1 + Real.cos (x 0)) / 20) 2
        (volume.restrict (cubePi 2)) ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
  rcases periodicSobolev_witness_data with ⟨u, hu_unnorm, _, hf_meas, hf_range, hf_eq⟩
  exact theorem2_sobolev_saqnn (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 10) u hu_unnorm _ hf_meas hf_range hf_eq

/-- Non-vacuity witness for **Theorem 2** (`theorem2_sobolev_saqnn_torus`) on the normalized torus
`L²(𝕋^2)` with `f(x) = (1 + cos(x₀)) / 20`, `‖u‖ ≤ 1`, and `ε = 1/10`. -/
theorem witness_theorem2_sobolev_saqnn_torus :
    ∃ (n m : ℕ) (hm : 1 ≤ m)
      (freqs : Fin n → Fin 2 → ℤ) (θ : StatePrepParams m) (φ : Fin n → ℝ) (a : ℝ),
      1 ≤ n ∧
      n < 2 ^ m ∧
      (n : ℝ) ≤ ((2 : ℝ) + 1 / (1 / 10 : ℝ)) ^ (16 * (1 / (1 / 10 : ℝ)) ^ (2 / (2 : ℝ))) ∧
      m = Nat.clog 2 (n + 1) ∧
      2 ^ m ≤ 2 * n ∧
      0 < a ∧
      (∀ x, (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet) ∧
      (∀ x, (LayeredCircuit.ofSequential (saqnnCompiledCircuit m hm θ freqs φ x)).depth ≤
        n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1) ∧
      (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) + n ≤ 3 * n ∧
      eLpNorm (fun t : UnitAddTorus (Fin 2) ↦
          saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ (torusToCubePi 2 t)).matrix -
            (1 + Real.cos (torusToCubePi 2 t 0)) / 20) 2 (torusHaar 2) ≤
        ENNReal.ofReal (1 / 10 : ℝ) := by
  rcases periodicSobolev_witness_data with ⟨u, _, hu_norm1, hf_meas, hf_range, hf_eq⟩
  exact theorem2_sobolev_saqnn_torus (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 10) u hu_norm1 _ hf_meas hf_range hf_eq

/-- Non-vacuity witness for **Appendix C** (`appendixC_chebyshev_saqnn_uap`) on the rescaled 2D
benchmark polynomial `f(x) = (x₀ - x₁ + 1)^2 / 9` (`main.tex:845`) over `[-1, 1]^2` at accuracy
`ε = 1/10`. -/
theorem witness_appendixC_chebyshev_uap :
    ∃ (k : ℕ) (m : ℕ) (hn : (k + 1) ^ 2 < 2 ^ m)
      (degs : Fin ((k + 1) ^ 2) → Fin 2 → ℕ)
      (θ : StatePrepParams m) (φ : Fin ((k + 1) ^ 2) → ℝ) (a : ℝ),
      1 ≤ k ∧
      0 < a ∧
      (∀ r, φ r = 0 ∨ φ r = Real.pi) ∧
      eLpNorm (fun x : Fin 2 → ℝ ↦
        saqnnOutput a (saqnnUnitary (by omega : 1 ≤ 2) hn θ
          (fun r ↦ chebyshevTargetUnitary (degs r) x) φ) - (x 0 - x 1 + 1) ^ 2 / 9)
        2 (volume.restrict (cubeUnit 2)) ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - x 1 + 1) ^ 2 / 9
  have hf_cont : Continuous f :=
    ((((continuous_apply 0).sub (continuous_apply 1)).add continuous_const).pow 2).div_const 9
  have hvol_fin : volume (cubeUnit 2) < ⊤ := by
    rw [volume_cubeUnit]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (cubeUnit 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
  have hf_range : ∀ x ∈ cubeUnit 2, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hx' := mem_cubeUnit_iff.mp hx
    have hx0 := hx' 0
    have hx1 := hx' 1
    dsimp only [f]
    constructor
    · positivity
    · have hlo : -1 ≤ x 0 := hx0.1
      have hhi : x 0 ≤ 1 := hx0.2
      have hlo1 : -1 ≤ x 1 := hx1.1
      have hhi1 : x 1 ≤ 1 := hx1.2
      have habs : (x 0 - x 1 + 1) ^ 2 ≤ 9 := by nlinarith
      linarith
  have hf_lp : MemLp f 2 (volume.restrict (cubeUnit 2)) := by
    refine MemLp.of_bound hf_cont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_cubeUnit 2)] with x hx
    have hmem := hf_range x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  exact appendixC_chebyshev_saqnn_uap (by omega : 1 ≤ 2) f hf_lp hf_range (by norm_num)

end Papers.arxiv_2602_09718

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs
public import Papers.arxiv_2604_25668.ModelLaw
public import Papers.arxiv_2604_25668.KernelAnalysis
public import Papers.arxiv_2604_25668.HolderBounds
public import Papers.arxiv_2604_25668.LowerBoundHypotheses
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Minimax Lower Bound for Constant-Volatility Testing

Formalizes the Brutsche–Rohde truncated likelihood-ratio `L¹` concentration bound
(Proposition 8.1), the log-moment and Taylor bounds on the `(1 + γ)`-moment of `likRatio`,
and the sharp minimax lower bound (Theorem 3.1) for both `0 < β ≤ 1` (optimal constant
`optConst β L`) and `1 < β` (rate optimality), building on `LowerBoundHypotheses`.

## Main declarations

* `Papers.«arxiv-2604.25668».brutsche_rohde_prop8_1`: `L¹` concentration for averages of
  independent nonnegative unit-mean random variables via truncation and variance control.
* `Papers.«arxiv-2604.25668».thm_lower_bound_uniform`, `thm_lower_bound`,
  `thm_lower_bound_limsup`, `thm_lower_bound_holderClassOn`, `exists_lowerBound_alternative`:
  minimax lower bound (Theorem 3.1) for `0 < β ≤ 1` and `1 < β`, and non-vacuity witnesses.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Theorem 3.1 (`\label{thm:lower_bound}`,
  L358–363) and Section 4.2 (`\label{Subsection:proof_lower_bound}`, L678–792), using the
  corrected `(·) ^ (1 / β)` bandwidth exponent and `J₁ +` center offset in the `β > 1`
  lower-bound construction.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Asymptotic, logarithm, and packing helpers -/

private lemma log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

private lemma rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (β : ℝ) : x ^ (2 * β) = (x ^ β) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ β) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm β 2]

private lemma rpow_two_mul_add_one {x : ℝ} (hx : 0 < x) (β : ℝ) :
    x ^ (2 * β + 1) = (x ^ β) ^ 2 * x := by
  rw [Real.rpow_add hx, Real.rpow_one, rpow_two_mul hx.le β]

private lemma tendsto_log_rpow_div_rpow_atTop (p : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ q) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop p hq).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_log_div_nat {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) ^ q) atTop (𝓝 0) := by
  simpa [Real.zero_rpow hq.ne'] using
    ((tendsto_log_rpow_div_rpow_atTop 1 one_pos).congr fun _ ↦ by simp).rpow_const
      (p := q) (Or.inr hq.le)

private lemma neg_log_one_add_le {u : ℝ} (hu : 0 ≤ u) : -Real.log (1 + u) ≤ -u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ -Real.log (1 + x) + x - x ^ 2 / 2
  have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := fun x ↦ -x ^ 2 / (1 + x))
    (convex_Ici 0) ((((continuousOn_const.add continuousOn_id).log fun x hx ↦
      ne_of_gt (by dsimp; linarith [mem_Ici.mp hx])).neg.add continuousOn_id).sub
      ((continuousOn_id.pow 2).div_const 2))
    (fun x hx ↦ by
      rw [interior_Ici] at hx; have h1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
      refine (((((hasDerivAt_id x).const_add 1).log h1.ne').neg.add (hasDerivAt_id x)).sub
        (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv ?_ |>.hasDerivWithinAt
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      field_simp [h1.ne']; ring)
    (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by rw [interior_Ici] at hx; linarith [mem_Ioi.mp hx])))
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  dsimp [f] at hle; norm_num at hle; linarith

private lemma neg_log_one_sub_cubic_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 := by
  have h := Real.neg_log_one_sub_sub_le hx0 (by linarith)
  have hrem : x ^ 2 / (2 * (1 - x)) - x ^ 2 / 2 = x ^ 3 / (2 * (1 - x)) := by
    field_simp [show (1 - x : ℝ) ≠ 0 by linarith]; ring
  linarith [div_le_self (pow_nonneg hx0 3) (by linarith : 1 ≤ 2 * (1 - x))]

private lemma intervalCenter_bounds {J₁ J₂ W : ℝ} {j : ℕ} (hJ₁₂ : J₁ < J₂)
    (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1) (hW : 0 < W) {step : ℝ} (hstep_pos : 0 < step)
    (hW_le : W < step) (hj : j < Nat.floor ((J₂ - J₁) / (2 * step))) :
    let t := J₁ + (2 * (j : ℝ) + 1) * step
    t ∈ Icc J₁ J₂ ∧ Icc (t - W) (t + W) ⊆ Ioo 0 1 := by
  intro t
  have hj_le : (j : ℝ) + 1 ≤ (J₂ - J₁) / (2 * step) :=
    ((Nat.cast_add_one (R := ℝ) j).symm ▸ (by exact_mod_cast hj :
      ((j + 1 : ℕ) : ℝ) ≤ Nat.floor ((J₂ - J₁) / (2 * step)))).trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hJ₁₂.le) (by positivity)))
  have hj_mul : (2 * (j : ℝ) + 2) * step ≤ J₂ - J₁ :=
    ((le_div_iff₀ (by positivity : 0 < 2 * step)).mp hj_le).trans_eq' (by ring)
  have : 0 ≤ 2 * (j : ℝ) * step := by positivity
  exact ⟨⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, fun s hs ↦
    ⟨lt_of_lt_of_le (hJ_sub ⟨le_rfl, hJ₁₂.le⟩).1 (by dsimp [t] at hs; linarith [hs.1]),
     lt_of_le_of_lt (by dsimp [t] at hs; linarith [hs.2]) (hJ_sub ⟨hJ₁₂.le, le_rfl⟩).2⟩⟩

private lemma holderWith_of_dist_le {f : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hf : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ r) :
    HolderWith C.toNNReal r.toNNReal f := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.coe_toNNReal r hr, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr,
    ENNReal.coe_nnreal_eq, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hf x y)

/-! ### Brutsche–Rohde Proposition 8.1 and likelihood-ratio concentration -/

/-- **Brutsche–Rohde Proposition 8.1**: for mutually independent nonnegative unit-mean random
variables `L j` (`j : Fin N`, `1 ≤ N`) with finite `(1 + γ)`-moments (`γ > 0`, in particular
`γ ∈ (0, 1]`), for every `δ > 0`,
`E[|(1 / N) * ∑ j, L j - 1|] ≤ √δ + 2 * δ ^ (-γ) * N ^ (-(1 + γ)) * ∑ j, E[(L j) ^ (1 + γ)]`.
-/
theorem brutsche_rohde_prop8_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) {L : Fin N → Ω → ℝ}
    (hL_indep : iIndepFun L P) (hL_meas : ∀ j, Measurable (L j))
    (hL_nn : ∀ j ω, 0 ≤ L j ω) (hL_int : ∀ j, Integrable (L j) P)
    (hL_mean : ∀ j, ∫ ω, L j ω ∂P = 1) {δ γ : ℝ} (hδ : 0 < δ) (hγ0 : 0 < γ)
    (hL_mom : ∀ j, Integrable (fun ω ↦ (L j ω) ^ (1 + γ)) P) :
    ∫ ω, |(1 / (N : ℝ)) * ∑ j, L j ω - 1| ∂P ≤
      √δ + 2 * δ ^ (-γ) * (N : ℝ) ^ (-(1 + γ)) * ∑ j, ∫ ω, (L j ω) ^ (1 + γ) ∂P := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : ℝ := δ * N; have hM : 0 < M := mul_pos hδ hN_pos
  let T : ℝ → ℝ := fun x ↦ if x ≤ M then x else 0
  have hT_meas : Measurable T := measurable_id.ite measurableSet_Iic measurable_const
  let L' : Fin N → Ω → ℝ := fun j ω ↦ T (L j ω); let R : Fin N → Ω → ℝ := fun j ω ↦ L j ω - L' j ω
  have hL'_meas (j) : Measurable (L' j) := hT_meas.comp (hL_meas j)
  have hL'_bd (j ω) : 0 ≤ L' j ω ∧ L' j ω ≤ M ∧ L' j ω ≤ L j ω := by
    dsimp [L', T]; split_ifs with h
    · exact ⟨hL_nn j ω, h, le_rfl⟩
    · exact ⟨le_rfl, hM.le, hL_nn j ω⟩
  have hL'_memLp (j) : MemLp (L' j) 2 P := memLp_of_bounded
    (ae_of_all P fun ω ↦ ⟨(hL'_bd j ω).1, (hL'_bd j ω).2.1⟩) (hL'_meas j).aestronglyMeasurable 2
  have hL'_int (j) : Integrable (L' j) P := (hL'_memLp j).integrable one_le_two
  have hR_nn (j ω) : 0 ≤ R j ω := sub_nonneg.mpr (hL'_bd j ω).2.2
  have hR_int (j) : Integrable (R j) P := (hL_int j).sub (hL'_int j)
  have hR_le (j ω) : R j ω ≤ M ^ (-γ) * (L j ω) ^ (1 + γ) := by
    dsimp [R, L', T]; split_ifs with h
    · rw [sub_self]
      exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (hL_nn j ω) _)
    · have hLpos : 0 < L j ω := hM.trans (lt_of_not_ge h)
      have h1 : (1 : ℝ) ≤ (L j ω / M) ^ γ :=
        Real.one_le_rpow ((one_le_div hM).mpr (lt_of_not_ge h).le) hγ0.le
      rw [Real.div_rpow hLpos.le hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le] at h1
      simpa [Real.rpow_add hLpos, Real.rpow_one, mul_comm (M ^ (-γ)), mul_assoc,
        mul_left_comm] using mul_le_mul_of_nonneg_left h1 hLpos.le
  let μ' : Fin N → ℝ := fun j ↦ ∫ ω, L' j ω ∂P; let ν : Fin N → ℝ := fun j ↦ ∫ ω, R j ω ∂P
  have hμν (j) : μ' j + ν j = 1 := by
    dsimp [μ', ν]; rw [← integral_add (hL'_int j) (hR_int j)]; simpa [R] using hL_mean j
  let S : Ω → ℝ := fun ω ↦ (1 / (N : ℝ)) * ∑ j : Fin N, (L' j ω - μ' j)
  have hS_memLp : MemLp S 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦ (hL'_memLp j).sub (memLp_const _)).const_mul _
  have h_pt (ω) : |(1 / (N : ℝ)) * ∑ j, L j ω - 1| ≤
      |S ω| + (1 / (N : ℝ)) * ∑ j, R j ω + (1 / (N : ℝ)) * ∑ j, ν j := by
    have h1 : (1 / (N : ℝ)) * ∑ j : Fin N, (μ' j + ν j) = 1 := by simp [hμν, hN_pos.ne']
    have heq : (1 / (N : ℝ)) * ∑ j, L j ω - 1 =
        S ω + ((1 / (N : ℝ)) * ∑ j, R j ω - (1 / (N : ℝ)) * ∑ j, ν j) := by
      conv_lhs => rhs; rw [← h1]
      dsimp [S]; simp_rw [show ∀ j, L j ω = L' j ω + R j ω from fun j ↦ by dsimp [R]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have hR0 : 0 ≤ (1 / (N : ℝ)) * ∑ j, R j ω :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hR_nn j ω)
    have hν0 : 0 ≤ (1 / (N : ℝ)) * ∑ j, ν j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ integral_nonneg (hR_nn j))
    rw [heq]; linarith [abs_add_le (S ω) ((1 / (N : ℝ)) * ∑ j, R j ω - (1 / (N : ℝ)) * ∑ j, ν j),
      (abs_sub ((1 / (N : ℝ)) * ∑ j, R j ω) ((1 / (N : ℝ)) * ∑ j, ν j)).trans_eq
        (by rw [abs_of_nonneg hR0, abs_of_nonneg hν0])]
  have hInt1 : ∫ ω, |(1 / (N : ℝ)) * ∑ j, L j ω - 1| ∂P ≤
      (∫ ω, |S ω| ∂P) + 2 * (1 / (N : ℝ)) * ∑ j, ν j := by
    have hRs := (integrable_finsetSum Finset.univ fun j _ ↦ hR_int j).const_mul (1 / (N : ℝ))
    have hSa := (hS_memLp.integrable one_le_two).abs
    have hi := integral_mono ((((integrable_finsetSum Finset.univ fun j _ ↦ hL_int j).const_mul
      _).sub (integrable_const 1)).abs) ((hSa.add hRs).add (integrable_const _)) h_pt
    dsimp only [Pi.add_apply, Pi.sub_apply] at hi
    have hi1 := integral_add (hSa.add hRs) (integrable_const ((1 / (N : ℝ)) * ∑ j, ν j))
    have hi2 := integral_add hSa hRs
    dsimp only [Pi.add_apply] at hi1 hi2
    rw [hi1, hi2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ hR_int j] at hi
    dsimp [ν] at hi; linarith
  have hS_cs : ∫ ω, |S ω| ∂P ≤ √δ := by
    have hj := (convexOn_rpow (p := 2) (by norm_num)).map_integral_le
      (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici
      (ae_of_all P fun ω ↦ abs_nonneg (S ω)) (hS_memLp.integrable one_le_two).abs
      (hS_memLp.integrable_sq.congr (ae_of_all P fun ω ↦ by simp [sq_abs]))
    simp only [Real.rpow_two, sq_abs] at hj
    have hS_mean : ∫ ω, S ω ∂P = 0 := by
      dsimp [S]; rw [integral_const_mul, integral_finsetSum Finset.univ
        (f := fun j ω ↦ L' j ω - μ' j) fun j _ ↦ (hL'_int j).sub (integrable_const _)]
      simp [integral_sub (hL'_int _) (integrable_const _), μ']
    have hS_var : variance S P ≤ δ := by
      let X : Fin N → Ω → ℝ := fun j ω ↦ L' j ω - μ' j
      have hXi := (hL_indep.comp (fun _ ↦ T) (fun _ ↦ hT_meas)).comp (fun j x ↦ x - μ' j)
        (fun _ ↦ measurable_id.sub_const _)
      rw [show S = fun ω ↦ (1 / (N : ℝ)) * (∑ j : Fin N, X j) ω from by ext ω; simp [S, X],
        variance_const_mul, IndepFun.variance_sum (X := X)
          (fun j _ ↦ (hL'_memLp j).sub (memLp_const _)) (fun i _ j _ hij ↦ hXi.indepFun hij)]
      have hX_bd (j : Fin N) : variance (X j) P ≤ M := by
        rw [show X j = fun ω ↦ L' j ω - μ' j from rfl,
          variance_sub_const (hL'_meas j).aestronglyMeasurable]
        exact (variance_le_expectation_sq (hL'_meas j).aestronglyMeasurable).trans
          ((integral_mono (hL'_memLp j).integrable_sq ((hL_int j).const_mul M) fun ω ↦ by
            rw [sq]; exact mul_le_mul (hL'_bd j ω).2.1 (hL'_bd j ω).2.2 (hL'_bd j ω).1 hM.le
            ).trans_eq (by rw [integral_const_mul, hL_mean j, mul_one]))
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hX_bd j)
        (sq_nonneg _)).trans_eq (by simp [M]; field_simp [hN_pos.ne'])
    exact (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      (hj.trans ((variance_of_integral_eq_zero hS_memLp.aestronglyMeasurable.aemeasurable
        hS_mean).symm ▸ hS_var)))
  have hR_sum : 2 * (1 / (N : ℝ)) * ∑ j, ν j ≤
      2 * δ ^ (-γ) * (N : ℝ) ^ (-(1 + γ)) * ∑ j, ∫ ω, (L j ω) ^ (1 + γ) ∂P := by
    have hsum : ∑ j, ν j ≤ M ^ (-γ) * ∑ j, ∫ ω, (L j ω) ^ (1 + γ) ∂P := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
        (integral_mono (hR_int j) ((hL_mom j).const_mul _) (hR_le j)).trans_eq
          (integral_const_mul _ _)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    dsimp [M]; rw [Real.mul_rpow hδ.le hN_pos.le, neg_add, Real.rpow_add hN_pos,
      Real.rpow_neg_one, ← one_div]; ring
  exact hInt1.trans (add_le_add hS_cs hR_sum)

private lemma iIndepFun_comp_disjoint_finsets {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : κ → Ω → ℝ} (hf_indep : iIndepFun f P)
    (hf_meas : ∀ k, Measurable (f k)) {S : ι → Finset κ} (hS_disj : Pairwise (Disjoint on S))
    (g : ∀ i : ι, (S i → ℝ) → ℝ) (hg_meas : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω ↦ g i (fun k : S i ↦ f k.1 ω)) P := by
  classical
  have _ : IsProbabilityMeasure P := hf_indep.isProbabilityMeasure
  let G : ι → Ω → ℝ := fun i ω ↦ g i (fun k : S i ↦ f k.1 ω)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T haT ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert haT]; let U : Finset κ := T.biUnion S
    have hdisj : Disjoint (S a) U := Finset.disjoint_left.mpr fun k hka hkU ↦ by
      rcases Finset.mem_biUnion.mp hkU with ⟨j, hj, hkj⟩
      exact Finset.disjoint_left.mp (hS_disj (ne_of_mem_of_not_mem hj haT).symm) hka hkj
    have hind' : G a ⟂ᵢ[P] (fun ω (k : U) ↦ f k.1 ω) :=
      (hf_indep.indepFun_finset (S a) U hdisj hf_meas).comp (hg_meas a) measurable_id
    let B : Set (U → ℝ) := ⋂ i : T, {u : U → ℝ | g i.1 (fun k : S i.1 ↦
      u ⟨k.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, k.2⟩⟩) ∈ sets i.1}
    have hB_meas : MeasurableSet B := MeasurableSet.iInter fun i ↦
      (hsets i.1 (Finset.mem_insert_of_mem i.2)).preimage
        ((hg_meas i.1).comp (Measurable.of_eval fun k ↦ measurable_pi_apply _))
    have hpre : (fun ω (k : U) ↦ f k.1 ω) ⁻¹' B = ⋂ i ∈ T, G i ⁻¹' sets i := by ext ω; simp [B, G]
    have hmul := hind'.measure_inter_preimage_eq_mul (sets a) B
      (hsets a (Finset.mem_insert_self a T)) hB_meas
    rw [hpre] at hmul; rw [hmul, ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]

private lemma iIndepFun_likRatio_of_disjoint_support (z₀ : ℝ) {n N : ℕ}
    (σ : Fin N → ℝ → ℝ) (S : Fin N → Finset (Fin n)) (hS_disj : Pairwise (Disjoint on S))
    (h_one : ∀ j (k : Fin n), k ∉ S j → cellAvgSq (σ j) n k = 1) :
    iIndepFun (fun j z ↦ likRatio (σ j) n z) (obsMeasure z₀ (fun _ ↦ 1) n) := by
  let g : ∀ j : Fin N, (S j → ℝ) → ℝ := fun j u ↦
    ∏ k : S j, (cellAvgSq (σ j) n k.1) ^ (-1 / 2 : ℝ) *
      Real.exp ((1 / 2 : ℝ) * ((n : ℝ) * (u k) ^ 2) * (1 - 1 / cellAvgSq (σ j) n k.1))
  refine (iIndepFun_comp_disjoint_finsets (iIndepFun_discreteIncrement_obsMeasure z₀ (fun _ ↦ 1) n)
    (fun k ↦ (measurable_pi_apply k).comp measurable_discreteIncrement) hS_disj g
    (fun j ↦ Finset.measurable_prod _ fun k _ ↦ by fun_prop)).congr fun j ↦ ae_of_all _ fun z ↦ ?_
  dsimp only [g]; rw [likRatio_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S j)]
  have h1 : ∏ k ∈ Finset.univ.filter (fun x ↦ x ∉ S j),
      (cellAvgSq (σ j) n k) ^ (-1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) *
        ((n : ℝ) * (discreteIncrement z k) ^ 2) * (1 - 1 / cellAvgSq (σ j) n k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by rw [Finset.mem_filter] at hk; rw [h_one j k hk.2]; simp
  rw [h1, mul_one, ← Finset.prod_coe_sort (Finset.univ.filter (· ∈ S j))]
  exact Finset.prod_equiv (Equiv.subtypeEquivRight fun k ↦ by simp) (fun _ ↦ by simp) fun _ _ ↦ rfl

private lemma intervalPack_bounds {J₁ J₂ : ℝ} (hJ₁₂ : J₁ < J₂)
    (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1) {W : ℕ → ℝ} (hW_pos : ∀ᶠ n in atTop, 0 < W n)
    (hW_lim : Tendsto W atTop (𝓝 0)) (hnW : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * W n) :
    let N : ℕ → ℕ := fun n ↦ Nat.floor ((J₂ - J₁) / (2 * (W n + 1 / (n : ℝ))))
    let t : (n : ℕ) → ℕ → ℝ := fun n j ↦ J₁ + (2 * (j : ℝ) + 1) * (W n + 1 / (n : ℝ))
    (∀ᶠ n in atTop, 1 ≤ N n ∧ ((J₂ - J₁) / 8) / W n ≤ (N n : ℝ)) ∧
      (∀ᶠ n in atTop, ∀ j < N n,
        Icc (t n j - W n) (t n j + W n) ⊆ Ioo (0 : ℝ) 1 ∧ t n j ∈ Icc J₁ J₂) := by
  intro N t; have hJ_pos : 0 < J₂ - J₁ := sub_pos.mpr hJ₁₂
  have h4W : Tendsto (fun n : ℕ ↦ 4 * W n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_zero] using hW_lim.const_mul 4)
      (hW_pos.mono fun _ hn ↦ mul_pos (by norm_num) hn)
  have hratio : Tendsto (fun n : ℕ ↦ (J₂ - J₁) / (4 * W n)) atTop atTop :=
    (Tendsto.const_mul_atTop hJ_pos h4W.inv_tendsto_nhdsGT_zero).congr fun _ ↦
      (div_eq_mul_inv _ _).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hW_pos, hnW, hratio.eventually_ge_atTop 2]
      with n hn1 hW hnW_n hrat
    have h1n : 1 / (n : ℝ) ≤ W n := (div_le_iff₀ (Nat.cast_pos.mpr hn1)).mpr (by linarith)
    have hdiv : (J₂ - J₁) / (4 * W n) ≤ (J₂ - J₁) / (2 * (W n + 1 / (n : ℝ))) :=
      div_le_div_of_nonneg_left hJ_pos.le (by positivity) (by linarith)
    have hN : (J₂ - J₁) / (4 * W n) - 1 < (N n : ℝ) :=
      sub_lt_iff_lt_add.mpr (lt_of_le_of_lt hdiv (Nat.lt_floor_add_one _))
    exact ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N n : ℝ)), by
      linarith [show (J₂ - J₁) / (4 * W n) = 2 * (((J₂ - J₁) / 8) / W n) by ring]⟩
  · filter_upwards [eventually_ge_atTop 1, hW_pos] with n hn1 hW j hj
    obtain ⟨ht_mem, hsub⟩ := intervalCenter_bounds hJ₁₂ hJ_sub hW (by positivity)
      (lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_pos.mpr hn1))) hj
    exact ⟨hsub, ht_mem⟩

private lemma iIndepFun_likRatio_of_intervalSupport {z₀ J₁ : ℝ} {W : ℝ} {n N : ℕ}
    (hn : 1 ≤ n) (hW : 0 < W) (σ : Fin N → ℝ → ℝ)
    (h_supp : ∀ j : Fin N, ∀ s, s ∉ Icc ((J₁ + (2 * (j : ℝ) + 1) * (W + 1 / (n : ℝ))) - W)
      ((J₁ + (2 * (j : ℝ) + 1) * (W + 1 / (n : ℝ))) + W) → σ j s = 1) :
    iIndepFun (fun j z ↦ likRatio (σ j) n z) (obsMeasure z₀ (fun _ ↦ 1) n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : Fin N → ℝ := fun j ↦ J₁ + (2 * (j : ℝ) + 1) * (W + 1 / (n : ℝ))
  let S : Fin N → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun k : Fin n ↦ t j - W ≤ gridPoint n (k + 1) ∧ gridPoint n k < t j + W
  refine iIndepFun_likRatio_of_disjoint_support z₀ σ S ?_ fun j k hk ↦ ?_
  · intro i j hij; rw [Function.onFun, Finset.disjoint_left]; intro k hki hkj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hki hkj
    have hgap (a b : Fin N) (hab : (a : ℕ) < b) (ha : gridPoint n k < t a + W)
        (hb : t b - W ≤ gridPoint n (k + 1)) : False := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have hdiff : (t b - W) - (t a + W) =
          2 * ((b : ℝ) - (a : ℝ) - 1) * (W + 1 / (n : ℝ)) + 2 / (n : ℝ) := by dsimp [t]; ring
      have h3 : gridPoint n (k + 1) - gridPoint n k = 1 / (n : ℝ) := by
        rw [gridPoint_def, gridPoint_def]; push_cast; ring
      nlinarith [show 0 ≤ (b : ℝ) - (a : ℝ) - 1 by linarith,
        show 0 < W + 1 / (n : ℝ) by positivity, show 0 < 1 / (n : ℝ) by positivity]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hgap i j hlt hki.2 hkj.1
    · exact hgap j i hlt hkj.2 hki.1
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hk
    have h_eq1 : ∀ s ∈ Ioc (gridPoint n k) (gridPoint n (k + 1)), (σ j s) ^ 2 = 1 := fun s hs ↦ by
      have hout : s ∉ Icc (t j - W) (t j + W) := fun hm ↦ by
        by_cases h1 : t j - W ≤ gridPoint n (k + 1)
        · linarith [hk h1, hs.1, hm.2]
        · linarith [hs.2, hm.1]
      rw [h_supp j s hout, one_pow]
    rw [cellAvgSq_def, setIntegral_congr_fun measurableSet_Ioc h_eq1, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le (by rw [gridPoint_def, gridPoint_def]; gcongr; omega),
      gridPoint_def, gridPoint_def]
    push_cast; field_simp [hn_pos.ne']; ring

private lemma integrable_likRatio (z₀ : ℝ) {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) (n : ℕ) :
    Integrable (likRatio σ n) (obsMeasure z₀ (fun _ ↦ 1) n) := by
  have h_lint : ∫⁻ z, ENNReal.ofReal (likRatio σ n z) ∂obsMeasure z₀ (fun _ ↦ 1) n = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← obsMeasure_eq_withDensity_likRatio z₀ hσ n, measure_univ]
  refine ⟨(measurable_likRatio σ n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_of_nonneg (likRatio_nonneg σ n _), h_lint]
  exact ENNReal.one_lt_top

private lemma integral_likRatio_one (z₀ : ℝ) {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) (n : ℕ) :
    ∫ z, likRatio σ n z ∂obsMeasure z₀ (fun _ ↦ 1) n = 1 := by
  have h := testPower_withDensity_ofReal (obsMeasure z₀ (fun _ ↦ 1) n)
    (measurable_likRatio σ n) (likRatio_nonneg σ n) 1
  rw [← obsMeasure_eq_withDensity_likRatio z₀ hσ n, testPower_one_left, probReal_univ] at h
  simpa [testPower_def] using h.symm

private lemma one_le_integral_likRatio_rpow (z₀ : ℝ) {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hmom : Integrable (fun z ↦ (likRatio σ n z) ^ (1 + ε)) (obsMeasure z₀ (fun _ ↦ 1) n)) :
    1 ≤ ∫ z, (likRatio σ n z) ^ (1 + ε) ∂obsMeasure z₀ (fun _ ↦ 1) n := by
  simpa [integral_likRatio_one z₀ hσ n] using (convexOn_rpow (by linarith)).map_integral_le
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (ae_of_all _ fun z ↦ likRatio_nonneg σ n z) (integrable_likRatio z₀ hσ n) hmom

private lemma integrableOn_sq_sub_one_sq {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {M_u : ℝ}
    (hσ2_bd : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ (σ s) ^ 2 ∧ (σ s) ^ 2 ≤ 1 + M_u) :
    IntegrableOn (fun s ↦ ((σ s) ^ 2 - 1) ^ 2) (Ioc (0 : ℝ) 1) :=
  (integrableOn_const (C := M_u ^ 2) measure_Ioc_lt_top.ne).mono'
    ((((isValidVolatility_iff.mp hσ).1.pow_const 2).sub_const 1).pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hσ2_bd s hs).1)
        (sub_le_iff_le_add'.mpr (hσ2_bd s hs).2) 2)

private lemma integrable_likRatio_rpow_and_log_le (z₀ : ℝ) {σ : ℝ → ℝ}
    (hσ : IsValidVolatility σ) {n : ℕ} (hn : 1 ≤ n) {γ M_u : ℝ} (hγ : 0 < γ)
    (hMu : 0 ≤ M_u) (hσ2_bd : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ (σ s) ^ 2 ∧ (σ s) ^ 2 ≤ 1 + M_u)
    (hsmall : γ * M_u ≤ 1 / 2) :
    let P₀ := obsMeasure z₀ (fun _ ↦ 1) n
    Integrable (fun z ↦ (likRatio σ n z) ^ (1 + γ)) P₀ ∧
      Real.log (∫ z, (likRatio σ n z) ^ (1 + γ) ∂P₀) ≤
        ((γ * (1 + γ) / 4 + γ ^ 3 * M_u / 2) * (n : ℝ)) *
          ∫ s in Ioc (0 : ℝ) 1, ((σ s) ^ 2 - 1) ^ 2 := by
  intro P₀; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgp (k : ℕ) : gridPoint n k ≤ gridPoint n (k + 1) := by
    rw [gridPoint_def, gridPoint_def]; gcongr; omega
  have hIoc_sub (k : Fin n) : Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Ioc (0 : ℝ) 1 :=
    fun _ hs ↦ ⟨lt_of_le_of_lt (by rw [gridPoint_def]; positivity) hs.1,
      hs.2.trans (by rw [gridPoint_def, div_le_one hn_pos]; exact_mod_cast k.isLt)⟩
  have hvol (k : Fin n) : volume.real (Ioc (gridPoint n k) (gridPoint n (k + 1))) = 1 / n := by
    rw [Real.volume_real_Ioc_of_le (hgp k), gridPoint_def, gridPoint_def]; push_cast; ring
  have hc_bd (k : Fin n) : 1 ≤ cellAvgSq σ n k ∧ cellAvgSq σ n k ≤ 1 + M_u := by
    have hk := (isValidVolatility_iff.mp hσ).2.2.mono_set (hIoc_sub k)
    have hlo := setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne) hk
      measurableSet_Ioc fun s hs ↦ (hσ2_bd s (hIoc_sub k hs)).1
    have hhi := setIntegral_mono_on hk (integrableOn_const (C := 1 + M_u) measure_Ioc_lt_top.ne)
      measurableSet_Ioc fun s hs ↦ (hσ2_bd s (hIoc_sub k hs)).2
    rw [setIntegral_const, smul_eq_mul, hvol k, mul_one] at hlo
    rw [setIntegral_const, smul_eq_mul, hvol k] at hhi; rw [cellAvgSq_def]
    exact ⟨by nlinarith [mul_one_div_cancel hn_pos.ne'],
      by nlinarith [mul_one_div_cancel hn_pos.ne']⟩
  let w : Fin n → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 + γ) * (1 - 1 / cellAvgSq σ n k)
  have h1w (k : Fin n) :
      1 - 2 * (1 : ℝ) * w k = (1 + γ - γ * cellAvgSq σ n k) / cellAvgSq σ n k := by
    dsimp [w]; field_simp [(by linarith [(hc_bd k).1] : cellAvgSq σ n k ≠ 0)]; ring
  have hw_lt (k : Fin n) : 2 * (1 : ℝ) * w k < 1 := by
    have hc1 := (hc_bd k).1; have hc2 := (hc_bd k).2
    linarith [h1w k, div_pos (by nlinarith : 0 < 1 + γ - γ * cellAvgSq σ n k)
      (by linarith : 0 < cellAvgSq σ n k)]
  have hlaw := hasLaw_pi_scaledIncrement_const z₀ one_ne_zero n
  have hexp_int : Integrable (fun z ↦ Real.exp
      (∑ k : Fin n, w k * ((√(n : ℝ) / 1) * discreteIncrement z k) ^ 2)) P₀ := by
    simpa [Function.comp_def, one_mul] using hlaw.integrable_comp
      ((TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w 1).mpr hw_lt)
  have hexp_eq : ∫ z, Real.exp (∑ k : Fin n, w k * ((√(n : ℝ) / 1) * discreteIncrement z k) ^ 2)
      ∂P₀ = ∏ k : Fin n, (1 - 2 * (1 : ℝ) * w k) ^ (-1 / 2 : ℝ) := by
    have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (w := w) (t := 1) hw_lt
    rw [ProbabilityTheory.mgf, ← hlaw.map_eq, integral_map hlaw.aemeasurable
      (by fun_prop : Measurable fun x : Fin n → ℝ ↦
        Real.exp (1 * ∑ k : Fin n, w k * x k ^ 2)).aestronglyMeasurable] at hmgf
    simpa [one_mul] using hmgf
  let C₀ : ℝ := ∏ k : Fin n, (cellAvgSq σ n k) ^ (-(1 + γ) / 2)
  have hlik_eq (z) : (likRatio σ n z) ^ (1 + γ) = C₀ * Real.exp
      (∑ k : Fin n, w k * ((√(n : ℝ) / 1) * discreteIncrement z k) ^ 2) := by
    rw [likRatio_def, Finset.prod_mul_distrib, ← Real.exp_sum,
      Real.mul_rpow (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (by linarith [(hc_bd k).1]) _)
        (Real.exp_pos _).le, ← Real.finsetProd_rpow Finset.univ _
        (fun k _ ↦ Real.rpow_nonneg (by linarith [(hc_bd k).1]) _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Finset.sum_mul]
    exact congrArg₂ (· * Real.exp ·) (Finset.prod_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (by linarith [(hc_bd k).1])]; congr 1; ring)
      (Finset.sum_congr rfl fun k _ ↦ by
        rw [div_one, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; dsimp [w]; ring)
  refine ⟨(hexp_int.const_mul C₀).congr (ae_of_all P₀ fun z ↦ (hlik_eq z).symm), ?_⟩
  let g : ℝ → ℝ := fun u ↦ -γ * Real.log u - Real.log (1 + γ - γ * u)
  have hlog_eq : Real.log (∫ z, (likRatio σ n z) ^ (1 + γ) ∂P₀) =
      (1 / 2 : ℝ) * ∑ k : Fin n, g (cellAvgSq σ n k) := by
    have hval : ∫ z, (likRatio σ n z) ^ (1 + γ) ∂P₀ = ∏ k : Fin n,
        (cellAvgSq σ n k) ^ (-(1 + γ) / 2) * (1 - 2 * (1 : ℝ) * w k) ^ (-1 / 2 : ℝ) := by
      simp_rw [hlik_eq, integral_const_mul, hexp_eq, C₀, Finset.prod_mul_distrib]
    rw [hval, Real.log_prod (fun k _ ↦ mul_ne_zero
      (Real.rpow_pos_of_pos (by linarith [(hc_bd k).1]) _).ne'
      (Real.rpow_pos_of_pos (by linarith [hw_lt k]) _).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc1 : 0 < cellAvgSq σ n k := by linarith [(hc_bd k).1]
    have hpos : 0 < 1 + γ - γ * cellAvgSq σ n k := by nlinarith [(hc_bd k).2]
    rw [Real.log_mul (Real.rpow_pos_of_pos hc1 _).ne' (Real.rpow_pos_of_pos
        (by linarith [hw_lt k]) _).ne', Real.log_rpow hc1, h1w k,
      Real.log_rpow (div_pos hpos hc1), Real.log_div hpos.ne' hc1.ne']; dsimp [g]; ring
  have hg_conv : ConvexOn ℝ (Icc 1 (1 + M_u)) g := by
    have h1 := (strictConcaveOn_log_Ioi.concaveOn.neg.smul hγ.le).subset
      (fun u hu ↦ show 0 < u by linarith [hu.1]) (convex_Icc 1 (1 + M_u))
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.mk (fun u ↦ 1 + γ - γ * u) (-γ • LinearMap.id) fun _ _ ↦ by
      simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring
    have h2 := (strictConcaveOn_log_Ioi.concaveOn.neg.comp_affineMap A).subset
      (fun u hu ↦ by change 0 < 1 + γ - γ * u; nlinarith [hu.2, hγ.le, hsmall])
      (convex_Icc (1 : ℝ) (1 + M_u))
    convert h1.add h2 using 1; ext u; dsimp [g, A]; ring
  have hg_cont : ContinuousOn g (Icc 1 (1 + M_u)) :=
    (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hu ↦
      ne_of_gt (by linarith [hu.1]))).sub (Real.continuousOn_log.comp
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun _ hu ↦ ne_of_gt (by nlinarith [hu.2, hγ.le, hsmall] : 0 < 1 + γ - γ * _))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hg_int : IntegrableOn (fun s ↦ g ((σ s) ^ 2)) (Ioc (0 : ℝ) 1) :=
    (integrableOn_const (C := Mg) measure_Ioc_lt_top.ne).mono'
      (by have := (isValidVolatility_iff.mp hσ).1; dsimp [g]; fun_prop :
        Measurable (fun s ↦ g ((σ s) ^ 2))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        simpa [Real.norm_eq_abs] using hMg ((σ s) ^ 2) (hσ2_bd s hs))
  have hjensen (k : Fin n) : g (cellAvgSq σ n k) ≤
      (n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), g ((σ s) ^ 2) := by
    let ν : Measure ℝ := (n : ℝ≥0∞) • volume.restrict (Ioc (gridPoint n k) (gridPoint n (k + 1)))
    have _ : IsProbabilityMeasure ν := ⟨by
      rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
        smul_eq_mul, gridPoint_def, gridPoint_def, show ((k + 1 : ℕ) : ℝ) / n - k / n = 1 / n by
          push_cast; ring, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        mul_one_div_cancel hn_pos.ne', ENNReal.ofReal_one]⟩
    have hvol0 : (volume.restrict (Ioc (gridPoint n k) (gridPoint n (k + 1))))
        {s | ¬(σ s) ^ 2 ∈ Icc 1 (1 + M_u)} = 0 :=
      ae_iff.mp (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hσ2_bd s (hIoc_sub k hs))
    simpa [ν, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul, cellAvgSq_def] using
      hg_conv.map_integral_le hg_cont isClosed_Icc (by rw [ae_iff, smul_apply, hvol0, smul_zero])
        (((isValidVolatility_iff.mp hσ).2.2.mono_set (hIoc_sub k)).smul_measure
          (ENNReal.natCast_ne_top n))
        ((hg_int.mono_set (hIoc_sub k)).smul_measure (ENNReal.natCast_ne_top n))
  have hsum_cells : ∑ k : Fin n, ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), g ((σ s) ^ 2) =
      ∫ s in Ioc (0 : ℝ) 1, g ((σ s) ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
        g ((σ s) ^ 2)), Finset.sum_congr rfl fun k _ ↦
        (intervalIntegral.integral_of_le (hgp k)).symm,
      intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hgp k)).mpr
          (hg_int.mono_set (hIoc_sub ⟨k, hk⟩)),
      show gridPoint n 0 = 0 by simp [gridPoint_def],
      show gridPoint n n = 1 by simp [gridPoint_def, hn_pos.ne'],
      intervalIntegral.integral_of_le zero_le_one]
  have hint_g_le := setIntegral_mono_on hg_int
    ((integrableOn_sq_sub_one_sq hσ hσ2_bd).const_mul (γ * (1 + γ) / 2 + γ ^ 3 * M_u))
    measurableSet_Ioc fun s hs ↦ by
      let u := (σ s) ^ 2 - 1; have hu0 : 0 ≤ u := sub_nonneg.mpr (hσ2_bd s hs).1
      have hgu1 := neg_log_one_add_le hu0
      have hgu2 := neg_log_one_sub_cubic_le (mul_nonneg hγ.le hu0)
        ((mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hσ2_bd s hs).2) hγ.le).trans hsmall)
      have h_comb : g ((σ s) ^ 2) ≤ (γ * (1 + γ) / 2) * u ^ 2 + γ ^ 3 * u ^ 3 := by
        rw [show g ((σ s) ^ 2) = γ * (-Real.log (1 + u)) + (-Real.log (1 - γ * u)) by
          dsimp [g, u]; ring_nf]; nlinarith [mul_le_mul_of_nonneg_left hgu1 hγ.le]
      have hcub : u ^ 3 ≤ M_u * u ^ 2 := (show u ^ 3 = u * u ^ 2 by ring) ▸
        mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (hσ2_bd s hs).2) (sq_nonneg u)
      exact h_comb.trans (by nlinarith [pow_nonneg hγ.le 3])
  rw [integral_const_mul] at hint_g_le
  have hsum_j : ∑ k : Fin n, g (cellAvgSq σ n k) ≤ (n : ℝ) * ∫ s in Ioc (0 : ℝ) 1, g ((σ s) ^ 2) :=
    (Finset.sum_le_sum fun k _ ↦ hjensen k).trans_eq
      ((Finset.mul_sum Finset.univ _ _).symm.trans (by rw [hsum_cells]))
  rw [hlog_eq]; exact ((mul_le_mul_of_nonneg_left hsum_j (by positivity)).trans_eq
    (mul_assoc _ _ _).symm).trans ((mul_le_mul_of_nonneg_left hint_g_le (by positivity)).trans_eq
      (by ring))

private lemma rpow_bandwidth_identity {β L A I₂ b x r : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hA : 0 < A) (hI₂ : 0 < I₂) (hb : 0 < b) (hx : 0 ≤ x) (hr : 0 < r)
    (hA_eq : A ^ ((2 * β + 1) / β) = 4 * L ^ (1 / β) / ((2 * β + 1) * I₂)) :
    let h := (A / L) ^ (1 / β) * (x / (b * r)) ^ (1 / (2 * β + 1))
    L ^ 2 * h ^ (2 * β + 1) * I₂ * r = 4 * x / ((2 * β + 1) * b) := by
  have h1 : ((A / L) ^ (1 / β)) ^ (2 * β + 1) =
      (4 * L ^ (1 / β) / ((2 * β + 1) * I₂)) / (L ^ 2 * L ^ (1 / β)) := by
    rw [← Real.rpow_mul (div_pos hA hL).le, show (1 / β) * (2 * β + 1) = (2 * β + 1) / β by ring,
      Real.div_rpow hA.le hL.le, hA_eq, show (2 * β + 1) / β = (2 : ℕ) + 1 / β by field_simp; ring,
      Real.rpow_add hL, Real.rpow_natCast]
  have h2 : ((x / (b * r)) ^ (1 / (2 * β + 1))) ^ (2 * β + 1) = x / (b * r) := by
    rw [← Real.rpow_mul (div_nonneg hx (by positivity)),
      one_div_mul_cancel (by linarith : (2 * β + 1 : ℝ) ≠ 0), Real.rpow_one]
  dsimp only; rw [Real.mul_rpow (by positivity) (by positivity), h1, h2]
  field_simp [hL.ne', (Real.rpow_pos_of_pos hL (1 / β)).ne', hI₂.ne', hb.ne', hr.ne',
    (by linarith : (2 * β + 1 : ℝ) ≠ 0)]

private lemma tendsto_lowerBound_exponent_atBot {β C₀ : ℝ} (hβ : 0 < β) {ε b M_u r₂ : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop)
    (hb_lim : Tendsto b atTop (𝓝 1))
    (hb_rate : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * |b n - 1|) atTop (𝓝 0))
    (hMu_lim : Tendsto M_u atTop (𝓝 0)) (hr2_rate : Tendsto (fun n ↦ r₂ n / ε n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ε n * (C₀ - Real.log (b n) / (2 * β + 1)) +
        (ε n / (2 * β + 1)) * Real.log (Real.log (n : ℝ)) -
        (ε n / (2 * β + 1)) * Real.log (n : ℝ) +
        (ε n * (1 + ε n) + 2 * (ε n) ^ 3 * M_u n) * (1 + r₂ n) ^ 2 * (1 - ε n) ^ 2 *
          Real.log (n : ℝ) / ((2 * β + 1) * b n)) atTop atBot := by
  have h2β : (0 : ℝ) < 2 * β + 1 := by linarith
  have hlog_atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log (n : ℝ) := hlog_atTop.eventually_ge_atTop c
  have hr2_lim : Tendsto r₂ atTop (𝓝 0) := by
    simpa [zero_mul] using (hr2_rate.mul hε_lim).congr fun n ↦ div_mul_cancel₀ (r₂ n) (hε_pos n).ne'
  have h_eps_sqrt_log : Tendsto (fun n : ℕ ↦ ε n * Real.log (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hε_log).congr'
      ((hlog_ge 0).mono fun n hn ↦ by
        dsimp only [Function.comp_def]; rw [Real.mul_rpow (sq_nonneg _) hn,
          ← Real.rpow_natCast (ε n) 2, ← Real.rpow_mul (hε_pos n).le]; norm_num)
  have h_eps_log : Tendsto (fun n : ℕ ↦ ε n * Real.log (n : ℝ)) atTop atTop :=
    (h_eps_sqrt_log.atTop_mul_atTop₀ ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      hlog_atTop)).congr' ((hlog_ge 1).mono fun n hn ↦ by
        dsimp only [Function.comp_def]; rw [mul_assoc, ← Real.rpow_add (by linarith)]; norm_num)
  have h_loglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (ε n * Real.log (n : ℝ)))
      atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      hlog_atTop).div_atTop h_eps_sqrt_log).congr' ((hlog_ge 1).mono fun n hn ↦ by
        dsimp only [Function.comp_def]; rw [div_div, mul_comm (Real.log (n : ℝ) ^ (1 / 2 : ℝ)),
          mul_assoc, ← Real.rpow_add (by linarith)]; norm_num)
  have h_b_eps : Tendsto (fun n : ℕ ↦ (1 - b n) / ε n) atTop (𝓝 0) := by
    have habs : Tendsto (fun n : ℕ ↦ |(1 - b n) / ε n|) atTop (𝓝 0) :=
      (hb_rate.div_atTop h_eps_log).congr' ((hlog_ge 1).mono fun n hn ↦ by
        dsimp only; rw [abs_div, abs_of_pos (hε_pos n), abs_sub_comm]
        field_simp [(by linarith : Real.log (n : ℝ) ≠ 0), (hε_pos n).ne'])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using habs.neg) habs
      (Eventually.of_forall fun _ ↦ neg_abs_le _) (Eventually.of_forall fun _ ↦ le_abs_self _)
  have h_logb : Tendsto (fun n : ℕ ↦ Real.log (b n) / (ε n * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ ↦ 2 * |b n - 1| / (ε n * Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa [sub_self, abs_zero, mul_zero] using
        ((hb_lim.sub_const 1).abs.const_mul 2).div_atTop h_eps_log
    have hle : ∀ᶠ n : ℕ in atTop,
        |Real.log (b n) / (ε n * Real.log (n : ℝ))| ≤ 2 * |b n - 1| / (ε n * Real.log (n : ℝ)) := by
      filter_upwards [hb_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hlog_ge 1]
        with n hb1 hn
      have hden : 0 < ε n * Real.log (n : ℝ) := mul_pos (hε_pos n) (by linarith)
      have hlog_bd : |Real.log (b n)| ≤ 2 * |b n - 1| := by
        rcases le_or_gt 1 (b n) with h1 | h1
        · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (by linarith)]
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < b n)]
        · rw [abs_of_nonpos (Real.log_nonpos (by linarith : 0 ≤ b n) h1.le),
            abs_of_neg (by linarith), neg_sub]
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < b n))
          rw [Real.log_inv, inv_eq_one_div, div_sub_one (by linarith : b n ≠ 0)] at h
          exact h.trans (by rw [div_le_iff₀ (by linarith : 0 < b n)]; nlinarith)
      rw [abs_div, abs_of_pos hden]; exact div_le_div_of_nonneg_right hlog_bd hden.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbd.neg) hbd
      (hle.mono fun _ h ↦ (abs_le.mp h).1) (hle.mono fun _ h ↦ (abs_le.mp h).2)
  let E : ℕ → ℝ := fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ) / (2 * β + 1)
  let Q : ℕ → ℝ := fun n ↦
    (2 * β + 1) * C₀ * (ε n / ((ε n) ^ 2 * Real.log (n : ℝ))) -
      Real.log (b n) / (ε n * Real.log (n : ℝ)) +
      Real.log (Real.log (n : ℝ)) / (ε n * Real.log (n : ℝ)) +
      (-1 - ε n + (ε n) ^ 2 + (1 + ε n) * (1 - ε n) ^ 2 * (2 + r₂ n) * (r₂ n / ε n) +
        2 * ε n * M_u n * (1 + r₂ n) ^ 2 * (1 - ε n) ^ 2 + (1 + ε n + 2 * (ε n) ^ 2 * M_u n) *
          (1 + r₂ n) ^ 2 * (1 - ε n) ^ 2 * ((1 - b n) / ε n) / b n)
  have hQ_lim : Tendsto Q atTop (𝓝 (-1)) := by
    have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hq1 : Tendsto (fun n ↦ (2 * β + 1) * C₀ * (ε n / ((ε n) ^ 2 * Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (hε_lim.div_atTop hε_log).const_mul ((2 * β + 1) * C₀)
    have hq2 : Tendsto (fun n ↦ -1 - ε n + (ε n) ^ 2) atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds.sub hε_lim).add (hε_lim.pow 2)
    have hq3 : Tendsto (fun n ↦ (1 + ε n) * (1 - ε n) ^ 2 * (2 + r₂ n) * (r₂ n / ε n))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (((hc1.add hε_lim).mul ((hc1.sub hε_lim).pow 2)).mul
        ((tendsto_const_nhds (x := (2 : ℝ))).add hr2_lim)).mul hr2_rate
    have hq4 : Tendsto (fun n ↦ 2 * ε n * M_u n * (1 + r₂ n) ^ 2 * (1 - ε n) ^ 2) atTop (𝓝 0) := by
      simpa [mul_zero] using (((hε_lim.const_mul 2).mul hMu_lim).mul ((hc1.add hr2_lim).pow 2)).mul
        ((hc1.sub hε_lim).pow 2)
    have hq5 : Tendsto (fun n : ℕ ↦ (1 + ε n + 2 * (ε n) ^ 2 * M_u n) * (1 + r₂ n) ^ 2 *
        (1 - ε n) ^ 2 * ((1 - b n) / ε n) / b n) atTop (𝓝 0) := by
      simpa [Pi.div_def, mul_zero, zero_div] using (((((hc1.add hε_lim).add
        (((hε_lim.pow 2).const_mul 2).mul hMu_lim)).mul ((hc1.add hr2_lim).pow 2)).mul
          ((hc1.sub hε_lim).pow 2)).mul h_b_eps).div hb_lim one_ne_zero
    simpa [Q] using (((hq1.sub h_logb).add h_loglog).add (((hq2.add hq3).add hq4).add hq5))
  rw [tendsto_atBot]; intro K
  filter_upwards [hQ_lim.eventually (Iic_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)),
    (hε_log.atTop_div_const h2β).eventually_ge_atTop (max 0 (-2 * K)), hlog_ge 1,
    hb_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hQ hE hn hb0
  have heq : ε n * (C₀ - Real.log (b n) / (2 * β + 1)) +
      (ε n / (2 * β + 1)) * Real.log (Real.log (n : ℝ)) - (ε n / (2 * β + 1)) * Real.log (n : ℝ) +
      (ε n * (1 + ε n) + 2 * (ε n) ^ 3 * M_u n) * (1 + r₂ n) ^ 2 * (1 - ε n) ^ 2 *
        Real.log (n : ℝ) / ((2 * β + 1) * b n) = E n * Q n := by
    dsimp [E, Q]; field_simp [h2β.ne', (hε_pos n).ne', (by linarith : Real.log (n : ℝ) ≠ 0),
      (by linarith : b n ≠ 0)]; ring
  rw [heq]; nlinarith [le_max_left (0 : ℝ) (-2 * K), le_max_right (0 : ℝ) (-2 * K)]

private lemma eventually_one_le_nat_mul_rpow {β c₀ : ℝ} (hβ : 0 < β) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ (n : ℝ) * (c₀ * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1))) := by
  have htend : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ (2 * β / (2 * β + 1))) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : 0 < 2 * β / (2 * β + 1))).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc₀
  have hlog1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop 2, hlog1, htend.eventually_ge_atTop 1] with n hn hlog hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp2 : (n : ℝ) * (n : ℝ) ^ (-(1 / (2 * β + 1))) = (n : ℝ) ^ (2 * β / (2 * β + 1)) := by
    (conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]); rw [← Real.rpow_add hn_pos,
      show (1 : ℝ) + -(1 / (2 * β + 1)) = 2 * β / (2 * β + 1) by field_simp; ring]
  rw [show (n : ℝ) * (c₀ * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1))) =
      Real.log (n : ℝ) ^ (1 / (2 * β + 1)) * (c₀ * (n : ℝ) ^ (2 * β / (2 * β + 1))) by
    rw [Real.div_rpow (by dsimp at hlog; linarith) hn_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le, ← hp2]; ring]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hlog (by positivity)) hc

private lemma log_inv_rpow_N_mul_moment_le {β L A R J₁ J₂ z₀ ε b t M_u r₂ h : ℝ} {n N : ℕ}
    {ψ σ : ℝ → ℝ} (hβ : 0 < β) (hL : 0 < L) (hA : 0 < A) (hR : 0 < R) (hJ₁₂ : J₁ < J₂)
    (hε : 0 < ε) (hb : 0 < b) (hMu : 0 ≤ M_u) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hsmall : ε * M_u ≤ 1 / 2) (hψ_cont : Continuous ψ)
    (hψ_supp : Function.support ψ ⊆ Icc (-R) R) (hψ_L2 : 0 < realL2Sq ψ)
    (hA_eq : A ^ ((2 * β + 1) / β) = 4 * L ^ (1 / β) / ((2 * β + 1) * realL2Sq ψ))
    (hh_eq : h = (A / L) ^ (1 / β) * (Real.log (n : ℝ) / (b * (n : ℝ))) ^ (1 / (2 * β + 1)))
    (hσ : IsValidVolatility σ)
    (hσ2_bd : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ (σ s) ^ 2 ∧ (σ s) ^ 2 ≤ 1 + M_u)
    (hsq_bd : ∀ s ∈ Ioc (0 : ℝ) 1, ((σ s) ^ 2 - 1) ^ 2 ≤
      L ^ 2 * (1 - ε) ^ 2 * h ^ (2 * β) * (1 + r₂) ^ 2 * (psiScale ψ t h s) ^ 2)
    (hsub : Icc (t - R * h) (t + R * h) ⊆ Ioo (0 : ℝ) 1)
    (hN_ge : ((J₂ - J₁) / 8) / (R * h) ≤ (N : ℝ)) :
    let P₀ := obsMeasure z₀ (fun _ ↦ 1) n
    let C₀ := -Real.log ((J₂ - J₁) / (8 * R * (A / L) ^ (1 / β)))
    Integrable (fun z ↦ (likRatio σ n z) ^ (1 + ε)) P₀ ∧
      Real.log ((N : ℝ) ^ (-ε) * ∫ z, (likRatio σ n z) ^ (1 + ε) ∂P₀) ≤
        ε * (C₀ - Real.log b / (2 * β + 1)) + (ε / (2 * β + 1)) * Real.log (Real.log (n : ℝ)) -
          (ε / (2 * β + 1)) * Real.log (n : ℝ) +
          (ε * (1 + ε) + 2 * ε ^ 3 * M_u) * (1 + r₂) ^ 2 * (1 - ε) ^ 2 *
            Real.log (n : ℝ) / ((2 * β + 1) * b) := by
  intro P₀ C₀; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hlog := log_nat_pos hn
  have hh_pos : 0 < h := hh_eq ▸ mul_pos (by positivity)
    (Real.rpow_pos_of_pos (div_pos hlog (mul_pos hb hn_pos)) _)
  obtain ⟨hmom, hlog_le⟩ :=
    integrable_likRatio_rpow_and_log_le z₀ hσ (n := n) (by omega) hε hMu hσ2_bd hsmall
  have hpsi_cont : Continuous (psiScale ψ t h) := (funext (psiScale_def ψ t h)).symm ▸
    hψ_cont.comp ((continuous_id.sub continuous_const).div_const h)
  have hI2 : ∫ s in Ioc (0 : ℝ) 1, (psiScale ψ t h s) ^ 2 = h * realL2Sq ψ := by
    simpa [unitL2Sq_def] using
      unitL2Sq_psiScale_eq (support_psiScale_subset hψ_supp hh_pos hsub) hh_pos
  have hint_le := setIntegral_mono_on (integrableOn_sq_sub_one_sq hσ hσ2_bd)
    ((hpsi_cont.pow 2).integrableOn_Ioc.const_mul _) measurableSet_Ioc hsq_bd
  dsimp only [Pi.pow_apply] at hint_le; rw [integral_const_mul, hI2] at hint_le
  have hbw := rpow_bandwidth_identity hβ hL hA hψ_L2 hb hlog.le hn_pos hA_eq
  have hmom_log_le : Real.log (∫ z, (likRatio σ n z) ^ (1 + ε) ∂P₀) ≤
      (ε * (1 + ε) + 2 * ε ^ 3 * M_u) * (1 + r₂) ^ 2 * (1 - ε) ^ 2 * Real.log (n : ℝ) /
        ((2 * β + 1) * b) := by
    refine hlog_le.trans ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_)
    rw [show ((ε * (1 + ε) / 4 + ε ^ 3 * M_u / 2) * (n : ℝ)) *
        (L ^ 2 * (1 - ε) ^ 2 * h ^ (2 * β) * (1 + r₂) ^ 2 * (h * realL2Sq ψ)) =
        ((ε * (1 + ε) + 2 * ε ^ 3 * M_u) * (1 + r₂) ^ 2 * (1 - ε) ^ 2 / 4) *
          (L ^ 2 * (h ^ (2 * β) * h) * realL2Sq ψ * (n : ℝ)) by ring,
      show h ^ (2 * β) * h = h ^ (2 * β + 1) by rw [Real.rpow_add hh_pos, Real.rpow_one],
      hh_eq, hbw]; ring
  have hlogN : -C₀ - (1 / (2 * β + 1)) * (Real.log (Real.log (n : ℝ)) - Real.log b -
      Real.log (n : ℝ)) ≤ Real.log (N : ℝ) := by
    have hle := Real.log_le_log (by positivity) hN_ge
    rw [show ((J₂ - J₁) / 8) / (R * h) = ((J₂ - J₁) / (8 * R * (A / L) ^ (1 / β))) /
        (Real.log (n : ℝ) / (b * (n : ℝ))) ^ (1 / (2 * β + 1)) by rw [hh_eq]; ring,
      Real.log_div (div_pos (sub_pos.mpr hJ₁₂) (by positivity)).ne' (by positivity),
      Real.log_rpow (div_pos hlog (mul_pos hb hn_pos)),
      Real.log_div hlog.ne' (mul_pos hb hn_pos).ne', Real.log_mul hb.ne' hn_pos.ne',
      ← sub_sub] at hle
    simpa [C₀] using hle
  refine ⟨hmom, ?_⟩
  rw [Real.log_mul (Real.rpow_pos_of_pos hN_pos _).ne' (lt_of_lt_of_le zero_lt_one
    (one_le_integral_likRatio_rpow z₀ hσ hε.le hmom)).ne', Real.log_rpow hN_pos]
  have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hlogN) hε.le
  linarith [hmom_log_le, h1, (by ring : -ε * Real.log (N : ℝ) = ε * (-Real.log (N : ℝ))),
    (by ring : ε * (-(-C₀ - 1 / (2 * β + 1) * (Real.log (Real.log (n : ℝ)) - Real.log b -
      Real.log (n : ℝ)))) = ε * (C₀ - Real.log b / (2 * β + 1)) +
      (ε / (2 * β + 1)) * Real.log (Real.log (n : ℝ)) - (ε / (2 * β + 1)) * Real.log (n : ℝ))]

private lemma eventually_exists_packed_alt {β L A R α z₀ J₁ J₂ δ : ℝ} (hβ0 : 0 < β) (hL : 0 < L)
    (hA : 0 < A) (hR : 0 < R) (hJ₁₂ : J₁ < J₂) (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1)
    (hαδ : α < δ) {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} (hφ : ∀ n, IsRandomizedTest (φ n))
    (h_level : ∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : Function.support ψ ⊆ Icc (-R) R)
    (hψ_L2 : 0 < realL2Sq ψ)
    (hA_eq : A ^ ((2 * β + 1) / β) = 4 * L ^ (1 / β) / ((2 * β + 1) * realL2Sq ψ))
    {ε b M_u r₂ h : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop)
    (hb_pos : ∀ n, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 1))
    (hb_rate : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * |b n - 1|) atTop (𝓝 0))
    (hMu_nn : ∀ᶠ n in atTop, 0 ≤ M_u n) (hMu_lim : Tendsto M_u atTop (𝓝 0))
    (hr2_rate : Tendsto (fun n ↦ r₂ n / ε n) atTop (𝓝 0))
    (hh_eq : ∀ n, h n = (A / L) ^ (1 / β) * (Real.log (n : ℝ) / (b n * n)) ^ (1 / (2 * β + 1)))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0))
    (hnW : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (R * h n)) {σ₀ : (n : ℕ) → ℕ → ℝ → ℝ}
    (hσ_valid : ∀ᶠ n in atTop, ∀ j < Nat.floor ((J₂ - J₁) / (2 * (R * h n + 1 / (n : ℝ)))),
      IsValidVolatility (σ₀ n j))
    (hσ_supp : ∀ᶠ n in atTop, ∀ j < Nat.floor ((J₂ - J₁) / (2 * (R * h n + 1 / (n : ℝ)))),
      let t := J₁ + (2 * (j : ℝ) + 1) * (R * h n + 1 / (n : ℝ))
      ∀ s ∉ Icc (t - R * h n) (t + R * h n), σ₀ n j s = 1)
    (hσ2_bd : ∀ᶠ n in atTop, ∀ j < Nat.floor ((J₂ - J₁) / (2 * (R * h n + 1 / (n : ℝ)))),
      ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ (σ₀ n j s) ^ 2 ∧ (σ₀ n j s) ^ 2 ≤ 1 + M_u n)
    (hsq_bd : ∀ᶠ n in atTop, ∀ j < Nat.floor ((J₂ - J₁) / (2 * (R * h n + 1 / (n : ℝ)))),
      let t := J₁ + (2 * (j : ℝ) + 1) * (R * h n + 1 / (n : ℝ))
      ∀ s ∈ Ioc (0 : ℝ) 1, ((σ₀ n j s) ^ 2 - 1) ^ 2 ≤
        L ^ 2 * (1 - ε n) ^ 2 * (h n) ^ (2 * β) * (1 + r₂ n) ^ 2 * (psiScale ψ t (h n) s) ^ 2) :
    ∀ᶠ n in atTop, ∃ j < Nat.floor ((J₂ - J₁) / (2 * (R * h n + 1 / (n : ℝ)))),
      testPower (φ n) (obsMeasure z₀ (σ₀ n j) n) ≤ δ := by
  let W : ℕ → ℝ := fun n ↦ R * h n
  have hW_pos : ∀ᶠ n in atTop, 0 < W n := hh_pos.mono fun _ hh ↦ mul_pos hR hh
  have hW_lim : Tendsto W atTop (𝓝 0) := by simpa [mul_zero] using hh_lim.const_mul R
  obtain ⟨hN_ge, hpack⟩ := intervalPack_bounds hJ₁₂ hJ_sub hW_pos hW_lim hnW
  let N : ℕ → ℕ := fun n ↦ Nat.floor ((J₂ - J₁) / (2 * (W n + 1 / (n : ℝ))))
  let t : (n : ℕ) → ℕ → ℝ := fun n j ↦ J₁ + (2 * (j : ℝ) + 1) * (W n + 1 / (n : ℝ))
  let σ : (n : ℕ) → Fin (N n) → ℝ → ℝ := fun n j ↦ σ₀ n j.1
  have h_indep : ∀ᶠ n in atTop,
      iIndepFun (fun j z ↦ likRatio (σ n j) n z) (obsMeasure z₀ (fun _ ↦ 1) n) := by
    filter_upwards [eventually_ge_atTop 2, hW_pos, hσ_supp] with n hn hW hsupp
    exact iIndepFun_likRatio_of_intervalSupport (J₁ := J₁) (by omega) hW (σ n)
      fun j s hs ↦ hsupp j.1 j.2 s hs
  let C₀ : ℝ := -Real.log ((J₂ - J₁) / (8 * R * (A / L) ^ (1 / β)))
  let B : ℕ → ℝ := fun n ↦ ε n * (C₀ - Real.log (b n) / (2 * β + 1)) +
    (ε n / (2 * β + 1)) * Real.log (Real.log (n : ℝ)) -
    (ε n / (2 * β + 1)) * Real.log (n : ℝ) +
    (ε n * (1 + ε n) + 2 * (ε n) ^ 3 * M_u n) * (1 + r₂ n) ^ 2 * (1 - ε n) ^ 2 *
      Real.log (n : ℝ) / ((2 * β + 1) * b n)
  have hev : ∀ᶠ n in atTop, (∀ j : Fin (N n),
      Integrable (fun z ↦ (likRatio (σ n j) n z) ^ (1 + ε n)) (obsMeasure z₀ (fun _ ↦ 1) n)) ∧
      (∀ j : Fin (N n), Real.log ((N n : ℝ) ^ (-ε n) *
        ∫ z, (likRatio (σ n j) n z) ^ (1 + ε n) ∂(obsMeasure z₀ (fun _ ↦ 1) n)) ≤ B n) := by
    filter_upwards [eventually_ge_atTop 2, hN_ge, hpack, hσ_valid, hσ2_bd, hsq_bd, hMu_nn,
      (by simpa [mul_zero] using hε_lim.mul hMu_lim :
        Tendsto (fun n ↦ ε n * M_u n) atTop (𝓝 0)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn ⟨hN1, hNge⟩ hp hv h2 hsq hMn hsmall
    have hall (j : Fin (N n)) := log_inv_rpow_N_mul_moment_le (z₀ := z₀) (t := t n j.1)
      (M_u := M_u n) (r₂ := r₂ n) (h := h n) (ψ := ψ) (σ := σ n j) hβ0 hL hA hR hJ₁₂ (hε_pos n)
      (hb_pos n) hMn hn hN1 hsmall hψ_cont hψ_supp hψ_L2 hA_eq (hh_eq n) (hv j.1 j.2)
      (h2 j.1 j.2) (hsq j.1 j.2) (hp j.1 j.2).1 hNge
    exact ⟨fun j ↦ (hall j).1, fun j ↦ (hall j).2⟩
  let η : ℝ := δ - α; have hη : 0 < η := sub_pos.mpr hαδ
  let δ₀ : ℝ := (min (η / 2) 1) ^ 2
  have hδ₀_pos : 0 < δ₀ := sq_pos_of_pos (lt_min (half_pos hη) zero_lt_one)
  have hsqrt_le : √δ₀ ≤ η / 2 :=
    (Real.sqrt_sq (le_min (half_pos hη).le zero_le_one)).trans_le (min_le_left _ _)
  have hB_lim := tendsto_lowerBound_exponent_atBot hβ0 (C₀ := C₀) hε_pos hε_lim hε_log
    hb_lim hb_rate hMu_lim hr2_rate
  have h_err_lim : Tendsto (fun n : ℕ ↦ 2 * δ₀ ^ (-ε n) * Real.exp (B n)) atTop (𝓝 0) := by
    simpa [neg_zero, Real.rpow_zero, mul_zero] using (((tendsto_const_nhds.rpow hε_lim.neg
      (Or.inl hδ₀_pos.ne')).const_mul 2).mul (Real.tendsto_exp_atBot.comp hB_lim))
  filter_upwards [hN_ge, hσ_valid, h_indep, hev,
    h_err_lim.eventually (Iic_mem_nhds (half_pos hη))] with n ⟨hNn, _⟩ hv hind ⟨hmom, hlog⟩ herr
  let P₀ := obsMeasure z₀ (fun _ ↦ 1) n; have hval (j : Fin (N n)) := hv j.1 j.2
  let Lr : Fin (N n) → (Fin (n + 1) → ℝ) → ℝ := fun j z ↦ likRatio (σ n j) n z
  have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hNn
  have h_mom_le (j : Fin (N n)) :
      (N n : ℝ) ^ (-ε n) * ∫ z, (Lr j z) ^ (1 + ε n) ∂P₀ ≤ Real.exp (B n) :=
    (Real.exp_log (mul_pos (Real.rpow_pos_of_pos hN_pos _) (lt_of_lt_of_le zero_lt_one
      (one_le_integral_likRatio_rpow z₀ (hval j) (hε_pos n).le
        (hmom j))))).symm.trans_le (Real.exp_le_exp.mpr (hlog j))
  have h_br := brutsche_rohde_prop8_1 hNn hind (fun j ↦ measurable_likRatio (σ n j) n)
    (fun j z ↦ likRatio_nonneg (σ n j) n z) (fun j ↦ integrable_likRatio z₀ (hval j) n)
    (fun j ↦ integral_likRatio_one z₀ (hval j) n) hδ₀_pos (hε_pos n) hmom
  have h_sum_mom : 2 * δ₀ ^ (-ε n) * (N n : ℝ) ^ (-(1 + ε n)) *
      ∑ j : Fin (N n), ∫ z, (Lr j z) ^ (1 + ε n) ∂P₀ ≤ η / 2 := by
    have h1 : (N n : ℝ) ^ (-(1 + ε n)) * ∑ j : Fin (N n), ∫ z, (Lr j z) ^ (1 + ε n) ∂P₀ ≤
        Real.exp (B n) := by
      rw [neg_add, Real.rpow_add hN_pos, Real.rpow_neg_one, mul_assoc, Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h_mom_le j)
        (by positivity)).trans_eq (by simp [hN_pos.ne'])
    rw [mul_assoc (2 * δ₀ ^ (-ε n))]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * δ₀ ^ (-ε n))).trans herr
  have h_int_j (j : Fin (N n)) : Integrable (fun z ↦ φ n z * Lr j z) P₀ :=
    (integrable_likRatio z₀ (hval j) n).bdd_mul (hφ n).measurable.aestronglyMeasurable
      (ae_of_all P₀ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφ n).nonneg z)]; exact (hφ n).le_one z)
  have h_sum_int : Integrable (fun z ↦ (1 / (N n : ℝ)) * ∑ j : Fin (N n), φ n z * Lr j z) P₀ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ h_int_j j).const_mul _
  have h_pt_id (z) : (1 / (N n : ℝ)) * ∑ j : Fin (N n), φ n z * Lr j z - φ n z =
      φ n z * ((1 / (N n : ℝ)) * ∑ j : Fin (N n), Lr j z - 1) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_avg_diff : (1 / (N n : ℝ)) * ∑ j : Fin (N n), testPower (φ n) (obsMeasure z₀ (σ n j) n) -
      testPower (φ n) P₀ ≤ ∫ z, |(1 / (N n : ℝ)) * ∑ j : Fin (N n), Lr j z - 1| ∂P₀ := by
    have hpow (j : Fin (N n)) :
        testPower (φ n) (obsMeasure z₀ (σ n j) n) = ∫ z, φ n z * Lr j z ∂P₀ := by
      rw [obsMeasure_eq_withDensity_likRatio z₀ (hval j) n, testPower_withDensity_ofReal _
        (measurable_likRatio (σ n j) n) (likRatio_nonneg (σ n j) n)]
    have heq_int : (1 / (N n : ℝ)) * ∑ j : Fin (N n), testPower (φ n) (obsMeasure z₀ (σ n j) n) -
        testPower (φ n) P₀ = ∫ z, φ n z * ((1 / (N n : ℝ)) * ∑ j : Fin (N n), Lr j z - 1) ∂P₀ := by
      simp_rw [hpow, testPower_def]; rw [← integral_finsetSum Finset.univ fun j _ ↦ h_int_j j,
        ← integral_const_mul, ← integral_sub h_sum_int ((hφ n).integrable P₀)]
      exact integral_congr_ae (ae_of_all P₀ h_pt_id)
    rw [heq_int]; refine integral_mono
      ((h_sum_int.sub ((hφ n).integrable P₀)).congr (ae_of_all P₀ h_pt_id))
      ((((integrable_finsetSum Finset.univ fun j _ ↦ integrable_likRatio z₀ (hval j) n).const_mul
        (1 / (N n : ℝ))).sub (integrable_const 1)).abs) fun z ↦
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_of_nonneg ((hφ n).nonneg z)]) |>.trans
        (mul_le_of_le_one_left (abs_nonneg _) ((hφ n).le_one z))
  have h_avg_le : (1 / (N n : ℝ)) * ∑ j : Fin (N n),
      testPower (φ n) (obsMeasure z₀ (σ n j) n) ≤ δ := by linarith [h_level n 1 one_pos]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin (N n) ↦ testPower (φ n) (obsMeasure z₀ (σ n j) n)) ⟨⟨0, hNn⟩, Finset.mem_univ _⟩
  have hj₀_le : testPower (φ n) (obsMeasure z₀ (σ n j₀) n) ≤
      (1 / (N n : ℝ)) * ∑ j : Fin (N n), testPower (φ n) (obsMeasure z₀ (σ n j) n) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hN_pos]
    have hsum_le : (N n : ℝ) * testPower (φ n) (obsMeasure z₀ (σ n j₀) n) ≤
        ∑ j : Fin (N n), testPower (φ n) (obsMeasure z₀ (σ n j) n) := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (N n)))) fun j _ ↦
          hj₀ j (Finset.mem_univ j)
    linarith
  exact ⟨j₀.1, j₀.2, hj₀_le.trans h_avg_le⟩

private lemma lowerBound_case_le_one {β L α z₀ J₁ J₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 < L) (_ : α ∈ Ioo (0 : ℝ) 1) (hJ₁₂ : J₁ < J₂) (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1)
    {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} (hφ : ∀ n, IsRandomizedTest (φ n))
    (h_level : ∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) {δ : ℝ} (hαδ : α < δ) :
    ∀ᶠ n in atTop, ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
      (1 - ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      testPower (φ n) (obsMeasure z₀ σ n) ≤ δ := by
  obtain ⟨b_sol, _, hb_lim, hb_rate, n₁, hn₁⟩ := hypotheses_solution hβ0 hL hJ₁₂ hJ_sub hε_lim
  obtain ⟨n_b, hn_b⟩ := eventually_atTop.mp (hb_lim.eventually
    (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  let b' : ℕ → ℝ := fun n ↦ if n_b ≤ n then b_sol n else 1
  have hb'_mem (n : ℕ) : b' n ∈ Icc (1 / 2 : ℝ) 2 := by
    dsimp [b']; split_ifs with h <;> [exact hn_b n h; norm_num]
  have hb'_pos (n : ℕ) : 0 < b' n := lt_of_lt_of_le (by norm_num) (hb'_mem n).1
  obtain ⟨n₂, hn₂⟩ := hypotheses_holder_center hβ0 hβ1 hL (by norm_num : (0 : ℝ) < 1 / 2)
    hb'_mem hε_pos hε_lim hε_log hJ₁₂ hJ_sub
  let W : ℕ → ℝ := fun n ↦ lowerBandwidth β L (b' n) n
  have hW_pos : ∀ᶠ n in atTop, 0 < W n :=
    (eventually_ge_atTop 2).mono fun n hn ↦ lowerBandwidth_pos hβ0 hL (hb'_pos n) hn
  have hbw_eq (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
      lowerBandwidth β L c n = ((optConst β L / L) ^ (1 / β) * c ^ (-1 / (2 * β + 1))) *
        (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1)) := by
    rw [lowerBandwidth_mul_rpow hc hn, lowerBandwidth_def, one_mul]; ring
  have hW_lim : Tendsto W atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (((by simpa [mul_zero] using (tendsto_rpow_log_div_nat
        (by positivity : 0 < 1 / (2 * β + 1))).const_mul _ :
        Tendsto (fun n : ℕ ↦ ((optConst β L / L) ^ (1 / β) * (1 / 2 : ℝ) ^ (-1 / (2 * β + 1))) *
          (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1))) atTop (𝓝 0))).congr'
        ((eventually_ge_atTop 2).mono fun n hn ↦ (hbw_eq _ (by norm_num) hn).symm))
      (hW_pos.mono fun _ h ↦ h.le) ((eventually_ge_atTop 2).mono fun n hn ↦
        lowerBandwidth_anti_b hβ0 hL (by norm_num) (hb'_mem n).1 hn)
  have hnW : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (1 * W n) := by
    have hc₀ : 0 < (optConst β L / L) ^ (1 / β) * (2 : ℝ) ^ (-1 / (2 * β + 1)) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos (optConst_pos hβ0 hL) hL) _)
        (Real.rpow_pos_of_pos two_pos _)
    filter_upwards [eventually_ge_atTop 2, eventually_one_le_nat_mul_rpow hβ0 hc₀] with n hn h1
    have hle := lowerBandwidth_anti_b hβ0 hL (hb'_pos n) (hb'_mem n).2 hn
    rw [hbw_eq 2 two_pos hn] at hle
    simpa [one_mul] using h1.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  let N : ℕ → ℕ := fun n ↦ Nat.floor ((J₂ - J₁) / (2 * (1 * W n + 1 / (n : ℝ))))
  let t : (n : ℕ) → ℕ → ℝ := fun n j ↦ J₁ + (2 * (j : ℝ) + 1) * (1 * W n + 1 / (n : ℝ))
  let σ₀ : (n : ℕ) → ℕ → ℝ → ℝ := fun n j ↦ lowerHypSigma β L (ε n) (W n) (t n j)
  have h_holder : ∀ n ≥ n₂, ∀ j < N n, IsValidVolatility (σ₀ n j) ∧
      (fun s ↦ (σ₀ n j s) ^ 2 / unitL2Sq (σ₀ n j)) ∈ HolderClass β L := fun n hn j hj ↦
    let hc := hn₂ n hn j (by simpa [N, lowerCount_def] using hj)
    ⟨by simpa [W, σ₀, t, lowerCenter_def] using hc.2.1,
      by simpa [W, σ₀, t, lowerCenter_def] using hc.2.2.1⟩
  let a : ℕ → ℝ := fun n ↦ (L / 2) * (1 - ε n) * (W n) ^ β
  let M_u : ℕ → ℝ := fun n ↦ a n * (2 + a n); let r₂ : ℕ → ℝ := fun n ↦ a n / 2
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa [Real.zero_rpow hβ0.ne', sub_zero, mul_one, mul_zero] using
      ((tendsto_const_nhds.sub hε_lim).const_mul (L / 2)).mul
        (hW_lim.rpow_const (p := β) (Or.inr hβ0.le))
  have hW_eps_lim : Tendsto (fun n : ℕ ↦ (W n) ^ β / ε n) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ ((lowerBandwidth β L (1 / 2) n) ^ β) ^ 2 / (ε n) ^ 2)
        atTop (𝓝 0) :=
      (((tendsto_mul_inv_self_log_mul_rpow hβ0 hL (by norm_num : (0 : ℝ) < 1 / 2)).mul
        (tendsto_lowerBandwidth_rpow_zero hβ0 hL (by norm_num : (0 : ℝ) < 1 / 2))).div_atTop
        hε_log).congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
          have hlog := log_nat_pos hn; dsimp only; rw [sq]; field_simp [hlog.ne', (hε_pos n).ne'])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Real.sqrt_zero] using hsq.sqrt)
      ((eventually_ge_atTop 2).mono fun n hn ↦ div_nonneg
        (Real.rpow_nonneg (lowerBandwidth_pos hβ0 hL (hb'_pos n) hn).le β) (hε_pos n).le)
      ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hbw := lowerBandwidth_anti_b hβ0 hL (by norm_num) (hb'_mem n).1 hn
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg
      (lowerBandwidth_pos hβ0 hL (by norm_num) hn).le β), Real.sqrt_sq (hε_pos n).le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow
      (lowerBandwidth_pos hβ0 hL (hb'_pos n) hn).le (by simpa [one_div] using hbw) hβ0.le)
      (hε_pos n).le
  have hA_eq : (optConst β L) ^ ((2 * β + 1) / β) =
      4 * L ^ (1 / β) / ((2 * β + 1) * realL2Sq (optKernel β)) := by
    rw [optConst_def, ← Real.rpow_mul (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL _))
      (mul_pos (by linarith) (realL2Sq_optKernel_pos hβ0))).le,
      show (β / (2 * β + 1)) * ((2 * β + 1) / β) = 1 by
        field_simp [hβ0.ne', (by linarith : 2 * β + 1 ≠ 0)], Real.rpow_one]
  have ha_nn_ev : ∀ᶠ n in atTop, 0 ≤ a n :=
    (hW_pos.and (hε_lim.eventually (Iic_mem_nhds zero_lt_one))).mono fun _ ⟨hW, hε1⟩ ↦
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hW.le β)
  have h_supp : ∀ᶠ n in atTop, ∀ j < N n,
      ∀ s ∉ Icc (t n j - 1 * W n) (t n j + 1 * W n), σ₀ n j s = 1 :=
    hW_pos.mono fun n hW j _ s hs ↦ by
      dsimp [σ₀]; rw [lowerHypSigma_def, optKernel_eq_zero_of_one_lt ?_, mul_zero, add_zero]
      rw [abs_div, abs_of_pos hW, lt_div_iff₀ hW, one_mul]; by_contra hle; push Not at hle
      exact hs (abs_le.mp hle |> fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hσ2_bd : ∀ᶠ n in atTop, ∀ j < N n, ∀ s ∈ Ioc (0 : ℝ) 1,
      1 ≤ (σ₀ n j s) ^ 2 ∧ (σ₀ n j s) ^ 2 ≤ 1 + M_u n :=
    ha_nn_ev.mono fun n ha_nn j _ s _ ↦ by
      have hsq : (σ₀ n j s) ^ 2 = 1 + 2 * (a n * optKernel β ((s - t n j) / W n)) +
          (a n * optKernel β ((s - t n j) / W n)) ^ 2 := by
        dsimp [σ₀]; rw [lowerHypSigma_def]; dsimp [a]; ring
      have h2 : (a n * optKernel β ((s - t n j) / W n)) ^ 2 ≤ (a n) ^ 2 := pow_le_pow_left₀
        (mul_nonneg ha_nn (optKernel_nonneg hβ0.le))
        (mul_le_of_le_one_right ha_nn (optKernel_le_one β _)) 2
      rw [hsq]; dsimp [M_u]
      exact ⟨by nlinarith [optKernel_nonneg hβ0.le (x := (s - t n j) / W n)],
        by nlinarith [optKernel_le_one β ((s - t n j) / W n)]⟩
  have hsq_bd : ∀ᶠ n in atTop, ∀ j < N n, ∀ s ∈ Ioc (0 : ℝ) 1,
      ((σ₀ n j s) ^ 2 - 1) ^ 2 ≤ L ^ 2 * (1 - ε n) ^ 2 * (W n) ^ (2 * β) * (1 + r₂ n) ^ 2 *
        (psiScale (optKernel β) (t n j) (W n) s) ^ 2 :=
    (ha_nn_ev.and hW_pos).mono fun n ⟨_, hW⟩ j _ s _ ↦ by
      have hsq : ((σ₀ n j s) ^ 2 - 1) ^ 2 = 4 * (a n) ^ 2 *
          (1 + r₂ n * optKernel β ((s - t n j) / W n)) ^ 2 *
          (psiScale (optKernel β) (t n j) (W n) s) ^ 2 := by
        dsimp [σ₀]; rw [lowerHypSigma_def, psiScale_def]; dsimp [a, r₂]; ring
      have hr0 : 0 ≤ r₂ n := by dsimp [r₂]; positivity
      have hr_le : (1 + r₂ n * optKernel β ((s - t n j) / W n)) ^ 2 ≤ (1 + r₂ n) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith [optKernel_nonneg hβ0.le (x := (s - t n j) / W n)])
          (by nlinarith [optKernel_le_one β ((s - t n j) / W n)]) 2
      rw [hsq]; refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity))
        (sq_nonneg _)).trans_eq (by dsimp [a]; rw [rpow_two_mul hW.le β]; ring)
  have hr2_rate : Tendsto (fun n ↦ r₂ n / ε n) atTop (𝓝 0) :=
    ((by simpa [mul_zero] using ((tendsto_const_nhds.sub hε_lim).const_mul (L / 4)).mul hW_eps_lim :
      Tendsto (fun n ↦ (L / 4) * (1 - ε n) * ((W n) ^ β / ε n)) atTop (𝓝 0))).congr
      fun n ↦ by dsimp [r₂, a]; ring
  have halt := eventually_exists_packed_alt hβ0 hL (optConst_pos hβ0 hL) one_pos hJ₁₂ hJ_sub hαδ
    hφ h_level (continuous_optKernel hβ0) (support_optKernel_subset β) (realL2Sq_optKernel_pos hβ0)
    hA_eq hε_pos hε_lim hε_log hb'_pos
    (hb_lim.congr' ((eventually_ge_atTop n_b).mono fun n hn ↦ by simp [b', hn]))
    (hb_rate.congr' ((eventually_ge_atTop n_b).mono fun n hn ↦ by simp [b', hn]))
    (ha_nn_ev.mono fun n h ↦ by dsimp [M_u]; positivity)
    (by simpa [mul_zero] using ha_lim.mul (tendsto_const_nhds.add ha_lim)) hr2_rate
    (fun n ↦ by dsimp [W]; rw [lowerBandwidth_def]) hW_pos hW_lim hnW
    ((eventually_ge_atTop n₂).mono fun n hn j hj ↦ (h_holder n hn j hj).1) h_supp hσ2_bd hsq_bd
  filter_upwards [eventually_ge_atTop (max n₁ (max n₂ n_b)), halt] with n hn ⟨j, hj, hpow⟩
  have hW_eq : W n = lowerBandwidth β L (b_sol n) n := by
    simp [W, b', le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)]
  have hc := h_holder n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) j hj
  have hs := hn₁ n (le_trans (le_max_left _ _) hn) j (by simpa [N, hW_eq, lowerCount_def] using hj)
  exact ⟨σ₀ n j, hc.1, hc.2, by simpa [σ₀, t, W, hW_eq, lowerCenter_def] using hs.2, hpow⟩

private lemma lowerBound_case_gt_one {β L : ℝ} (hβ : 1 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ {α z₀ J₁ J₂ : ℝ}, α ∈ Ioo (0 : ℝ) 1 → J₁ < J₂ → Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1 →
      ∀ {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ}, (∀ n, IsRandomizedTest (φ n)) →
      (∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α) →
      ∀ {ε : ℕ → ℝ}, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop →
      ∀ δ > α, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
        (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
        testPower (φ n) (obsMeasure z₀ σ n) ≤ δ := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨ψ, R, hR_pos, hψ_nn, hψ_le1, hψ0, hψ_supp, hψ_mem, _, hψ_L2_pos⟩ :=
    exists_smooth_holderKernel hβ0
  let k : ℕ := strictFloor β
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
    absurd ((strictFloor_eq_zero_iff hβ0).mp h0) (not_le.mpr hβ)
  have hψ_cd : ContDiff ℝ k ψ := (mem_holderClass_iff.mp hψ_mem).1
  have hψ_hold := (mem_holderClass_iff.mp hψ_mem).2
  let c : ℝ := (L ^ (1 / β) / ((2 * β + 1) * realL2Sq ψ)) ^ (β / (2 * β + 1))
  let A : ℝ := (4 * L ^ (1 / β) / ((2 * β + 1) * realL2Sq ψ)) ^ (β / (2 * β + 1))
  have hc_pos : 0 < c := by positivity
  have hA_pos : 0 < A := by positivity
  have hA_eq : A ^ ((2 * β + 1) / β) = 4 * L ^ (1 / β) / ((2 * β + 1) * realL2Sq ψ) := by
    rw [← Real.rpow_mul (by positivity), show (β / (2 * β + 1)) * ((2 * β + 1) / β) = 1 by
      field_simp [hβ0.ne', (by linarith : 2 * β + 1 ≠ 0)], Real.rpow_one]
  have hA_c : A = 4 ^ (β / (2 * β + 1)) * c := by
    dsimp [A, c]; rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  refine ⟨c, hc_pos, fun {α z₀ J₁ J₂} _ hJ₁₂ hJ_sub {φ} hφ h_level {ε} hε_pos hε_lim hε_log
      δ hαδ ↦ ?_⟩
  let h : ℕ → ℝ := fun n ↦ (A / L) ^ (1 / β) * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1))
  let W : ℕ → ℝ := fun n ↦ R * h n
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := (eventually_ge_atTop 2).mono fun n hn ↦
    mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos (log_nat_pos hn) (by positivity)) _)
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_log_div_nat
      (by positivity : 0 < 1 / (2 * β + 1))).const_mul ((A / L) ^ (1 / β))
  have hW_pos : ∀ᶠ n in atTop, 0 < W n := hh_pos.mono fun _ hh ↦ mul_pos hR_pos hh
  have hW_lim : Tendsto W atTop (𝓝 0) := by simpa [mul_zero] using hh_lim.const_mul R
  have hnW : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * W n :=
    (eventually_one_le_nat_mul_rpow hβ0 (mul_pos hR_pos
      (Real.rpow_pos_of_pos (div_pos hA_pos hL) _))).mono fun n h1 ↦ by
        simpa [W, h, mul_assoc] using h1
  obtain ⟨_, hpack⟩ := intervalPack_bounds hJ₁₂ hJ_sub hW_pos hW_lim hnW
  let N : ℕ → ℕ := fun n ↦ Nat.floor ((J₂ - J₁) / (2 * (W n + 1 / (n : ℝ))))
  let t : (n : ℕ) → ℕ → ℝ := fun n j ↦ J₁ + (2 * (j : ℝ) + 1) * (W n + 1 / (n : ℝ))
  let σ₀ : (n : ℕ) → ℕ → ℝ → ℝ := fun n j s ↦
    √(1 + L * (1 - ε n) * (h n) ^ β * ψ ((s - t n j) / h n))
  have hσ_props : ∀ᶠ n in atTop, ∀ j < N n, IsValidVolatility (σ₀ n j) ∧
      (fun s ↦ (σ₀ n j s) ^ 2 / unitL2Sq (σ₀ n j)) ∈ HolderClass β L ∧
      (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) (σ₀ n j) := by
    let κ : ℝ := (4 : ℝ) ^ (β / (2 * β + 1))
    have hκ : 1 < κ := Real.one_lt_rpow (by norm_num) (by positivity)
    have hh1_lim : Tendsto (fun n ↦ (h n) ^ (β + 1)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (by positivity : (β + 1 : ℝ) ≠ 0)] using
        hh_lim.rpow_const (p := β + 1) (Or.inr (by positivity))
    have hgap_lim : Tendsto (fun n ↦ (κ * h n + L * (h n) ^ (β + 1)) * ∫ x, ψ x) atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using
        ((hh_lim.const_mul κ).add (hh1_lim.const_mul L)).mul tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 2, hh_pos, hpack,
      hε_lim.eventually (Iic_mem_nhds zero_lt_one),
      hgap_lim.eventually (Iic_mem_nhds (sub_pos.mpr hκ))] with n hn hh hp hε1 hgap j hj
    have harg_nn (s) : 0 ≤ L * (1 - ε n) * (h n) ^ β * ψ ((s - t n j) / h n) :=
      mul_nonneg (mul_nonneg (mul_nonneg hL.le (sub_nonneg.mpr hε1))
        (Real.rpow_nonneg hh.le _)) (hψ_nn _)
    have hσ_sq (s) : (σ₀ n j s) ^ 2 = 1 + L * (1 - ε n) * (h n) ^ β * ψ ((s - t n j) / h n) :=
      Real.sq_sqrt (by linarith [harg_nn s])
    have hσ_cont : Continuous (σ₀ n j) := (continuous_const.add (continuous_const.mul
      (hψ_cd.continuous.comp ((continuous_id.sub continuous_const).div_const _)))).sqrt
    have hvalid : IsValidVolatility (σ₀ n j) := isValidVolatility_iff.mpr ⟨hσ_cont.measurable,
      fun s _ ↦ Real.sqrt_pos.mpr (by linarith [harg_nn s]), (hσ_cont.pow 2).integrableOn_Ioc⟩
    have hU_ge1 : 1 ≤ unitL2Sq (σ₀ n j) :=
      one_le_unitL2Sq hvalid fun s _ ↦ by rw [hσ_sq]; linarith [harg_nn s]
    have hU_pos : 0 < unitL2Sq (σ₀ n j) := lt_of_lt_of_le zero_lt_one hU_ge1
    let U := unitL2Sq (σ₀ n j); let cm := U⁻¹ * L * (1 - ε n) * (h n) ^ β
    have hhold : (fun s ↦ (σ₀ n j s) ^ 2 / U) ∈ HolderClass β L := by
      let f : ℝ → ℝ := fun s ↦ U⁻¹ + cm * (fun u ↦ ψ ((h n)⁻¹ * u)) (s - t n j)
      have heq : (fun s ↦ (σ₀ n j s) ^ 2 / U) = f := by
        ext s; rw [hσ_sq]; simp_rw [div_eq_inv_mul]; dsimp [f, cm]; ring
      rw [mem_holderClass_iff, heq]; refine ⟨contDiff_const.add (contDiff_const.mul
        ((hψ_cd.comp (contDiff_const.mul contDiff_id)).comp
          (contDiff_id.sub contDiff_const))), holderWith_of_dist_le hL.le
            (sub_strictFloor_pos hβ0).le fun x y ↦ ?_⟩
      have hderiv (z) :
          iteratedDeriv k f z = cm * (h n)⁻¹ ^ k * iteratedDeriv k ψ ((z - t n j) / h n) := by
        dsimp [f]; rw [iteratedDeriv_const_add hk_pos, iteratedDeriv_const_mul_field,
          iteratedDeriv_comp_sub_const k (fun u ↦ ψ ((h n)⁻¹ * u)) (t n j),
          iteratedDeriv_comp_const_mul hψ_cd _, div_eq_inv_mul]; ring
      have hpow : (h n) ^ β * (h n)⁻¹ ^ k * (h n)⁻¹ ^ (β - k) = 1 := by
        simp_rw [← Real.rpow_natCast (h n)⁻¹ k, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le]
        rw [← Real.rpow_add hh, ← Real.rpow_add hh, show β + -(k : ℝ) + -(β - k) = 0 by ring,
          Real.rpow_zero]
      have hk_d := hψ_hold.dist_le ((x - t n j) / h n) ((y - t n j) / h n)
      rw [Real.toNNReal_one, NNReal.coe_one, one_mul,
        Real.coe_toNNReal _ (sub_strictFloor_pos hβ0).le, Real.dist_eq, Real.dist_eq,
        show (x - t n j) / h n - (y - t n j) / h n = (h n)⁻¹ * (x - y) by ring, abs_mul,
        abs_of_pos (inv_pos.mpr hh), Real.mul_rpow (inv_pos.mpr hh).le (abs_nonneg _)] at hk_d
      rw [Real.dist_eq, Real.dist_eq, hderiv, hderiv, ← mul_sub, abs_mul,
        abs_of_nonneg (by dsimp [cm]; positivity)]
      refine (mul_le_mul_of_nonneg_left hk_d (by dsimp [cm]; positivity)).trans ?_
      rw [show cm * (h n)⁻¹ ^ k * ((h n)⁻¹ ^ (β - k) * |x - y| ^ (β - k)) =
        (U⁻¹ * L * (1 - ε n)) * ((h n) ^ β * (h n)⁻¹ ^ k * (h n)⁻¹ ^ (β - k)) *
          |x - y| ^ (β - k) by dsimp [cm]; ring, hpow, mul_one]
      have hcm : U⁻¹ * L * (1 - ε n) ≤ L :=
        (mul_le_of_le_one_right (by positivity) (by linarith [hε_pos n])).trans
          (mul_le_of_le_one_left hL.le (inv_le_one_of_one_le₀ hU_ge1))
      gcongr
    have hL_hb : L * (h n) ^ β = κ * c * rateSeq β n := by
      dsimp [h]; rw [Real.mul_rpow (Real.rpow_nonneg (div_pos hA_pos hL).le _) (by positivity),
        ← Real.rpow_mul (div_pos hA_pos hL).le, one_div_mul_cancel hβ0.ne', Real.rpow_one,
        ← Real.rpow_mul (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)),
        show (1 / (2 * β + 1)) * β = β / (2 * β + 1) by ring, ← rateSeq_def, hA_c]
      dsimp [κ]; field_simp [hL.ne']
    have hU_eq : U = 1 + L * (1 - ε n) * (h n) ^ (β + 1) * ∫ x, ψ x := by
      have hI : ∫ s in Ioc (0 : ℝ) 1, ψ ((s - t n j) / h n) = h n * ∫ x, ψ x := by
        simpa [psiScale_def, t] using
          integral_psiScale_eq (support_psiScale_subset hψ_supp hh (hp j hj).1) hh
      dsimp [U]; rw [unitL2Sq_def]; simp_rw [hσ_sq]
      have hc : Continuous fun s ↦ ψ ((s - t n j) / h n) :=
        hψ_cd.continuous.comp ((continuous_id.sub continuous_const).div_const _)
      have hi1 := integral_add
        (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := (1 : ℝ))
          measure_Ioc_lt_top.ne)
        (hc.integrableOn_Ioc.const_mul (L * (1 - ε n) * (h n) ^ β))
      rw [hi1, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, mul_one,
        integral_const_mul, hI, Real.rpow_add hh, Real.rpow_one]; ring
    have hdev_t : (1 - ε n) * c * rateSeq β n ≤ (σ₀ n j (t n j)) ^ 2 / U - 1 := by
      have hnum : (σ₀ n j (t n j)) ^ 2 - U =
          (1 - ε n) * c * rateSeq β n * (κ * (1 - h n * ∫ x, ψ x)) := by
        rw [hσ_sq, sub_self, zero_div, hψ0, mul_one, hU_eq, Real.rpow_add hh, Real.rpow_one,
          show 1 + L * (1 - ε n) * (h n) ^ β -
            (1 + L * (1 - ε n) * ((h n) ^ β * h n) * ∫ x, ψ x) =
            (1 - ε n) * (L * (h n) ^ β) * (1 - h n * ∫ x, ψ x) by ring, hL_hb]; ring
      have hκ_ge : U ≤ κ * (1 - h n * ∫ x, ψ x) := by
        rw [hU_eq]; have : L * (1 - ε n) * (h n) ^ (β + 1) * ∫ x, ψ x ≤
            L * (h n) ^ (β + 1) * ∫ x, ψ x := by
          gcongr; exact mul_le_of_le_one_right hL.le (by linarith [hε_pos n])
        linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hU_pos]
      linarith [mul_le_mul_of_nonneg_left hκ_ge (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε1)
        hc_pos.le) (rateSeq_def β n ▸ Real.rpow_nonneg (div_nonneg (Real.log_natCast_nonneg n)
          (Nat.cast_nonneg n)) _))]
    refine ⟨hvalid, hhold, hdev_t.trans ((le_abs_self _).trans
      (le_devDist_of_sq_le (M := 1 + L * (h n) ^ β) hU_pos (fun s ↦ ?_) (hp j hj).2))⟩
    rw [hσ_sq]; have h1 : (1 - ε n) * ψ ((s - t n j) / h n) ≤ 1 := by
      nlinarith [hψ_le1 ((s - t n j) / h n), hψ_nn ((s - t n j) / h n), hε_pos n, hε1]
    nlinarith [mul_nonneg hL.le (Real.rpow_nonneg hh.le β)]
  let M_u : ℕ → ℝ := fun n ↦ L * (1 - ε n) * (h n) ^ β
  have hMu_nn : ∀ᶠ n in atTop, 0 ≤ M_u n :=
    (hh_pos.and (hε_lim.eventually (Iic_mem_nhds zero_lt_one))).mono fun _ ⟨hh, hε1⟩ ↦
      mul_nonneg (mul_nonneg hL.le (sub_nonneg.mpr hε1)) (Real.rpow_nonneg hh.le _)
  have hMu_lim : Tendsto M_u atTop (𝓝 0) := by
    simpa [Real.zero_rpow hβ0.ne', sub_zero, mul_one, mul_zero] using
      ((tendsto_const_nhds.sub hε_lim).const_mul L).mul (hh_lim.rpow_const (Or.inr hβ0.le))
  have h_supp : ∀ᶠ n in atTop, ∀ j < N n,
      ∀ s ∉ Icc (t n j - R * h n) (t n j + R * h n), σ₀ n j s = 1 :=
    hh_pos.mono fun n hh j _ s hs ↦ by
      have hout : (s - t n j) / h n ∉ Icc (-R) R := fun hm ↦ hs (by
        rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at hm; exact ⟨by linarith, by linarith⟩)
      simp [σ₀, by_contra fun hne ↦ hout (hψ_supp (Function.mem_support.mpr hne))]
  have hσ2_bd : ∀ᶠ n in atTop, ∀ j < N n, ∀ s ∈ Ioc (0 : ℝ) 1,
      1 ≤ (σ₀ n j s) ^ 2 ∧ (σ₀ n j s) ^ 2 ≤ 1 + M_u n :=
    hMu_nn.mono fun n hMn j _ s _ ↦ by
      rw [Real.sq_sqrt (by linarith [mul_nonneg hMn (hψ_nn ((s - t n j) / h n))])]
      exact ⟨by nlinarith [hψ_nn ((s - t n j) / h n)], by nlinarith [hψ_le1 ((s - t n j) / h n)]⟩
  have hsq_bd : ∀ᶠ n in atTop, ∀ j < N n, ∀ s ∈ Ioc (0 : ℝ) 1,
      ((σ₀ n j s) ^ 2 - 1) ^ 2 ≤ L ^ 2 * (1 - ε n) ^ 2 * (h n) ^ (2 * β) *
        (1 + (0 : ℝ)) ^ 2 * (psiScale ψ (t n j) (h n) s) ^ 2 :=
    (hMu_nn.and hh_pos).mono fun n ⟨hMn, hh⟩ j _ s _ ↦ by
      rw [Real.sq_sqrt (by linarith [mul_nonneg hMn (hψ_nn ((s - t n j) / h n))]), psiScale_def,
        rpow_two_mul hh.le β]
      exact le_of_eq (by ring)
  have halt := eventually_exists_packed_alt hβ0 hL hA_pos hR_pos hJ₁₂ hJ_sub hαδ hφ h_level
    hψ_cd.continuous hψ_supp hψ_L2_pos hA_eq hε_pos hε_lim hε_log (fun _ ↦ one_pos)
    tendsto_const_nhds (by simp) hMu_nn hMu_lim (by simp) (fun n ↦ by simp [h]) hh_pos hh_lim hnW
    (hσ_props.mono fun _ h j hj ↦ (h j hj).1) h_supp hσ2_bd hsq_bd
  filter_upwards [hσ_props, halt] with n hsp ⟨j, hj, hpow⟩
  exact ⟨σ₀ n j, (hsp j hj).1, (hsp j hj).2.1, (hsp j hj).2.2, hpow⟩

/-- **Theorem 3.1** (`thm:lower_bound`, uniform minimax lower bound): for every `β, L > 0`, there
exists `c = c(β, L) > 0` (`c = optConst β L` when `β ≤ 1`) such that for any significance level
`α ∈ (0, 1)`, compact subinterval `[J₁, J₂] ⊂ (0, 1)` (`J₁ < J₂`), level-`α` sequence of
randomized tests `φ_n`, and `ε_n > 0` with `ε_n → 0` and `ε_n^2 log n → ∞`, for every `δ > α`
eventually there exists a valid alternative `σ` in `HolderClass β L` with separation at least
`(1 - ε_n) c rateSeq β n` whose rejection probability is at most `δ`. -/
theorem thm_lower_bound_uniform {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, (β ≤ 1 → c = optConst β L) ∧
      ∀ {α z₀ J₁ J₂ : ℝ}, α ∈ Ioo (0 : ℝ) 1 → J₁ < J₂ → Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1 →
        ∀ {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ}, (∀ n, IsRandomizedTest (φ n)) →
        (∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α) →
        ∀ {ε : ℕ → ℝ}, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop →
        ∀ δ > α, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
          (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
          testPower (φ n) (obsMeasure z₀ σ n) ≤ δ := by
  by_cases hβ1 : β ≤ 1
  · exact ⟨optConst β L, optConst_pos hβ hL, fun _ ↦ rfl, fun {α z₀ J₁ J₂} hα hJ₁₂ hJ_sub {φ} hφ
      h_level {ε} hε_pos hε_lim hε_log _ hαδ ↦
      lowerBound_case_le_one hβ hβ1 hL hα hJ₁₂ hJ_sub hφ h_level hε_pos hε_lim hε_log hαδ⟩
  · obtain ⟨c, hc_pos, hgt⟩ := lowerBound_case_gt_one (not_le.mp hβ1) hL
    exact ⟨c, hc_pos, fun h ↦ absurd h hβ1, hgt⟩

/-- **Theorem 3.1** (`thm:lower_bound`, specialized to fixed `(α, z₀, J₁, J₂, φ, ε)`). -/
theorem thm_lower_bound {β L α z₀ J₁ J₂ : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hJ₁₂ : J₁ < J₂) (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1)
    {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} (hφ : ∀ n, IsRandomizedTest (φ n))
    (h_level : ∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, (β ≤ 1 → c = optConst β L) ∧ ∀ δ > α, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ → ℝ,
      IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
      (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      testPower (φ n) (obsMeasure z₀ σ n) ≤ δ :=
  let ⟨c, hc_pos, hopt, hunif⟩ := thm_lower_bound_uniform hβ hL
  ⟨c, hc_pos, hopt, hunif hα hJ₁₂ hJ_sub hφ h_level hε_pos hε_lim hε_log⟩

/-- **Theorem 3.1** (`thm:lower_bound`, `limsup inf` formulation). -/
theorem thm_lower_bound_limsup {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, (β ≤ 1 → c = optConst β L) ∧
      ∀ {α z₀ J₁ J₂ : ℝ}, α ∈ Ioo (0 : ℝ) 1 → J₁ < J₂ → Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1 →
        ∀ {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ}, (∀ n, IsRandomizedTest (φ n)) →
        (∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α) →
        ∀ {ε : ℕ → ℝ}, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop →
        Filter.limsup (fun n : ℕ ↦ sInf {p : ℝ | ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
          (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
          p = testPower (φ n) (obsMeasure z₀ σ n)}) atTop ≤ α := by
  obtain ⟨c, hc_pos, hopt, hunif⟩ := thm_lower_bound_uniform hβ hL
  refine ⟨c, hc_pos, hopt, fun {α z₀ J₁ J₂} hα hJ₁₂ hJ_sub {φ} hφ h_level {ε} hε_pos hε_lim
      hε_log ↦ ?_⟩
  let S : ℕ → Set ℝ := fun n ↦ {p : ℝ | ∃ σ : ℝ → ℝ, IsValidVolatility σ ∧
    (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
    (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧ p = testPower (φ n) (obsMeasure z₀ σ n)}
  have hbdd (n : ℕ) : ∀ p ∈ S n, 0 ≤ p := fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ (hφ n).testPower_nonneg _
  have hev : ∀ δ > α, ∀ᶠ n in atTop, sInf (S n) ≤ δ := fun δ hδ ↦
    (hunif hα hJ₁₂ hJ_sub hφ h_level hε_pos hε_lim hε_log δ hδ).mono fun n ⟨σ, h1, h2, h3, h4⟩ ↦
      (csInf_le ⟨0, hbdd n⟩ ⟨σ, h1, h2, h3, rfl⟩).trans h4
  exact (Filter.limsup_le_iff'
    (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ Real.sInf_nonneg (hbdd n))
    (Filter.isBoundedUnder_of_eventually_le (hev (α + 1) (lt_add_one α)))).mpr hev

/-- **Theorem 3.1** (`HolderClassOn β L (Icc 0 1)` corollary). -/
theorem thm_lower_bound_holderClassOn {β L α z₀ J₁ J₂ : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hJ₁₂ : J₁ < J₂) (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1)
    {φ : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} (hφ : ∀ n, IsRandomizedTest (φ n))
    (h_level : ∀ n, ∀ c₀ : ℝ, 0 < c₀ → testPower (φ n) (obsMeasure z₀ (fun _ ↦ c₀) n) ≤ α)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, (β ≤ 1 → c = optConst β L) ∧ ∀ δ > α, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ → ℝ,
      IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) ∧
      (1 - ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ ∧
      testPower (φ n) (obsMeasure z₀ σ n) ≤ δ :=
  let ⟨c, hc_pos, hopt, hmain⟩ := thm_lower_bound hβ hL hα hJ₁₂ hJ_sub hφ h_level
    hε_pos hε_lim hε_log
  ⟨c, hc_pos, hopt, fun δ hδ ↦ (hmain δ hδ).mono fun _ ⟨σ, h1, h2, h3, h4⟩ ↦
    ⟨σ, h1, holderClass_subset_holderClassOn_Icc zero_lt_one h2, h3, h4⟩⟩

/-- Joint non-vacuity and alternative witness: `thm_lower_bound` hypotheses hold simultaneously on
`α = 1 / 2`, `z₀ = 0`, `φ n ≡ 1 / 2`, `ε n = (log (n + 2)) ^ (-1 / 4)`, `J = [1 / 4, 3 / 4]`,
and `δ = 3 / 4`, yielding concrete valid `σ ∈ HolderClass β L` alternatives. -/
theorem exists_lowerBound_alternative {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    let ε : ℕ → ℝ := fun n ↦ (Real.log ((n : ℝ) + 2)) ^ (-(1 / 4 : ℝ))
    ∃ c > 0, (β ≤ 1 → c = optConst β L) ∧ ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ → ℝ,
      IsValidVolatility σ ∧ (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
      (1 - ε n) * c * rateSeq β n ≤ devDist (Icc (1 / 4 : ℝ) (3 / 4)) σ := by
  let ε : ℕ → ℝ := fun n ↦ (Real.log ((n : ℝ) + 2)) ^ (-(1 / 4 : ℝ))
  have hlog2 (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hlog_add2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_add2
  have hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_add2).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2))
    have hlog_le : (1 / 2 : ℝ) * Real.log ((n : ℝ) + 2) ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity)
        (show (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])
      rw [Real.log_pow, Nat.cast_ofNat] at h; linarith
    have he2 : (ε n) ^ 2 = (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) := by
      dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hlog2 n).le, Nat.cast_ofNat]; norm_num
    exact calc (1 / 2 : ℝ) * (Real.log ((n : ℝ) + 2) ^ (1 / 2 : ℝ))
        = (1 / 2 : ℝ) * (Real.log ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ) + 1)) := by norm_num
      _ = (ε n) ^ 2 * ((1 / 2 : ℝ) * Real.log ((n : ℝ) + 2)) := by
          rw [Real.rpow_add (hlog2 n), Real.rpow_one, ← he2]; ring
      _ ≤ (ε n) ^ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
  obtain ⟨c, hc_pos, hopt, hmain⟩ := thm_lower_bound hβ hL (α := 1 / 2) (z₀ := 0)
    (J₁ := 1 / 4) (J₂ := 3 / 4) (by norm_num) (by norm_num)
    (fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (φ := fun _ _ ↦ 1 / 2) (fun _ ↦ isRandomizedTest_const (by norm_num))
    (fun n _ _ ↦ by rw [testPower_const, probReal_univ]; norm_num)
    (fun n ↦ Real.rpow_pos_of_pos (hlog2 n) _) hε_lim hε_log
  exact ⟨c, hc_pos, hopt, (hmain (3 / 4) (by norm_num)).mono fun _ ⟨σ, h1, h2, h3, _⟩ ↦
    ⟨σ, h1, h2, h3⟩⟩

end Papers.arxiv_2604_25668
end
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Pure-DP Statistical Query
   Release at the Conjectured Square-Root Rate", arXiv:2607.20418,
   https://arxiv.org/abs/2607.20418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Composition
public import CslibFrontier.Probability.Renyi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyLoss
import CslibFrontier.Privacy.DifferentialPrivacy.Renyi
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic tools and Appendix A lemmas for `arXiv:2607.20418`

This module provides the finite-space expectation, `L_p` norm, Hölder, Jensen, and Hoeffding
helpers together with the four supporting analytic lemmas in Appendix A (`app:elementary-proofs`)
of Jack Fitzsimons, *Pure-DP Statistical Query Release at the Conjectured Square-Root Rate*
(`arXiv:2607.20418`):

* Lemma A.1 (`lem:bounded-lr`): `bounded_lr_renyiDiv_le` and
  `bounded_lr_adaptiveComposition_renyiDiv_le`, built directly on
  `Cslib.Privacy.renyiDiv_le_of_le_mul` and
  `Cslib.Privacy.RenyiDifferentiallyPrivate.adaptiveComposition`.
* Lemma A.2 (`lem:hedge`): `hedgeUpdate`, `hedgeIterate`, and `hedge_regret_le`, built on
  `Cslib.Probability.PMF.sum_mul_exp_sub_mean_le`.
* Lemma A.3 (`lem:softmax-gap`): `softmaxProb`, `softmaxPMF`, `softmaxGap`,
  `softmax_gap_tail_le`, and `softmax_gap_l2_le`.
* Lemma A.4 (`lem:renyi-max`): `renyi_max_sum_le`.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2607_20418

section FiniteDist

variable {α β Ω : Type*}

/-- Build a `PMF` on a finite type from nonnegative real weights summing to `1`. -/
noncomputable def pmfOfReal [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp a), hsum, ENNReal.ofReal_one])

/-- Mass evaluation of `pmfOfReal`. -/
theorem pmfOfReal_apply [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) (a : α) :
    pmfOfReal p hp hsum a = ENNReal.ofReal (p a) := by
  rw [pmfOfReal]
  rfl

/-- Real-valued mass evaluation of `pmfOfReal`. -/
theorem pmfOfReal_apply_toReal [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) (a : α) :
    (pmfOfReal p hp hsum a).toReal = p a :=
  ENNReal.toReal_ofReal (hp a)

/-- Expectation of a real-valued function under a finite `PMF`. -/
noncomputable def finiteExpect [Fintype Ω] (P : PMF Ω) (G : Ω → ℝ) : ℝ :=
  ∑ ω, (P ω).toReal * G ω

/-- Expectation under `pmfOfReal p hp hsum` equals `∑ ω, p ω * G ω`. -/
theorem finiteExpect_pmfOfReal [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (G : Ω → ℝ) :
    finiteExpect (pmfOfReal p hp hsum) G = ∑ ω, p ω * G ω := by
  rw [finiteExpect]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [pmfOfReal_apply_toReal]

/-- The `L_r(P)` norm `(∑ ω, P(ω) |G(ω)|^r)^(1/r)` on a finite probability space. -/
noncomputable def finiteLpNorm [Fintype Ω] (P : PMF Ω) (r : ℝ) (G : Ω → ℝ) : ℝ :=
  (∑ ω, (P ω).toReal * |G ω| ^ r) ^ (1 / r)

/-- The `L_2(P)` norm `√(∑ ω, P(ω) G(ω)^2)` on a finite probability space. -/
noncomputable def finiteL2Norm [Fintype Ω] (P : PMF Ω) (G : Ω → ℝ) : ℝ :=
  Real.sqrt (∑ ω, (P ω).toReal * G ω ^ 2)

/-- Nonnegativity of `finiteL2Norm`. -/
theorem finiteL2Norm_nonneg [Fintype Ω] (P : PMF Ω) (G : Ω → ℝ) :
    0 ≤ finiteL2Norm P G :=
  Real.sqrt_nonneg _

/-- Square of `finiteL2Norm` equals the second moment `∑ ω, P(ω) G(ω)²`. -/
theorem finiteL2Norm_sq [Fintype Ω] (P : PMF Ω) (G : Ω → ℝ) :
    finiteL2Norm P G ^ 2 = ∑ ω, (P ω).toReal * G ω ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- Characterization of `finiteL2Norm P G ≤ B` for nonnegative `B`. -/
theorem finiteL2Norm_le_iff [Fintype Ω] (P : PMF Ω) (G : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    finiteL2Norm P G ≤ B ↔ ∑ ω, (P ω).toReal * G ω ^ 2 ≤ B ^ 2 := by
  rw [finiteL2Norm, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB, h⟩⟩

/-- Pointwise monotonicity of `finiteL2Norm` on nonnegative functions. -/
theorem finiteL2Norm_mono [Fintype Ω] (P : PMF Ω) {F G : Ω → ℝ}
    (hF : ∀ ω, 0 ≤ F ω) (hFG : ∀ ω, F ω ≤ G ω) :
    finiteL2Norm P F ≤ finiteL2Norm P G := by
  rw [finiteL2Norm, finiteL2Norm]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  have h1 := hF ω
  have h2 := hFG ω
  nlinarith

/-- Nonnegativity of `finiteLpNorm`. -/
theorem finiteLpNorm_nonneg [Fintype Ω] (P : PMF Ω) (r : ℝ) (G : Ω → ℝ) :
    0 ≤ finiteLpNorm P r G :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Explicit sum formula for `finiteLpNorm` on nonnegative functions. -/
theorem finiteLpNorm_of_nonneg [Fintype Ω] (P : PMF Ω) (r : ℝ) {G : Ω → ℝ}
    (hG : ∀ ω, 0 ≤ G ω) :
    finiteLpNorm P r G = (∑ ω, (P ω).toReal * G ω ^ r) ^ (1 / r) := by
  rw [finiteLpNorm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ by rw [abs_of_nonneg (hG ω)]

/-- Nonnegativity of `finiteExpect` for a nonnegative function. -/
theorem finiteExpect_nonneg [Fintype Ω] (P : PMF Ω) {G : Ω → ℝ} (hG : ∀ ω, 0 ≤ G ω) :
    0 ≤ finiteExpect P G :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (hG ω)

/-- Pushforward of a finite-domain `PMF` has finite support. -/
theorem finite_support_map [Finite Ω] (P : PMF Ω) (f : Ω → β) :
    (P.map f).support.Finite := by
  rw [PMF.support_map]
  exact Set.Finite.image f (Set.toFinite _)

/-- Expectation of a real score under `P.map f` equals the finite sum over `Ω` when `Ω` is
finite. -/
theorem tsum_toReal_map_mul [Fintype Ω] (P : PMF Ω) (f : Ω → β) (g : β → ℝ) :
    (∑' b, ((P.map f) b).toReal * g b) = ∑ ω, (P ω).toReal * g (f ω) := by
  classical
  have hfin : (Set.range f).Finite := Set.finite_range f
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · calc ∑ b ∈ hfin.toFinset, ((P.map f) b).toReal * g b
        = ∑ b ∈ hfin.toFinset, (∑ ω, if b = f ω then (P ω).toReal else 0) * g b := by
          refine Finset.sum_congr rfl fun b _ ↦ congrArg (· * g b) ?_
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun ω _ ↦ by
              split_ifs
              · exact P.apply_ne_top ω
              · exact ENNReal.zero_ne_top)]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ b ∈ hfin.toFinset, ∑ ω, (if b = f ω then (P ω).toReal * g b else 0) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
      _ = ∑ ω, ∑ b ∈ hfin.toFinset, (if b = f ω then (P ω).toReal * g b else 0) :=
          Finset.sum_comm
      _ = ∑ ω, (P ω).toReal * g (f ω) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.sum_ite_eq' hfin.toFinset (f ω)]
          simp
  · intro b hb
    have hnot : b ∉ Set.range f := by simpa using hb
    have hzero : (P.map f) b = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro ω
      have hne : b ≠ f ω := fun h ↦ hnot ⟨ω, h.symm⟩
      simp [hne]
    simp [hzero]

/-- Weighted discrete Hölder inequality on a finite type. -/
theorem weighted_holder_le [Fintype Ω] {p₀ f g : Ω → ℝ} {a b : ℝ}
    (hab : a.HolderConjugate b)
    (hp₀ : ∀ ω, 0 ≤ p₀ ω) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) :
    ∑ ω, p₀ ω * (f ω * g ω) ≤
      (∑ ω, p₀ ω * f ω ^ a) ^ (1 / a) * (∑ ω, p₀ ω * g ω ^ b) ^ (1 / b) := by
  have ha0 : 0 < a := hab.pos
  have hb0 : 0 < b := hab.symm.pos
  have h1 : ∑ ω, p₀ ω * (f ω * g ω) =
      ∑ ω, (p₀ ω ^ (1 / a) * f ω) * (p₀ ω ^ (1 / b) * g ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases (hp₀ ω).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (one_div_ne_zero ha0.ne'),
        Real.zero_rpow (one_div_ne_zero hb0.ne')]
      ring
    · calc p₀ ω * (f ω * g ω)
          = p₀ ω ^ (1 / a + 1 / b) * (f ω * g ω) := by
            rw [one_div, one_div, hab.inv_add_inv_eq_one, Real.rpow_one]
        _ = (p₀ ω ^ (1 / a) * p₀ ω ^ (1 / b)) * (f ω * g ω) := by
            rw [Real.rpow_add hpos]
        _ = (p₀ ω ^ (1 / a) * f ω) * (p₀ ω ^ (1 / b) * g ω) := by ring
  rw [h1]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hab
    (fun ω _ ↦ mul_nonneg (Real.rpow_nonneg (hp₀ ω) _) (hf ω))
    (fun ω _ ↦ mul_nonneg (Real.rpow_nonneg (hp₀ ω) _) (hg ω))).trans_eq ?_
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hp₀ ω) _) (hf ω),
      ← Real.rpow_mul (hp₀ ω), one_div_mul_cancel ha0.ne', Real.rpow_one]
  · congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hp₀ ω) _) (hg ω),
      ← Real.rpow_mul (hp₀ ω), one_div_mul_cancel hb0.ne', Real.rpow_one]

/-- Jensen's inequality for `x ↦ x ^ p` (`1 ≤ p`) on a finite probability distribution. -/
theorem rpow_sum_mul_le [Fintype Ω] {μ f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hμ : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1) (hf : ∀ ω, 0 ≤ f ω) :
    (∑ ω, μ ω * f ω) ^ p ≤ ∑ ω, μ ω * f ω ^ p := by
  simpa only [smul_eq_mul] using
    (convexOn_rpow hp).map_sum_le (fun ω _ ↦ hμ ω) hsum (fun ω _ ↦ hf ω)

/-- Monotonicity of finite probability-space `L_r` norms up to `L_2`: for `1 ≤ b ≤ 2`,
`‖G‖_{L_b(P)} ≤ ‖G‖_{L_2(P)}`. -/
theorem finiteLpNorm_le_finiteL2Norm [Fintype Ω] (P : PMF Ω) {b : ℝ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (G : Ω → ℝ) :
    finiteLpNorm P b G ≤ finiteL2Norm P G := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hp : 1 ≤ 2 / b := (one_le_div hb0).mpr hb2
  have h1 : (∑ ω, (P ω).toReal * |G ω| ^ b) ^ (2 / b) ≤
      ∑ ω, (P ω).toReal * (|G ω| ^ b) ^ (2 / b) :=
    rpow_sum_mul_le hp (fun _ ↦ ENNReal.toReal_nonneg)
      (Cslib.Probability.PMF.sum_toReal P) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have h2 : ∑ ω, (P ω).toReal * (|G ω| ^ b) ^ (2 / b) = ∑ ω, (P ω).toReal * G ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hb0.ne',
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [h2] at h1
  have hsum_nn : 0 ≤ ∑ ω, (P ω).toReal * |G ω| ^ b :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  rw [finiteLpNorm, finiteL2Norm, Real.sqrt_eq_rpow]
  calc (∑ ω, (P ω).toReal * |G ω| ^ b) ^ (1 / b)
      = ((∑ ω, (P ω).toReal * |G ω| ^ b) ^ (2 / b)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hsum_nn]
        congr 1
        field_simp
    _ ≤ (∑ ω, (P ω).toReal * G ω ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h1 (by positivity)

/-- `L_1 ≤ L_2` on a finite probability space for nonnegative functions. -/
theorem finiteExpect_le_finiteL2Norm [Fintype Ω] (P : PMF Ω) {G : Ω → ℝ}
    (hG : ∀ ω, 0 ≤ G ω) :
    finiteExpect P G ≤ finiteL2Norm P G := by
  have h := finiteLpNorm_le_finiteL2Norm P le_rfl (by norm_num : (1 : ℝ) ≤ 2) G
  refine le_trans ?_ h
  rw [finiteExpect, finiteLpNorm, div_one, Real.rpow_one]
  refine le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)
  rw [Real.rpow_one, abs_of_nonneg (hG ω)]

/-- Adding a nonnegative constant shifts `finiteL2Norm` by at most that constant. -/
theorem finiteL2Norm_add_const_le [Fintype Ω] (P : PMF Ω) {C : ℝ} (hC : 0 ≤ C)
    {G : Ω → ℝ} (hG : ∀ ω, 0 ≤ G ω) :
    finiteL2Norm P (fun ω ↦ C + G ω) ≤ C + finiteL2Norm P G := by
  rw [finiteL2Norm]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hC (finiteL2Norm_nonneg P G), ?_⟩
  have hexp : ∑ ω, (P ω).toReal * (C + G ω) ^ 2 =
      C ^ 2 + 2 * C * finiteExpect P G + ∑ ω, (P ω).toReal * G ω ^ 2 := by
    have hsplit : ∀ ω, (P ω).toReal * (C + G ω) ^ 2 =
        C ^ 2 * (P ω).toReal + 2 * C * ((P ω).toReal * G ω) + (P ω).toReal * G ω ^ 2 :=
      fun ω ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      Cslib.Probability.PMF.sum_toReal, mul_one, finiteExpect]
  have hsq : (finiteL2Norm P G) ^ 2 = ∑ ω, (P ω).toReal * G ω ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have h12 : finiteExpect P G ≤ finiteL2Norm P G := finiteExpect_le_finiteL2Norm P hG
  rw [hexp]
  nlinarith

/-- Square of an average is at most the average of squares (finite Cauchy–Schwarz). -/
theorem sq_avg_le_avg_sq [Fintype α] [Nonempty α] (f : α → ℝ) :
    ((∑ i, f i) / Fintype.card α) ^ 2 ≤ (∑ i, f i ^ 2) / Fintype.card α := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (∑ i, f i) / Fintype.card α
  have hnn : 0 ≤ ∑ i : α, (f i - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : α, (f i - m) ^ 2 = (∑ i, f i ^ 2) - 2 * m * (∑ i, f i) +
      (Fintype.card α : ℝ) * m ^ 2 := by
    have hpt : ∀ i : α, (f i - m) ^ 2 = f i ^ 2 - 2 * m * f i + m ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : (∑ i, f i) = (Fintype.card α : ℝ) * m := by
    dsimp only [m]
    field_simp
  rw [hexp, hm] at hnn
  rw [le_div_iff₀ hc]
  nlinarith

/-- Hoeffding's centered MGF lemma for a real-valued probability distribution on a finite type. -/
theorem hoeffding_finset_le [Fintype α] (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) (g : α → ℝ) {lo hi : ℝ} (hg : ∀ a, g a ∈ Set.Icc lo hi) (t : ℝ) :
    ∑ a, μ a * Real.exp (t * (g a - ∑ b, μ b * g b)) ≤
      Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  let q : PMF α := pmfOfReal μ hμ hsum
  have h := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le q g (fun a _ ↦ hg a) t
  simpa only [q, pmfOfReal_apply_toReal] using h

/-- Jensen's inequality for `Real.exp` on a finite probability distribution. -/
theorem exp_sum_mul_le_sum_mul_exp [Fintype α] (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) (g : α → ℝ) :
    Real.exp (∑ a, μ a * g a) ≤ ∑ a, μ a * Real.exp (g a) := by
  simpa only [smul_eq_mul] using
    convexOn_exp.map_sum_le (fun a _ ↦ hμ a) hsum (fun _ _ ↦ Set.mem_univ _)

/-- Jensen's inequality for `Real.log` on a finite probability distribution of positive numbers. -/
theorem sum_mul_log_le_log_sum_mul [Fintype α] (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) {g : α → ℝ} (hg : ∀ a, 0 < g a) :
    ∑ a, μ a * Real.log (g a) ≤ Real.log (∑ a, μ a * g a) := by
  simpa only [smul_eq_mul] using
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun a _ ↦ hμ a) hsum
      (fun a _ ↦ Set.mem_Ioi.mpr (hg a))

end FiniteDist

section BoundedLR

/-! ### Lemma A.1 (`lem:bounded-lr`): Bounded likelihood ratios and Rényi divergence -/

/-- **Lemma A.1 (single round, `lem:bounded-lr`)**: if `P, Q : PMF Ω` satisfy the two-sided
likelihood-ratio bound `e^{-a} ≤ P(ω) / Q(ω) ≤ e^a` (equivalently `P ω ≤ e^a Q ω` and
`Q ω ≤ e^a P ω`), then for every `r > 1`, `D_r(P ‖ Q) ≤ r a² / 2`. -/
theorem bounded_lr_renyiDiv_le {Ω : Type*} {P Q : PMF Ω} {a r : ℝ} (hr : 1 < r)
    (hPQ : ∀ ω, P ω ≤ ENNReal.ofReal (Real.exp a) * Q ω)
    (hQP : ∀ ω, Q ω ≤ ENNReal.ofReal (Real.exp a) * P ω) :
    Cslib.Probability.PMF.renyiDiv r P Q ≤ ENNReal.ofReal (r * a ^ 2 / 2) := by
  have ha : 0 ≤ a := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp a) := by
      calc (1 : ℝ≥0∞) = ∑' ω, P ω := P.tsum_coe.symm
        _ ≤ ∑' ω, ENNReal.ofReal (Real.exp a) * Q ω := tsum_le_tsum hPQ
        _ = ENNReal.ofReal (Real.exp a) * ∑' ω, Q ω := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (Real.exp a) := by rw [Q.tsum_coe, mul_one]
    have h2 : (1 : ℝ) ≤ Real.exp a := ENNReal.one_le_ofReal.mp h1
    exact Real.one_le_exp_iff.mp h2
  refine (Cslib.Privacy.renyiDiv_le_of_le_mul ha hr hPQ hQP).trans (ENNReal.ofReal_le_ofReal ?_)
  have htanh : Real.tanh (a / 2) ≤ a / 2 := Real.tanh_le_self (by linarith)
  nlinarith

private theorem adaptiveComposition_ite_true {R : Type*} (K L : List R → PMF R) (k : ℕ) :
    Cslib.Privacy.adaptiveComposition (fun h (b : Bool) ↦ if b then K h else L h) k true =
      Cslib.Privacy.adaptiveComposition (fun h (_ : Unit) ↦ K h) k () := by
  induction k with
  | zero => simp [Cslib.Privacy.adaptiveComposition_zero]
  | succ k ih =>
    simp only [Cslib.Privacy.adaptiveComposition_succ, ih, ↓reduceIte]

private theorem adaptiveComposition_ite_false {R : Type*} (K L : List R → PMF R) (k : ℕ) :
    Cslib.Privacy.adaptiveComposition (fun h (b : Bool) ↦ if b then K h else L h) k false =
      Cslib.Privacy.adaptiveComposition (fun h (_ : Unit) ↦ L h) k () := by
  induction k with
  | zero => simp [Cslib.Privacy.adaptiveComposition_zero]
  | succ k ih =>
    simp only [Cslib.Privacy.adaptiveComposition_succ, ih, Bool.false_eq_true, ↓reduceIte]

/-- **Lemma A.1 (adaptive composition, `lem:bounded-lr`)**: if each of `J` adaptive conditional
kernels `K h, L h : PMF R` has two-sided likelihood ratio in `[e^{-a}, e^a]` for every history
`h` of length `< J`, then the `J`-round adaptive transcripts satisfy
`D_r(P ‖ Q) ≤ J r a² / 2`. -/
theorem bounded_lr_adaptiveComposition_renyiDiv_le {R : Type*}
    (K L : List R → PMF R) (J : ℕ) {a r : ℝ} (hr : 1 < r)
    (hKL : ∀ h : List R, h.length < J → ∀ s, K h s ≤ ENNReal.ofReal (Real.exp a) * L h s)
    (hLK : ∀ h : List R, h.length < J → ∀ s, L h s ≤ ENNReal.ofReal (Real.exp a) * K h s) :
    Cslib.Probability.PMF.renyiDiv r
        (Cslib.Privacy.adaptiveComposition (fun h (_ : Unit) ↦ K h) J ())
        (Cslib.Privacy.adaptiveComposition (fun h (_ : Unit) ↦ L h) J ()) ≤
      ENNReal.ofReal (J * r * a ^ 2 / 2) := by
  let M : List R → Bool → PMF R := fun h b ↦ if b then K h else L h
  have hrdp : Cslib.Privacy.RenyiDifferentiallyPrivate (fun _ _ ↦ True)
      (Cslib.Privacy.adaptiveComposition M J) r (∑ _i ∈ Finset.range J, r * a ^ 2 / 2) := by
    refine Cslib.Privacy.RenyiDifferentiallyPrivate.adaptiveComposition hr J
      (fun _ _ ↦ by positivity) fun h hlen ↦ ?_
    refine ⟨hr, by positivity, fun b₁ b₂ _ ↦ ?_⟩
    cases b₁ <;> cases b₂
    · simp [M]
    · exact bounded_lr_renyiDiv_le hr (hLK h hlen) (hKL h hlen)
    · exact bounded_lr_renyiDiv_le hr (hKL h hlen) (hLK h hlen)
    · simp [M]
  have hsum : (∑ _i ∈ Finset.range J, r * a ^ 2 / 2) = J * r * a ^ 2 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [← adaptiveComposition_ite_true K L J, ← adaptiveComposition_ite_false K L J, ← hsum]
  exact hrdp.2.2 trivial

end BoundedLR

section Hedge

/-! ### Lemma A.2 (`lem:hedge`): Hedge regret -/

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Single Hedge multiplicative-weights update (equation (3.3)):
`μ_t(d) = μ_{t-1}(d) exp(γ s_t(d)) / ∑_z μ_{t-1}(z) exp(γ s_t(z))`. -/
noncomputable def hedgeUpdate (γ : ℝ) (μ : D → ℝ) (s : D → ℝ) (d : D) : ℝ :=
  μ d * Real.exp (γ * s d) / ∑ z, μ z * Real.exp (γ * s z)

/-- Positivity of `hedgeUpdate` when `μ` is positive. -/
theorem hedgeUpdate_pos (γ : ℝ) {μ : D → ℝ} (hμ : ∀ d, 0 < μ d) (s : D → ℝ) (d : D) :
    0 < hedgeUpdate γ μ s d :=
  div_pos (mul_pos (hμ d) (Real.exp_pos _))
    (Finset.sum_pos (fun z _ ↦ mul_pos (hμ z) (Real.exp_pos _)) Finset.univ_nonempty)

/-- `hedgeUpdate` sums to `1` when `μ` is positive. -/
theorem sum_hedgeUpdate_eq_one (γ : ℝ) {μ : D → ℝ} (hμ : ∀ d, 0 < μ d) (s : D → ℝ) :
    ∑ d, hedgeUpdate γ μ s d = 1 := by
  simp only [hedgeUpdate, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun z _ ↦ mul_pos (hμ z) (Real.exp_pos _))
    Finset.univ_nonempty).ne'

/-- Recursive Hedge trajectory starting from the uniform distribution on `D`. -/
noncomputable def hedgeIterate (γ : ℝ) (s : ℕ → D → ℝ) : ℕ → D → ℝ
  | 0 => fun _ ↦ 1 / Fintype.card D
  | t + 1 => hedgeUpdate γ (hedgeIterate γ s t) (s t)

omit [Nonempty D] in
/-- Base case of `hedgeIterate` is the uniform distribution on `D`. -/
@[simp] theorem hedgeIterate_zero (γ : ℝ) (s : ℕ → D → ℝ) (d : D) :
    hedgeIterate γ s 0 d = 1 / Fintype.card D := by
  rw [hedgeIterate]

omit [Nonempty D] in
/-- Step case of `hedgeIterate` applies `hedgeUpdate`. -/
@[simp] theorem hedgeIterate_succ (γ : ℝ) (s : ℕ → D → ℝ) (t : ℕ) (d : D) :
    hedgeIterate γ s (t + 1) d = hedgeUpdate γ (hedgeIterate γ s t) (s t) d := by
  rw [hedgeIterate]

/-- Positivity of every Hedge iterate. -/
theorem hedgeIterate_pos (γ : ℝ) (s : ℕ → D → ℝ) (t : ℕ) (d : D) :
    0 < hedgeIterate γ s t d := by
  induction t generalizing d with
  | zero =>
    rw [hedgeIterate_zero]
    have hc : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
    positivity
  | succ t ih =>
    rw [hedgeIterate_succ, hedgeUpdate]
    exact div_pos (mul_pos (ih d) (Real.exp_pos _))
      (Finset.sum_pos (fun z _ ↦ mul_pos (ih z) (Real.exp_pos _)) Finset.univ_nonempty)

/-- Every Hedge iterate sums to `1`. -/
theorem sum_hedgeIterate_eq_one (γ : ℝ) (s : ℕ → D → ℝ) (t : ℕ) :
    ∑ d, hedgeIterate γ s t d = 1 := by
  cases t with
  | zero =>
    have hc : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hedgeIterate_zero, hc]
  | succ t =>
    simp only [hedgeIterate_succ, hedgeUpdate, ← Finset.sum_div]
    have hpos : 0 < ∑ z, hedgeIterate γ s t z * Real.exp (γ * s t z) :=
      Finset.sum_pos (fun z _ ↦ mul_pos (hedgeIterate_pos γ s t z) (Real.exp_pos _))
        Finset.univ_nonempty
    exact div_self hpos.ne'

/-- Every coordinate of a Hedge iterate is at most `1`. -/
theorem hedgeIterate_le_one (γ : ℝ) (s : ℕ → D → ℝ) (t : ℕ) (d : D) :
    hedgeIterate γ s t d ≤ 1 := by
  rw [← sum_hedgeIterate_eq_one γ s t]
  exact Finset.single_le_sum (fun z _ ↦ (hedgeIterate_pos γ s t z).le) (Finset.mem_univ d)

/-- **Lemma A.2 (`lem:hedge`)**: Hedge regret bound for `[-1, 1]`-valued score functions `s_t`
and any comparator distribution `μ_*` on `D`, for all `γ > 0` (generalizing `0 < γ ≤ 1`). -/
theorem hedge_regret_le {γ : ℝ} (hγ : 0 < γ) (J : ℕ) (s : ℕ → D → ℝ)
    (hs : ∀ t < J, ∀ d, s t d ∈ Set.Icc (-1 : ℝ) 1)
    (μStar : D → ℝ) (hμStar : ∀ d, 0 ≤ μStar d) (hμStar_sum : ∑ d, μStar d = 1) :
    ∑ t ∈ Finset.range J,
        (∑ d, μStar d * s t d - ∑ d, hedgeIterate γ s t d * s t d) ≤
      Real.log (Fintype.card D) / γ + γ * J / 2 := by
  have hstep : ∀ t ∈ Finset.range J,
      γ * (∑ d, μStar d * s t d - ∑ d, hedgeIterate γ s t d * s t d) - γ ^ 2 / 2 ≤
        ∑ d, μStar d * Real.log (hedgeIterate γ s (t + 1) d) -
          ∑ d, μStar d * Real.log (hedgeIterate γ s t d) := by
    intro t ht
    have htJ : t < J := Finset.mem_range.mp ht
    set μ := hedgeIterate γ s t
    set Z := ∑ z, μ z * Real.exp (γ * s t z)
    have hμpos : ∀ d, 0 < μ d := hedgeIterate_pos γ s t
    have hμsum : ∑ d, μ d = 1 := sum_hedgeIterate_eq_one γ s t
    have hZpos : 0 < Z :=
      Finset.sum_pos (fun z _ ↦ mul_pos (hμpos z) (Real.exp_pos _)) Finset.univ_nonempty
    have hlog_step : ∑ d, μStar d * Real.log (hedgeIterate γ s (t + 1) d) -
        ∑ d, μStar d * Real.log (μ d) = γ * (∑ d, μStar d * s t d) - Real.log Z := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d, μStar d * Real.log (hedgeIterate γ s (t + 1) d) -
          μStar d * Real.log (μ d) =
          γ * (μStar d * s t d) - Real.log Z * μStar d := by
        intro d
        rw [hedgeIterate_succ, hedgeUpdate,
          Real.log_div (mul_pos (hμpos d) (Real.exp_pos _)).ne' hZpos.ne',
          Real.log_mul (hμpos d).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hμStar_sum, mul_one]
    have hhoeff := hoeffding_finset_le μ (fun d ↦ (hμpos d).le) hμsum (s t) (hs t htJ) γ
    have hZ_eq : ∑ d, μ d * Real.exp (γ * (s t d - ∑ b, μ b * s t b)) =
        Z * Real.exp (-(γ * ∑ b, μ b * s t b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hZ_eq] at hhoeff
    have hlogZ : Real.log Z ≤ γ * (∑ b, μ b * s t b) + γ ^ 2 / 2 := by
      have h1 : Real.log (Z * Real.exp (-(γ * ∑ b, μ b * s t b))) ≤
          γ ^ 2 * (1 - (-1 : ℝ)) ^ 2 / 8 := by
        calc Real.log (Z * Real.exp (-(γ * ∑ b, μ b * s t b)))
            ≤ Real.log (Real.exp (γ ^ 2 * (1 - (-1 : ℝ)) ^ 2 / 8)) :=
              Real.log_le_log (mul_pos hZpos (Real.exp_pos _)) hhoeff
          _ = γ ^ 2 * (1 - (-1 : ℝ)) ^ 2 / 8 := Real.log_exp _
      rw [Real.log_mul hZpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    rw [hlog_step]
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  have htelescope : ∑ t ∈ Finset.range J,
      (∑ d, μStar d * Real.log (hedgeIterate γ s (t + 1) d) -
        ∑ d, μStar d * Real.log (hedgeIterate γ s t d)) =
      ∑ d, μStar d * Real.log (hedgeIterate γ s J d) -
        ∑ d, μStar d * Real.log (hedgeIterate γ s 0 d) :=
    Finset.sum_range_sub (fun t ↦ ∑ d, μStar d * Real.log (hedgeIterate γ s t d)) J
  have hfinal_le : ∑ d, μStar d * Real.log (hedgeIterate γ s J d) ≤ 0 :=
    Finset.sum_nonpos fun d _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμStar d)
      (Real.log_nonpos (hedgeIterate_pos γ s J d).le (hedgeIterate_le_one γ s J d))
  have hinit_eq : ∑ d, μStar d * Real.log (hedgeIterate γ s 0 d) =
      -Real.log (Fintype.card D) := by
    have hc : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
    simp_rw [hedgeIterate_zero, one_div, Real.log_inv, mul_neg, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hμStar_sum, one_mul]
  rw [htelescope, hinit_eq, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have htotal : γ * ∑ t ∈ Finset.range J,
      (∑ d, μStar d * s t d - ∑ d, hedgeIterate γ s t d * s t d) ≤
      Real.log (Fintype.card D) + J * (γ ^ 2 / 2) := by
    linarith
  refine le_of_mul_le_mul_left ?_ hγ
  rw [mul_add, mul_div_cancel₀ _ hγ.ne']
  linarith

end Hedge

section Softmax

/-! ### Lemma A.3 (`lem:softmax-gap`): Softmax selection gap -/

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Softmax probability mass proportional to `exp(η * z i)`. -/
noncomputable def softmaxProb (η : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (η * z i) / ∑ j, Real.exp (η * z j)

/-- Positivity of `softmaxProb`. -/
theorem softmaxProb_pos (η : ℝ) (z : ι → ℝ) (i : ι) : 0 < softmaxProb η z i :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- `softmaxProb` sums to `1`. -/
theorem sum_softmaxProb_eq_one (η : ℝ) (z : ι → ℝ) : ∑ i, softmaxProb η z i = 1 := by
  simp only [softmaxProb, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

omit [Nonempty ι] in
/-- Softmax of a constant score vector is the uniform distribution `1 / |ι|`. -/
theorem softmaxProb_const (η c : ℝ) (i : ι) :
    softmaxProb η (fun _ : ι ↦ c) i = 1 / Fintype.card ι := by
  rw [softmaxProb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card ι : ℝ), div_mul_eq_div_div, div_self (Real.exp_pos _).ne']

/-- Softmax distribution as a `PMF`. -/
noncomputable def softmaxPMF (η : ℝ) (z : ι → ℝ) : PMF ι :=
  pmfOfReal (softmaxProb η z) (fun i ↦ (softmaxProb_pos η z i).le) (sum_softmaxProb_eq_one η z)

/-- Mass evaluation of `softmaxPMF`. -/
theorem softmaxPMF_apply (η : ℝ) (z : ι → ℝ) (i : ι) :
    softmaxPMF η z i = ENNReal.ofReal (softmaxProb η z i) :=
  pmfOfReal_apply _ _ _ i

/-- Real-valued mass evaluation of `softmaxPMF`. -/
theorem softmaxPMF_apply_toReal (η : ℝ) (z : ι → ℝ) (i : ι) :
    (softmaxPMF η z i).toReal = softmaxProb η z i :=
  pmfOfReal_apply_toReal _ _ _ i

/-- Likelihood-ratio bound between two softmax distributions whose score vectors differ by at
most `Δ` coordinatewise. -/
theorem softmaxPMF_le_exp_mul {η Δ : ℝ} (hη : 0 ≤ η) {z₁ z₂ : ι → ℝ}
    (hΔ : ∀ i, |z₁ i - z₂ i| ≤ Δ) (i : ι) :
    softmaxPMF η z₁ i ≤ ENNReal.ofReal (Real.exp (2 * η * Δ)) * softmaxPMF η z₂ i := by
  have hstep : softmaxProb η z₁ i ≤ Real.exp (2 * η * Δ) * softmaxProb η z₂ i := by
    rw [softmaxProb, softmaxProb]
    set Z₁ := ∑ j, Real.exp (η * z₁ j)
    set Z₂ := ∑ j, Real.exp (η * z₂ j)
    have hZ₁ : 0 < Z₁ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hZ₂ : 0 < Z₂ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hnum : Real.exp (η * z₁ i) ≤ Real.exp (η * Δ) * Real.exp (η * z₂ i) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : z₁ i - z₂ i ≤ Δ := (abs_le.mp (hΔ i)).2
      nlinarith
    have hden : Z₂ ≤ Real.exp (η * Δ) * Z₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : z₂ j - z₁ j ≤ Δ := by linarith [(abs_le.mp (hΔ j)).1]
      nlinarith
    have hsplit : Real.exp (2 * η * Δ) = Real.exp (η * Δ) * Real.exp (η * Δ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_le_iff₀ hZ₁, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hZ₂, hsplit]
    calc Real.exp (η * z₁ i) * Z₂
        ≤ (Real.exp (η * Δ) * Real.exp (η * z₂ i)) * (Real.exp (η * Δ) * Z₁) :=
          mul_le_mul hnum hden hZ₂.le (by positivity)
      _ = Real.exp (η * Δ) * Real.exp (η * Δ) * Real.exp (η * z₂ i) * Z₁ := by ring
  rw [softmaxPMF_apply, softmaxPMF_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hstep

/-- The selection gap `G(i) = max_j z_j - z_i`. -/
noncomputable def softmaxGap (z : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty z - z i

/-- Identity `z i + softmaxGap z i = max_j z_j`. -/
theorem add_softmaxGap (z : ι → ℝ) (i : ι) :
    z i + softmaxGap z i = Finset.univ.sup' Finset.univ_nonempty z := by
  rw [softmaxGap]
  ring

/-- Likelihood ratio between tilted and base softmax probabilities:
`p_{z+δ}(s) / p_z(s) = exp(η δ_s) / ∑_u p_z(u) exp(η δ_u)`. -/
theorem softmaxProb_ratio_eq (η : ℝ) (z δ : ι → ℝ) (s : ι) :
    softmaxProb η (fun u ↦ z u + δ u) s / softmaxProb η z s =
      Real.exp (η * δ s) / ∑ u, softmaxProb η z u * Real.exp (η * δ u) := by
  simp only [softmaxProb]
  set Z := ∑ j, Real.exp (η * z j)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∑ u, (Real.exp (η * z u) / Z) * Real.exp (η * δ u) =
      (∑ u, Real.exp (η * (z u + δ u))) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  rw [hsum]
  have hZ' : 0 < ∑ u, Real.exp (η * (z u + δ u)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hnum : Real.exp (η * (z s + δ s)) = Real.exp (η * z s) * Real.exp (η * δ s) := by
    rw [mul_add, Real.exp_add]
  rw [hnum]
  have hez : Real.exp (η * z s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Negative log-likelihood difference between tilted and base softmax probabilities:
`-log p_{z+δ}(s) - (-log p_z(s)) = log (∑_u p_z(u) exp(η δ_u)) - η δ_s`. -/
theorem neg_log_softmaxProb_sub_eq (η : ℝ) (z δ : ι → ℝ) (s : ι) :
    -Real.log (softmaxProb η (fun u ↦ z u + δ u) s) - (-Real.log (softmaxProb η z s)) =
      Real.log (∑ u, softmaxProb η z u * Real.exp (η * δ u)) - η * δ s := by
  have hp1 : 0 < softmaxProb η (fun u ↦ z u + δ u) s := softmaxProb_pos _ _ _
  have hp0 : 0 < softmaxProb η z s := softmaxProb_pos _ _ _
  have hsum : 0 < ∑ u, softmaxProb η z u * Real.exp (η * δ u) :=
    Finset.sum_pos (fun u _ ↦ mul_pos (softmaxProb_pos _ _ _) (Real.exp_pos _)) Finset.univ_nonempty
  have hlog := congrArg Real.log (softmaxProb_ratio_eq η z δ s)
  rw [Real.log_div hp1.ne' hp0.ne', Real.log_div (Real.exp_pos _).ne' hsum.ne',
    Real.log_exp] at hlog
  linarith

/-- Integer likelihood-ratio moment bound for a single tilted softmax step: if `δ u ∈ [-B, B]`
for all `u`, then for every natural number `r`,
`∑ u, p_z(u) (p_{z+δ}(u) / p_z(u))^r ≤ exp(r² η² B² / 2)`. -/
theorem softmaxProb_ratio_moment_le (η : ℝ) (z δ : ι → ℝ) {B : ℝ}
    (hδ : ∀ u, δ u ∈ Set.Icc (-B) B) (r : ℕ) :
    ∑ u, softmaxProb η z u *
        (softmaxProb η (fun i ↦ z i + δ i) u / softmaxProb η z u) ^ r ≤
      Real.exp ((r : ℝ) ^ 2 * η ^ 2 * B ^ 2 / 2) := by
  set μ : ι → ℝ := softmaxProb η z
  have hμ_nn : ∀ u, 0 ≤ μ u := fun u ↦ (softmaxProb_pos η z u).le
  have hμ_sum : ∑ u, μ u = 1 := sum_softmaxProb_eq_one η z
  set mean : ℝ := ∑ u, μ u * δ u
  have hden_ge : Real.exp (η * mean) ≤ ∑ u, μ u * Real.exp (η * δ u) := by
    have h := exp_sum_mul_le_sum_mul_exp μ hμ_nn hμ_sum (fun u ↦ η * δ u)
    simpa only [mean, Finset.mul_sum, mul_left_comm] using h
  have hterm : ∀ u, (softmaxProb η (fun i ↦ z i + δ i) u / μ u) ^ r ≤
      Real.exp ((r : ℝ) * η * (δ u - mean)) := by
    intro u
    rw [softmaxProb_ratio_eq]
    have hdiv : Real.exp (η * δ u) / ∑ j, μ j * Real.exp (η * δ j) ≤
        Real.exp (η * (δ u - mean)) := by
      calc Real.exp (η * δ u) / ∑ j, μ j * Real.exp (η * δ j)
          ≤ Real.exp (η * δ u) / Real.exp (η * mean) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
        _ = Real.exp (η * (δ u - mean)) := by
            rw [← Real.exp_sub]
            congr 1
            ring
    calc (Real.exp (η * δ u) / ∑ j, μ j * Real.exp (η * δ j)) ^ r
        ≤ (Real.exp (η * (δ u - mean))) ^ r :=
          pow_le_pow_left₀
            (div_nonneg (Real.exp_pos _).le
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ_nn j) (Real.exp_pos _).le)) hdiv r
      _ = Real.exp ((r : ℝ) * η * (δ u - mean)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  calc ∑ u, μ u * (softmaxProb η (fun i ↦ z i + δ i) u / μ u) ^ r
      ≤ ∑ u, μ u * Real.exp (((r : ℝ) * η) * (δ u - mean)) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hterm u) (hμ_nn u)
    _ ≤ Real.exp (((r : ℝ) * η) ^ 2 * (B - (-B)) ^ 2 / 8) :=
        hoeffding_finset_le μ hμ_nn hμ_sum δ hδ ((r : ℝ) * η)
    _ = Real.exp ((r : ℝ) ^ 2 * η ^ 2 * B ^ 2 / 2) := by
        congr 1
        ring

/-- The softmax gap is always nonnegative. -/
theorem softmaxGap_nonneg (z : ι → ℝ) (i : ι) : 0 ≤ softmaxGap z i :=
  sub_nonneg.mpr (Finset.le_sup' z (Finset.mem_univ i))

/-- Pointwise mass bound for a softmax draw in terms of its gap. -/
theorem softmaxProb_le_exp_neg_gap (η : ℝ) (z : ι → ℝ) (i : ι) :
    softmaxProb η z i ≤ Real.exp (-(η * softmaxGap z i)) := by
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hZ : Real.exp (η * z iStar) ≤ ∑ j, Real.exp (η * z j) :=
    Finset.single_le_sum (f := fun j ↦ Real.exp (η * z j)) (fun j _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ iStar)
  have hZpos : 0 < ∑ j, Real.exp (η * z j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [softmaxProb, softmaxGap, hiStar]
  calc Real.exp (η * z i) / ∑ j, Real.exp (η * z j)
      ≤ Real.exp (η * z i) / Real.exp (η * z iStar) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
    _ = Real.exp (-(η * (z iStar - z i))) := by
        rw [← Real.exp_sub]
        congr 1
        ring

/-- **Lemma A.3 (tail bound, `lem:softmax-gap`)**: `Pr(G ≥ u) ≤ K exp(-η u)`. -/
theorem softmax_gap_tail_le {η : ℝ} (hη : 0 < η) (z : ι → ℝ) (u : ℝ) :
    (softmaxPMF η z).toOuterMeasure {i | u ≤ softmaxGap z i} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.exp (-(η * u))) := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  have hterm : ∀ i : ι, {i | u ≤ softmaxGap z i}.indicator (softmaxPMF η z) i ≤
      ENNReal.ofReal (Real.exp (-(η * u))) := by
    intro i
    by_cases hi : u ≤ softmaxGap z i
    · rw [Set.indicator_of_mem (by exact hi), softmaxPMF, pmfOfReal_apply]
      refine ENNReal.ofReal_le_ofReal ((softmaxProb_le_exp_neg_gap η z i).trans ?_)
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [Set.indicator_of_notMem (by exact hi)]
      exact bot_le
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Lemma A.3 (`L_2` bound, `lem:softmax-gap`)**: `‖G‖_{L_2} ≤ 4 log(2K) / η`. -/
theorem softmax_gap_l2_le {η : ℝ} (hη : 0 < η) (z : ι → ℝ) :
    finiteL2Norm (softmaxPMF η z) (softmaxGap z) ≤
      4 * Real.log (2 * Fintype.card ι) / η := by
  classical
  have hK1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h2K : (2 : ℝ) ≤ 2 * Fintype.card ι := by linarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log (2 * Fintype.card ι) := by
    have hlog2 := Real.log_two_gt_d9
    have hmono : Real.log 2 ≤ Real.log (2 * Fintype.card ι) :=
      Real.log_le_log two_pos h2K
    linarith
  have hlog_pos : 0 < Real.log (2 * Fintype.card ι) := by linarith
  rw [finiteL2Norm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u₀ : ℝ := 2 * Real.log (2 * Fintype.card ι) / η
  have hu₀_pos : 0 < u₀ := by positivity
  have hsplit : ∀ i : ι, (softmaxPMF η z i).toReal * softmaxGap z i ^ 2 ≤
      (if softmaxGap z i ≤ u₀ then (softmaxPMF η z i).toReal * u₀ ^ 2 else 0) +
      (if u₀ < softmaxGap z i then 4 / (Fintype.card ι * η ^ 2) else 0) := by
    intro i
    rw [softmaxPMF, pmfOfReal_apply_toReal]
    set g := softmaxGap z i
    have hg : 0 ≤ g := softmaxGap_nonneg z i
    by_cases hle : g ≤ u₀
    · have hnot : ¬u₀ < g := not_lt.mpr hle
      simp only [hle, ↓reduceIte, hnot, add_zero]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hle) (softmaxProb_pos η z i).le
    · have hgt : u₀ < g := lt_of_not_ge hle
      simp only [hle, ↓reduceIte, hgt, zero_add]
      have hy : 0 ≤ η * g / 2 := by positivity
      have hexp_ge : (η * g / 2) ^ 2 / 2 ≤ Real.exp (η * g / 2) := by
        have hs := Real.sum_le_exp_of_nonneg hy 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hs
        have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        linarith [sq_nonneg (η * g / 2)]
      have hg2_exp : g ^ 2 * Real.exp (-(η * g / 2)) ≤ 8 / η ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hη)]
        nlinarith
      have htail : Real.exp (-(η * g / 2)) ≤ 1 / (2 * Fintype.card ι) := by
        calc Real.exp (-(η * g / 2))
            ≤ Real.exp (-(η * u₀ / 2)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp (-Real.log (2 * Fintype.card ι)) := by
              congr 1
              dsimp only [u₀]
              field_simp
          _ = 1 / (2 * Fintype.card ι) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      calc softmaxProb η z i * g ^ 2
          ≤ Real.exp (-(η * g)) * g ^ 2 :=
            mul_le_mul_of_nonneg_right (softmaxProb_le_exp_neg_gap η z i) (sq_nonneg g)
        _ = Real.exp (-(η * g / 2)) * (g ^ 2 * Real.exp (-(η * g / 2))) := by
            rw [mul_comm (g ^ 2), ← mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ (1 / (2 * Fintype.card ι)) * (8 / η ^ 2) :=
            mul_le_mul htail hg2_exp (by positivity) (by positivity)
        _ = 4 / (Fintype.card ι * η ^ 2) := by field_simp; ring
  have hsum_bound : ∑ i : ι, (softmaxPMF η z i).toReal * softmaxGap z i ^ 2 ≤
      u₀ ^ 2 + 4 / η ^ 2 := by
    calc ∑ i : ι, (softmaxPMF η z i).toReal * softmaxGap z i ^ 2
        ≤ ∑ i : ι,
            ((if softmaxGap z i ≤ u₀ then (softmaxPMF η z i).toReal * u₀ ^ 2 else 0) +
             (if u₀ < softmaxGap z i then 4 / (Fintype.card ι * η ^ 2) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hsplit i
      _ = (∑ i : ι, if softmaxGap z i ≤ u₀ then (softmaxPMF η z i).toReal * u₀ ^ 2 else 0) +
          (∑ i : ι, if u₀ < softmaxGap z i then 4 / (Fintype.card ι * η ^ 2) else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ i : ι, (softmaxPMF η z i).toReal * u₀ ^ 2) +
          (∑ _i : ι, 4 / (Fintype.card ι * η ^ 2)) := by
          gcongr with i _ i _
          · split_ifs
            · exact le_rfl
            · exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
          · split_ifs
            · exact le_rfl
            · positivity
      _ = u₀ ^ 2 + 4 / η ^ 2 := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hK0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
          field_simp
  refine hsum_bound.trans ?_
  dsimp only [u₀]
  rw [div_pow, div_pow, ← add_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hη)]
  nlinarith

end Softmax

section RenyiMax

/-! ### Lemma A.4 (`lem:renyi-max`): Rényi maximum -/

/-- **Lemma A.4 (`lem:renyi-max`)**: for a finite family `P : ι → PMF Ω` (`|ι| ≥ 1`) with
`D_a(P_i ‖ P_0) ≤ a A` (`a > 1`, `A ≥ 0`), and any nonnegative `G : Ω → ℝ`, with conjugate
exponent `b = a / (a - 1)`,
`∑ ω, (max_i P_i(ω)) G(ω) ≤ exp(log |ι| / a + (a - 1) A) ‖G‖_{L_b(P_0)}`. -/
theorem renyi_max_sum_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (P₀ : PMF Ω) (P : ι → PMF Ω) {a A : ℝ} (ha : 1 < a) (hA : 0 ≤ A)
    (hdiv : ∀ i, Cslib.Probability.PMF.renyiDiv a (P i) P₀ ≤ ENNReal.ofReal (a * A))
    {G : Ω → ℝ} (hG : ∀ ω, 0 ≤ G ω) :
    ∑ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (P i ω).toReal) * G ω ≤
      Real.exp (Real.log (Fintype.card ι) / a + (a - 1) * A) *
        finiteLpNorm P₀ (a / (a - 1)) G := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  set b : ℝ := a / (a - 1)
  have hab : a.HolderConjugate b := Real.holderConjugate_iff.mpr ⟨ha, by
    dsimp only [b]
    field_simp
    ring⟩
  have hmom : ∀ i, Cslib.Probability.renyiMoment a (P i) P₀ ≤
      ENNReal.ofReal (Real.exp ((a - 1) * (a * A))) := fun i ↦
    (Cslib.Probability.PMF.renyiDiv_le_ofReal_iff ha (P i) P₀ (by positivity)).mp (hdiv i)
  have hmom_ne_top : ∀ i, Cslib.Probability.renyiMoment a (P i) P₀ ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmom i)
  have hsupp : ∀ i ω, P₀ ω = 0 → P i ω = 0 := by
    intro i ω h0
    by_contra hne
    have htop : P i ω * (P i ω / P₀ ω) ^ (a - 1) = ⊤ := by
      rw [h0, ENNReal.div_zero hne, ENNReal.top_rpow_of_pos ha1, ENNReal.mul_top hne]
    have hle : (⊤ : ℝ≥0∞) ≤ Cslib.Probability.renyiMoment a (P i) P₀ :=
      htop ▸ le_tsum (fun ω ↦ P i ω * (P i ω / P₀ ω) ^ (a - 1)) ω
    exact hmom_ne_top i (top_unique hle)
  have hreal_mom : ∀ i, ∑ ω, (P₀ ω).toReal * ((P i ω).toReal / (P₀ ω).toReal) ^ a ≤
      Real.exp ((a - 1) * (a * A)) := by
    intro i
    have hterm_eq : ∀ ω, ENNReal.ofReal ((P₀ ω).toReal * ((P i ω).toReal / (P₀ ω).toReal) ^ a) =
        P i ω * (P i ω / P₀ ω) ^ (a - 1) := by
      intro ω
      by_cases h0 : P₀ ω = 0
      · simp [h0, hsupp i ω h0]
      · have hp0_pos : 0 < (P₀ ω).toReal := ENNReal.toReal_pos h0 (P₀.apply_ne_top ω)
        by_cases hp : P i ω = 0
        · simp [hp, Real.zero_rpow ha0.ne', ENNReal.zero_rpow_of_pos ha1]
        · have hpi_pos : 0 < (P i ω).toReal := ENNReal.toReal_pos hp ((P i).apply_ne_top ω)
          have hrat : (P₀ ω).toReal * ((P i ω).toReal / (P₀ ω).toReal) ^ a =
              (P i ω).toReal * ((P i ω).toReal / (P₀ ω).toReal) ^ (a - 1) := by
            rw [Real.rpow_sub_one (div_pos hpi_pos hp0_pos).ne']
            field_simp
          rw [hrat, ENNReal.ofReal_mul hpi_pos.le, ENNReal.ofReal_toReal ((P i).apply_ne_top ω),
            ← ENNReal.ofReal_rpow_of_pos (div_pos hpi_pos hp0_pos),
            ENNReal.ofReal_div_of_pos hp0_pos, ENNReal.ofReal_toReal ((P i).apply_ne_top ω),
            ENNReal.ofReal_toReal (P₀.apply_ne_top ω)]
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by positivity) _))]
    calc ∑ ω, ENNReal.ofReal ((P₀ ω).toReal * ((P i ω).toReal / (P₀ ω).toReal) ^ a)
        = ∑ ω, P i ω * (P i ω / P₀ ω) ^ (a - 1) := Finset.sum_congr rfl fun ω _ ↦ hterm_eq ω
      _ = Cslib.Probability.renyiMoment a (P i) P₀ := by
          rw [Cslib.Probability.renyiMoment, tsum_fintype]
      _ ≤ ENNReal.ofReal (Real.exp ((a - 1) * (a * A))) := hmom i
  let R : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun i ↦ (P i ω).toReal / (P₀ ω).toReal
  have hR_nn : ∀ ω, 0 ≤ R ω := fun ω ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (by positivity) (Finset.le_sup' (fun i ↦ (P i ω).toReal / (P₀ ω).toReal)
      (Finset.mem_univ i₀))
  have hmax_eq : ∀ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (P i ω).toReal) * G ω =
      (P₀ ω).toReal * (R ω * G ω) := by
    intro ω
    by_cases h0 : P₀ ω = 0
    · have hzero : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (P i ω).toReal) = 0 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun i _ ↦ by simp [hsupp i ω h0]
        · obtain ⟨i₀⟩ := ‹Nonempty ι›
          exact le_trans ENNReal.toReal_nonneg
            (Finset.le_sup' (fun i ↦ (P i ω).toReal) (Finset.mem_univ i₀))
      simp [h0, hzero]
    · have hp0_pos : 0 < (P₀ ω).toReal := ENNReal.toReal_pos h0 (P₀.apply_ne_top ω)
      rw [← mul_assoc]
      congr 1
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hle : (P i ω).toReal / (P₀ ω).toReal ≤ R ω :=
          Finset.le_sup' (fun j ↦ (P j ω).toReal / (P₀ ω).toReal) (Finset.mem_univ i)
        exact (div_le_iff₀ hp0_pos).mp hle |>.trans_eq (mul_comm _ _)
      · rw [mul_comm, ← le_div_iff₀ hp0_pos]
        refine Finset.sup'_le _ _ fun i _ ↦ div_le_div_of_nonneg_right
          (Finset.le_sup' (fun j ↦ (P j ω).toReal) (Finset.mem_univ i)) hp0_pos.le
  have hR_pow_le : ∀ ω, R ω ^ a ≤ ∑ i : ι, ((P i ω).toReal / (P₀ ω).toReal) ^ a := by
    intro ω
    obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ (P i ω).toReal / (P₀ ω).toReal)
    rw [show R ω = (P iStar ω).toReal / (P₀ ω).toReal from hiStar]
    exact Finset.single_le_sum (f := fun i ↦ ((P i ω).toReal / (P₀ ω).toReal) ^ a)
      (fun i _ ↦ Real.rpow_nonneg (by positivity) _) (Finset.mem_univ iStar)
  have hR_sum : ∑ ω, (P₀ ω).toReal * R ω ^ a ≤
      (Fintype.card ι : ℝ) * Real.exp ((a - 1) * (a * A)) := by
    calc ∑ ω, (P₀ ω).toReal * R ω ^ a
        ≤ ∑ ω, (P₀ ω).toReal * ∑ i : ι, ((P i ω).toReal / (P₀ ω).toReal) ^ a :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hR_pow_le ω) ENNReal.toReal_nonneg
      _ = ∑ i : ι, ∑ ω, (P₀ ω).toReal * ((P i ω).toReal / (P₀ ω).toReal) ^ a := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _i : ι, Real.exp ((a - 1) * (a * A)) := Finset.sum_le_sum fun i _ ↦ hreal_mom i
      _ = (Fintype.card ι : ℝ) * Real.exp ((a - 1) * (a * A)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hR_rpow : (∑ ω, (P₀ ω).toReal * R ω ^ a) ^ (1 / a) ≤
      Real.exp (Real.log (Fintype.card ι) / a + (a - 1) * A) := by
    calc (∑ ω, (P₀ ω).toReal * R ω ^ a) ^ (1 / a)
        ≤ ((Fintype.card ι : ℝ) * Real.exp ((a - 1) * (a * A))) ^ (1 / a) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun ω _ ↦
              mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hR_nn ω) _))
            hR_sum (by positivity)
      _ = Real.exp (Real.log (Fintype.card ι) / a + (a - 1) * A) := by
          rw [Real.mul_rpow hN_pos.le (Real.exp_pos _).le, ← Real.exp_mul,
            Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
          congr 1
          field_simp
  calc ∑ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (P i ω).toReal) * G ω
      = ∑ ω, (P₀ ω).toReal * (R ω * G ω) := Finset.sum_congr rfl fun ω _ ↦ hmax_eq ω
    _ ≤ (∑ ω, (P₀ ω).toReal * R ω ^ a) ^ (1 / a) * (∑ ω, (P₀ ω).toReal * G ω ^ b) ^ (1 / b) :=
        weighted_holder_le hab (fun _ ↦ ENNReal.toReal_nonneg) hR_nn hG
    _ = (∑ ω, (P₀ ω).toReal * R ω ^ a) ^ (1 / a) * finiteLpNorm P₀ b G := by
        congr 1
        rw [finiteLpNorm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ by rw [abs_of_nonneg (hG ω)]
    _ ≤ Real.exp (Real.log (Fintype.card ι) / a + (a - 1) * A) * finiteLpNorm P₀ b G :=
        mul_le_mul_of_nonneg_right hR_rpow (finiteLpNorm_nonneg P₀ b G)

end RenyiMax

end Papers.arxiv_2607_20418

end

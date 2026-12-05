module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.Defs
public import Papers.arxiv_2610_24752.Prelims
public import Papers.arxiv_2610_24752.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Upper Capacity Bounds for Fat Annuli and Necessity of `(D1)`

Formalizes Section 3.2 (`UB estimate`, `main.tex:1015-1254`) of `arxiv-2610.24752` under standard
Lean axioms:
* `(D1)` (`dyadicSum < ⊤`) and `(D2)` (`HasDyadicTail`) for `0 < q ≤ p < ∞`, plus sufficiency of
  `s > Q / p - Q / q` for `(D2)` when `p < q ≤ ∞` (`main.tex:1023-1025, 1116-1118`).
* Necessity of `(D1)` (`Lemma 3.3`, `necessary condition`, `main.tex:1026-1082`): `dyadicSum = ⊤`
  for `0 < p < q ≤ ∞` forces `fracEnergy = ⊤` (`¬ inWspq`) and `relCap = ⊤`.
* Sharp upper bound `cap_{s,p,q}(B_r, B_{2r}) ≲ μ(B_r) / r^(sp)` (`Lemma 3.6`, `lem0_6.9`) and
  infimum bound `cap_{s,p,q}(B_r, B_R) ≲ ⨅_{r ≤ r', 2 r' ≤ R} μ(B_{r'}) / r'^(sp)`
  (`Corollary 3.7`, `ps<1`, `main.tex:1166-1253`) uniformly for `q ∈ (0, ∞]`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Dyadic Condition `(D1)` and Dyadic Tail Condition `(D2)` -/

section DyadicConditions

private lemma one_le_doublingConst {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (x₀ : X) : 1 ≤ cD :=
  hD.one_le_of_exists_closedBall_pos_ne_top ⟨x₀, 1, one_pos,
    (measure_ball_pos_of_openPos μ x₀ one_pos).trans_le (measure_mono ball_subset_closedBall),
    measure_closedBall_ne_top_of_bounded⟩

private lemma ennreal_rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {z : ℝ} (hab : a ≤ b) (hz : z ≤ 0) :
    b ^ z ≤ a ^ z := by
  simpa [← ENNReal.rpow_neg, neg_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hz))

private lemma ennreal_tsum_rpow_geom_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, ENNReal.ofReal (ρ ^ k)) = ENNReal.ofReal (1 - ρ)⁻¹ := by
  have hsumb := hasSum_geometric_of_lt_one hρ0 hρ1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hρ0 k) hsumb.summable, hsumb.tsum_eq]

private lemma two_pow_rpow_comm (a : ℝ) (k : ℕ) : ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast ((2 : ℝ) ^ a),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]

private lemma two_rpow_pow_rpow (a b : ℝ) (k : ℕ) :
    (((2 : ℝ) ^ a) ^ k) ^ b = ((2 : ℝ) ^ (a * b)) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ a), ← Real.rpow_natCast ((2 : ℝ) ^ (a * b)),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
  congr 1; ring

private lemma two_pow_sub_mul {j₀ j : ℕ} (h : j₀ ≤ j) (r : ℝ) :
    (2 : ℝ) ^ j * r = (2 : ℝ) ^ (j - j₀) * ((2 : ℝ) ^ j₀ * r) := by
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private lemma pos_of_le_ofReal {p : ℝ} {q : ℝ≥0∞} (hq : 0 < q) (hqp : q ≤ ENNReal.ofReal p) :
    0 < p := by
  by_contra! hp0; exact (not_le_of_gt hq) (hqp.trans_eq (ENNReal.ofReal_of_nonpos hp0))

private lemma hasDyadicTail_of_ball_rpow_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {O : X} {s p : ℝ} {q : ℝ≥0∞} {K Q : ℝ} (hK : 1 ≤ K)
    (hexp : Q * oneSubDivQ p q < s * p)
    (hball : ∀ {r : ℝ} {j₀ j : ℕ}, 0 < r → j₀ ≤ j →
      (μ (ball O ((2 : ℝ) ^ j * r))) ^ (oneSubDivQ p q) ≤
        ENNReal.ofReal (K * ((2 : ℝ) ^ (Q * oneSubDivQ p q)) ^ (j - j₀)) *
          (μ (ball O ((2 : ℝ) ^ j₀ * r))) ^ (oneSubDivQ p q)) :
    HasDyadicTail μ O s p q (K * (1 - (2 : ℝ) ^ (Q * oneSubDivQ p q - s * p))⁻¹) := by
  let θ := oneSubDivQ p q; let ρ : ℝ := (2 : ℝ) ^ (Q * θ - s * p)
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hexp)
  rw [hasDyadicTail_iff]
  refine ⟨one_le_mul_of_one_le_of_one_le hK ((one_le_inv₀ (sub_pos.mpr hρ1)).mpr
    (by linarith [show 0 ≤ ρ by positivity])), fun {r j₀} hr _ ↦ ?_⟩
  let S := {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)}
  let term₀ : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-(s * p)) * (μ (ball O ((2 : ℝ) ^ j₀ * r))) ^ θ
  have hterm : ∀ j : S,
      ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) * (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ θ ≤
        (ENNReal.ofReal K * term₀) * ENNReal.ofReal (ρ ^ (j.1 - j₀)) := fun j ↦ by
    have hrad : ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) =
        ENNReal.ofReal (((2 : ℝ) ^ (-(s * p))) ^ (j.1 - j₀)) *
          ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-(s * p)) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), two_pow_sub_mul j.2.1 r,
        Real.mul_rpow (by positivity) (by positivity), two_pow_rpow_comm]
    refine (mul_le_mul hrad.le (hball hr j.2.1) zero_le zero_le).trans_eq ?_
    calc _ = (ENNReal.ofReal (((2 : ℝ) ^ (-(s * p))) ^ (j.1 - j₀)) *
            ENNReal.ofReal (K * ((2 : ℝ) ^ (Q * θ)) ^ (j.1 - j₀))) * term₀ := by
          dsimp [term₀]; ring
      _ = (ENNReal.ofReal K * ENNReal.ofReal (ρ ^ (j.1 - j₀))) * term₀ := by
        congr 1; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← mul_assoc, mul_comm _ K, mul_assoc, ← mul_pow]; congr 2
        dsimp [ρ]; rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      _ = _ := by ring
  calc ∑' j : S, _
    _ ≤ (ENNReal.ofReal K * term₀) * ∑' j : S, ENNReal.ofReal (ρ ^ (j.1 - j₀)) := by
      rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
    _ ≤ (ENNReal.ofReal K * term₀) * ∑' k : ℕ, ENNReal.ofReal (ρ ^ k) :=
      mul_le_mul_right (tsum_comp_le_tsum_of_injective (fun a b hab ↦ by
        ext1; have := a.2.1; have := b.2.1; omega) (fun k ↦ ENNReal.ofReal (ρ ^ k))) _
    _ = ENNReal.ofReal (K * (1 - ρ)⁻¹) * term₀ := by
      rw [ennreal_tsum_rpow_geom_eq (by positivity) hρ1,
        ENNReal.ofReal_mul (zero_le_one.trans hK)]; ring

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Algebraic equivalence for the doubling upper-exponent threshold `Q * (1 - p / q) < s * p`
(covering both `q < ∞` and `q = ∞`). -/
theorem mul_oneSubDivQ_lt_mul_iff {Q s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    Q * oneSubDivQ p q < s * p ↔
      if q = ⊤ then Q / p < s else Q / p - Q / q.toReal < s := by
  by_cases htop : q = ⊤
  · subst htop; simp only [oneSubDivQ_top, mul_one, ↓reduceIte, div_lt_iff₀ hp]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    simp only [oneSubDivQ_of_ne_top htop, htop, ↓reduceIte]
    rw [← div_lt_iff₀ hp, show (Q * (1 - p / q.toReal)) / p = Q / p - Q / q.toReal by
      field_simp [hp.ne', hqr.ne']]

/-- Specialization of `mul_oneSubDivQ_lt_mul_iff` at `q = ⊤`. -/
theorem mul_oneSubDivQ_lt_mul_iff_top {Q s p : ℝ} (hp : 0 < p) :
    Q * oneSubDivQ p ⊤ < s * p ↔ Q / p < s := by
  simpa using mul_oneSubDivQ_lt_mul_iff hp ENNReal.zero_lt_top

/-- Specialization of `mul_oneSubDivQ_lt_mul_iff` for finite `0 < q < ⊤`. -/
theorem mul_oneSubDivQ_lt_mul_iff_of_ne_top {Q s p : ℝ} (hp : 0 < p) {q : ℝ≥0∞}
    (hq0 : 0 < q) (hq : q ≠ ⊤) : Q * oneSubDivQ p q < s * p ↔ Q / p - Q / q.toReal < s := by
  simpa [hq] using mul_oneSubDivQ_lt_mul_iff hp hq0

/-- Remark (`main.tex:1023-1025`): when `0 < q ≤ p < ∞` and `0 < s`, the dyadic sum `(D1)` is
finite for every open-positive measure. -/
theorem dyadicSum_lt_top_of_ge {μ : Measure X} [μ.IsOpenPosMeasure] (O : X)
    {s p : ℝ} (hs : 0 < s) {q : ℝ≥0∞} (hq : 0 < q) (hqp : q ≤ ENNReal.ofReal p) :
    dyadicSum μ O s p q < ∞ := by
  have hp : 0 < p := pos_of_le_ofReal hq hqp
  have hnonpos : oneSubDivQ p q ≤ 0 := oneSubDivQ_nonpos_of_le hq hqp
  let ρ : ℝ := (2 : ℝ) ^ (-(s * p))
  have hρ1 : ρ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hs hp))
  let B0 : ℝ≥0∞ := (μ (ball O 2)) ^ (oneSubDivQ p q)
  have hB0_ne_top : B0 ≠ ⊤ := by
    by_cases hμ2 : μ (ball O 2) = ⊤
    · rcases eq_or_lt_of_le hnonpos with h0 | hneg; · simp [B0, hμ2, h0]
      · simp [B0, hμ2, ENNReal.top_rpow_of_neg hneg]
    · exact ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos_of_openPos μ O two_pos).ne' hμ2
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) *
      (μ (ball O ((2 : ℝ) ^ (j + 1)))) ^ (oneSubDivQ p q) ≤
      (ENNReal.ofReal ρ * B0) * ENNReal.ofReal (ρ ^ j) := fun j ↦ by
    have hpow_eq : ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) =
        ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ j) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        two_pow_rpow_comm, pow_succ']
    exact (mul_le_mul hpow_eq.le (ennreal_rpow_le_rpow_of_nonpos (measure_mono (ball_subset_ball
      (by simpa using pow_le_pow_right₀ one_le_two (Nat.succ_pos j)))) hnonpos)
      zero_le zero_le).trans_eq (by ring)
  rw [dyadicSum_def]; refine (tsum_le_tsum hterm).trans_lt ?_
  rw [ENNReal.tsum_mul_left, ennreal_tsum_rpow_geom_eq (by positivity) hρ1]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB0_ne_top) ENNReal.ofReal_ne_top)

/-- Explicit dyadic tail condition `(D2)` for `0 < q ≤ p < ∞` with constant
`C_DT = (1 - 2 ^ (-(s * p)))⁻¹` independent of `q` and `O` (Remark `main.tex:1116-1117`). -/
theorem hasDyadicTail_inv_one_sub_of_ge (μ : Measure X) (O : X) {s p : ℝ} (hs : 0 < s)
    {q : ℝ≥0∞} (hq : 0 < q) (hqp : q ≤ ENNReal.ofReal p) :
    HasDyadicTail μ O s p q (1 - (2 : ℝ) ^ (-(s * p)))⁻¹ := by
  simpa using hasDyadicTail_of_ball_rpow_le (μ := μ) (O := O) (s := s) (p := p) (q := q)
    (K := 1) (Q := 0) le_rfl (by simpa using mul_pos hs (pos_of_le_ofReal hq hqp))
    fun {r j₀ j} hr hj ↦ by
      simpa using ennreal_rpow_le_rpow_of_nonpos (measure_mono (ball_subset_ball
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hr.le)))
        (oneSubDivQ_nonpos_of_le hq hqp)

/-- Remark (`main.tex:1116-1117`): existence of a dyadic tail constant `C_DT` when
`0 < q ≤ p < ∞` and `0 < s`. -/
theorem hasDyadicTail_of_ge (μ : Measure X) (O : X) {s p : ℝ} (hs : 0 < s)
    {q : ℝ≥0∞} (hq : 0 < q) (hqp : q ≤ ENNReal.ofReal p) :
    ∃ C_DT : ℝ, HasDyadicTail μ O s p q C_DT :=
  ⟨_, hasDyadicTail_inv_one_sub_of_ge μ O hs hq hqp⟩

/-- Remark (`main.tex:1117-1118`): for `0 < p < q ≤ ∞`, if `μ` satisfies the iterated doubling
lower bound `cQ * (r / r₀) ^ Q * μ(B(O, r₀)) ≤ μ(B(O, r))` (`0 < r < r₀`) with exponent
`Q * (1 - p / q) < s * p` (i.e. `s > Q / p - Q / q`), then `HasDyadicTail` holds. -/
theorem hasDyadicTail_of_doubling_exponent {μ : Measure X} {O : X} {s p : ℝ} (hp : 0 < p)
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p < q) {Q cQ : ℝ} (hcQ : 0 < cQ)
    (hlb : ∀ {r r₀ : ℝ}, 0 < r → r < r₀ →
      ENNReal.ofReal (cQ * (r / r₀) ^ Q) * μ (ball O r₀) ≤ μ (ball O r))
    (hexp : Q * oneSubDivQ p q < s * p) :
    ∃ C_DT : ℝ, HasDyadicTail μ O s p q C_DT := by
  let θ := oneSubDivQ p q; have hθ : 0 < θ := oneSubDivQ_pos_of_lt hp hpq
  refine ⟨_, hasDyadicTail_of_ball_rpow_le (le_max_left 1 (cQ⁻¹ ^ θ)) hexp
    fun {r j₀ j} hr hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with heq | hlt
  · subst heq; simp only [Nat.sub_self, pow_zero, mul_one]
    exact (one_mul _).symm.trans_le (mul_le_mul_left (ENNReal.ofReal_one ▸
      ENNReal.ofReal_le_ofReal (le_max_left 1 (cQ⁻¹ ^ θ))) _)
  · have hmul_inv := mul_le_mul_right (hlb (r := (2 : ℝ) ^ j₀ * r) (r₀ := (2 : ℝ) ^ j * r)
      (by positivity) (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two hlt) hr))
      (ENNReal.ofReal (cQ⁻¹ * ((2 : ℝ) ^ (j - j₀)) ^ Q))
    have hprod1 : (cQ⁻¹ * ((2 : ℝ) ^ (j - j₀)) ^ Q) *
        (cQ * (((2 : ℝ) ^ j₀ * r) / ((2 : ℝ) ^ j * r)) ^ Q) = 1 := by
      have h2j0_ne : (2 : ℝ) ^ j₀ * r ≠ 0 := by positivity
      have : ((2 : ℝ) ^ (j - j₀)) ^ Q ≠ 0 := by positivity
      rw [two_pow_sub_mul hj r]; nth_rw 1 [← one_mul ((2 : ℝ) ^ j₀ * r)]
      rw [mul_div_mul_right _ _ h2j0_ne, one_div, Real.inv_rpow (by positivity)]
      field_simp [hcQ.ne']
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hprod1, ENNReal.ofReal_one,
      one_mul] at hmul_inv
    have hrpow := ENNReal.rpow_le_rpow hmul_inv hθ.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.mul_rpow (inv_nonneg.mpr hcQ.le) (by positivity), two_pow_rpow_comm,
      two_rpow_pow_rpow] at hrpow
    exact hrpow.trans (by gcongr; exact le_max_right _ _)

/-- Doubling-constant specialization of `(D2)` (`main.tex:1117-1118`): if
`IsDoublingMeasureWith cD μ` is open-positive and boundedly finite with
`Q_D * (1 - p / q) < s * p`, where `Q_D = Real.log ((cD : ℝ) ^ 2) / Real.log 2`, then
`HasDyadicTail μ O s p q C_DT` holds. -/
theorem hasDyadicTail_of_doubling {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X) {s p : ℝ} (hp : 0 < p)
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p < q)
    (hexp : (Real.log ((cD : ℝ) ^ 2) / Real.log 2) * oneSubDivQ p q < s * p) :
    ∃ C_DT : ℝ, HasDyadicTail μ O s p q C_DT := by
  have hcD_pos : (0 : ℝ) < cD := by
    exact_mod_cast zero_lt_one.trans_le (one_le_doublingConst hD O)
  let Q_D : ℝ := Real.log ((cD : ℝ) ^ 2) / Real.log 2
  have hθ : 0 < oneSubDivQ p q := oneSubDivQ_pos_of_lt hp hpq
  refine ⟨_, hasDyadicTail_of_ball_rpow_le le_rfl hexp fun {r j₀ j} hr hj ↦ ?_⟩
  have hball_doub : μ (ball O ((2 : ℝ) ^ j * r)) ≤
      (cD : ℝ≥0∞) ^ (2 * (j - j₀)) * μ (ball O ((2 : ℝ) ^ j₀ * r)) := by
    rw [two_pow_sub_mul hj r]; exact measure_ball_two_pow_mul_le hD (j - j₀) O (by positivity)
  refine (ENNReal.rpow_le_rpow hball_doub hθ.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, one_mul, ← ENNReal.coe_pow,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 2
  have hcD2 : (cD : ℝ) ^ 2 = (2 : ℝ) ^ Q_D := by
    dsimp [Q_D]; rw [Real.rpow_def_of_pos zero_lt_two,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (sq_pos_of_pos hcD_pos)]
  conv_lhs => rw [pow_mul, hcD2, two_rpow_pow_rpow]

end DyadicConditions

/-! ### 2. Necessity of `(D1)` (`Lemma 3.3`, `main.tex:1023-1082`) -/

section NecessityOfD1

private lemma exists_pos_measure_abs_ge_of_not_ae_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℝ} (hu_ne : ¬ u =ᵐ[μ] 0) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < μ {y : X | δ ≤ |u y|} := by
  have hpos_nz : 0 < μ {y : X | u y ≠ 0} := by
    by_contra! hle; exact hu_ne (ae_iff.mpr (nonpos_iff_eq_zero.mp hle))
  rw [show {y : X | u y ≠ 0} = ⋃ n : ℕ, {y : X | 1 / ((n : ℝ) + 1) ≤ |u y|} by
    ext y; simp only [Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hy); ⟨n, hn.le⟩,
      fun ⟨_, hn⟩ ↦ abs_pos.mp (lt_of_lt_of_le (by positivity) hn)⟩] at hpos_nz
  by_contra! hall; exact hpos_nz.ne' (measure_iUnion_null fun n ↦
    nonpos_iff_eq_zero.mp (hall (1 / ((n : ℝ) + 1)) (by positivity)))

private lemma le_essSup_of_forall_mem_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ≥0∞} {K : Set X} {c : ℝ≥0∞}
    (hK : 0 < μ K) (hfc : ∀ y ∈ K, c ≤ f y) : c ≤ essSup f μ := by
  by_contra! hlt; exact hK.ne' (measure_mono_null (fun y hy ↦ by simp [hfc y hy])
    (ae_iff.mp ((ae_le_essSup (μ := μ) (f := f)).mono fun y hy ↦ hy.trans_lt hlt)))

private lemma setLIntegral_const_le_of_forall {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) {c : ℝ≥0∞} {g : X → ℝ≥0∞}
    (hpt : ∀ x ∈ S, c ≤ g x) : c * μ S ≤ ∫⁻ x in S, g x ∂μ := by
  rw [← setLIntegral_const S c, ← lintegral_indicator hS, ← lintegral_indicator hS]
  exact lintegral_mono fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hpt]

private lemma ofReal_two_pow_add_two_inv (α : ℝ) (j : ℕ) :
    (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ α))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ (-α)) * ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-α) := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), pow_succ' (2 : ℝ) (j + 1),
    ← Real.rpow_neg (by positivity), Real.mul_rpow zero_le_two (by positivity)]

private lemma ennreal_rpow_neg_div_mul_self {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤)
    {p : ℝ} {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    a ^ (-(p / q.toReal)) * a = a ^ (oneSubDivQ p q) := by
  nth_rw 2 [← ENNReal.rpow_one a]
  rw [← ENNReal.rpow_add (-(p / q.toReal)) 1 ha0 ha, oneSubDivQ_of_ne_top hq]; ring_nf

private lemma ennreal_inv_le_mul_inv {a b c : ℝ≥0∞} (hab : a ≤ c * b) (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) : b⁻¹ ≤ c * a⁻¹ := by
  calc b⁻¹ = c * (c * b)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), ← mul_assoc,
          ENNReal.mul_inv_cancel hc0 hc, one_mul]
    _ ≤ c * a⁻¹ := mul_le_mul_right (ENNReal.inv_le_inv.mpr hab) c

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- `Lemma 3.3` (`necessary condition`, `main.tex:1026-1082`, energy form): if
`dyadicSum μ O s p q = ⊤` for `0 < p < q ≤ ∞` on an unbounded doubling/reverse-doubling space,
then every measurable function `u` vanishing outside a bounded set `Ω` with `¬ u =ᵐ[μ] 0` has
infinite fractional energy `fracEnergy μ s p q u = ⊤`. -/
theorem fracEnergy_eq_top_of_dyadicSum_eq_top [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hdiam : ediam (univ : Set X) = ⊤) {O : X} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p < q) (hD1 : dyadicSum μ O s p q = ⊤)
    {Ω : Set X} (hΩ : Bornology.IsBounded Ω) {u : X → ℝ} (hu : Measurable u)
    (hu_ne : ¬ u =ᵐ[μ] 0) (hu_zero : ∀ x ∉ Ω, u x = 0) :
    fracEnergy μ s p q u = ⊤ := by
  obtain ⟨δ, hδ, hK_pos⟩ := exists_pos_measure_abs_ge_of_not_ae_zero hu_ne
  let K : Set X := {y : X | δ ≤ |u y|}
  have hK_sub : K ⊆ Ω := fun y hy ↦ by
    by_contra hyΩ; linarith [show δ ≤ 0 by simpa [K, hu_zero y hyΩ, abs_zero] using hy]
  obtain ⟨R, hR⟩ := hΩ.subset_ball O
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (max R 1) one_lt_two
  have hΩ_ball : Ω ⊆ ball O ((2 : ℝ) ^ j₀) :=
    hR.trans (ball_subset_ball ((le_max_left R 1).trans hj₀.le))
  let j₁ : ℕ := j₀ + 1
  let A : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ (j + 1)) \ ball O ((2 : ℝ) ^ j)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (fun a b ↦ Disjoint (A (a + j₁)) (A (b + j₁))) := by
    intro a b hab; wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    refine disjoint_left.mpr fun x hxa hxb ↦ ?_
    linarith [show dist x O < (2 : ℝ) ^ (a + j₁ + 1) by simpa [A, mem_ball] using hxa.1,
      show (2 : ℝ) ^ (b + j₁) ≤ dist x O by simpa [A, mem_ball] using hxb.2,
      pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (show a + j₁ + 1 ≤ b + j₁ by omega)]
  have hq0 : 0 < q := (ENNReal.ofReal_pos.mpr hp).trans hpq
  have h1cRD_pos : 0 < 1 - (cRD : ℝ≥0∞) := tsub_pos_of_lt (ENNReal.coe_lt_coe.mpr hRD.lt_one)
  let f : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) *
    (μ (ball O ((2 : ℝ) ^ (j + 1)))) ^ (oneSubDivQ p q)
  have hgeom_A : ∀ {k : ℕ} {x : X}, x ∈ A (k + j₁) → u x = 0 ∧
      ∀ y ∈ K, 0 < dist x y ∧ dist x y < (2 : ℝ) ^ (k + j₁ + 2) ∧ δ ≤ |u x - u y| := by
    intro k x hx; let j : ℕ := k + j₁
    have hx_lb : (2 : ℝ) ^ j ≤ dist O x := by simpa [A, j, mem_ball, dist_comm] using hx.2
    have hx_ub : dist O x < (2 : ℝ) ^ (j + 1) := by
      simpa [A, j, mem_ball, dist_comm] using hx.1
    have hux0 : u x = 0 := hu_zero x fun hxΩ ↦ by
      have : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two (by dsimp [j, j₁]; omega)
      linarith [show dist O x < (2 : ℝ) ^ j₀ by simpa [mem_ball, dist_comm] using hΩ_ball hxΩ]
    refine ⟨hux0, fun y hyK ↦ ?_⟩
    have hy_ub : dist O y < (2 : ℝ) ^ j₀ := by
      simpa [mem_ball, dist_comm] using (hK_sub.trans hΩ_ball) hyK
    have h2j0 : 2 * (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ j := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by dsimp [j, j₁]; omega)
    have htri1 : dist O x ≤ dist O y + dist x y := by simpa [dist_comm] using dist_triangle O y x
    have htri2 : dist x y ≤ dist O x + dist O y := by
      simpa [dist_comm x O] using dist_triangle x O y
    have hpos_j0 : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
    refine ⟨by linarith, by rw [pow_succ' (2 : ℝ) (j + 1), pow_succ' (2 : ℝ) j] at *; linarith,
      by simpa [K, hux0, sub_zero, abs_neg] using hyK⟩
  have hmeas_ann : ∀ j : ℕ,
      (1 - (cRD : ℝ≥0∞)) * μ (ball O ((2 : ℝ) ^ (j + 1))) ≤ μ (A j) := fun j ↦ by
    simpa [A, pow_succ' (2 : ℝ) j] using hRD.measure_annulus_ge O
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) (by rw [hdiam]; exact ENNReal.ofReal_lt_top)
  have hterm_le : ∃ C_low : ℝ≥0∞, 0 < C_low ∧ ∀ k : ℕ,
      C_low * f (k + j₁) ≤ ∫⁻ x in A (k + j₁), (fracInner μ s q u x) ^ p ∂μ := by
    by_cases htop : q = ⊤
    · subst htop
      refine ⟨(1 - (cRD : ℝ≥0∞)) * ENNReal.ofReal (δ ^ p * (2 : ℝ) ^ (-(s * p))),
        ENNReal.mul_pos h1cRD_pos.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne', fun k ↦ ?_⟩
      let j : ℕ := k + j₁
      have hpt : ∀ x ∈ A j, ENNReal.ofReal (δ ^ p * (2 : ℝ) ^ (-(s * p))) *
          ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) ≤ (fracInner μ s ⊤ u x) ^ p :=
        fun x hx ↦ by
          have hess : ENNReal.ofReal (δ / ((2 : ℝ) ^ (j + 2)) ^ s) ≤ fracInner μ s ⊤ u x := by
            rw [fracInner_top]; refine le_essSup_of_forall_mem_pos hK_pos fun y hyK ↦ ?_
            obtain ⟨hdp, hdu, hy_ge⟩ := (hgeom_A hx).2 y hyK; simp only [hdp.ne', ↓reduceIte]
            exact ENNReal.ofReal_le_ofReal (div_le_div₀ (abs_nonneg _) hy_ge
              (Real.rpow_pos_of_pos (by positivity) s) (Real.rpow_le_rpow hdp.le hdu.le hs.le))
          refine (ENNReal.rpow_le_rpow hess hp.le).trans_eq' ?_
          rw [ENNReal.ofReal_rpow_of_pos (div_pos hδ (by positivity)),
            Real.div_rpow hδ.le (by positivity), div_eq_mul_inv,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
            ← Real.rpow_mul (by positivity), ofReal_two_pow_add_two_inv (s * p) j,
            ENNReal.ofReal_mul (by positivity), mul_assoc]
      refine (le_of_eq ?_).trans ((mul_le_mul_right (hmeas_ann j) _).trans
        (setLIntegral_const_le_of_forall (hA_meas j) hpt))
      dsimp [f]; rw [oneSubDivQ_top, ENNReal.rpow_one]; ring
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' htop
      let qR := q.toReal; have hqr' : qR ≠ 0 := hqr.ne'
      have hcD_ne0 : (cD : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans_le (one_le_doublingConst hD O)).ne'
      let C_in : ℝ≥0∞ := (μ K / (cD : ℝ≥0∞) ^ 4) *
        ENNReal.ofReal (δ ^ qR * (2 : ℝ) ^ (-(s * qR)))
      have hCin_pos : 0 < C_in := ENNReal.mul_pos
        (ENNReal.div_pos hK_pos.ne' (ENNReal.pow_ne_top ENNReal.coe_ne_top)).ne'
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      refine ⟨(1 - (cRD : ℝ≥0∞)) * C_in ^ (p / qR), ENNReal.mul_pos h1cRD_pos.ne'
        (ENNReal.rpow_pos_of_nonneg hCin_pos (by positivity)).ne', fun k ↦ ?_⟩
      let j : ℕ := k + j₁; let B := ball O ((2 : ℝ) ^ (j + 1))
      have hB_pos : 0 < μ B := measure_ball_pos_of_openPos μ O (by positivity)
      let M_in : ℝ≥0∞ := ENNReal.ofReal (δ ^ qR * (2 : ℝ) ^ (-(s * qR))) *
        ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * qR)) / ((cD : ℝ≥0∞) ^ 4 * μ B)
      have hpt : ∀ x ∈ A j, C_in ^ (p / qR) * ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) *
          (μ B) ^ (-(p / qR)) ≤ (fracInner μ s q u x) ^ p := fun x hx ↦ by
        have hx_ub : dist O x < (2 : ℝ) ^ (j + 1) := by
          simpa [A, mem_ball, dist_comm] using hx.1
        have hker : ∀ y ∈ K, M_in ≤ fracKernel μ s qR u x y := fun y hyK ↦ by
          obtain ⟨hdist_pos, hdist_ub, hy_ge⟩ := (hgeom_A hx).2 y hyK
          have hμ_ub : μ (ball x (dist x y)) ≤ (cD : ℝ≥0∞) ^ 4 * μ B :=
            (measure_mono fun z hz ↦ by
              have hzx : dist z x < dist x y := by simpa [mem_ball] using hz
              have h2j2 : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := pow_succ' 2 (j + 1)
              have h4 : (2 : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1) = 4 * (2 : ℝ) ^ (j + 1) := by norm_num
              rw [mem_ball]; linarith [dist_triangle z x O, dist_comm x O]).trans
              (measure_ball_two_pow_mul_le hD 2 O (by positivity))
          have hden_eq : ENNReal.ofReal (δ ^ qR) /
              (ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ (s * qR)) * ((cD : ℝ≥0∞) ^ 4 * μ B)) =
              M_in := by
            dsimp [M_in]
            rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
                (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
              ofReal_two_pow_add_two_inv (s * qR) j, div_eq_mul_inv _ ((cD : ℝ≥0∞) ^ 4 * _),
              ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
          rw [fracKernel_of_dist_pos hqr hdist_pos, ← hden_eq]
          exact ENNReal.div_le_div
            (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le hy_ge hqr.le))
            (mul_le_mul (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hdist_pos.le hdist_ub.le
              (by positivity))) hμ_ub zero_le zero_le)
        have hint : C_in * ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * qR)) * (μ B)⁻¹ ≤
            ∫⁻ y, fracKernel μ s qR u x y ∂μ := by
          rw [show C_in * ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * qR)) * (μ B)⁻¹ =
              M_in * μ K by
            dsimp [C_in, M_in]
            rw [div_eq_mul_inv (μ K), div_eq_mul_inv _ ((cD : ℝ≥0∞) ^ 4 * _), ENNReal.mul_inv
              (Or.inl (pow_ne_zero 4 hcD_ne0)) (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
            ring]
          exact (setLIntegral_const_le_of_forall
            (measurableSet_le measurable_const (continuous_abs.measurable.comp hu)) hker).trans
            (setLIntegral_le_lintegral K _)
        have hpq0 : 0 ≤ p / qR := (div_pos hp hqr).le
        rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
        refine (ENNReal.rpow_le_rpow hint hpq0).trans_eq' ?_
        rw [ENNReal.mul_rpow_of_nonneg (C_in * _) _ hpq0, ENNReal.mul_rpow_of_nonneg C_in _ hpq0,
          ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          show -(s * qR) * (p / qR) = -(s * p) by field_simp [hqr']]
      refine (le_of_eq ?_).trans ((mul_le_mul_right (hmeas_ann j) _).trans
        (setLIntegral_const_le_of_forall (hA_meas j) hpt))
      dsimp [f, B]
      rw [← ennreal_rpow_neg_div_mul_self hB_pos.ne' measure_ball_ne_top_of_bounded htop]; ring
  rcases hterm_le with ⟨C_low, hC_pos, hC_le⟩
  have hhead_ne_top : ∑ j ∈ Finset.range j₁, f j ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun j _ ↦
    lt_top_iff_ne_top.mpr <| ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos_of_openPos μ O (by positivity)).ne'
        measure_ball_ne_top_of_bounded)).ne
  have htail_top : ∑' k : ℕ, f (k + j₁) = ⊤ := (ENNReal.add_eq_top.mp
    ((CompleteLattice.summable.sum_add_tsum_nat_add' (f := f) (k := j₁)).trans
      (dyadicSum_def μ O s p q ▸ hD1))).resolve_left hhead_ne_top
  rw [fracEnergy_def]; refine le_antisymm le_top ?_
  calc ⊤ = ∑' k : ℕ, C_low * f (k + j₁) := by
        rw [ENNReal.tsum_mul_left, htail_top, ENNReal.mul_top hC_pos.ne']
    _ ≤ ∫⁻ x in ⋃ k : ℕ, A (k + j₁), (fracInner μ s q u x) ^ p ∂μ :=
      (lintegral_iUnion (fun k ↦ hA_meas (k + j₁)) hA_disj _).symm ▸ tsum_le_tsum hC_le
    _ ≤ ∫⁻ x, (fracInner μ s q u x) ^ p ∂μ := setLIntegral_le_lintegral _ _

/-- `Lemma 3.3` (`necessary condition`, `main.tex:1026-1082`): if `dyadicSum μ O s p q = ⊤` for
`0 < p < q ≤ ∞`, then any nontrivial measurable function vanishing outside a bounded set `Ω` does
not belong to `Ẇ^s_{p,q}(X)`. -/
theorem not_inWspq_of_dyadicSum_eq_top [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hdiam : ediam (univ : Set X) = ⊤) {O : X} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p < q) (hD1 : dyadicSum μ O s p q = ⊤)
    {Ω : Set X} (hΩ : Bornology.IsBounded Ω) {u : X → ℝ} (hu : Measurable u)
    (hu_ne : ¬ u =ᵐ[μ] 0) (hu_zero : ∀ x ∉ Ω, u x = 0) :
    ¬ inWspq μ s p q u := by
  rw [inWspq_iff]; rintro ⟨_, hfin⟩; exact hfin.ne
    (fracEnergy_eq_top_of_dyadicSum_eq_top hD hRD hdiam hs hp hpq hD1 hΩ hu hu_ne hu_zero)

/-- Remark (`main.tex:1024-1025`): if `dyadicSum μ O s p q = ⊤` for `0 < p < q ≤ ∞`, then
`relCap μ s p q E Ω = ⊤` for every positive-measure subset `E` of a bounded set `Ω`. -/
theorem relCap_eq_top_of_dyadicSum_eq_top [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hdiam : ediam (univ : Set X) = ⊤) {O : X} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p < q) (hD1 : dyadicSum μ O s p q = ⊤)
    {E Ω : Set X} (hΩ : Bornology.IsBounded Ω) (hE_pos : 0 < μ E) :
    relCap μ s p q E Ω = ⊤ :=
  le_antisymm le_top (le_relCap fun u hu ↦ (fracEnergy_eq_top_of_dyadicSum_eq_top
    hD hRD hdiam hs hp hpq hD1 hΩ hu.measurable (fun h0 ↦ hE_pos.ne'
      (measure_mono_null (fun x hx ↦ by simp [hu.eq_one_of_mem hx]) (ae_iff.mp h0)))
    (fun _ hx ↦ hu.zero_compl hx)).ge)

end NecessityOfD1

/-! ### 3. Upper Bound for Fat Annuli (`Lemma 3.6`, `Corollary 3.7`, `main.tex:1166-1253`) -/

section FatAnnuliUpper

private noncomputable def fatAnnulusCutoff {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ)
    (x : X) : ℝ := max 0 (min 1 ((2 * r - dist O x) / r))

private lemma fatAnnulusCutoff_isCapAdmissible {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {O : X} {r : ℝ} (hr : 0 < r) :
    IsCapAdmissible (ball O r) (ball O (2 * r)) (fatAnnulusCutoff O r) := by
  rw [isCapAdmissible_iff]
  refine ⟨(continuous_const.max (continuous_const.min ((continuous_const.sub
    (continuous_const.dist continuous_id)).div_const r))).measurable,
    ⟨ball O r, isOpen_ball, Subset.rfl, fun x hx ↦ ?_⟩,
    fun x _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x hx ↦ ?_⟩
  · have : dist O x < r := by simpa [mem_ball, dist_comm] using hx
    dsimp [fatAnnulusCutoff]
    rw [min_eq_left ((one_le_div hr).mpr (by linarith)), max_eq_right zero_le_one]
  · have h0 : (2 * r - dist O x) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith [show 2 * r ≤ dist O x by simpa [mem_ball, dist_comm] using hx]) hr.le
    dsimp [fatAnnulusCutoff]; rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma fatAnnulusCutoff_lipschitz {X : Type*} [PseudoMetricSpace X] {O : X} {r : ℝ}
    (hr : 0 < r) (x y : X) :
    |fatAnnulusCutoff O r x - fatAnnulusCutoff O r y| ≤ r⁻¹ * dist x y := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0
  calc |fatAnnulusCutoff O r x - fatAnnulusCutoff O r y|
    _ ≤ |(2 * r - dist O x) / r - (2 * r - dist O y) / r| :=
      (hmax _ _).trans (by simpa using abs_min_sub_min_le_max 1 ((2 * r - dist O x) / r) 1 _)
    _ = |dist O y - dist O x| / r := by rw [← sub_div, abs_div, abs_of_pos hr]; congr 1; ring_nf
    _ ≤ r⁻¹ * dist x y := by
      rw [div_eq_mul_inv, mul_comm, abs_sub_comm, dist_comm O x, dist_comm O y]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y O) (inv_nonneg.mpr hr.le)

private lemma ofReal_half_mul_rpow_inv {R : ℝ} (hR : 0 < R) (α : ℝ) :
    (ENNReal.ofReal (((1 / 2 : ℝ) * R) ^ α))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal R ^ (-α) := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [Real.mul_rpow (by positivity) hR.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    Real.inv_rpow zero_le_two, mul_inv, inv_inv, ← Real.rpow_neg hR.le]

private lemma coe_pow_eq_ofReal {c : ℝ≥0} (k : ℕ) :
    (c : ℝ≥0∞) ^ k = ENNReal.ofReal ((c : ℝ) ^ k) := by
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]

private lemma outer_shell_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {O : X} {s p r : ℝ} (hs0 : 0 < s) (hp : 0 < p) (hr : 0 < r) {q : ℝ≥0∞} (hq : 0 < q)
    (hadm : IsCapAdmissible (ball O r) (ball O (2 * r)) (fatAnnulusCutoff O r))
    {j : ℕ} (hj2 : 2 ≤ j) :
    let Rj : ℝ := (2 : ℝ) ^ j * r
    ∫⁻ x in ball O ((2 : ℝ) ^ (j + 1) * r) \ ball O Rj,
        (fracInner μ s q (fatAnnulusCutoff O r) x) ^ p ∂μ ≤
      (((cD : ℝ≥0∞) ^ 6) ^ (divQ p q) * ENNReal.ofReal ((2 : ℝ) ^ (s * p)) *
          (cD : ℝ≥0∞) ^ 2 * (μ (ball O (2 * r))) ^ (divQ p q)) *
        (ENNReal.ofReal Rj ^ (-(s * p)) * (μ (ball O Rj)) ^ (oneSubDivQ p q)) := by
  intro Rj; let u := fatAnnulusCutoff O r
  let Sj := ball O ((2 : ℝ) ^ (j + 1) * r) \ ball O Rj
  have hRj_pos : 0 < Rj := by positivity
  have h4r_le : 4 * r ≤ Rj := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.pow_le_pow_right two_pos hj2) hr.le
  have hμ_j : μ Sj ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball O Rj) := (measure_mono fun x hx ↦ by
    have hx1 : dist O x < (2 : ℝ) ^ (j + 1) * r := by simpa [Sj, mem_ball, dist_comm] using hx.1
    rw [mem_ball, dist_comm]; simpa [Rj, pow_succ', mul_assoc] using hx1).trans
    (hD.measure_ball_two_mul_le O hRj_pos)
  have hx_geom : ∀ {x : X}, x ∈ Sj → u x = 0 ∧ dist O x < 2 * Rj ∧
      ∀ y ∈ ball O (2 * r), (1 / 2 : ℝ) * Rj < dist x y := fun {x} hx ↦ by
    have hx_lb : Rj ≤ dist O x := by simpa [Sj, Rj, mem_ball, dist_comm] using hx.2
    have hx_ub : dist O x < 2 * Rj := by
      simpa [Sj, Rj, pow_succ', mul_assoc, mem_ball, dist_comm] using hx.1
    refine ⟨hadm.zero_compl fun hxB ↦
        by linarith [show dist O x < 2 * r by simpa [mem_ball, dist_comm] using hxB],
      hx_ub, fun y hyB ↦ ?_⟩
    have hy_ub : dist O y < 2 * r := by simpa [mem_ball, dist_comm] using hyB
    linarith [show dist O x ≤ dist O y + dist x y by
      simpa [dist_comm] using dist_triangle O y x]
  by_cases htop : q = ⊤
  · subst htop
    have hpt : ∀ x ∈ Sj, (fracInner μ s ⊤ u x) ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ (s * p)) * ENNReal.ofReal Rj ^ (-(s * p)) := fun x hx ↦ by
      obtain ⟨hx0, _, hdist⟩ := hx_geom hx
      have hinner : fracInner μ s ⊤ u x ≤ ENNReal.ofReal ((2 : ℝ) ^ s * Rj ^ (-s)) := by
        rw [fracInner_top]; refine essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ ?_)
        dsimp only; split_ifs with hd; · exact zero_le
        · by_cases hyB : y ∈ ball O (2 * r)
          · have hu_le : |u x - u y| ≤ 1 := by
              rw [hx0, zero_sub, abs_neg, abs_of_nonneg (hadm.nonneg y)]; exact hadm.le_one y
            have hdiv : |u x - u y| / dist x y ^ s ≤ (((1 / 2 : ℝ) * Rj) ^ s)⁻¹ := by
              rw [← one_div]; exact div_le_div₀ zero_le_one hu_le (by positivity)
                (Real.rpow_le_rpow (by positivity) (hdist y hyB).le hs0.le)
            refine (ENNReal.ofReal_le_ofReal hdiv).trans_eq ?_
            rw [ENNReal.ofReal_inv_of_pos (by positivity), ofReal_half_mul_rpow_inv hRj_pos s,
              ENNReal.ofReal_rpow_of_pos hRj_pos, ← ENNReal.ofReal_mul (by positivity)]
          · have hy0 : u y = 0 := hadm.zero_compl hyB; simp [hx0, hy0]
      refine (ENNReal.rpow_le_rpow hinner hp.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hRj_pos,
        ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hRj_pos.le]; ring_nf
    refine ((setLIntegral_mono_ae measurable_const.aemeasurable
      (Eventually.of_forall hpt)).trans_eq (setLIntegral_const _ _)).trans
      ((mul_le_mul_right hμ_j _).trans_eq ?_)
    rw [divQ_top, oneSubDivQ_top, ENNReal.rpow_zero, ENNReal.rpow_zero, ENNReal.rpow_one]; ring
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    let qR := q.toReal
    have hRj_pos_μ : 0 < μ (ball O Rj) := measure_ball_pos_of_openPos μ O hRj_pos
    have hcD6_ne0 : (cD : ℝ≥0∞) ^ 6 ≠ 0 :=
      pow_ne_zero 6 (by exact_mod_cast (zero_lt_one.trans_le (one_le_doublingConst hD O)).ne')
    let M : ℝ≥0∞ := (cD : ℝ≥0∞) ^ 6 * ENNReal.ofReal ((2 : ℝ) ^ (s * qR)) *
      ENNReal.ofReal Rj ^ (-(s * qR)) * (μ (ball O Rj))⁻¹
    have hpt : ∀ x ∈ Sj, (fracInner μ s q u x) ^ p ≤
        ((cD : ℝ≥0∞) ^ 6) ^ (p / qR) * ENNReal.ofReal ((2 : ℝ) ^ (s * p)) *
          ENNReal.ofReal Rj ^ (-(s * p)) * (μ (ball O (2 * r))) ^ (p / qR) *
          (μ (ball O Rj)) ^ (-(p / qR)) := fun x hx ↦ by
      obtain ⟨hx0, hx_ub, hdist⟩ := hx_geom hx
      have hker : ∀ y ∈ ball O (2 * r), fracKernel μ s qR u x y ≤ M := fun y hyB ↦ by
        have hdist_lb : (1 / 2 : ℝ) * Rj < dist x y := hdist y hyB
        have hdist_pos : 0 < dist x y := lt_trans (by positivity) hdist_lb
        have hu_le : |u x - u y| ^ qR ≤ 1 := Real.rpow_le_one (abs_nonneg _)
          (by rw [hx0, zero_sub, abs_neg, abs_of_nonneg (hadm.nonneg y)]; exact hadm.le_one y)
          hqr.le
        have hball_sub : ball O Rj ⊆ ball x ((2 : ℝ) ^ 3 * ((1 / 2 : ℝ) * Rj)) := fun z hz ↦ by
          have hzO : dist z O < Rj := by simpa [mem_ball] using hz
          rw [mem_ball, show (2 : ℝ) ^ 3 * ((1 / 2 : ℝ) * Rj) = 4 * Rj by ring]
          linarith [dist_triangle z O x, hx_ub, hRj_pos]
        have hμ_inv := ennreal_inv_le_mul_inv ((measure_mono hball_sub).trans
          ((measure_ball_two_pow_mul_le hD 3 x (by positivity)).trans
            (mul_le_mul_right (measure_mono (ball_subset_ball hdist_lb.le)) _)))
          hcD6_ne0 (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        have hdist_inv : (ENNReal.ofReal (dist x y ^ (s * qR)))⁻¹ ≤
            ENNReal.ofReal ((2 : ℝ) ^ (s * qR)) * ENNReal.ofReal Rj ^ (-(s * qR)) :=
          (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
            hdist_lb.le (mul_pos hs0 hqr).le))).trans_eq (ofReal_half_mul_rpow_inv hRj_pos _)
        rw [fracKernel_of_dist_pos hqr hdist_pos, div_eq_mul_inv, ENNReal.mul_inv (Or.inl
          (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top)]
        refine (mul_le_mul ((ENNReal.ofReal_le_ofReal hu_le).trans_eq ENNReal.ofReal_one)
          (mul_le_mul hdist_inv hμ_inv zero_le zero_le) zero_le zero_le).trans_eq ?_
        dsimp [M]; ring
      have hint : ∫⁻ y, fracKernel μ s qR u x y ∂μ ≤ M * μ (ball O (2 * r)) := by
        rw [show (fun y ↦ fracKernel μ s qR u x y) =
            (ball O (2 * r)).indicator (fracKernel μ s qR u x) by
          ext y; by_cases hy : y ∈ ball O (2 * r)
          · simp [hy]
          · have hy0 : u y = 0 := hadm.zero_compl hy; simp [hy, fracKernel_def, hx0, hy0],
          lintegral_indicator measurableSet_ball]
        exact (setLIntegral_mono_ae measurable_const.aemeasurable
          (Eventually.of_forall hker)).trans_eq (setLIntegral_const _ _)
      have hpq0 : 0 ≤ p / qR := (div_pos hp hqr).le
      rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      refine (ENNReal.rpow_le_rpow hint hpq0).trans_eq ?_; dsimp [M]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq0, ENNReal.mul_rpow_of_nonneg _ _ hpq0,
        ENNReal.mul_rpow_of_nonneg _ _ hpq0, ENNReal.mul_rpow_of_nonneg _ _ hpq0,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul zero_le_two,
        ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
        show -(s * qR) * (p / qR) = -(s * p) by dsimp [qR]; field_simp [hqr.ne'],
        show s * qR * (p / qR) = s * p by dsimp [qR]; field_simp [hqr.ne']]; ring
    refine ((setLIntegral_mono_ae measurable_const.aemeasurable
      (Eventually.of_forall hpt)).trans_eq (setLIntegral_const _ _)).trans
      ((mul_le_mul_right hμ_j _).trans_eq ?_)
    rw [divQ_of_ne_top htop, ← ennreal_rpow_neg_div_mul_self hRj_pos_μ.ne'
      measure_ball_ne_top_of_bounded htop]; ring

private lemma measure_ball_mul_rpow_comb {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (O : X) {r : ℝ}
    (hr : 0 < r) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    (μ (ball O (2 * r))) ^ (divQ p q) * (μ (ball O ((2 : ℝ) ^ 2 * r))) ^ (oneSubDivQ p q) ≤
      μ (ball O ((2 : ℝ) ^ 2 * r)) := by
  by_cases htop : q = ⊤
  · subst htop; rw [divQ_top, oneSubDivQ_top, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have h24 : μ (ball O (2 * r)) ≤ μ (ball O ((2 : ℝ) ^ 2 * r)) :=
      measure_mono (ball_subset_ball (by nlinarith))
    rw [divQ_of_ne_top htop]
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow h24 (div_pos hp hqr).le) _).trans_eq ?_
    rw [← ENNReal.rpow_add (p / q.toReal) (oneSubDivQ p q)
      (measure_ball_pos_of_openPos μ O (by positivity)).ne' measure_ball_ne_top_of_bounded,
      oneSubDivQ_of_ne_top htop, add_sub_cancel, ENNReal.rpow_one]

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma exists_const_relCap_ball_two_mul_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {C_DT : ℝ}, HasDyadicTail μ O s p q C_DT →
      ∀ {r : ℝ}, 0 < r →
        relCap μ s p q (ball O r) (ball O (2 * r)) ≤
          ENNReal.ofReal (C * C_DT) * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hcD_pos : (0 : ℝ) < cD := by
    exact_mod_cast zero_lt_one.trans_le (one_le_doublingConst hD x₀)
  obtain ⟨C_Lip, hC_Lip, hLip⟩ := exists_fracInner_le_of_lipschitz hD hs0 hs1 hq
  let C_in : ℝ := (cD : ℝ) ^ 4 * C_Lip ^ p
  let C_out : ℝ := ((cD : ℝ) ^ 6) ^ (divQ p q) * (cD : ℝ) ^ 6 * (2 : ℝ) ^ (-(s * p))
  refine ⟨C_in + C_out, by positivity, fun O {C_DT} hDT {r} hr ↦ ?_⟩
  have hC_DT1 : 1 ≤ C_DT := (hasDyadicTail_iff.mp hDT).1
  let u : X → ℝ := fatAnnulusCutoff O r
  have hadm : IsCapAdmissible (ball O r) (ball O (2 * r)) u := fatAnnulusCutoff_isCapAdmissible hr
  have hμ4 : μ (ball O ((2 : ℝ) ^ 2 * r)) ≤ (cD : ℝ≥0∞) ^ 4 * μ (ball O r) :=
    (measure_ball_two_pow_mul_le hD 2 O hr).trans_eq (by norm_num)
  have hpart_in : ∫⁻ x in ball O (4 * r), (fracInner μ s q u x) ^ p ∂μ ≤
      ENNReal.ofReal C_in * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
    have hpt : ∀ x, (fracInner μ s q u x) ^ p ≤
        ENNReal.ofReal (C_Lip ^ p) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ := fun x ↦ by
      refine (ENNReal.rpow_le_rpow (hLip (inv_pos.mpr hr).le (fatAnnulusCutoff_lipschitz hr)
        (fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) x) hp.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hC_Lip.le (by positivity),
        ← Real.rpow_mul (inv_pos.mpr hr).le, Real.inv_rpow hr.le,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    refine ((setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall fun x _ ↦
      hpt x)).trans_eq (setLIntegral_const _ _)).trans ((mul_le_mul_right
        (by simpa [show (4 : ℝ) * r = (2 : ℝ) ^ 2 * r by ring] using hμ4) _).trans_eq ?_)
    dsimp [C_in]; rw [div_eq_mul_inv (μ (ball O r)), coe_pow_eq_ofReal 4,
      ENNReal.ofReal_mul (by positivity)]; ring
  have hpart_out : ∫⁻ x in (ball O (4 * r))ᶜ, (fracInner μ s q u x) ^ p ∂μ ≤
      ENNReal.ofReal (C_out * C_DT) * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
    by_cases hcompl : ((ball O (4 * r))ᶜ).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hcompl
      have h4r_y₀ : 4 * r ≤ dist O y₀ := by simpa [mem_ball, dist_comm] using hy₀
      have hdiam2 : ENNReal.ofReal ((2 : ℝ) ^ 2 * r) ≤ ediam (univ : Set X) :=
        (ENNReal.ofReal_le_ofReal (by linarith)).trans ((edist_dist O y₀).symm.trans_le
          (Metric.edist_le_ediam_of_mem (mem_univ O) (mem_univ y₀)))
      let S := {j : ℕ // 2 ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)}
      let A : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ (j + 1) * r) \ ball O ((2 : ℝ) ^ j * r)
      have hcov : (ball O (4 * r))ᶜ ⊆ ⋃ j : S, A j.1 := fun x hx ↦ by
        have hx4 : 4 * r ≤ dist O x := by simpa [mem_ball, dist_comm] using hx
        have hex : ∃ m : ℕ, dist O x < (2 : ℝ) ^ m * r :=
          let ⟨m, hm⟩ := pow_unbounded_of_one_lt (dist O x / r) one_lt_two
          ⟨m, (div_lt_iff₀ hr).mp hm⟩
        classical
        let m := Nat.find hex
        have hm_gt2 : 2 < m := by
          by_contra! hm2
          nlinarith [Nat.find_spec hex, pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two hm2]
        have hj_lb : (2 : ℝ) ^ (m - 1) * r ≤ dist O x :=
          not_lt.mp fun hlt ↦ Nat.find_min hex (by omega : m - 1 < m) hlt
        refine mem_iUnion.mpr ⟨⟨m - 1, by omega, (ENNReal.ofReal_le_ofReal hj_lb).trans
          ((edist_dist O x).symm.trans_le (Metric.edist_le_ediam_of_mem (mem_univ O)
            (mem_univ x)))⟩, by simpa [A, show m - 1 + 1 = m by omega, mem_ball,
              dist_comm] using ⟨Nat.find_spec hex, hj_lb⟩⟩
      have h4r_rpow : ENNReal.ofReal ((2 : ℝ) ^ 2 * r) ^ (-(s * p)) =
          ENNReal.ofReal ((4 : ℝ) ^ (-(s * p))) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          show (2 : ℝ) ^ 2 * r = 4 * r by norm_num, Real.mul_rpow zero_le_four hr.le,
          Real.rpow_neg hr.le]
      let K₀ : ℝ := ((cD : ℝ) ^ 6) ^ (divQ p q) * (2 : ℝ) ^ (s * p) * (cD : ℝ) ^ 2
      have hK₀ : ((cD : ℝ≥0∞) ^ 6) ^ (divQ p q) * ENNReal.ofReal ((2 : ℝ) ^ (s * p)) *
          (cD : ℝ≥0∞) ^ 2 = ENNReal.ofReal K₀ := by
        rw [coe_pow_eq_ofReal 6, ENNReal.ofReal_rpow_of_pos (pow_pos hcD_pos 6),
          coe_pow_eq_ofReal 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      have hOf : ENNReal.ofReal K₀ * ENNReal.ofReal C_DT * ENNReal.ofReal ((4 : ℝ) ^ (-(s * p))) *
          ENNReal.ofReal ((cD : ℝ) ^ 4) = ENNReal.ofReal (C_out * C_DT) := by
        have h24 : (2 : ℝ) ^ (s * p) * (4 : ℝ) ^ (-(s * p)) = (2 : ℝ) ^ (-(s * p)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two]; congr 1; ring
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), show K₀ * C_DT * (4 : ℝ) ^ (-(s * p)) *
          (cD : ℝ) ^ 4 = ((cD : ℝ) ^ 6) ^ (divQ p q) * (cD : ℝ) ^ 6 *
          ((2 : ℝ) ^ (s * p) * (4 : ℝ) ^ (-(s * p))) * C_DT by dsimp [K₀]; ring, h24]
      calc ∫⁻ x in (ball O (4 * r))ᶜ, (fracInner μ s q u x) ^ p ∂μ
        _ ≤ ∑' j : S, ∫⁻ x in A j.1, (fracInner μ s q u x) ^ p ∂μ :=
          (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
        _ ≤ (ENNReal.ofReal K₀ * (μ (ball O (2 * r))) ^ (divQ p q)) * ∑' j : S,
              ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
                (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q) := by
          rw [← ENNReal.tsum_mul_left, ← hK₀]
          exact tsum_le_tsum fun j ↦ outer_shell_bound hD hs0 hp hr hq hadm j.2.1
        _ ≤ (ENNReal.ofReal K₀ * ENNReal.ofReal C_DT *
              ENNReal.ofReal ((2 : ℝ) ^ 2 * r) ^ (-(s * p))) *
              ((μ (ball O (2 * r))) ^ (divQ p q) *
                (μ (ball O ((2 : ℝ) ^ 2 * r))) ^ (oneSubDivQ p q)) := by
          refine (mul_le_mul_right ((hasDyadicTail_iff.mp hDT).2 hr hdiam2) _).trans_eq ?_; ring
        _ ≤ (ENNReal.ofReal K₀ * ENNReal.ofReal C_DT *
              (ENNReal.ofReal ((4 : ℝ) ^ (-(s * p))) * (ENNReal.ofReal (r ^ (s * p)))⁻¹)) *
              (ENNReal.ofReal ((cD : ℝ) ^ 4) * μ (ball O r)) := by
          rw [h4r_rpow, ← coe_pow_eq_ofReal 4]
          exact mul_le_mul_right ((measure_ball_mul_rpow_comb μ O hr hp hq).trans hμ4) _
        _ = ENNReal.ofReal (C_out * C_DT) * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
          rw [div_eq_mul_inv (μ (ball O r)), ← hOf]; ring
    · simp only [Set.not_nonempty_iff_eq_empty.mp hcompl, Measure.restrict_empty,
        lintegral_zero_measure, zero_le]
  refine (relCap_le_of_isCapAdmissible hadm).trans ?_
  rw [fracEnergy_def, ← lintegral_add_compl (s := ball O (4 * r)) _ measurableSet_ball]
  have hpart_in' : ∫⁻ x in ball O (4 * r), (fracInner μ s q u x) ^ p ∂μ ≤
      ENNReal.ofReal (C_in * C_DT) * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
    hpart_in.trans (by
      gcongr; exact le_mul_of_one_le_right (by dsimp [C_in]; positivity) hC_DT1)
  refine (add_le_add hpart_in' hpart_out).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- `Lemma 3.6` (`lem0_6.9`, `main.tex:1166-1203`) under the dyadic tail condition `(D2)`:
for all `0 < s < 1`, `0 < p`, `0 < q ≤ ∞`, and `HasDyadicTail μ O s p q C_DT`,
`relCap μ s p q (ball O r) (ball O (2 * r)) ≤ ENNReal.ofReal C * (μ (ball O r) / r ^ (sp))`. -/
theorem relCap_ball_two_mul_le_of_hasDyadicTail [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X}
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hDT : HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r →
      relCap μ s p q (ball O r) (ball O (2 * r)) ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
  let ⟨C₀, hC₀, hbound⟩ := exists_const_relCap_ball_two_mul_le hD hs0 hs1 hp hq
  ⟨C₀ * C_DT, mul_pos hC₀ (zero_lt_one.trans_le (hasDyadicTail_iff.mp hDT).1),
    fun hr ↦ hbound O hDT hr⟩

/-- `Lemma 3.6` (`lem0_6.9`, `main.tex:1166-1203`) for `0 < q ≤ p < ∞`, with comparison constant
independent of `O` and `r`. -/
theorem relCap_ball_two_mul_le_of_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hqp : q ≤ ENNReal.ofReal p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {r : ℝ}, 0 < r →
      relCap μ s p q (ball O r) (ball O (2 * r)) ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_const_relCap_ball_two_mul_le hD hs0 hs1 hp hq
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨O₀⟩⟩
  · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hEmpty O⟩
  have hDT := fun O ↦ hasDyadicTail_inv_one_sub_of_ge μ O hs0 hq hqp
  exact ⟨C₀ * (1 - (2 : ℝ) ^ (-(s * p)))⁻¹,
    mul_pos hC₀ (zero_lt_one.trans_le (hasDyadicTail_iff.mp (hDT O₀)).1),
    fun O {_} hr ↦ hbound O (hDT O) hr⟩

/-- Unified `Lemma 3.6` (`lem0_6.9`, `main.tex:1166-1203`): covers both `0 < q ≤ p < ∞` and
`0 < p < q ≤ ∞` under `HasDyadicTail`. -/
theorem relCap_ball_two_mul_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X}
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r →
      relCap μ s p q (ball O r) (ball O (2 * r)) ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
  hTail.elim (fun hqp ↦ let ⟨C, hC, hb⟩ := relCap_ball_two_mul_le_of_le hD hs0 hs1 hp hq hqp
    ⟨C, hC, fun hr ↦ hb O hr⟩) (relCap_ball_two_mul_le_of_hasDyadicTail hD hs0 hs1 hp hq)

/-- Pointwise scale-optimization bound behind `Corollary 3.7` (`ps<1`, `main.tex:1227-1253`). -/
theorem relCap_ball_le_of_le_two_mul [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X}
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r r' R : ℝ}, 0 < r → r ≤ r' → 2 * r' ≤ R →
      relCap μ s p q (ball O r) (ball O R) ≤
        ENNReal.ofReal C * (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) :=
  let ⟨C, hC, hbound⟩ := relCap_ball_two_mul_le hD hs0 hs1 hp hq hTail
  ⟨C, hC, fun hr hrr' h2r' ↦ (relCap_mono μ s p q (ball_subset_ball hrr')
    (ball_subset_ball h2r')).trans (hbound (hr.trans_le hrr'))⟩

private lemma relCap_ball_le_iInf_of_pointwise {μ : Measure X} (O : X) {s p C : ℝ}
    {q : ℝ≥0∞} {r R : ℝ} (hC : 0 < C)
    (hpt : ∀ {r' : ℝ}, r ≤ r' → 2 * r' ≤ R →
      relCap μ s p q (ball O r) (ball O R) ≤
        ENNReal.ofReal C * (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)))) :
    relCap μ s p q (ball O r) (ball O R) ≤ ENNReal.ofReal C *
      ⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R), μ (ball O r') / ENNReal.ofReal (r' ^ (s * p)) := by
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top)]
  exact le_iInf₂ fun r' ⟨hrr', h2r'⟩ ↦ (ENNReal.div_le_iff_le_mul (Or.inl hC0)
    (Or.inl ENNReal.ofReal_ne_top)).mpr ((hpt hrr' h2r').trans_eq (mul_comm _ _))

/-- `Corollary 3.7` (`ps<1`, `main.tex:1227-1253`) for `0 < q ≤ p < ∞`, with comparison constant
independent of `O`, `r`, and `R`. -/
theorem relCap_ball_le_iInf_of_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (hqp : q ≤ ENNReal.ofReal p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {r R : ℝ}, 0 < r → 2 * r ≤ R →
      relCap μ s p q (ball O r) (ball O R) ≤
        ENNReal.ofReal C * ⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) :=
  let ⟨C, hC, hbound⟩ := relCap_ball_two_mul_le_of_le hD hs0 hs1 hp hq hqp
  ⟨C, hC, fun O {_ _} hr _ ↦ relCap_ball_le_iInf_of_pointwise O hC fun hrr' h2r' ↦
    (relCap_mono μ s p q (ball_subset_ball hrr') (ball_subset_ball h2r')).trans
      (hbound O (hr.trans_le hrr'))⟩

/-- Unified `Corollary 3.7` (`ps<1`, `main.tex:1227-1253`): infimum upper bound for fat annuli
covering both `0 < q ≤ p < ∞` and `0 < p < q ≤ ∞` under `HasDyadicTail`. -/
theorem relCap_ball_le_iInf [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X}
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R : ℝ}, 0 < r → 2 * r ≤ R →
      relCap μ s p q (ball O r) (ball O R) ≤
        ENNReal.ofReal C * ⨅ (r' : ℝ) (_ : r ≤ r' ∧ 2 * r' ≤ R),
          (μ (ball O r') / ENNReal.ofReal (r' ^ (s * p))) :=
  let ⟨C, hC, hbound⟩ := relCap_ball_le_of_le_two_mul hD hs0 hs1 hp hq hTail
  ⟨C, hC, fun hr _ ↦ relCap_ball_le_iInf_of_pointwise O hC fun hrr' h2r' ↦ hbound hr hrr' h2r'⟩

end FatAnnuliUpper

end Papers.arxiv_2610_24752

end

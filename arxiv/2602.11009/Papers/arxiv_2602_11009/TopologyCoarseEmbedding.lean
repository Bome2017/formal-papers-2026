module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
public import Papers.arxiv_2602_11009.TopologyMarkushevichOperator

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Coarser Locally Convex Embedding and Shift Intertwining

This module constructs the continuous injective embedding `markushevichCoarseCLM : X →L[ℂ] Lp1C`
and the synthesis map `evenSynthesisCLM : Lp1C →L[ℂ] X` for a bounded Markushevich basis `(e, f)`
on a complex Banach space `X` (`arXiv:2602.11009v1`, Section 3, `thm:topology_sensitive`).

1. **Super-exponential weights `wEven` and analysis maps**: defines the triangular-power weights
   `wEven k = 2 ^ (-(k * (k + 1) / 2))`, coordinate evaluations `lpEvalCLM`, the even analysis
   operator `evenAnalysisCLM`, and the analytic diagonal evaluation operator `diagAnalysisCLM`.
2. **Injectivity and periodic-point density**: defines `markushevichCoarseCLM`, proves
   injectivity (`markushevichCoarseCLM_injective`) via asymptotic comparison of `zSeq r ^ m` and
   `wEven m`, and proves density of periodic points in the induced coarser topology
   (`dense_periodicPoints_coarseTopology`).
3. **Intertwining with the backward shift semigroup**: defines `lp1ScaleCLM`, `evenWeightCLM`,
   `halfShiftCLM`, and `evenSynthesisCLM`, and proves that `markushevichCoarseCLM` intertwines
   the forward evolution of `markushevichGenCLM` on the image of `evenSynthesisCLM` with the
   exponential of `2 • lpOneBackwardShift` (`intertwine_realOperator_markushevichGen`).

## Main declarations

- `Papers.arxiv_2602_11009.wEven`, `Papers.arxiv_2602_11009.wEven_mul_two_pow`,
  `Papers.arxiv_2602_11009.wEven_shift_rel`: super-exponentially decaying weights.
- `Papers.arxiv_2602_11009.lpEvalCLM`, `Papers.arxiv_2602_11009.evenAnalysisCLM`,
  `Papers.arxiv_2602_11009.diagFunctional`, `Papers.arxiv_2602_11009.diagAnalysisCLM`:
  coordinate evaluation and analysis operators into `Lp1C`.
- `Papers.arxiv_2602_11009.markushevichCoarseCLM`,
  `Papers.arxiv_2602_11009.markushevichCoarseCLM_injective`,
  `Papers.arxiv_2602_11009.dense_periodicPoints_coarseTopology`: injective embedding into `Lp1C`
  and density of periodic points in the coarser topology.
- `Papers.arxiv_2602_11009.lp1ScaleCLM`, `Papers.arxiv_2602_11009.evenWeightCLM`,
  `Papers.arxiv_2602_11009.halfShiftCLM`, `Papers.arxiv_2602_11009.evenSynthesisCLM`,
  `Papers.arxiv_2602_11009.intertwine_realOperator_markushevichGen`: weighted backward-shift
  intertwining on `evenSynthesisCLM`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 3 (`sec:topology_dependence`, `thm:topology_sensitive`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-- Super-exponentially decaying weights `wEven k = (1 / 2) ^ (k * (k + 1) / 2)`. -/
def wEven (k : ℕ) : ℂ := (1 / 2 : ℂ) ^ (k * (k + 1) / 2)

/-- Norm of `wEven k`. -/
theorem norm_wEven (k : ℕ) : ‖wEven k‖ = (1 / 2 : ℝ) ^ (k * (k + 1) / 2) := by simp [wEven]

private lemma norm_wEven_le_half_pow (k : ℕ) : ‖wEven k‖ ≤ (1 / 2 : ℝ) ^ k := by
  have h : 2 * k ≤ k * (k + 1) := by cases k with | zero => simp | succ m => nlinarith
  rw [norm_wEven]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- Uniform bound `‖wEven k‖ ≤ 1`. -/
theorem norm_wEven_le_one (k : ℕ) : ‖wEven k‖ ≤ 1 :=
  (norm_wEven_le_half_pow k).trans (pow_le_one₀ (by positivity) (by norm_num))

/-- Nonvanishing of `wEven k` for every `k : ℕ`. -/
theorem wEven_ne_zero (k : ℕ) : wEven k ≠ 0 := pow_ne_zero _ (by norm_num)

/-- Cancellation identity `wEven k * 2 ^ (k * (k + 1) / 2) = 1`. -/
theorem wEven_mul_two_pow (k : ℕ) : wEven k * (2 : ℂ) ^ (k * (k + 1) / 2) = 1 := by
  rw [wEven, ← mul_pow]; norm_num

/-- Shift recurrence `wEven k * (1 / 2 ^ k) = 2 * wEven (k + 1)`. -/
theorem wEven_shift_rel (k : ℕ) : wEven k * ((1 : ℂ) / (2 : ℂ) ^ k) = 2 * wEven (k + 1) := by
  have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + k + 1 := by
    rw [show (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num), Nat.add_assoc]
  rw [wEven, wEven, show k + 1 + 1 = k + 2 by omega, htri, pow_add, pow_add, pow_one]
  simp only [one_div, inv_pow]; ring_nf

/-- Continuous linear evaluation functional `u ↦ u m` on `Lp1C`. -/
def lpEvalCLM (m : ℕ) : Lp1C →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) u m

/-- Coordinate evaluation formula for `lpEvalCLM`. -/
@[simp]
theorem lpEvalCLM_apply (m : ℕ) (u : Lp1C) : lpEvalCLM m u = u m := by rfl

private lemma norm_evenAnalysis_term_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → StrongDual ℂ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (m : ℕ) :
    ‖wEven m * f (2 * (m + 1)) x‖ ≤ (5 * ‖x‖) * (1 / 2 : ℝ) ^ m := by
  rw [norm_mul]
  have hfm := (f (2 * (m + 1))).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (hf_norm (2 * (m + 1))) (norm_nonneg x))
  have hwm := norm_wEven_le_half_pow m
  calc ‖wEven m‖ * ‖f (2 * (m + 1)) x‖ ≤ (1 / 2 : ℝ) ^ m * (5 * ‖x‖) := by gcongr
    _ = (5 * ‖x‖) * (1 / 2 : ℝ) ^ m := by ring

/-- Bounded linear operator extracting the weighted even Markushevich coordinates
`m ↦ wEven m * f (2 * (m + 1)) x` into `Lp1C`. -/
def evenAnalysisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℂ] Lp1C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨show PreLp (fun _ : ℕ ↦ ℂ) from fun m ↦ wEven m * f (2 * (m + 1)) x, by
          change Memℓp (fun m : ℕ ↦ wEven m * f (2 * (m + 1)) x) 1
          rw [memℓp_gen_iff (by norm_num)]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun m ↦ by
              rw [ENNReal.toReal_one, Real.rpow_one]
              exact norm_evenAnalysis_term_le hf_norm x m)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 * ‖x‖))⟩
      map_add' := fun x y ↦ by
        ext m
        rw [lp.coeFn_add, Pi.add_apply]
        change wEven m * f (2 * (m + 1)) (x + y) =
          wEven m * f (2 * (m + 1)) x + wEven m * f (2 * (m + 1)) y
        rw [map_add, mul_add]
      map_smul' := fun c x ↦ by
        ext m
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change wEven m * f (2 * (m + 1)) (c • x) = c * (wEven m * f (2 * (m + 1)) x)
        rw [map_smul, smul_eq_mul]
        ring }
    10 fun x ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hgeom : HasSum (fun m : ℕ ↦ (5 * ‖x‖) * (1 / 2 : ℝ) ^ m) (10 * ‖x‖) := by
        convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_left (5 * ‖x‖) using 1
        norm_num; ring
      have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (norm_evenAnalysis_term_le hf_norm x) hgeom.summable
      exact (hsum.tsum_le_tsum (norm_evenAnalysis_term_le hf_norm x)
        hgeom.summable).trans_eq hgeom.tsum_eq

/-- Coordinate formula for `evenAnalysisCLM`. -/
theorem evenAnalysisCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (m : ℕ) :
    evenAnalysisCLM f hf_norm x m = wEven m * f (2 * (m + 1)) x := by rfl

/-- Sequence of functionals indexing `f 0` and the scaled odd functionals
`(1 / 2) ^ (k + 1) • f (2 * k + 1)`. -/
def diagFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) : ℕ → StrongDual ℂ X
  | 0 => f 0
  | k + 1 => ((1 / 2 : ℂ) ^ (k + 1)) • f (2 * k + 1)

/-- Value of `diagFunctional f` at `0`. -/
@[simp]
theorem diagFunctional_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) : diagFunctional f 0 = f 0 := by rfl

/-- Value of `diagFunctional f` at `k + 1`. -/
@[simp]
theorem diagFunctional_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (k : ℕ) :
    diagFunctional f (k + 1) = ((1 / 2 : ℂ) ^ (k + 1)) • f (2 * k + 1) := by rfl

private lemma norm_diagFunctional_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → StrongDual ℂ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (r : ℕ) (x : X) :
    ‖diagFunctional f r x‖ ≤ (5 * ‖x‖) * (1 / 2 : ℝ) ^ r := by
  cases r with
  | zero =>
    simp only [diagFunctional_zero, pow_zero, mul_one]
    exact (f 0).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hf_norm 0) (norm_nonneg x))
  | succ k =>
    simp only [diagFunctional_succ, smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one,
      Complex.norm_ofNat]
    have hfk := (f (2 * k + 1)).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right (hf_norm (2 * k + 1)) (norm_nonneg x))
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖f (2 * k + 1) x‖
        ≤ (1 / 2 : ℝ) ^ (k + 1) * (5 * ‖x‖) := by gcongr
      _ = (5 * ‖x‖) * (1 / 2 : ℝ) ^ (k + 1) := by ring

private lemma norm_diagAnalysis_term_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → StrongDual ℂ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (r : ℕ) :
    ‖(diagFunctional f r x) • zExpVec r‖ ≤ (10 * ‖x‖) * (1 / 2 : ℝ) ^ r := by
  rw [norm_smul]
  have hdr := norm_diagFunctional_apply_le hf_norm r x
  have hzr : ‖zExpVec r‖ ≤ 2 := norm_expVec_le _ _
  calc ‖diagFunctional f r x‖ * ‖zExpVec r‖ ≤ ((5 * ‖x‖) * (1 / 2 : ℝ) ^ r) * 2 := by gcongr
    _ = (10 * ‖x‖) * (1 / 2 : ℝ) ^ r := by ring

/-- Bounded linear operator mapping `x : X` to the series `∑' r, diagFunctional f r x • zExpVec r`
in `Lp1C`. -/
def diagAnalysisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℂ] Lp1C :=
  geomSeriesCLM (diagFunctional f) zExpVec 10 (norm_diagAnalysis_term_le hf_norm)

/-- Coordinate formula for `diagAnalysisCLM`. -/
theorem diagAnalysisCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (m : ℕ) :
    diagAnalysisCLM f hf_norm x m = ∑' r : ℕ, diagFunctional f r x * zSeq r ^ m := by
  rw [← lpEvalCLM_apply, diagAnalysisCLM, geomSeriesCLM_apply,
    (lpEvalCLM m).map_tsum (summable_geomSeriesCLM _ _ 10 (norm_diagAnalysis_term_le hf_norm) x)]
  exact tsum_congr fun r ↦ by rw [map_smul, lpEvalCLM_apply, expVec_apply, smul_eq_mul]

/-- The continuous linear embedding `markushevichCoarseCLM = evenAnalysisCLM + diagAnalysisCLM`
from `X` into `Lp1C` used to induce the strictly coarser locally convex topology on `X`. -/
def markushevichCoarseCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℂ] Lp1C :=
  evenAnalysisCLM f hf_norm + diagAnalysisCLM f hf_norm

/-- Pointwise decomposition of `markushevichCoarseCLM`. -/
theorem markushevichCoarseCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) :
    markushevichCoarseCLM f hf_norm x = evenAnalysisCLM f hf_norm x + diagAnalysisCLM f hf_norm x :=
  by rfl

/-- Injectivity of `markushevichCoarseCLM` whenever the dual sequence `f` is total. -/
theorem markushevichCoarseCLM_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → StrongDual ℂ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hf_tot : ∀ x : X, (∀ n : ℕ, f n x = 0) → x = 0) :
    Function.Injective (markushevichCoarseCLM f hf_norm) := by
  classical
  let J := markushevichCoarseCLM f hf_norm
  intro x y hxy
  rw [← sub_eq_zero]
  let v : X := x - y
  have hJv : J v = 0 := by rw [map_sub, hxy, sub_self]
  let a : ℕ → ℂ := fun r ↦ diagFunctional f r v
  have ha_sum : Summable fun r : ℕ ↦ ‖a r‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ norm_diagFunctional_apply_le hf_norm r v)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 * ‖v‖))
  have hJv_coord : ∀ m : ℕ, wEven m * f (2 * (m + 1)) v + ∑' r : ℕ, a r * zSeq r ^ m = 0 :=
    fun m ↦ by
      have hm := congrArg (fun u : Lp1C ↦ u m) hJv
      simpa only [J, markushevichCoarseCLM, add_apply, lp.coeFn_add, Pi.add_apply,
        evenAnalysisCLM_apply, diagAnalysisCLM_apply, lp.coeFn_zero, Pi.zero_apply] using hm
  have hdiag_bound : ∀ m : ℕ,
      ‖∑' r : ℕ, a r * zSeq r ^ m‖ ≤ (5 * ‖v‖) * (1 / 2 : ℝ) ^ (m * (m + 1) / 2) := fun m ↦ by
    rw [eq_neg_of_add_eq_zero_right (hJv_coord m), norm_neg, norm_mul, norm_wEven]
    have hfv := (f (2 * (m + 1))).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hf_norm (2 * (m + 1))) (norm_nonneg v))
    calc (1 / 2 : ℝ) ^ (m * (m + 1) / 2) * ‖f (2 * (m + 1)) v‖
        ≤ (1 / 2 : ℝ) ^ (m * (m + 1) / 2) * (5 * ‖v‖) := by gcongr
      _ = (5 * ‖v‖) * (1 / 2 : ℝ) ^ (m * (m + 1) / 2) := by ring
  have ha_zero : ∀ r : ℕ, a r = 0 := by
    by_contra hnot
    push Not at hnot
    let r₀ : ℕ := Nat.find hnot
    have hr₀_ne : a r₀ ≠ 0 := Nat.find_spec hnot
    have hr₀_min : ∀ r < r₀, a r = 0 := fun r hr ↦ not_not.mp (Nat.find_min hnot hr)
    let ρ : ℝ := ‖zSeq r₀‖
    have hρ_pos : 0 < ρ := norm_zSeq_pos r₀
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hρ_pos)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have htail_sum : Summable fun d : ℕ ↦ ‖a (d + 1 + r₀)‖ :=
      ha_sum.comp_injective fun i j hij ↦ by omega
    let tailSum : ℝ := ∑' d : ℕ, ‖a (d + 1 + r₀)‖
    have htail_nonneg : 0 ≤ tailSum := tsum_nonneg fun _ ↦ norm_nonneg _
    let C : ℝ := 5 * ‖v‖ + tailSum + 1
    have hC_pos : 0 < C := by positivity
    have hbound_m : ∀ m : ℕ, 2 * N ≤ m → ‖a r₀‖ ≤ C * (1 / 2 : ℝ) ^ m := fun m hm ↦ by
      let g : ℕ → ℂ := fun r ↦ a r * zSeq r ^ m
      have hg_norm_sum : Summable fun r : ℕ ↦ ‖g r‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) ((norm_zSeq_lt_half r).le.trans (by norm_num)))) ha_sum
      have hg_sum : Summable g := Summable.of_norm hg_norm_sum
      have hfin0 : ∑ r ∈ Finset.range r₀, g r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by simp [g, hr₀_min r (Finset.mem_range.mp hr)]
      have hsplit2 := (hg_sum.comp_injective (fun i j (hij : i + r₀ = j + r₀) ↦ by
        omega)).tsum_eq_zero_add
      simp only [Function.comp_apply, Nat.zero_add] at hsplit2
      have hlead : a r₀ * zSeq r₀ ^ m = (∑' r : ℕ, g r) - ∑' d : ℕ, g (d + 1 + r₀) := by
        rw [(hg_sum.sum_add_tsum_nat_add r₀).symm, hfin0, zero_add, hsplit2]; ring
      have hg_tail_norm : Summable fun d : ℕ ↦ ‖g (d + 1 + r₀)‖ :=
        hg_norm_sum.comp_injective fun i j hij ↦ by omega
      have htri_ineq : ‖a r₀‖ * ρ ^ m ≤ ‖∑' r : ℕ, g r‖ + ∑' d : ℕ, ‖g (d + 1 + r₀)‖ := by
        calc ‖a r₀‖ * ρ ^ m = ‖(∑' r : ℕ, g r) - ∑' d : ℕ, g (d + 1 + r₀)‖ := by
              rw [← hlead, norm_mul, norm_pow]
          _ ≤ ‖∑' r : ℕ, g r‖ + ‖∑' d : ℕ, g (d + 1 + r₀)‖ := norm_sub_le _ _
          _ ≤ ‖∑' r : ℕ, g r‖ + ∑' d : ℕ, ‖g (d + 1 + r₀)‖ := by
              gcongr; exact norm_tsum_le_tsum_norm hg_tail_norm
      have hterm2 : ∑' d : ℕ, ‖g (d + 1 + r₀)‖ ≤ tailSum * ((1 / 2 : ℝ) ^ m * ρ ^ m) := by
        have hle_each : ∀ d : ℕ,
            ‖g (d + 1 + r₀)‖ ≤ ‖a (d + 1 + r₀)‖ * ((1 / 2 : ℝ) ^ m * ρ ^ m) := fun d ↦ by
          rw [norm_mul, norm_pow]
          have hz_le : ‖zSeq (d + 1 + r₀)‖ ≤ (1 / 2 : ℝ) * ρ := by
            have h1 := norm_zSeq_add_le r₀ (d + 1)
            rw [show r₀ + (d + 1) = d + 1 + r₀ by omega] at h1
            have hpow : (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 := by
              simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
                (show 1 ≤ d + 1 by omega)
            exact h1.trans (mul_le_mul_of_nonneg_right hpow hρ_pos.le)
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) hz_le m).trans_eq (mul_pow _ _ _)) (norm_nonneg _)
        exact (hg_tail_norm.tsum_le_tsum hle_each (htail_sum.mul_right _)).trans_eq
          (htail_sum.tsum_mul_right _)
      have hterm1 : ‖∑' r : ℕ, g r‖ ≤ (5 * ‖v‖) * ((1 / 2 : ℝ) ^ m * ρ ^ m) := by
        have hexp_ge : N * m ≤ m * (m + 1) / 2 := by
          have : 2 * (N * m) ≤ m * (m + 1) := by nlinarith
          omega
        have hpow1 : (1 / 2 : ℝ) ^ (m * (m + 1) / 2) ≤ (1 / 2 : ℝ) ^ m * ρ ^ m := by
          calc (1 / 2 : ℝ) ^ (m * (m + 1) / 2) ≤ (1 / 2 : ℝ) ^ (N * m) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
            _ = ((1 / 2 : ℝ) ^ N) ^ m := pow_mul _ _ _
            _ ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (by positivity) hN.le m
            _ = (1 / 2 : ℝ) ^ m * ρ ^ m := by rw [div_eq_inv_mul, mul_pow, one_div]
        exact (hdiag_bound m).trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
      have hC_le : 5 * ‖v‖ + tailSum ≤ C := by dsimp [C]; linarith
      have hcomb : ‖a r₀‖ * ρ ^ m ≤ (C * (1 / 2 : ℝ) ^ m) * ρ ^ m := by
        calc ‖a r₀‖ * ρ ^ m ≤ (5 * ‖v‖ + tailSum) * ((1 / 2 : ℝ) ^ m * ρ ^ m) := by
              linarith [htri_ineq, add_le_add hterm1 hterm2]
          _ ≤ C * ((1 / 2 : ℝ) ^ m * ρ ^ m) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = (C * (1 / 2 : ℝ) ^ m) * ρ ^ m := by ring
      exact le_of_mul_le_mul_right hcomb (pow_pos hρ_pos m)
    obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one
      (div_pos (norm_pos_iff.mpr hr₀_ne) (by positivity : 0 < 2 * C))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    let m := max (2 * N) m₁
    have hlt_m : C * (1 / 2 : ℝ) ^ m < ‖a r₀‖ / 2 := by
      calc C * (1 / 2 : ℝ) ^ m ≤ C * (1 / 2 : ℝ) ^ m₁ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)) hC_pos.le
        _ < C * (‖a r₀‖ / (2 * C)) := mul_lt_mul_of_pos_left hm₁ hC_pos
        _ = ‖a r₀‖ / 2 := by field_simp [hC_pos.ne']
    have ha_pos : 0 < ‖a r₀‖ := norm_pos_iff.mpr hr₀_ne
    linarith [hbound_m m (le_max_left _ _), hlt_m, ha_pos]
  have hfodd : ∀ k : ℕ, f (2 * k + 1) v = 0 := fun k ↦ by
    have hk := ha_zero (k + 1)
    simp only [a, diagFunctional_succ, smul_apply, smul_eq_mul, mul_eq_zero] at hk
    exact hk.resolve_left (pow_ne_zero _ (by norm_num))
  have hfeven : ∀ k : ℕ, f (2 * (k + 1)) v = 0 := fun k ↦ by
    have hk := hJv_coord k
    simp_rw [ha_zero, zero_mul, tsum_zero, add_zero, mul_eq_zero] at hk
    exact hk.resolve_left (wEven_ne_zero k)
  refine hf_tot v fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ha_zero 0
  · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · rw [show n = 2 * ((n / 2 - 1) + 1) by omega]; exact hfeven (n / 2 - 1)
    · rw [show n = 2 * (n / 2) + 1 by omega]; exact hfodd (n / 2)

private lemma markushevichCoarseCLM_odd_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {e : ℕ → X} {f : ℕ → StrongDual ℂ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) (k : ℕ) :
    markushevichCoarseCLM f hf_norm (e (2 * k + 1)) =
      ((1 / 2 : ℂ) ^ (k + 1)) • zExpVec (k + 1) := by
  have heven : evenAnalysisCLM f hf_norm (e (2 * k + 1)) = 0 := by
    ext m
    rw [evenAnalysisCLM_apply, hbi (2 * (m + 1)) (2 * k + 1), ite_eq_right_iff.mpr (by omega),
      mul_zero, lp.coeFn_zero, Pi.zero_apply]
  have hdiag : diagAnalysisCLM f hf_norm (e (2 * k + 1)) =
      ((1 / 2 : ℂ) ^ (k + 1)) • zExpVec (k + 1) := by
    rw [diagAnalysisCLM, geomSeriesCLM_apply, tsum_eq_single (k + 1)]
    · simp [diagFunctional_succ, hbi (2 * k + 1) (2 * k + 1)]
    · intro r hr
      cases r with
      | zero =>
        simp only [diagFunctional_zero]
        rw [hbi 0 (2 * k + 1), ite_eq_right_iff.mpr (by omega), zero_smul]
      | succ j =>
        have hj : j ≠ k := fun h ↦ hr (congrArg Nat.succ h)
        simp only [diagFunctional_succ, smul_apply, smul_eq_mul]
        rw [hbi (2 * j + 1) (2 * k + 1), ite_eq_right_iff.mpr (by omega), mul_zero, zero_smul]
  simp [markushevichCoarseCLM, heven, hdiag]

private lemma dense_induced_of_dense_image {X Y : Type*} [TopologicalSpace Y] (J : X → Y)
    {A : Set X} (hA : Dense (J '' A)) :
    @Dense X (TopologicalSpace.induced J inferInstance) A := by
  rw [@dense_iff_inter_open X (TopologicalSpace.induced J inferInstance)]
  rintro U ⟨V, hV_open, rfl⟩ ⟨x₀, hx₀⟩
  obtain ⟨_, hyV, a, haA, rfl⟩ := hA.inter_open_nonempty V hV_open ⟨J x₀, hx₀⟩
  exact ⟨a, hyV, haA⟩

/-- Density of the periodic points of `ofBoundedComplex (markushevichGenCLM ...)` in the
coarser topology induced by `markushevichCoarseCLM`. -/
theorem dense_periodicPoints_coarseTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    {e : ℕ → X} {f : ℕ → StrongDual ℂ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) :
    @Dense X (TopologicalSpace.induced (markushevichCoarseCLM f hf_norm) inferInstance)
      (periodicPoints (ofBoundedComplex (markushevichGenCLM e f he_norm hf_norm))) := by
  let J := markushevichCoarseCLM f hf_norm
  refine dense_induced_of_dense_image J (dense_span_zExpVec_succ.mono ?_)
  have hsub_span : Submodule.span ℂ (Set.range fun k : ℕ ↦ zExpVec (k + 1)) ≤
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ e (2 * k + 1))).map J.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨((2 : ℂ) ^ (k + 1)) • e (2 * k + 1),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
    change J (((2 : ℂ) ^ (k + 1)) • e (2 * k + 1)) = zExpVec (k + 1)
    rw [map_smul, markushevichCoarseCLM_odd_basis hf_norm hbi k, smul_smul, ← mul_pow]
    norm_num
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hsub_span hy
  exact ⟨x, odd_span_subset_periodicPoints he_norm hf_norm hbi hx, rfl⟩

/-- Diagonal bounded scaling operator `(u ↦ (k ↦ w k * u k))` on `Lp1C` for uniformly
bounded weights `‖w k‖ ≤ 1`. -/
def lp1ScaleCLM (w : ℕ → ℂ) (hw : ∀ k : ℕ, ‖w k‖ ≤ 1) : Lp1C →L[ℂ] Lp1C :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨show PreLp (fun _ : ℕ ↦ ℂ) from fun k ↦ w k * u k, by
          change Memℓp (fun k : ℕ ↦ w k * u k) 1
          rw [memℓp_gen_iff (by norm_num)]
          have hu : Summable fun k : ℕ ↦ ‖u k‖ := by
            simpa using (memℓp_gen_iff (by norm_num)).mp u.2
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hu
          rw [ENNReal.toReal_one, Real.rpow_one, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hw k)⟩
      map_add' := fun u v ↦ by ext k; exact mul_add (w k) (u k) (v k)
      map_smul' := fun c u ↦ by
        ext k; change w k * (c * u k) = c * (w k * u k); ring }
    1 fun u ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, one_mul,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hu : Summable fun k : ℕ ↦ ‖u k‖ := by
        simpa using (memℓp_gen_iff (by norm_num)).mp u.2
      have hle : ∀ k : ℕ, ‖w k * u k‖ ≤ ‖u k‖ := fun k ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw k)
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu).tsum_le_tsum hle hu

/-- Coordinate formula for `lp1ScaleCLM`. -/
@[simp]
theorem lp1ScaleCLM_apply (w : ℕ → ℂ) (hw : ∀ k : ℕ, ‖w k‖ ≤ 1) (u : Lp1C) (k : ℕ) :
    lp1ScaleCLM w hw u k = w k * u k := by
  rfl

/-- Diagonal scaling by `wEven` on `Lp1C`. -/
def evenWeightCLM : Lp1C →L[ℂ] Lp1C :=
  lp1ScaleCLM wEven norm_wEven_le_one

/-- Coordinate formula for `evenWeightCLM`. -/
@[simp]
theorem evenWeightCLM_apply (u : Lp1C) (k : ℕ) :
    evenWeightCLM u k = wEven k * u k := by
  rfl

/-- Weighted backward shift `(u ↦ (k ↦ (1 / 2 ^ k) * u (k + 1)))` on `Lp1C`. -/
def halfShiftCLM : Lp1C →L[ℂ] Lp1C :=
  (lp1ScaleCLM (fun k : ℕ ↦ (1 : ℂ) / (2 : ℂ) ^ k) fun k ↦ by
    rw [norm_div, norm_one, norm_pow, Complex.norm_ofNat, ← one_div_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)).comp Dynamics.lpOneBackwardShift

/-- Coordinate formula for `halfShiftCLM`. -/
@[simp]
theorem halfShiftCLM_apply (u : Lp1C) (k : ℕ) :
    halfShiftCLM u k = (1 : ℂ) / (2 : ℂ) ^ k * u (k + 1) := by
  rfl

private lemma summable_evenSynthesis_term {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {e : ℕ → X} (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (c : Lp1C) :
    Summable fun k : ℕ ↦ (c k) • e (2 * (k + 1)) := by
  have hc : Summable fun k : ℕ ↦ ‖c k‖ := by
    simpa using (memℓp_gen_iff (by norm_num)).mp c.2
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ 3 * ‖c k‖) (hc.mul_left 3) fun k ↦ ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (he_norm _) (norm_nonneg _)

/-- Bounded linear synthesis operator `c ↦ ∑' k, c k • e (2 * (k + 1))` from `Lp1C` into `X`. -/
def evenSynthesisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (e : ℕ → X) (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) : Lp1C →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' k : ℕ, (c k) • e (2 * (k + 1))
      map_add' := fun c d ↦ by
        rw [← (summable_evenSynthesis_term he_norm c).tsum_add
          (summable_evenSynthesis_term he_norm d)]
        exact tsum_congr fun k ↦ add_smul (c k) (d k) _
      map_smul' := fun a c ↦ by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have hpull : (fun k : ℕ ↦ (a * c k) • e (2 * (k + 1))) =
            fun k : ℕ ↦ a • (c k) • e (2 * (k + 1)) := by ext k; rw [smul_smul]
        rw [hpull, (summable_evenSynthesis_term he_norm c).tsum_const_smul a] }
    3 fun c ↦ by
      have hc : Summable fun k : ℕ ↦ ‖c k‖ := by
        simpa using (memℓp_gen_iff (by norm_num)).mp c.2
      have hle : ∀ k : ℕ, ‖(c k) • e (2 * (k + 1))‖ ≤ 3 * ‖c k‖ := fun k ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (he_norm _) (norm_nonneg _)
      have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hc.mul_left 3)
      have hnorm : ‖c‖ = ∑' k : ℕ, ‖c k‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num)]
        simp
      calc ‖∑' k : ℕ, (c k) • e (2 * (k + 1))‖
          ≤ ∑' k : ℕ, ‖(c k) • e (2 * (k + 1))‖ := norm_tsum_le_tsum_norm hsum
        _ ≤ ∑' k : ℕ, 3 * ‖c k‖ := hsum.tsum_le_tsum hle (hc.mul_left 3)
        _ = 3 * ‖c‖ := by rw [hc.tsum_mul_left, hnorm]

/-- Series expansion formula for `evenSynthesisCLM`. -/
theorem evenSynthesisCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (e : ℕ → X) (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (c : Lp1C) :
    evenSynthesisCLM e he_norm c = ∑' k : ℕ, (c k) • e (2 * (k + 1)) := by
  rfl

/-- Semigroup intertwining identity: on the range of `evenSynthesisCLM`, the coarse embedding
`markushevichCoarseCLM` intertwines `exp(t G)` with `exp((2 * t) • lpOneBackwardShift)` via
`evenWeightCLM`. -/
theorem intertwine_realOperator_markushevichGen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    {e : ℕ → X} {f : ℕ → StrongDual ℂ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) {t : ℝ} (ht : 0 ≤ t) (c : Lp1C) :
    markushevichCoarseCLM f hf_norm
      ((ofBoundedComplex (markushevichGenCLM e f he_norm hf_norm)).realOperator t
        (evenSynthesisCLM e he_norm c)) =
      (NormedSpace.exp (((2 * t : ℝ) : ℂ) • Dynamics.lpOneBackwardShift))
        (evenWeightCLM c) := by
  let E := evenSynthesisCLM e he_norm
  let G := markushevichGenCLM e f he_norm hf_norm
  let J := markushevichCoarseCLM f hf_norm
  have hf0 : ∀ u : Lp1C, f 0 (E u) = 0 := fun u ↦ by
    change f 0 (∑' k : ℕ, (u k) • e (2 * (k + 1))) = 0
    rw [(f 0).map_tsum (summable_evenSynthesis_term he_norm u)]
    have h0 : ∀ k : ℕ, f 0 ((u k) • e (2 * (k + 1))) = 0 := fun k ↦ by
      rw [map_smul, hbi 0 (2 * (k + 1)), ite_eq_right_iff.mpr (by omega), smul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfodd : ∀ (u : Lp1C) (m : ℕ), f (2 * m + 1) (E u) = 0 := fun u m ↦ by
    change f (2 * m + 1) (∑' k : ℕ, (u k) • e (2 * (k + 1))) = 0
    rw [(f (2 * m + 1)).map_tsum (summable_evenSynthesis_term he_norm u)]
    have h0 : ∀ k : ℕ, f (2 * m + 1) ((u k) • e (2 * (k + 1))) = 0 := fun k ↦ by
      rw [map_smul, hbi (2 * m + 1) (2 * (k + 1)), ite_eq_right_iff.mpr (by omega), smul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfeven : ∀ (u : Lp1C) (m : ℕ), f (2 * (m + 1)) (E u) = u m := fun u m ↦ by
    change f (2 * (m + 1)) (∑' k : ℕ, (u k) • e (2 * (k + 1))) = u m
    rw [(f (2 * (m + 1))).map_tsum (summable_evenSynthesis_term he_norm u), tsum_eq_single m]
    · simp [hbi (2 * (m + 1)) (2 * (m + 1))]
    · intro k hkm
      rw [map_smul, hbi (2 * (m + 1)) (2 * (k + 1)), ite_eq_right_iff.mpr (by omega), smul_zero]
  have hJE : ∀ u : Lp1C, J (E u) = evenWeightCLM u := fun u ↦ by
    ext m
    simp only [J, markushevichCoarseCLM, add_apply, lp.coeFn_add, Pi.add_apply,
      evenAnalysisCLM_apply, diagAnalysisCLM_apply, hfeven u m, evenWeightCLM, lp1ScaleCLM_apply]
    have h0 : ∀ r : ℕ, diagFunctional f r (E u) * zSeq r ^ m = 0 := fun r ↦ by
      cases r with
      | zero => simp [hf0 u]
      | succ k => simp [hfodd u k]
    simp_rw [h0, tsum_zero, add_zero]
  have hGE : ∀ u : Lp1C, G (E u) = E (halfShiftCLM u) := fun u ↦ by
    have hodd0 : oddDiagCLM e f he_norm hf_norm (E u) = 0 := by
      rw [oddDiagCLM_apply]
      simp_rw [hfodd u, mul_zero, zero_smul, tsum_zero]
    have heven_eq : evenShiftCLM e f he_norm hf_norm (E u) = E (halfShiftCLM u) := by
      rw [evenShiftCLM_apply, evenSynthesisCLM_apply e he_norm (halfShiftCLM u)]
      refine tsum_congr fun k ↦ ?_
      rw [hfeven u (k + 1), halfShiftCLM_apply]
    simp [G, markushevichGenCLM_apply, hf0 u, hodd0, heven_eq]
  have hDB : ∀ u : Lp1C,
      evenWeightCLM (halfShiftCLM u) =
        ((2 : ℂ) • Dynamics.lpOneBackwardShift) (evenWeightCLM u) := fun u ↦ by
    ext k
    simp only [evenWeightCLM, halfShiftCLM, ContinuousLinearMap.comp_apply, lp1ScaleCLM_apply,
      Dynamics.lpOneBackwardShift_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, wEven_shift_rel k, mul_assoc]
  have hpow : ∀ (n : ℕ) (u : Lp1C),
      J ((G ^ n) (E u)) =
        (((2 : ℂ) • Dynamics.lpOneBackwardShift) ^ n) (evenWeightCLM u) := fun n ↦ by
    induction n with
    | zero => intro u; simp [ContinuousLinearMap.one_def, hJE u]
    | succ n ih =>
      intro u
      rw [pow_succ, mul_apply_eq_comp, hGE u, ih (halfShiftCLM u), hDB u,
        ← mul_apply_eq_comp, ← pow_succ]
  rw [ofBoundedComplex_realOperator_apply G ht (E c)]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • G)).map
    (ContinuousLinearMap.apply ℂ X (E c))
    (ContinuousLinearMap.apply ℂ X (E c)).continuous).map J J.continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (((2 * t : ℝ) : ℂ) • Dynamics.lpOneBackwardShift)).map
    (ContinuousLinearMap.apply ℂ Lp1C (evenWeightCLM c))
    (ContinuousLinearMap.apply ℂ Lp1C (evenWeightCLM c)).continuous
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, map_smul]
  rw [clm_smul_pow_apply, map_smul, hpow n c, clm_smul_pow_apply, clm_smul_pow_apply]
  simp only [smul_smul]
  congr 1
  push_cast
  ring

end Papers.arxiv_2602_11009

end

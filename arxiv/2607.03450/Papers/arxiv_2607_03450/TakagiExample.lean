module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03450.PolyaSzego
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Takagi–van der Waerden Function in $\mathcal{BV}_p^\alpha([0, 1])$

Formalizes the sawtooth distance-to-nearest-integer function `sawtooth` and the Takagi–van der
Waerden function `takagiVanDerWaerden b` for every integer base $b \ge 2$, proving global
$\gamma$-Hölder continuity for every $\gamma \in (0, 1)$, continuity, everywhere
non-differentiability (for both even and odd bases $b \ge 2$), membership in the fractional Riesz
variation space $\mathcal{BV}_p^\alpha([0, 1])$ for $1 < p < \infty$ and
$0 \le \alpha < 1 - 1 / p$, and the fractional Pólya–Szegő inequality on $[0, 1]$.

## Main declarations

- `sawtooth`, `sawtooth_def`, `sawtooth_eq_iInf_abs_sub`, `sawtooth_nonneg`, `sawtooth_le_half`,
  `sawtooth_add_intCast`, `sawtooth_lipschitz`: distance-to-nearest-integer function and its basic
  properties.
- `takagiVanDerWaerden`, `takagiVanDerWaerden_def`, `summable_takagiVanDerWaerden`: definition and
  absolute convergence of the Takagi–van der Waerden series for $b \ge 2$.
- `takagiVanDerWaerden_holderWith`, `takagiVanDerWaerden_continuous`: global $\gamma$-Hölder
  continuity for $\gamma \in (0, 1)$ and continuity.
- `not_differentiableAt_takagiVanDerWaerden`: everywhere non-differentiability for every base
  $b \ge 2$.
- `takagiVanDerWaerden_memRieszBV`, `eRieszVariation_nonincRearr_takagi_le`,
  `rieszVariation_nonincRearr_takagi_le`, `takagiVanDerWaerden_nonincRearr_memRieszBV`:
  membership in $\mathcal{BV}_p^\alpha([0, 1])$ and the fractional Pólya–Szegő rearrangement
  inequality for `takagiVanDerWaerden b`.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`, Section 4.1 (the Takagi–van der
Waerden example). All results are proved under standard Lean axioms.
-/

public section

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_03450

/-! ### Sawtooth function -/

/-- Distance-to-nearest-integer sawtooth function $\psi(x) = |x - \mathrm{round}(x)|$. -/
@[expose] noncomputable def sawtooth (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Explicit unfolding of `sawtooth`. -/
theorem sawtooth_def (x : ℝ) : sawtooth x = |x - (round x : ℝ)| := rfl

/-- Characterization of `sawtooth x` as $\inf_{z \in \mathbb{Z}} |x - z|$. -/
theorem sawtooth_eq_iInf_abs_sub (x : ℝ) : sawtooth x = ⨅ z : ℤ, |x - (z : ℝ)| := by
  rw [sawtooth_def]
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun z ↦ round_le x z
  · exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩ (round x)

/-- `sawtooth x` is nonnegative. -/
theorem sawtooth_nonneg (x : ℝ) : 0 ≤ sawtooth x :=
  abs_nonneg _

/-- `sawtooth x` is bounded above by $1 / 2$. -/
theorem sawtooth_le_half (x : ℝ) : sawtooth x ≤ 1 / 2 :=
  abs_sub_round x

/-- Integer-translation invariance of `sawtooth`. -/
theorem sawtooth_add_intCast (x : ℝ) (n : ℤ) : sawtooth (x + n) = sawtooth x := by
  rw [sawtooth_def, sawtooth_def, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

/-- `sawtooth` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem sawtooth_lipschitz : LipschitzWith 1 sawtooth := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have hle : ∀ a b : ℝ, sawtooth a - sawtooth b ≤ |a - b| := fun a b ↦ by
    calc sawtooth a - sawtooth b
        = |a - (round a : ℝ)| - |b - (round b : ℝ)| := by rw [sawtooth_def, sawtooth_def]
      _ ≤ |a - (round b : ℝ)| - |b - (round b : ℝ)| :=
          sub_le_sub_right (round_le a (round b)) _
      _ ≤ |(a - (round b : ℝ)) - (b - (round b : ℝ))| := abs_sub_abs_le_abs_sub _ _
      _ = |a - b| := by ring_nf
  exact ⟨hle x y, (hle y x).trans_eq (abs_sub_comm y x)⟩

/-! ### Takagi–van der Waerden function and convergence -/

/-- The Takagi–van der Waerden function in integer base $b$:
$W_b(x) = \sum_{k=0}^\infty \psi(b^{k+1} x) / b^{k+1}$. -/
noncomputable def takagiVanDerWaerden (b : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1)

/-- Explicit unfolding of `takagiVanDerWaerden`. -/
theorem takagiVanDerWaerden_def (b : ℕ) (x : ℝ) :
    takagiVanDerWaerden b x =
      ∑' k : ℕ, sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) := by
  rfl

/-- Summability of the defining series of `takagiVanDerWaerden b x` for every $b \ge 2$ and
$x \in \mathbb{R}$. -/
theorem summable_takagiVanDerWaerden {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    Summable fun k : ℕ ↦ sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) := by
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt
  have hgeom : Summable fun k : ℕ ↦ ((1 / 2 : ℝ) * (b : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left ((1 / 2 : ℝ) * (b : ℝ)⁻¹)
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sawtooth_nonneg _) (by positivity))
    (fun k ↦ ?_) hgeom
  calc sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1)
      ≤ (1 / 2 : ℝ) / (b : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right (sawtooth_le_half _) (by positivity)
    _ = ((1 / 2 : ℝ) * (b : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ k := by
        rw [pow_succ', inv_pow]; ring

/-! ### Hölder regularity and continuity -/

private lemma min_le_rpow_of_nonneg {u γ : ℝ} (hu : 0 ≤ u) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    min u 1 ≤ u ^ γ := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rcases eq_or_lt_of_le hu with rfl | hu0
    · simp [hγ0.ne']
    · calc min u 1 = u := min_eq_left hu1
        _ = u ^ (1 : ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ γ := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hγ1.le
  · calc min u 1 = 1 := min_eq_right hu1.le
      _ ≤ u ^ γ := Real.one_le_rpow hu1.le hγ0.le

/-- For every $b \ge 2$ and every $\gamma \in (0, 1)$, the Takagi–van der Waerden function
`takagiVanDerWaerden b` is globally $\gamma$-Hölder continuous on $\mathbb{R}$. -/
theorem takagiVanDerWaerden_holderWith {b : ℕ} (hb : 2 ≤ b) {γ : ℝ≥0} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) : ∃ C : ℝ≥0, HolderWith C γ (takagiVanDerWaerden b) := by
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hγ0' : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ0
  have hγ1' : (γ : ℝ) < 1 := NNReal.coe_lt_one.mpr hγ1
  set q : ℝ := (b : ℝ) ^ ((γ : ℝ) - 1)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hb_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb_gt (sub_neg.mpr hγ1')
  have hq_sum : Summable fun k : ℕ ↦ q ^ (k + 1) := by
    have h := (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left q
    simpa only [← pow_succ'] using h
  let C : ℝ≥0 := ⟨∑' k : ℕ, q ^ (k + 1), tsum_nonneg fun k ↦ pow_nonneg hq_pos.le _⟩
  refine ⟨C, fun x y ↦ ?_⟩
  have hterm : ∀ k : ℕ,
      |sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) -
          sawtooth ((b : ℝ) ^ (k + 1) * y) / (b : ℝ) ^ (k + 1)| ≤
        q ^ (k + 1) * |x - y| ^ (γ : ℝ) := fun k ↦ by
    set r : ℝ := (b : ℝ) ^ (k + 1)
    have hr_pos : 0 < r := by positivity
    have hlip : |sawtooth (r * x) - sawtooth (r * y)| ≤ r * |x - y| := by
      have h := sawtooth_lipschitz.dist_le_mul (r * x) (r * y)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos hr_pos] at h
      exact h
    have hbd : |sawtooth (r * x) - sawtooth (r * y)| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [sawtooth_nonneg (r * x), sawtooth_nonneg (r * y),
        sawtooth_le_half (r * x), sawtooth_le_half (r * y)]
    have hmin : |sawtooth (r * x) - sawtooth (r * y)| ≤ (r * |x - y|) ^ (γ : ℝ) :=
      (le_min hlip hbd).trans
        (min_le_rpow_of_nonneg (mul_nonneg hr_pos.le (abs_nonneg _)) hγ0' hγ1')
    have hpow : r ^ (γ : ℝ) / r = q ^ (k + 1) := by
      calc r ^ (γ : ℝ) / r
          = r ^ (γ : ℝ) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ ((γ : ℝ) - 1) := (Real.rpow_sub hr_pos _ _).symm
        _ = ((b : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ ((γ : ℝ) - 1) := by rw [Real.rpow_natCast]
        _ = (b : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((γ : ℝ) - 1)) :=
            (Real.rpow_mul hb_pos.le _ _).symm
        _ = (b : ℝ) ^ (((γ : ℝ) - 1) * ((k + 1 : ℕ) : ℝ)) := by rw [mul_comm]
        _ = q ^ ((k + 1 : ℕ) : ℝ) := Real.rpow_mul hb_pos.le _ _
        _ = q ^ (k + 1) := Real.rpow_natCast q (k + 1)
    calc |sawtooth (r * x) / r - sawtooth (r * y) / r|
        = |sawtooth (r * x) - sawtooth (r * y)| / r := by
          rw [← sub_div, abs_div, abs_of_pos hr_pos]
      _ ≤ (r * |x - y|) ^ (γ : ℝ) / r := div_le_div_of_nonneg_right hmin hr_pos.le
      _ = (r ^ (γ : ℝ) / r) * |x - y| ^ (γ : ℝ) := by
          rw [Real.mul_rpow hr_pos.le (abs_nonneg _), mul_div_right_comm]
      _ = q ^ (k + 1) * |x - y| ^ (γ : ℝ) := by rw [hpow]
  have hsum_abs :
      Summable fun k : ℕ ↦
        |sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) -
          sawtooth ((b : ℝ) ^ (k + 1) * y) / (b : ℝ) ^ (k + 1)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (hq_sum.mul_right _)
  have hdiff_le :
      |takagiVanDerWaerden b x - takagiVanDerWaerden b y| ≤
        (C : ℝ) * |x - y| ^ (γ : ℝ) := by
    rw [takagiVanDerWaerden_def, takagiVanDerWaerden_def,
      ← (summable_takagiVanDerWaerden hb x).tsum_sub (summable_takagiVanDerWaerden hb y)]
    calc |∑' k : ℕ,
          (sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) -
            sawtooth ((b : ℝ) ^ (k + 1) * y) / (b : ℝ) ^ (k + 1))|
        = ‖∑' k : ℕ,
            (sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) -
              sawtooth ((b : ℝ) ^ (k + 1) * y) / (b : ℝ) ^ (k + 1))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ,
            ‖sawtooth ((b : ℝ) ^ (k + 1) * x) / (b : ℝ) ^ (k + 1) -
              sawtooth ((b : ℝ) ^ (k + 1) * y) / (b : ℝ) ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
      _ ≤ ∑' k : ℕ, q ^ (k + 1) * |x - y| ^ (γ : ℝ) := by
          simp only [Real.norm_eq_abs]
          exact hsum_abs.tsum_le_tsum hterm (hq_sum.mul_right _)
      _ = (C : ℝ) * |x - y| ^ (γ : ℝ) := tsum_mul_right
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hdiff_le

/-- For every $b \ge 2$, the Takagi–van der Waerden function `takagiVanDerWaerden b` is
continuous on $\mathbb{R}$. -/
theorem takagiVanDerWaerden_continuous {b : ℕ} (hb : 2 ≤ b) :
    Continuous (takagiVanDerWaerden b) := by
  obtain ⟨C, hC⟩ := takagiVanDerWaerden_holderWith hb (γ := (1 / 2 : ℝ≥0))
    (by norm_num) (by norm_num)
  exact hC.continuous (by norm_num)

/-! ### Nowhere differentiability -/

private lemma sawtooth_eq_of_mem_even_half_Icc {r : ℤ} {t : ℝ}
    (ht1 : (r : ℝ) ≤ t) (ht2 : t ≤ (r : ℝ) + 1 / 2) :
    sawtooth t = t - (r : ℝ) := by
  rcases ht2.eq_or_lt with rfl | ht_lt
  · rw [sawtooth_def, add_comm (r : ℝ), round_add_intCast,
      show (1 / 2 : ℝ) = (2⁻¹ : ℝ) by norm_num, round_two_inv, Int.cast_add, Int.cast_one]
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hround : round t = r := round_eq_iff.mpr ⟨by linarith, ht_lt⟩
    rw [sawtooth_def, hround, abs_of_nonneg (sub_nonneg.mpr ht1)]

private lemma sawtooth_eq_of_mem_odd_half_Icc {r : ℤ} {t : ℝ}
    (ht1 : (r : ℝ) + 1 / 2 ≤ t) (ht2 : t ≤ (r : ℝ) + 1) :
    sawtooth t = (r : ℝ) + 1 - t := by
  have hround : round t = r + 1 := round_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [sawtooth_def, hround, Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith)]
  ring

private lemma sawtooth_sub_eq_of_mem_half_Icc {q : ℤ} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc ((q : ℝ) / 2) (((q : ℝ) + 1) / 2))
    (ht₂ : t₂ ∈ Icc ((q : ℝ) / 2) (((q : ℝ) + 1) / 2)) :
    sawtooth t₂ - sawtooth t₁ = if Even q then t₂ - t₁ else -(t₂ - t₁) := by
  by_cases hq : Even q
  · simp only [hq, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hq
    have hlo : ((r + r : ℤ) : ℝ) / 2 = (r : ℝ) := by push_cast; ring
    have hhi : (((r + r : ℤ) : ℝ) + 1) / 2 = (r : ℝ) + 1 / 2 := by push_cast; ring
    rw [hlo, hhi] at ht₁ ht₂
    rw [sawtooth_eq_of_mem_even_half_Icc ht₂.1 ht₂.2,
      sawtooth_eq_of_mem_even_half_Icc ht₁.1 ht₁.2]
    ring
  · simp only [hq, ↓reduceIte]
    obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.mp hq
    have hlo : ((2 * r + 1 : ℤ) : ℝ) / 2 = (r : ℝ) + 1 / 2 := by push_cast; ring
    have hhi : (((2 * r + 1 : ℤ) : ℝ) + 1) / 2 = (r : ℝ) + 1 := by push_cast; ring
    rw [hlo, hhi] at ht₁ ht₂
    rw [sawtooth_eq_of_mem_odd_half_Icc ht₂.1 ht₂.2,
      sawtooth_eq_of_mem_odd_half_Icc ht₁.1 ht₁.2]
    ring

private lemma sawtooth_half_int (z : ℤ) :
    sawtooth ((z : ℝ) / 2) = if Even z then 0 else 1 / 2 := by
  by_cases hz : Even z
  · simp only [hz, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hz
    have harg : ((r + r : ℤ) : ℝ) / 2 = (r : ℝ) := by push_cast; ring
    rw [harg, sawtooth_def, round_intCast, sub_self, abs_zero]
  · simp only [hz, ↓reduceIte]
    obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.mp hz
    have harg : ((2 * r + 1 : ℤ) : ℝ) / 2 = (r : ℝ) + 1 / 2 := by push_cast; ring
    rw [harg, sawtooth_eq_of_mem_even_half_Icc (by linarith) le_rfl]
    ring

private lemma takagi_diffQuot_eq {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (n : ℕ) :
    let m : ℤ := ⌊2 * (b : ℝ) ^ n * x⌋
    let u : ℝ := (m : ℝ) / (2 * (b : ℝ) ^ n)
    let v : ℝ := ((m : ℝ) + 1) / (2 * (b : ℝ) ^ n)
    (takagiVanDerWaerden b v - takagiVanDerWaerden b u) / (v - u) =
      (∑ k ∈ Finset.range n, if Even ⌊2 * (b : ℝ) ^ (k + 1) * x⌋ then (1 : ℝ) else -1) +
        (if Even b then 0 else (if Even m then (1 : ℝ) else -1) / ((b : ℝ) - 1)) := by
  intro m u v
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hvu : v - u = 1 / (2 * (b : ℝ) ^ n) := by
    dsimp only [u, v]
    ring
  have hvu_pos : 0 < v - u := by rw [hvu]; positivity
  have hsum_sub :
      takagiVanDerWaerden b v - takagiVanDerWaerden b u =
        ∑' k : ℕ,
          (sawtooth ((b : ℝ) ^ (k + 1) * v) - sawtooth ((b : ℝ) ^ (k + 1) * u)) /
            (b : ℝ) ^ (k + 1) := by
    rw [takagiVanDerWaerden_def, takagiVanDerWaerden_def,
      ← (summable_takagiVanDerWaerden hb v).tsum_sub (summable_takagiVanDerWaerden hb u)]
    refine tsum_congr fun k ↦ ?_
    rw [sub_div]
  have hsummable_sub :
      Summable fun k : ℕ ↦
        (sawtooth ((b : ℝ) ^ (k + 1) * v) - sawtooth ((b : ℝ) ^ (k + 1) * u)) /
          (b : ℝ) ^ (k + 1) := by
    convert (summable_takagiVanDerWaerden hb v).sub (summable_takagiVanDerWaerden hb u) using 2
      with k
    rw [sub_div]
  have hsplit := hsummable_sub.sum_add_tsum_nat_add n
  rw [hsum_sub, ← hsplit, add_div]
  congr 1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    set d : ℕ := n - (k + 1)
    have hnd : n = (k + 1) + d := by omega
    set M : ℕ := b ^ d
    have hM_pos : (0 : ℝ) < M := by positivity
    have hbn_eq : (b : ℝ) ^ n = (b : ℝ) ^ (k + 1) * (M : ℝ) := by
      rw [hnd, pow_add]
      simp only [M, Nat.cast_pow]
    set q : ℤ := ⌊2 * (b : ℝ) ^ (k + 1) * x⌋
    have hq_le : (q : ℝ) ≤ 2 * (b : ℝ) ^ (k + 1) * x := Int.floor_le _
    have hq_lt : 2 * (b : ℝ) ^ (k + 1) * x < (q : ℝ) + 1 := Int.lt_floor_add_one _
    have hm_ge : (M : ℤ) * q ≤ m := by
      refine Int.le_floor.mpr ?_
      have hmul : (M : ℝ) * (q : ℝ) ≤ (M : ℝ) * (2 * (b : ℝ) ^ (k + 1) * x) :=
        mul_le_mul_of_nonneg_left hq_le hM_pos.le
      calc (((M : ℤ) * q : ℤ) : ℝ) = (M : ℝ) * (q : ℝ) := by push_cast; ring
        _ ≤ (M : ℝ) * (2 * (b : ℝ) ^ (k + 1) * x) := hmul
        _ = 2 * (b : ℝ) ^ n * x := by rw [hbn_eq]; ring
    have hm_lt : m < (M : ℤ) * (q + 1) := by
      refine Int.floor_lt.mpr ?_
      have hmul : (M : ℝ) * (2 * (b : ℝ) ^ (k + 1) * x) < (M : ℝ) * ((q : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hq_lt hM_pos
      calc 2 * (b : ℝ) ^ n * x = (M : ℝ) * (2 * (b : ℝ) ^ (k + 1) * x) := by rw [hbn_eq]; ring
        _ < (M : ℝ) * ((q : ℝ) + 1) := hmul
        _ = (((M : ℤ) * (q + 1) : ℤ) : ℝ) := by push_cast; ring
    have hm_le_real : (M : ℝ) * (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hm1_le_real : (m : ℝ) + 1 ≤ (M : ℝ) * ((q : ℝ) + 1) := by
      have h1 : m + 1 ≤ (M : ℤ) * (q + 1) := by omega
      exact_mod_cast h1
    have hu_eq : (b : ℝ) ^ (k + 1) * u = (m : ℝ) / (2 * (M : ℝ)) := by
      dsimp only [u]
      rw [hbn_eq]
      field_simp
    have hv_eq : (b : ℝ) ^ (k + 1) * v = ((m : ℝ) + 1) / (2 * (M : ℝ)) := by
      dsimp only [v]
      rw [hbn_eq]
      field_simp
    have hu_mem : (b : ℝ) ^ (k + 1) * u ∈ Icc ((q : ℝ) / 2) (((q : ℝ) + 1) / 2) := by
      rw [hu_eq]
      constructor
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (m : ℝ) ≤ (m : ℝ) + 1 by linarith]
    have hv_mem : (b : ℝ) ^ (k + 1) * v ∈ Icc ((q : ℝ) / 2) (((q : ℝ) + 1) / 2) := by
      rw [hv_eq]
      constructor
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (m : ℝ) ≤ (m : ℝ) + 1 by linarith]
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    rw [sawtooth_sub_eq_of_mem_half_Icc hu_mem hv_mem]
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ (k + 1) := by positivity
    by_cases hq : Even q
    · simp only [hq, ↓reduceIte]
      rw [← mul_sub]
      field_simp
    · simp only [hq, ↓reduceIte]
      rw [← mul_sub]
      field_simp
  · rw [div_eq_mul_inv, ← tsum_mul_right]
    have hu_tail : ∀ j : ℕ,
        (b : ℝ) ^ (j + n + 1) * u = (((b ^ (j + 1) : ℕ) * m : ℤ) : ℝ) / 2 := fun j ↦ by
      dsimp only [u]
      have hpow : (b : ℝ) ^ (j + n + 1) = (b : ℝ) ^ (j + 1) * (b : ℝ) ^ n := by
        rw [show j + n + 1 = (j + 1) + n by omega, pow_add]
      rw [hpow]
      push_cast
      field_simp
    have hv_tail : ∀ j : ℕ,
        (b : ℝ) ^ (j + n + 1) * v = (((b ^ (j + 1) : ℕ) * (m + 1) : ℤ) : ℝ) / 2 := fun j ↦ by
      dsimp only [v]
      have hpow : (b : ℝ) ^ (j + n + 1) = (b : ℝ) ^ (j + 1) * (b : ℝ) ^ n := by
        rw [show j + n + 1 = (j + 1) + n by omega, pow_add]
      rw [hpow]
      push_cast
      field_simp
    by_cases hb_even : Even b
    · simp only [hb_even, ↓reduceIte]
      have hterm0 : ∀ j : ℕ,
          (sawtooth ((b : ℝ) ^ (j + n + 1) * v) - sawtooth ((b : ℝ) ^ (j + n + 1) * u)) /
            (b : ℝ) ^ (j + n + 1) * (v - u)⁻¹ = 0 := fun j ↦ by
        have hpow_even : Even ((b ^ (j + 1) : ℕ) : ℤ) :=
          (Int.even_natCast _).mpr (hb_even.pow_of_ne_zero (Nat.succ_ne_zero j))
        have h1 : Even (((b ^ (j + 1) : ℕ) : ℤ) * m) := hpow_even.mul_right m
        have h2 : Even (((b ^ (j + 1) : ℕ) : ℤ) * (m + 1)) := hpow_even.mul_right (m + 1)
        rw [hu_tail j, hv_tail j, sawtooth_half_int, sawtooth_half_int]
        simp only [h1, h2, ↓reduceIte, sub_self, zero_div, zero_mul]
      simp_rw [hterm0]
      exact tsum_zero
    · simp only [hb_even, ↓reduceIte]
      have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_even
      have hterm_odd : ∀ j : ℕ,
          (sawtooth ((b : ℝ) ^ (j + n + 1) * v) - sawtooth ((b : ℝ) ^ (j + n + 1) * u)) /
            (b : ℝ) ^ (j + n + 1) * (v - u)⁻¹ =
            (if Even m then (1 : ℝ) else -1) * ((b : ℝ)⁻¹) ^ (j + 1) := fun j ↦ by
        have hpow_odd : Odd ((b ^ (j + 1) : ℕ) : ℤ) := (Int.odd_natCast _).mpr hb_odd.pow
        have hpow_mul : (b : ℝ) ^ (j + n + 1) = (b : ℝ) ^ n * (b : ℝ) ^ (j + 1) := by
          rw [show j + n + 1 = n + (j + 1) by omega, pow_add]
        rw [hu_tail j, hv_tail j, sawtooth_half_int, sawtooth_half_int, hvu, hpow_mul]
        by_cases hm_even : Even m
        · have h1 : Even (((b ^ (j + 1) : ℕ) : ℤ) * m) := hm_even.mul_left _
          have h2 : ¬ Even (((b ^ (j + 1) : ℕ) : ℤ) * (m + 1)) :=
            Int.not_even_iff_odd.mpr (hpow_odd.mul hm_even.add_one)
          simp only [hm_even, h1, h2, ↓reduceIte, sub_zero, inv_pow]
          field_simp
        · have hm_odd : Odd m := Int.not_even_iff_odd.mp hm_even
          have h1 : ¬ Even (((b ^ (j + 1) : ℕ) : ℤ) * m) :=
            Int.not_even_iff_odd.mpr (hpow_odd.mul hm_odd)
          have h2 : Even (((b ^ (j + 1) : ℕ) : ℤ) * (m + 1)) :=
            hm_odd.add_one.mul_left _
          simp only [hm_even, h1, h2, ↓reduceIte, zero_sub, inv_pow]
          field_simp
      simp_rw [hterm_odd]
      rw [tsum_mul_left]
      have hgeom : ∑' j : ℕ, ((b : ℝ)⁻¹) ^ (j + 1) = 1 / ((b : ℝ) - 1) := by
        calc ∑' j : ℕ, ((b : ℝ)⁻¹) ^ (j + 1)
            = ∑' j : ℕ, (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by
              refine tsum_congr fun j ↦ ?_
              rw [pow_succ']
          _ = (b : ℝ)⁻¹ * ∑' j : ℕ, ((b : ℝ)⁻¹) ^ j := tsum_mul_left
          _ = (b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹ := by
              rw [tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb_gt)]
          _ = 1 / ((b : ℝ) - 1) := by
              have hbm1 : (b : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hb_gt.ne'
              field_simp
      rw [hgeom, mul_one_div]

private lemma hasDerivAt_tendsto_diffQuot {f : ℝ → ℝ} {L x : ℝ} (hderiv : HasDerivAt f L x)
    {u v : ℕ → ℝ} (hu : ∀ n, u n ≤ x) (hv : ∀ n, x < v n)
    (htend_u : Tendsto u atTop (𝓝 x)) (htend_v : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n ↦ (f (v n) - f (u n)) / (v n - u n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hderiv)) (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hl
  obtain ⟨δ, hδ, hδ_bound⟩ := hl
  rw [Metric.tendsto_atTop] at htend_u htend_v
  obtain ⟨Nu, hNu⟩ := htend_u δ hδ
  obtain ⟨Nv, hNv⟩ := htend_v δ hδ
  refine ⟨max Nu Nv, fun n hn ↦ ?_⟩
  have hdu : dist (u n) x < δ := hNu n (le_trans (le_max_left _ _) hn)
  have hdv : dist (v n) x < δ := hNv n (le_trans (le_max_right _ _) hn)
  have hbu := hδ_bound hdu
  have hbv := hδ_bound hdv
  simp only [Real.norm_eq_abs, smul_eq_mul] at hbu hbv
  have hvu_pos : 0 < v n - u n := sub_pos.mpr ((hu n).trans_lt (hv n))
  have htri : |f (v n) - f (u n) - L * (v n - u n)| ≤ (ε / 2) * (v n - u n) := by
    calc |f (v n) - f (u n) - L * (v n - u n)|
        = |(f (v n) - f x - (v n - x) * L) - (f (u n) - f x - (u n - x) * L)| := by
          congr 1; ring
      _ ≤ |f (v n) - f x - (v n - x) * L| + |f (u n) - f x - (u n - x) * L| :=
          abs_sub _ _
      _ ≤ (ε / 2) * |v n - x| + (ε / 2) * |u n - x| := add_le_add hbv hbu
      _ = (ε / 2) * (v n - x) + (ε / 2) * (x - u n) := by
          rw [abs_of_nonneg (sub_nonneg.mpr (hv n).le),
            abs_of_nonpos (sub_nonpos.mpr (hu n)), neg_sub]
      _ = (ε / 2) * (v n - u n) := by ring
  rw [Real.dist_eq]
  calc |(f (v n) - f (u n)) / (v n - u n) - L|
      = |(f (v n) - f (u n) - L * (v n - u n)) / (v n - u n)| := by
        congr 1; field_simp
    _ = |f (v n) - f (u n) - L * (v n - u n)| / (v n - u n) := by
        rw [abs_div, abs_of_pos hvu_pos]
    _ ≤ ((ε / 2) * (v n - u n)) / (v n - u n) := div_le_div_of_nonneg_right htri hvu_pos.le
    _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hvu_pos.ne'
    _ < ε := half_lt_self hε

/-- For every integer base $b \ge 2$, the Takagi–van der Waerden function
`takagiVanDerWaerden b` is nowhere differentiable on $\mathbb{R}$. -/
theorem not_differentiableAt_takagiVanDerWaerden {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    ¬ DifferentiableAt ℝ (takagiVanDerWaerden b) x := by
  intro hdiff
  have hderiv : HasDerivAt (takagiVanDerWaerden b) (deriv (takagiVanDerWaerden b) x) x :=
    hdiff.hasDerivAt
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  let m : ℕ → ℤ := fun n ↦ ⌊2 * (b : ℝ) ^ n * x⌋
  let u : ℕ → ℝ := fun n ↦ (m n : ℝ) / (2 * (b : ℝ) ^ n)
  let v : ℕ → ℝ := fun n ↦ ((m n : ℝ) + 1) / (2 * (b : ℝ) ^ n)
  have hu_le : ∀ n : ℕ, u n ≤ x := fun n ↦ by
    have hfl : (m n : ℝ) ≤ 2 * (b : ℝ) ^ n * x := Int.floor_le _
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hv_gt : ∀ n : ℕ, x < v n := fun n ↦ by
    have hfl : 2 * (b : ℝ) ^ n * x < (m n : ℝ) + 1 := Int.lt_floor_add_one _
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hstep_tend : Tendsto (fun n : ℕ ↦ 1 / (2 * (b : ℝ) ^ n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((b : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hb_gt)).const_mul (1 / 2 : ℝ)
    refine hpow.congr fun n ↦ ?_
    rw [inv_pow]
    ring
  have htend_u : Tendsto u atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hstep_tend)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hu_le n)), neg_sub]
    have h1 : x - u n ≤ v n - u n := sub_le_sub_right (hv_gt n).le _
    have h2 : v n - u n = 1 / (2 * (b : ℝ) ^ n) := by dsimp only [u, v]; ring
    linarith
  have htend_v : Tendsto v atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hstep_tend)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv_gt n).le)]
    have h1 : v n - x ≤ v n - u n := sub_le_sub_left (hu_le n) _
    have h2 : v n - u n = 1 / (2 * (b : ℝ) ^ n) := by dsimp only [u, v]; ring
    linarith
  let D : ℕ → ℝ := fun n ↦
    (takagiVanDerWaerden b (v n) - takagiVanDerWaerden b (u n)) / (v n - u n)
  have htend_D : Tendsto D atTop (𝓝 (deriv (takagiVanDerWaerden b) x)) :=
    hasDerivAt_tendsto_diffQuot hderiv hu_le hv_gt htend_u htend_v
  have htend_diff : Tendsto (fun n : ℕ ↦ |D (n + 1) - D n|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ D (n + 1)) atTop (𝓝 (deriv (takagiVanDerWaerden b) x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend_D
    simpa only [sub_self, abs_zero] using (h1.sub htend_D).abs
  have hge1 : ∀ n : ℕ, 1 ≤ |D (n + 1) - D n| := fun n ↦ by
    have hDn := takagi_diffQuot_eq hb x n
    have hDn1 := takagi_diffQuot_eq hb x (n + 1)
    let s : ℕ → ℝ := fun k ↦ if Even (m k) then 1 else -1
    have hs_abs : ∀ k : ℕ, |s k| = 1 := fun k ↦ by
      dsimp only [s]
      split_ifs <;> norm_num
    have hsum_diff :
        (∑ k ∈ Finset.range (n + 1), if Even ⌊2 * (b : ℝ) ^ (k + 1) * x⌋ then (1 : ℝ) else -1) -
          (∑ k ∈ Finset.range n, if Even ⌊2 * (b : ℝ) ^ (k + 1) * x⌋ then (1 : ℝ) else -1) =
          s (n + 1) := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    change 1 ≤ |D (n + 1) - D n|
    dsimp only [D]
    rw [hDn, hDn1]
    by_cases hb_even : Even b
    · simp only [hb_even, ↓reduceIte, add_zero]
      rw [hsum_diff]
      exact (hs_abs (n + 1)).ge
    · simp only [hb_even, ↓reduceIte]
      set c : ℝ := 1 / ((b : ℝ) - 1)
      have hc_nonneg : 0 ≤ c := by
        have hbm1 : (0 : ℝ) < (b : ℝ) - 1 := sub_pos.mpr hb_gt
        exact div_nonneg zero_le_one hbm1.le
      have hdiff_eq :
          ((∑ k ∈ Finset.range (n + 1),
              if Even ⌊2 * (b : ℝ) ^ (k + 1) * x⌋ then (1 : ℝ) else -1) +
            (if Even (m (n + 1)) then (1 : ℝ) else -1) / ((b : ℝ) - 1)) -
          ((∑ k ∈ Finset.range n,
              if Even ⌊2 * (b : ℝ) ^ (k + 1) * x⌋ then (1 : ℝ) else -1) +
            (if Even (m n) then (1 : ℝ) else -1) / ((b : ℝ) - 1)) =
            s (n + 1) * (1 + c) - s n * c := by
        have hs1 : (if Even (m (n + 1)) then (1 : ℝ) else -1) / ((b : ℝ) - 1) = s (n + 1) * c := by
          dsimp only [s, c]; rw [mul_one_div]
        have hs0 : (if Even (m n) then (1 : ℝ) else -1) / ((b : ℝ) - 1) = s n * c := by
          dsimp only [s, c]; rw [mul_one_div]
        rw [hs1, hs0]
        linarith [hsum_diff]
      rw [hdiff_eq]
      calc (1 : ℝ) = (1 + c) - c := by ring
        _ = |s (n + 1) * (1 + c)| - |s n * c| := by
            rw [abs_mul, abs_mul, hs_abs (n + 1), hs_abs n, one_mul, one_mul,
              abs_of_nonneg (by linarith), abs_of_nonneg hc_nonneg]
        _ ≤ |s (n + 1) * (1 + c) - s n * c| := abs_sub_abs_le_abs_sub _ _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_diff.eventually (gt_mem_nhds zero_lt_one))
  linarith [hge1 N, hN N le_rfl]

/-! ### Fractional variation and Pólya–Szegő inequality on $[0, 1]$ -/

/-- For $1 < p < \infty$, $0 \le \alpha < 1 - 1 / p$, and $b \ge 2$, the Takagi–van der Waerden
function `takagiVanDerWaerden b` belongs to $\mathcal{BV}_p^\alpha([0, 1])$. -/
theorem takagiVanDerWaerden_memRieszBV {p α : ℝ} (hp : 1 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 - 1 / p) {b : ℕ} (hb : 2 ≤ b) :
    MemRieszBV p α (takagiVanDerWaerden b) 0 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hγ_nonneg : 0 ≤ α + 1 / p := add_nonneg hα0 (one_div_nonneg.mpr hp0.le)
  let γ : ℝ≥0 := ⟨α + 1 / p, hγ_nonneg⟩
  have hγ0 : 0 < γ := NNReal.coe_pos.mp (add_pos_of_nonneg_of_pos hα0 (one_div_pos.mpr hp0))
  have hγ1 : γ < 1 := NNReal.coe_lt_one.mp (show α + 1 / p < 1 by linarith)
  obtain ⟨C, hC⟩ := takagiVanDerWaerden_holderWith hb hγ0 hγ1
  exact HolderOnWith.memRieszBV hp0 hα0 zero_le_one rfl (hC.holderOnWith (Icc 0 1))

/-- Extended fractional Pólya–Szegő inequality for `takagiVanDerWaerden b` on $[0, 1]$ for
$1 < p < \infty$, $0 \le \alpha < 1 - 1 / p$, and any base $b : \mathbb{N}$. -/
theorem eRieszVariation_nonincRearr_takagi_le {p α : ℝ} (hp : 1 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 - 1 / p) (b : ℕ) :
    eRieszVariation p α (nonincRearr (takagiVanDerWaerden b) 0 1) 0 1 ≤
      eRieszVariation p α (takagiVanDerWaerden b) 0 1 := by
  simpa only [sub_zero] using
    eRieszVariation_nonincRearr_le hp.le hα0 hα1.le (takagiVanDerWaerden b) zero_le_one

/-- Real-valued fractional Pólya–Szegő inequality for `takagiVanDerWaerden b` on $[0, 1]$ for
$1 < p < \infty$, $0 \le \alpha < 1 - 1 / p$, and $b \ge 2$. -/
theorem rieszVariation_nonincRearr_takagi_le {p α : ℝ} (hp : 1 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 - 1 / p) {b : ℕ} (hb : 2 ≤ b) :
    rieszVariation p α (nonincRearr (takagiVanDerWaerden b) 0 1) 0 1 ≤
      rieszVariation p α (takagiVanDerWaerden b) 0 1 := by
  simpa only [sub_zero] using rieszVariation_nonincRearr_le hp.le hα0 hα1.le zero_le_one
    (takagiVanDerWaerden_memRieszBV hp hα0 hα1 hb)

/-- Non-increasing rearrangement preserves membership of `takagiVanDerWaerden b` in
$\mathcal{BV}_p^\alpha([0, 1])$ for $1 < p < \infty$, $0 \le \alpha < 1 - 1 / p$, and $b \ge 2$. -/
theorem takagiVanDerWaerden_nonincRearr_memRieszBV {p α : ℝ} (hp : 1 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 - 1 / p) {b : ℕ} (hb : 2 ≤ b) :
    MemRieszBV p α (nonincRearr (takagiVanDerWaerden b) 0 1) 0 1 := by
  simpa only [sub_zero] using
    (takagiVanDerWaerden_memRieszBV hp hα0 hα1 hb).nonincRearr hp.le hα0 hα1.le zero_le_one

end Papers.arxiv_2607_03450

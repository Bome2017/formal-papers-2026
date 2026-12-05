module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Analytic Mixed-Norm, Damping, Entropy, and Partition Bounds on the Hamming Cube

Quantitative analytic inequalities and random coordinate-partition probability bounds for the
weighted bootstrap proof of polynomial Bohnenblust–Hille bounds on the Hamming cube
(`arXiv:2609.12427v1`, Section 2):
- Finite mixed-norm Minkowski inequality for $0 < q \le 2$ and the Pellegrino–Teixeira two-block
  mixed-norm inequality for complex coefficient arrays.
- Block-count exponent bound $(r + 1)^{1/(2r)} \le 13^{1/24}$ for $r \ge 12$, hypercontractive
  damping product bound $\le 3$ for $d, e \ge 2$, balanced binary-entropy factor bounds on
  $[1/6, 5/6]$, the high-degree balance probability lower bound $p = 1 - 2e^{-8/3} > 0.86$, and
  the high-degree contraction constant bound $c \le 3/4$.
- Uniform hypercube Hoeffding tail bound and exact singleton-split probability for random
  coordinate partitions.

## Main declarations
- `Papers.«arxiv-2609.12427».rpow_sum_rpow_le_sum_rpow_of_le_two`,
  `Papers.«arxiv-2609.12427».two_block_mixed_norm_le`.
- `Papers.«arxiv-2609.12427».succ_rpow_one_div_two_mul_le_thirteen`,
  `Papers.«arxiv-2609.12427».damping_factor_prod_le_three`,
  `Papers.«arxiv-2609.12427».balanced_entropy_factor_le`,
  `Papers.«arxiv-2609.12427».balanced_entropy_factor_lt_two_thirds`.
- `Papers.«arxiv-2609.12427».balanceProbLower`, `Papers.«arxiv-2609.12427».balanceProbLower_def`,
  `Papers.«arxiv-2609.12427».balanceProbLower_gt_eighty_six_hundredths`,
  `Papers.«arxiv-2609.12427».balanceProbLower_pos`,
  `Papers.«arxiv-2609.12427».balanceProbLower_lt_one`.
- `Papers.«arxiv-2609.12427».tailContractionFactor`,
  `Papers.«arxiv-2609.12427».tailContractionFactor_def`,
  `Papers.«arxiv-2609.12427».tailContractionFactor_nonneg`,
  `Papers.«arxiv-2609.12427».tailContractionFactor_le_three_fourths`.
- `Papers.«arxiv-2609.12427».partitionLeftCount`,
  `Papers.«arxiv-2609.12427».partitionLeftCount_def`,
  `Papers.«arxiv-2609.12427».partitionLeftCount_empty`,
  `Papers.«arxiv-2609.12427».partitionLeftCount_singleton`,
  `Papers.«arxiv-2609.12427».partitionLeftCount_le_card`,
  `Papers.«arxiv-2609.12427».hoeffding_cubeExpect_balanced`,
  `Papers.«arxiv-2609.12427».balanceProbLower_le_cubeExpect_balanced`,
  `Papers.«arxiv-2609.12427».cubeExpect_partitionLeftCount_eq_one`.

## Source correspondence
- `arXiv:2609.12427v1`, Section 2 (`\label{sec:proof}`):
  - Random coordinate-partition concentration and singleton-split probabilities (pp. 4–5):
    `Papers.«arxiv-2609.12427».partitionLeftCount`,
    `Papers.«arxiv-2609.12427».hoeffding_cubeExpect_balanced`,
    `Papers.«arxiv-2609.12427».balanceProbLower`,
    `Papers.«arxiv-2609.12427».balanceProbLower_gt_eighty_six_hundredths`,
    `Papers.«arxiv-2609.12427».balanceProbLower_pos`,
    `Papers.«arxiv-2609.12427».balanceProbLower_lt_one`,
    `Papers.«arxiv-2609.12427».balanceProbLower_le_cubeExpect_balanced`,
    `Papers.«arxiv-2609.12427».cubeExpect_partitionLeftCount_eq_one`.
  - `\label{eq:blocks}`: `Papers.«arxiv-2609.12427».succ_rpow_one_div_two_mul_le_thirteen`.
  - `\label{eq:mix}` and `\label{eq:rows}`:
    `Papers.«arxiv-2609.12427».rpow_sum_rpow_le_sum_rpow_of_le_two`,
    `Papers.«arxiv-2609.12427».two_block_mixed_norm_le`.
  - `\label{eq:damped}`: `Papers.«arxiv-2609.12427».damping_factor_prod_le_three`.
  - `\label{eq:young}`: `Papers.«arxiv-2609.12427».balanced_entropy_factor_le`,
    `Papers.«arxiv-2609.12427».balanced_entropy_factor_lt_two_thirds`.
  - `\label{eq:tail}`: `Papers.«arxiv-2609.12427».tailContractionFactor`,
    `Papers.«arxiv-2609.12427».tailContractionFactor_nonneg`,
    `Papers.«arxiv-2609.12427».tailContractionFactor_le_three_fourths`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

/-! ### Finite Mixed-Norm Minkowski and Two-Block Coefficient Inequalities -/

private lemma Lp_finset_sum_le {α β : Type*} (s : Finset α) (t : Finset β) {p : ℝ} (hp : 1 ≤ p)
    (w : β → α → ℝ) (hw : ∀ b ∈ t, ∀ a ∈ s, 0 ≤ w b a) :
    (∑ a ∈ s, (∑ b ∈ t, w b a) ^ p) ^ (1 / p) ≤
      ∑ b ∈ t, (∑ a ∈ s, w b a ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction t using Finset.induction with
  | empty =>
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | insert b₀ t' hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    refine (Real.Lp_add_le_of_nonneg s hp
      (fun a ha ↦ hw b₀ (Finset.mem_insert_self _ _) a ha)
      (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ hw b (Finset.mem_insert_of_mem hb) a ha)).trans ?_
    gcongr
    exact ih fun b hb a ha ↦ hw b (Finset.mem_insert_of_mem hb) a ha

/-- Finite mixed-norm Minkowski inequality comparing the $\ell^2_a(\ell^q_b)$ and
$\ell^q_b(\ell^2_a)$ norms of square roots of a nonnegative array $u$ when $0 < q \le 2$. -/
theorem rpow_sum_rpow_le_sum_rpow_of_le_two {α β : Type*} (s : Finset α) (t : Finset β) {q : ℝ}
    (hq0 : 0 < q) (hq2 : q ≤ 2) (u : α → β → ℝ) (hu : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ u a b) :
    (∑ a ∈ s, (∑ b ∈ t, u a b ^ (q / 2)) ^ (2 / q)) ^ ((1 : ℝ) / 2) ≤
      (∑ b ∈ t, (∑ a ∈ s, u a b) ^ (q / 2)) ^ (1 / q) := by
  have hp : 1 ≤ 2 / q := (one_le_div hq0).mpr hq2
  have hmink := Lp_finset_sum_le s t hp (fun b a ↦ u a b ^ (q / 2))
    (fun b hb a ha ↦ Real.rpow_nonneg (hu a ha b hb) _)
  have h1 : (∑ a ∈ s, (∑ b ∈ t, u a b ^ (q / 2)) ^ (2 / q)) ^ (q / 2) ≤
      ∑ b ∈ t, (∑ a ∈ s, u a b) ^ (q / 2) := by
    refine (le_of_eq ?_).trans (hmink.trans_eq ?_)
    · rw [one_div_div]
    · rw [one_div_div]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Real.rpow_mul (hu a ha b hb), div_mul_div_cancel₀ two_ne_zero, div_self hq0.ne',
        Real.rpow_one]
  have hbase_nn : 0 ≤ ∑ a ∈ s, (∑ b ∈ t, u a b ^ (q / 2)) ^ (2 / q) :=
    Finset.sum_nonneg fun a ha ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun b hb ↦ Real.rpow_nonneg (hu a ha b hb) _) _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h1
    (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul hbase_nn,
    show q / 2 * (1 / q) = (1 : ℝ) / 2 by field_simp [hq0.ne']] at hrpow

private lemma sum_rpow_mul_rpow_le {γ : Type*} (s : Finset γ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (f g : γ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∑ x ∈ s, f x ^ θ * g x ^ (1 - θ) ≤ (∑ x ∈ s, f x) ^ θ * (∑ x ∈ s, g x) ^ (1 - θ) := by
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ1
  have hp1 : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
    Real.holderConjugate_iff.mpr ⟨hp1, by simp [one_div]⟩
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg s hconj
    (fun x hx ↦ Real.rpow_nonneg (hf x hx) θ)
    (fun x hx ↦ Real.rpow_nonneg (hg x hx) (1 - θ))
  refine hh.trans_eq ?_
  rw [one_div_one_div, one_div_one_div]
  congr 2
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Real.rpow_mul (hf x hx), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Real.rpow_mul (hg x hx), mul_one_div_cancel h1m.ne', Real.rpow_one]

/-- Two-block mixed-norm inequality bounding the $\ell^{q_{d+e}}$ norm of a complex matrix $c$ on
`sA × sB` by the geometric mean of its $\ell^{q_d}_{s_A}(\ell^2_{s_B})$ and
$\ell^{q_e}_{s_B}(\ell^2_{s_A})$ mixed norms with weights $d/(d+e)$ and $e/(d+e)$, where
$q_k = 2k/(k+1)$ for $d, e \ge 1$. -/
theorem two_block_mixed_norm_le {α β : Type*} (sA : Finset α) (sB : Finset β) {d e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (c : α → β → ℂ) :
    (∑ a ∈ sA, ∑ b ∈ sB,
        ‖c a b‖ ^ ((2 * ((d + e : ℕ) : ℝ)) / (((d + e : ℕ) : ℝ) + 1))) ^
      (1 / ((2 * ((d + e : ℕ) : ℝ)) / (((d + e : ℕ) : ℝ) + 1))) ≤
      ((∑ a ∈ sA,
          (∑ b ∈ sB, ‖c a b‖ ^ 2) ^ (((2 * (d : ℝ)) / ((d : ℝ) + 1)) / 2)) ^
        (1 / ((2 * (d : ℝ)) / ((d : ℝ) + 1)))) ^ ((d : ℝ) / ((d + e : ℕ) : ℝ)) *
      ((∑ b ∈ sB,
          (∑ a ∈ sA, ‖c a b‖ ^ 2) ^ (((2 * (e : ℝ)) / ((e : ℝ) + 1)) / 2)) ^
        (1 / ((2 * (e : ℝ)) / ((e : ℝ) + 1)))) ^ ((e : ℝ) / ((d + e : ℕ) : ℝ)) := by
  set dR : ℝ := (d : ℝ)
  set eR : ℝ := (e : ℝ)
  set rR : ℝ := ((d + e : ℕ) : ℝ)
  have hrR_eq : rR = dR + eR := by simp [rR, dR, eR]
  have hd_pos : 0 < dR := Nat.cast_pos.mpr ( Nat.one_le_iff_ne_zero.mp hd |> Nat.pos_of_ne_zero )
  have he_pos : 0 < eR := Nat.cast_pos.mpr ( Nat.one_le_iff_ne_zero.mp he |> Nat.pos_of_ne_zero )
  have hr_pos : 0 < rR := by linarith
  set qd : ℝ := (2 * dR) / (dR + 1)
  set qe : ℝ := (2 * eR) / (eR + 1)
  set qr : ℝ := (2 * rR) / (rR + 1)
  have hqd_pos : 0 < qd := by positivity
  have hqe_pos : 0 < qe := by positivity
  have hqr_pos : 0 < qr := by positivity
  have hqe_le_two : qe ≤ 2 := by
    rw [ div_le_iff₀ (by positivity : 0 < eR + 1) ]; linarith
  set θB : ℝ := dR / (rR + 1)
  have hθB0 : 0 < θB := by positivity
  have hθB1 : θB < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  set θA : ℝ := (dR + 1) / (rR + 1)
  have hθA0 : 0 < θA := by positivity
  have hθA1 : θA < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hstepB : ∀ a ∈ sA, ∑ b ∈ sB, ‖c a b‖ ^ qr ≤
      (∑ b ∈ sB, ‖c a b‖ ^ 2) ^ θB * (∑ b ∈ sB, ‖c a b‖ ^ qe) ^ (1 - θB) := by
    intro a _
    refine (le_of_eq ?_).trans (sum_rpow_mul_rpow_le sB hθB0 hθB1
      (fun b ↦ ‖c a b‖ ^ 2) (fun b ↦ ‖c a b‖ ^ qe)
      (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Real.rpow_natCast ‖c a b‖ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    have hexp : 2 * θB + qe * (1 - θB) = qr := by
      simp only [θB, qe, qr, hrR_eq]
      field_simp
      ring
    rw [← Real.rpow_add' (norm_nonneg _) (by rw [hexp]; exact hqr_pos.ne'), hexp]
  have hstepA : ∑ a ∈ sA, ∑ b ∈ sB, ‖c a b‖ ^ qr ≤
      (∑ a ∈ sA, (∑ b ∈ sB, ‖c a b‖ ^ 2) ^ (qd / 2)) ^ θA *
        (∑ a ∈ sA, (∑ b ∈ sB, ‖c a b‖ ^ qe) ^ (2 / qe)) ^ (1 - θA) := by
    refine (Finset.sum_le_sum hstepB).trans ((le_of_eq ?_).trans
      (sum_rpow_mul_rpow_le sA hθA0 hθA1
        (fun a ↦ (∑ b ∈ sB, ‖c a b‖ ^ 2) ^ (qd / 2))
        (fun a ↦ (∑ b ∈ sB, ‖c a b‖ ^ qe) ^ (2 / qe))
        (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
        (fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)))
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hnn1 : 0 ≤ ∑ b ∈ sB, ‖c a b‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ b ∈ sB, ‖c a b‖ ^ qe :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2]
    congr 2
    · simp only [qd, θA, θB]; field_simp
    · simp only [qe, θA, θB, hrR_eq]; field_simp; ring
  have hA_nn : 0 ≤ ∑ a ∈ sA, (∑ b ∈ sB, ‖c a b‖ ^ 2) ^ (qd / 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hB_nn : 0 ≤ ∑ a ∈ sA, (∑ b ∈ sB, ‖c a b‖ ^ qe) ^ (2 / qe) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have htot_nn : 0 ≤ ∑ a ∈ sA, ∑ b ∈ sB, ‖c a b‖ ^ qr :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow := Real.rpow_le_rpow htot_nn hstepA (by positivity : 0 ≤ 1 / qr)
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
    ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn] at hrpow
  have hexp1 : θA * (1 / qr) = (1 / qd) * (dR / rR) := by
    simp only [θA, qr, qd]; field_simp
  have hexp2 : (1 - θA) * (1 / qr) = ((1 : ℝ) / 2) * (eR / rR) := by
    simp only [θA, qr, hrR_eq]; field_simp; ring
  rw [hexp1, hexp2, Real.rpow_mul hA_nn, Real.rpow_mul hB_nn] at hrpow
  refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.rpow_nonneg hA_nn _) _))
  refine Real.rpow_le_rpow (Real.rpow_nonneg hB_nn _) ?_ (by positivity)
  have hmink := rpow_sum_rpow_le_sum_rpow_of_le_two sA sB hqe_pos hqe_le_two
    (fun a b ↦ ‖c a b‖ ^ 2) (fun _ _ _ _ ↦ sq_nonneg _)
  refine (le_of_eq ?_).trans hmink
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Real.rpow_natCast ‖c a b‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _),
    mul_div_cancel₀ _ two_ne_zero]

/-! ### Damping, Balance, and Contraction Constants -/

private lemma succ_pow_twelve_le_thirteen_pow {r : ℕ} (hr : 12 ≤ r) :
    ((r : ℝ) + 1) ^ 12 ≤ (13 : ℝ) ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) + 1 ≤ (14 / 13 : ℝ) * ((k : ℝ) + 1) := by
      have hkR : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      linarith
    have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ 12 ≤
        (14 / 13 : ℝ) ^ 12 * ((k : ℝ) + 1) ^ 12 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hstep 12
    have hnum : (14 / 13 : ℝ) ^ 12 ≤ 13 := by norm_num
    calc
      (((k + 1 : ℕ) : ℝ) + 1) ^ 12 ≤ (14 / 13 : ℝ) ^ 12 * ((k : ℝ) + 1) ^ 12 := hpow
      _ ≤ 13 * (13 : ℝ) ^ k := mul_le_mul hnum ih (by positivity) (by positivity)
      _ = (13 : ℝ) ^ (k + 1) := by rw [pow_succ']

/-- Upper bound $(r + 1)^{1/(2r)} \le 13^{1/24}$ for every integer $r \ge 12$. -/
theorem succ_rpow_one_div_two_mul_le_thirteen {r : ℕ} (hr : 12 ≤ r) :
    ((r : ℝ) + 1) ^ (1 / (2 * (r : ℝ))) ≤ (13 : ℝ) ^ ((1 : ℝ) / 24) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 0 < r := by omega
    exact Nat.cast_pos.mpr this
  have hpow := succ_pow_twelve_le_thirteen_pow hr
  rw [← Real.rpow_natCast ((r : ℝ) + 1) 12, ← Real.rpow_natCast (13 : ℝ) r] at hpow
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (24 * (r : ℝ)))
  rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    Nat.cast_ofNat,
    show (12 : ℝ) * (1 / (24 * (r : ℝ))) = 1 / (2 * (r : ℝ)) by field_simp [hr_pos.ne']; ring,
    show (r : ℝ) * (1 / (24 * (r : ℝ))) = (1 : ℝ) / 24 by field_simp [hr_pos.ne']] at hrpow

private lemma secant_le_of_hasDerivAt_mono {f f' : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc a b)) :
    (b - a) * f x ≤ (b - x) * f a + (x - a) * f b := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · linarith
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · linarith
    · have hcont : ContinuousOn f (Set.Icc a b) :=
        fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hax
        (hcont.mono (Set.Icc_subset_Icc_right hx.2))
        (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le.trans hx.2⟩)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hxb
        (hcont.mono (Set.Icc_subset_Icc_left hx.1))
        (fun t ht ↦ hderiv t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
      have hle : (f x - f a) / (x - a) ≤ (f b - f x) / (b - x) := by
        rw [← hs₁, ← hs₂]
        exact hmono ⟨hc₁.1.le, hc₁.2.le.trans hx.2⟩ ⟨hx.1.trans hc₂.1.le, hc₂.2.le⟩
          (hc₁.2.trans hc₂.1).le
      rw [div_le_div_iff₀ (sub_pos.mpr hax) (sub_pos.mpr hxb)] at hle
      nlinarith

private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u * Real.log 3 := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t)
  let φ' : ℝ → ℝ := fun t ↦ 2 / (1 - t ^ 2)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    convert (hd1.log h1p.ne').fun_sub (hd2.log h1m.ne') using 1
    dsimp [φ']
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1p.ne', h1m.ne', hsq]
    ring
  have hmono : MonotoneOn φ' (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    dsimp [φ']
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hysq : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    rw [div_le_div_iff₀ hxsq hysq]
    nlinarith [hx.1, hy.1]
  have hsec := secant_le_of_hasDerivAt_mono (by norm_num : (0 : ℝ) < 1 / 2) ⟨hu0, hu2⟩ hderiv hmono
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφhalf : φ (1 / 2) = Real.log 3 := by
    dsimp [φ]
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  rw [hφ0, hφhalf] at hsec
  rw [Real.log_div h1pu.ne' h1mu.ne']
  change φ u ≤ 2 * u * Real.log 3
  linarith

/-- Uniform bound $\le 3$ on the hypercontractive damping-factor product
$((d + 1)/(d - 1))^{de/(2(d + e))} ((e + 1)/(e - 1))^{de/(2(d + e))}$ for all $d, e \ge 2$. -/
theorem damping_factor_prod_le_three {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) :
    (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ (((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ)))) *
      (((e : ℝ) + 1) / ((e : ℝ) - 1)) ^ (((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ)))) ≤ 3 := by
  set dR : ℝ := (d : ℝ)
  set eR : ℝ := (e : ℝ)
  have hd2 : 2 ≤ dR := Nat.ofNat_le_cast.mpr hd
  have he2 : 2 ≤ eR := Nat.ofNat_le_cast.mpr he
  have hd_pos : 0 < dR := by linarith
  have he_pos : 0 < eR := by linarith
  have hd_sub : 0 < dR - 1 := by linarith
  have he_sub : 0 < eR - 1 := by linarith
  have hlog_d : Real.log ((dR + 1) / (dR - 1)) ≤ (2 / dR) * Real.log 3 := by
    have hu2 : 1 / dR ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    have h := log_one_add_div_one_sub_le (by positivity : 0 ≤ 1 / dR) hu2
    rwa [show (1 + 1 / dR) / (1 - 1 / dR) = (dR + 1) / (dR - 1) by
      field_simp [hd_pos.ne', hd_sub.ne'],
      show 2 * (1 / dR) * Real.log 3 = (2 / dR) * Real.log 3 by ring] at h
  have hlog_e : Real.log ((eR + 1) / (eR - 1)) ≤ (2 / eR) * Real.log 3 := by
    have hu2 : 1 / eR ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) he2
    have h := log_one_add_div_one_sub_le (by positivity : 0 ≤ 1 / eR) hu2
    rwa [show (1 + 1 / eR) / (1 - 1 / eR) = (eR + 1) / (eR - 1) by
      field_simp [he_pos.ne', he_sub.ne'],
      show 2 * (1 / eR) * Real.log 3 = (2 / eR) * Real.log 3 by ring] at h
  set w : ℝ := (dR * eR) / (2 * (dR + eR))
  have hw_nn : 0 ≤ w := by positivity
  have hbd_pos : 0 < (dR + 1) / (dR - 1) := by positivity
  have hbe_pos : 0 < (eR + 1) / (eR - 1) := by positivity
  rw [Real.rpow_def_of_pos hbd_pos, Real.rpow_def_of_pos hbe_pos, ← Real.exp_add]
  have hsum : Real.log ((dR + 1) / (dR - 1)) * w + Real.log ((eR + 1) / (eR - 1)) * w ≤
      Real.log 3 := by
    calc
      Real.log ((dR + 1) / (dR - 1)) * w + Real.log ((eR + 1) / (eR - 1)) * w
        ≤ (2 / dR) * Real.log 3 * w + (2 / eR) * Real.log 3 * w :=
          add_le_add (mul_le_mul_of_nonneg_right hlog_d hw_nn)
            (mul_le_mul_of_nonneg_right hlog_e hw_nn)
      _ = Real.log 3 := by
          simp only [w]
          have hsum_pos : dR + eR ≠ 0 := by positivity
          field_simp [hd_pos.ne', he_pos.ne', hsum_pos]
          ring
  exact (Real.exp_le_exp.mpr hsum).trans_eq (Real.exp_log (by norm_num))

/-- Sharp endpoint maximum $\theta^\theta (1 - \theta)^{1 - \theta} \le (5^5 / 6^6)^{1/6}$ on the
balanced interval $\theta \in [1/6, 5/6]$. -/
theorem balanced_entropy_factor_le {θ : ℝ} (hθ1 : (1 : ℝ) / 6 ≤ θ) (hθ2 : θ ≤ (5 : ℝ) / 6) :
    θ ^ θ * (1 - θ) ^ (1 - θ) ≤ ((5 : ℝ) ^ 5 / (6 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log t + (1 - t) * Real.log (1 - t)
  let g' : ℝ → ℝ := fun t ↦ Real.log t - Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Icc ((1 : ℝ) / 6) (5 / 6), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne')
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t :=
      hsub.mul (hsub.log ht1.ne')
    convert hd1.fun_add hd2 using 1
    dsimp [g']
    field_simp [ht0.ne', ht1.ne']
    ring
  have hmono : MonotoneOn g' (Set.Icc ((1 : ℝ) / 6) (5 / 6)) := by
    intro x hx y hy hxy
    dsimp [g']
    have hx0 : 0 < x := by linarith [hx.1]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    exact sub_le_sub (Real.log_le_log hx0 hxy) (Real.log_le_log hy1 (by linarith))
  have hsec := secant_le_of_hasDerivAt_mono (by norm_num : (1 : ℝ) / 6 < 5 / 6)
    ⟨hθ1, hθ2⟩ hderiv hmono
  have hsymm : g (5 / 6) = g (1 / 6) := by
    dsimp [g]
    norm_num
    ring
  rw [hsymm] at hsec
  have hg_le : g θ ≤ g (1 / 6) := by linarith
  have hθ_pos : 0 < θ := by linarith
  have h1m_pos : 0 < 1 - θ := by linarith
  have hexp_lhs : Real.exp (g θ) = θ ^ θ * (1 - θ) ^ (1 - θ) := by
    dsimp [g]
    rw [Real.exp_add, mul_comm θ (Real.log θ), mul_comm (1 - θ) (Real.log (1 - θ)),
      ← Real.rpow_def_of_pos hθ_pos, ← Real.rpow_def_of_pos h1m_pos]
  have hexp_rhs : Real.exp (g (1 / 6)) = ((5 : ℝ) ^ 5 / (6 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
    dsimp [g]
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, Real.exp_add,
      mul_comm ((1 : ℝ) / 6), mul_comm ((5 : ℝ) / 6),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 6),
      show ((5 : ℝ) ^ 5 / (6 : ℝ) ^ 6) = (1 / 6 : ℝ) * ((5 / 6 : ℝ) ^ (5 : ℝ)) by norm_num,
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 6)]
    norm_num
  rw [← hexp_lhs, ← hexp_rhs]
  exact Real.exp_le_exp.mpr hg_le

/-- Strict upper bound $\theta^\theta (1 - \theta)^{1 - \theta} < 2/3$ on $\theta \in [1/6, 5/6]$.
-/
theorem balanced_entropy_factor_lt_two_thirds {θ : ℝ} (hθ1 : (1 : ℝ) / 6 ≤ θ)
    (hθ2 : θ ≤ (5 : ℝ) / 6) :
    θ ^ θ * (1 - θ) ^ (1 - θ) < (2 : ℝ) / 3 := by
  refine (balanced_entropy_factor_le hθ1 hθ2).trans_lt ?_
  have hlt : (5 : ℝ) ^ 5 / (6 : ℝ) ^ 6 < ((2 : ℝ) / 3) ^ (6 : ℝ) := by norm_num
  refine (Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 6)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity)]
  norm_num

/-- Uniform lower bound $p := 1 - 2e^{-8/3}$ on the probability that a random coordinate partition
splits a set of size $r \ge 12$ into $[r/6, 5r/6]$. -/
def balanceProbLower : ℝ := 1 - 2 * Real.exp (-(8 : ℝ) / 3)

lemma balanceProbLower_def : balanceProbLower = 1 - 2 * Real.exp (-(8 : ℝ) / 3) := rfl

/-- Numerical lower bound $0.86 < 1 - 2e^{-8/3}$. -/
theorem balanceProbLower_gt_eighty_six_hundredths : (86 : ℝ) / 100 < balanceProbLower := by
  rw [balanceProbLower_def]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) 8
  have h100 : (100 : ℝ) / 7 < Real.exp (8 / 3) := by
    refine lt_of_lt_of_le ?_ hsum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_inv : Real.exp (-(8 : ℝ) / 3) < 7 / 100 := by
    rw [show (-(8 : ℝ) / 3) = -(8 / 3 : ℝ) by ring, Real.exp_neg]
    have hpos : 0 < Real.exp (8 / 3) := Real.exp_pos _
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith
  linarith

/-- Positivity of `Papers.«arxiv-2609.12427».balanceProbLower`. -/
theorem balanceProbLower_pos : 0 < balanceProbLower :=
  lt_trans (by norm_num) balanceProbLower_gt_eighty_six_hundredths

/-- Strict upper bound `Papers.«arxiv-2609.12427».balanceProbLower < 1`. -/
theorem balanceProbLower_lt_one : balanceProbLower < 1 := by
  rw [balanceProbLower_def]
  linarith [Real.exp_pos (-(8 : ℝ) / 3)]

/-- Contraction prefactor $c := p^{-13/24} 13^{1/24} \cdot 3\sqrt{2}(2/3)^5$ governing the
high-degree tail in the weighted bootstrap inequality. -/
def tailContractionFactor : ℝ :=
  balanceProbLower ^ (-(13 : ℝ) / 24) * (13 : ℝ) ^ ((1 : ℝ) / 24) *
    (3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5)

lemma tailContractionFactor_def :
    tailContractionFactor =
      balanceProbLower ^ (-(13 : ℝ) / 24) * (13 : ℝ) ^ ((1 : ℝ) / 24) *
        (3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5) := rfl

lemma tailContractionFactor_nonneg : 0 ≤ tailContractionFactor := by
  rw [tailContractionFactor_def]
  have hp := balanceProbLower_pos.le
  positivity

/-- Contraction bound $c \le 3/4$ on `Papers.«arxiv-2609.12427».tailContractionFactor`. -/
theorem tailContractionFactor_le_three_fourths : tailContractionFactor ≤ (3 : ℝ) / 4 := by
  have hp45 : (4 : ℝ) / 5 ≤ balanceProbLower :=
    le_trans (by norm_num) balanceProbLower_gt_eighty_six_hundredths.le
  have hp_rpow : balanceProbLower ^ (-(13 : ℝ) / 24) ≤ ((4 : ℝ) / 5) ^ (-(13 : ℝ) / 24) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp45 (by norm_num)
  have h1 : tailContractionFactor ≤
      ((5 : ℝ) / 4) ^ ((13 : ℝ) / 24) * (13 : ℝ) ^ ((1 : ℝ) / 24) *
        (3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5) := by
    rw [tailContractionFactor_def]
    have hinv : ((4 : ℝ) / 5) ^ (-(13 : ℝ) / 24) = ((5 : ℝ) / 4) ^ ((13 : ℝ) / 24) := by
      rw [show (-(13 : ℝ) / 24) = -((13 : ℝ) / 24) by ring,
        Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      norm_num
    rw [← hinv]
    gcongr
  refine h1.trans ?_
  set A : ℝ := ((5 : ℝ) / 4) ^ ((13 : ℝ) / 24) * (13 : ℝ) ^ ((1 : ℝ) / 24) *
    (3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5)
  have hA_nn : 0 ≤ A := by positivity
  have hpow24 : A ^ (24 : ℝ) ≤ ((3 : ℝ) / 4) ^ (24 : ℝ) := by
    have hA24 : A ^ (24 : ℝ) =
        ((5 : ℝ) / 4) ^ 13 * 13 * ((2 : ℝ) ^ 12 * ((32 : ℝ) / 81) ^ 24) := by
      simp only [A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        show (13 : ℝ) / 24 * 24 = (13 : ℕ) by norm_num,
        show (1 : ℝ) / 24 * 24 = 1 by norm_num,
        Real.rpow_natCast, Real.rpow_one,
        show 3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5 = Real.sqrt 2 * (32 / 81) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        show (24 : ℝ) = (24 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        show Real.sqrt 2 ^ 24 = (Real.sqrt 2 ^ 2) ^ 12 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hA24]
    norm_num
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hpow24
    (by norm_num : (0 : ℝ) ≤ 1 / 24)
  rwa [← Real.rpow_mul hA_nn, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
    show (24 : ℝ) * (1 / 24) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hr

/-! ### Random Coordinate-Partition Concentration and Singleton-Split Probabilities -/

/-- Number of coordinates in `S` assigned to the left coordinate block (`false`) under a Boolean
partition `ω : ι → Bool`. -/
def partitionLeftCount {ι : Type*} (S : Finset ι) (ω : ι → Bool) : ℕ :=
  (S.filter (fun j ↦ ω j = false)).card

lemma partitionLeftCount_def {ι : Type*} (S : Finset ι) (ω : ι → Bool) :
    partitionLeftCount S ω = (S.filter (fun j ↦ ω j = false)).card := rfl

@[simp, grind =] lemma partitionLeftCount_empty {ι : Type*} (ω : ι → Bool) :
    partitionLeftCount (∅ : Finset ι) ω = 0 := by
  simp [partitionLeftCount_def]

@[simp, grind =] lemma partitionLeftCount_singleton {ι : Type*} (i : ι) (ω : ι → Bool) :
    partitionLeftCount {i} ω = if ω i = false then 1 else 0 := by
  rw [partitionLeftCount_def, Finset.filter_singleton]
  split_ifs <;> simp

lemma partitionLeftCount_le_card {ι : Type*} (S : Finset ι) (ω : ι → Bool) :
    partitionLeftCount S ω ≤ S.card :=
  Finset.card_filter_le _ _

private lemma partitionLeftCount_cast_sub_half {ι : Type*} (S : Finset ι) (ω : ι → Bool) :
    (partitionLeftCount S ω : ℝ) - (S.card : ℝ) / 2 =
      ∑ j ∈ S, (if ω j = false then (1 / 2 : ℝ) else -(1 / 2)) := by
  rw [partitionLeftCount_def, Finset.card_filter, Nat.cast_sum,
    show (S.card : ℝ) / 2 = ∑ _ ∈ S, (1 / 2 : ℝ) by simp [div_eq_mul_inv],
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> norm_num

private lemma cubeExpect_prod_exp_centered {ι : Type*} [Fintype ι] (t : ℝ) (T : Finset ι) :
    cubeExpect (fun ω : ι → Bool ↦
      ∏ j ∈ T, Real.exp (t * (if ω j = false then (1 / 2 : ℝ) else -(1 / 2)))) =
      Real.cosh (t / 2) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert i T' hi ih =>
    rw [cubeExpect_split_coord i]
    have hcongr : (fun ω : ι → Bool ↦
        ((∏ j ∈ insert i T', Real.exp (t *
            if Function.update ω i false j = false then (1 / 2 : ℝ) else -(1 / 2))) +
          (∏ j ∈ insert i T', Real.exp (t *
            if Function.update ω i true j = false then (1 / 2 : ℝ) else -(1 / 2)))) / 2) =
        fun ω ↦ Real.cosh (t / 2) *
          ∏ j ∈ T', Real.exp (t * (if ω j = false then (1 / 2 : ℝ) else -(1 / 2))) := by
      ext ω
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hprod_f : (∏ j ∈ T', Real.exp (t *
          if Function.update ω i false j = false then (1 / 2 : ℝ) else -(1 / 2))) =
          ∏ j ∈ T', Real.exp (t * (if ω j = false then (1 / 2 : ℝ) else -(1 / 2))) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      have hprod_t : (∏ j ∈ T', Real.exp (t *
          if Function.update ω i true j = false then (1 / 2 : ℝ) else -(1 / 2))) =
          ∏ j ∈ T', Real.exp (t * (if ω j = false then (1 / 2 : ℝ) else -(1 / 2))) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [hprod_f, hprod_t, Function.update_self, Function.update_self]
      simp only [↓reduceIte, Bool.true_eq_false, Real.cosh_eq]
      rw [show t * (1 / 2 : ℝ) = t / 2 by ring, show t * -(1 / 2 : ℝ) = -(t / 2) by ring]
      ring
    simp only [hcongr]
    rw [cubeExpect_smul, ih, Finset.card_insert_of_notMem hi, pow_succ']

private lemma cubeExpect_tail_abs_gt_le {ι : Type*} [Fintype ι] {S : Finset ι} {r : ℕ}
    (hS : S.card = r) (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) :
    cubeExpect (fun ω : ι → Bool ↦
      if δ < |(partitionLeftCount S ω : ℝ) - (r : ℝ) / 2| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-2 * δ ^ 2 / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℝ := 4 * δ / (r : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  let Z : (ι → Bool) → ℝ := fun ω ↦ (partitionLeftCount S ω : ℝ) - (r : ℝ) / 2
  have hmgf_pos : cubeExpect (fun ω ↦ Real.exp (t * Z ω)) ≤
      Real.exp ((r : ℝ) * (t ^ 2 / 8)) := by
    have heq : (fun ω : ι → Bool ↦ Real.exp (t * Z ω)) =
        fun ω ↦ ∏ j ∈ S, Real.exp (t * (if ω j = false then (1 / 2 : ℝ) else -(1 / 2))) := by
      ext ω
      dsimp [Z]
      rw [← hS, partitionLeftCount_cast_sub_half, Finset.mul_sum, Real.exp_sum]
    rw [heq, cubeExpect_prod_exp_centered, hS]
    calc
      Real.cosh (t / 2) ^ r ≤ Real.exp ((t / 2) ^ 2 / 2) ^ r :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq (t / 2)) r
      _ = Real.exp ((r : ℝ) * (t ^ 2 / 8)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hmgf_neg : cubeExpect (fun ω ↦ Real.exp (-t * Z ω)) ≤
      Real.exp ((r : ℝ) * (t ^ 2 / 8)) := by
    have heq : (fun ω : ι → Bool ↦ Real.exp (-t * Z ω)) =
        fun ω ↦ ∏ j ∈ S, Real.exp ((-t) * (if ω j = false then (1 / 2 : ℝ) else -(1 / 2))) := by
      ext ω
      dsimp [Z]
      rw [← hS, partitionLeftCount_cast_sub_half, Finset.mul_sum, Real.exp_sum]
    rw [heq, cubeExpect_prod_exp_centered, hS]
    calc
      Real.cosh (-t / 2) ^ r ≤ Real.exp ((-t / 2) ^ 2 / 2) ^ r :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq (-t / 2)) r
      _ = Real.exp ((r : ℝ) * (t ^ 2 / 8)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hpt : ∀ ω : ι → Bool, (if δ < |Z ω| then (1 : ℝ) else 0) ≤
      Real.exp (-(t * δ)) * (Real.exp (t * Z ω) + Real.exp (-t * Z ω)) := by
    intro ω
    split_ifs with hgt
    · rw [lt_abs] at hgt
      rcases hgt with hpos | hneg
      · have h1 : 1 ≤ Real.exp (-(t * δ)) * Real.exp (t * Z ω) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        have h2 : 0 ≤ Real.exp (-(t * δ)) * Real.exp (-t * Z ω) := by positivity
        linarith
      · have h1 : 1 ≤ Real.exp (-(t * δ)) * Real.exp (-t * Z ω) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        have h2 : 0 ≤ Real.exp (-(t * δ)) * Real.exp (t * Z ω) := by positivity
        linarith
    · positivity
  calc
    cubeExpect (fun ω ↦ if δ < |Z ω| then (1 : ℝ) else 0)
      ≤ cubeExpect (fun ω ↦ Real.exp (-(t * δ)) *
          (Real.exp (t * Z ω) + Real.exp (-t * Z ω))) := cubeExpect_mono hpt
    _ = Real.exp (-(t * δ)) *
          (cubeExpect (fun ω ↦ Real.exp (t * Z ω)) +
            cubeExpect (fun ω ↦ Real.exp (-t * Z ω))) := by
        rw [cubeExpect_smul, cubeExpect_add]
    _ ≤ Real.exp (-(t * δ)) *
          (Real.exp ((r : ℝ) * (t ^ 2 / 8)) + Real.exp ((r : ℝ) * (t ^ 2 / 8))) := by
        gcongr
    _ = 2 * Real.exp (-2 * δ ^ 2 / (r : ℝ)) := by
        rw [← two_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        simp only [t]
        field_simp [hr_pos.ne']
        ring

/-- Hoeffding lower bound $1 - 2e^{-2r/9}$ on the uniform probability that a random coordinate
partition places between $r/6$ and $5r/6$ elements of an $r$-element subset $S$ into the left
block, for every $r \ge 1$. -/
theorem hoeffding_cubeExpect_balanced {ι : Type*} [Fintype ι] {S : Finset ι} {r : ℕ}
    (hS : S.card = r) (hr : 1 ≤ r) :
    1 - 2 * Real.exp (-2 * (r : ℝ) / 9) ≤
      cubeExpect (fun ω : ι → Bool ↦
        if (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
            (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6
          then (1 : ℝ) else 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomp : ∀ ω : ι → Bool,
      (if (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
          (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6
        then (1 : ℝ) else 0) =
      1 - (if (r : ℝ) / 3 < |(partitionLeftCount S ω : ℝ) - (r : ℝ) / 2|
        then (1 : ℝ) else 0) := by
    intro ω
    have hiff : ((r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
        (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6) ↔
        ¬ ((r : ℝ) / 3 < |(partitionLeftCount S ω : ℝ) - (r : ℝ) / 2|) := by
      rw [not_lt, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    by_cases hb : (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
        (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6
    · have hnot : ¬ ((r : ℝ) / 3 < |(partitionLeftCount S ω : ℝ) - (r : ℝ) / 2|) := hiff.mp hb
      simp [hb, hnot]
    · have hlt : (r : ℝ) / 3 < |(partitionLeftCount S ω : ℝ) - (r : ℝ) / 2| :=
        not_not.mp (mt hiff.mpr hb)
      simp [hb, hlt]
  simp_rw [hcomp]
  rw [cubeExpect_sub, cubeExpect_const]
  have htail := cubeExpect_tail_abs_gt_le hS hr (by positivity : 0 ≤ (r : ℝ) / 3)
  rw [show -2 * ((r : ℝ) / 3) ^ 2 / (r : ℝ) = -2 * (r : ℝ) / 9 by
    field_simp [hr_pos.ne']; ring] at htail
  linarith

/-- Common high-degree balance probability bound
$1 - 2e^{-8/3} \le \mathbb{P}_\omega(r/6 \le N_S \le 5r/6)$ for every $r$-element subset $S$ with
$r \ge 12$. -/
theorem balanceProbLower_le_cubeExpect_balanced {ι : Type*} [Fintype ι] {S : Finset ι} {r : ℕ}
    (hS : S.card = r) (hr : 12 ≤ r) :
    balanceProbLower ≤
      cubeExpect (fun ω : ι → Bool ↦
        if (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
            (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6
          then (1 : ℝ) else 0) := by
  refine (le_of_le_of_eq ?_ rfl).trans (hoeffding_cubeExpect_balanced hS (by omega))
  rw [balanceProbLower_def]
  have hr12 : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hexp : Real.exp (-2 * (r : ℝ) / 9) ≤ Real.exp (-(8 : ℝ) / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma partitionLeftCount_insert_update {ι : Type*} [DecidableEq ι] {i : ι} {T : Finset ι}
    (hi : i ∉ T) (ω : ι → Bool) :
    partitionLeftCount (insert i T) (Function.update ω i false) = partitionLeftCount T ω + 1 ∧
      partitionLeftCount (insert i T) (Function.update ω i true) = partitionLeftCount T ω := by
  have hfilt : ∀ b : Bool, (T.filter fun j ↦ Function.update ω i b j = false) =
      T.filter (fun j ↦ ω j = false) := fun b ↦
    Finset.filter_congr fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  have hnotMem : i ∉ T.filter (fun j ↦ ω j = false) := fun hm ↦ hi (Finset.mem_filter.mp hm).1
  constructor
  · rw [partitionLeftCount_def, Finset.filter_insert, Function.update_self]
    simp only [↓reduceIte, hfilt false]
    rw [Finset.card_insert_of_notMem hnotMem, ← partitionLeftCount_def]
  · rw [partitionLeftCount_def, Finset.filter_insert, Function.update_self]
    simp only [Bool.true_eq_false, ↓reduceIte, hfilt true, ← partitionLeftCount_def]

private lemma cubeExpect_partitionLeftCount_eq_zero {ι : Type*} [Fintype ι] (T : Finset ι) :
    cubeExpect (fun ω : ι → Bool ↦ if partitionLeftCount T ω = 0 then (1 : ℝ) else 0) =
      1 / (2 : ℝ) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert i T' hi ih =>
    rw [cubeExpect_split_coord i]
    have hcongr : (fun ω : ι → Bool ↦
        ((if partitionLeftCount (insert i T') (Function.update ω i false) = 0
            then (1 : ℝ) else 0) +
          (if partitionLeftCount (insert i T') (Function.update ω i true) = 0
            then (1 : ℝ) else 0)) / 2) =
        fun ω ↦ (1 / 2 : ℝ) * (if partitionLeftCount T' ω = 0 then (1 : ℝ) else 0) := by
      ext ω
      obtain ⟨hf, ht⟩ := partitionLeftCount_insert_update hi ω
      rw [hf, ht]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
      ring
    simp only [hcongr]
    rw [cubeExpect_smul, ih, Finset.card_insert_of_notMem hi, pow_succ']
    ring

/-- Exact uniform probability $r / 2^r$ that a random coordinate partition assigns exactly one
element of an $r$-element subset $S$ to the left block. -/
theorem cubeExpect_partitionLeftCount_eq_one {ι : Type*} [Fintype ι] {S : Finset ι} {r : ℕ}
    (hS : S.card = r) :
    cubeExpect (fun ω : ι → Bool ↦ if partitionLeftCount S ω = 1 then (1 : ℝ) else 0) =
      (r : ℝ) / (2 : ℝ) ^ r := by
  classical
  subst hS
  induction S using Finset.induction with
  | empty => simp
  | insert i T' hi ih =>
    rw [cubeExpect_split_coord i]
    have hcongr : (fun ω : ι → Bool ↦
        ((if partitionLeftCount (insert i T') (Function.update ω i false) = 1
            then (1 : ℝ) else 0) +
          (if partitionLeftCount (insert i T') (Function.update ω i true) = 1
            then (1 : ℝ) else 0)) / 2) =
        fun ω ↦ (1 / 2 : ℝ) *
          ((if partitionLeftCount T' ω = 0 then (1 : ℝ) else 0) +
            (if partitionLeftCount T' ω = 1 then (1 : ℝ) else 0)) := by
      ext ω
      obtain ⟨hf, ht⟩ := partitionLeftCount_insert_update hi ω
      rw [hf, ht]
      by_cases h0 : partitionLeftCount T' ω = 0
      · simp only [h0, zero_add, ↓reduceIte, zero_ne_one]; ring
      · have hne : partitionLeftCount T' ω + 1 ≠ 1 := by omega
        simp only [h0, hne, ↓reduceIte]; ring
    simp only [hcongr]
    rw [cubeExpect_smul, cubeExpect_add, cubeExpect_partitionLeftCount_eq_zero, ih,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ']
    ring

end Papers.arxiv_2609_12427
end

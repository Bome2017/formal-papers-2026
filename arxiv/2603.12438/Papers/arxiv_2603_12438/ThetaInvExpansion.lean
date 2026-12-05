module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.EllipticLiouville
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Laurent Expansion of $1 / \theta(z; q)$ and Root-of-Unity Product Identities

Lemma 2.12 (`thetaInvCoeff`, `thetaInvCoeff_neg_eq`, `hasSum_thetaQ_inv`, `thetaQ_inv_eq_tsum`),
root-of-unity $q$-Pochhammer product identities, and Laurent Vandermonde determinants for
Taro Kimura, *Determinantal formulas for Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter Set Topology
open scoped BigOperators Polynomial Real

/-! ### Lemma 2.12: Laurent expansion of $1 / \theta(z; q)$ on $\|q\| < \|z\| < 1$ -/

/-- Laurent series coefficients $c_m$ of $1 / \theta(z; q)$ on the annulus
$\lVert q \rVert < \lVert z \rVert < 1$ (eq. 2.37, with negative-index exponent repaired from
$\binom{n}{2} + (|m| - 1)(n + 1)$ to $\binom{n+1}{2} + |m|(n + 1)$). -/
noncomputable def thetaInvCoeff (q : ℂ) (m : ℤ) : ℂ :=
  (TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
    if 0 ≤ m then
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + m.toNat * n)
    else
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (-m).toNat * (n + 1))

/-- Definitional unfolding of `thetaInvCoeff`. -/
theorem thetaInvCoeff_def (q : ℂ) (m : ℤ) :
    thetaInvCoeff q m =
      (TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
        if 0 ≤ m then
          ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + m.toNat * n)
        else
          ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (-m).toNat * (n + 1)) := rfl

/-- Negative-index reflection $c_m = q^{|m|} c_{-m}$ for $m < 0$. -/
theorem thetaInvCoeff_neg_eq (q : ℂ) {m : ℤ} (hm : m < 0) :
    thetaInvCoeff q m = q ^ (-m).toNat * thetaInvCoeff q (-m) := by
  have hnot : ¬ (0 : ℤ) ≤ m := by omega
  have hpos : (0 : ℤ) ≤ -m := by omega
  simp only [thetaInvCoeff, hnot, hpos, ↓reduceIte]
  rw [mul_left_comm, ← tsum_mul_left]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : (n + 1).choose 2 + (-m).toNat * (n + 1) =
      (-m).toNat + ((n + 1).choose 2 + (-m).toNat * n) := by ring
  rw [hexp, pow_add]; ring

/-- Partial-fraction series representation of `1 / θ(z; q)` on `ℂ \ q^ℤ`. -/
noncomputable def thetaInvPartialFrac (q z : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
    ((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ n)) +
      ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) /
        (1 - z⁻¹ * q ^ (r + 1)))

/-- Absolute double summability of the nonnegative-power branch of `1 / θ(z; q)` on `‖z‖ < 1`. -/
lemma summable_thetaInv_pos {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖(-1 : ℂ) ^ p.1 * q ^ ((p.1 + 1).choose 2 + p.2 * p.1) * z ^ p.2‖ := by
  have hdom : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖z‖ ^ p.2 :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
      (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ pow_nonneg (norm_nonneg z) _)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨n, k⟩ ↦ ?_
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle : n ≤ (n + 1).choose 2 + k * n := by
    have hc : n ≤ (n + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    omega
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) (pow_nonneg (norm_nonneg z) k)

/-- Absolute double summability of the negative-power branch of `1 / θ(z; q)` on
`‖q‖ < ‖z‖ < 1`. -/
lemma summable_thetaInv_neg {q z : ℂ} (hq : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖(-1 : ℂ) ^ p.1 * q ^ ((p.1 + 1).choose 2 + (p.2 + 1) * (p.1 + 1)) *
        z ^ (-((p.2 + 1 : ℕ) : ℤ))‖ := by
  have hq1 : ‖q‖ < 1 := hq.trans hz
  have hz₀ : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg q) hq
  have hqz : ‖q‖ / ‖z‖ < 1 := (div_lt_one hz₀).mpr hq
  have hdom : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * (‖q‖ / ‖z‖) ^ (p.2 + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_of_nonneg
      ((summable_geometric_of_lt_one (by positivity) hqz).comp_injective
        (add_left_injective 1))
      (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ pow_nonneg (by positivity) _)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨r, k⟩ ↦ ?_
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, zpow_neg,
    zpow_natCast, norm_inv, inv_pow, div_eq_mul_inv, mul_pow]
  have hle : r + (k + 1) ≤ (r + 1).choose 2 + (k + 1) * (r + 1) := by
    have hc : r ≤ (r + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    nlinarith
  calc ‖q‖ ^ ((r + 1).choose 2 + (k + 1) * (r + 1)) * (‖z‖ ^ (k + 1))⁻¹
    _ ≤ ‖q‖ ^ (r + (k + 1)) * (‖z‖ ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle) (inv_nonneg.mpr (pow_nonneg hz₀.le _))
    _ = ‖q‖ ^ r * (‖q‖ ^ (k + 1) * (‖z‖ ^ (k + 1))⁻¹) := by rw [pow_add]; ring

/-- On the annulus `‖q‖ < ‖z‖ < 1`, the Laurent series `∑_{m ∈ ℤ} c_m z^m` sums to
`thetaInvPartialFrac q z`. -/
lemma hasSum_thetaInvPartialFrac {q z : ℂ} (hq : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℤ ↦ thetaInvCoeff q m * z ^ m) (thetaInvPartialFrac q z) := by
  have hq1 : ‖q‖ < 1 := hq.trans hz
  have hz₀ : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg q) hq
  have hpos_sum : HasSum (fun k : ℕ ↦ thetaInvCoeff q (k : ℤ) * z ^ (k : ℤ))
      ((TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ n)) := by
    let f : ℕ → ℕ → ℂ := fun n k ↦ (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + k * n) * z ^ k
    have hs : Summable (Function.uncurry f) := (summable_thetaInv_pos hq1 hz).of_norm
    have hcomm := hs.tsum_comm
    have hinner1 (k : ℕ) :
        (∑' n : ℕ, f n k) =
          (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + k * n)) * z ^ k := tsum_mul_right
    have hinner2 (n : ℕ) :
        (∑' k : ℕ, f n k) =
          (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ n) := by
      have hgeo : ‖z * q ^ n‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg z)
          (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hz
      have hterm (k : ℕ) : f n k =
          ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2)) * (z * q ^ n) ^ k := by
        dsimp only [f]
        rw [pow_add, mul_pow, ← pow_mul, mul_comm k n]; ring
      simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hgeo, div_eq_mul_inv]
    simp_rw [hinner1] at hcomm
    simp_rw [hinner2] at hcomm
    have hsum_k : Summable fun k : ℕ ↦
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + k * n)) * z ^ k := by
      simp_rw [← hinner1]; exact hs.prod_symm.prod
    convert (hsum_k.hasSum.mul_left (TauCeti.qPochhammerInf q q ^ 2)⁻¹) using 1
    · ext k; simp [thetaInvCoeff]; ring
    · rw [← hcomm]
  have hneg_sum : HasSum (fun k : ℕ ↦ thetaInvCoeff q (Int.negSucc k) * z ^ (Int.negSucc k))
      ((TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
        ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) /
          (1 - z⁻¹ * q ^ (r + 1))) := by
    let f : ℕ → ℕ → ℂ := fun r k ↦
      (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2 + (k + 1) * (r + 1)) * z ^ (-((k + 1 : ℕ) : ℤ))
    have hs : Summable (Function.uncurry f) := (summable_thetaInv_neg hq hz).of_norm
    have hcomm := hs.tsum_comm
    have hinner1 (k : ℕ) :
        (∑' r : ℕ, f r k) =
          (∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2 + (k + 1) * (r + 1))) *
            z ^ (-((k + 1 : ℕ) : ℤ)) := tsum_mul_right
    have hinner2 (r : ℕ) :
        (∑' k : ℕ, f r k) =
          (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) /
            (1 - z⁻¹ * q ^ (r + 1)) := by
      have hgeo : ‖z⁻¹ * q ^ (r + 1)‖ < 1 := by
        rw [norm_mul, norm_inv, norm_pow, inv_mul_eq_div]
        have h1 : ‖q‖ ^ (r + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq1.le (by omega)
        exact (div_le_div_of_nonneg_right h1 hz₀.le).trans_lt ((div_lt_one hz₀).mpr hq)
      have hterm (k : ℕ) : f r k =
          ((-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1))) *
            (z⁻¹ * q ^ (r + 1)) ^ k := by
        dsimp only [f]
        have hexp : (r + 1).choose 2 + (k + 1) * (r + 1) =
            (r + 1).choose 2 + (r + 1) + (r + 1) * k := by ring
        rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ', hexp, pow_add, pow_add, pow_mul, mul_pow]
        ring
      simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hgeo, div_eq_mul_inv]
    simp_rw [hinner1] at hcomm
    simp_rw [hinner2] at hcomm
    have hsum_k : Summable fun k : ℕ ↦
        (∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2 + (k + 1) * (r + 1))) *
          z ^ (-((k + 1 : ℕ) : ℤ)) := by
      simp_rw [← hinner1]; exact hs.prod_symm.prod
    convert (hsum_k.hasSum.mul_left (TauCeti.qPochhammerInf q q ^ 2)⁻¹) using 1
    · ext k
      have hnot : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
      simp only [thetaInvCoeff, hnot, ↓reduceIte, Int.neg_negSucc, Int.toNat_natCast, zpow_negSucc]
      rw [zpow_neg, zpow_natCast, mul_assoc]
    · rw [← hcomm]
  rw [thetaInvPartialFrac, mul_add]
  exact hpos_sum.of_nat_of_neg_add_one hneg_sum

/-- Summability of `a n / (1 - u n)` when `a` is absolutely summable and `u n → 0`. -/
lemma summable_div_one_sub_of_tendsto_zero {a u : ℕ → ℂ}
    (ha : Summable fun n ↦ ‖a n‖) (hu : Tendsto u atTop (𝓝 0))
    (_hne : ∀ n, 1 - u n ≠ 0) :
    Summable fun n ↦ a n / (1 - u n) := by
  refine (ha.mul_left 2).of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ ?_)
  have ht : Tendsto (fun n ↦ ‖1 - u n‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 - u n) atTop (𝓝 ((1 : ℂ) - 0)) := tendsto_const_nhds.sub hu
    simpa only [sub_zero, norm_one] using h1.norm
  refine (ht.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun n hn ↦ ?_
  rw [norm_div]
  calc ‖a n‖ / ‖1 - u n‖ ≤ ‖a n‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hn
    _ = 2 * ‖a n‖ := by ring

/-- Absolute summability of the triangular-number coefficients `(-1)^n q^{C(n+1, 2)}`. -/
lemma summable_tri_coeff {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * q ^ (n + 1).choose 2‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun n ↦ ?_
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_norm]
  have hle : n ≤ (n + 1).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle

/-- Telescoping identity `∑_{n ≥ 0} (-1)^n (q^{C(n+1,2)} + q^{C(n+2,2)}) = 1` for `‖q‖ < 1`. -/
lemma tsum_telescope_tri {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * (q ^ (n + 1).choose 2 + q ^ (n + 2).choose 2)) = 1 := by
  have hsum : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n + 1).choose 2 :=
    (summable_tri_coeff hq).of_norm
  have hdiff : ∀ n : ℕ, (-1 : ℂ) ^ n * (q ^ (n + 1).choose 2 + q ^ (n + 2).choose 2) =
      (-1 : ℂ) ^ n * q ^ (n + 1).choose 2 - (-1 : ℂ) ^ (n + 1) * q ^ (n + 2).choose 2 := by
    intro n; rw [pow_succ]; ring
  simp_rw [hdiff]
  have hsub := hsum.tsum_sub (hsum.comp_injective (add_left_injective 1))
  simp only [Function.comp_apply] at hsub
  rw [hsub]
  conv_lhs => arg 1; rw [hsum.tsum_eq_zero_add]
  simp

/-- Multiplicative `q`-shift identity
`thetaInvPartialFrac q (q * z) = -z * thetaInvPartialFrac q z` away from `q^ℤ`. -/
lemma thetaInvPartialFrac_mul_left {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hz : z ≠ 0) (hzq : ∀ m : ℤ, z ≠ q ^ m) :
    thetaInvPartialFrac q (q * z) = -z * thetaInvPartialFrac q z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (ne_comm.mp (by simpa using hzq 0))
  have hpos_s : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ n) :=
    summable_div_one_sub_of_tendsto_zero (summable_tri_coeff hq)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z)
      fun n h ↦ hzq (-(n : ℤ)) (by
        have h1 : z * q ^ n = 1 := (sub_eq_zero.mp h).symm
        rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left h1)
  have hneg_s : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) / (1 - z⁻¹ * q ^ (r + 1)) := by
    refine summable_div_one_sub_of_tendsto_zero ?_
      (by simpa using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
          (tendsto_add_atTop_nat 1)).const_mul z⁻¹)
      fun r h ↦ hzq ((r + 1 : ℕ) : ℤ) (by
        have h1 : z⁻¹ * q ^ (r + 1) = 1 := (sub_eq_zero.mp h).symm
        rw [zpow_natCast]; exact inv_inj.mp (eq_inv_of_mul_eq_one_left h1))
    refine ((summable_tri_coeff hq).mul_right (‖z⁻¹‖ * ‖q‖)).of_norm_bounded fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_norm]
    have hle : ‖q‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2 * (z⁻¹ * q ^ (r + 1))‖
      _ = ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * (‖z⁻¹‖ * (‖q‖ ^ r * ‖q‖)) := by
          simp only [norm_mul, norm_pow, pow_succ]
      _ ≤ ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * (‖z⁻¹‖ * (1 * ‖q‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hle (norm_nonneg q)) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * (‖z⁻¹‖ * ‖q‖) := by ring
  have hneg_qz : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * ((q * z)⁻¹ * q ^ (r + 1)) /
        (1 - (q * z)⁻¹ * q ^ (r + 1)) := by
    refine summable_div_one_sub_of_tendsto_zero ?_
      (by simpa using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
          (tendsto_add_atTop_nat 1)).const_mul (q * z)⁻¹)
      fun r h ↦ hzq (r : ℤ) (by
        have h1 : (q * z)⁻¹ * q ^ (r + 1) = 1 := (sub_eq_zero.mp h).symm
        rw [mul_inv, pow_succ] at h1
        have h2 : z⁻¹ * q ^ r = 1 := by
          calc z⁻¹ * q ^ r = (q * q⁻¹) * (z⁻¹ * q ^ r) := by rw [mul_inv_cancel₀ hq₀, one_mul]
            _ = q⁻¹ * z⁻¹ * (q ^ r * q) := by ring
            _ = 1 := h1
        rw [zpow_natCast]; exact inv_inj.mp (eq_inv_of_mul_eq_one_left h2))
    refine ((summable_tri_coeff hq).mul_right (‖(q * z)⁻¹‖ * ‖q‖)).of_norm_bounded fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_norm]
    have hle : ‖q‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2 * ((q * z)⁻¹ * q ^ (r + 1))‖
      _ = ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * (‖(q * z)⁻¹‖ * (‖q‖ ^ r * ‖q‖)) := by
          simp only [norm_mul, norm_pow, pow_succ]
      _ ≤ ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * (‖(q * z)⁻¹‖ * (1 * ‖q‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hle (norm_nonneg q)) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * (‖(q * z)⁻¹‖ * ‖q‖) := by ring
  have h1 : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - (q * z) * q ^ n)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1)) :=
    tsum_congr fun n ↦ by congr 1; rw [pow_succ]; ring
  have h2 : (∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * ((q * z)⁻¹ * q ^ (r + 1)) /
        (1 - (q * z)⁻¹ * q ^ (r + 1))) =
      z⁻¹ / (1 - z⁻¹) +
        ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 2).choose 2) * (z⁻¹ * q ^ (r + 1)) /
          (1 - z⁻¹ * q ^ (r + 1)) := by
    rw [hneg_qz.tsum_eq_zero_add]
    congr 1
    · simp only [zero_add, pow_one, Nat.choose_eq_zero_of_lt (by omega : 1 < 2),
        pow_zero, one_mul, mul_inv]
      have hcancel : q⁻¹ * z⁻¹ * q = z⁻¹ := by
        rw [mul_comm q⁻¹ z⁻¹, mul_assoc, inv_mul_cancel₀ hq₀, mul_one]
      rw [hcancel]
    · refine tsum_congr fun r ↦ ?_
      have hq_cancel : (q * z)⁻¹ * q ^ (r + 1 + 1) = z⁻¹ * q ^ (r + 1) := by
        rw [mul_inv, pow_succ]; field_simp [hq₀]
      rw [hq_cancel]
  have hpos_qz : Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1)) :=
    summable_div_one_sub_of_tendsto_zero (summable_tri_coeff hq)
      (by simpa using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
          (tendsto_add_atTop_nat 1)).const_mul z)
      fun n h ↦ hzq (-((n + 1 : ℕ) : ℤ)) (by
        have h1 : z * q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
        rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left h1)
  have hpos_shift := (hpos_s.comp_injective (add_left_injective 1))
  have hneg_shift := (hneg_qz.comp_injective (add_left_injective 1))
  have hneg_shift' : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ (r + 1) * q ^ ((r + 2).choose 2) * (z⁻¹ * q ^ (r + 1)) /
        (1 - z⁻¹ * q ^ (r + 1)) := by
    refine hneg_shift.congr fun r ↦ ?_
    have hq_cancel : (q * z)⁻¹ * q ^ (r + 1 + 1) = z⁻¹ * q ^ (r + 1) := by
      rw [mul_inv, pow_succ]; field_simp [hq₀]
    simp only [Function.comp_apply, hq_cancel]
  simp only [thetaInvPartialFrac, h1, h2]
  rw [hpos_s.tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  have hcomb : ((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1))) +
        (z⁻¹ / (1 - z⁻¹) + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 2).choose 2) *
          (z⁻¹ * q ^ (r + 1)) / (1 - z⁻¹ * q ^ (r + 1)))) +
      z * (((1 - z)⁻¹ + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) /
          (1 - z * q ^ (n + 1))) +
        ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) /
          (1 - z⁻¹ * q ^ (r + 1))) = 0 := by
    rw [mul_add, mul_add, ← tsum_mul_left, ← tsum_mul_left]
    have hdiff1 := hpos_qz.add (hpos_shift.mul_left z)
    have hdiff2 := hneg_shift'.add (hneg_s.mul_left z)
    have h12 := (hpos_qz.tsum_add (hpos_shift.mul_left z)).symm
    have h34 := (hneg_shift'.tsum_add (hneg_s.mul_left z)).symm
    have h1234 := (hdiff1.tsum_add hdiff2).symm
    simp only [Function.comp_apply, show ∀ b : ℕ, b + 1 + 1 = b + 2 from fun _ ↦ rfl] at h12 h1234
    have hconst : z⁻¹ / (1 - z⁻¹) + z * (1 - z)⁻¹ = -1 := by
      have h1zinv' : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_comm.mpr fun h ↦ h1z (by
        have := inv_inj.mp (h.trans inv_one.symm); simp [this]))
      have h1z' : z - 1 ≠ 0 := by
        rw [show z - 1 = -(1 - z) by ring]; exact neg_ne_zero.mpr h1z
      have hc1 : z⁻¹ / (1 - z⁻¹) = 1 / (z - 1) := by
        rw [div_eq_div_iff h1zinv' h1z']
        calc z⁻¹ * (z - 1) = z⁻¹ * z - z⁻¹ := by ring
          _ = 1 - z⁻¹ := by rw [inv_mul_cancel₀ hz]
          _ = 1 * (1 - z⁻¹) := (one_mul _).symm
      have hc2 : z * (1 - z)⁻¹ = -(z / (z - 1)) := by
        rw [← div_eq_mul_inv, show 1 - z = -(z - 1) by ring, div_neg]
      rw [hc1, hc2, ← sub_eq_add_neg, ← sub_div]
      have hnum : (1 : ℂ) - z = -(z - 1) := by ring
      rw [hnum, neg_div, div_self h1z']
    have hterm : (∑' n : ℕ,
        ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1)) +
          z * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) / (1 - z * q ^ (n + 1))) +
          ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) * (z⁻¹ * q ^ (n + 1)) /
            (1 - z⁻¹ * q ^ (n + 1)) +
            z * ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (z⁻¹ * q ^ (n + 1)) /
              (1 - z⁻¹ * q ^ (n + 1)))))) = 1 := by
      conv_rhs => rw [← tsum_telescope_tri hq]
      refine tsum_congr fun n ↦ ?_
      have hden1 : 1 - z * q ^ (n + 1) ≠ 0 := fun h ↦ hzq (-((n + 1 : ℕ) : ℤ)) (by
        have h1 : z * q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
        rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left h1)
      have hden2 : 1 - z⁻¹ * q ^ (n + 1) ≠ 0 := fun h ↦ hzq ((n + 1 : ℕ) : ℤ) (by
        have h1 : z⁻¹ * q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
        rw [zpow_natCast]; exact inv_inj.mp (eq_inv_of_mul_eq_one_left h1))
      have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hpair1 :
          (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1)) +
            z * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) / (1 - z * q ^ (n + 1))) =
          (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) := by
        have hnum : (-1 : ℂ) ^ n * q ^ (n + 1).choose 2 +
            z * ((-1 : ℂ) ^ (n + 1) * q ^ (n + 2).choose 2) =
            ((-1 : ℂ) ^ n * q ^ (n + 1).choose 2) * (1 - z * q ^ (n + 1)) := by
          rw [hch, pow_add, pow_succ]; ring
        rw [← mul_div_assoc, ← add_div, hnum, mul_div_cancel_right₀ _ hden1]
      have hpair2 :
          (-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) * (z⁻¹ * q ^ (n + 1)) /
            (1 - z⁻¹ * q ^ (n + 1)) +
          z * ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (z⁻¹ * q ^ (n + 1)) /
            (1 - z⁻¹ * q ^ (n + 1))) =
          (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) := by
        have hnum : (-1 : ℂ) ^ (n + 1) * q ^ (n + 2).choose 2 * (z⁻¹ * q ^ (n + 1)) +
            z * ((-1 : ℂ) ^ n * q ^ (n + 1).choose 2 * (z⁻¹ * q ^ (n + 1))) =
            ((-1 : ℂ) ^ n * q ^ (n + 2).choose 2) * (1 - z⁻¹ * q ^ (n + 1)) := by
          rw [hch, pow_add, pow_succ, pow_zero, one_mul]
          calc (-1 : ℂ) ^ n * -1 * q ^ ((n + 1).choose 2 + (n + 1)) * (z⁻¹ * q ^ (n + 1)) +
                z * ((-1 : ℂ) ^ n * q ^ (n + 1).choose 2 * (z⁻¹ * q ^ (n + 1)))
            _ = (-1 : ℂ) ^ n * (q ^ (n + 1).choose 2 * q ^ (n + 1)) *
                  ((z * z⁻¹) - z⁻¹ * q ^ (n + 1)) := by ring
            _ = (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1)) *
                  (1 - z⁻¹ * q ^ (n + 1)) := by rw [mul_inv_cancel₀ hz, ← pow_add]
        rw [← mul_div_assoc, ← add_div, hnum, mul_div_cancel_right₀ _ hden2]
      rw [hpair1, hpair2]; ring
    have hrearr :
        ((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1))) +
          (z⁻¹ / (1 - z⁻¹) + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 2).choose 2) *
            (z⁻¹ * q ^ (r + 1)) / (1 - z⁻¹ * q ^ (r + 1)))) +
        ((z * (1 - z)⁻¹ + ∑' n : ℕ, z * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) /
            (1 - z * q ^ (n + 1)))) +
          ∑' r : ℕ, z * ((-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) /
            (1 - z⁻¹ * q ^ (r + 1)))) =
        (z⁻¹ / (1 - z⁻¹) + z * (1 - z)⁻¹) +
          (((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - z * q ^ (n + 1))) +
            ∑' n : ℕ, z * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) /
              (1 - z * q ^ (n + 1)))) +
           ((∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 2).choose 2) * (z⁻¹ * q ^ (r + 1)) /
              (1 - z⁻¹ * q ^ (r + 1))) +
            ∑' r : ℕ, z * ((-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (z⁻¹ * q ^ (r + 1)) /
              (1 - z⁻¹ * q ^ (r + 1))))) := by ring
    simp only [← mul_assoc] at h12 h34 h1234 hterm hrearr ⊢
    rw [hrearr, hconst, h12, h34, h1234, hterm]; ring
  simp only [zero_add, Nat.choose_eq_zero_of_lt (by omega : 1 < 2), pow_zero, mul_one]
  rw [← inv_pow]
  linear_combination (TauCeti.qPochhammerInf q q ^ 2)⁻¹ * hcomb

/-- Identification `thetaInvPartialFrac q z = (thetaQ q z)⁻¹` via elliptic Liouville. -/
lemma thetaInvPartialFrac_eq_inv {q z : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hz : z ≠ 0) (hzq : ∀ m : ℤ, z ≠ q ^ m) :
    thetaInvPartialFrac q z = (thetaQ q z)⁻¹ := by
  obtain ⟨τ, hτ, hqτ⟩ := exists_tau_of_norm_lt_one hq hq₀
  obtain ⟨u, hu⟩ := exists_u_of_ne_zero hz
  have hθ_ne : thetaQ q z ≠ 0 := fun h0 ↦
    let ⟨m, hm⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ z).mp h0; hzq m hm
  apply eq_inv_of_mul_eq_one_right
  -- Define `H v = thetaQ q (e^{2π i v}) * thetaInvPartialFrac q (e^{2π i v})`,
  -- filled by `1` on `q^ℤ`
  classical
  let H : ℂ → ℂ := fun v ↦
    if ∀ m : ℤ, cexp (2 * π * I * v) ≠ q ^ m then
      thetaQ q (cexp (2 * π * I * v)) * thetaInvPartialFrac q (cexp (2 * π * I * v))
    else 1
  have hH1 : ∀ v, H (v + 1) = H v := fun v ↦ by simp only [H, exp_two_pi_I_add_one]
  have hHτ : ∀ v, H (v + τ) = H v := by
    intro v
    have hiff : (∀ m : ℤ, cexp (2 * π * I * (v + τ)) ≠ q ^ m) ↔
        (∀ m : ℤ, cexp (2 * π * I * v) ≠ q ^ m) := by
      rw [exp_two_pi_I_add_tau hqτ]
      refine ⟨fun h m hm ↦ h (m + 1) (by rw [hm, zpow_add_one₀ hq₀]; ring),
        fun h m hm ↦ h (m - 1) ?_⟩
      apply mul_left_cancel₀ hq₀
      rw [hm, ← zpow_one_add₀ hq₀]; congr 1; ring
    simp only [H, hiff]
    split_ifs with hcond
    · rw [exp_two_pi_I_add_tau hqτ,
        thetaInvPartialFrac_mul_left hq hq₀ (exp_ne_zero _) hcond,
        thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (exp_ne_zero _), ← thetaQ_def]
      field_simp [exp_ne_zero v]
    · rfl
  -- Holomorphy of `H` away from `q^ℤ` via locally uniform convergence
  have hH_diff_away : ∀ v₀, (∀ m : ℤ, cexp (2 * π * I * v₀) ≠ q ^ m) →
      DifferentiableAt ℂ H v₀ := by
    intro v₀ hv₀
    let w₀ := cexp (2 * π * I * v₀)
    have hw₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr (exp_ne_zero _)
    have hq_norm : ‖‖q‖‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
    have ht1 : Tendsto (fun n : ℕ ↦ (2 * ‖w₀‖) * ‖q‖ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm).const_mul (2 * ‖w₀‖)
    have ht2 : Tendsto (fun r : ℕ ↦ (2 * ‖w₀‖⁻¹) * ‖q‖ ^ (r + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 * ‖w₀‖⁻¹)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (ht1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (ht2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let U : Set ℂ :=
      {v : ℂ | ‖w₀‖ / 2 < ‖cexp (2 * π * I * v)‖} ∩
      {v : ℂ | ‖cexp (2 * π * I * v)‖ < 2 * ‖w₀‖} ∩
      (⋂ n ∈ Finset.range N₁, {v : ℂ | 1 - cexp (2 * π * I * v) * q ^ n ≠ 0}) ∩
      (⋂ r ∈ Finset.range N₂, {v : ℂ | 1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1) ≠ 0})
    have hc_exp : Continuous fun v : ℂ ↦ cexp (2 * π * I * v) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    have hU_open : IsOpen U :=
      (((isOpen_lt continuous_const hc_exp.norm).inter
        (isOpen_lt hc_exp.norm continuous_const)).inter
        (isOpen_biInter_finset fun n _ ↦
          isOpen_ne.preimage (continuous_const.sub (hc_exp.mul continuous_const)))).inter
        (isOpen_biInter_finset fun r _ ↦
          isOpen_ne.preimage (continuous_const.sub
            ((hc_exp.inv₀ fun _ ↦ exp_ne_zero _).mul continuous_const)))
    have hv₀U : v₀ ∈ U := by
      simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨⟨⟨half_lt_self hw₀, lt_two_mul_self hw₀⟩,
        fun n _ h ↦ hv₀ (-(n : ℤ)) ?_⟩, fun r _ h ↦ hv₀ ((r + 1 : ℕ) : ℤ) ?_⟩
      · rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h).symm
      · rw [zpow_natCast]; exact inv_inj.mp (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h).symm)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open v₀ hv₀U
    have hU_no_q : ∀ v ∈ U, ∀ m : ℤ, cexp (2 * π * I * v) ≠ q ^ m := by
      intro v hv m hm
      simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hv
      rcases m with n | n
      · cases n with
        | zero =>
          rcases eq_or_ne N₁ 0 with h0 | h0
          · have h1 := hN₁ 0 (by omega); simp only [pow_zero, mul_one] at h1
            have h2 := congrArg norm hm; simp at h2; linarith [hv.1.1.1]
          · exact hv.1.2 0 (Finset.mem_range.mpr (by omega)) (by simp [hm])
        | succ k =>
          by_cases hk : k < N₂
          · refine hv.2 k (Finset.mem_range.mpr hk) ?_
            rw [Int.ofNat_eq_natCast, zpow_natCast] at hm
            rw [hm, inv_mul_cancel₀ (pow_ne_zero _ hq₀), sub_self]
          · have hle := hN₂ k (Nat.not_lt.mp hk)
            have h1 : ‖(cexp (2 * π * I * v))⁻¹ * q ^ (k + 1)‖ = 1 := by
              rw [Int.ofNat_eq_natCast, zpow_natCast] at hm
              rw [hm, inv_mul_cancel₀ (pow_ne_zero _ hq₀), norm_one]
            rw [norm_mul, norm_inv, norm_pow] at h1
            have hexp_pos : 0 < ‖cexp (2 * π * I * v)‖ := norm_pos_iff.mpr (exp_ne_zero _)
            have h2 : ‖cexp (2 * π * I * v)‖⁻¹ < 2 * ‖w₀‖⁻¹ := by
              have hmul := mul_lt_mul_of_pos_right hv.1.1.1
                (mul_pos (inv_pos.mpr hw₀) (inv_pos.mpr hexp_pos))
              have hl : ‖w₀‖ / 2 * (‖w₀‖⁻¹ * ‖cexp (2 * π * I * v)‖⁻¹) =
                  ‖cexp (2 * π * I * v)‖⁻¹ / 2 := by
                calc ‖w₀‖ / 2 * (‖w₀‖⁻¹ * ‖cexp (2 * π * I * v)‖⁻¹)
                  _ = (‖w₀‖ * ‖w₀‖⁻¹) * (‖cexp (2 * π * I * v)‖⁻¹ / 2) := by ring
                  _ = ‖cexp (2 * π * I * v)‖⁻¹ / 2 := by rw [mul_inv_cancel₀ hw₀.ne', one_mul]
              have hr : ‖cexp (2 * π * I * v)‖ * (‖w₀‖⁻¹ * ‖cexp (2 * π * I * v)‖⁻¹) =
                  ‖w₀‖⁻¹ := by
                calc ‖cexp (2 * π * I * v)‖ * (‖w₀‖⁻¹ * ‖cexp (2 * π * I * v)‖⁻¹)
                  _ = (‖cexp (2 * π * I * v)‖ * ‖cexp (2 * π * I * v)‖⁻¹) * ‖w₀‖⁻¹ := by ring
                  _ = ‖w₀‖⁻¹ := by rw [mul_inv_cancel₀ hexp_pos.ne', one_mul]
              linarith
            nlinarith [pow_nonneg (norm_nonneg q) (k + 1)]
      · set k := n + 1
        by_cases hk : k < N₁
        · refine hv.1.2 k (Finset.mem_range.mpr hk) ?_
          rw [hm, zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hq₀), sub_self]
        · have hle := hN₁ k (Nat.not_lt.mp hk)
          have hnorm := congrArg norm hm
          rw [zpow_negSucc, norm_inv, norm_pow] at hnorm
          have : ‖cexp (2 * π * I * v)‖ * ‖q‖ ^ k = 1 := by
            rw [hnorm]; dsimp only [k]
            rw [inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hq₀))]
          nlinarith [hv.1.1.1, pow_nonneg (norm_nonneg q) k]
    have hK_comp : IsCompact (Metric.closedBall v₀ (δ / 2)) := isCompact_closedBall v₀ (δ / 2)
    have hK_sub : Metric.closedBall v₀ (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
    have hK_ne : (Metric.closedBall v₀ (δ / 2)).Nonempty :=
      Metric.nonempty_closedBall.mpr (by positivity)
    have hb1 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Metric.ball v₀ (δ / 2),
        ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - cexp (2 * π * I * v) * q ^ n)‖ ≤ C := by
      by_cases hn : n < N₁
      · obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
          (f := fun v ↦ (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - cexp (2 * π * I * v) * q ^ n))
          (ContinuousOn.div continuousOn_const (by fun_prop) fun v hv ↦ by
            have hvU := hK_sub hv
            simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hvU
            exact hvU.1.2 n (Finset.mem_range.mpr hn))
        exact ⟨max M 0, le_max_right _ _, fun v hv ↦
          (hM v (Metric.ball_subset_closedBall hv)).trans (le_max_left _ _)⟩
      · refine ⟨2 * ‖q‖ ^ n, by positivity, fun v hv ↦ ?_⟩
        have hvU := hK_sub (Metric.ball_subset_closedBall hv)
        simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hvU
        have hle_tri : n ≤ (n + 1).choose 2 := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
        have hden : 1 / 2 ≤ ‖1 - cexp (2 * π * I * v) * q ^ n‖ := by
          have h1 : ‖cexp (2 * π * I * v) * q ^ n‖ ≤ 1 / 2 := by
            rw [norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_right hvU.1.1.2.le (pow_nonneg (norm_nonneg q) _)).trans
              (hN₁ n (Nat.not_lt.mp hn))
          calc (1 / 2 : ℝ) ≤ 1 - ‖cexp (2 * π * I * v) * q ^ n‖ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖cexp (2 * π * I * v) * q ^ n‖ := by rw [norm_one]
            _ ≤ ‖(1 : ℂ) - cexp (2 * π * I * v) * q ^ n‖ :=
                norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * v) * q ^ n)
        simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        calc ‖q‖ ^ (n + 1).choose 2 / ‖1 - cexp (2 * π * I * v) * q ^ n‖
          _ ≤ ‖q‖ ^ n / (1 / 2) :=
              div_le_div₀ (pow_nonneg (norm_nonneg q) _)
                (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle_tri) (by norm_num) hden
          _ = 2 * ‖q‖ ^ n := by ring
    have hb2 (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Metric.ball v₀ (δ / 2),
        ‖(-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) *
          ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)) /
          (1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1))‖ ≤ C := by
      by_cases hr : r < N₂
      · obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
          (f := fun v ↦ (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) *
            ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)) /
            (1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)))
          (ContinuousOn.div
            (continuousOn_const.mul ((ContinuousOn.inv₀ (by fun_prop) fun _ _ ↦ exp_ne_zero _).mul
              continuousOn_const))
            (continuousOn_const.sub ((ContinuousOn.inv₀ (by fun_prop) fun _ _ ↦ exp_ne_zero _).mul
              continuousOn_const))
            fun v hv ↦ by
              have hvU := hK_sub hv
              simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hvU
              exact hvU.2 r (Finset.mem_range.mpr hr))
        exact ⟨max M 0, le_max_right _ _, fun v hv ↦
          (hM v (Metric.ball_subset_closedBall hv)).trans (le_max_left _ _)⟩
      · refine ⟨2 * ‖q‖ ^ r, by positivity, fun v hv ↦ ?_⟩
        have hvU := hK_sub (Metric.ball_subset_closedBall hv)
        simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hvU
        have hle_tri : r + (r + 1) ≤ (r + 1).choose 2 + (r + 1) := by
          have hc : r ≤ (r + 1).choose 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
          omega
        have hinv_le : ‖(cexp (2 * π * I * v))⁻¹‖ ≤ 2 * ‖w₀‖⁻¹ := by
          rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (exp_ne_zero _)) (by positivity)]
          have : ‖w₀‖ / 2 = (2 * ‖w₀‖⁻¹)⁻¹ := by field_simp [hw₀.ne']
          linarith [hvU.1.1.1]
        have hden : 1 / 2 ≤ ‖1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by
          have h1 : ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ ≤ 1 / 2 := by
            rw [norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_right hinv_le (pow_nonneg (norm_nonneg q) _)).trans
              (hN₂ r (Nat.not_lt.mp hr))
          calc (1 / 2 : ℝ) ≤ 1 - ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by rw [norm_one]
            _ ≤ ‖(1 : ℂ) - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ :=
                norm_sub_norm_le (1 : ℂ) ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1))
        simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hnum_eq : ‖q‖ ^ (r + 1).choose 2 * (‖(cexp (2 * π * I * v))⁻¹‖ * ‖q‖ ^ (r + 1)) =
            ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖ := by
          rw [pow_add]; ring
        rw [hnum_eq]
        have hq_le : ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖ ≤
            ‖q‖ ^ r := by
          have hq1 : ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) ≤ ‖q‖ ^ r * ‖q‖ ^ (r + 1) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle_tri
          calc ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖
            _ ≤ (‖q‖ ^ r * ‖q‖ ^ (r + 1)) * (2 * ‖w₀‖⁻¹) :=
                mul_le_mul hq1 hinv_le (norm_nonneg _) (by positivity)
            _ = ‖q‖ ^ r * ((2 * ‖w₀‖⁻¹) * ‖q‖ ^ (r + 1)) := by ring
            _ ≤ ‖q‖ ^ r * (1 / 2) :=
                mul_le_mul_of_nonneg_left (hN₂ r (Nat.not_lt.mp hr)) (pow_nonneg (norm_nonneg q) _)
            _ ≤ ‖q‖ ^ r * 1 :=
                mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (norm_nonneg q) _)
            _ = ‖q‖ ^ r := mul_one _
        calc ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖ /
              ‖1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖
          _ ≤ ‖q‖ ^ r / (1 / 2) :=
              div_le_div₀ (pow_nonneg (norm_nonneg q) _) hq_le (by norm_num) hden
          _ = 2 * ‖q‖ ^ r := by ring
    let C₁ : ℕ → ℝ := fun n ↦
      if hn : n < N₁ then
        Classical.choose (hb1 n)
      else 2 * ‖q‖ ^ n
    let C₂ : ℕ → ℝ := fun r ↦
      if hr : r < N₂ then
        Classical.choose (hb2 r)
      else 2 * ‖q‖ ^ r
    have hC₁_bound : ∀ n v, v ∈ Metric.ball v₀ (δ / 2) →
        ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - cexp (2 * π * I * v) * q ^ n)‖ ≤ C₁ n := by
      intro n v hv; dsimp only [C₁]; split_ifs with hn
      · exact (Classical.choose_spec (hb1 n)).2 v hv
      · have hvU := hK_sub (Metric.ball_subset_closedBall hv)
        simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hvU
        have hle_tri : n ≤ (n + 1).choose 2 := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
        have hden : 1 / 2 ≤ ‖1 - cexp (2 * π * I * v) * q ^ n‖ := by
          have h1 : ‖cexp (2 * π * I * v) * q ^ n‖ ≤ 1 / 2 := by
            rw [norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_right hvU.1.1.2.le (pow_nonneg (norm_nonneg q) _)).trans
              (hN₁ n (Nat.not_lt.mp hn))
          calc (1 / 2 : ℝ) ≤ 1 - ‖cexp (2 * π * I * v) * q ^ n‖ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖cexp (2 * π * I * v) * q ^ n‖ := by rw [norm_one]
            _ ≤ ‖(1 : ℂ) - cexp (2 * π * I * v) * q ^ n‖ :=
                norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * v) * q ^ n)
        simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        calc ‖q‖ ^ (n + 1).choose 2 / ‖1 - cexp (2 * π * I * v) * q ^ n‖
          _ ≤ ‖q‖ ^ n / (1 / 2) :=
              div_le_div₀ (pow_nonneg (norm_nonneg q) _)
                (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle_tri) (by norm_num) hden
          _ = 2 * ‖q‖ ^ n := by ring
    have hC₂_bound : ∀ r v, v ∈ Metric.ball v₀ (δ / 2) →
        ‖(-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) *
          ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)) /
          (1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1))‖ ≤ C₂ r := by
      intro r v hv; dsimp only [C₂]; split_ifs with hr
      · exact (Classical.choose_spec (hb2 r)).2 v hv
      · have hvU := hK_sub (Metric.ball_subset_closedBall hv)
        simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hvU
        have hle_tri : r + (r + 1) ≤ (r + 1).choose 2 + (r + 1) := by
          have hc : r ≤ (r + 1).choose 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
          omega
        have hinv_le : ‖(cexp (2 * π * I * v))⁻¹‖ ≤ 2 * ‖w₀‖⁻¹ := by
          rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (exp_ne_zero _)) (by positivity)]
          have : ‖w₀‖ / 2 = (2 * ‖w₀‖⁻¹)⁻¹ := by field_simp [hw₀.ne']
          linarith [hvU.1.1.1]
        have hden : 1 / 2 ≤ ‖1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by
          have h1 : ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ ≤ 1 / 2 := by
            rw [norm_mul, norm_pow]
            exact (mul_le_mul_of_nonneg_right hinv_le (pow_nonneg (norm_nonneg q) _)).trans
              (hN₂ r (Nat.not_lt.mp hr))
          calc (1 / 2 : ℝ) ≤ 1 - ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by rw [norm_one]
            _ ≤ ‖(1 : ℂ) - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ :=
                norm_sub_norm_le (1 : ℂ) ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1))
        simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hnum_eq : ‖q‖ ^ (r + 1).choose 2 * (‖(cexp (2 * π * I * v))⁻¹‖ * ‖q‖ ^ (r + 1)) =
            ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖ := by
          rw [pow_add]; ring
        rw [hnum_eq]
        have hq_le : ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖ ≤
            ‖q‖ ^ r := by
          have hq1 : ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) ≤ ‖q‖ ^ r * ‖q‖ ^ (r + 1) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle_tri
          calc ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖
            _ ≤ (‖q‖ ^ r * ‖q‖ ^ (r + 1)) * (2 * ‖w₀‖⁻¹) :=
                mul_le_mul hq1 hinv_le (norm_nonneg _) (by positivity)
            _ = ‖q‖ ^ r * ((2 * ‖w₀‖⁻¹) * ‖q‖ ^ (r + 1)) := by ring
            _ ≤ ‖q‖ ^ r * (1 / 2) :=
                mul_le_mul_of_nonneg_left (hN₂ r (Nat.not_lt.mp hr)) (pow_nonneg (norm_nonneg q) _)
            _ ≤ ‖q‖ ^ r * 1 :=
                mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (norm_nonneg q) _)
            _ = ‖q‖ ^ r := mul_one _
        calc ‖q‖ ^ ((r + 1).choose 2 + (r + 1)) * ‖(cexp (2 * π * I * v))⁻¹‖ /
              ‖1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖
          _ ≤ ‖q‖ ^ r / (1 / 2) :=
              div_le_div₀ (pow_nonneg (norm_nonneg q) _) hq_le (by norm_num) hden
          _ = 2 * ‖q‖ ^ r := by ring
    have hsumC₁ : Summable C₁ := by
      rw [← summable_nat_add_iff N₁]
      refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2 |>.comp_injective
        (add_left_injective N₁)).congr fun n ↦ ?_
      simp [C₁]
    have hsumC₂ : Summable C₂ := by
      rw [← summable_nat_add_iff N₂]
      refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2 |>.comp_injective
        (add_left_injective N₂)).congr fun r ↦ ?_
      simp [C₂]
    have hd1 : DifferentiableOn ℂ (fun v ↦ ∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - cexp (2 * π * I * v) * q ^ n))
        (Metric.ball v₀ (δ / 2)) :=
      Complex.differentiableOn_tsum_of_summable_norm hsumC₁
        (fun n v hv ↦ (DifferentiableAt.div (differentiableAt_const _)
          (by fun_prop) ((hU_no_q v (hK_sub (Metric.ball_subset_closedBall hv)) (-(n : ℤ)) |>
            fun hne h0 ↦ hne (by
              have h1 : cexp (2 * π * I * v) * q ^ n = 1 := (sub_eq_zero.mp h0).symm
              rw [zpow_neg, zpow_natCast]
              exact eq_inv_of_mul_eq_one_left h1)))).differentiableWithinAt)
        Metric.isOpen_ball hC₁_bound
    have hd2 : DifferentiableOn ℂ (fun v ↦ ∑' r : ℕ,
        (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) *
          ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)) /
          (1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)))
        (Metric.ball v₀ (δ / 2)) :=
      Complex.differentiableOn_tsum_of_summable_norm hsumC₂ (fun r v hv ↦ by
        have hinv_d : DifferentiableAt ℂ (fun w : ℂ ↦ (cexp (2 * π * I * w))⁻¹) v :=
          (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) v).inv
            (exp_ne_zero _)
        refine (DifferentiableAt.div (differentiableAt_const _ |>.mul (hinv_d.mul_const _))
          ((differentiableAt_const 1).sub (hinv_d.mul_const _)) fun h0 ↦
          hU_no_q v (hK_sub (Metric.ball_subset_closedBall hv)) ((r + 1 : ℕ) : ℤ)
            ?_).differentiableWithinAt
        have h1 : (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1) = 1 := (sub_eq_zero.mp h0).symm
        rw [zpow_natCast]; exact inv_inj.mp (eq_inv_of_mul_eq_one_left h1))
        Metric.isOpen_ball hC₂_bound
    have hS_diff : DifferentiableAt ℂ (fun v ↦ thetaInvPartialFrac q (cexp (2 * π * I * v))) v₀ :=
      ((hd1.add hd2).const_mul _).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ)))
    have hprod_diff : DifferentiableAt ℂ
        (fun v ↦ thetaQ q (cexp (2 * π * I * v)) *
          thetaInvPartialFrac q (cexp (2 * π * I * v))) v₀ :=
      ((TauCeti.differentiable_qTheta_exp hq v₀)).mul hS_diff
    refine hprod_diff.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ))] with v hv
    simp [H, hU_no_q v (hK_sub (Metric.ball_subset_closedBall hv))]
  -- Holomorphy of `H` at `0` via `TauCeti.differentiableAt_of_eventuallyEq_div`
  have hH_diff_zero : DifferentiableAt ℂ H 0 := by
    let r₀ : ℝ := (1 + ‖q‖) / 2
    have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [norm_nonneg q]
    let U₀ : Set ℂ :=
      {v : ℂ | ‖cexp (2 * π * I * v)‖ * ‖q‖ < r₀} ∩
      {v : ℂ | ‖(cexp (2 * π * I * v))⁻¹‖ * ‖q‖ < r₀} ∩
      {v : ℂ | ‖v‖ < 1 / 4}
    have hc1 : Continuous fun v : ℂ ↦ ‖cexp (2 * π * I * v)‖ * ‖q‖ :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul continuous_id)).norm).mul continuous_const
    have hc2 : Continuous fun v : ℂ ↦ ‖(cexp (2 * π * I * v))⁻¹‖ * ‖q‖ :=
      (((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).inv₀
        fun _ ↦ exp_ne_zero _).norm).mul continuous_const
    have hU₀_open : IsOpen U₀ :=
      ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)).inter
        (isOpen_lt continuous_norm continuous_const)
    have h0U₀ : (0 : ℂ) ∈ U₀ := by
      simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_zero, Complex.exp_zero,
        norm_one, one_mul, inv_one, norm_zero]
      exact ⟨⟨by dsimp only [r₀]; linarith, by dsimp only [r₀]; linarith⟩, by norm_num⟩
    obtain ⟨δ, hδ, hball₀⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0U₀
    have hU₀_sub : ∀ v ∈ U₀, v ≠ 0 → ∀ m : ℤ, cexp (2 * π * I * v) ≠ q ^ m := by
      intro v hv hv0 m hm
      simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      rcases m with n | n
      · cases n with
        | zero =>
          simp only [Int.ofNat_eq_natCast] at hm
          obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hm
          have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
          have hv_eq : v = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
          have hnorm := congrArg norm hv_eq
          rw [Complex.norm_intCast] at hnorm
          have hk0 : k = 0 := by
            by_contra hk_ne
            have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
            linarith [hv.2]
          exact hv0 (by simp [hv_eq, hk0])
        | succ k =>
          have hnorm := congrArg norm hm
          rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, pow_succ'] at hnorm
          have h1 : ‖(cexp (2 * π * I * v))⁻¹‖ * ‖q‖ = (‖q‖ ^ k)⁻¹ := by
            rw [norm_inv, hnorm, mul_inv, mul_comm ‖q‖⁻¹,
              inv_mul_cancel_right₀ (norm_ne_zero_iff.mpr hq₀)]
          have h2 : (1 : ℝ) ≤ (‖q‖ ^ k)⁻¹ :=
            (one_le_inv₀ (pow_pos (norm_pos_iff.mpr hq₀) k)).mpr
              (pow_le_one₀ (norm_nonneg q) hq.le)
          linarith [hv.1.2]
      · set k := n
        have hnorm := congrArg norm hm
        rw [zpow_negSucc, norm_inv, norm_pow, pow_succ'] at hnorm
        have h1 : ‖cexp (2 * π * I * v)‖ * ‖q‖ = (‖q‖ ^ k)⁻¹ := by
          rw [hnorm, mul_inv, mul_comm ‖q‖⁻¹,
            inv_mul_cancel_right₀ (norm_ne_zero_iff.mpr hq₀)]
        have h2 : (1 : ℝ) ≤ (‖q‖ ^ k)⁻¹ :=
          (one_le_inv₀ (pow_pos (norm_pos_iff.mpr hq₀) k)).mpr (pow_le_one₀ (norm_nonneg q) hq.le)
        linarith [hv.1.1]
    have hd1 : DifferentiableOn ℂ (fun v ↦ ∑' n : ℕ,
        (-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) / (1 - cexp (2 * π * I * v) * q ^ (n + 1)))
        (Metric.ball 0 δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_tri_coeff hq).mul_left ((1 - r₀)⁻¹))
        (fun n v hv ↦ (DifferentiableAt.div (differentiableAt_const _) (by fun_prop) fun h0 ↦
          ?_).differentiableWithinAt)
        Metric.isOpen_ball fun n v hv ↦ ?_
      · have hvU := hball₀ hv
        simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq] at hvU
        have h1 : ‖cexp (2 * π * I * v) * q ^ (n + 1)‖ = 1 := by
          rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, norm_pow, pow_succ'] at h1
        have h2 : ‖cexp (2 * π * I * v)‖ * ‖q‖ * ‖q‖ ^ n ≤ r₀ * 1 :=
          mul_le_mul hvU.1.1.le (pow_le_one₀ (norm_nonneg q) hq.le)
            (pow_nonneg (norm_nonneg q) n) hr₀_pos.le
        linarith
      · have hvU := hball₀ hv
        simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq] at hvU
        have hden : 1 - r₀ ≤ ‖1 - cexp (2 * π * I * v) * q ^ (n + 1)‖ := by
          have h1 : ‖cexp (2 * π * I * v) * q ^ (n + 1)‖ ≤ r₀ := by
            rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
            exact (mul_le_mul hvU.1.1.le (pow_le_one₀ (norm_nonneg q) hq.le)
              (pow_nonneg (norm_nonneg q) n) hr₀_pos.le).trans (mul_one r₀).le
          calc 1 - r₀ ≤ 1 - ‖cexp (2 * π * I * v) * q ^ (n + 1)‖ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖cexp (2 * π * I * v) * q ^ (n + 1)‖ := by rw [norm_one]
            _ ≤ ‖(1 : ℂ) - cexp (2 * π * I * v) * q ^ (n + 1)‖ :=
                norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * v) * q ^ (n + 1))
        have htri : ‖(-1 : ℂ) ^ (n + 1) * q ^ (n + 2).choose 2‖ ≤
            ‖(-1 : ℂ) ^ n * q ^ (n + 1).choose 2‖ := by
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
            (Nat.choose_le_choose 2 (Nat.le_succ (n + 1)))
        rw [norm_div, div_eq_mul_inv, mul_comm]
        exact mul_le_mul (inv_anti₀ (by linarith) hden) htri (norm_nonneg _) (by positivity)
    have hd2 : DifferentiableOn ℂ (fun v ↦ ∑' r : ℕ,
        (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) *
          ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)) /
          (1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)))
        (Metric.ball 0 δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_tri_coeff hq).mul_left (r₀ * (1 - r₀)⁻¹))
        (fun r v hv ↦ by
          have hvU := hball₀ hv
          simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq] at hvU
          have hinv_d : DifferentiableAt ℂ (fun w : ℂ ↦ (cexp (2 * π * I * w))⁻¹) v :=
            (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) v).inv
              (exp_ne_zero _)
          refine (DifferentiableAt.div (differentiableAt_const _ |>.mul (hinv_d.mul_const _))
            ((differentiableAt_const 1).sub (hinv_d.mul_const _)) fun h0 ↦
              ?_).differentiableWithinAt
          dsimp only [Pi.sub_apply] at h0
          have h1 : ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ = 1 := by
            rw [(sub_eq_zero.mp h0).symm, norm_one]
          rw [norm_mul, norm_pow, pow_succ'] at h1
          have h2 : ‖(cexp (2 * π * I * v))⁻¹‖ * ‖q‖ * ‖q‖ ^ r ≤ r₀ * 1 :=
            mul_le_mul hvU.1.2.le (pow_le_one₀ (norm_nonneg q) hq.le)
              (pow_nonneg (norm_nonneg q) r) hr₀_pos.le
          linarith)
        Metric.isOpen_ball fun r v hv ↦ ?_
      · have hvU := hball₀ hv
        simp only [U₀, Set.mem_inter_iff, Set.mem_ofPred_eq] at hvU
        have hnum : ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ ≤ r₀ := by
          rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
          exact (mul_le_mul hvU.1.2.le (pow_le_one₀ (norm_nonneg q) hq.le)
            (pow_nonneg (norm_nonneg q) r) hr₀_pos.le).trans (mul_one r₀).le
        have hden : 1 - r₀ ≤ ‖1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by
          calc 1 - r₀ ≤ 1 - ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ := by rw [norm_one]
            _ ≤ ‖(1 : ℂ) - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ :=
                norm_sub_norm_le (1 : ℂ) ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1))
        rw [norm_div, norm_mul, div_eq_mul_inv]
        calc ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ *
              ‖(cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖ *
              ‖1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)‖⁻¹
          _ ≤ ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ * r₀ * (1 - r₀)⁻¹ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hnum (norm_nonneg _))
                (inv_anti₀ (by linarith) hden) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = r₀ * (1 - r₀)⁻¹ * ‖(-1 : ℂ) ^ r * q ^ (r + 1).choose 2‖ := by ring
    let G : ℂ → ℂ := fun v ↦
      (TauCeti.qPochhammerInf q q ^ 2)⁻¹ *
        (1 + (1 - cexp (2 * π * I * v)) *
          ((∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 2).choose 2) /
              (1 - cexp (2 * π * I * v) * q ^ (n + 1))) +
            ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) *
              ((cexp (2 * π * I * v))⁻¹ * q ^ (r + 1)) /
              (1 - (cexp (2 * π * I * v))⁻¹ * q ^ (r + 1))))
    have hG_on : DifferentiableOn ℂ G (Metric.ball 0 δ) :=
      ((((differentiableOn_const 1).sub (by fun_prop)).mul (hd1.add hd2)).const_add 1).const_mul _
    have hG_diff : DifferentiableAt ℂ G 0 :=
      hG_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    have hG0 : G 0 = (TauCeti.qPochhammerInf q q ^ 2)⁻¹ := by simp [G]
    let A₀ : ℂ → ℂ := fun v ↦ thetaQ q (cexp (2 * π * I * v)) * G v
    let B₀ : ℂ → ℂ := fun v ↦ 1 - cexp (2 * π * I * v)
    have hA₀_on : DifferentiableOn ℂ A₀ (Metric.ball 0 δ) :=
      (TauCeti.differentiable_qTheta_exp hq).differentiableOn.mul hG_on
    have hB₀_on : DifferentiableOn ℂ B₀ (Metric.ball 0 δ) := by fun_prop
    have hdB₀ : HasDerivAt B₀ (-(2 * π * I)) 0 := by
      dsimp only [B₀]
      have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).cexp.const_sub 1
      simpa [Complex.exp_zero] using h1
    have hdA₀ : HasDerivAt A₀ (1 * -(2 * π * I)) 0 := by
      dsimp only [A₀]
      simp_rw [thetaQ_def]
      have h1 := (TauCeti.hasDerivAt_qTheta_exp_zero hq).mul hG_diff.hasDerivAt
      rw [show TauCeti.qTheta q (cexp (2 * π * I * 0)) = 0 by simp, zero_mul, add_zero, hG0] at h1
      have hne : TauCeti.qPochhammerInf q q ^ 2 ≠ 0 :=
        pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      have hqp : (∏' n : ℕ, (1 - q ^ (n + 1))) = TauCeti.qPochhammerInf q q := by
        calc (∏' n : ℕ, (1 - q ^ (n + 1)))
          _ = ∏' n : ℕ, (1 - q ^ (n + 1) * 1) := tprod_congr fun n ↦ by rw [mul_one]
          _ = (1 - q * 1) * ∏' n : ℕ, (1 - q ^ (n + 1) * (q * 1)) :=
                TauCeti.tprod_one_sub_pow_mul_eq hq 1
          _ = (1 - q) * ∏' n : ℕ, (1 - q ^ (n + 1) * q) := by simp
          _ = TauCeti.qPochhammerInf q q := (TauCeti.qPochhammerInf_def q q).symm
      convert h1 using 1
      rw [hqp, mul_assoc (-(2 * ↑π * I)), mul_inv_cancel₀ hne, mul_one, one_mul]
    refine TauCeti.differentiableAt_of_eventuallyEq_div
      (hA₀_on.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
      (hB₀_on.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
      (by simp [A₀]) (by simp [B₀])
      hdA₀ hdB₀ (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero]))
      (by
        dsimp only [H]; split_ifs with h0
        · exact absurd (by simp : cexp (2 * π * I * 0) = q ^ (0 : ℤ)) (h0 0)
        · rfl) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with v hv hv0
    have hno : ∀ m : ℤ, cexp (2 * π * I * v) ≠ q ^ m := hU₀_sub v (hball₀ hv) hv0
    have h1v : 1 - cexp (2 * π * I * v) ≠ 0 := sub_ne_zero.mpr (ne_comm.mp (by simpa using hno 0))
    have hpos_v : Summable fun n : ℕ ↦
        (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / (1 - cexp (2 * π * I * v) * q ^ n) :=
      summable_div_one_sub_of_tendsto_zero (summable_tri_coeff hq)
        (mul_zero (cexp (2 * π * I * v)) ▸
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul (cexp (2 * π * I * v)))
        fun n h ↦ hno (-(n : ℤ)) (by
          rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h).symm)
    dsimp only [H, A₀, B₀, G, thetaInvPartialFrac]
    split_ifs
    rw [hpos_v.tsum_eq_zero_add]
    simp only [pow_zero, Nat.choose_eq_zero_of_lt (by omega : 1 < 2), one_mul]
    field_simp [h1v]; ring
  have hH_diff : Differentiable ℂ H := by
    intro v₀
    by_cases hv₀ : ∀ m : ℤ, cexp (2 * π * I * v₀) ≠ q ^ m
    · exact hH_diff_away v₀ hv₀
    · push Not at hv₀
      obtain ⟨m, hm⟩ := hv₀
      have hdiv : cexp (2 * π * I * (v₀ - (m : ℂ) * τ)) = 1 := by
        rw [show 2 * π * I * (v₀ - (m : ℂ) * τ) =
          2 * π * I * v₀ - (m : ℂ) * (2 * π * I * τ) by ring,
          Complex.exp_sub, Complex.exp_int_mul, hqτ, hm, div_self (zpow_ne_zero m hq₀)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
      have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hv₀_eq : v₀ = (m : ℂ) * τ + (k : ℂ) := by
        have h1 : v₀ - (m : ℂ) * τ = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
        linear_combination h1
      have hshift_eq : H = fun v ↦ H (v - (m : ℂ) * τ - (k : ℂ)) := by
        ext v
        have hp1 : Function.Periodic H 1 := hH1
        have hpτ : Function.Periodic H τ := hHτ
        calc H v = H ((v - (m : ℂ) * τ - (k : ℂ)) + (m : ℂ) * τ + (k : ℂ)) := by ring_nf
          _ = H ((v - (m : ℂ) * τ - (k : ℂ)) + (m : ℂ) * τ) := by
              simpa using hp1.int_mul k _
          _ = H (v - (m : ℂ) * τ - (k : ℂ)) := by
              simpa [mul_comm] using hpτ.int_mul m _
      rw [hshift_eq]
      have h0 : DifferentiableAt ℂ H (v₀ - (m : ℂ) * τ - (k : ℂ)) := by
        have hsub : v₀ - (m : ℂ) * τ - (k : ℂ) = 0 := by linear_combination hv₀_eq
        rwa [hsub]
      exact DifferentiableAt.comp (f := fun v : ℂ ↦ v - (m : ℂ) * τ - (k : ℂ)) v₀ h0 (by fun_prop)
  have heq := elliptic_liouville hτ hH_diff hHτ hH1 u 0
  have hH0 : H 0 = 1 := by
    dsimp only [H]; split_ifs with h0
    · exact absurd (by simp : cexp (2 * π * I * 0) = q ^ (0 : ℤ)) (h0 0)
    · rfl
  have hHu : H u = thetaQ q z * thetaInvPartialFrac q z := by simp [H, hu, hzq]
  rw [hHu, hH0] at heq
  exact heq

/-- **Lemma 2.12**: Laurent series expansion
`1 / θ(z; q) = ∑_{m ∈ ℤ} thetaInvCoeff q m * z^m` on the annulus `‖q‖ < ‖z‖ < 1` (eq. 2.36). -/
theorem hasSum_thetaQ_inv {q z : ℂ} (hq : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℤ ↦ thetaInvCoeff q m * z ^ m) (thetaQ q z)⁻¹ := by
  have hq1 : ‖q‖ < 1 := hq.trans hz
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg q) hq).ne'
  rcases eq_or_ne q 0 with rfl | hq₀
  · have hpos : HasSum (fun k : ℕ ↦ thetaInvCoeff 0 (k : ℤ) * z ^ (k : ℤ)) (1 - z)⁻¹ := by
      have hterm (k : ℕ) : thetaInvCoeff 0 (k : ℤ) * z ^ (k : ℤ) = z ^ k := by
        simp only [thetaInvCoeff, TauCeti.qPochhammerInf_zero_right, sub_zero, one_pow, inv_one,
          Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, one_mul, zpow_natCast]
        have hts : (∑' n : ℕ, (-1 : ℂ) ^ n * (0 : ℂ) ^ ((n + 1).choose 2 + k * n)) = 1 := by
          rw [tsum_eq_single 0]
          · simp
          · intro n hn
            have hc : 1 ≤ (n + 1).choose 2 + k * n := by
              rcases n with _ | m
              · exact absurd rfl hn
              · have hpos : 1 ≤ (m + 1 + 1).choose 2 :=
                  Nat.one_le_iff_ne_zero.mpr (by simp [Nat.choose_succ_succ])
                omega
            simp [zero_pow (by omega : (n + 1).choose 2 + k * n ≠ 0)]
        rw [hts, one_mul]
      simp_rw [hterm]
      exact hasSum_geometric_of_norm_lt_one hz
    have hneg : HasSum (fun k : ℕ ↦ thetaInvCoeff 0 (Int.negSucc k) * z ^ (Int.negSucc k)) 0 := by
      have hterm (k : ℕ) : thetaInvCoeff 0 (Int.negSucc k) * z ^ (Int.negSucc k) = 0 := by
        have hnot : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
        simp only [thetaInvCoeff, hnot, ↓reduceIte, Int.neg_negSucc, Int.toNat_natCast]
        have hts :
            (∑' n : ℕ, (-1 : ℂ) ^ n * (0 : ℂ) ^ ((n + 1).choose 2 + (k + 1) * (n + 1))) = 0 := by
          have hp (n : ℕ) : (n + 1).choose 2 + (k + 1) * (n + 1) ≠ 0 :=
            Nat.ne_of_gt (Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n)))
          simp_rw [zero_pow (hp _), mul_zero]
          exact _root_.tsum_zero
        rw [hts, mul_zero, zero_mul]
      simp_rw [hterm]; exact hasSum_zero
    rw [thetaQ_zero_left, ← add_zero (1 - z)⁻¹]
    exact hpos.of_nat_of_neg_add_one hneg
  · have hzq : ∀ m : ℤ, z ≠ q ^ m := by
      intro m hm
      have hnorm := congrArg norm hm
      rw [norm_zpow] at hnorm
      rcases lt_trichotomy m 0 with hm0 | rfl | hm0
      · obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hm0
        have : 1 < ‖q‖ ^ Int.negSucc k := by
          rw [zpow_negSucc]
          exact (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hq₀) _)).mpr
            (pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k))
        linarith
      · simp [hnorm] at hz
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
        have : ‖q‖ ^ (k : ℤ) ≤ ‖q‖ := by
          rw [zpow_natCast]
          exact pow_le_of_le_one (norm_nonneg q) hq1.le (by omega)
        linarith
    rw [← thetaInvPartialFrac_eq_inv hq1 hq₀ hz₀ hzq]
    exact hasSum_thetaInvPartialFrac hq hz


/-- Factorization `∏_{i < j} (z_j - z_i) = ∏_{i < j} z_j (1 - z_i / z_j)` for `z_j ≠ 0`. -/
lemma prod_Ioi_sub_symm_eq {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i : Fin n, z i ≠ 0) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, z j * (1 - z i / z j) := by
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (hz j)]

/-- Residue-class decomposition of `∏_{m < M N} f(m)` modulo `M`. -/
lemma prod_range_mul_fin {M : ℕ} (f : ℕ → ℂ) (N : ℕ) :
    (∏ m ∈ Finset.range (M * N), f m) = ∏ j : Fin M, ∏ k ∈ Finset.range N, f (M * k + j.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, ← Fin.prod_univ_eq_prod_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Finset.prod_range_succ]

/-- Limit of a finite product of sequences in `ℂ`. -/
lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (l : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Base-power splitting `∏_{j < M} (u q^j; q^M)_∞ = (u; q)_∞` for `‖q‖ < 1` and `1 ≤ M`. -/
lemma tprod_qPochhammerInf_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) (u : ℂ) :
    (∏ j : Fin M, TauCeti.qPochhammerInf (u * q ^ j.1) (q ^ M)) = TauCeti.qPochhammerInf u q := by
  have hM₀ : M ≠ 0 := by omega
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hM₀
  have hf := TauCeti.multipliable_one_sub_pow_mul hq u
  have hm := fun j : Fin M ↦ TauCeti.multipliable_one_sub_pow_mul hqM (u * q ^ j.1)
  have ht1 : Tendsto (fun N : ℕ ↦ (1 - u) * ∏ m ∈ Finset.range (M * (N + 1) - 1),
      (1 - q ^ (m + 1) * u)) atTop (𝓝 ((1 - u) * ∏' m : ℕ, (1 - q ^ (m + 1) * u))) :=
    (hf.hasProd.tendsto_prod_nat.comp (Filter.tendsto_atTop_mono (fun N ↦ by
      rw [id_eq]; have : 1 * (N + 1) ≤ M * (N + 1) := Nat.mul_le_mul_right _ hM; omega)
      tendsto_id)).const_mul (1 - u)
  have ht2 : Tendsto (fun N : ℕ ↦
      ∏ j : Fin M, (1 - u * q ^ j.1) *
        ∏ k ∈ Finset.range N, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1)))
      atTop (𝓝 (∏ j : Fin M,
        (1 - u * q ^ j.1) * ∏' k : ℕ, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1)))) :=
    tendsto_finset_prod' _ _ _ fun j _ ↦ (hm j).hasProd.tendsto_prod_nat.const_mul _
  have hfin (N : ℕ) :
      (1 - u) * ∏ m ∈ Finset.range (M * (N + 1) - 1), (1 - q ^ (m + 1) * u) =
        ∏ j : Fin M, (1 - u * q ^ j.1) *
          ∏ k ∈ Finset.range N, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1)) := by
    have hpos : 1 ≤ M * (N + 1) := Nat.mul_pos (by omega) (Nat.succ_pos N)
    have hl : (1 - u) * ∏ m ∈ Finset.range (M * (N + 1) - 1), (1 - q ^ (m + 1) * u) =
        ∏ m ∈ Finset.range (M * (N + 1)), (1 - u * q ^ m) := by
      rw [show M * (N + 1) = (M * (N + 1) - 1) + 1 by omega, Finset.prod_range_succ']
      simp only [pow_zero, mul_one, mul_comm (1 - u)]
      congr 1; exact Finset.prod_congr rfl fun m _ ↦ by ring
    have hr : (∏ j : Fin M, (1 - u * q ^ j.1) *
          ∏ k ∈ Finset.range N, (1 - (q ^ M) ^ (k + 1) * (u * q ^ j.1))) =
        ∏ j : Fin M, ∏ k ∈ Finset.range (N + 1), (1 - u * q ^ (M * k + j.1)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_range_succ', mul_comm (1 - u * q ^ j.1)]
      simp only [Nat.mul_zero, zero_add]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [← pow_mul, mul_left_comm, ← pow_add]
    rw [hl, hr, ← prod_range_mul_fin (fun m ↦ 1 - u * q ^ m)]
  simp_rw [hfin] at ht1
  simp only [TauCeti.qPochhammerInf_def]
  exact tendsto_nhds_unique ht2 ht1

/-- Base-power product identity `∏_{j < M} θ(w q^j; q^M) = θ(w; q)` for `‖q‖ < 1` and `1 ≤ M`. -/
lemma prod_thetaQ_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) (w : ℂ) :
    (∏ j : Fin M, thetaQ (q ^ M) (w * q ^ j.1)) = thetaQ q w := by
  have hM₀ : M ≠ 0 := by omega
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hM₀
  simp only [thetaQ_def, TauCeti.qTheta_eq_qPochhammerInf_mul hqM,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq, Finset.prod_mul_distrib]
  rw [tprod_qPochhammerInf_mul_pow hq hM w]
  congr 1
  rw [← Equiv.prod_comp (Fin.revPerm (n := M))
      (fun j : Fin M ↦ TauCeti.qPochhammerInf (q ^ M * (w * q ^ j.1)⁻¹) (q ^ M)),
    ← tprod_qPochhammerInf_mul_pow hq hM (q * w⁻¹)]
  refine Finset.prod_congr rfl fun j _ ↦ congrArg (TauCeti.qPochhammerInf · (q ^ M)) ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp [zero_pow hM₀]
  · have hj : j.1 < M := j.2
    rw [mul_inv]; field_simp [hq₀]; congr 1; rw [← pow_succ, ← pow_add]; congr 1; omega

/-- Cyclotomic product `(∏_{1 ≤ r < M} (1 - y e^{2π i r / M})) (1 - y) = 1 - y^M`. -/
lemma prod_Ico_one_sub_root_of_unity {M : ℕ} (hM : 1 ≤ M) (y : ℂ) :
    (∏ r ∈ Finset.Ico 1 M, (1 - y * cexp (2 * π * I * r / M))) * (1 - y) = 1 - y ^ M := by
  have hM₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := cexp (2 * π * I / M)
  have hζ_pow (r : ℕ) : ζ ^ r = cexp (2 * π * I * r / M) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζM : ζ ^ M = 1 := by
    rw [hζ_pow, show (2 : ℂ) * π * I * M / M = 2 * π * I by field_simp [hM₀],
      Complex.exp_two_pi_mul_I]
  have hinj : Function.Injective fun r : Fin M ↦ ζ ^ r.1 := by
    intro a b hab
    dsimp only at hab
    rw [hζ_pow, hζ_pow, Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨k, hk⟩ := hab
    have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hint : (a.1 : ℤ) - b.1 = k * M := by
      have h1 : ((a.1 : ℂ) - b.1) / M = k := by apply mul_left_cancel₀ h2piI; linear_combination hk
      have h2 := congrArg (· * (M : ℂ)) h1
      rw [div_mul_cancel₀ _ hM₀] at h2; exact_mod_cast h2
    have ha : a.1 < M := a.2; have hb : b.1 < M := b.2; ext
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : k * (M : ℤ) ≤ (-1) * (M : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega
    · have : 1 * (M : ℤ) ≤ k * (M : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have hpoly : (∏ r : Fin M, (Polynomial.X - Polynomial.C (ζ ^ r.1))) = Polynomial.X ^ M - 1 := by
    rw [← map_one Polynomial.C]
    have hdvd : (∏ r : Fin M, (Polynomial.X - Polynomial.C (ζ ^ r.1))) ∣
        Polynomial.X ^ M - Polynomial.C 1 := by
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ (Polynomial.pairwise_coprime_X_sub_C (K := ℂ) hinj) hab) fun r _ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, ← pow_mul, mul_comm r.1 M, pow_mul, hζM, one_pow,
        sub_self]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Polynomial.monic_X_pow_sub_C (R := ℂ) 1 (by omega : M ≠ 0)) hdvd ?_).symm
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
      Polynomial.natDegree_X_pow_sub_C]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, le_refl]
  have hprod_fin : (∏ r : Fin M, (1 - y * ζ ^ r.1)) = 1 - y ^ M := by
    by_cases hy : y = 0
    · subst hy; simp [zero_pow (by omega : M ≠ 0)]
    · have hev := congrArg (fun p : ℂ[X] ↦ y ^ M * p.eval y⁻¹) hpoly
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at hev
      have hl : y ^ M * ∏ r : Fin M, (y⁻¹ - ζ ^ r.1) = ∏ r : Fin M, (1 - y * ζ ^ r.1) := by
        rw [show y ^ M = ∏ _r : Fin M, y by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ ↦ by field_simp [hy]
      rw [hl] at hev
      rw [hev, inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero M hy)]
  rcases M with _ | m
  · omega
  · rw [← hprod_fin, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, mul_comm (1 - y)]
    congr 1
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
      Fin.prod_univ_eq_prod_range (fun k ↦ 1 - y * ζ ^ (k + 1))]
    exact Finset.prod_congr rfl fun k _ ↦ by simp only [← hζ_pow]; congr 2; ring

/-- Multipliability of a pointwise finite product of multipliable complex sequences. -/
lemma multipliable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Multipliable (f i)) : Multipliable fun k : ℕ ↦ ∏ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multipliable_one]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Commutation of a finite product and a multipliable infinite product over `ℕ`. -/
lemma tprod_finset_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Multipliable (f i)) :
    (∏ i ∈ s, ∏' k : ℕ, f i k) = ∏' k : ℕ, ∏ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ← (hf a (Finset.mem_insert_self a s)).tprod_mul
        (multipliable_finset_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Root-of-unity product `∏_{1 ≤ r < M} (q e^{2π i r / M}; q)_∞ = (q^M; q^M)_∞ / (q; q)_∞`. -/
lemma prod_qPochhammerInf_roots_of_unity {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) :
    (∏ r ∈ Finset.Ico 1 M, TauCeti.qPochhammerInf (q * cexp (2 * π * I * r / M)) q) =
      TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q := by
  have hM₀ : M ≠ 0 := by omega
  apply eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  simp only [TauCeti.qPochhammerInf_def, Finset.prod_mul_distrib]
  have hm := fun r (_ : r ∈ Finset.Ico 1 M) ↦
    TauCeti.multipliable_one_sub_pow_mul hq (q * cexp (2 * π * I * r / M))
  have hm0 := TauCeti.multipliable_one_sub_pow_mul hq q
  rw [tprod_finset_prod_eq _ _ hm,
    show ((∏ r ∈ Finset.Ico 1 M, (1 - q * cexp (2 * π * I * r / M))) *
        ∏' k : ℕ, ∏ r ∈ Finset.Ico 1 M, (1 - q ^ (k + 1) * (q * cexp (2 * π * I * r / M)))) *
      ((1 - q) * ∏' n : ℕ, (1 - q ^ (n + 1) * q)) =
      ((∏ r ∈ Finset.Ico 1 M, (1 - q * cexp (2 * π * I * r / M))) * (1 - q)) *
        ((∏' k : ℕ, ∏ r ∈ Finset.Ico 1 M, (1 - q ^ (k + 1) * (q * cexp (2 * π * I * r / M)))) *
          ∏' n : ℕ, (1 - q ^ (n + 1) * q)) by ring,
    ← (multipliable_finset_prod _ _ hm).tprod_mul hm0]
  congr 1
  · convert prod_Ico_one_sub_root_of_unity hM q using 2 with r
  · refine tprod_congr fun k ↦ ?_
    convert prod_Ico_one_sub_root_of_unity hM (q ^ (k + 2)) using 2
    · exact Finset.prod_congr rfl fun r _ ↦ by ring
    · ring
    · rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring


/-- Pairwise root-of-unity `q`-Pochhammer product `((q^n; q^n)_∞ / (q; q)_∞)^n`. -/
lemma prod_Ioi_qPochhammer_rootOfUnity {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) :
    let ζ : ℂ := cexp (2 * π * I / n)
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q *
        TauCeti.qPochhammerInf (q * (ζ ^ j.1 / ζ ^ i.1)) q) =
      (TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n := by
  intro ζ
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow (r : ℕ) : ζ ^ r = cexp (2 * π * I * r / n) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζn : ζ ^ n = 1 := by
    rw [hζ_pow, show (2 : ℂ) * π * I * n / n = 2 * π * I by field_simp [hn₀],
      Complex.exp_two_pi_mul_I]
  have hpair : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q *
        TauCeti.qPochhammerInf (q * (ζ ^ j.1 / ζ ^ i.1)) q) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q := by
    have hsplit (i : Fin n) : (∏ j ∈ Finset.univ.erase i,
          TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q) =
        (∏ j ∈ Finset.Iio i, TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q) *
          (∏ j ∈ Finset.Ioi i, TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q) := by
      have hu : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi]
        exact ne_iff_lt_or_gt
      rw [hu, Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
        lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi,
        Finset.mem_Iio, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; cases h; rfl
    · intro q' hq'; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq'
      exact ⟨⟨q'.2, q'.1⟩, by simp [hq'], rfl⟩
    · intro _ _; rfl
  rw [hpair]
  have hinner (i : Fin n) : (∏ j ∈ Finset.univ.erase i,
      TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q) =
      TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q := by
    rw [← prod_qPochhammerInf_roots_of_unity hq hn]
    refine Finset.prod_bij (fun j _ ↦ (i.1 + n - j.1) % n) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      have hij : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      have hi : i.1 < n := i.2; have hj' : j.1 < n := j.2
      rw [Finset.mem_Ico]
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0; push Not at h0
      have hdvd : n ∣ (i.1 + n - j.1) := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨k, hk⟩ := hdvd
      have hk_lt : k < 2 := by
        by_contra hk2
        have hge : 2 ≤ k := by omega
        have hmul : 2 * n ≤ n * k := by
          calc 2 * n = n * 2 := by ring
            _ ≤ n * k := Nat.mul_le_mul_left n hge
        omega
      rcases k with _ | _ | k <;> omega
    · intro j₁ hj₁ j₂ hj₂ hmod
      have hi : i.1 < n := i.2; have h1 : j₁.1 < n := j₁.2; have h2 : j₂.1 < n := j₂.2
      ext
      by_cases hle1 : j₁.1 ≤ i.1 <;> by_cases hle2 : j₂.1 ≤ i.1
      · have hm1 : (i.1 + n - j₁.1) % n = i.1 - j₁.1 := by
          rw [show i.1 + n - j₁.1 = (i.1 - j₁.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hm2 : (i.1 + n - j₂.1) % n = i.1 - j₂.1 := by
          rw [show i.1 + n - j₂.1 = (i.1 - j₂.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hmod; omega
      · have hm1 : (i.1 + n - j₁.1) % n = i.1 - j₁.1 := by
          rw [show i.1 + n - j₁.1 = (i.1 - j₁.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hm2 : (i.1 + n - j₂.1) % n = i.1 + n - j₂.1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2] at hmod; omega
      · have hm1 : (i.1 + n - j₁.1) % n = i.1 + n - j₁.1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (i.1 + n - j₂.1) % n = i.1 - j₂.1 := by
          rw [show i.1 + n - j₂.1 = (i.1 - j₂.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hmod; omega
      · have hm1 : (i.1 + n - j₁.1) % n = i.1 + n - j₁.1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (i.1 + n - j₂.1) % n = i.1 + n - j₂.1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2] at hmod; omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hi : i.1 < n := i.2
      by_cases hri : r ≤ i.1
      · refine ⟨⟨i.1 - r, by omega⟩, Finset.mem_erase.mpr
          ⟨Fin.ext_iff.not.mpr (by dsimp only; omega), Finset.mem_univ _⟩, ?_⟩
        dsimp only
        rw [show i.1 + n - (i.1 - r) = r + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hr.2]
      · refine ⟨⟨i.1 + n - r, by omega⟩, Finset.mem_erase.mpr
          ⟨Fin.ext_iff.not.mpr (by dsimp only; omega), Finset.mem_univ _⟩, ?_⟩
        dsimp only
        rw [show i.1 + n - (i.1 + n - r) = r by omega, Nat.mod_eq_of_lt hr.2]
    · intro j _
      congr 2
      have hζ_ne : ζ ≠ 0 := exp_ne_zero _
      have hj : j.1 < n := j.2
      have hdiv_eq : ζ ^ i.1 / ζ ^ j.1 = ζ ^ ((i.1 + n - j.1) % n) := by
        have hmod_eq : i.1 + n - j.1 = n * ((i.1 + n - j.1) / n) + (i.1 + n - j.1) % n :=
          (Nat.div_add_mod _ _).symm
        have hpow_n : ζ ^ (i.1 + n - j.1) = ζ ^ ((i.1 + n - j.1) % n) := by
          conv_lhs => rw [hmod_eq, pow_add, pow_mul, hζn, one_pow, one_mul]
        rw [← hpow_n, div_eq_iff (pow_ne_zero _ hζ_ne), ← pow_add,
          show (i.1 + n - j.1) + j.1 = i.1 + n by omega, pow_add, hζn, mul_one]
      rw [hdiv_eq, hζ_pow]
  simp [hinner, div_pow]


end Papers.arxiv_2603_12438

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22267.LevelTenTheta
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lambert-Eisenstein Bridges, Mod-10 Foldings, and Level-10 Section 5 Helpers

This module proves the Lambert-Eisenstein series bridges, bilateral mod-10 foldings, theta-shift
and `fSub` identities, `omega1`/`omega2` nonvanishing, and real-argument `phi` bounds used in
Section 5 of *On a new modular equation of degree five and Eisenstein series identities of
associated levels* (`arXiv:2604.22267`). Note `ramanujanF_one_left` is exported from
`ThetaAddition` via `LevelTenTheta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_22267

open TauCeti

/-! ### Private helpers -/

private lemma norm_pow_lt_one_l {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma one_sub_pow_ne_zero {w : ℂ} (hw : ‖w‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    1 - w ^ k ≠ 0 := fun h ↦ by
  have h1 := norm_pow_lt_one_l hw hk
  rw [← sub_eq_zero.mp h, norm_one] at h1; exact lt_irrefl 1 h1

private lemma abs_zpow_ne_one_l {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    ‖q ^ k‖ ≠ 1 := by
  have hpos := norm_pos_iff.mpr hq0
  have hlt : ‖q‖ ^ k.natAbs < 1 := pow_lt_one₀ hpos.le hq (Int.natAbs_ne_zero.mpr hk)
  rw [norm_zpow]
  rcases Int.natAbs_eq k with h | h <;> rw [h]
  · rw [zpow_natCast]; exact hlt.ne
  · rw [zpow_neg, zpow_natCast]; exact ((one_lt_inv₀ (pow_pos hpos _)).mpr hlt).ne'

private lemma zpow_ne_one_l {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    q ^ k ≠ 1 := fun h ↦ abs_zpow_ne_one_l hq0 hq hk (by rw [h, norm_one])

private lemma neg_zpow_ne_one_l {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    -(q ^ k) ≠ 1 := fun h ↦ abs_zpow_ne_one_l hq0 hq hk (by rw [← norm_neg, h, norm_one])

private lemma summable_succ_mul_norm_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖q‖ ^ (m + 1) :=
  (summable_nat_add_iff 1).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖q‖) (by simpa using hq)).summable

private lemma summable_double_lambert_norm_bound {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℕ) : ℝ) * ‖q‖ ^ (p.1 + 1) * (‖q‖ ^ (p.1 + 1)) ^ p.2 := by
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]; dsimp only
  refine ⟨fun m ↦ (summable_geometric_of_lt_one (by positivity)
    (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))).mul_left
      (((m + 1 : ℕ) : ℝ) * ‖q‖ ^ (m + 1)), ?_⟩
  refine ((summable_succ_mul_norm_pow hq).div_const (1 - ‖q‖)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun m ↦ ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
    (pow_lt_one₀ (norm_nonneg q) hq (by omega : m + 1 ≠ 0)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hq)
    (sub_le_sub_left (pow_le_of_le_one (norm_nonneg q) hq.le (by omega : m + 1 ≠ 0)) 1))
    (by positivity)

private lemma summable_mul_pow_div_one_sub_sq (a : ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    Summable fun n : ℕ ↦ a * r ^ n / (1 - a * r ^ n) ^ 2 := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖a * r ^ n‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr)).norm
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖a * r ^ n‖ ≤ 1 / 2 :=
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left (4 * ‖a‖)) ?_
  filter_upwards [hev] with n hn
  have hden : 1 / 2 ≤ ‖(1 : ℂ) - a * r ^ n‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (a * r ^ n); rw [norm_one] at htri; linarith
  have hinv : ‖(1 : ℂ) - a * r ^ n‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden; norm_num at h; exact h
  have hinv2 : (‖(1 : ℂ) - a * r ^ n‖ ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2).trans_eq (by norm_num)
  rw [norm_div, norm_pow, norm_mul, norm_pow, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right hinv2 (by positivity)).trans_eq (by ring)

private lemma tsum_comm_of_summable {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    (∑' n : ℕ, ∑' m : ℕ, F (m, n)) = ∑' m : ℕ, ∑' n : ℕ, F (m, n) := by
  have h1 := hF.tsum_prod' hF.prod_factor
  have h2 := hF.prod_symm.tsum_prod' hF.prod_symm.prod_factor
  dsimp only [Function.comp_apply, Prod.swap] at h2
  rw [← h2, ← h1]; exact (Equiv.prodComm ℕ ℕ).tsum_eq F

/-! ### Part A: Lambert–Eisenstein Series Bridges -/

/-- Level composition for `eisensteinL_n`: `L_k(q ^ m) = L_{m * k}(q)`. -/
theorem eisensteinL_n_pow (m k : ℕ) (q : ℂ) :
    eisensteinL_n k (q ^ m) = eisensteinL_n (m * k) q := by
  rw [eisensteinL_n_def, eisensteinL_n_def, pow_mul]

/-- Level-1 specialization of `eisensteinL_n`: `L_1(q) = L(q)`. -/
theorem eisensteinL_n_one (q : ℂ) : eisensteinL_n 1 q = eisensteinL q := by
  rw [eisensteinL_n_def, pow_one]

/-- Absolute summability of the defining series of `eisensteinL q` for `‖q‖ < 1`. -/
theorem summable_norm_eisensteinL_term {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))‖ := by
  refine ((summable_succ_mul_norm_pow hq).mul_left (1 - ‖q‖)⁻¹).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hq) ?_) (by positivity)
  have hpow := pow_le_of_le_one (norm_nonneg q) hq.le (by omega : m + 1 ≠ 0)
  have htri := norm_sub_norm_le (1 : ℂ) (q ^ (m + 1)); rw [norm_one, norm_pow] at htri; linarith

/-- Summability of the defining series of `eisensteinL q` for `‖q‖ < 1`. -/
theorem summable_eisensteinL_term {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1)) :=
  (summable_norm_eisensteinL_term hq).of_norm

/-- Geometric derivative identity `w / (1 - w)^2 = ∑' m : ℕ, (m + 1) * w^(m + 1)` (`‖w‖ < 1`). -/
theorem tsum_pow_div_one_sub_sq {w : ℂ} (hw : ‖w‖ < 1) :
    w / (1 - w) ^ 2 = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * w ^ (m + 1) := by
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (n : ℂ) * w ^ n)).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one hw)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hshift
  exact hshift.tsum_eq.symm

/-- Alternating geometric derivative identity
`w / (1 + w)^2 = ∑' m : ℕ, (-1)^m * (m + 1) * w^(m + 1)` for `‖w‖ < 1`. -/
theorem tsum_pow_div_one_add_sq {w : ℂ} (hw : ‖w‖ < 1) :
    w / (1 + w) ^ 2 = ∑' m : ℕ, (-1 : ℂ) ^ m * ((m + 1 : ℕ) : ℂ) * w ^ (m + 1) := by
  have h := tsum_pow_div_one_sub_sq (w := -w) (by simpa [norm_neg] using hw)
  have hterm : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * (-w) ^ (m + 1)) =
      fun m : ℕ ↦ -((-1 : ℂ) ^ m * ((m + 1 : ℕ) : ℂ) * w ^ (m + 1)) :=
    funext fun m ↦ by rw [neg_pow, pow_succ']; ring
  rw [sub_neg_eq_add, neg_div, hterm, tsum_neg] at h; exact neg_inj.mp h

/-- Summability of `∑' n : ℕ, q^(2n+1) / (1 - q^(2n+1))^2` for `‖q‖ < 1`. -/
theorem summable_odd_pow_div_one_sub_sq {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2 :=
  (summable_mul_pow_div_one_sub_sq q (norm_pow_lt_one_l hq two_ne_zero)).congr fun n ↦ by
    rw [← pow_mul, ← pow_succ', show 2 * n + 1 = 1 + 2 * n by omega, pow_add, pow_one]

/-- Summability of `∑' n : ℕ, q^(n+1) / (1 + q^(n+1))^2` for `‖q‖ < 1`. -/
theorem summable_pow_div_one_add_sq {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n + 1) / (1 + q ^ (n + 1)) ^ 2 :=
  (summable_mul_pow_div_one_sub_sq (-q) hq).neg.congr fun n ↦ by
    rw [neg_mul, sub_neg_eq_add, neg_div, neg_neg, ← pow_succ']

/-- Raw Lambert difference bridge for odd-indexed squares. -/
theorem tsum_odd_pow_div_one_sub_sq_eq_sub {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2) =
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))) -
        ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1))) := by
  let F : ℕ × ℕ → ℂ := fun p ↦ ((p.1 + 1 : ℕ) : ℂ) * (q ^ (p.1 + 1)) ^ (2 * p.2 + 1)
  have hF : Summable F := (summable_double_lambert_norm_bound hq).of_norm_bounded fun ⟨m, n⟩ ↦ by
    simp only [F, norm_mul, norm_pow, Complex.norm_natCast]
    rw [← pow_mul, ← pow_mul]
    have hpow : ‖q‖ ^ ((m + 1) * (2 * n + 1)) ≤ ‖q‖ ^ ((m + 1) * (n + 1)) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.mul_le_mul_left _ (by omega))
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
    rw [show (m + 1) * (n + 1) = (m + 1) + (m + 1) * n by ring, pow_add, mul_assoc]
  have hlhs : (∑' n : ℕ, q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2) =
      ∑' n : ℕ, ∑' m : ℕ, F (m, n) := tsum_congr fun n ↦ by
    rw [tsum_pow_div_one_sub_sq (norm_pow_lt_one_l hq (by omega))]
    exact tsum_congr fun m ↦ by dsimp only [F]; rw [← pow_mul, ← pow_mul, mul_comm (2 * n + 1)]
  have hrhs : (∑' m : ℕ, ∑' n : ℕ, F (m, n)) =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (2 * (m + 1))) := tsum_congr fun m ↦ by
    have hrw : (fun n : ℕ ↦ F (m, n)) =
        fun n : ℕ ↦ (((m + 1 : ℕ) : ℂ) * q ^ (m + 1)) * (q ^ (2 * (m + 1))) ^ n :=
      funext fun n ↦ by
        dsimp only [F]
        rw [← pow_mul, show (m + 1) * (2 * n + 1) = (m + 1) + 2 * (m + 1) * n by ring,
          pow_add, pow_mul, mul_assoc]
    rw [hrw, tsum_mul_left, tsum_geometric_of_norm_lt_one (norm_pow_lt_one_l hq (by omega)),
      div_eq_mul_inv]
  have hs2 : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℂ) * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1))) :=
    (summable_eisensteinL_term (norm_pow_lt_one_l hq two_ne_zero)).congr fun m ↦ by
      rw [← pow_mul, mul_comm 2 (m + 1)]
  rw [hlhs, tsum_comm_of_summable hF, hrhs, ← (summable_eisensteinL_term hq).tsum_sub hs2]
  refine tsum_congr fun m ↦ ?_
  have hne1 := one_sub_pow_ne_zero hq (by omega : m + 1 ≠ 0)
  have hne2 := one_sub_pow_ne_zero hq (by omega : 2 * (m + 1) ≠ 0)
  rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by rw [← pow_mul, mul_comm]] at hne2 ⊢
  field_simp [hne1, hne2]; ring

/-- Odd-index Eisenstein bridge for Theorem 5.1: `(-L_1(q) + L_2(q)) / 24` for `‖q‖ < 1`. -/
theorem tsum_odd_pow_div_one_sub_sq_eq_eisensteinL {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2) =
      (-eisensteinL_n 1 q + eisensteinL_n 2 q) / 24 := by
  rw [tsum_odd_pow_div_one_sub_sq_eq_sub hq, eisensteinL_n_one, eisensteinL_n_def,
    eisensteinL_def, eisensteinL_def]
  simp_rw [← pow_mul, mul_comm 2]; ring

/-- Alternating Lambert bridge (`\eqref{T4.2.4}`) for Theorem 5.2. -/
theorem tsum_pow_div_one_add_sq_eq_lambert {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (n + 1)) ^ 2) =
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))) -
        4 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1))) := by
  let G : ℕ × ℕ → ℂ := fun p ↦ (-1 : ℂ) ^ p.1 * ((p.1 + 1 : ℕ) : ℂ) * (q ^ (p.1 + 1)) ^ (p.2 + 1)
  have hG : Summable G := (summable_double_lambert_norm_bound hq).of_norm_bounded fun ⟨m, n⟩ ↦ by
    simp only [G, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    rw [← pow_mul, show (m + 1) * (n + 1) = (m + 1) + (m + 1) * n by ring, pow_add, pow_mul,
      mul_assoc]
  have hlhs : (∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (n + 1)) ^ 2) =
      ∑' n : ℕ, ∑' m : ℕ, G (m, n) := tsum_congr fun n ↦ by
    rw [tsum_pow_div_one_add_sq (norm_pow_lt_one_l hq (by omega : n + 1 ≠ 0))]
    exact tsum_congr fun m ↦ by dsimp only [G]; rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
  have hrhs : (∑' m : ℕ, ∑' n : ℕ, G (m, n)) =
      ∑' m : ℕ, (-1 : ℂ) ^ m * (((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))) :=
    tsum_congr fun m ↦ by
      have hrw : (fun n : ℕ ↦ G (m, n)) =
          fun n : ℕ ↦ ((-1 : ℂ) ^ m * ((m + 1 : ℕ) : ℂ) * q ^ (m + 1)) * (q ^ (m + 1)) ^ n :=
        funext fun n ↦ by dsimp only [G]; rw [pow_succ']; ring
      have hqm := norm_pow_lt_one_l hq (by omega : m + 1 ≠ 0)
      rw [hrw, tsum_mul_left, tsum_geometric_of_norm_lt_one hqm, div_eq_mul_inv]; ring
  let f : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * q ^ (m + 1) / (1 - q ^ (m + 1))
  have hf := summable_eisensteinL_term hq
  have hev : Summable fun k : ℕ ↦ f (2 * k) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable fun k : ℕ ↦ f (2 * k + 1) := hf.comp_injective fun a b h ↦ by omega
  have hev' : (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k) * f (2 * k)) = fun k ↦ f (2 * k) :=
    funext fun k ↦ by rw [pow_mul, neg_one_sq, one_pow, one_mul]
  have hodd' : (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k + 1) * f (2 * k + 1)) = fun k ↦ -f (2 * k + 1) :=
    funext fun k ↦ by rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
  have h1 : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k) * f (2 * k)) (∑' k : ℕ, f (2 * k)) :=
    hev'.symm ▸ hev.hasSum
  have h2 : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k + 1) * f (2 * k + 1))
      (-∑' k : ℕ, f (2 * k + 1)) := by rw [hodd', ← tsum_neg]; exact hodd.neg.hasSum
  have htwo : (∑' k : ℕ, f (2 * k + 1)) =
      2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * q ^ (2 * (m + 1)) / (1 - q ^ (2 * (m + 1))) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    dsimp only [f]; rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; push_cast; ring
  rw [hlhs, tsum_comm_of_summable hG, hrhs, show (∑' m : ℕ, (-1 : ℂ) ^ m * (((m + 1 : ℕ) : ℂ) *
      q ^ (m + 1) / (1 - q ^ (m + 1)))) = ∑' m : ℕ, (-1 : ℂ) ^ m * f m from rfl,
    (h1.even_add_odd h2).tsum_eq, (hev.hasSum.even_add_odd hodd.hasSum).tsum_eq, htwo]
  dsimp only [f]; ring

/-- Alternating Eisenstein bridge for Theorem 5.2: `-1 / 8 + (-L_1(q) + 4 * L_2(q)) / 24`. -/
theorem tsum_pow_div_one_add_sq_eq_eisensteinL {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (n + 1)) ^ 2) =
      -1 / 8 + (-eisensteinL_n 1 q + 4 * eisensteinL_n 2 q) / 24 := by
  rw [tsum_pow_div_one_add_sq_eq_lambert hq, eisensteinL_n_one, eisensteinL_n_def,
    eisensteinL_def, eisensteinL_def]
  simp_rw [← pow_mul, mul_comm 2]; ring

/-! ### Part B: Bilateral Summability & Mod-10 Foldings -/

private lemma zpow_mul_div_one_sub_sq_inv {a q : ℂ} {k : ℕ} (hq0 : q ≠ 0) (ha0 : a ≠ 0) (n : ℕ)
    (hne : a * q ^ ((k : ℤ) * -(n : ℤ)) ≠ 1) :
    a * q ^ ((k : ℤ) * -(n : ℤ)) / (1 - a * q ^ ((k : ℤ) * -(n : ℤ))) ^ 2 =
      a⁻¹ * (q ^ k) ^ n / (1 - a⁻¹ * (q ^ k) ^ n) ^ 2 := by
  have hz : a * q ^ ((k : ℤ) * -(n : ℤ)) = (a⁻¹ * (q ^ k) ^ n)⁻¹ := by
    rw [mul_neg, zpow_neg, zpow_mul, zpow_natCast, zpow_natCast, mul_inv, inv_inv]
  have hw0 := mul_ne_zero (inv_ne_zero ha0) (pow_ne_zero n (pow_ne_zero k hq0))
  have hs1 : 1 - a * q ^ ((k : ℤ) * -(n : ℤ)) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs2 : 1 - a⁻¹ * (q ^ k) ^ n ≠ 0 := fun h ↦ by
    apply hne; rw [hz, (sub_eq_zero.mp h).symm, inv_one]
  rw [hz] at hs1 ⊢; field_simp [hw0, hs1, hs2]; ring

/-- Bilateral Lambert derivative summability on `ℤ` for `0 < ‖q‖ < 1`, `a ≠ 0`, `k ≠ 0`. -/
theorem summable_zpow_mul_div_one_sub_sq {a q : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hk : k ≠ 0) (ha_ne : ∀ n : ℤ, a * q ^ ((k : ℤ) * n) ≠ 1) :
    Summable fun n : ℤ ↦ a * q ^ ((k : ℤ) * n) / (1 - a * q ^ ((k : ℤ) * n)) ^ 2 := by
  have hqk := norm_pow_lt_one_l hq hk
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_mul_pow_div_one_sub_sq a hqk).congr fun n ↦ ?_,
    (summable_mul_pow_div_one_sub_sq a⁻¹ hqk).congr fun n ↦
      (zpow_mul_div_one_sub_sq_inv hq0 ha0 n (ha_ne (-n))).symm⟩
  rw [← zpow_natCast (q ^ k) n, ← zpow_natCast q k, ← zpow_mul]

private lemma tsum_int_split_nat {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' k : ℕ, f k) + ∑' k : ℕ, f (-(k : ℤ) - 1) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ (k : ℤ)) (fun k ↦ -(k : ℤ) - 1)
      invFun := fun n ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
      left_inv := fun x ↦ by rcases x with k | k <;> simp; omega
      right_inv := fun n ↦ by dsimp only; split_ifs <;> simp <;> omega }
  rw [← e.tsum_eq, Summable.tsum_sum (hf.comp_injective fun _ _ h ↦ by simp at h; omega)
    (hf.comp_injective fun _ _ h ↦ by simp at h; omega)]; rfl

private lemma tsum_nat_mod_five {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (5 * k)) + (∑' k : ℕ, f (5 * k + 1)) +
      (∑' k : ℕ, f (5 * k + 2)) + (∑' k : ℕ, f (5 * k + 3)) + ∑' k : ℕ, f (5 * k + 4) := by
  let e : Fin 5 × ℕ ≃ ℕ :=
    { toFun := fun p ↦ 5 * p.2 + p.1.val
      invFun := fun n ↦ (⟨n % 5, Nat.mod_lt n (by decide)⟩, n / 5)
      left_inv := fun ⟨r, k⟩ ↦ by have hr := r.isLt; ext <;> dsimp only <;> omega
      right_inv := fun n ↦ by dsimp only; omega }
  have hfe : Summable fun p : Fin 5 × ℕ ↦ f (e p) := hf.comp_injective e.injective
  have hsum : (∑' n : ℕ, f n) = ∑ r : Fin 5, ∑' k : ℕ, f (5 * k + r.val) := by
    rw [← e.tsum_eq, hfe.tsum_prod' (fun r ↦ hfe.prod_factor r), tsum_fintype]; rfl
  rw [hsum, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  norm_num [add_assoc]

private lemma div_one_sub_sq_neg_zpow {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    q ^ (-m) / (1 - q ^ (-m)) ^ 2 = q ^ m / (1 - q ^ m) ^ 2 := by
  have hqm := zpow_ne_zero m hq0
  rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hqm), zpow_neg, ← mul_pow, sub_mul, one_mul,
    inv_mul_cancel₀ hqm, sq, ← mul_assoc, inv_mul_cancel₀ hqm, one_mul]; ring

private lemma div_one_add_sq_neg_zpow {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    q ^ (-m) / (1 + q ^ (-m)) ^ 2 = q ^ m / (1 + q ^ m) ^ 2 := by
  have hqm := zpow_ne_zero m hq0
  rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hqm), zpow_neg, ← mul_pow, add_mul, one_mul,
    inv_mul_cancel₀ hqm, sq, ← mul_assoc, inv_mul_cancel₀ hqm, one_mul, add_comm]

private lemma summable_zpow_ten_add {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c : ℂ) (r : ℤ)
    (hc0 : c ≠ 0) (hne : ∀ n : ℤ, c * q ^ (10 * n + r) ≠ 1) :
    Summable fun n : ℤ ↦ c * q ^ (10 * n + r) / (1 - c * q ^ (10 * n + r)) ^ 2 := by
  have hne' : ∀ n : ℤ, (c * q ^ r) * q ^ (((10 : ℕ) : ℤ) * n) ≠ 1 := fun n ↦ by
    rw [mul_assoc, ← zpow_add₀ hq0, Nat.cast_ofNat, add_comm r]; exact hne n
  refine (summable_zpow_mul_div_one_sub_sq hq0 hq (mul_ne_zero hc0 (zpow_ne_zero r hq0))
    (by decide : 10 ≠ 0) hne').congr fun n ↦ ?_
  rw [mul_assoc, ← zpow_add₀ hq0, Nat.cast_ofNat, add_comm r]

private lemma tsum_zpow_ten_split_nat (g : ℤ → ℂ) (f : ℕ → ℂ)
    (hg : ∀ m : ℤ, g (-m) = g m) (hf : ∀ m : ℕ, g (m : ℤ) = f m)
    (r s : ℕ) (hrs : r + s = 10) (hs : Summable fun n : ℤ ↦ g (10 * n + r)) :
    (∑' n : ℤ, g (10 * n + r)) =
      (∑' k : ℕ, f (10 * k + r)) + ∑' k : ℕ, f (10 * k + s) := by
  rw [tsum_int_split_nat hs]
  refine congrArg₂ (· + ·) (tsum_congr fun k ↦ ?_) (tsum_congr fun k ↦ ?_)
  · rw [← hf (10 * k + r), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  · rw [← hf (10 * k + s), ← hg]; congr 1; omega

private lemma tsum_zpow_ten_sub_split {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (r s : ℕ) (hr0 : 0 < r) (hr10 : r < 10) (hs10 : r + s = 10) :
    (∑' n : ℤ, q ^ (10 * n + (r : ℤ)) / (1 - q ^ (10 * n + (r : ℤ))) ^ 2) =
      (∑' k : ℕ, q ^ (10 * k + r) / (1 - q ^ (10 * k + r)) ^ 2) +
        ∑' k : ℕ, q ^ (10 * k + s) / (1 - q ^ (10 * k + s)) ^ 2 := by
  have hs : Summable fun n : ℤ ↦ q ^ (10 * n + (r : ℤ)) / (1 - q ^ (10 * n + (r : ℤ))) ^ 2 :=
    (summable_zpow_ten_add hq0 hq 1 r one_ne_zero fun n ↦ by
      rw [one_mul]; exact zpow_ne_one_l hq0 hq (by omega)).congr fun n ↦ by simp only [one_mul]
  let f : ℕ → ℂ := fun m ↦ q ^ m / (1 - q ^ m) ^ 2
  exact tsum_zpow_ten_split_nat (fun m ↦ q ^ m / (1 - q ^ m) ^ 2) f
    (div_one_sub_sq_neg_zpow hq0) (fun m ↦ by rw [zpow_natCast]) r s hs10 hs

private lemma tsum_zpow_ten_add_split {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (r s : ℕ) (hr0 : 0 < r) (hr10 : r < 10) (hs10 : r + s = 10) :
    (∑' n : ℤ, q ^ (10 * n + (r : ℤ)) / (1 + q ^ (10 * n + (r : ℤ))) ^ 2) =
      (∑' k : ℕ, q ^ (10 * k + r) / (1 + q ^ (10 * k + r)) ^ 2) +
        ∑' k : ℕ, q ^ (10 * k + s) / (1 + q ^ (10 * k + s)) ^ 2 := by
  have hs : Summable fun n : ℤ ↦ q ^ (10 * n + (r : ℤ)) / (1 + q ^ (10 * n + (r : ℤ))) ^ 2 :=
    (summable_zpow_ten_add hq0 hq (-1) r (by norm_num) fun n ↦ by
      rw [neg_one_mul]; exact neg_zpow_ne_one_l hq0 hq (by omega)).neg.congr fun n ↦ by
      rw [neg_one_mul, sub_neg_eq_add, neg_div, neg_neg]
  let f : ℕ → ℂ := fun m ↦ q ^ m / (1 + q ^ m) ^ 2
  exact tsum_zpow_ten_split_nat (fun m ↦ q ^ m / (1 + q ^ m) ^ 2) f
    (div_one_add_sq_neg_zpow hq0) (fun m ↦ by rw [zpow_natCast]) r s hs10 hs

private lemma tsum_nat_mod_five_two_add (g : ℕ → ℂ) (d r1 r2 r3 r4 : ℕ)
    (h1 : r1 = d + 2) (h2 : r2 = d + 4) (h3 : r3 = d + 6) (h4 : r4 = d + 8)
    (hs : Summable fun n : ℕ ↦ g (2 * n + d)) :
    (∑' n : ℕ, g (2 * n + d)) = (∑' k : ℕ, g (10 * k + d)) + (∑' k : ℕ, g (10 * k + r1)) +
      (∑' k : ℕ, g (10 * k + r2)) + (∑' k : ℕ, g (10 * k + r3)) + ∑' k : ℕ, g (10 * k + r4) := by
  rw [tsum_nat_mod_five hs]
  simp_rw [show ∀ k, 2 * (5 * k) + d = 10 * k + d by intro; omega,
    show ∀ k, 2 * (5 * k + 1) + d = 10 * k + r1 by intro; omega,
    show ∀ k, 2 * (5 * k + 2) + d = 10 * k + r2 by intro; omega,
    show ∀ k, 2 * (5 * k + 3) + d = 10 * k + r3 by intro; omega,
    show ∀ k, 2 * (5 * k + 4) + d = 10 * k + r4 by intro; omega]

/-- Mod-10 folding for odd residue classes `(1, 9)` and `(3, 7)`. -/
theorem tsum_zpow_ten_add_one_add_three {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (10 * n + 1) / (1 - q ^ (10 * n + 1)) ^ 2) +
        (∑' n : ℤ, q ^ (10 * n + 3) / (1 - q ^ (10 * n + 3)) ^ 2) =
      ∑' n : ℕ, (q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1)) ^ 2 -
        q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2) := by
  have hs_odd := summable_odd_pow_div_one_sub_sq hq
  have hs_5 : Summable fun n : ℕ ↦ q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2 :=
    (hs_odd.comp_injective fun a b (h : 5 * a + 2 = 5 * b + 2) ↦ by omega).congr fun n ↦ by
      simp only [Function.comp_apply, show 2 * (5 * n + 2) + 1 = 10 * n + 5 by omega]
  have h1 := tsum_zpow_ten_sub_split hq0 hq 1 9 (by decide) (by decide) rfl
  have h3 := tsum_zpow_ten_sub_split hq0 hq 3 7 (by decide) (by decide) rfl
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3
  have hsplit := tsum_nat_mod_five_two_add (fun m ↦ q ^ m / (1 - q ^ m) ^ 2) 1 3 5 7 9
    rfl rfl rfl rfl hs_odd
  rw [hs_odd.tsum_sub hs_5, hsplit, h1, h3]; ring

/-- Mod-10 folding for residue class `5 mod 10`. -/
theorem tsum_zpow_ten_add_five_eq_two_mul {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2) =
      2 * ∑' n : ℕ, q ^ (10 * n + 5) / (1 - q ^ (10 * n + 5)) ^ 2 := by
  have h5 := tsum_zpow_ten_sub_split hq0 hq 5 5 (by decide) (by decide) rfl
  simp only [Nat.cast_ofNat] at h5; rw [h5, two_mul]

/-- Mod-10 folding for even residue classes `(2, 8)` and `(4, 6)` with `+`. -/
theorem tsum_zpow_ten_add_two_add_four {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (10 * n + 2) / (1 + q ^ (10 * n + 2)) ^ 2) +
        (∑' n : ℤ, q ^ (10 * n + 4) / (1 + q ^ (10 * n + 4)) ^ 2) =
      ∑' n : ℕ, (q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2 -
        q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2) := by
  have hs_ev : Summable fun n : ℕ ↦ q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)) ^ 2 :=
    ((summable_pow_div_one_add_sq hq).comp_injective
      fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega).congr fun n ↦ by
        simp only [Function.comp_apply, show 2 * n + 1 + 1 = 2 * n + 2 by omega]
  have hs_10 : Summable fun n : ℕ ↦ q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 :=
    (hs_ev.comp_injective fun a b (h : 5 * a + 4 = 5 * b + 4) ↦ by omega).congr fun n ↦ by
      simp only [Function.comp_apply, show 2 * (5 * n + 4) + 2 = 10 * n + 10 by omega]
  have h2 := tsum_zpow_ten_add_split hq0 hq 2 8 (by decide) (by decide) rfl
  have h4 := tsum_zpow_ten_add_split hq0 hq 4 6 (by decide) (by decide) rfl
  simp only [Nat.cast_ofNat] at h2 h4
  have hsplit := tsum_nat_mod_five_two_add (fun m ↦ q ^ m / (1 + q ^ m) ^ 2) 2 4 6 8 10
    rfl rfl rfl rfl hs_ev
  rw [hs_ev.tsum_sub hs_10, hsplit, h2, h4]; ring

/-- Mod-10 folding for residue class `0 mod 10` with `+`. -/
theorem tsum_zpow_ten_one_add_eq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2) =
      1 / 4 + 2 * ∑' n : ℕ, q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 := by
  have hs0 : Summable fun n : ℤ ↦ q ^ (10 * n) / (1 + q ^ (10 * n)) ^ 2 :=
    ((summable_zpow_mul_div_one_sub_sq (a := -1) hq0 hq (by norm_num) (by decide : 10 ≠ 0)
      fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · norm_num
        · simpa using neg_zpow_ne_one_l hq0 hq (by omega : (10 : ℤ) * n ≠ 0)).neg).congr
      fun n ↦ by simp only [neg_one_mul, sub_neg_eq_add, neg_div, neg_neg, Nat.cast_ofNat]
  have hs_nat : Summable fun k : ℕ ↦ q ^ (10 * (k : ℤ)) / (1 + q ^ (10 * (k : ℤ))) ^ 2 :=
    hs0.comp_injective Nat.cast_injective
  rw [tsum_int_split_nat hs0, hs_nat.tsum_eq_zero_add]
  have h0 : q ^ (10 * ((0 : ℕ) : ℤ)) / (1 + q ^ (10 * ((0 : ℕ) : ℤ))) ^ 2 = 1 / 4 := by norm_num
  have hpos : (∑' k : ℕ, q ^ (10 * ((k + 1 : ℕ) : ℤ)) / (1 + q ^ (10 * ((k + 1 : ℕ) : ℤ))) ^ 2) =
      ∑' n : ℕ, q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 := tsum_congr fun k ↦ by
    rw [show 10 * ((k + 1 : ℕ) : ℤ) = ((10 * k + 10 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hneg : (∑' k : ℕ, q ^ (10 * (-(k : ℤ) - 1)) / (1 + q ^ (10 * (-(k : ℤ) - 1))) ^ 2) =
      ∑' n : ℕ, q ^ (10 * n + 10) / (1 + q ^ (10 * n + 10)) ^ 2 := tsum_congr fun k ↦ by
    rw [show 10 * (-(k : ℤ) - 1) = -((10 * k + 10 : ℕ) : ℤ) by push_cast; ring,
      div_one_add_sq_neg_zpow hq0, zpow_natCast]
  rw [h0, hpos, hneg]; ring

/-! ### Part C: Theta Shift, `fSub`, `omega1`/`omega2` Nonvanishing, and Real Bounds -/

/-- General theta-shift identity: `w * ramanujanF w⁻¹ (w * t) = ramanujanF w (t / w)`. -/
theorem mul_ramanujanF_inv_mul {w t : ℂ} (hw0 : w ≠ 0) (ht : ‖t‖ < 1) :
    w * ramanujanF w⁻¹ (w * t) = ramanujanF w (t / w) := by
  have h1 : w⁻¹ * (w * t) = t := by field_simp [hw0]
  have h2 : w * (t / w) = t := by field_simp [hw0]
  rw [ramanujanF_eq_qPochhammerInf (by simpa [h1] using ht),
    ramanujanF_eq_qPochhammerInf (by simpa [h2] using ht), h1, h2]
  have hs1 := qPochhammerInf_eq_mul_shift ht (-w⁻¹)
  have hs2 := qPochhammerInf_eq_mul_shift ht (-w)
  rw [show -w⁻¹ * t = -(t / w) by ring, sub_neg_eq_add] at hs1
  rw [show -w * t = -(w * t) by ring, sub_neg_eq_add] at hs2
  rw [hs1, hs2, show 1 + w = w * (1 + w⁻¹) by field_simp [hw0]; ring]; ring

private lemma mul_ramanujanF_inv_pow10 {q w : ℂ} (hq : ‖q‖ < 1) (hw0 : w ≠ 0) :
    w * ramanujanF w⁻¹ (w * q ^ 10) = ramanujanF w (q ^ 10 / w) :=
  mul_ramanujanF_inv_mul hw0 (norm_pow_lt_one_l hq (n := 10) (by decide))

private lemma fSub1_ne_l {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) : fSub1 (-(q ^ n)) ≠ 0 := by
  have h := fSub_ne_zero hq hn; rwa [fSub_def] at h

/-- Theta-shift specialization: `q * f(q⁻¹, q^11) = f(q, q^9)`. -/
theorem q_mul_ramanujanF_inv_pow11 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q * ramanujanF q⁻¹ (q ^ 11) = ramanujanF q (q ^ 9) := by
  have h := mul_ramanujanF_inv_pow10 hq hq0
  rwa [show q * q ^ 10 = q ^ 11 by ring, show q ^ 10 / q = q ^ 9 by field_simp [hq0]] at h

/-- Theta-shift specialization: `q^3 * f(q⁻³, q^13) = f(q^3, q^7)`. -/
theorem qpow3_mul_ramanujanF_inv_pow13 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ 3 * ramanujanF (q ^ 3)⁻¹ (q ^ 13) = ramanujanF (q ^ 3) (q ^ 7) := by
  have h := mul_ramanujanF_inv_pow10 hq (pow_ne_zero 3 hq0)
  rwa [show q ^ 3 * q ^ 10 = q ^ 13 by ring, show q ^ 10 / q ^ 3 = q ^ 7 by field_simp [hq0]] at h

/-- Theta-shift specialization: `q^5 * f(q⁻⁵, q^15) = φ(q^5)`. -/
theorem qpow5_mul_ramanujanF_inv_pow15 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ 5 * ramanujanF (q ^ 5)⁻¹ (q ^ 15) = phi (q ^ 5) := by
  have h := mul_ramanujanF_inv_pow10 hq (pow_ne_zero 5 hq0)
  rwa [show q ^ 5 * q ^ 10 = q ^ 15 by ring,
    show q ^ 10 / q ^ 5 = q ^ 5 by field_simp [hq0], ← phi_def] at h

/-- Theta-shift specialization: `(-q^2) * f((-q^2)⁻¹, -q^12) = f(-q^2, -q^8)`. -/
theorem neg_qpow2_mul_ramanujanF_inv_pow12 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (-q ^ 2) * ramanujanF (-(q ^ 2))⁻¹ (-(q ^ 12)) = ramanujanF (-(q ^ 2)) (-(q ^ 8)) := by
  have h := mul_ramanujanF_inv_pow10 hq (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
  rwa [show -(q ^ 2) * q ^ 10 = -(q ^ 12) by ring,
    show q ^ 10 / -(q ^ 2) = -(q ^ 8) by field_simp [hq0]] at h

/-- Theta-shift specialization: `(-q^4) * f((-q^4)⁻¹, -q^14) = f(-q^4, -q^6)`. -/
theorem neg_qpow4_mul_ramanujanF_inv_pow14 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (-q ^ 4) * ramanujanF (-(q ^ 4))⁻¹ (-(q ^ 14)) = ramanujanF (-(q ^ 4)) (-(q ^ 6)) := by
  have h := mul_ramanujanF_inv_pow10 hq (neg_ne_zero.mpr (pow_ne_zero 4 hq0))
  rwa [show -(q ^ 4) * q ^ 10 = -(q ^ 14) by ring,
    show q ^ 10 / -(q ^ 4) = -(q ^ 6) by field_simp [hq0]] at h

/-- `f₁₀⁶ / (4 ψ(q¹⁰)²) = φ(-q¹⁰)⁴ / 4` for `‖q‖ < 1`. -/
theorem fSub_ten_pow_six_div_four_psi_ten_sq {q : ℂ} (hq : ‖q‖ < 1) :
    fSub q 10 ^ 6 / (4 * psi (q ^ 10) ^ 2) = phi (-(q ^ 10)) ^ 4 / 4 := by
  have hq10 := norm_pow_lt_one_l hq (n := 10) (by decide)
  rw [psi_eq_fSub hq10, phi_neg_eq_fSub hq10]; simp only [fSub_def, pow_one, ← pow_mul]
  field_simp [fSub1_ne_l hq 10 (by decide), fSub1_ne_l hq 20 (by decide)]

/-- `f₁₀⁶ / φ(q⁵)² = ψ(-q⁵)⁴` for `‖q‖ < 1`. -/
theorem fSub_ten_pow_six_div_phi_five_sq {q : ℂ} (hq : ‖q‖ < 1) :
    fSub q 10 ^ 6 / phi (q ^ 5) ^ 2 = psi (-(q ^ 5)) ^ 4 := by
  have hq5 := norm_pow_lt_one_l hq (n := 5) (by decide)
  rw [phi_eq_fSub hq5, psi_neg_eq_fSub hq5]; simp only [fSub_def, pow_one, ← pow_mul]
  field_simp [fSub1_ne_l hq 5 (by decide), fSub1_ne_l hq 10 (by decide),
    fSub1_ne_l hq 20 (by decide)]

/-- `f₁₀⁶ / (4 ψ(q¹⁰)² φ(q⁵)²) = φ(-q⁵)² / 4` for `‖q‖ < 1`. -/
theorem fSub_ten_pow_six_div_four_psi_ten_sq_phi_five_sq {q : ℂ} (hq : ‖q‖ < 1) :
    fSub q 10 ^ 6 / (4 * psi (q ^ 10) ^ 2 * phi (q ^ 5) ^ 2) = phi (-(q ^ 5)) ^ 2 / 4 := by
  have hq5 := norm_pow_lt_one_l hq (n := 5) (by decide)
  rw [psi_eq_fSub (norm_pow_lt_one_l hq (n := 10) (by decide)), phi_eq_fSub hq5,
    phi_neg_eq_fSub hq5]
  simp only [fSub_def, pow_one, ← pow_mul, show 10 * 2 = 20 by decide, show 5 * 2 = 10 by decide]
  field_simp [fSub1_ne_l hq 5 (by decide), fSub1_ne_l hq 10 (by decide),
    fSub1_ne_l hq 20 (by decide)]

/-- Product relation `φ(q⁵) * φ(-q⁵) = φ(-q¹⁰)²` for `‖q‖ < 1`. -/
theorem phi_five_mul_phi_neg_five {q : ℂ} (hq : ‖q‖ < 1) :
    phi (q ^ 5) * phi (-(q ^ 5)) = phi (-(q ^ 10)) ^ 2 := by
  simpa only [show (q ^ 5) ^ 2 = q ^ 10 by ring] using
    phi_mul_phi_neg (norm_pow_lt_one_l hq (n := 5) (by decide))

/-- Nonvanishing of `Ω₁(q)` on `‖q‖ < 1`. -/
theorem omega1_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : omega1 q ≠ 0 := by
  have hn := ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num) (a := 4) (b := 6)
    (by decide) (by decide)
  have hd := ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num) (a := 1) (b := 9)
    (by decide) (by decide)
  simp only [one_mul, neg_one_mul, pow_one] at hn hd; rw [omega1_def]; exact div_ne_zero hn hd

/-- Nonvanishing of `Ω₂(q)` on `0 < ‖q‖ < 1`. -/
theorem omega2_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : omega2 q ≠ 0 := by
  have hn := ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num) (a := 2) (b := 8)
    (by decide) (by decide)
  have hd := ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num) (a := 3) (b := 7)
    (by decide) (by decide)
  simp only [one_mul, neg_one_mul] at hn hd
  rw [omega2_def]; exact div_ne_zero (mul_ne_zero hq0 hn) hd

/-- Reality of `φ(r)` for real `r` with `|r| < 1`. -/
theorem phi_ofReal_im {r : ℝ} (hr : |r| < 1) : (phi (r : ℂ)).im = 0 := by
  rw [phi_eq_one_add_two_tsum (by simpa using hr)]
  have hc : (fun n : ℕ ↦ (r : ℂ) ^ ((n + 1) ^ 2)) =
      fun n : ℕ ↦ ((r ^ ((n + 1) ^ 2) : ℝ) : ℂ) := funext fun n ↦ by push_cast; rfl
  rw [hc, ← Complex.ofReal_tsum]; norm_cast

/-- Lower bound `1 - 2r / (1 - r) ≤ Re(φ(-r))` for `0 ≤ r < 1`. -/
theorem phi_neg_ofReal_re_gt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 - 2 * (r / (1 - r)) ≤ (phi ((-(r : ℝ) : ℝ) : ℂ)).re := by
  rw [phi_eq_one_add_two_tsum (by simpa [abs_of_nonneg hr0] using hr1)]
  have hc : (fun n : ℕ ↦ ((-r : ℝ) : ℂ) ^ ((n + 1) ^ 2)) =
      fun n : ℕ ↦ (((-r) ^ ((n + 1) ^ 2) : ℝ) : ℂ) := funext fun n ↦ by push_cast; rfl
  rw [hc, ← Complex.ofReal_tsum]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
    Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
  have hs_geom : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  have hle_pt : ∀ n : ℕ, |(-r) ^ ((n + 1) ^ 2)| ≤ r ^ (n + 1) := fun n ↦ by
    rw [abs_pow, abs_neg, abs_of_nonneg hr0]; exact pow_le_pow_of_le_one hr0 hr1.le (by nlinarith)
  have hle : -(∑' n : ℕ, r ^ (n + 1)) ≤ ∑' n : ℕ, (-r) ^ ((n + 1) ^ 2) := by
    rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun n ↦ (neg_le_neg (hle_pt n)).trans (neg_abs_le _))
      hs_geom.neg (hs_geom.of_norm_bounded fun n ↦ by simpa [Real.norm_eq_abs] using hle_pt n)
  have hsum : (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  linarith

end Papers.arxiv_2604_22267

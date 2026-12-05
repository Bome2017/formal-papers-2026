module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2603_29284.Eisenstein1Psi1
public import Papers.arxiv_2603_29284.ThetaPrelims

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2603_29284.Ramanujan1Psi1
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Higher-Weight and Legendre-Twisted Level-Eight Eisenstein Series Identities

Formalization of the second half of Section 4 of `arXiv:2603.29284v2` (`arXiv:2603.29284`) under
standard Lean axioms, establishing Chaudhary--Vanitha (2025) Theorem 3.3 `(i)`--`(ii)` and
Theorem 4.4 `(i)`--`(ii)` (both in canonical $\exp(\pi i \tau)$ form on the upper half-plane,
under branch-selected `cpow`, and unconditionally in literal `cpow` form on the fundamental strip
$-1 / 2 < \mathrm{Re}(\tau) \le 1 / 2$), together with joint non-vacuity witnesses at $\tau = i$.

## Main declarations

* Principal-strip half-nome identity: `qParam_cpow_half_of_re_mem`.
* Chaudhary--Vanitha Theorem 3.3 `(i)` and Theorem 4.4 `(i)`: `chaudharyVanitha_3_3_i`,
  `eisenstein_4_4_i`, `eisenstein_4_4_i_cpow`, `eisenstein_4_4_i_cpow_of_re_mem`.
* Chaudhary--Vanitha Theorem 3.3 `(ii)` and Theorem 4.4 `(ii)`: `chaudharyVanitha_3_3_ii`,
  `eisenstein_4_4_ii`, `eisenstein_4_4_ii_cpow`, `eisenstein_4_4_ii_cpow_of_re_mem`.
* Joint non-vacuity witness at $\tau = i$: `eisenstein_4_1_witness_at_I`.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`):
  - Section 4, Theorem 4.4 `(i)`: `chaudharyVanitha_3_3_i`, `eisenstein_4_4_i`,
    `eisenstein_4_4_i_cpow`, `eisenstein_4_4_i_cpow_of_re_mem`.
  - Section 4, Theorem 4.4 `(ii)`: `chaudharyVanitha_3_3_ii`, `eisenstein_4_4_ii`,
    `eisenstein_4_4_ii_cpow`, `eisenstein_4_4_ii_cpow_of_re_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29284

open Complex Filter Topology
open scoped Real

/-! ### Private helpers and principal-strip half-nome evaluation -/

section Helpers

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a k : ℕ} (ha : 0 < a)
    (hk : 0 < k) : TauCeti.qPochhammerInf (q ^ a) (q ^ k) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_pos hq hk)
    (norm_pow_lt_one_pos hq ha)

private lemma eta_nat_mul {τ : ℂ} (hτ : 0 < τ.im) {k : ℕ} (hk : 0 < k) :
    ModularForm.eta ((k : ℂ) * τ) =
      cexp (π * I * τ / 12) ^ k * TauCeti.qPochhammerInf (qParam τ ^ k) (qParam τ ^ k) := by
  have hkt : 0 < ((k : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_im, zero_mul, add_zero, Complex.natCast_re]
    exact mul_pos (Nat.cast_pos.mpr hk) hτ
  rw [eta_eq_qPochhammerInf hkt, qParam_def,
    show 2 * ↑π * I * ((k : ℂ) * τ) / 24 = (k : ℂ) * (↑π * I * τ / 12) by ring,
    show 2 * ↑π * I * ((k : ℂ) * τ) = (k : ℂ) * (2 * ↑π * I * τ) by ring,
    Complex.exp_nat_mul, Complex.exp_nat_mul]

private lemma two_dvd_mul_add_one (j : ℤ) : 2 ∣ j * (j + 1) := by
  rw [mul_comm]; simpa using (Int.even_mul_pred_self (j + 1)).two_dvd

private lemma neg_zpow_mul_neg_zpow (γ δ : ℂ) (j : ℤ) :
    (-γ) ^ (j * (j + 1) / 2) * (-δ) ^ (j * (j - 1) / 2) =
      (-1 : ℂ) ^ j * (γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2)) := by
  have htri : j * (j + 1) / 2 + j * (j - 1) / 2 = j ^ 2 := by
    linarith [Int.mul_ediv_cancel' (two_dvd_mul_add_one j),
      Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd]
  rw [neg_eq_neg_one_mul γ, neg_eq_neg_one_mul δ, mul_zpow, mul_zpow]
  have hpar : (-1 : ℂ) ^ (j * (j + 1) / 2) * (-1 : ℂ) ^ (j * (j - 1) / 2) = (-1 : ℂ) ^ j := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), htri]
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self j).two_dvd
    rw [show j ^ 2 = j + 2 * m by linear_combination hm, zpow_add₀ (by norm_num),
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
  linear_combination (γ ^ (j * (j + 1) / 2) * δ ^ (j * (j - 1) / 2)) * hpar

private lemma norm_exp_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 := by
  have hhalf : 0 < (τ / 2).im := by rw [Complex.div_ofNat_im]; exact half_pos hτ
  have hq := qParam_pos_im hhalf
  rwa [qParam_def, show 2 * ↑π * I * (τ / 2) = ↑π * I * τ by ring] at hq

/-- Principal-branch evaluation $q(\tau)^{1/2} = \exp(\pi i \tau)$ on the fundamental vertical
strip $-1 / 2 < \mathrm{Re}(\tau) \le 1 / 2$. -/
theorem qParam_cpow_half_of_re_mem {τ : ℂ} (hgt : -1 / 2 < τ.re) (hle : τ.re ≤ 1 / 2) :
    qParam τ ^ (1 / 2 : ℂ) = cexp (π * I * τ) := by
  have him : (2 * ↑π * I * τ).im = 2 * π * τ.re := by
    rw [show (2 : ℂ) * ↑π * I * τ = ((2 * π : ℝ) : ℂ) * (I * τ) by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_im, zero_mul, add_zero]
  have h1 : -π < (2 * ↑π * I * τ).im := by rw [him]; nlinarith [Real.pi_pos]
  have h2 : (2 * ↑π * I * τ).im ≤ π := by rw [him]; nlinarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero (qParam_ne_zero τ), qParam_def, Complex.log_exp h1 h2]
  congr 1; ring

end Helpers

/-! ### Theorem 4.4 (i): linear-weighted level-eight Eisenstein identity -/

section Theorem44i

private lemma one_sub_mul_zpow_ne_zero_of_qPochhammerInf {Q a : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (ha0 : a ≠ 0) (ha1 : TauCeti.qPochhammerInf a Q ≠ 0)
    (ha2 : TauCeti.qPochhammerInf (Q / a) Q ≠ 0) (k : ℤ) : 1 - a * Q ^ k ≠ 0 := by
  intro h
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    have hq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ1 a (k + 1)
    have hfac := TauCeti.qPochhammer_succ a Q k
    rw [zpow_natCast] at h; rw [h, mul_zero] at hfac; rw [hfac, zero_mul] at hq; exact ha1 hq
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, k = -((r + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    have hq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ1 (Q / a) (r + 1)
    have hfac := TauCeti.qPochhammer_succ (Q / a) Q r
    have heq : 1 - Q / a * Q ^ r = 0 := by
      rw [hr, zpow_neg, zpow_natCast] at h
      have hQr : Q ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hQ0
      calc 1 - Q / a * Q ^ r = (1 - a * (Q ^ (r + 1))⁻¹) * (-Q ^ (r + 1) / a) := by
            rw [pow_succ]; field_simp [ha0, hQr]; ring
        _ = 0 := by rw [h, zero_mul]
    rw [heq, mul_zero] at hfac; rw [hfac, zero_mul] at hq; exact ha2 hq

private lemma summable_mul_pow_div_one_sub {Q c : ℂ} (hQ : ‖Q‖ < 1) :
    Summable fun n : ℕ ↦ c * Q ^ n / (1 - c * Q ^ n) := by
  have ht : Tendsto (fun n : ℕ ↦ 1 - c * Q ^ n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).const_mul c)
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (2 * ‖c‖)) ?_
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  change dist (1 - c * Q ^ n) 1 < 1 / 2 at hn
  rw [dist_eq_norm] at hn
  have hlow : (1 / 2 : ℝ) ≤ ‖1 - c * Q ^ n‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - c * Q ^ n)
    rw [norm_one, norm_sub_rev (1 : ℂ) (1 - c * Q ^ n)] at htri; linarith
  rw [norm_div, norm_mul, norm_pow]
  calc ‖c‖ * ‖Q‖ ^ n / ‖1 - c * Q ^ n‖
      ≤ ‖c‖ * ‖Q‖ ^ n / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlow
    _ = 2 * ‖c‖ * ‖Q‖ ^ n := by ring

private lemma tsum_inv_one_sub_diff {Q a : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 - a * Q ^ k ≠ 0) (m : ℤ) :
    (∑' k : ℤ, ((1 - a * Q ^ k)⁻¹ - (1 - a * Q ^ (k + m))⁻¹)) = -(m : ℂ) := by
  let g : ℤ → ℂ := fun k ↦ (1 - a * Q ^ k)⁻¹ - if 0 ≤ k then 1 else 0
  have hgnat : Summable fun n : ℕ ↦ g n :=
    (summable_mul_pow_div_one_sub (Q := Q) (c := a) hQ1).congr fun n ↦ by
      have hne := ha n; rw [zpow_natCast] at hne; dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h, zpow_natCast,
        inv_eq_one_div, div_sub_one hne]
      congr 1; ring
  have hgneg : Summable fun r : ℕ ↦ g (-(r + 1 : ℤ)) := by
    have hs := (summable_mul_pow_div_one_sub (Q := Q) (c := a⁻¹ * Q) hQ1).neg
    refine hs.congr fun r ↦ ?_
    have hr_eq : (-(r + 1 : ℤ)) = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
    have hne := ha (-((r + 1 : ℕ) : ℤ))
    have hden2 : 1 - a * (Q ^ (r + 1))⁻¹ ≠ 0 := by rwa [zpow_neg, zpow_natCast] at hne
    have hden : 1 - a⁻¹ * Q * Q ^ r ≠ 0 := by
      intro hz; apply hden2
      calc 1 - a * (Q ^ (r + 1))⁻¹ = -(a * (Q ^ (r + 1))⁻¹) * (1 - a⁻¹ * Q * Q ^ r) := by
            rw [pow_succ']; field_simp [ha0, hQ0]; ring
        _ = 0 := by rw [hz, mul_zero]
    dsimp only [g, Pi.neg_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, sub_zero, hr_eq, zpow_neg, zpow_natCast,
      inv_eq_one_div (1 - a * (Q ^ (r + 1))⁻¹), ← neg_div, div_eq_div_iff hden hden2, pow_succ']
    field_simp [ha0, hQ0]; ring
  have hg : Summable g := (hgnat.hasSum.of_nat_of_neg_add_one hgneg.hasSum).summable
  have hg_shift : Summable fun k : ℤ ↦ g (k + m) := hg.comp_injective fun _ _ h ↦ by omega
  let b : ℤ → ℂ := fun k ↦ (if 0 ≤ k then 1 else 0) - if 0 ≤ k + m then 1 else 0
  let s : Finset ℤ := if 0 ≤ m then Finset.Ico (-m) 0 else Finset.Ico 0 (-m)
  have hb_zero : ∀ k ∉ s, b k = 0 := fun k hk ↦ by
    dsimp only [s, b] at hk ⊢
    split_ifs at hk ⊢ <;> simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk <;>
      first | exact sub_self _ | (rcases hk with hk | hk <;> omega)
  have hb_sum : (∑' k : ℤ, b k) = -(m : ℂ) := by
    rw [tsum_eq_sum hb_zero]; dsimp only [s]
    rcases le_or_gt 0 m with hm | hm
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      have heq : ∀ k ∈ Finset.Ico (-m) 0, b k = -1 := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; dsimp only [b]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ by omega]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Int.card_Ico, sub_neg_eq_add, zero_add,
        nsmul_eq_mul, mul_neg_one]
      congr 1; exact_mod_cast Int.toNat_of_nonneg hm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)]
      have heq : ∀ k ∈ Finset.Ico 0 (-m), b k = 1 := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; dsimp only [b]
        rw [ite_eq_left_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul,
        mul_one, ← Int.cast_neg]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
  have hpoint : ∀ k : ℤ,
      (1 - a * Q ^ k)⁻¹ - (1 - a * Q ^ (k + m))⁻¹ = (g k - g (k + m)) + b k :=
    fun k ↦ by dsimp only [g, b]; ring
  simp_rw [hpoint]
  have hshift_eq : (∑' k : ℤ, g (k + m)) = ∑' k : ℤ, g k := (Equiv.addRight m).tsum_eq g
  rw [(hg.sub hg_shift).tsum_add (summable_of_ne_finset_zero hb_zero), hg.tsum_sub hg_shift,
    hshift_eq, sub_self, zero_add, hb_sum]

private lemma one_sub_pow_ne_zero {Q : ℂ} (hQ1 : ‖Q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - Q ^ m ≠ 0 := fun hz ↦ by
  have h := congrArg norm (sub_eq_zero.mp hz)
  rw [norm_one] at h; exact (norm_pow_lt_one_pos hQ1 hm).ne' h

private lemma partial_frac_one_sub {u y : ℂ} (hy : 1 - y ≠ 0) (hu : 1 - u ≠ 0)
    (huy : 1 - u * y ≠ 0) :
    u / ((1 - u * y) * (1 - u)) = (1 - y)⁻¹ * ((1 - u)⁻¹ - (1 - u * y)⁻¹) := by
  have hsub : (1 - u * y) * (1 - u) * ((1 - u)⁻¹ - (1 - u * y)⁻¹) = (1 - y) * u :=
    calc (1 - u * y) * (1 - u) * ((1 - u)⁻¹ - (1 - u * y)⁻¹)
        = (1 - u * y) * ((1 - u) * (1 - u)⁻¹) - (1 - u) * ((1 - u * y) * (1 - u * y)⁻¹) := by ring
      _ = (1 - y) * u := by rw [mul_inv_cancel₀ hu, mul_inv_cancel₀ huy]; ring
  apply mul_left_cancel₀ (mul_ne_zero hy (mul_ne_zero huy hu))
  calc (1 - y) * ((1 - u * y) * (1 - u)) * (u / ((1 - u * y) * (1 - u)))
      = (1 - y) * (((1 - u * y) * (1 - u)) * (u / ((1 - u * y) * (1 - u)))) := by ring
    _ = (1 - y) * u := by rw [mul_div_cancel₀ _ (mul_ne_zero huy hu)]
    _ = ((1 - y) * (1 - y)⁻¹) * ((1 - y) * u) := by rw [mul_inv_cancel₀ hy, one_mul]
    _ = ((1 - y) * (1 - y)⁻¹) * ((1 - u * y) * (1 - u) * ((1 - u)⁻¹ - (1 - u * y)⁻¹)) := by
        rw [hsub]
    _ = (1 - y) * ((1 - u * y) * (1 - u)) * ((1 - y)⁻¹ * ((1 - u)⁻¹ - (1 - u * y)⁻¹)) := by ring

private lemma bilateral_sq_sub_lambert_eq_1psi1_mul {Q a b : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hQb : ‖Q‖ < ‖b‖) (hb1 : ‖b‖ < 1) (ha0 : a ≠ 0)
    (ha1 : TauCeti.qPochhammerInf a Q ≠ 0) (ha2 : TauCeti.qPochhammerInf (Q / a) Q ≠ 0) :
    (∑' k : ℤ, a * Q ^ k / (1 - a * Q ^ k) ^ 2) -
        (∑' n : ℕ, ((n + 1 : ℂ) * b ^ (n + 1)) / (1 - Q ^ (n + 1))) -
        (∑' r : ℕ, ((r + 1 : ℂ) * (Q / b) ^ (r + 1)) / (1 - Q ^ (r + 1))) =
      a * ((TauCeti.qPochhammerInf (a * b) Q * TauCeti.qPochhammerInf (Q / (a * b)) Q *
          TauCeti.qPochhammerInf Q Q ^ 2 /
        (TauCeti.qPochhammerInf a Q * TauCeti.qPochhammerInf (Q / a) Q *
          TauCeti.qPochhammerInf b Q * TauCeti.qPochhammerInf (Q / b) Q)) *
        (TauCeti.qPochhammerInf (a * (Q / b)) Q * TauCeti.qPochhammerInf (Q / (a * (Q / b))) Q *
            TauCeti.qPochhammerInf Q Q ^ 2 /
          (TauCeti.qPochhammerInf a Q * TauCeti.qPochhammerInf (Q / a) Q *
            TauCeti.qPochhammerInf (Q / b) Q * TauCeti.qPochhammerInf (Q / (Q / b)) Q))) := by
  have hb0 : b ≠ 0 := norm_pos_iff.mp (lt_trans (norm_pos_iff.mpr hQ0) hQb)
  have hQqb : ‖Q‖ < ‖Q / b‖ := by
    rw [norm_div]; exact (lt_div_iff₀ (norm_pos_iff.mpr hb0)).mpr
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr hQ0) hb1)
  have hqb1 : ‖Q / b‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hb0)).mpr hQb
  have hs1 := summable_norm_ramanujan_1psi1 hQ0 hQb hb1 ha0 ha1 ha2
  have hs2 := summable_norm_ramanujan_1psi1 hQ0 hQqb hqb1 ha0 ha1 ha2
  rw [← tsum_ramanujan_1psi1 hQ0 hQb hb1 ha0 ha1 ha2,
    ← tsum_ramanujan_1psi1 hQ0 hQqb hqb1 ha0 ha1 ha2, tsum_mul_tsum_of_summable_norm hs1 hs2]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.2 + p.1, p.2), fun p ↦ (p.1 - p.2, p.2),
      fun ⟨m, k⟩ ↦ by simp, fun ⟨j, k⟩ ↦ by simp⟩
  have he_sum : Summable fun p : ℤ × ℤ ↦
      a * ((b ^ (p.2 + p.1) / (1 - a * Q ^ (p.2 + p.1))) * ((Q / b) ^ p.2 / (1 - a * Q ^ p.2))) :=
    ((e.summable_iff).mpr (summable_mul_of_summable_norm hs1 hs2)).mul_left a
  have hterm : ∀ m k : ℤ,
      a * ((b ^ (k + m) / (1 - a * Q ^ (k + m))) * ((Q / b) ^ k / (1 - a * Q ^ k))) =
        b ^ m * (a * Q ^ k / ((1 - a * Q ^ (k + m)) * (1 - a * Q ^ k))) := fun m k ↦ by
    have hpow : b ^ (k + m) * (Q / b) ^ k = b ^ m * Q ^ k := by
      rw [div_zpow, zpow_add₀ hb0]; field_simp [zpow_ne_zero k hb0]
    rw [div_mul_div_comm, hpow]; ring
  have he_sum' : Summable fun p : ℤ × ℤ ↦
      b ^ p.1 * (a * Q ^ p.2 / ((1 - a * Q ^ (p.2 + p.1)) * (1 - a * Q ^ p.2))) :=
    he_sum.congr fun ⟨m, k⟩ ↦ hterm m k
  have hm_sum : Summable fun m : ℤ ↦
      b ^ m * ∑' k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + m)) * (1 - a * Q ^ k)) :=
    he_sum'.prod.congr fun _ ↦ by dsimp only; exact tsum_mul_left
  have ha_ne : ∀ k : ℤ, 1 - a * Q ^ k ≠ 0 :=
    one_sub_mul_zpow_ne_zero_of_qPochhammerInf hQ0 hQ1 ha0 ha1 ha2
  have hpos_m : ∀ n : ℕ, b ^ ((n + 1 : ℕ) : ℤ) *
      (∑' k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + (n + 1 : ℕ))) * (1 - a * Q ^ k))) =
      -(((n + 1 : ℂ) * b ^ (n + 1)) / (1 - Q ^ (n + 1))) := fun n ↦ by
    have hQn : 1 - Q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero hQ1 (Nat.succ_pos n)
    have hpf : ∀ k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + (n + 1 : ℕ))) * (1 - a * Q ^ k)) =
        (1 - Q ^ (n + 1))⁻¹ * ((1 - a * Q ^ k)⁻¹ - (1 - a * Q ^ (k + (n + 1 : ℕ)))⁻¹) :=
      fun k ↦ by
        have h2 := ha_ne (k + (n + 1 : ℕ)); rw [zpow_add₀ hQ0, zpow_natCast, ← mul_assoc] at h2
        rw [zpow_add₀ hQ0, zpow_natCast, ← mul_assoc]; exact partial_frac_one_sub hQn (ha_ne k) h2
    rw [tsum_congr hpf, tsum_mul_left,
      tsum_inv_one_sub_diff hQ0 hQ1 ha0 ha_ne ((n + 1 : ℕ) : ℤ), zpow_natCast]
    push_cast; rw [div_eq_mul_inv]; ring
  have hneg_m : ∀ r : ℕ, b ^ (-(r + 1 : ℤ)) *
      (∑' k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + -(r + 1 : ℤ))) * (1 - a * Q ^ k))) =
      -(((r + 1 : ℂ) * (Q / b) ^ (r + 1)) / (1 - Q ^ (r + 1))) := fun r ↦ by
    have hr_eq : (-(r + 1 : ℤ)) = -((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hr_eq]
    have hQr0 : Q ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hQ0
    have hQr1 : 1 - Q ^ (r + 1) ≠ 0 := one_sub_pow_ne_zero hQ1 (Nat.succ_pos r)
    have hQr_neg : 1 - Q ^ (-((r + 1 : ℕ) : ℤ)) ≠ 0 := by
      rw [zpow_neg, zpow_natCast]; intro hz; apply hQr1
      calc 1 - Q ^ (r + 1) = -(Q ^ (r + 1)) * (1 - (Q ^ (r + 1))⁻¹) := by
            simp only [inv_eq_one_div]; field_simp [hQr0]; ring
        _ = 0 := by rw [hz, mul_zero]
    have hQinv : (1 - Q ^ (-((r + 1 : ℕ) : ℤ)))⁻¹ = -(Q ^ (r + 1) / (1 - Q ^ (r + 1))) := by
      rw [inv_eq_one_div, div_eq_iff hQr_neg, zpow_neg, zpow_natCast, inv_eq_one_div]
      field_simp [hQr0, hQr1]; ring
    have hpf : ∀ k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + -((r + 1 : ℕ) : ℤ))) * (1 - a * Q ^ k)) =
        (1 - Q ^ (-((r + 1 : ℕ) : ℤ)))⁻¹ *
          ((1 - a * Q ^ k)⁻¹ - (1 - a * Q ^ (k + -((r + 1 : ℕ) : ℤ)))⁻¹) := fun k ↦ by
      have h2 := ha_ne (k + -((r + 1 : ℕ) : ℤ)); rw [zpow_add₀ hQ0, ← mul_assoc] at h2
      rw [zpow_add₀ hQ0, ← mul_assoc]; exact partial_frac_one_sub hQr_neg (ha_ne k) h2
    rw [tsum_congr hpf, tsum_mul_left,
      tsum_inv_one_sub_diff hQ0 hQ1 ha0 ha_ne (-((r + 1 : ℕ) : ℤ)),
      hQinv, zpow_neg, zpow_natCast, inv_eq_one_div, div_pow]
    push_cast; field_simp [pow_ne_zero (r + 1) hb0, hQr1]
  symm
  rw [← tsum_mul_left, ← e.tsum_eq]
  change (∑' p : ℤ × ℤ, a * ((b ^ (p.2 + p.1) / (1 - a * Q ^ (p.2 + p.1))) *
      ((Q / b) ^ p.2 / (1 - a * Q ^ p.2)))) = _
  rw [show (fun p : ℤ × ℤ ↦ a * ((b ^ (p.2 + p.1) / (1 - a * Q ^ (p.2 + p.1))) *
      ((Q / b) ^ p.2 / (1 - a * Q ^ p.2)))) =
      (fun p : ℤ × ℤ ↦
        b ^ p.1 * (a * Q ^ p.2 / ((1 - a * Q ^ (p.2 + p.1)) * (1 - a * Q ^ p.2))))
    from funext fun ⟨m, k⟩ ↦ hterm m k]
  rw [he_sum'.tsum_prod, tsum_congr fun _ ↦ tsum_mul_left]
  have hm_nat : Summable fun m : ℕ ↦
      b ^ (m : ℤ) * ∑' k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + (m : ℤ))) * (1 - a * Q ^ k)) :=
    hm_sum.comp_injective Nat.cast_injective
  have hm_neg : Summable fun r : ℕ ↦ b ^ (-(r + 1 : ℤ)) *
      ∑' k : ℤ, a * Q ^ k / ((1 - a * Q ^ (k + -(r + 1 : ℤ))) * (1 - a * Q ^ k)) :=
    hm_sum.comp_injective fun _ _ h ↦ by omega
  rw [tsum_of_nat_of_neg_add_one hm_nat hm_neg, hm_nat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zpow_zero, one_mul, add_zero, ← sq]
  simp_rw [hpos_m, hneg_m, tsum_neg, ← sub_eq_add_neg]

private lemma tsum_succ_mul_pow_eq_div_sq {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' m : ℕ, ((m + 1 : ℂ) * x ^ (m + 1))) = x / (1 - x) ^ 2 := by
  have hs : Summable fun m : ℕ ↦ (m : ℂ) * x ^ m :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hx).summable
  have h := tsum_coe_mul_geometric_of_norm_lt_one hx
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma summable_eisenstein_4_4_i_split_term {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) :
    Summable fun k : ℕ ↦ q ^ (8 * k + r) / (1 - q ^ (8 * k + r)) ^ 2 := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_pos hq (by norm_num)
  have hqr : ‖q ^ r‖ < 1 := norm_pow_lt_one_pos hq hr
  have hden : 0 < 1 - ‖q‖ ^ r := by rw [norm_pow] at hqr; linarith
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 8)) hq8).mul_left
      (‖q‖ ^ r / (1 - ‖q‖ ^ r) ^ 2)) fun k ↦ ?_
  have htri := norm_sub_norm_le (1 : ℂ) (q ^ (8 * k + r))
  rw [norm_one, norm_pow] at htri
  have hle : 1 - ‖q‖ ^ r ≤ ‖1 - q ^ (8 * k + r)‖ := by
    linarith [pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : r ≤ 8 * k + r)]
  rw [norm_div, norm_pow, norm_pow]
  calc ‖q‖ ^ (8 * k + r) / ‖1 - q ^ (8 * k + r)‖ ^ 2
      ≤ ‖q‖ ^ (8 * k + r) / (1 - ‖q‖ ^ r) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden)
          (pow_le_pow_left₀ hden.le hle 2)
    _ = ‖q‖ ^ r / (1 - ‖q‖ ^ r) ^ 2 * ‖q ^ 8‖ ^ k := by
        rw [norm_pow, pow_add, pow_mul]; ring

private lemma tsum_eisenstein_4_4_i_split {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) :
    (∑' k : ℕ, q ^ (8 * k + r) / (1 - q ^ (8 * k + r)) ^ 2) =
      ∑' m : ℕ, ((m + 1 : ℂ) * q ^ (r * (m + 1))) / (1 - q ^ (8 * (m + 1))) := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_pos hq (by norm_num)
  have hs_m : Summable fun m : ℕ ↦ ‖‖(m + 1 : ℂ) * q ^ (m + 1)‖‖ := by
    have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖q‖) (by simpa using hq)).summable
    refine (h0.comp_injective Nat.succ_injective).congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, norm_norm, norm_mul, norm_pow,
      show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast,
      Real.norm_natCast]
  have hs_k : Summable fun k : ℕ ↦ ‖‖(q ^ 8) ^ k‖‖ := by
    simpa [norm_norm, norm_pow] using summable_geometric_of_lt_one (norm_nonneg (q ^ 8)) hq8
  have hjoint : Summable (Function.uncurry fun k m : ℕ ↦
      (m + 1 : ℂ) * (q ^ (8 * k + r)) ^ (m + 1)) := by
    refine Summable.of_norm_bounded
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_mul_of_summable_norm hs_m hs_k))
      fun ⟨k, m⟩ ↦ ?_
    simp only [Function.uncurry_apply_pair, Function.comp_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, norm_mul, norm_pow,
      show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    have hexp : 8 * k + (m + 1) ≤ (8 * k + r) * (m + 1) := by nlinarith
    calc ((m + 1 : ℕ) : ℝ) * (‖q‖ ^ (8 * k + r)) ^ (m + 1)
        = ((m + 1 : ℕ) : ℝ) * ‖q‖ ^ ((8 * k + r) * (m + 1)) := by rw [← pow_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * ‖q‖ ^ (8 * k + (m + 1)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp) (Nat.cast_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) * ‖q‖ ^ (m + 1) * (‖q‖ ^ 8) ^ k := by rw [pow_add, pow_mul]; ring
  have hleft : ∀ k : ℕ, q ^ (8 * k + r) / (1 - q ^ (8 * k + r)) ^ 2 =
      ∑' m : ℕ, (m + 1 : ℂ) * (q ^ (8 * k + r)) ^ (m + 1) := fun k ↦
    (tsum_succ_mul_pow_eq_div_sq (norm_pow_lt_one_pos hq (by omega))).symm
  have hright : ∀ m : ℕ,
      (∑' k : ℕ, (m + 1 : ℂ) * (q ^ (8 * k + r)) ^ (m + 1)) =
        ((m + 1 : ℂ) * q ^ (r * (m + 1))) / (1 - q ^ (8 * (m + 1))) := fun m ↦ by
    have hgeom := tsum_geometric_of_norm_lt_one
      (norm_pow_lt_one_pos hq (n := 8 * (m + 1)) (by positivity))
    calc (∑' k : ℕ, (m + 1 : ℂ) * (q ^ (8 * k + r)) ^ (m + 1))
        = ∑' k : ℕ, ((m + 1 : ℂ) * q ^ (r * (m + 1))) * (q ^ (8 * (m + 1))) ^ k :=
          tsum_congr fun k ↦ by
            rw [← pow_mul, show (8 * k + r) * (m + 1) = r * (m + 1) + 8 * (m + 1) * k by ring,
              pow_add, pow_mul]; ring
      _ = ((m + 1 : ℂ) * q ^ (r * (m + 1))) * ∑' k : ℕ, (q ^ (8 * (m + 1))) ^ k := tsum_mul_left
      _ = ((m + 1 : ℂ) * q ^ (r * (m + 1))) / (1 - q ^ (8 * (m + 1))) := by
          rw [hgeom, div_eq_mul_inv]
  rw [tsum_congr hleft, ← hjoint.tsum_comm, tsum_congr hright]

private lemma summable_eisenstein_4_4_i_term {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) (hr : 1 ≤ r) :
    Summable fun m : ℕ ↦ ((m + 1 : ℂ) * q ^ (r * (m + 1))) / (1 - q ^ (8 * (m + 1))) := by
  have hden_pos : 0 < 1 - ‖q‖ ^ 8 := by
    have h := norm_pow_lt_one_pos hq (n := 8) (by norm_num); rw [norm_pow] at h; linarith
  have hgeom : Summable fun m : ℕ ↦ (1 / (1 - ‖q‖ ^ 8)) * ((m : ℝ) + 1) * ‖q‖ ^ (m + 1) := by
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖q‖) (by simpa using hq)).summable
    refine ((hs.comp_injective Nat.succ_injective).mul_left (1 / (1 - ‖q‖ ^ 8))).congr fun m ↦ ?_
    simp [mul_assoc, mul_comm]
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom).of_norm
  have hden : 1 - ‖q‖ ^ 8 ≤ ‖1 - q ^ (8 * (m + 1))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (8 * (m + 1)))
    rw [norm_one, norm_pow] at htri
    have hpow8 : ‖q‖ ^ (8 * (m + 1)) ≤ ‖q‖ ^ 8 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right 8 (Nat.succ_pos m))
    linarith
  have hm1 : ‖(m + 1 : ℂ)‖ = (m : ℝ) + 1 := by
    rw [show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have hpow : ‖q‖ ^ (r * (m + 1)) ≤ ‖q‖ ^ (m + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left (m + 1) hr)
  rw [norm_div, norm_mul, norm_pow, hm1]
  calc ((m : ℝ) + 1) * ‖q‖ ^ (r * (m + 1)) / ‖1 - q ^ (8 * (m + 1))‖
      ≤ ((m : ℝ) + 1) * ‖q‖ ^ (m + 1) / (1 - ‖q‖ ^ 8) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity)) hden_pos hden
    _ = 1 / (1 - ‖q‖ ^ 8) * ((m : ℝ) + 1) * ‖q‖ ^ (m + 1) := by ring

private lemma eisenstein_4_4_i_q {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' m : ℕ, ((m + 1 : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) +
        q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (q * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 4 *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        (ramanujanPhi q / ramanujanPsi (q ^ 4)) := by
  have hQ0 : q ^ 8 ≠ 0 := pow_ne_zero 8 hq0
  have hQ1 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_pos hq1 (by norm_num)
  have hQb : ‖q ^ 8‖ < ‖q ^ 3‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq1 (by norm_num)
  have hb1 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq1 (by norm_num)
  have ha1 : TauCeti.qPochhammerInf q (q ^ 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hq1
  have ha2 : TauCeti.qPochhammerInf (q ^ 8 / q) (q ^ 8) ≠ 0 := by
    rw [show q ^ 8 / q = q ^ 7 by field_simp [hq0]]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 (norm_pow_lt_one_pos hq1 (by norm_num))
  have hbil := bilateral_sq_sub_lambert_eq_1psi1_mul hQ0 hQ1 hQb hb1 hq0 ha1 ha2
  have hlhs_split : (∑' k : ℤ, q * (q ^ 8) ^ k / (1 - q * (q ^ 8) ^ k) ^ 2) =
      (∑' k : ℕ, q ^ (8 * k + 1) / (1 - q ^ (8 * k + 1)) ^ 2) +
        (∑' r : ℕ, q ^ (8 * r + 7) / (1 - q ^ (8 * r + 7)) ^ 2) := by
    let f : ℤ → ℂ := fun k ↦ q * (q ^ 8) ^ k / (1 - q * (q ^ 8) ^ k) ^ 2
    have hpos_eq : ∀ k : ℕ, q ^ (8 * k + 1) / (1 - q ^ (8 * k + 1)) ^ 2 = f k := fun k ↦ by
      dsimp only [f]; rw [zpow_natCast, ← pow_mul, ← pow_succ']
    have hneg_eq : ∀ r : ℕ, q ^ (8 * r + 7) / (1 - q ^ (8 * r + 7)) ^ 2 = f (-(r + 1 : ℤ)) :=
      fun r ↦ by
        dsimp only [f]
        have hQr : (q ^ 8) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hQ0
        rw [show (-(r + 1 : ℤ)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          show 8 * r + 7 = 8 * (r + 1) - 1 by omega,
          show q ^ (8 * (r + 1) - 1) = (q ^ 8) ^ (r + 1) * q⁻¹ by
            rw [← pow_mul, pow_sub₀ _ hq0 (by omega)]; ring]
        field_simp [hq0, hQr]; ring
    have hpos : Summable fun k : ℕ ↦ f k :=
      (summable_eisenstein_4_4_i_split_term hq1 1 (by norm_num)).congr hpos_eq
    have hneg : Summable fun r : ℕ ↦ f (-(r + 1 : ℤ)) :=
      (summable_eisenstein_4_4_i_split_term hq1 7 (by norm_num)).congr hneg_eq
    rw [(hpos.hasSum.of_nat_of_neg_add_one hneg.hasSum).tsum_eq,
      tsum_congr fun k ↦ (hpos_eq k).symm, tsum_congr fun r ↦ (hneg_eq r).symm]
  have hs1 := summable_eisenstein_4_4_i_term hq1 1 (by norm_num)
  have hs3 := summable_eisenstein_4_4_i_term hq1 3 (by norm_num)
  have hs5 := summable_eisenstein_4_4_i_term hq1 5 (by norm_num)
  have hs7 := summable_eisenstein_4_4_i_term hq1 7 (by norm_num)
  have hlhs_eq : (∑' m : ℕ, ((m + 1 : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) +
        q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (∑' k : ℤ, q * (q ^ 8) ^ k / (1 - q * (q ^ 8) ^ k) ^ 2) -
        (∑' n : ℕ, ((n + 1 : ℂ) * (q ^ 3) ^ (n + 1)) / (1 - (q ^ 8) ^ (n + 1))) -
        (∑' r : ℕ, ((r + 1 : ℂ) * (q ^ 8 / q ^ 3) ^ (r + 1)) / (1 - (q ^ 8) ^ (r + 1))) := by
    rw [hlhs_split, tsum_eisenstein_4_4_i_split hq1 1 (by norm_num),
      tsum_eisenstein_4_4_i_split hq1 7 (by norm_num)]
    have he1 : (∑' n : ℕ, ((n + 1 : ℂ) * (q ^ 3) ^ (n + 1)) / (1 - (q ^ 8) ^ (n + 1))) =
        ∑' m : ℕ, ((m + 1 : ℂ) * q ^ (3 * (m + 1))) / (1 - q ^ (8 * (m + 1))) :=
      tsum_congr fun m ↦ by rw [← pow_mul, ← pow_mul]
    have he2 : (∑' r : ℕ, ((r + 1 : ℂ) * (q ^ 8 / q ^ 3) ^ (r + 1)) / (1 - (q ^ 8) ^ (r + 1))) =
        ∑' m : ℕ, ((m + 1 : ℂ) * q ^ (5 * (m + 1))) / (1 - q ^ (8 * (m + 1))) :=
      tsum_congr fun m ↦ by
        rw [show q ^ 8 / q ^ 3 = q ^ 5 by field_simp [hq0], ← pow_mul, ← pow_mul]
    rw [he1, he2, ← hs1.tsum_add hs7, ← (hs1.add hs7).tsum_sub hs3,
      ← ((hs1.add hs7).sub hs3).tsum_sub hs5]
    exact tsum_congr fun m ↦ by rw [one_mul]; ring
  rw [hlhs_eq, hbil, show q * q ^ 3 = q ^ 4 by ring, show q ^ 8 / q ^ 4 = q ^ 4 by field_simp [hq0],
    show q ^ 8 / q = q ^ 7 by field_simp [hq0], show q ^ 8 / q ^ 3 = q ^ 5 by field_simp [hq0],
    show q * q ^ 5 = q ^ 6 by ring, show q ^ 8 / q ^ 6 = q ^ 2 by field_simp [hq0],
    show q ^ 8 / q ^ 5 = q ^ 3 by field_simp [hq0]]
  have hphi : ramanujanPhi q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf
      (by rw [← sq]; exact norm_pow_lt_one_pos hq1 (n := 2) (by norm_num)),
      show q * q = q ^ 2 by ring]; ring
  have hnegq : TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) := by
    rw [mul_comm, ← QCalculus.qPochhammerInf_sq_eq_mul_neg q
      (norm_pow_lt_one_pos hq1 (n := 2) (by norm_num)), show (q ^ 2) ^ 2 = q ^ 4 by ring]
  have hpsi4 : ramanujanPsi (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) / TauCeti.qPochhammerInf (q ^ 4) (q ^ 8) := by
    rw [ramanujanPsi_eq_qPochhammerInf (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num)),
      show (q ^ 4) ^ 2 = q ^ 8 by ring]
  have hev_2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2)
    (norm_pow_lt_one_pos hq1 (n := 2) (by norm_num))
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hev_2
  have hev_4 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 4)
    (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 4 * q ^ 4 = q ^ 8 by ring] at hev_4
  have hev_24 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2)
    (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 2 * q ^ 4 = q ^ 6 by ring] at hev_24
  have hev_12 := QCalculus.qPochhammerInf_eq_mul_even_odd q
    (norm_pow_lt_one_pos hq1 (n := 2) (by norm_num))
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q * q ^ 2 = q ^ 3 by ring] at hev_12
  have hev_14 := QCalculus.qPochhammerInf_eq_mul_even_odd q
    (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q * q ^ 4 = q ^ 5 by ring] at hev_14
  have hev_34 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3)
    (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 3 * q ^ 4 = q ^ 7 by ring] at hev_34
  have h12_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_pos hq1 (by norm_num)) hq1
  have hnegq_eq : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) / TauCeti.qPochhammerInf q (q ^ 2) :=
    eq_div_of_mul_eq h12_ne hnegq
  have hnz (a : ℕ) (ha : 0 < a := by decide) :=
    qPochhammerInf_pow_ne_zero hq1 (a := a) (k := 8) ha (by decide)
  rw [hphi, hnegq_eq, hpsi4, hev_2, hev_4, hev_24, hev_12, hev_14, hev_34]
  field_simp [hq0, ha1, hnz 2, hnz 3, hnz 4, hnz 5, hnz 6, hnz 7, hnz 8]

/-- Chaudhary--Vanitha (2025) Theorem 3.3 `(i)`: linear-weighted level-eight Eisenstein evaluation
in terms of $H_{\mathrm{sq}}(\exp(\pi i \tau))^{-1} + H_{\mathrm{sq}}(\exp(\pi i \tau))$ on the
upper half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem chaudharyVanitha_3_3_i {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ; let qHalf := cexp (π * I * τ)
    (∑' m : ℕ, ((m + 1 : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) +
        q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta (8 * τ) ^ 4 * ModularForm.eta (4 * τ) ^ 2 /
          ModularForm.eta (2 * τ) ^ 2) *
        ((ramanujanH_sq qHalf)⁻¹ + ramanujanH_sq qHalf) := by
  intro q qHalf
  have hq0 : q ≠ 0 := qParam_ne_zero τ; have hq1 : ‖q‖ < 1 := qParam_pos_im hτ
  have hs0 : 0 < ‖qHalf‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hs1 : ‖qHalf‖ < 1 := norm_exp_pi_I_lt_one hτ
  have hsq : qHalf ^ 2 = q := by
    dsimp only [qHalf, q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hadd := ramanujanH_inv_add_self_sq hs0 hs1
  rw [hsq, show qHalf ^ 8 = (qHalf ^ 2) ^ 4 by ring, hsq] at hadd
  have h8 := eta_nat_mul hτ (k := 8) (by norm_num); have h4 := eta_nat_mul hτ (k := 4) (by norm_num)
  have h2 := eta_nat_mul hτ (k := 2) (by norm_num); norm_num only at h8 h4 h2
  change ModularForm.eta (8 * τ) = _ * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) at h8
  change ModularForm.eta (4 * τ) = _ * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) at h4
  change ModularForm.eta (2 * τ) = _ * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) at h2
  set u := cexp (π * I * τ / 12); have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hq_u : q = u ^ 24 := by
    dsimp only [q, u]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hhalf_u : qHalf = u ^ 12 := by
    dsimp only [qHalf, u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h_eta : ModularForm.eta (8 * τ) ^ 4 * ModularForm.eta (4 * τ) ^ 2 /
        (ModularForm.eta (2 * τ) ^ 2 * qHalf) =
      q * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 4 *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
    rw [h8, h4, h2, hhalf_u]
    have hpow : (u ^ 8) ^ 4 * (u ^ 4) ^ 2 / ((u ^ 2) ^ 2 * u ^ 12) = q := by
      rw [hq_u]; field_simp [hu0]
    rw [← hpow]
    field_simp [hu0, qPochhammerInf_pow_ne_zero hq1 (a := 2) (k := 2) (by norm_num) (by norm_num)]
  rw [hadd, eisenstein_4_4_i_q hq0 hq1, ← h_eta]; ring

/-- Linear-weighted level-eight Eisenstein identity (Theorem 4.4 `(i)`) on the upper half-plane
$\mathrm{Im}(\tau) > 0$, using the canonical half-power $q^{1/2} = \exp(\pi i \tau)$ and deduced
from `chaudharyVanitha_3_3_i` via `\eqref{H+H}`. -/
theorem eisenstein_4_4_i {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' m : ℕ, ((m + 1 : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) +
        q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta (8 * τ) ^ 4 * ModularForm.eta (4 * τ) ^ 2 / ModularForm.eta (2 * τ) ^ 2) *
        (ramanujanPhi q / (cexp (π * I * τ) * ramanujanPsi (q ^ 4))) := by
  intro q
  have hsq : cexp (π * I * τ) ^ 2 = q := by
    dsimp only [q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hadd := ramanujanH_inv_add_self_sq
    (norm_pos_iff.mpr (Complex.exp_ne_zero (π * I * τ))) (norm_exp_pi_I_lt_one hτ)
  rw [hsq, show cexp (π * I * τ) ^ 8 = (cexp (π * I * τ) ^ 2) ^ 4 by ring, hsq] at hadd
  rw [chaudharyVanitha_3_3_i hτ]; exact congrArg (_ * ·) hadd

/-- Branch-selected `cpow` form of `eisenstein_4_4_i` under $q^{1/2} = \exp(\pi i \tau)$. -/
theorem eisenstein_4_4_i_cpow {τ : ℂ} (hτ : 0 < τ.im)
    (hbranch : qParam τ ^ (1 / 2 : ℂ) = cexp (π * I * τ)) :
    let q := qParam τ
    (∑' m : ℕ, ((m + 1 : ℂ) *
        (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
        (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta (8 * τ) ^ 4 * ModularForm.eta (4 * τ) ^ 2 / ModularForm.eta (2 * τ) ^ 2) *
        (ramanujanPhi q / (q ^ (1 / 2 : ℂ) * ramanujanPsi (q ^ 4))) := by
  intro q; rw [hbranch]; exact eisenstein_4_4_i hτ

/-- Unconditional principal-strip `cpow` form of `eisenstein_4_4_i` on the fundamental vertical
strip $\mathrm{Im}(\tau) > 0$, $-1 / 2 < \mathrm{Re}(\tau) \le 1 / 2$. -/
theorem eisenstein_4_4_i_cpow_of_re_mem {τ : ℂ} (hτ : 0 < τ.im) (hgt : -1 / 2 < τ.re)
    (hle : τ.re ≤ 1 / 2) :
    let q := qParam τ
    (∑' m : ℕ, ((m + 1 : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) +
        q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta (8 * τ) ^ 4 * ModularForm.eta (4 * τ) ^ 2 /
          ModularForm.eta (2 * τ) ^ 2) *
        (ramanujanPhi q / (q ^ (1 / 2 : ℂ) * ramanujanPsi (q ^ 4))) :=
  eisenstein_4_4_i_cpow hτ (qParam_cpow_half_of_re_mem hgt hle)

end Theorem44i

/-! ### Theorem 4.4 (ii): Legendre-twisted level-eight Eisenstein identity -/

section Theorem44ii

private lemma legendreSym_three_mod (m : ℕ) :
    (legendreSym 3 (3 * m + 1 : ℕ) : ℂ) = 1 ∧
      (legendreSym 3 (3 * m + 2 : ℕ) : ℂ) = -1 ∧
      (legendreSym 3 (3 * m + 3 : ℕ) : ℂ) = 0 := by
  have h1 : legendreSym 3 (3 * m + 1 : ℕ) = 1 := by
    rw [legendreSym.mod]; push_cast
    rw [show ((3 : ℤ) * m + 1) % 3 = 1 by omega, legendreSym.at_one]
  have h2 : legendreSym 3 (3 * m + 2 : ℕ) = -1 := by
    rw [legendreSym.mod]; push_cast
    rw [show ((3 : ℤ) * m + 2) % 3 = 2 by omega]
    exact (legendreSym.eq_neg_one_iff 3).mpr (by decide)
  have h3 : legendreSym 3 (3 * m + 3 : ℕ) = 0 := by
    rw [legendreSym.eq_zero_iff]; push_cast
    rw [show (3 * (m : ZMod 3) + 3) = (3 : ZMod 3) * (m + 1) by ring,
      show (3 : ZMod 3) = 0 by decide, zero_mul]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

private lemma eisenstein_4_4_ii_eq_bilateral {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) *
        (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
        (1 - q ^ (8 * (m + 1)))) =
      (∑' k : ℤ, q ^ (3 * k + 1) / (1 - q ^ (24 * k + 8))) -
        (∑' k : ℤ, q ^ (9 * k + 3) / (1 - q ^ (24 * k + 8))) -
        (∑' k : ℤ, q ^ (15 * k + 5) / (1 - q ^ (24 * k + 8))) +
        (∑' k : ℤ, q ^ (21 * k + 7) / (1 - q ^ (24 * k + 8))) := by
  have hs := (summable_norm_eisenstein_4_4_ii hq1).of_norm
  let g : ℕ → ℂ := fun m ↦ ((legendreSym 3 (m + 1 : ℕ) : ℂ) *
    (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
    (1 - q ^ (8 * (m + 1)))
  let e3 : ℕ × Fin 3 ≃ ℕ :=
    { toFun := fun p ↦ p.1 * 3 + p.2.1
      invFun := fun n ↦ (n / 3, ⟨n % 3, Nat.mod_lt n (by decide)⟩)
      left_inv := fun ⟨m, r, hr⟩ ↦
        Prod.ext (by dsimp only; omega) (Fin.ext (by dsimp only; omega))
      right_inv := fun n ↦ by dsimp only; omega }
  have he3 : Summable (g ∘ e3) := (e3.summable_iff).mpr hs
  have hblk : (∑' m : ℕ, g m) = ∑' m : ℕ, ∑ r : Fin 3, g (m * 3 + r.1) := by
    rw [← e3.tsum_eq g]; change (∑' p : ℕ × Fin 3, (g ∘ e3) p) = _
    rw [he3.tsum_prod]; exact tsum_congr fun m ↦ tsum_fintype _
  dsimp only [g] at hblk
  have hsum3 : ∀ m : ℕ, (∑ r : Fin 3, ((legendreSym 3 (m * 3 + r + 1 : ℕ) : ℂ) *
        (q ^ (m * 3 + r + 1) - q ^ (3 * (m * 3 + r + 1)) -
          q ^ (5 * (m * 3 + r + 1)) + q ^ (7 * (m * 3 + r + 1)))) /
        (1 - q ^ (8 * (m * 3 + r + 1)))) =
      (q ^ (3 * m + 1) - q ^ (9 * m + 3) - q ^ (15 * m + 5) + q ^ (21 * m + 7)) /
          (1 - q ^ (24 * m + 8)) -
        (q ^ (3 * m + 2) - q ^ (9 * m + 6) - q ^ (15 * m + 10) + q ^ (21 * m + 14)) /
          (1 - q ^ (24 * m + 16)) := fun m ↦ by
    obtain ⟨hl1, hl2, hl3⟩ := legendreSym_three_mod m
    rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show m * 3 + 2 + 1 = 3 * m + 3 by omega, show m * 3 + 1 + 1 = 3 * m + 2 by omega,
      show m * 3 + 0 + 1 = 3 * m + 1 by omega, hl1, hl2, hl3]
    rw [show 3 * (3 * m + 1) = 9 * m + 3 by ring, show 5 * (3 * m + 1) = 15 * m + 5 by ring,
      show 7 * (3 * m + 1) = 21 * m + 7 by ring, show 8 * (3 * m + 1) = 24 * m + 8 by ring,
      show 3 * (3 * m + 2) = 9 * m + 6 by ring, show 5 * (3 * m + 2) = 15 * m + 10 by ring,
      show 7 * (3 * m + 2) = 21 * m + 14 by ring, show 8 * (3 * m + 2) = 24 * m + 16 by ring]
    ring
  simp_rw [hsum3] at hblk
  have hd : ∀ k : ℤ, q ^ (8 : ℤ) ≠ (q ^ (24 : ℤ)) ^ k :=
    zpow_ne_zpow_pow_of_not_dvd hq0 hq1 (by norm_num)
  have h1 := (summable_norm_ramanujan_1psi1_pow hq0 hq1 (a := 3) (b := 1) (c := 24) (d := 8)
    (by norm_num) (by norm_num) hd).of_norm
  have h2 := (summable_norm_ramanujan_1psi1_pow hq0 hq1 (a := 9) (b := 3) (c := 24) (d := 8)
    (by norm_num) (by norm_num) hd).of_norm
  have h3 := (summable_norm_ramanujan_1psi1_pow hq0 hq1 (a := 15) (b := 5) (c := 24) (d := 8)
    (by norm_num) (by norm_num) hd).of_norm
  have h4 := (summable_norm_ramanujan_1psi1_pow hq0 hq1 (a := 21) (b := 7) (c := 24) (d := 8)
    (by norm_num) (by norm_num) hd).of_norm
  let fbil : ℤ → ℂ := fun k ↦
    (q ^ (3 * k + 1) - q ^ (9 * k + 3) - q ^ (15 * k + 5) + q ^ (21 * k + 7)) /
      (1 - q ^ (24 * k + 8))
  have hbil : Summable fbil :=
    (((h1.sub h2).sub h3).add h4).congr fun k ↦ by dsimp only [fbil]; ring
  have hpos_b : Summable fun m : ℕ ↦ fbil m := hbil.comp_injective Nat.cast_injective
  have hneg_b : Summable fun r : ℕ ↦ fbil (-(r + 1 : ℤ)) :=
    hbil.comp_injective fun _ _ h ↦ by omega
  have hbil_split : (∑' k : ℤ, fbil k) = (∑' m : ℕ, fbil m) + ∑' r : ℕ, fbil (-(r + 1 : ℤ)) :=
    (hpos_b.hasSum.of_nat_of_neg_add_one hneg_b.hasSum).tsum_eq
  have hnat_eq : (fun m : ℕ ↦ fbil m) =
      fun m : ℕ ↦ (q ^ (3 * m + 1) - q ^ (9 * m + 3) - q ^ (15 * m + 5) + q ^ (21 * m + 7)) /
        (1 - q ^ (24 * m + 8)) := funext fun m ↦ by
    dsimp only [fbil]
    simp only [← zpow_natCast q (3 * m + 1), ← zpow_natCast q (9 * m + 3),
      ← zpow_natCast q (15 * m + 5), ← zpow_natCast q (21 * m + 7),
      ← zpow_natCast q (24 * m + 8), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hneg_eq : (fun r : ℕ ↦ fbil (-(r + 1 : ℤ))) =
      fun r : ℕ ↦ -((q ^ (3 * r + 2) - q ^ (9 * r + 6) - q ^ (15 * r + 10) +
        q ^ (21 * r + 14)) / (1 - q ^ (24 * r + 16))) := funext fun r ↦ by
    dsimp only [fbil]
    rw [show (-(r + 1 : ℤ)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring]
    have hE : q ^ (24 * r + 16) ≠ 0 := pow_ne_zero _ hq0
    have hp1 : q ^ (3 * -((r + 1 : ℕ) : ℤ) + 1) * q ^ (24 * r + 16) = q ^ (21 * r + 14) := by
      rw [← zpow_natCast q (24 * r + 16), ← zpow_add₀ hq0, ← zpow_natCast q (21 * r + 14)]
      congr 1; push_cast; ring
    have hp2 : q ^ (9 * -((r + 1 : ℕ) : ℤ) + 3) * q ^ (24 * r + 16) = q ^ (15 * r + 10) := by
      rw [← zpow_natCast q (24 * r + 16), ← zpow_add₀ hq0, ← zpow_natCast q (15 * r + 10)]
      congr 1; push_cast; ring
    have hp3 : q ^ (15 * -((r + 1 : ℕ) : ℤ) + 5) * q ^ (24 * r + 16) = q ^ (9 * r + 6) := by
      rw [← zpow_natCast q (24 * r + 16), ← zpow_add₀ hq0, ← zpow_natCast q (9 * r + 6)]
      congr 1; push_cast; ring
    have hp4 : q ^ (21 * -((r + 1 : ℕ) : ℤ) + 7) * q ^ (24 * r + 16) = q ^ (3 * r + 2) := by
      rw [← zpow_natCast q (24 * r + 16), ← zpow_add₀ hq0, ← zpow_natCast q (3 * r + 2)]
      congr 1; push_cast; ring
    have hden : (1 - q ^ (24 * -((r + 1 : ℕ) : ℤ) + 8)) * q ^ (24 * r + 16) =
        -(1 - q ^ (24 * r + 16)) := by
      rw [sub_mul, one_mul, ← zpow_natCast q (24 * r + 16), ← zpow_add₀ hq0,
        show 24 * -((r + 1 : ℕ) : ℤ) + 8 + ((24 * r + 16 : ℕ) : ℤ) = 0 by push_cast; ring,
        zpow_zero]; ring
    rw [← mul_div_mul_right _ _ hE, hden, add_mul, sub_mul, sub_mul, hp1, hp2, hp3, hp4, div_neg]
    congr 2; ring
  have hsum_pos : Summable fun m : ℕ ↦
      (q ^ (3 * m + 1) - q ^ (9 * m + 3) - q ^ (15 * m + 5) + q ^ (21 * m + 7)) /
        (1 - q ^ (24 * m + 8)) := by rwa [← hnat_eq]
  have hsum_neg : Summable fun r : ℕ ↦
      (q ^ (3 * r + 2) - q ^ (9 * r + 6) - q ^ (15 * r + 10) + q ^ (21 * r + 14)) /
        (1 - q ^ (24 * r + 16)) := by
    have h := hneg_b; rw [hneg_eq] at h; exact h.neg.congr fun _ ↦ neg_neg _
  rw [hblk, hsum_pos.tsum_sub hsum_neg, sub_eq_add_neg, ← tsum_neg, ← hnat_eq, ← hneg_eq,
    ← hbil_split]
  dsimp only [fbil]
  rw [← h1.tsum_sub h2, ← (h1.sub h2).tsum_sub h3, ← ((h1.sub h2).sub h3).tsum_add h4]
  exact tsum_congr fun k ↦ by ring

private lemma ramanujanF_neg_pow_two_eq {q : ℂ} (hq1 : ‖q‖ < 1) {a b : ℕ} (hab : 0 < a + b) :
    Summable fun j : ℤ ↦ ‖(-(q ^ a)) ^ (j * (j + 1) / 2) * (-(q ^ b)) ^ (j * (j - 1) / 2)‖ :=
  summable_norm_ramanujanF (by
    rw [neg_mul_neg, ← pow_add]; exact norm_pow_lt_one_pos hq1 hab)

private lemma ramanujanF_prod_tsum_24 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (s a₁ c₁ a₂ c₂ : ℕ) (d₁ d₂ : ℤ) (h₁ : a₁ + c₁ = 24) (h₂ : a₂ + c₂ = 24)
    (hd₁ : 12 - (a₁ : ℤ) = d₁) (hd₂ : 12 - (a₂ : ℤ) = d₂) :
    q ^ s * ramanujanF (-(q ^ a₁)) (-(q ^ c₁)) * ramanujanF (-(q ^ a₂)) (-(q ^ c₂)) =
      ∑' kl : ℤ × ℤ, (-1 : ℂ) ^ (kl.1 + kl.2) *
        q ^ ((s : ℤ) + (12 * kl.1 ^ 2 - d₁ * kl.1) + (12 * kl.2 ^ 2 - d₂ * kl.2)) := by
  have htri (a c : ℕ) (d : ℤ) (hac : a + c = 24) (hd : 12 - (a : ℤ) = d) (j : ℤ) :
      (-(q ^ a)) ^ (j * (j + 1) / 2) * (-(q ^ c)) ^ (j * (j - 1) / 2) =
        (-1 : ℂ) ^ j * q ^ (12 * j ^ 2 - d * j) := by
    rw [neg_zpow_mul_neg_zpow, ← zpow_natCast q a, ← zpow_natCast q c, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hq0]
    congr 2
    have ht1 := Int.mul_ediv_cancel' (two_dvd_mul_add_one j)
    have ht2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd
    have hac' : (a : ℤ) + (c : ℤ) = 24 := by exact_mod_cast hac
    have h0 : 2 * ((a : ℤ) * (j * (j + 1) / 2) + (c : ℤ) * (j * (j - 1) / 2) -
        (12 * j ^ 2 - d * j)) = 0 := by
      linear_combination (a : ℤ) * ht1 + (c : ℤ) * ht2 + j ^ 2 * hac' - j * hac' - 2 * j * hd
    omega
  have hm1 := ramanujanF_neg_pow_two_eq hq1 (a := a₁) (b := c₁) (by omega)
  have hm2 := ramanujanF_neg_pow_two_eq hq1 (a := a₂) (b := c₂) (by omega)
  rw [mul_assoc, ramanujanF_def, ramanujanF_def, tsum_mul_tsum_of_summable_norm hm1 hm2,
    ← tsum_mul_left]
  refine tsum_congr fun ⟨k, l⟩ ↦ ?_
  dsimp only
  rw [htri a₁ c₁ d₁ h₁ hd₁ k, htri a₂ c₂ d₂ h₂ hd₂ l, ← zpow_natCast q s]
  calc q ^ (s : ℤ) * ((-1 : ℂ) ^ k * q ^ (12 * k ^ 2 - d₁ * k) *
          ((-1 : ℂ) ^ l * q ^ (12 * l ^ 2 - d₂ * l)))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ l) *
          (q ^ (s : ℤ) * q ^ (12 * k ^ 2 - d₁ * k) * q ^ (12 * l ^ 2 - d₂ * l)) := by ring
    _ = (-1 : ℂ) ^ (k + l) *
          q ^ ((s : ℤ) + (12 * k ^ 2 - d₁ * k) + (12 * l ^ 2 - d₂ * l)) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ hq0, ← zpow_add₀ hq0]

private def theta44iiFwd : Fin 4 × ℤ × ℤ → ℤ × ℤ
  | (⟨0, _⟩, k, l) => (2 * (k - l), k + l)
  | (⟨1, _⟩, k, l) => (1 - 2 * (k + l), l - k)
  | (⟨2, _⟩, k, l) => (2 * (k + l) - 1, k - l)
  | (⟨_, _⟩, k, l) => (2 * (l - k), 1 - k - l)

private def theta44iiBwd : ℤ × ℤ → Fin 4 × ℤ × ℤ := fun (m, n) ↦
  if (m + 2 * n) % 4 = 0 then (⟨0, by decide⟩, (m + 2 * n) / 4, (2 * n - m) / 4)
  else if (m + 2 * n) % 4 = 1 then
    (⟨1, by decide⟩, (1 - (m + 2 * n)) / 4, (1 - (m - 2 * n)) / 4)
  else if (m + 2 * n) % 4 = 3 then (⟨2, by decide⟩, (m + 2 * n + 1) / 4, (m - 2 * n + 1) / 4)
  else (⟨3, by decide⟩, (2 - (m + 2 * n)) / 4, (m - 2 * n + 2) / 4)

private lemma theta44iiFwd_zero (h : 0 < 4) (k l : ℤ) :
    theta44iiFwd (⟨0, h⟩, k, l) = (2 * (k - l), k + l) := rfl
private lemma theta44iiFwd_one (h : 1 < 4) (k l : ℤ) :
    theta44iiFwd (⟨1, h⟩, k, l) = (1 - 2 * (k + l), l - k) := rfl
private lemma theta44iiFwd_two (h : 2 < 4) (k l : ℤ) :
    theta44iiFwd (⟨2, h⟩, k, l) = (2 * (k + l) - 1, k - l) := rfl
private lemma theta44iiFwd_three (h : 3 < 4) (k l : ℤ) :
    theta44iiFwd (⟨3, h⟩, k, l) = (2 * (l - k), 1 - k - l) := rfl

private lemma theta44iiBwd_apply (m n : ℤ) : theta44iiBwd (m, n) =
    if (m + 2 * n) % 4 = 0 then (⟨0, by decide⟩, (m + 2 * n) / 4, (2 * n - m) / 4)
    else if (m + 2 * n) % 4 = 1 then
      (⟨1, by decide⟩, (1 - (m + 2 * n)) / 4, (1 - (m - 2 * n)) / 4)
    else if (m + 2 * n) % 4 = 3 then (⟨2, by decide⟩, (m + 2 * n + 1) / 4, (m - 2 * n + 1) / 4)
    else (⟨3, by decide⟩, (2 - (m + 2 * n)) / 4, (m - 2 * n + 2) / 4) := rfl

private lemma theta44ii_left_inv : Function.LeftInverse theta44iiBwd theta44iiFwd := by
  rintro ⟨⟨i, hi⟩, k, l⟩
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · rw [theta44iiFwd_zero, theta44iiBwd_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (by omega) (by omega))
  · rw [theta44iiFwd_one, theta44iiBwd_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (by omega) (by omega))
  · rw [theta44iiFwd_two, theta44iiBwd_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (by omega) (by omega))
  · rw [theta44iiFwd_three, theta44iiBwd_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (by omega) (by omega))

private lemma theta44ii_right_inv : Function.RightInverse theta44iiBwd theta44iiFwd := by
  rintro ⟨m, n⟩; rw [theta44iiBwd_apply]; split_ifs
  · rw [theta44iiFwd_zero]; exact congrArg₂ Prod.mk (by omega) (by omega)
  · rw [theta44iiFwd_one]; exact congrArg₂ Prod.mk (by omega) (by omega)
  · rw [theta44iiFwd_two]; exact congrArg₂ Prod.mk (by omega) (by omega)
  · rw [theta44iiFwd_three]; exact congrArg₂ Prod.mk (by omega) (by omega)

private def theta44iiEquiv : Fin 4 × ℤ × ℤ ≃ ℤ × ℤ :=
  ⟨theta44iiFwd, theta44iiBwd, theta44ii_left_inv, theta44ii_right_inv⟩

private lemma theta44iiEquiv_zero (k l : ℤ) : theta44iiEquiv (0, k, l) = (2 * (k - l), k + l) := rfl
private lemma theta44iiEquiv_one (k l : ℤ) :
    theta44iiEquiv (1, k, l) = (1 - 2 * (k + l), l - k) := rfl
private lemma theta44iiEquiv_two (k l : ℤ) :
    theta44iiEquiv (2, k, l) = (2 * (k + l) - 1, k - l) := rfl
private lemma theta44iiEquiv_three (k l : ℤ) :
    theta44iiEquiv (3, k, l) = (2 * (l - k), 1 - k - l) := rfl

private noncomputable def theta44iiRhsTerm (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  q * ((-q) ^ (p.1 * (p.1 + 1) / 2) * (-(q ^ 2)) ^ (p.1 * (p.1 - 1) / 2)) *
    ((-(q ^ 4)) ^ (p.2 * (p.2 + 1) / 2) * (-(q ^ 8)) ^ (p.2 * (p.2 - 1) / 2))

private lemma theta44iiRhsTerm_eval {q : ℂ} (hq0 : q ≠ 0) (m n : ℤ) :
    theta44iiRhsTerm q (m, n) =
      (-1 : ℂ) ^ (m + n) * q ^ (1 + (3 * m ^ 2 - m) / 2 + (6 * n ^ 2 - 2 * n)) := by
  have hm_e : m * (m + 1) / 2 + ((2 : ℕ) : ℤ) * (m * (m - 1) / 2) = (3 * m ^ 2 - m) / 2 := by
    have hdiv : 2 ∣ 3 * m ^ 2 - m := by
      rw [show 3 * m ^ 2 - m = 2 * m ^ 2 + m * (m - 1) by ring]
      exact dvd_add (dvd_mul_right 2 _) (Int.even_mul_pred_self m).two_dvd
    push_cast; linarith [Int.mul_ediv_cancel' (two_dvd_mul_add_one m),
      Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd, Int.mul_ediv_cancel' hdiv]
  have hn_e : ((4 : ℕ) : ℤ) * (n * (n + 1) / 2) + ((8 : ℕ) : ℤ) * (n * (n - 1) / 2) =
      6 * n ^ 2 - 2 * n := by
    push_cast; linarith [Int.mul_ediv_cancel' (two_dvd_mul_add_one n),
      Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd]
  dsimp only [theta44iiRhsTerm]
  rw [neg_zpow_mul_neg_zpow, neg_zpow_mul_neg_zpow, ← zpow_natCast q 2, ← zpow_natCast q 4,
    ← zpow_natCast q 8, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
    hm_e, hn_e]
  calc q * ((-1 : ℂ) ^ m * q ^ ((3 * m ^ 2 - m) / 2)) * ((-1 : ℂ) ^ n * q ^ (6 * n ^ 2 - 2 * n))
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) *
          (q ^ (1 : ℤ) * q ^ ((3 * m ^ 2 - m) / 2) * q ^ (6 * n ^ 2 - 2 * n)) := by
        rw [zpow_one]; ring
    _ = (-1 : ℂ) ^ (m + n) * q ^ (1 + (3 * m ^ 2 - m) / 2 + (6 * n ^ 2 - 2 * n)) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ hq0, ← zpow_add₀ hq0]

private lemma theta_4_4_ii_bilinear {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    q * ramanujanF (-(q ^ 9)) (-(q ^ 15)) * ramanujanF (-(q ^ 11)) (-(q ^ 13)) -
        q ^ 2 * ramanujanF (-(q ^ 9)) (-(q ^ 15)) * ramanujanF (-(q ^ 5)) (-(q ^ 19)) -
        q ^ 3 * ramanujanF (-(q ^ 3)) (-(q ^ 21)) * ramanujanF (-(q ^ 7)) (-(q ^ 17)) -
        q ^ 5 * ramanujanF (-(q ^ 3)) (-(q ^ 21)) * ramanujanF (-q) (-(q ^ 23)) =
      q * ramanujanF (-q) (-(q ^ 2)) * ramanujanF (-(q ^ 4)) (-(q ^ 8)) := by
  have h_12 := summable_norm_ramanujanF (γ := -q) (δ := -(q ^ 2)) (by
    rw [neg_mul_neg, ← pow_succ']; exact norm_pow_lt_one_pos hq1 (by norm_num))
  have h_48 := summable_norm_ramanujanF (γ := -(q ^ 4)) (δ := -(q ^ 8)) (by
    rw [neg_mul_neg, ← pow_add]; exact norm_pow_lt_one_pos hq1 (by norm_num))
  have hrhs_sum : Summable (theta44iiRhsTerm q) :=
    ((summable_mul_of_summable_norm h_12 h_48).mul_left q).congr fun p ↦ by
      dsimp only [theta44iiRhsTerm]; ring
  have hrhs_eq : q * ramanujanF (-q) (-(q ^ 2)) * ramanujanF (-(q ^ 4)) (-(q ^ 8)) =
      ∑' p : ℤ × ℤ, theta44iiRhsTerm q p := by
    rw [mul_assoc, ramanujanF_def, ramanujanF_def,
      tsum_mul_tsum_of_summable_norm h_12 h_48, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by dsimp only [theta44iiRhsTerm]; ring
  have he_sum : Summable (theta44iiRhsTerm q ∘ theta44iiEquiv) :=
    (theta44iiEquiv.summable_iff).mpr hrhs_sum
  have hpiece : (∑' p : ℤ × ℤ, theta44iiRhsTerm q p) =
      (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (0, kl))) +
        (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (1, kl))) +
        (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (2, kl))) +
        (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (3, kl))) := by
    rw [← theta44iiEquiv.tsum_eq (theta44iiRhsTerm q)]
    change (∑' c : Fin 4 × ℤ × ℤ, (theta44iiRhsTerm q ∘ theta44iiEquiv) c) = _
    rw [he_sum.tsum_prod, tsum_fintype, Fin.sum_univ_four]; rfl
  have hsgn_par : ∀ a b : ℤ, (-1 : ℂ) ^ (2 * a + b) = (-1 : ℂ) ^ b := fun a b ↦ by
    rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      one_mul]
  have hp0 : (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (0, kl))) =
      q * ramanujanF (-(q ^ 9)) (-(q ^ 15)) * ramanujanF (-(q ^ 11)) (-(q ^ 13)) := by
    have ht := ramanujanF_prod_tsum_24 hq0 hq1 1 9 15 11 13 3 1 rfl rfl rfl rfl
    rw [pow_one] at ht; rw [ht]
    refine tsum_congr fun ⟨k, l⟩ ↦ ?_
    dsimp only; rw [theta44iiEquiv_zero, theta44iiRhsTerm_eval hq0]
    have hq_exp : 1 + (3 * (2 * (k - l)) ^ 2 - 2 * (k - l)) / 2 +
          (6 * (k + l) ^ 2 - 2 * (k + l)) =
        ((1 : ℕ) : ℤ) + (12 * k ^ 2 - 3 * k) + (12 * l ^ 2 - 1 * l) := by
      rw [show 3 * (2 * (k - l)) ^ 2 - 2 * (k - l) = 2 * (6 * (k - l) ^ 2 - (k - l)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring
    rw [hq_exp, hsgn_par]
  have hp1 : (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (1, kl))) =
      -(q ^ 2 * ramanujanF (-(q ^ 9)) (-(q ^ 15)) * ramanujanF (-(q ^ 5)) (-(q ^ 19))) := by
    rw [ramanujanF_prod_tsum_24 hq0 hq1 2 9 15 5 19 3 7 rfl rfl rfl rfl, ← tsum_neg]
    refine tsum_congr fun ⟨k, l⟩ ↦ ?_
    dsimp only; rw [theta44iiEquiv_one, theta44iiRhsTerm_eval hq0]
    have hq_exp : 1 + (3 * (1 - 2 * (k + l)) ^ 2 - (1 - 2 * (k + l))) / 2 +
          (6 * (l - k) ^ 2 - 2 * (l - k)) =
        ((2 : ℕ) : ℤ) + (12 * k ^ 2 - 3 * k) + (12 * l ^ 2 - 7 * l) := by
      rw [show 3 * (1 - 2 * (k + l)) ^ 2 - (1 - 2 * (k + l)) =
          2 * (6 * (k + l) ^ 2 - 5 * (k + l) + 1) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring
    have hsgn : (-1 : ℂ) ^ (1 - 2 * (k + l) + (l - k)) = -((-1 : ℂ) ^ (k + l)) := by
      rw [show 1 - 2 * (k + l) + (l - k) = 2 * (-2 * k - l) + (1 + (k + l)) by ring,
        hsgn_par, zpow_add₀ (by norm_num), zpow_one]; ring
    rw [hq_exp, hsgn, neg_mul]
  have hp2 : (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (2, kl))) =
      -(q ^ 3 * ramanujanF (-(q ^ 3)) (-(q ^ 21)) * ramanujanF (-(q ^ 7)) (-(q ^ 17))) := by
    rw [ramanujanF_prod_tsum_24 hq0 hq1 3 3 21 7 17 9 5 rfl rfl rfl rfl, ← tsum_neg]
    refine tsum_congr fun ⟨k, l⟩ ↦ ?_
    dsimp only; rw [theta44iiEquiv_two, theta44iiRhsTerm_eval hq0]
    have hq_exp : 1 + (3 * (2 * (k + l) - 1) ^ 2 - (2 * (k + l) - 1)) / 2 +
          (6 * (k - l) ^ 2 - 2 * (k - l)) =
        ((3 : ℕ) : ℤ) + (12 * k ^ 2 - 9 * k) + (12 * l ^ 2 - 5 * l) := by
      rw [show 3 * (2 * (k + l) - 1) ^ 2 - (2 * (k + l) - 1) =
          2 * (6 * (k + l) ^ 2 - 7 * (k + l) + 2) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring
    have hsgn : (-1 : ℂ) ^ (2 * (k + l) - 1 + (k - l)) = -((-1 : ℂ) ^ (k + l)) := by
      rw [show 2 * (k + l) - 1 + (k - l) = 2 * (k - 1) + (1 + (k + l)) by ring,
        hsgn_par, zpow_add₀ (by norm_num), zpow_one]; ring
    rw [hq_exp, hsgn, neg_mul]
  have hp3 : (∑' kl : ℤ × ℤ, theta44iiRhsTerm q (theta44iiEquiv (3, kl))) =
      -(q ^ 5 * ramanujanF (-(q ^ 3)) (-(q ^ 21)) * ramanujanF (-q) (-(q ^ 23))) := by
    have ht := ramanujanF_prod_tsum_24 hq0 hq1 5 3 21 1 23 9 11 rfl rfl rfl rfl
    rw [pow_one] at ht; rw [ht, ← tsum_neg]
    refine tsum_congr fun ⟨k, l⟩ ↦ ?_
    dsimp only; rw [theta44iiEquiv_three, theta44iiRhsTerm_eval hq0]
    have hq_exp : 1 + (3 * (2 * (l - k)) ^ 2 - 2 * (l - k)) / 2 +
          (6 * (1 - k - l) ^ 2 - 2 * (1 - k - l)) =
        ((5 : ℕ) : ℤ) + (12 * k ^ 2 - 9 * k) + (12 * l ^ 2 - 11 * l) := by
      rw [show 3 * (2 * (l - k)) ^ 2 - 2 * (l - k) = 2 * (6 * (l - k) ^ 2 - (l - k)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring
    have hsgn : (-1 : ℂ) ^ (2 * (l - k) + (1 - k - l)) = -((-1 : ℂ) ^ (k + l)) := by
      rw [show 2 * (l - k) + (1 - k - l) = 2 * (-2 * k) + (1 + (k + l)) by ring,
        hsgn_par, zpow_add₀ (by norm_num), zpow_one]; ring
    rw [hq_exp, hsgn, neg_mul]
  rw [hrhs_eq, hpiece, hp0, hp1, hp2, hp3]; ring

private lemma eisenstein_4_4_ii_q {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) *
        (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
        (1 - q ^ (8 * (m + 1)))) =
      (q * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 3 *
          TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) /
          (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 5)) *
        (ramanujanPhi (q ^ 2) / ramanujanPsi (q ^ 4)) := by
  have hd : ∀ k : ℤ, q ^ (8 : ℤ) ≠ (q ^ (24 : ℤ)) ^ k :=
    zpow_ne_zpow_pow_of_not_dvd hq0 hq1 (by norm_num)
  have htp (a b : ℤ) (ha : 0 < a := by decide) (hc : a < 24 := by decide) :=
    tsum_ramanujan_1psi1_pow hq0 hq1 (a := a) (b := b) (c := 24) (d := 8) ha hc hd
  have ht1 := htp 3 1; have ht2 := htp 9 3; have ht3 := htp 15 5; have ht4 := htp 21 7
  norm_num only at ht1 ht2 ht3 ht4
  have hcast : ∀ n : ℕ, q ^ (n : ℤ) = q ^ n := fun n ↦ zpow_natCast q n
  have hshift : TauCeti.qPochhammerInf (q ^ 29) (q ^ 24) *
      TauCeti.qPochhammerInf (q ^ (-5 : ℤ)) (q ^ 24) =
      -(q ^ 5)⁻¹ * TauCeti.qPochhammerInf (q ^ 5) (q ^ 24) *
        TauCeti.qPochhammerInf (q ^ 19) (q ^ 24) := by
    have hq24 := norm_pow_lt_one_pos hq1 (n := 24) (by norm_num)
    have hpos := TauCeti.qPochhammerInf_eq_mul_shift hq24 (q ^ 5)
    rw [show q ^ 5 * q ^ 24 = q ^ 29 by ring] at hpos
    have hneg := TauCeti.qPochhammerInf_eq_mul_shift hq24 (q ^ (-5 : ℤ))
    rw [show q ^ (-5 : ℤ) * q ^ 24 = q ^ 19 by
      rw [← zpow_natCast q 24, ← zpow_add₀ hq0]; norm_num] at hneg
    rw [hneg, show q ^ (-5 : ℤ) = (q ^ 5)⁻¹ by norm_num]
    calc TauCeti.qPochhammerInf (q ^ 29) (q ^ 24) *
          ((1 - (q ^ 5)⁻¹) * TauCeti.qPochhammerInf (q ^ 19) (q ^ 24))
        = -(q ^ 5)⁻¹ * ((1 - q ^ 5) * TauCeti.qPochhammerInf (q ^ 29) (q ^ 24)) *
            TauCeti.qPochhammerInf (q ^ 19) (q ^ 24) := by field_simp [pow_ne_zero 5 hq0]; ring
      _ = -(q ^ 5)⁻¹ * TauCeti.qPochhammerInf (q ^ 5) (q ^ 24) *
            TauCeti.qPochhammerInf (q ^ 19) (q ^ 24) := by rw [← hpos]
  have hf_rel : ∀ a b : ℕ, a + b = 24 →
      TauCeti.qPochhammerInf (q ^ a) (q ^ 24) * TauCeti.qPochhammerInf (q ^ b) (q ^ 24) *
        TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) =
      ramanujanF (-(q ^ a)) (-(q ^ b)) := fun a b hab ↦ by
    have h24 : ‖-(q ^ a) * -(q ^ b)‖ < 1 := by
      rw [neg_mul_neg, ← pow_add, hab]; exact norm_pow_lt_one_pos hq1 (by norm_num)
    rw [ramanujanF_eq_qPochhammerInf h24, neg_mul_neg, ← pow_add, hab, neg_neg, neg_neg]
  have hf9 := hf_rel 9 15 rfl; have hf3 := hf_rel 3 21 rfl; have hf11 := hf_rel 11 13 rfl
  have hf5 := hf_rel 5 19 rfl; have hf7 := hf_rel 7 17 rfl
  have hf1 : TauCeti.qPochhammerInf q (q ^ 24) * TauCeti.qPochhammerInf (q ^ 23) (q ^ 24) *
      TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) = ramanujanF (-q) (-(q ^ 23)) := by
    simpa [pow_one] using hf_rel 1 23 rfl
  have hbil_theta := theta_4_4_ii_bilinear hq0 hq1
  have h12 : ramanujanF (-q) (-(q ^ 2)) = TauCeti.qPochhammerInf q q := by
    have hc1 := QCalculus.qPochhammerInf_eq_mul_cube q hq1
    rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hc1
    rw [ramanujanF_eq_qPochhammerInf (by
        rw [neg_mul_neg, show q * q ^ 2 = q ^ 3 by ring]
        exact norm_pow_lt_one_pos hq1 (by norm_num)),
      neg_mul_neg, show q * q ^ 2 = q ^ 3 by ring, neg_neg, neg_neg, ← hc1]
  have h48 : ramanujanF (-(q ^ 4)) (-(q ^ 8)) = TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
    have hc4 := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 4)
      (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
    rw [show (q ^ 4) ^ 3 = q ^ 12 by ring, show q ^ 4 * (q ^ 4) ^ 2 = q ^ 12 by ring,
      show q ^ 4 * q ^ 4 = q ^ 8 by ring] at hc4
    rw [ramanujanF_eq_qPochhammerInf (by
        rw [neg_mul_neg, show q ^ 4 * q ^ 8 = q ^ 12 by ring]
        exact norm_pow_lt_one_pos hq1 (by norm_num)),
      neg_mul_neg, show q ^ 4 * q ^ 8 = q ^ 12 by ring, neg_neg, neg_neg, ← hc4]
  have hc8 := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 8)
    (norm_pow_lt_one_pos hq1 (n := 8) (by norm_num))
  rw [show (q ^ 8) ^ 3 = q ^ 24 by ring, show q ^ 8 * (q ^ 8) ^ 2 = q ^ 24 by ring,
    show q ^ 8 * q ^ 8 = q ^ 16 by ring] at hc8
  have hev_3 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3)
    (norm_pow_lt_one_pos hq1 (n := 3) (by norm_num))
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show q ^ 3 * q ^ 3 = q ^ 6 by ring] at hev_3
  have hev_36 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3)
    (norm_pow_lt_one_pos hq1 (n := 6) (by norm_num))
  rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show q ^ 3 * q ^ 6 = q ^ 9 by ring] at hev_36
  have hev_312 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3)
    (norm_pow_lt_one_pos hq1 (n := 12) (by norm_num))
  rw [show (q ^ 12) ^ 2 = q ^ 24 by ring, show q ^ 3 * q ^ 12 = q ^ 15 by ring] at hev_312
  have hev_912 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 9)
    (norm_pow_lt_one_pos hq1 (n := 12) (by norm_num))
  rw [show (q ^ 12) ^ 2 = q ^ 24 by ring, show q ^ 9 * q ^ 12 = q ^ 21 by ring] at hev_912
  have hphi2 : ramanujanPhi (q ^ 2) =
      TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 4) ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
    rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf (by
      rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring]
      exact norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))]
    rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring]; ring
  have hnegq2 : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 4) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 8) := by
    have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2)
      (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring] at hsq
    rw [mul_comm, ← hsq]
  have hnegq2_eq : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 8) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) :=
    eq_div_of_mul_eq (qPochhammerInf_pow_ne_zero hq1 (a := 2) (k := 4) (by norm_num) (by norm_num))
      hnegq2
  have hpsi4 : ramanujanPsi (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) / TauCeti.qPochhammerInf (q ^ 4) (q ^ 8) := by
    rw [ramanujanPsi_eq_qPochhammerInf (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num)),
      show (q ^ 4) ^ 2 = q ^ 8 by ring]
  have hev_2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2)
    (norm_pow_lt_one_pos hq1 (n := 2) (by norm_num))
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hev_2
  have hev_4 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 4)
    (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 4 * q ^ 4 = q ^ 8 by ring] at hev_4
  rw [eisenstein_4_4_ii_eq_bilateral hq0 hq1, ht1, ht2, ht3, ht4, zpow_one]
  simp only [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
    show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl,
    show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl,
    show (13 : ℤ) = ((13 : ℕ) : ℤ) from rfl, show (15 : ℤ) = ((15 : ℕ) : ℤ) from rfl,
    show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, show (17 : ℤ) = ((17 : ℕ) : ℤ) from rfl,
    show (21 : ℤ) = ((21 : ℕ) : ℤ) from rfl, show (23 : ℤ) = ((23 : ℕ) : ℤ) from rfl,
    show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl, show (29 : ℤ) = ((29 : ℕ) : ℤ) from rfl, hcast]
  rw [show (-((5 : ℕ) : ℤ)) = (-5 : ℤ) from rfl, hshift]
  have hprod_id : (q * (TauCeti.qPochhammerInf (q ^ 11) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 13) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 16) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 21) (q ^ 24))) -
      q ^ 3 * (TauCeti.qPochhammerInf (q ^ 17) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 16) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 9) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 24))) -
      q ^ 5 * (TauCeti.qPochhammerInf (q ^ 23) (q ^ 24) *
          TauCeti.qPochhammerInf q (q ^ 24) * TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 16) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 15) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 24))) +
      q ^ 7 * (-(q ^ 5)⁻¹ * TauCeti.qPochhammerInf (q ^ 5) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 19) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 8) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 16) (q ^ 24) *
          TauCeti.qPochhammerInf (q ^ 21) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 24)))) *
      (TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 16) (q ^ 24) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 21) (q ^ 24) *
        TauCeti.qPochhammerInf (q ^ 9) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 24)) =
      TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 *
        (q * ramanujanF (-(q ^ 9)) (-(q ^ 15)) * ramanujanF (-(q ^ 11)) (-(q ^ 13)) -
          q ^ 2 * ramanujanF (-(q ^ 9)) (-(q ^ 15)) * ramanujanF (-(q ^ 5)) (-(q ^ 19)) -
          q ^ 3 * ramanujanF (-(q ^ 3)) (-(q ^ 21)) * ramanujanF (-(q ^ 7)) (-(q ^ 17)) -
          q ^ 5 * ramanujanF (-(q ^ 3)) (-(q ^ 21)) * ramanujanF (-q) (-(q ^ 23))) := by
    rw [← hf9, ← hf3, ← hf11, ← hf5, ← hf7, ← hf1]
    have hnz24 (a : ℕ) (ha : 0 < a := by decide) :=
      qPochhammerInf_pow_ne_zero hq1 (a := a) (k := 24) ha (by decide)
    field_simp [hq0, hnz24 3, hnz24 8, hnz24 9, hnz24 15, hnz24 16, hnz24 21]
    ring
  have hnz (a k : ℕ) (ha : 0 < a := by decide) (hk : 0 < k := by decide) :=
    qPochhammerInf_pow_ne_zero hq1 (a := a) (k := k) ha hk
  have hden_ne : TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) ^ 2 *
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 16) (q ^ 24) *
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 21) (q ^ 24) *
      TauCeti.qPochhammerInf (q ^ 9) (q ^ 24) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 24) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (hnz 24 24)) (hnz 8 24)) (hnz 16 24)) (hnz 3 24))
      (hnz 21 24)) (hnz 9 24)) (hnz 15 24)
  rw [eq_div_of_mul_eq hden_ne hprod_id, hbil_theta, h12, h48, hphi2, hnegq2_eq, hpsi4,
    hc8, hev_3, hev_36, hev_312, hev_912, hev_2, hev_4]
  field_simp [hq0, hnz 2 4, hnz 3 24, hnz 4 8, hnz 6 6, hnz 8 8, hnz 8 24, hnz 9 24,
    hnz 15 24, hnz 16 24, hnz 21 24, hnz 24 24]
  rw [hc8]; ring

/-- Chaudhary--Vanitha (2025) Theorem 3.3 `(ii)`: Legendre-twisted level-eight Eisenstein
evaluation in terms of $H_{\mathrm{sq}}(\exp(\pi i \tau))^{-1} - H_{\mathrm{sq}}(\exp(\pi i \tau))$
on the upper half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem chaudharyVanitha_3_3_ii {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ; let qHalf := cexp (π * I * τ)
    (∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) -
        q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (6 * τ) *
          ModularForm.eta (8 * τ) ^ 3 * ModularForm.eta (24 * τ) /
        (ModularForm.eta (3 * τ) * ModularForm.eta (4 * τ) ^ 5)) *
        ((ramanujanH_sq qHalf)⁻¹ - ramanujanH_sq qHalf) := by
  intro q qHalf
  have hq0 : q ≠ 0 := qParam_ne_zero τ
  have hq1 : ‖q‖ < 1 := qParam_pos_im hτ
  have hs0 : 0 < ‖qHalf‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hs1 : ‖qHalf‖ < 1 := norm_exp_pi_I_lt_one hτ
  have hsq : qHalf ^ 2 = q := by
    dsimp only [qHalf, q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsub := ramanujanH_inv_sub_self_sq hs0 hs1
  rw [show qHalf ^ 4 = (qHalf ^ 2) ^ 2 by ring, show qHalf ^ 8 = (qHalf ^ 2) ^ 4 by ring,
    hsq] at hsub
  have h1 := eta_nat_mul hτ (k := 1) (by norm_num); have h2 := eta_nat_mul hτ (k := 2) (by norm_num)
  have h3 := eta_nat_mul hτ (k := 3) (by norm_num); have h4 := eta_nat_mul hτ (k := 4) (by norm_num)
  have h6 := eta_nat_mul hτ (k := 6) (by norm_num); have h8 := eta_nat_mul hτ (k := 8) (by norm_num)
  have h24 := eta_nat_mul hτ (k := 24) (by norm_num)
  norm_num only at h1 h2 h3 h4 h6 h8 h24; rw [one_mul, pow_one, pow_one] at h1
  change ModularForm.eta τ = _ * TauCeti.qPochhammerInf q q at h1
  change ModularForm.eta (2 * τ) = _ * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) at h2
  change ModularForm.eta (3 * τ) = _ * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) at h3
  change ModularForm.eta (4 * τ) = _ * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) at h4
  change ModularForm.eta (6 * τ) = _ * TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) at h6
  change ModularForm.eta (8 * τ) = _ * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) at h8
  change ModularForm.eta (24 * τ) = _ * TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) at h24
  set u := cexp (π * I * τ / 12); have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hq_u : q = u ^ 24 := by
    dsimp only [q, u]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hhalf_u : qHalf = u ^ 12 := by
    dsimp only [qHalf, u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h_eta : ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (6 * τ) *
        ModularForm.eta (8 * τ) ^ 3 * ModularForm.eta (24 * τ) /
      (ModularForm.eta (3 * τ) * ModularForm.eta (4 * τ) ^ 5 * qHalf) =
      q * TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 6) (q ^ 6) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 3 *
        TauCeti.qPochhammerInf (q ^ 24) (q ^ 24) /
        (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 5) := by
    rw [h1, h2, h3, h4, h6, h8, h24, hhalf_u]
    have hpow : u * (u ^ 2) ^ 2 * u ^ 6 * (u ^ 8) ^ 3 * u ^ 24 /
        (u ^ 3 * (u ^ 4) ^ 5 * u ^ 12) = q := by rw [hq_u]; field_simp [hu0]
    rw [← hpow]
    field_simp [hu0,
      qPochhammerInf_pow_ne_zero hq1 (a := 3) (k := 3) (by norm_num) (by norm_num),
      qPochhammerInf_pow_ne_zero hq1 (a := 4) (k := 4) (by norm_num) (by norm_num)]
  rw [hsub, eisenstein_4_4_ii_q hq0 hq1, ← h_eta]; ring

/-- Legendre-twisted level-eight Eisenstein identity (Theorem 4.4 `(ii)`) on the upper half-plane
$\mathrm{Im}(\tau) > 0$, using the canonical half-power $q^{1/2} = \exp(\pi i \tau)$ and deduced
from `chaudharyVanitha_3_3_ii` via `\eqref{H-H}`. -/
theorem eisenstein_4_4_ii {τ : ℂ} (hτ : 0 < τ.im) :
    let q := qParam τ
    (∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) *
        (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
        (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (6 * τ) *
          ModularForm.eta (8 * τ) ^ 3 * ModularForm.eta (24 * τ) /
        (ModularForm.eta (3 * τ) * ModularForm.eta (4 * τ) ^ 5)) *
        (ramanujanPhi (q ^ 2) / (cexp (π * I * τ) * ramanujanPsi (q ^ 4))) := by
  intro q
  have hsq : cexp (π * I * τ) ^ 2 = q := by
    dsimp only [q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsub := ramanujanH_inv_sub_self_sq
    (norm_pos_iff.mpr (Complex.exp_ne_zero (π * I * τ))) (norm_exp_pi_I_lt_one hτ)
  rw [show cexp (π * I * τ) ^ 4 = (cexp (π * I * τ) ^ 2) ^ 2 by ring,
    show cexp (π * I * τ) ^ 8 = (cexp (π * I * τ) ^ 2) ^ 4 by ring, hsq] at hsub
  rw [chaudharyVanitha_3_3_ii hτ]; exact congrArg (_ * ·) hsub

/-- Branch-selected `cpow` form of `eisenstein_4_4_ii` under $q^{1/2} = \exp(\pi i \tau)$. -/
theorem eisenstein_4_4_ii_cpow {τ : ℂ} (hτ : 0 < τ.im)
    (hbranch : qParam τ ^ (1 / 2 : ℂ) = cexp (π * I * τ)) :
    let q := qParam τ
    (∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) -
        q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 *
          ModularForm.eta (6 * τ) * ModularForm.eta (8 * τ) ^ 3 * ModularForm.eta (24 * τ) /
        (ModularForm.eta (3 * τ) * ModularForm.eta (4 * τ) ^ 5)) *
        (ramanujanPhi (q ^ 2) / (q ^ (1 / 2 : ℂ) * ramanujanPsi (q ^ 4))) := by
  intro q; rw [hbranch]; exact eisenstein_4_4_ii hτ

/-- Unconditional principal-strip `cpow` form of `eisenstein_4_4_ii` on the fundamental vertical
strip $\mathrm{Im}(\tau) > 0$, $-1 / 2 < \mathrm{Re}(\tau) \le 1 / 2$. -/
theorem eisenstein_4_4_ii_cpow_of_re_mem {τ : ℂ} (hτ : 0 < τ.im) (hgt : -1 / 2 < τ.re)
    (hle : τ.re ≤ 1 / 2) :
    let q := qParam τ
    (∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) *
        (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
          (1 - q ^ (8 * (m + 1)))) =
      (ModularForm.eta τ * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (6 * τ) *
        ModularForm.eta (8 * τ) ^ 3 * ModularForm.eta (24 * τ) /
          (ModularForm.eta (3 * τ) * ModularForm.eta (4 * τ) ^ 5)) *
        (ramanujanPhi (q ^ 2) / (q ^ (1 / 2 : ℂ) * ramanujanPsi (q ^ 4))) :=
  eisenstein_4_4_ii_cpow hτ (qParam_cpow_half_of_re_mem hgt hle)

end Theorem44ii

/-! ### Non-vacuity witnesses at $\tau = i$ -/

section Witnesses

private lemma qParam_at_I : qParam Complex.I = Real.exp (-2 * π) := by
  rw [qParam_def, Complex.ofReal_exp]; congr 1; rw [mul_assoc, I_mul_I]; push_cast; ring

/-- Non-vacuity witness at $\tau = i$ (`q = e^{-2\pi}`) for `eisenstein_4_1_cpow_of_re_pos`,
`eisenstein_4_4_i_cpow_of_re_mem`, and `eisenstein_4_4_ii_cpow_of_re_mem`, showing that all
hypotheses are jointly satisfiable and the three level-eight Eisenstein series are nonzero. -/
theorem eisenstein_4_1_witness_at_I :
    let q := qParam Complex.I
    ((∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) ≠ 0) ∧
      ((∑' m : ℕ, ((m + 1 : ℂ) *
          (q ^ (m + 1) - q ^ (3 * (m + 1)) - q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) /
          (1 - q ^ (8 * (m + 1)))) ≠ 0) ∧
      ((∑' m : ℕ, ((legendreSym 3 (m + 1 : ℕ) : ℂ) * (q ^ (m + 1) - q ^ (3 * (m + 1)) -
          q ^ (5 * (m + 1)) + q ^ (7 * (m + 1)))) / (1 - q ^ (8 * (m + 1)))) ≠ 0) := by
  intro q
  have hI : (0 : ℝ) < Complex.I.im := by norm_num
  have hgt : -1 / 2 < Complex.I.re := by norm_num
  have hle : Complex.I.re ≤ 1 / 2 := by norm_num
  have hqre : 0 < (qParam Complex.I).re := by
    rw [qParam_at_I, Complex.ofReal_re]; exact Real.exp_pos _
  have hq1 : ‖qParam Complex.I‖ < 1 := qParam_pos_im hI
  have h_im_pos : ∀ k : ℕ, 0 < k → 0 < ((k : ℂ) * Complex.I).im := fun _ hk ↦ by
    simpa [Complex.mul_im] using (Nat.cast_pos (α := ℝ)).mpr hk
  have hphi := ramanujanPhi_ne_zero hq1
  have hphi2 := ramanujanPhi_ne_zero (norm_pow_lt_one_pos hq1 (n := 2) (by norm_num))
  have hpsi := ramanujanPsi_ne_zero (norm_pow_lt_one_pos hq1 (n := 4) (by norm_num))
  have hpsi8 := ramanujanPsi_ne_zero (norm_pow_lt_one_pos hq1 (n := 8) (by norm_num))
  have hqhalf : qParam Complex.I ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [qParam_cpow_half_of_re_mem hgt hle]; exact Complex.exp_ne_zero _
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [q]
    rw [eisenstein_4_1_cpow_of_re_pos hI hqre, ramanujanH_sq_eq hqre,
      ramanujanH_inv_add_self_sq (norm_pos_iff.mpr (qParam_ne_zero Complex.I)) hq1]
    exact mul_ne_zero
      (div_ne_zero (pow_ne_zero 4 (eta_ne_zero_of_im_pos (h_im_pos 16 (by norm_num))))
        (pow_ne_zero 2 (eta_ne_zero_of_im_pos (h_im_pos 8 (by norm_num)))))
      (div_ne_zero hphi2 (mul_ne_zero (qParam_ne_zero Complex.I) hpsi8))
  · dsimp only [q]; rw [eisenstein_4_4_i_cpow_of_re_mem hI hgt hle]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (pow_ne_zero 4 (eta_ne_zero_of_im_pos (h_im_pos 8 (by norm_num))))
          (pow_ne_zero 2 (eta_ne_zero_of_im_pos (h_im_pos 4 (by norm_num)))))
        (pow_ne_zero 2 (eta_ne_zero_of_im_pos (h_im_pos 2 (by norm_num)))))
      (div_ne_zero hphi (mul_ne_zero hqhalf hpsi))
  · dsimp only [q]; rw [eisenstein_4_4_ii_cpow_of_re_mem hI hgt hle]
    exact mul_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (eta_ne_zero_of_im_pos hI)
          (pow_ne_zero 2 (eta_ne_zero_of_im_pos (h_im_pos 2 (by norm_num)))))
          (eta_ne_zero_of_im_pos (h_im_pos 6 (by norm_num))))
          (pow_ne_zero 3 (eta_ne_zero_of_im_pos (h_im_pos 8 (by norm_num)))))
          (eta_ne_zero_of_im_pos (h_im_pos 24 (by norm_num))))
        (mul_ne_zero (eta_ne_zero_of_im_pos (h_im_pos 3 (by norm_num)))
          (pow_ne_zero 5 (eta_ne_zero_of_im_pos (h_im_pos 4 (by norm_num))))))
      (div_ne_zero hphi2 (mul_ne_zero hqhalf hpsi))

end Witnesses

end Papers.arxiv_2603_29284

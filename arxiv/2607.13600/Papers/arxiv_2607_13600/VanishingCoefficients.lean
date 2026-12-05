module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Papers.arxiv_2607_13600.Order76Identities
import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Vanishing Coefficients for Order-76 Continued Fractions (Section 6)

Formalization of Section 6 of Dipika Sarkar, S. N. Fathima, and M. P. Thejitha,
*Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`),
proving vanishing coefficients for $Y_n^*(q) = q^{-n} Y_n(q)$ ($n = 1, \dots, 9$) and
$1 / Y_n^*(q)$ ($n = 1, \dots, 5$), plus the Case-1 disproof and sharp repair of row 10.

## Main declarations

* `yStarSeries`, `yStarCoeff`, `hasSum_yStarCoeff`, `tsum_yStarCoeff`: formal `PowerSeries ℤ`
  model and unit-disc convergence on `‖q‖ < 1`.
* `inv_order76YStar_eq_qPochhammerInf`, `hasSum_order76YStar`, `hasSum_inv_order76YStar`:
  bridges to `order76YStar n q` and `(order76YStar n q)⁻¹`.
* `yStarQuot_mul_qFactor_eq_lambert`: specialized Ramanujan ${}_1\psi_1$ Lambert identity.
* `yStarCoeff_vanishing_of_odd`, `alphaCoeff` .. `sigmaCoeff`, `section6_vanishing_coefficients`:
  unified vanishing theorem, all 14 Section 6 sequences, 13 sound rows, and repaired row 10.
* `zetaPrimeCoeff_261`, `zetaPrimeCoeff_38_mul_add_33_ne_zero`, `zetaPrimeCoeff_literal_false`,
  `vanishingCoefficients_nonvacuous_witness`: Case-1 disproof of printed row 10 and witness.

## Formalization Notes

1. Table rows 2, 4, 6, 8, 10 (`document.tex:607-650`) print `q^{-n} Y_n(q)` on
   `\frac{1}{Y_n^*(q)}` lines; the formal identities use `(order76YStar n q)⁻¹`.
2. Table row 10 (`document.tex:647-650`) claims $\zeta'_{38n + 33} = 0$, refuted at $n = 6$
   ($\zeta'_{261} = 1 \ne 0$) and repaired to $\zeta'_{38n + 31} = 0$.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology PowerSeries
open Filter TauCeti

/-! ### Formal power series `yStarSeries`, `qFactorSeries`, and unit-disc convergence -/

private noncomputable abbrev wps := PowerSeries.weightedPartitionSeries ℤ
private def singleModWeight (r t m : ℕ) : ℕ := if r ≤ m ∧ (m - r) % t = 0 then 1 else 0
private def pairModWeight (r₁ r₂ t m : ℕ) : ℕ := singleModWeight r₁ t m + singleModWeight r₂ t m
private lemma hasPolyWeightGrowth_singleModWeight (r t : ℕ) :
    Combinatorics.HasPolyWeightGrowth (singleModWeight r t) :=
  (Combinatorics.hasPolyWeightGrowth_const 1).mono fun m _ ↦ by
    dsimp [singleModWeight]; split_ifs <;> omega
private def eqUpTo (N : ℕ) (f g : PowerSeries ℤ) : Prop := ∀ k ≤ N, f.coeff k = g.coeff k
private lemma eqUpTo_mul_left {N : ℕ} {f g : PowerSeries ℤ} (h : eqUpTo N f g)
    (p : PowerSeries ℤ) : eqUpTo N (f * p) (g * p) := fun k hk ↦ by
  simp only [PowerSeries.coeff_mul]; exact Finset.sum_congr rfl fun ij hij ↦ by
    rw [h ij.1 ((Finset.mem_antidiagonal.mp hij ▸ Nat.le_add_right _ _).trans hk)]
private lemma eqUpTo_mul_right {N : ℕ} (p : PowerSeries ℤ) {g h : PowerSeries ℤ}
    (hgh : eqUpTo N g h) : eqUpTo N (p * g) (p * h) :=
  mul_comm p g ▸ mul_comm p h ▸ eqUpTo_mul_left hgh p
private noncomputable def oneSubInv (d : ℕ) : PowerSeries ℤ :=
  if hd : d = 0 then 1 else (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : _)
private lemma oneSub_mul_oneSubInv {d : ℕ} (hd : d ≠ 0) :
    (1 - PowerSeries.X ^ d : PowerSeries ℤ) * oneSubInv d = 1 := by
  rw [oneSubInv, dite_eq_right hd, ← PowerSeries.val_oneSubXPowUnit (R := ℤ) d hd,
    ← Units.val_mul, mul_inv_cancel, Units.val_one]
private noncomputable def invWeightedSeries (α : ℕ → ℕ) : PowerSeries ℤ :=
  (((PowerSeries.isUnit_weightedPartitionSeries ℤ α).unit⁻¹ : (PowerSeries ℤ)ˣ) : _)
private lemma mul_invWeightedSeries (α : ℕ → ℕ) : wps α * invWeightedSeries α = 1 := by
  simpa only [IsUnit.unit_spec, invWeightedSeries] using
    (PowerSeries.isUnit_weightedPartitionSeries ℤ α).unit.mul_inv
private lemma constantCoeff_invWeightedSeries (α : ℕ → ℕ) :
    PowerSeries.constantCoeff (invWeightedSeries α) = 1 := by
  simpa only [map_mul, PowerSeries.constantCoeff_weightedPartitionSeries, one_mul, map_one]
    using congrArg PowerSeries.constantCoeff (mul_invWeightedSeries α)
private noncomputable def invPrefix (α : ℕ → ℕ) (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range N, (1 - PowerSeries.X ^ (m + 1)) ^ α (m + 1)
private noncomputable def prodPrefix (α : ℕ → ℕ) (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range N, oneSubInv (m + 1) ^ α (m + 1)
private lemma coeff_wps_eq_prodPrefix (α : ℕ → ℕ) {k N : ℕ} (hk : k ≤ N) :
    (wps α).coeff k = (prodPrefix α N).coeff k :=
  PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod α hk
private lemma eqUpTo_invWeightedSeries_invPrefix (α : ℕ → ℕ) (N : ℕ) :
    eqUpTo N (invWeightedSeries α) (invPrefix α N) := fun k hk ↦ by
  have hi : invPrefix α N * prodPrefix α N = 1 := by
    rw [invPrefix, prodPrefix, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun m _ ↦ by
      rw [← mul_pow, oneSub_mul_oneSubInv m.succ_ne_zero, one_pow]
  have hm := eqUpTo_mul_left (N := N) (fun j hj ↦ coeff_wps_eq_prodPrefix α hj)
    (invPrefix α N * invWeightedSeries α)
  rw [← mul_assoc, mul_comm _ (invPrefix α N), mul_assoc, mul_invWeightedSeries, mul_one,
    ← mul_assoc, mul_comm (prodPrefix α N), hi, one_mul] at hm; exact (hm k hk).symm
private def SeriesMaj (f g : PowerSeries ℤ) : Prop := ∀ n : ℕ, |f.coeff n| ≤ g.coeff n
private lemma seriesMaj_mul {f₁ g₁ f₂ g₂ : PowerSeries ℤ} (h₁ : SeriesMaj f₁ g₁)
    (h₂ : SeriesMaj f₂ g₂) : SeriesMaj (f₁ * f₂) (g₁ * g₂) := fun n ↦ by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ abs_mul
    (f₁.coeff ij.1) (f₂.coeff ij.2) ▸ mul_le_mul (h₁ ij.1) (h₂ ij.2) (abs_nonneg _)
    ((abs_nonneg _).trans (h₁ ij.1)))
private lemma seriesMaj_pow {f g : PowerSeries ℤ} (h : SeriesMaj f g) :
    ∀ e : ℕ, SeriesMaj (f ^ e) (g ^ e)
  | 0 => fun n ↦ by rw [pow_zero, pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | e + 1 => by simpa only [pow_succ] using seriesMaj_mul (seriesMaj_pow h e) h
private lemma seriesMaj_one_sub_X_pow (d : ℕ) (hd : d ≠ 0) :
    SeriesMaj (1 - PowerSeries.X ^ d) (oneSubInv d) := fun n ↦ by
  rw [oneSubInv, dite_eq_right hd, PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand,
    map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; split_ifs <;> simp_all
private lemma seriesMaj_invPrefix (α : ℕ → ℕ) :
    ∀ N : ℕ, SeriesMaj (invPrefix α N) (prodPrefix α N)
  | 0 => fun n ↦ by simp [invPrefix, prodPrefix, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | N + 1 => by
    rw [invPrefix, prodPrefix, Finset.prod_range_succ, Finset.prod_range_succ]
    exact seriesMaj_mul (seriesMaj_invPrefix α N)
      (seriesMaj_pow (seriesMaj_one_sub_X_pow (N + 1) N.succ_ne_zero) (α (N + 1)))
private lemma summable_norm_invWeightedSeries {α : ℕ → ℕ}
    (hα : Combinatorics.HasPolyWeightGrowth α) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((invWeightedSeries α).coeff n : ℂ) * q ^ n‖ :=
  (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow hα hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (eqUpTo_invWeightedSeries_invPrefix
        α n n le_rfl ▸ PowerSeries.coeff_weightedPartitionSeries ℤ α n ▸
        coeff_wps_eq_prodPrefix α le_rfl ▸ seriesMaj_invPrefix α n n)) (norm_nonneg _)
private lemma qPow_norm_lt {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) : ‖q ^ k‖ < 1 :=
  (norm_pow q k).symm ▸ pow_lt_one₀ (norm_nonneg q) hq (by omega)
private lemma qPow_norm_lt_qPow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b : ℕ} (hba : b < a) :
    ‖q ^ a‖ < ‖q ^ b‖ := (norm_pow q a).symm ▸ (norm_pow q b).symm ▸
  pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq hba
private lemma qPow_norm_pos {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) : 0 < ‖q ^ k‖ :=
  (norm_pow q k).symm ▸ pow_pos (norm_pos_iff.mpr hq0) k
private lemma norm_mul_lt_one {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ ≤ 1) : ‖u * v‖ < 1 :=
  (norm_mul u v).symm ▸ (mul_le_of_le_one_right (norm_nonneg u) hv).trans_lt hu
private lemma qPochhammer_ne_zero_of_norm_lt_one {w p : ℂ} (hw : ‖w‖ < 1) (hp : ‖p‖ < 1)
    (n : ℕ) : qPochhammer w p n ≠ 0 := qPochhammer_ne_zero_iff.mpr fun k _ hk ↦ by
  have := norm_mul_lt_one hw ((norm_pow p k).symm ▸ pow_le_one₀ (norm_nonneg p) hp.le); simp_all
private lemma hasSum_mul_series {f g : PowerSeries ℤ} {q a b : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖(f.coeff n : ℂ) * q ^ n‖)
    (hfa : HasSum (fun n : ℕ ↦ (f.coeff n : ℂ) * q ^ n) a)
    (hg : Summable fun n : ℕ ↦ ‖(g.coeff n : ℂ) * q ^ n‖)
    (hgb : HasSum (fun n : ℕ ↦ (g.coeff n : ℂ) * q ^ n) b) :
    Summable (fun n : ℕ ↦ ‖((f * g).coeff n : ℂ) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((f * g).coeff n : ℂ) * q ^ n) (a * b) := by
  have hanti (n : ℕ) : (∑ ij ∈ Finset.antidiagonal n, ((f.coeff ij.1 : ℂ) * q ^ ij.1) *
      ((g.coeff ij.2 : ℂ) * q ^ ij.2)) = ((f * g).coeff n : ℂ) * q ^ n := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl
      fun ij hij ↦ by rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]; ring
  have hs := (summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hf hg)).norm.congr fun n ↦ congrArg norm (hanti n)
  rw [← hfa.tsum_eq, ← hgb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg,
    tsum_congr hanti]; exact ⟨hs, hs.of_norm.hasSum⟩
private lemma tprod_inv_singleModWeight {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {q : ℂ}
    (hq : ‖q‖ < 1) : (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ singleModWeight r t (k + 1))⁻¹) =
      (qPochhammerInf (q ^ r) (q ^ t))⁻¹ := by
  let ι : ℕ → ℕ := fun m ↦ t * m + r - 1; have hι : Function.Injective ι :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left ht (by dsimp [ι] at h; omega)
  have hsupp : Function.mulSupport (fun k ↦ ((1 - q ^ (k + 1)) ^ singleModWeight r t
      (k + 1))⁻¹) ⊆ Set.range ι := fun k hk ↦ by_contra fun hn ↦ Function.mem_mulSupport.mp hk
    (by dsimp [singleModWeight]; rw [ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd ⟨(k + 1 - r) / t,
      by have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2); dsimp [ι]; omega⟩ hn,
      pow_zero, inv_one])
  have hqt : ‖q ^ t‖ < 1 := qPow_norm_lt hq ht
  have hinv := (TauCeti.multipliable_one_sub_pow_mul hqt (q ^ r)).hasProd.inv₀
    (right_ne_zero_of_mul (TauCeti.qPochhammerInf_def (q ^ r) (q ^ t) ▸
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqt (qPow_norm_lt hq hr)))
  have hm m : ((1 - q ^ (ι m + 1)) ^ singleModWeight r t (ι m + 1))⁻¹ =
      (1 - q ^ (t * m + r))⁻¹ := by
    simp [show ι m + 1 = t * m + r by dsimp [ι]; omega, singleModWeight]
  have h2 n : (1 - q ^ (t * (n + 1) + r))⁻¹ = (1 - (q ^ t) ^ (n + 1) * q ^ r)⁻¹ := by
    rw [← pow_mul, ← pow_add]
  rw [← hι.tprod_eq hsupp, tprod_congr hm, tprod_eq_zero_mul' (hinv.multipliable.congr
    fun n ↦ (h2 n).symm), mul_zero, zero_add, tprod_congr h2, hinv.tprod_eq, ← mul_inv,
    ← TauCeti.qPochhammerInf_def]
private lemma hasSum_pairModWeight {r₁ r₂ t : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (ht : 1 ≤ t)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((wps (pairModWeight r₁ r₂ t)).coeff n : ℂ) * q ^ n‖) ∧ HasSum
      (fun n : ℕ ↦ ((wps (pairModWeight r₁ r₂ t)).coeff n : ℂ) * q ^ n)
      (qPochhammerInf₂ (q ^ r₁) (q ^ r₂) (q ^ t))⁻¹ := by
  have hsgl r (hr : 1 ≤ r) := And.intro
    (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      (hasPolyWeightGrowth_singleModWeight r t) hq) ((tprod_inv_singleModWeight hr ht hq) ▸
      Combinatorics.hasSum_complex_weightedPartitionCount_mul_pow_tprod
        (hasPolyWeightGrowth_singleModWeight r t) hq)
  rw [show wps (pairModWeight r₁ r₂ t) = wps (singleModWeight r₁ t) * wps (singleModWeight r₂ t)
    from PowerSeries.weightedPartitionSeries_add ℤ _ _, qPochhammerInf₂_def, mul_inv]
  exact hasSum_mul_series (by simpa using (hsgl r₁ hr₁).1) (by simpa using (hsgl r₁ hr₁).2)
    (by simpa using (hsgl r₂ hr₂).1) (by simpa using (hsgl r₂ hr₂).2)
private lemma hasSum_inv_pairModWeight {r₁ r₂ t : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (ht : 1 ≤ t)
    {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun n : ℕ ↦
      ‖((invWeightedSeries (pairModWeight r₁ r₂ t)).coeff n : ℂ) * q ^ n‖) ∧
    HasSum (fun n : ℕ ↦ ((invWeightedSeries (pairModWeight r₁ r₂ t)).coeff n : ℂ) * q ^ n)
      (qPochhammerInf₂ (q ^ r₁) (q ^ r₂) (q ^ t)) := by
  have hs := summable_norm_invWeightedSeries (α := pairModWeight r₁ r₂ t)
    (Combinatorics.hasPolyWeightGrowth_add (hasPolyWeightGrowth_singleModWeight r₁ t)
      (hasPolyWeightGrowth_singleModWeight r₂ t)) hq
  obtain ⟨hsd, hud⟩ := hasSum_pairModWeight hr₁ hr₂ ht hq
  have hp := (hasSum_mul_series hs hs.of_norm.hasSum hsd hud).2
  rw [mul_comm (invWeightedSeries _), mul_invWeightedSeries] at hp
  have hm := hp.unique ((hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by
    rcases n with _ | n <;> simp [PowerSeries.coeff_one])
  exact ⟨hs, (mul_inv_eq_one₀ fun h0 ↦ by simp [h0] at hm).mp hm ▸ hs.of_norm.hasSum⟩

/-- Unified formal `PowerSeries ℤ` expanding
$\frac{(q^a, q^{76 - a}; q^{76})_\infty}{(q^{38 - a}, q^{38 + a}; q^{76})_\infty}$. -/
noncomputable def yStarSeries (a : ℕ) : PowerSeries ℤ :=
  (((PowerSeries.isUnit_weightedPartitionSeries ℤ fun m ↦
      (if a ≤ m ∧ (m - a) % 76 = 0 then 1 else 0) +
        (if 76 - a ≤ m ∧ (m - (76 - a)) % 76 = 0 then 1 else 0)).unit⁻¹ :
      (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
    PowerSeries.weightedPartitionSeries ℤ fun m ↦
      (if 38 - a ≤ m ∧ (m - (38 - a)) % 76 = 0 then 1 else 0) +
        (if 38 + a ≤ m ∧ (m - (38 + a)) % 76 = 0 then 1 else 0)
private lemma yStarSeries_eq_invWeighted (a : ℕ) : yStarSeries a =
    invWeightedSeries (pairModWeight a (76 - a) 76) * wps (pairModWeight (38 - a) (38 + a) 76) :=
  rfl
/-- Unfolding lemma for `yStarSeries`. -/
theorem yStarSeries_def (a : ℕ) :
    yStarSeries a =
      (((PowerSeries.isUnit_weightedPartitionSeries ℤ fun m ↦
          (if a ≤ m ∧ (m - a) % 76 = 0 then 1 else 0) +
            (if 76 - a ≤ m ∧ (m - (76 - a)) % 76 = 0 then 1 else 0)).unit⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        PowerSeries.weightedPartitionSeries ℤ fun m ↦
          (if 38 - a ≤ m ∧ (m - (38 - a)) % 76 = 0 then 1 else 0) +
            (if 38 + a ≤ m ∧ (m - (38 + a)) % 76 = 0 then 1 else 0) := by rfl
/-- The `k`-th integer power-series coefficient of `yStarSeries a`. -/
noncomputable def yStarCoeff (a k : ℕ) : ℤ := PowerSeries.coeff k (yStarSeries a)
/-- Unfolding lemma for `yStarCoeff`. -/
theorem yStarCoeff_def (a k : ℕ) : yStarCoeff a k = PowerSeries.coeff k (yStarSeries a) := by rfl
/-- Constant coefficient of `yStarSeries a` equals `1`. -/
@[simp] theorem yStarCoeff_zero (a : ℕ) : yStarCoeff a 0 = 1 := by
  rw [yStarCoeff_def, yStarSeries_eq_invWeighted, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, constantCoeff_invWeightedSeries, PowerSeries.constantCoeff_weightedPartitionSeries,
    one_mul]
private lemma summable_and_hasSum_yStarCoeff {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) {q : ℂ}
    (hq : ‖q‖ < 1) : Summable (fun k : ℕ ↦ ‖(yStarCoeff a k : ℂ) * q ^ k‖) ∧ HasSum
      (fun k : ℕ ↦ (yStarCoeff a k : ℂ) * q ^ k)
      (qPochhammerInfPM a 76 q / qPochhammerInfPM (38 - a) 76 q) := by
  obtain ⟨hs1, u1⟩ :=
    hasSum_inv_pairModWeight (r₁ := a) (r₂ := 76 - a) (t := 76) ha1 (by omega) (by norm_num) hq
  obtain ⟨hs2, u2⟩ := hasSum_pairModWeight (r₁ := 38 - a) (r₂ := 38 + a) (t := 76)
    (by omega) (by omega) (by norm_num) hq
  rw [qPochhammerInfPM_def, qPochhammerInfPM_def, show 76 - (38 - a) = 38 + a by omega,
    div_eq_mul_inv]
  simpa only [yStarCoeff_def, yStarSeries_eq_invWeighted] using hasSum_mul_series hs1 u1 hs2 u2
/-- Analytic series convergence of `yStarCoeff a` on `‖q‖ < 1`. -/
theorem hasSum_yStarCoeff {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (yStarCoeff a k : ℂ) * q ^ k)
      (qPochhammerInfPM a 76 q / qPochhammerInfPM (38 - a) 76 q) :=
  (summable_and_hasSum_yStarCoeff ha1 ha37 hq).2
/-- `tsum` form of `hasSum_yStarCoeff`. -/
theorem tsum_yStarCoeff {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (yStarCoeff a k : ℂ) * q ^ k) =
      qPochhammerInfPM a 76 q / qPochhammerInfPM (38 - a) 76 q :=
  (hasSum_yStarCoeff ha1 ha37 hq).tsum_eq
/-- True reciprocal quotient identity
`1 / Y_n^*(q) = (q^{19+2n}, q^{57-2n}; q^{76})_∞ / (q^{19-2n}, q^{57+2n}; q^{76})_∞`. -/
theorem inv_order76YStar_eq_qPochhammerInf {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (q : ℂ) :
    (order76YStar n q)⁻¹ =
      qPochhammerInfPM (19 + 2 * n) 76 q / qPochhammerInfPM (19 - 2 * n) 76 q := by
  rw [order76YStar_def, inv_div, qPochhammerInfPM_def, qPochhammerInfPM_def,
    show 76 - (19 + 2 * n) = 57 - 2 * n by omega, show 76 - (19 - 2 * n) = 57 + 2 * n by omega]
/-- Equivalent form `1 / Y_n^*(q) = q^n / Y_n(q)` for `q ≠ 0` and `1 ≤ n ≤ 9`. -/
theorem inv_order76YStar_eq_pow_mul_inv {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ}
    (hq0 : q ≠ 0) : (order76YStar n q)⁻¹ = q ^ n * (order76Y n q)⁻¹ := by
  rw [order76Y_eq_pow_mul_star hn1 hn9 q, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n hq0), one_mul]
/-- Series expansion of $Y_n^*(q)$ for `1 ≤ n ≤ 9` and `‖q‖ < 1`. -/
theorem hasSum_order76YStar {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (yStarCoeff (19 - 2 * n) k : ℂ) * q ^ k) (order76YStar n q) := by
  have h := hasSum_yStarCoeff (a := 19 - 2 * n) (by omega) (by omega) hq
  rw [qPochhammerInfPM_def, qPochhammerInfPM_def, show 76 - (19 - 2 * n) = 57 + 2 * n by omega,
    show 38 - (19 - 2 * n) = 19 + 2 * n by omega,
    show 76 - (19 + 2 * n) = 57 - 2 * n by omega] at h; rwa [order76YStar_def]
/-- Series expansion of $1 / Y_n^*(q)$ for `1 ≤ n ≤ 9` and `‖q‖ < 1`. -/
theorem hasSum_inv_order76YStar {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (yStarCoeff (19 + 2 * n) k : ℂ) * q ^ k) (order76YStar n q)⁻¹ := by
  have h := hasSum_yStarCoeff (a := 19 + 2 * n) (by omega) (by omega) hq
  rwa [show 38 - (19 + 2 * n) = 19 - 2 * n by omega,
    ← inv_order76YStar_eq_qPochhammerInf hn1 hn9 q] at h

private noncomputable def qFactorBase : PowerSeries ℤ :=
  invWeightedSeries (pairModWeight 2 2 2) * wps (pairModWeight 1 3 2)
private noncomputable def qFactorSeries : PowerSeries ℤ :=
  PowerSeries.expand 38 (by norm_num) qFactorBase
private lemma qFactorSeries_coeff_zero : qFactorSeries.coeff 0 = 1 := by
  simp [qFactorSeries, PowerSeries.coeff_zero_eq_constantCoeff, qFactorBase,
    constantCoeff_invWeightedSeries]
private lemma qFactorSeries_coeff_eq_zero_of_not_dvd {s : ℕ} (hs : ¬ 38 ∣ s) :
    qFactorSeries.coeff s = 0 := by
  rw [qFactorSeries, PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
private lemma summable_and_hasSum_qFactorSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun s : ℕ ↦ ‖(qFactorSeries.coeff s : ℂ) * q ^ s‖) ∧ HasSum
      (fun s : ℕ ↦ (qFactorSeries.coeff s : ℂ) * q ^ s) (qPochhammerInf (q ^ 76) (q ^ 76) ^ 2 /
        (qPochhammerInf (q ^ 38) (q ^ 76) * qPochhammerInf (q ^ 114) (q ^ 76))) := by
  have hq38 : ‖q ^ 38‖ < 1 := qPow_norm_lt hq (by norm_num)
  obtain ⟨hs1, u1⟩ := hasSum_inv_pairModWeight (r₁ := 2) (r₂ := 2) (t := 2) (by norm_num)
    (by norm_num) (by norm_num) hq38
  obtain ⟨hs2, u2⟩ := hasSum_pairModWeight (r₁ := 1) (r₂ := 3) (t := 2) (by norm_num)
    (by norm_num) (by norm_num) hq38
  obtain ⟨hsb, ub⟩ := hasSum_mul_series hs1 u1 hs2 u2
  rw [qPochhammerInf₂_def, qPochhammerInf₂_def, ← pow_mul, ← pow_mul, ← pow_mul, ← sq,
    ← div_eq_mul_inv] at ub
  have hinj : Function.Injective (38 * ·) := mul_right_injective₀ (by norm_num)
  have hsupp s (hs : s ∉ Set.range (38 * ·)) : (qFactorSeries.coeff s : ℂ) * q ^ s = 0 := by
    rw [qFactorSeries_coeff_eq_zero_of_not_dvd fun ⟨m, hm⟩ ↦ hs ⟨m, hm.symm⟩]; simp
  have hcomp m : (qFactorSeries.coeff (38 * m) : ℂ) * q ^ (38 * m) =
      (qFactorBase.coeff m : ℂ) * (q ^ 38) ^ m := by
    rw [qFactorSeries, PowerSeries.coeff_expand, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h,
      Nat.mul_div_cancel_left m (by norm_num), pow_mul]
  exact ⟨(hinj.summable_iff fun s hs ↦ by rw [hsupp s hs, norm_zero]).mp (hsb.congr fun m ↦
    (congrArg norm (hcomp m)).symm), (hinj.hasSum_iff hsupp).mp (ub.congr_fun hcomp)⟩

/-! ### Specialized Ramanujan ${}_1\psi_1$ identity via analytic continuation -/

private lemma norm_inv_qPochhammer_le_exp {p w : ℂ} (hp : ‖p‖ < 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hw : ‖w‖ ≤ r) (m : ℕ) : qPochhammer w p m ≠ 0 ∧
      ‖(qPochhammer w p m)⁻¹‖ ≤ Real.exp (r / ((1 - r) * (1 - ‖p‖))) := by
  refine ⟨qPochhammer_ne_zero_of_norm_lt_one (hw.trans_lt hr1) hp m, ?_⟩
  have hfac j : ‖(1 - w * p ^ j)⁻¹‖ ≤ Real.exp (r * ‖p‖ ^ j / (1 - r)) := by
    have hpj := mul_le_of_le_one_right hr0 (pow_le_one₀ (norm_nonneg p) hp.le (n := j))
    have hpos : 0 < 1 - r * ‖p‖ ^ j := by linarith
    have hlow : 1 - r * ‖p‖ ^ j ≤ ‖1 - w * p ^ j‖ := by
      have := norm_sub_norm_le (1 : ℂ) (w * p ^ j); rw [norm_one, norm_mul, norm_pow] at this
      linarith [mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg p) j)]
    rw [norm_inv]; refine (inv_anti₀ hpos hlow).trans ((?_ : _ ≤ 1 + r * ‖p‖ ^ j / (1 - r)).trans
      (by linarith [Real.add_one_le_exp (r * ‖p‖ ^ j / (1 - r))]))
    rw [show (1 - r * ‖p‖ ^ j)⁻¹ = 1 + r * ‖p‖ ^ j / (1 - r * ‖p‖ ^ j) by
      field_simp [hpos.ne']; ring]; gcongr
  have hgeom := tsum_geometric_of_lt_one (norm_nonneg p) hp ▸ (summable_geometric_of_lt_one
    (norm_nonneg p) hp).sum_le_tsum (Finset.range m) fun _ _ ↦ by positivity
  rw [qPochhammer_def, norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
    (norm_inv (1 - w * p ^ j)).symm ▸ hfac j).trans ((Real.exp_sum _ _).symm.le.trans
      (Real.exp_le_exp.mpr ?_))
  rw [← Finset.sum_div, ← Finset.mul_sum]; exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgeom hr0) (sub_pos.mpr hr1).le).trans_eq
    (by rw [← div_eq_mul_inv, div_div, mul_comm (1 - ‖p‖)])
private lemma prod_Icc_sub_pow_eq (p : ℂ) {m r : ℕ} (hrm : r ≤ m) :
    (∏ i ∈ Finset.Icc 1 r, (p ^ (m + 1) - p ^ i)) =
      (-1 : ℂ) ^ r * p ^ ((r + 1).choose 2) * qPochhammer (p ^ (m - r + 1)) p r := by
  induction r with | zero => simp | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih (by omega), show m - (r + 1) + 1 = m - r by omega,
      TauCeti.qPochhammer_succ_left, ← pow_succ p (m - r), Nat.choose_succ_succ' (r + 1) 1,
      Nat.choose_one_right, pow_add, pow_succ', show p ^ (m + 1) - p ^ (r + 1) =
        (-1 : ℂ) * p ^ (r + 1) * (1 - p ^ (m - r)) by
        rw [show m + 1 = (r + 1) + (m - r) by omega, pow_add]; ring]; ring
private noncomputable def ismailLHS (Q x p w : ℂ) : ℂ :=
  (qPochhammerInf p p * qPochhammerInf (w * Q) p * qPochhammerInf x p * qPochhammerInf (p / x) p)
    / (qPochhammerInf w p * qPochhammerInf (Q ^ 3) p * qPochhammerInf (Q * x) p *
      qPochhammerInf (w / x) p)
private noncomputable def ismailRHS (Q x p w : ℂ) : ℂ :=
  1 + (∑' n : ℕ, (qPochhammer (Q⁻¹) p (n + 1) / qPochhammer w p (n + 1)) * (Q * x) ^ (n + 1)) +
    ∑' k : ℕ, (∏ j ∈ Finset.Icc 1 (k + 1), (w - p ^ j)) /
      (qPochhammer (Q ^ 3) p (k + 1) * x ^ (k + 1))
private lemma qPochInf_split {p : ℂ} (hp : ‖p‖ < 1) {w₁ w₂ : ℂ} (m : ℕ) (h : w₁ * p ^ m = w₂) :
    qPochhammerInf w₁ p = qPochhammer w₁ p m * qPochhammerInf w₂ p :=
  h ▸ TauCeti.qPochhammerInf_eq_qPochhammer_mul hp w₁ m
private lemma ismail_ball_facts {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ} (ha1 : 1 ≤ a)
    (ha37 : a ≤ 37) (Q x p : ℂ) (rU : ℝ) (hQ : Q = q ^ 38 := by rfl)
    (hx : x = q ^ a := by rfl) (hp : p = q ^ 76 := by rfl)
    (hrU : rU = (‖Q‖ + ‖x‖) / 2 := by rfl) :
    ‖p‖ < 1 ∧ ‖Q‖ < 1 ∧ ‖x‖ < 1 ∧ ‖Q ^ 3‖ < 1 ∧ ‖Q‖ < ‖x‖ ∧ 0 < rU ∧ rU < ‖x‖ := by
  subst hQ hx hp hrU; have hQ := qPow_norm_lt hq (by norm_num : 1 ≤ 38)
  have hQx := qPow_norm_lt_qPow hq0 hq (by omega : a < 38)
  exact ⟨qPow_norm_lt hq (by norm_num), hQ, qPow_norm_lt hq ha1, qPow_norm_lt hQ (by norm_num),
    hQx, by linarith [qPow_norm_pos hq0 38], by linarith⟩
private lemma ismailLHS_eq_ismailRHS_at_pow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ}
    (ha1 : 1 ≤ a) (ha37 : a ≤ 37) (m : ℕ) : ismailLHS (q ^ 38) (q ^ a) (q ^ 76)
      ((q ^ 76) ^ (m + 1)) = ismailRHS (q ^ 38) (q ^ a) (q ^ 76) ((q ^ 76) ^ (m + 1)) := by
  set Q : ℂ := q ^ 38; set x : ℂ := q ^ a; set p : ℂ := q ^ 76
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0; have hx0 : x ≠ 0 := pow_ne_zero _ hq0
  have hp0 : p ≠ 0 := pow_ne_zero _ hq0
  obtain ⟨hp, hQ, hx, hQ3, -, -, -⟩ := ismail_ball_facts hq0 hq ha1 ha37 Q x p ((‖Q‖ + ‖x‖) / 2)
  have hQx : ‖Q * x‖ < 1 := norm_mul_lt_one hQ hx.le
  have hpm1x : ‖p ^ (m + 1) / x‖ < 1 := (norm_div _ x).symm ▸ (div_lt_one
    (qPow_norm_pos hq0 a)).mpr ((norm_pow p _).symm ▸ (pow_le_of_le_one (norm_nonneg p)
    hp.le m.succ_ne_zero).trans_lt (qPow_norm_lt_qPow hq0 hq (by omega)))
  have hqi {w : ℂ} (hw : ‖w‖ < 1) := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp hw
  have hqP_pp r := qPochhammer_ne_zero_of_norm_lt_one hp hp r
  have hqP_Q3 r : qPochhammer (Q ^ 3) p r ≠ 0 := qPochhammer_ne_zero_of_norm_lt_one hQ3 hp r
  have hQinv_pm r : qPochhammer (Q⁻¹ * (p ^ r)⁻¹) p r = (-1 : ℂ) ^ r * (Q ^ r)⁻¹ *
      (p ^ ((r + 1).choose 2))⁻¹ * qPochhammer (Q ^ 3) p r := by
    rw [QCalculus.qPochhammer_mul_inv_pow_eq hp0 (inv_ne_zero hQ0) r, inv_pow,
      show p = Q ^ 2 by dsimp [p, Q]; ring, show Q ^ 2 / Q⁻¹ = Q ^ 3 by field_simp [hQ0]]
  have hQinv_nz r : qPochhammer (Q⁻¹ * (p ^ r)⁻¹) p r ≠ 0 := by
    rw [hQinv_pm r]; simp [hQ0, hp0, hqP_Q3 r]
  let u := Q⁻¹ * (p ^ m)⁻¹; let D := qPochhammer u p m / qPochhammer p p m * (Q * x) ^ m
  have hD_ne : D ≠ 0 := by simp [D, u, hQinv_nz m, hqP_pp m, hQ0, hx0]
  have hsplit := (hasSum_nat_add_iff' m).mpr (QCalculus.hasSum_qBinomial u hp hQx)
  have hlhs_eq : (qPochhammerInf (u * (Q * x)) p / qPochhammerInf (Q * x) p) / D =
      ismailLHS Q x p (p ^ (m + 1)) := by
    rw [show u * (Q * x) = x * (p ^ m)⁻¹ by dsimp [u]; field_simp [hQ0], qPochInf_split hp m
        (inv_mul_cancel_right₀ (pow_ne_zero m hp0) x), QCalculus.qPochhammer_mul_inv_pow_eq hp0
        hx0 m, ismailLHS, qPochInf_split hp m (pow_succ' p m).symm, qPochInf_split hp m (show
        Q ^ 3 * p ^ m = p ^ (m + 1) * Q by dsimp [p, Q]; ring), qPochInf_split hp m (show
        p / x * p ^ m = p ^ (m + 1) / x by rw [pow_succ']; ring)]
    dsimp [D, u]; rw [hQinv_pm m, mul_pow]; field_simp [hQ0, hqP_pp m, hqP_Q3 m, hqi hQx,
      hqi (qPow_norm_lt hp m.succ_pos), hqi (norm_mul_lt_one hQ (qPow_norm_lt hp m.succ_pos).le),
      hqi hpm1x]
  have htail_eq : (∑' n : ℕ, (qPochhammer u p (n + m) / qPochhammer p p (n + m) *
      (Q * x) ^ (n + m))) / D = 1 + ∑' n : ℕ, (qPochhammer (Q⁻¹) p (n + 1) /
        qPochhammer (p ^ (m + 1)) p (n + 1)) * (Q * x) ^ (n + 1) := by
    have hterm n : (qPochhammer u p (n + m) / qPochhammer p p (n + m) * (Q * x) ^ (n + m)) * D⁻¹
        = (qPochhammer (Q⁻¹) p n / qPochhammer (p ^ (m + 1)) p n) * (Q * x) ^ n := by
      rw [add_comm n m, TauCeti.qPochhammer_add, show u * p ^ m = Q⁻¹ by dsimp [u]; field_simp
        [hp0], TauCeti.qPochhammer_add, ← pow_succ' p m, pow_add (Q * x) m n]
      dsimp [D]; field_simp [hQinv_nz m, hqP_pp m]; exact mul_div_mul_left _ _ (hQinv_nz m)
    rw [div_eq_mul_inv, ← tsum_mul_right, tsum_congr hterm, ((hsplit.summable.mul_right
      D⁻¹).congr hterm).tsum_eq_zero_add]
    simp only [qPochhammer_zero, div_one, pow_zero, mul_one]
  have hprefix_eq : (∑ j ∈ Finset.range m, (qPochhammer u p j / qPochhammer p p j *
      (Q * x) ^ j)) / D = ∑' k : ℕ, (∏ j ∈ Finset.Icc 1 (k + 1), (p ^ (m + 1) - p ^ j)) /
        (qPochhammer (Q ^ 3) p (k + 1) * x ^ (k + 1)) := by
    rw [tsum_eq_sum (s := Finset.range m) (fun k hk ↦ by rw [Finset.prod_eq_zero (i := m + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (sub_self _), zero_div]),
      Finset.sum_div, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    set r := k + 1; set j := m - r; have hjr : j + r = m := by omega
    have hnum : qPochhammer u p m = qPochhammer u p j * qPochhammer (Q⁻¹ * (p ^ r)⁻¹) p r := by
      rw [← hjr, TauCeti.qPochhammer_add, show u * p ^ j = Q⁻¹ * (p ^ r)⁻¹ by
        dsimp [u]; rw [← hjr, pow_add]; field_simp [hp0]]
    have hden : qPochhammer p p m = qPochhammer p p j * qPochhammer (p ^ (j + 1)) p r := by
      simpa only [hjr, ← pow_succ' p j] using TauCeti.qPochhammer_add p p j r
    rw [show m - 1 - k = j by omega, prod_Icc_sub_pow_eq p (by omega : r ≤ m)]
    dsimp [D]; rw [show m - r = j by rfl, hnum, hden, hQinv_pm r, show (Q * x) ^ m = (Q * x) ^ j *
      (Q * x) ^ r by rw [← hjr, pow_add], mul_pow Q x r]
    field_simp [hQ0, hD_ne, hQinv_nz r, hqP_pp j, right_ne_zero_of_mul (hden ▸ hqP_pp m),
      hqP_pp m, hqP_Q3 r, left_ne_zero_of_mul (hnum ▸ hQinv_nz m)]
    simp only [sq, ← mul_pow, neg_mul, neg_neg, one_mul, one_pow]
  have hdiv := congrArg (· / D) hsplit.tsum_eq.symm; rw [sub_div] at hdiv
  rw [← hlhs_eq, sub_eq_iff_eq_add.mp hdiv, htail_eq, hprefix_eq, ismailRHS]
private lemma differentiableOn_ismailRHS {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) : DifferentiableOn ℂ (ismailRHS (q ^ 38) (q ^ a)
      (q ^ 76)) (Metric.ball 0 ((‖q ^ 38‖ + ‖q ^ a‖) / 2)) := by
  set Q : ℂ := q ^ 38; set x : ℂ := q ^ a; set p : ℂ := q ^ 76; set rU : ℝ := (‖Q‖ + ‖x‖) / 2
  set U : Set ℂ := Metric.ball 0 rU; have hx_pos := qPow_norm_pos hq0 a
  obtain ⟨hp, hQ, hx_lt, hQ3_lt, -, hrU_pos, hrU_lt⟩ := ismail_ball_facts hq0 hq ha1 ha37 Q x p rU
  set C₁ : ℝ := Real.exp (‖Q⁻¹‖ / (1 - ‖p‖)) * Real.exp (rU / ((1 - rU) * (1 - ‖p‖)))
  have hu₁ : Summable fun n : ℕ ↦ C₁ * ‖Q * x‖ ^ (n + 1) := ((summable_geometric_of_lt_one
    (norm_nonneg _) (norm_mul_lt_one hQ hx_lt.le)).mul_left C₁).comp_injective Nat.succ_injective
  have hnw {w : ℂ} (hw : w ∈ U) (m : ℕ) := norm_inv_qPochhammer_le_exp hp hrU_pos.le
    (hrU_lt.trans hx_lt) (by simpa [U, dist_zero_right] using (Metric.mem_ball.mp hw).le) m
  have hsum1_diff : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ,
      (qPochhammer (Q⁻¹) p (n + 1) / qPochhammer w p (n + 1)) * (Q * x) ^ (n + 1)) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu₁ (fun n ↦ ((differentiableOn_const _).div
      ((by simp_rw [qPochhammer_def]; fun_prop : Differentiable ℂ (fun w ↦
        qPochhammer w p (n + 1))).differentiableOn) fun _ hz ↦ (hnw hz (n + 1)).1).mul_const _)
      Metric.isOpen_ball fun n w hw ↦ by
        rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow]; exact mul_le_mul (mul_le_mul
          (QCalculus.norm_qPochhammer_le_exp (Q⁻¹) hp (n + 1)) (hnw hw (n + 1)).2 (norm_nonneg _)
          (Real.exp_pos _).le) le_rfl (pow_nonneg (norm_nonneg _) _) (by positivity)
  set C₂ : ℝ := Real.exp (‖Q ^ 3‖ / ((1 - ‖Q ^ 3‖) * (1 - ‖p‖)))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg p) hp)).2 ((‖x‖ - rU) / 2) (by linarith))
  set θ : ℝ := (rU + (‖x‖ - rU) / 2) / ‖x‖; set B : ℝ := max 1 ((rU + 1) / ‖x‖)
  have hθ_lt : θ < 1 := by dsimp [θ]; rw [div_lt_one hx_pos]; linarith
  have hu₂ : Summable fun k : ℕ ↦ C₂ * B ^ J * θ ^ (k + 1 - J) := by
    rw [← summable_nat_add_iff J]; exact ((summable_geometric_of_lt_one (div_pos (by linarith)
      hx_pos).le hθ_lt).mul_left (C₂ * B ^ J * θ)).congr fun k ↦ by
      rw [show k + J + 1 - J = k + 1 by omega, pow_succ']; ring
  have hF₂_le k w (hw : w ∈ U) : ‖(∏ j ∈ Finset.Icc 1 (k + 1), (w - p ^ j)) /
      (qPochhammer (Q ^ 3) p (k + 1) * x ^ (k + 1))‖ ≤ C₂ * B ^ J * θ ^ (k + 1 - J) := by
    have hw_lt : ‖w‖ < rU := by simpa [U, dist_zero_right] using Metric.mem_ball.mp hw
    have hden := (norm_inv_qPochhammer_le_exp hp (norm_nonneg (Q ^ 3)) hQ3_lt le_rfl (k + 1)).2
    set m₀ := min (J + 1) (k + 2)
    have hico {a b : ℕ} {c : ℝ} (h : ∀ j ∈ Finset.Ico a b, ‖w - p ^ j‖ / ‖x‖ ≤ c) :
        (∏ j ∈ Finset.Ico a b, (‖w - p ^ j‖ / ‖x‖)) ≤ c ^ (b - a) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) h).trans_eq (by simp [Nat.card_Ico])
    have hhead : (∏ j ∈ Finset.Ico 1 m₀, (‖w - p ^ j‖ / ‖x‖)) ≤ B ^ J :=
      (hico (c := B) fun j _ ↦ (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by
        rw [norm_pow]; linarith [pow_le_one₀ (norm_nonneg p) hp.le (n := j)])) hx_pos.le).trans
        (le_max_right _ _)).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    have htail : (∏ j ∈ Finset.Ico m₀ (k + 2), (‖w - p ^ j‖ / ‖x‖)) ≤ θ ^ (k + 1 - J) :=
      (hico (c := θ) fun j hj ↦ (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by
        rw [norm_pow]; linarith [(hJ j (by rw [Finset.mem_Ico] at hj; omega)).le]))
        hx_pos.le)).trans_eq (by rw [show k + 2 - m₀ = k + 1 - J by omega])
    rw [div_eq_mul_inv, mul_inv, mul_left_comm _ (qPochhammer (Q ^ 3) p (k + 1))⁻¹,
      ← div_eq_mul_inv, show Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 2) from rfl, norm_mul,
      norm_div, norm_prod, norm_pow, show ‖x‖ ^ (k + 1) = ∏ _j ∈ Finset.Ico 1 (k + 2), ‖x‖ by
      simp, ← Finset.prod_div_distrib, ← Finset.prod_Ico_consecutive (fun j ↦ ‖w - p ^ j‖ / ‖x‖)
        (by omega : 1 ≤ m₀) (by omega : m₀ ≤ k + 2), mul_assoc C₂]; gcongr
  exact ((differentiableOn_const 1).add hsum1_diff).add
    (Complex.differentiableOn_tsum_of_summable_norm hu₂ (fun k ↦ (Differentiable.div_const
      (by fun_prop) _).differentiableOn) Metric.isOpen_ball hF₂_le)

/-- Specialized Ramanujan ${}_1\psi_1$ identity on `0 < ‖q‖ < 1` for `1 ≤ a ≤ 37`. -/
theorem yStarQuot_mul_qFactor_eq_lambert {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37)
    {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (qPochhammerInfPM a 76 q / qPochhammerInfPM (38 - a) 76 q) *
        (qPochhammerInf (q ^ 76) (q ^ 76) ^ 2 /
          (qPochhammerInf (q ^ 38) (q ^ 76) * qPochhammerInf (q ^ 114) (q ^ 76))) =
      1 + (∑' n : ℕ, ((q ^ 38) ^ (n + 1) - (q ^ 38) ^ n) * (q ^ a) ^ (n + 1) /
          (1 - (q ^ 38) ^ (2 * n + 1))) +
        ∑' m : ℕ, ((q ^ 38) ^ (m + 1) - (q ^ 38) ^ (m + 2)) * ((q ^ a) ^ (m + 1))⁻¹ /
          (1 - (q ^ 38) ^ (2 * m + 3)) := by
  set Q : ℂ := q ^ 38; set x : ℂ := q ^ a; set p : ℂ := q ^ 76; set rU : ℝ := (‖Q‖ + ‖x‖) / 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 38 hq0; have hx0 : x ≠ 0 := pow_ne_zero a hq0
  have hp0 : p ≠ 0 := pow_ne_zero 76 hq0
  obtain ⟨hp, hQ_lt, hx_lt, hQ3_lt, hQ_lt_x, hrU_pos, hrU_lt⟩ :=
    ismail_ball_facts hq0 hq ha1 ha37 Q x p rU
  have hdiff_LHS : DifferentiableOn ℂ (ismailLHS Q x p) (Metric.ball 0 rU) := by
    have hd := TauCeti.differentiable_qPochhammerInf_left hp
    have hqi {z : ℂ} (hz : ‖z‖ < 1) := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp hz
    refine (((((differentiable_const _).mul (hd.comp (differentiable_id.mul_const Q))).mul_const
      _).mul_const _).differentiableOn).div ((((hd.mul_const _).mul_const _).mul
      (hd.comp (differentiable_id.div_const x))).differentiableOn) fun w hw ↦ ?_
    have hw_lt : ‖w‖ < rU := by simpa [dist_zero_right] using Metric.mem_ball.mp hw
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hqi (hw_lt.trans (hrU_lt.trans hx_lt)))
      (hqi hQ3_lt)) (hqi (norm_mul_lt_one hQ_lt hx_lt.le)))
      (hqi (by rw [norm_div, div_lt_one (qPow_norm_pos hq0 a)]; exact hw_lt.trans hrU_lt))
  have htend : Tendsto (fun m : ℕ ↦ p ^ (m + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).comp
      (tendsto_add_atTop_nat 1), Eventually.of_forall fun _ ↦ pow_ne_zero _ hp0⟩
  have heqQ : ismailLHS Q x p Q = ismailRHS Q x p Q :=
    (hdiff_LHS.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_ismailRHS hq0 hq ha1 ha37).analyticOnNhd Metric.isOpen_ball)
      (convex_ball (0 : ℂ) rU).isPreconnected (Metric.mem_ball_self hrU_pos) (htend.frequently
        (Eventually.of_forall (ismailLHS_eq_ismailRHS_at_pow hq0 hq ha1 ha37)).frequently)
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [rU]; linarith)
  have hlhs_Q : ismailLHS Q x p Q = (qPochhammerInfPM a 76 q / qPochhammerInfPM (38 - a) 76 q) *
      (qPochhammerInf (q ^ 76) (q ^ 76) ^ 2 / (qPochhammerInf (q ^ 38) (q ^ 76) *
        qPochhammerInf (q ^ 114) (q ^ 76))) := by
    have hpdiv {u v : ℕ} (huv : v ≤ u) : q ^ u / q ^ v = q ^ (u - v) := by
      rw [div_eq_iff (pow_ne_zero _ hq0), ← pow_add, Nat.sub_add_cancel huv]
    rw [ismailLHS, qPochhammerInfPM_def, qPochhammerInfPM_def, qPochhammerInf₂_def,
      qPochhammerInf₂_def]; dsimp [p, Q, x]; rw [← pow_add, ← pow_add, hpdiv (by omega),
      hpdiv (by omega), ← pow_mul, show 76 - (38 - a) = 38 + a by omega]; ring
  have hrhs_Q : ismailRHS Q x p Q = 1 + (∑' n : ℕ, (Q ^ (n + 1) - Q ^ n) * x ^ (n + 1) /
      (1 - Q ^ (2 * n + 1))) + ∑' m : ℕ, (Q ^ (m + 1) - Q ^ (m + 2)) * (x ^ (m + 1))⁻¹ /
        (1 - Q ^ (2 * m + 3)) := by
    rw [ismailRHS]; congr 1
    · congr 1; refine tsum_congr fun n ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (Q⁻¹) p n,
        show Q⁻¹ * p = Q by dsimp [Q, p]; field_simp [hQ0],
        TauCeti.qPochhammer_succ Q p n, show Q * p ^ n = Q ^ (2 * n + 1) by dsimp [Q, p]; ring]
      field_simp [hQ0, qPochhammer_ne_zero_of_norm_lt_one hQ_lt hp n]; ring
    · refine tsum_congr fun m ↦ ?_
      have hprod (k : ℕ) : (∏ j ∈ Finset.Icc 1 k, (Q - p ^ j)) = Q ^ k * qPochhammer Q p k := by
        induction k with | zero => simp | succ k ih =>
          rw [Finset.prod_Icc_succ_top (by omega), ih, TauCeti.qPochhammer_succ,
            show p ^ (k + 1) = Q * (Q * p ^ k) by dsimp [Q, p]; ring]; ring
      rw [hprod (m + 1), TauCeti.qPochhammer_succ_left Q p m,
        show Q * p = Q ^ 3 by dsimp [Q, p]; ring, TauCeti.qPochhammer_succ (Q ^ 3) p m,
        show Q ^ 3 * p ^ m = Q ^ (2 * m + 3) by dsimp [Q, p]; ring]
      field_simp [hx0, qPochhammer_ne_zero_of_norm_lt_one hQ3_lt hp m]; ring
  rw [← hlhs_Q, heqQ, hrhs_Q]

/-! ### Lambert double-sum dissection, mod-38 involution, and unified vanishing theorem -/

private def e1Pos (a n k : ℕ) : ℕ := 38 * (n + 1) + a * (n + 1) + 38 * (2 * n + 1) * k
private def e1Neg (a n k : ℕ) : ℕ := 38 * n + a * (n + 1) + 38 * (2 * n + 1) * k
private def e2Pos (a m k : ℕ) : ℕ := (38 - a) * (m + 1) + 38 * (2 * m + 3) * k
private def e2Neg (a m k : ℕ) : ℕ := (38 - a) * (m + 1) + 38 + 38 * (2 * m + 3) * k
private def gridCount (e : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), if e n k = N then 1 else 0
private def lambertCoeff (a N : ℕ) : ℤ := (if N = 0 then 1 else 0) +
  ((gridCount (e1Pos a) N : ℤ) - gridCount (e1Neg a) N) +
  ((gridCount (e2Pos a) N : ℤ) - gridCount (e2Neg a) N)
private noncomputable def lambertSeries (a : ℕ) : PowerSeries ℤ := PowerSeries.mk (lambertCoeff a)
private lemma e_ge_sum {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) (n k : ℕ) :
    n + k ≤ e1Pos a n k ∧ n + k ≤ e1Neg a n k ∧ n + k ≤ e2Pos a n k ∧ n + k ≤ e2Neg a n k := by
  have : 1 ≤ 38 - a := by omega
  dsimp [e1Pos, e1Neg, e2Pos, e2Neg]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
private lemma tsum_fiber_mul {α : Type*} [NormedField α]
    (e : ℕ → ℕ → ℕ) (he : ∀ n k, n + k ≤ e n k) (v : α) (N : ℕ) :
    (∑' _ : (fun p : ℕ × ℕ ↦ e p.1 p.2) ⁻¹' {N}, v) = (gridCount e N : α) * v := by
  rw [tsum_subtype _ (fun _ ↦ v), tsum_eq_sum (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))
    (fun p hp ↦ by have := he p.1 p.2; simp only [Finset.mem_product, Finset.mem_range,
      not_and_or, not_lt] at hp; simp [show e p.1 p.2 ≠ N by omega]), Finset.sum_product,
    gridCount]; push_cast; simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : e n k = N <;> simp [h]
private lemma hasSum_fiberCount_of_exp_ge (e : ℕ → ℕ → ℕ) (he : ∀ n k, n + k ≤ e n k)
    {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun p : ℕ × ℕ ↦ q ^ e p.1 p.2) ∧
    Summable (fun N : ℕ ↦ ‖(gridCount e N : ℂ) * q ^ N‖) ∧
    HasSum (fun N : ℕ ↦ (gridCount e N : ℂ) * q ^ N) (∑' p : ℕ × ℕ, q ^ e p.1 p.2) := by
  have hsg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs_n : Summable fun p : ℕ × ℕ ↦ ‖q ^ e p.1 p.2‖ :=
    (summable_mul_of_summable_norm hsg.norm hsg.norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun p ↦ (norm_pow q (e p.1 p.2)).symm ▸ (pow_add ‖q‖ p.1 p.2).symm ▸
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (he p.1 p.2)
  exact ⟨hs_n.of_norm, (hs_n.hasSum.tsum_fiberwise fun p ↦ e p.1 p.2).summable.congr fun N ↦ by
      rw [tsum_congr fun p ↦ by rw [show e p.1.1 p.1.2 = N from p.2, norm_pow],
        tsum_fiber_mul e he (‖q‖ ^ N) N, norm_mul, norm_pow, Complex.norm_natCast],
    (hs_n.of_norm.hasSum.tsum_fiberwise fun p ↦ e p.1 p.2).congr_fun fun N ↦ (tsum_fiber_mul e he
      (q ^ N) N).symm.trans (tsum_congr fun p ↦ by rw [show e p.1.1 p.1.2 = N from p.2])⟩
private lemma tsum_pair_geom_sub {q : ℂ} {e₁ e₂ : ℕ → ℕ → ℕ}
    (hs₁ : Summable fun p : ℕ × ℕ ↦ q ^ e₁ p.1 p.2)
    (hs₂ : Summable fun p : ℕ × ℕ ↦ q ^ e₂ p.1 p.2) (a₁ a₂ b r : ℕ → ℂ)
    (hr : ∀ n, ‖r n‖ < 1) (h₁ : ∀ n k, q ^ e₁ n k = a₁ n * b n * r n ^ k)
    (h₂ : ∀ n k, q ^ e₂ n k = a₂ n * b n * r n ^ k) : (∑' p : ℕ × ℕ, q ^ e₁ p.1 p.2) -
      (∑' p : ℕ × ℕ, q ^ e₂ p.1 p.2) = ∑' n : ℕ, (a₁ n - a₂ n) * b n / (1 - r n) := by
  rw [hs₁.tsum_prod, hs₂.tsum_prod, ← hs₁.prod.tsum_sub hs₂.prod]; refine tsum_congr fun n ↦ ?_
  simp_rw [h₁ n, h₂ n, tsum_mul_left, tsum_geometric_of_norm_lt_one (hr n), div_eq_mul_inv]; ring
private lemma summable_and_hasSum_lambertCoeff {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37)
    {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ ↦ ‖(lambertCoeff a N : ℂ) * q ^ N‖) ∧
    HasSum (fun N : ℕ ↦ (lambertCoeff a N : ℂ) * q ^ N)
      (1 + (∑' n : ℕ, ((q ^ 38) ^ (n + 1) - (q ^ 38) ^ n) * (q ^ a) ^ (n + 1) /
          (1 - (q ^ 38) ^ (2 * n + 1))) +
        ∑' m : ℕ, ((q ^ 38) ^ (m + 1) - (q ^ 38) ^ (m + 2)) * ((q ^ a) ^ (m + 1))⁻¹ /
          (1 - (q ^ 38) ^ (2 * m + 3))) := by
  have hf {e} he := hasSum_fiberCount_of_exp_ge e he hq
  obtain ⟨s1p, n1p, u1p⟩ := hf fun n k ↦ (e_ge_sum ha1 ha37 n k).1
  obtain ⟨s1n, n1n, u1n⟩ := hf fun n k ↦ (e_ge_sum ha1 ha37 n k).2.1
  obtain ⟨s2p, n2p, u2p⟩ := hf fun n k ↦ (e_ge_sum ha1 ha37 n k).2.2.1
  obtain ⟨s2n, n2n, u2n⟩ := hf fun n k ↦ (e_ge_sum ha1 ha37 n k).2.2.2
  have hs1 : Summable fun N : ℕ ↦ ‖if N = 0 then (1 : ℂ) else 0‖ :=
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr fun N ↦ by split_ifs <;> simp
  have ht (N : ℕ) : (lambertCoeff a N : ℂ) * q ^ N = (if N = 0 then (1 : ℂ) else 0) +
      ((gridCount (e1Pos a) N : ℂ) * q ^ N - (gridCount (e1Neg a) N : ℂ) * q ^ N) +
      ((gridCount (e2Pos a) N : ℂ) * q ^ N - (gridCount (e2Neg a) N : ℂ) * q ^ N) := by
    rcases N with _ | N; { simp [lambertCoeff] }; simp [lambertCoeff]; ring
  have hq38 : ‖q ^ 38‖ < 1 := qPow_norm_lt hq (by norm_num)
  have hinv : q ^ (38 - a) = q ^ 38 * (q ^ a)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero a hq0), ← pow_add]; congr 1; omega
  have he1 := tsum_pair_geom_sub s1p s1n (fun n ↦ (q ^ 38) ^ (n + 1)) (fun n ↦ (q ^ 38) ^ n)
    (fun n ↦ (q ^ a) ^ (n + 1)) (fun n ↦ (q ^ 38) ^ (2 * n + 1)) (fun _ ↦ qPow_norm_lt hq38
    (Nat.succ_pos _)) (fun _ _ ↦ by dsimp [e1Pos]; ring) (fun _ _ ↦ by dsimp [e1Neg]; ring)
  have he2 := tsum_pair_geom_sub s2p s2n (fun m ↦ (q ^ 38) ^ (m + 1))
    (fun m ↦ (q ^ 38) ^ (m + 2)) (fun m ↦ ((q ^ a) ^ (m + 1))⁻¹)
    (fun m ↦ (q ^ 38) ^ (2 * m + 3)) (fun _ ↦ qPow_norm_lt hq38 (Nat.succ_pos _))
    (fun _ _ ↦ by dsimp [e2Pos]; rw [pow_add, pow_mul, hinv, mul_pow, inv_pow,
      ← pow_mul q 38]; ring) (fun m _ ↦ by dsimp [e2Neg]; rw [pow_add, pow_add, pow_mul,
      hinv, mul_pow, inv_pow, ← pow_mul q 38, pow_succ' (q ^ 38) (m + 1)]; ring)
  refine ⟨((hs1.add (n1p.add n1n)).add (n2p.add n2n)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun N ↦ by rw [ht N]; exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      le_rfl)).trans (by gcongr <;> exact norm_sub_le _ _), by
    rw [← he1, ← he2]; exact (((hasSum_ite_eq 0 (1 : ℂ)).add (u1p.sub u1n)).add
      (u2p.sub u2n)).congr_fun ht⟩
private lemma coeff_eq_zero_of_hasSum_zero {c : ℕ → ℤ}
    (hs : Summable fun n : ℕ ↦ ‖(c n : ℂ) * ((1 / 2 : ℂ)) ^ n‖)
    (h0 : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 2 → HasSum (fun n : ℕ ↦ (c n : ℂ) * (t : ℂ) ^ n) 0)
    (N : ℕ) : c N = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ)
  have hp : HasFPowerSeriesAt p.sum p 0 := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le
    (ENNReal.coe_pos.mpr (by norm_num)) (p.le_radius_of_summable (r := (1 / 2 : NNReal)) (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
        hs)))).hasFPowerSeriesAt
  have ht : Tendsto (fun m : ℕ ↦ ((1 / (((m + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto
        0).comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun _ ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
  have hp0 : p = 0 := hp.locally_zero_iff.mp
    (hp.analyticAt.frequently_zero_iff_eventually_zero.mp (ht.frequently (Eventually.of_forall
      fun m ↦ by simpa only [FormalMultilinearSeries.sum, p, smul_eq_mul,
        FormalMultilinearSeries.ofScalars_apply_eq] using (h0 (by positivity)
        (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))).tsum_eq).frequently))
  exact_mod_cast by
    simpa using congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0) N
private lemma yStarSeries_mul_qFactorSeries_eq_lambertSeries {a : ℕ} (ha1 : 1 ≤ a)
    (ha37 : a ≤ 37) : yStarSeries a * qFactorSeries = lambertSeries a := by
  ext N; rw [lambertSeries, PowerSeries.coeff_mk]
  let c (n : ℕ) : ℤ := (yStarSeries a * qFactorSeries).coeff n - lambertCoeff a n
  suffices h : c N = 0 from sub_eq_zero.mp h
  have hd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
      Summable (fun n ↦ ‖(c n : ℂ) * q ^ n‖) ∧ HasSum (fun n ↦ (c n : ℂ) * q ^ n) 0 := by
    have ⟨sy, uy⟩ := summable_and_hasSum_yStarCoeff ha1 ha37 hq
    have ⟨sf, uf⟩ := summable_and_hasSum_qFactorSeries hq
    have ⟨sp, up⟩ := hasSum_mul_series sy uy sf uf
    have ⟨sl, ul⟩ := summable_and_hasSum_lambertCoeff ha1 ha37 hq0 hq
    rw [yStarQuot_mul_qFactor_eq_lambert ha1 ha37 hq0 hq] at up
    exact ⟨(sp.add sl).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        dsimp [c]; push_cast; rw [sub_mul]; exact norm_sub_le _ _,
      by simpa only [c, Int.cast_sub, sub_mul, sub_self] using up.sub ul⟩
  exact coeff_eq_zero_of_hasSum_zero (hd (q := 1 / 2) (by norm_num) (by norm_num)).1
    (fun {t} ht0 ht12 ↦ (hd (q := (t : ℂ)) (Complex.ofReal_ne_zero.mpr ht0.ne')
      (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith)).2) N
private lemma coprime_mod38_of_odd {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) (ha_odd : a % 2 = 1)
    (ha19 : a ≠ 19) : Nat.Coprime a 38 :=
  (Nat.coprime_comm.mpr (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega))).mul_right
    (Nat.coprime_comm.mpr (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19) |>.mpr
      fun ⟨k, hk⟩ ↦ by rcases k with _ | _ | k <;> omega))
private lemma sum_double_mod38_shift (N c r₀ : ℕ) (hc : Nat.Coprime c 38) (hr₀1 : 1 ≤ r₀)
    (hr₀38 : r₀ < 38) (hcr : (c * r₀) % 38 = N % 38) (e : ℕ → ℕ → ℕ)
    (he_ge : ∀ n k, n + k ≤ e n k) (he : ∀ n k, ∃ y, e n k = c * (n + 1) + 38 * y) :
    gridCount e N = ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if e (38 * j + r₀ - 1) k = N then 1 else 0 := by
  let f (n : ℕ) : ℕ := ∑ k ∈ Finset.range (N + 1), if e n k = N then 1 else 0
  have hs_eq := (Finset.sum_filter_of_ne (s := Finset.range (N + 1)) (f := f)
    (p := fun n ↦ (n + 1) % 38 = r₀) fun n _ hne ↦ by
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have heq : e n k = N := by_contra fun h ↦ by simp [h] at hk
      obtain ⟨y, hy⟩ := he n k; have hm := congrArg (· % 38) (hy ▸ heq)
      rw [Nat.add_mul_mod_self_left] at hm; simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr₀38]
        using Nat.ModEq.cancel_left_of_coprime hc.symm (hm.trans hcr.symm)).symm
  have ht_eq := (Finset.sum_filter_of_ne (s := Finset.range (N + 1)) (f := fun j ↦ f (38 * j +
    r₀ - 1)) (p := fun j ↦ 38 * j + r₀ - 1 < N + 1) fun j _ hne ↦ not_le.mp fun hle ↦ hne <|
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
        have := he_ge (38 * j + r₀ - 1) k; omega).symm
  refine hs_eq.trans ((Finset.sum_bij (fun j _ ↦ 38 * j + r₀ - 1) (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact ⟨hj.2, by rw [show 38 * j +
        r₀ - 1 + 1 = 38 * j + r₀ by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀38]⟩)
    (fun _ _ _ _ h ↦ by omega) (fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      have := Nat.div_add_mod (n + 1) 38; exact ⟨(n + 1) / 38, ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)).symm.trans ht_eq.symm)
private lemma lambertCoeff_mod38_eq_zero {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37)
    (ha_odd : a % 2 = 1) (ha19 : a ≠ 19) (M : ℕ) :
    lambertCoeff a (38 * M + (a * ((39 - a) / 2)) % 38) = 0 := by
  set n₀ := (39 - a) / 2; set m₀ := (37 + a) / 2; set r := (a * n₀) % 38; set N := 38 * M + r
  have hz : (2 : ℤ) * n₀ = 39 - a ∧ (2 : ℤ) * m₀ = 37 + a := by omega
  have hca := coprime_mod38_of_odd ha1 ha37 ha_odd ha19
  have hcb := coprime_mod38_of_odd (a := 38 - a) (by omega) (by omega) (by omega) (by omega)
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ absurd (hca.symm.dvd_of_dvd_mul_left
    (Nat.dvd_of_mod_eq_zero h0)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hr38 : r < 38 := Nat.mod_lt _ (by norm_num); have hrN : N % 38 = r := by simp [N, hr38]
  have hrb : ((38 - a) * m₀) % 38 = r := by
    have hm := congrArg (· % 38) (show (38 - a) * m₀ + 38 * a = 38 * m₀ + a * n₀ by
      zify [show a ≤ 38 by omega]; nlinarith [hz.1, hz.2])
    rwa [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] at hm
  have he1 (j k : ℕ) : e1Pos a (38 * j + n₀ - 1) k = e2Neg a (38 * k + m₀ - 1) j := by
    dsimp [e1Pos, e2Neg]; zify [show 1 ≤ 38 * j + n₀ by omega, show 1 ≤ 38 * k + m₀ by omega,
      show a ≤ 38 by omega]; nlinarith [hz.1, hz.2]
  have he2 (j k : ℕ) : e1Neg a (38 * j + n₀ - 1) k = e2Pos a (38 * k + m₀ - 1) j := by
    have := he1 j k; dsimp [e1Pos, e1Neg, e2Pos, e2Neg] at *; omega
  have hge := e_ge_sum ha1 ha37; dsimp [lambertCoeff]
  simp only [show N ≠ 0 by omega, ↓reduceIte, zero_add]
  have hsA {e} hg he := sum_double_mod38_shift N a n₀ hca (by omega) (by omega) hrN.symm e hg he
  have hsB {e} hg he :=
    sum_double_mod38_shift N (38 - a) m₀ hcb (by omega) (by omega) (hrb.trans hrN.symm) e hg he
  rw [hsA (fun n k ↦ (hge n k).1) (fun n k ↦ ⟨n + 1 + (2 * n + 1) * k, by dsimp [e1Pos]; ring⟩),
    hsA (fun n k ↦ (hge n k).2.1) (fun n k ↦ ⟨n + (2 * n + 1) * k, by dsimp [e1Neg]; ring⟩),
    hsB (fun n k ↦ (hge n k).2.2.1) (fun m k ↦ ⟨(2 * m + 3) * k, by dsimp [e2Pos]; ring⟩),
    hsB (fun n k ↦ (hge n k).2.2.2) (fun m k ↦ ⟨1 + (2 * m + 3) * k, by dsimp [e2Neg]; ring⟩),
    Finset.sum_comm (f := fun j k ↦ if e1Pos a _ k = N then 1 else 0),
    Finset.sum_comm (f := fun j k ↦ if e1Neg a _ k = N then 1 else 0)]
  push_cast; simp_rw [he1, he2]; ring

/-- Unified vanishing-coefficients theorem for every odd $1 \le a \le 37$ with $a \ne 19$. -/
theorem yStarCoeff_vanishing_of_odd {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37)
    (ha_odd : a % 2 = 1) (ha19 : a ≠ 19) (m : ℕ) :
    yStarCoeff a (38 * m + (a * ((39 - a) / 2)) % 38) = 0 := by
  set r : ℕ := (a * ((39 - a) / 2)) % 38; have hr38 : r < 38 := Nat.mod_lt _ (by norm_num)
  induction m using Nat.strong_induction_on with | ind m ih =>
    have hmul : (yStarSeries a * qFactorSeries).coeff (38 * m + r) = 0 := by
      rw [yStarSeries_mul_qFactorSeries_eq_lambertSeries ha1 ha37, lambertSeries,
        PowerSeries.coeff_mk]; exact lambertCoeff_mod38_eq_zero ha1 ha37 ha_odd ha19 m
    rw [PowerSeries.coeff_mul,
      ← Finset.add_sum_erase _ _ (a := (38 * m + r, 0)) (by simp)] at hmul
    rw [Finset.sum_eq_zero fun ij hij ↦ by
      rcases Finset.mem_erase.mp hij with ⟨hne, hmem⟩; rw [Finset.mem_antidiagonal] at hmem
      by_cases hdvd : 38 ∣ ij.2
      · rcases hdvd with ⟨s, hs⟩
        have hs0 : s ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) (by omega))
        rw [show ij.1 = 38 * (m - s) + r by omega, ← yStarCoeff_def, ih _ (by omega), zero_mul]
      · rw [qFactorSeries_coeff_eq_zero_of_not_dvd hdvd, mul_zero], add_zero,
      qFactorSeries_coeff_zero, mul_one] at hmul; rwa [yStarCoeff_def]

/-! ### Section 6 named coefficient sequences, disproof of row 10, and witness -/

private lemma yStarCoeff_vanish_case {a r : ℕ}
    (h : 1 ≤ a ∧ a ≤ 37 ∧ a % 2 = 1 ∧ a ≠ 19 ∧ (a * ((39 - a) / 2)) % 38 = r) (m : ℕ) :
    yStarCoeff a (38 * m + r) = 0 :=
  h.2.2.2.2 ▸ yStarCoeff_vanishing_of_odd h.1 h.2.1 h.2.2.1 h.2.2.2.1 m
private lemma hasSum_star_case {n a : ℕ} (c : ℕ → ℤ) (hc : ∀ k, c k = yStarCoeff a k)
    (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (ha : 19 - 2 * n = a) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (c k : ℂ) * q ^ k) (order76YStar n q) := by
  simpa only [hc, ← ha] using hasSum_order76YStar hn1 hn9 hq
private lemma hasSum_inv_star_case {n a : ℕ} (c : ℕ → ℤ) (hc : ∀ k, c k = yStarCoeff a k)
    (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (ha : 19 + 2 * n = a) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (c k : ℂ) * q ^ k) (order76YStar n q)⁻¹ := by
  simpa only [hc, ← ha] using hasSum_inv_order76YStar hn1 hn9 hq

/-- Coefficient sequence $\alpha_k$ in the series expansion of $Y_1^*(q)$. -/
noncomputable def alphaCoeff (k : ℕ) : ℤ := yStarCoeff 17 k
/-- Unfolding lemma for `alphaCoeff`. -/
theorem alphaCoeff_def : alphaCoeff = yStarCoeff 17 := by rfl
/-- Coefficient identity `alphaCoeff k = yStarCoeff 17 k`. -/
@[simp] theorem alphaCoeff_apply (k : ℕ) : alphaCoeff k = yStarCoeff 17 k := by rfl
/-- Series expansion $Y_1^*(q) = \sum_{k=0}^\infty \alpha_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_alphaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (alphaCoeff k : ℂ) * q ^ k) (order76YStar 1 q) :=
  hasSum_star_case alphaCoeff alphaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\alpha_{38m+35} = 0$. -/
theorem alphaCoeff_vanishing (m : ℕ) : alphaCoeff (38 * m + 35) = 0 :=
  alphaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\alpha'_k$ in the series expansion of $1 / Y_1^*(q)$. -/
noncomputable def alphaPrimeCoeff (k : ℕ) : ℤ := yStarCoeff 21 k
/-- Unfolding lemma for `alphaPrimeCoeff`. -/
theorem alphaPrimeCoeff_def : alphaPrimeCoeff = yStarCoeff 21 := by rfl
/-- Coefficient identity `alphaPrimeCoeff k = yStarCoeff 21 k`. -/
@[simp] theorem alphaPrimeCoeff_apply (k : ℕ) : alphaPrimeCoeff k = yStarCoeff 21 k := by rfl
/-- Series expansion $1 / Y_1^*(q) = \sum_{k=0}^\infty \alpha'_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_alphaPrimeCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (alphaPrimeCoeff k : ℂ) * q ^ k) (order76YStar 1 q)⁻¹ :=
  hasSum_inv_star_case alphaPrimeCoeff alphaPrimeCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\alpha'_{38m+37} = 0$. -/
theorem alphaPrimeCoeff_vanishing (m : ℕ) : alphaPrimeCoeff (38 * m + 37) = 0 :=
  alphaPrimeCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\beta_k$ in the series expansion of $Y_2^*(q)$. -/
noncomputable def betaCoeff (k : ℕ) : ℤ := yStarCoeff 15 k
/-- Unfolding lemma for `betaCoeff`. -/
theorem betaCoeff_def : betaCoeff = yStarCoeff 15 := by rfl
/-- Coefficient identity `betaCoeff k = yStarCoeff 15 k`. -/
@[simp] theorem betaCoeff_apply (k : ℕ) : betaCoeff k = yStarCoeff 15 k := by rfl
/-- Series expansion $Y_2^*(q) = \sum_{k=0}^\infty \beta_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_betaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (betaCoeff k : ℂ) * q ^ k) (order76YStar 2 q) :=
  hasSum_star_case betaCoeff betaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\beta_{38m+28} = 0$. -/
theorem betaCoeff_vanishing (m : ℕ) : betaCoeff (38 * m + 28) = 0 :=
  betaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\beta'_k$ in the series expansion of $1 / Y_2^*(q)$. -/
noncomputable def betaPrimeCoeff (k : ℕ) : ℤ := yStarCoeff 23 k
/-- Unfolding lemma for `betaPrimeCoeff`. -/
theorem betaPrimeCoeff_def : betaPrimeCoeff = yStarCoeff 23 := by rfl
/-- Coefficient identity `betaPrimeCoeff k = yStarCoeff 23 k`. -/
@[simp] theorem betaPrimeCoeff_apply (k : ℕ) : betaPrimeCoeff k = yStarCoeff 23 k := by rfl
/-- Series expansion $1 / Y_2^*(q) = \sum_{k=0}^\infty \beta'_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_betaPrimeCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (betaPrimeCoeff k : ℂ) * q ^ k) (order76YStar 2 q)⁻¹ :=
  hasSum_inv_star_case betaPrimeCoeff betaPrimeCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\beta'_{38m+32} = 0$. -/
theorem betaPrimeCoeff_vanishing (m : ℕ) : betaPrimeCoeff (38 * m + 32) = 0 :=
  betaPrimeCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\gamma_k$ in the series expansion of $Y_3^*(q)$. -/
noncomputable def gammaCoeff (k : ℕ) : ℤ := yStarCoeff 13 k
/-- Unfolding lemma for `gammaCoeff`. -/
theorem gammaCoeff_def : gammaCoeff = yStarCoeff 13 := by rfl
/-- Coefficient identity `gammaCoeff k = yStarCoeff 13 k`. -/
@[simp] theorem gammaCoeff_apply (k : ℕ) : gammaCoeff k = yStarCoeff 13 k := by rfl
/-- Series expansion $Y_3^*(q) = \sum_{k=0}^\infty \gamma_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_gammaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (gammaCoeff k : ℂ) * q ^ k) (order76YStar 3 q) :=
  hasSum_star_case gammaCoeff gammaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\gamma_{38m+17} = 0$. -/
theorem gammaCoeff_vanishing (m : ℕ) : gammaCoeff (38 * m + 17) = 0 :=
  gammaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\gamma'_k$ in the series expansion of $1 / Y_3^*(q)$. -/
noncomputable def gammaPrimeCoeff (k : ℕ) : ℤ := yStarCoeff 25 k
/-- Unfolding lemma for `gammaPrimeCoeff`. -/
theorem gammaPrimeCoeff_def : gammaPrimeCoeff = yStarCoeff 25 := by rfl
/-- Coefficient identity `gammaPrimeCoeff k = yStarCoeff 25 k`. -/
@[simp] theorem gammaPrimeCoeff_apply (k : ℕ) : gammaPrimeCoeff k = yStarCoeff 25 k := by rfl
/-- Series expansion $1 / Y_3^*(q) = \sum_{k=0}^\infty \gamma'_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_gammaPrimeCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (gammaPrimeCoeff k : ℂ) * q ^ k) (order76YStar 3 q)⁻¹ :=
  hasSum_inv_star_case gammaPrimeCoeff gammaPrimeCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\gamma'_{38m+23} = 0$. -/
theorem gammaPrimeCoeff_vanishing (m : ℕ) : gammaPrimeCoeff (38 * m + 23) = 0 :=
  gammaPrimeCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\delta_k$ in the series expansion of $Y_4^*(q)$. -/
noncomputable def deltaCoeff (k : ℕ) : ℤ := yStarCoeff 11 k
/-- Unfolding lemma for `deltaCoeff`. -/
theorem deltaCoeff_def : deltaCoeff = yStarCoeff 11 := by rfl
/-- Coefficient identity `deltaCoeff k = yStarCoeff 11 k`. -/
@[simp] theorem deltaCoeff_apply (k : ℕ) : deltaCoeff k = yStarCoeff 11 k := by rfl
/-- Series expansion $Y_4^*(q) = \sum_{k=0}^\infty \delta_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_deltaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (deltaCoeff k : ℂ) * q ^ k) (order76YStar 4 q) :=
  hasSum_star_case deltaCoeff deltaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\delta_{38m+2} = 0$. -/
theorem deltaCoeff_vanishing (m : ℕ) : deltaCoeff (38 * m + 2) = 0 :=
  deltaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\delta'_k$ in the series expansion of $1 / Y_4^*(q)$. -/
noncomputable def deltaPrimeCoeff (k : ℕ) : ℤ := yStarCoeff 27 k
/-- Unfolding lemma for `deltaPrimeCoeff`. -/
theorem deltaPrimeCoeff_def : deltaPrimeCoeff = yStarCoeff 27 := by rfl
/-- Coefficient identity `deltaPrimeCoeff k = yStarCoeff 27 k`. -/
@[simp] theorem deltaPrimeCoeff_apply (k : ℕ) : deltaPrimeCoeff k = yStarCoeff 27 k := by rfl
/-- Series expansion $1 / Y_4^*(q) = \sum_{k=0}^\infty \delta'_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_deltaPrimeCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (deltaPrimeCoeff k : ℂ) * q ^ k) (order76YStar 4 q)⁻¹ :=
  hasSum_inv_star_case deltaPrimeCoeff deltaPrimeCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\delta'_{38m+10} = 0$. -/
theorem deltaPrimeCoeff_vanishing (m : ℕ) : deltaPrimeCoeff (38 * m + 10) = 0 :=
  deltaPrimeCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\zeta_k$ in the series expansion of $Y_5^*(q)$. -/
noncomputable def zetaCoeff (k : ℕ) : ℤ := yStarCoeff 9 k
/-- Unfolding lemma for `zetaCoeff`. -/
theorem zetaCoeff_def : zetaCoeff = yStarCoeff 9 := by rfl
/-- Coefficient identity `zetaCoeff k = yStarCoeff 9 k`. -/
@[simp] theorem zetaCoeff_apply (k : ℕ) : zetaCoeff k = yStarCoeff 9 k := by rfl
/-- Series expansion $Y_5^*(q) = \sum_{k=0}^\infty \zeta_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_zetaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (zetaCoeff k : ℂ) * q ^ k) (order76YStar 5 q) :=
  hasSum_star_case zetaCoeff zetaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\zeta_{38m+21} = 0$. -/
theorem zetaCoeff_vanishing (m : ℕ) : zetaCoeff (38 * m + 21) = 0 :=
  zetaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\zeta'_k$ in the series expansion of $1 / Y_5^*(q)$. -/
noncomputable def zetaPrimeCoeff (k : ℕ) : ℤ := yStarCoeff 29 k
/-- Unfolding lemma for `zetaPrimeCoeff`. -/
theorem zetaPrimeCoeff_def : zetaPrimeCoeff = yStarCoeff 29 := by rfl
/-- Coefficient identity `zetaPrimeCoeff k = yStarCoeff 29 k`. -/
@[simp] theorem zetaPrimeCoeff_apply (k : ℕ) : zetaPrimeCoeff k = yStarCoeff 29 k := by rfl
/-- Series expansion $1 / Y_5^*(q) = \sum_{k=0}^\infty \zeta'_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_zetaPrimeCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (zetaPrimeCoeff k : ℂ) * q ^ k) (order76YStar 5 q)⁻¹ :=
  hasSum_inv_star_case zetaPrimeCoeff zetaPrimeCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Sharp repaired vanishing progression $\zeta'_{38m+31} = 0$. -/
theorem zetaPrimeCoeff_vanishing_repaired (m : ℕ) : zetaPrimeCoeff (38 * m + 31) = 0 :=
  zetaPrimeCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\eta_k$ in the series expansion of $Y_6^*(q)$. -/
noncomputable def etaCoeff (k : ℕ) : ℤ := yStarCoeff 7 k
/-- Unfolding lemma for `etaCoeff`. -/
theorem etaCoeff_def : etaCoeff = yStarCoeff 7 := by rfl
/-- Coefficient identity `etaCoeff k = yStarCoeff 7 k`. -/
@[simp] theorem etaCoeff_apply (k : ℕ) : etaCoeff k = yStarCoeff 7 k := by rfl
/-- Series expansion $Y_6^*(q) = \sum_{k=0}^\infty \eta_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_etaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (etaCoeff k : ℂ) * q ^ k) (order76YStar 6 q) :=
  hasSum_star_case etaCoeff etaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\eta_{38m+36} = 0$. -/
theorem etaCoeff_vanishing (m : ℕ) : etaCoeff (38 * m + 36) = 0 :=
  etaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\xi_k$ in the series expansion of $Y_7^*(q)$. -/
noncomputable def xiCoeff (k : ℕ) : ℤ := yStarCoeff 5 k
/-- Unfolding lemma for `xiCoeff`. -/
theorem xiCoeff_def : xiCoeff = yStarCoeff 5 := by rfl
/-- Coefficient identity `xiCoeff k = yStarCoeff 5 k`. -/
@[simp] theorem xiCoeff_apply (k : ℕ) : xiCoeff k = yStarCoeff 5 k := by rfl
/-- Series expansion $Y_7^*(q) = \sum_{k=0}^\infty \xi_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_xiCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (xiCoeff k : ℂ) * q ^ k) (order76YStar 7 q) :=
  hasSum_star_case xiCoeff xiCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\xi_{38m+9} = 0$. -/
theorem xiCoeff_vanishing (m : ℕ) : xiCoeff (38 * m + 9) = 0 :=
  xiCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\lambda_k$ in the series expansion of $Y_8^*(q)$. -/
noncomputable def lambdaCoeff (k : ℕ) : ℤ := yStarCoeff 3 k
/-- Unfolding lemma for `lambdaCoeff`. -/
theorem lambdaCoeff_def : lambdaCoeff = yStarCoeff 3 := by rfl
/-- Coefficient identity `lambdaCoeff k = yStarCoeff 3 k`. -/
@[simp] theorem lambdaCoeff_apply (k : ℕ) : lambdaCoeff k = yStarCoeff 3 k := by rfl
/-- Series expansion $Y_8^*(q) = \sum_{k=0}^\infty \lambda_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_lambdaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (lambdaCoeff k : ℂ) * q ^ k) (order76YStar 8 q) :=
  hasSum_star_case lambdaCoeff lambdaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\lambda_{38m+16} = 0$. -/
theorem lambdaCoeff_vanishing (m : ℕ) : lambdaCoeff (38 * m + 16) = 0 :=
  lambdaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Coefficient sequence $\sigma_k$ in the series expansion of $Y_9^*(q)$. -/
noncomputable def sigmaCoeff (k : ℕ) : ℤ := yStarCoeff 1 k
/-- Unfolding lemma for `sigmaCoeff`. -/
theorem sigmaCoeff_def : sigmaCoeff = yStarCoeff 1 := by rfl
/-- Coefficient identity `sigmaCoeff k = yStarCoeff 1 k`. -/
@[simp] theorem sigmaCoeff_apply (k : ℕ) : sigmaCoeff k = yStarCoeff 1 k := by rfl
/-- Series expansion $Y_9^*(q) = \sum_{k=0}^\infty \sigma_k q^k$ on `‖q‖ < 1`. -/
theorem hasSum_sigmaCoeff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (sigmaCoeff k : ℂ) * q ^ k) (order76YStar 9 q) :=
  hasSum_star_case sigmaCoeff sigmaCoeff_apply (by norm_num) (by norm_num) rfl hq
/-- Vanishing progression $\sigma_{38m+19} = 0$. -/
theorem sigmaCoeff_vanishing (m : ℕ) : sigmaCoeff (38 * m + 19) = 0 :=
  sigmaCoeff_apply _ ▸ yStarCoeff_vanish_case (by decide) m
/-- Bundled vanishing-coefficients theorem across all $14$ integer power-series sequences
associated with $Y_n^*(q)$ ($1 \le n \le 9$) and $1 / Y_n^*(q)$ ($1 \le n \le 5$), using the
sharp repaired residue $31 \pmod{38}$ for $\zeta'$. -/
theorem section6_vanishing_coefficients (m : ℕ) :
    alphaCoeff (38 * m + 35) = 0 ∧ alphaPrimeCoeff (38 * m + 37) = 0 ∧
      betaCoeff (38 * m + 28) = 0 ∧ betaPrimeCoeff (38 * m + 32) = 0 ∧
      gammaCoeff (38 * m + 17) = 0 ∧ gammaPrimeCoeff (38 * m + 23) = 0 ∧
      deltaCoeff (38 * m + 2) = 0 ∧ deltaPrimeCoeff (38 * m + 10) = 0 ∧
      zetaCoeff (38 * m + 21) = 0 ∧ zetaPrimeCoeff (38 * m + 31) = 0 ∧
      etaCoeff (38 * m + 36) = 0 ∧ xiCoeff (38 * m + 9) = 0 ∧
      lambdaCoeff (38 * m + 16) = 0 ∧ sigmaCoeff (38 * m + 19) = 0 :=
  ⟨alphaCoeff_vanishing m, alphaPrimeCoeff_vanishing m, betaCoeff_vanishing m,
    betaPrimeCoeff_vanishing m, gammaCoeff_vanishing m, gammaPrimeCoeff_vanishing m,
    deltaCoeff_vanishing m, deltaPrimeCoeff_vanishing m, zetaCoeff_vanishing m,
    zetaPrimeCoeff_vanishing_repaired m, etaCoeff_vanishing m, xiCoeff_vanishing m,
    lambdaCoeff_vanishing m, sigmaCoeff_vanishing m⟩

private def listCoeff (xs : List ℤ) (k : ℕ) : ℤ := xs[k]?.getD 0
private noncomputable def polyOfList (xs : List ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (listCoeff xs)
private def zipShift (op : ℤ → ℤ → ℤ) (d : ℕ) (xs : List ℤ) : List ℤ :=
  List.zipWith op xs (List.replicate d 0 ++ xs)
private lemma listCoeff_zipShift {N d : ℕ} (op : ℤ → ℤ → ℤ) {xs : List ℤ}
    (hlen : xs.length = N + 1) {k : ℕ} (hk : k ≤ N) : listCoeff (zipShift op d xs) k =
      op (listCoeff xs k) (if d ≤ k then listCoeff xs (k - d) else 0) := by
  have h1 : k < xs.length := by omega
  have h2 : k < (zipShift op d xs).length := by simp [zipShift, h1]
  rw [listCoeff, listCoeff, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1]
  simp only [Option.getD_some, zipShift, List.getElem_zipWith]; congr 1; split_ifs with hdk
  · rw [List.getElem_append_right (by simp; omega)]
    simp [listCoeff, show k - d < xs.length by omega]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
private def mulInvStep (N : ℕ) : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, xs => xs
  | f + 1, d, xs => if d = 0 ∨ N < d then xs else mulInvStep N f (2 * d) (zipShift (· + ·) d xs)
private lemma mulInvStep_length (N : ℕ) : ∀ f d xs, (mulInvStep N f d xs).length = xs.length
  | 0, _, _ => rfl
  | f + 1, d, xs => by
    dsimp only [mulInvStep]; split_ifs <;> [rfl; simp [mulInvStep_length, zipShift]]
private lemma eqUpTo_mulInvStep (N fuel d : ℕ) (hd : d ≠ 0) (xs : List ℤ)
    (hlen : xs.length = N + 1) (hfuel : N + 1 ≤ d * 2 ^ fuel) :
    eqUpTo N (oneSubInv d * polyOfList xs) (polyOfList (mulInvStep N fuel d xs)) := by
  have hbase d (hd : d ≠ 0) (hNd : N < d) xs :
      eqUpTo N (oneSubInv d * polyOfList xs) (polyOfList xs) := fun k hk ↦ by
    have hm := eqUpTo_mul_left (N := N) (fun j hj ↦ by
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
        show (if j = d then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (by omega), sub_zero] :
      eqUpTo N (1 - PowerSeries.X ^ d) 1) (oneSubInv d)
    rw [oneSub_mul_oneSubInv hd, one_mul] at hm
    simpa only [one_mul] using eqUpTo_mul_left (fun j hj ↦ (hm j hj).symm) (polyOfList xs) k hk
  induction fuel generalizing d xs with
  | zero => exact hbase d hd (by simpa using hfuel) xs
  | succ fuel ih =>
    dsimp only [mulInvStep]; split_ifs with h; · exact hbase d hd (h.resolve_left hd) xs
    have h2d : 2 * d ≠ 0 := by omega
    have hstep : oneSubInv d = oneSubInv (2 * d) * (1 + PowerSeries.X ^ d) := by
      conv_lhs => rw [← one_mul (oneSubInv d), ← oneSub_mul_oneSubInv h2d, mul_comm (1 - _),
        show (1 - PowerSeries.X ^ (2 * d) : PowerSeries ℤ) = (1 + PowerSeries.X ^ d) *
          (1 - PowerSeries.X ^ d) by rw [two_mul, pow_add]; ring, mul_assoc, mul_assoc,
        oneSub_mul_oneSubInv hd, mul_one]
    rw [hstep, mul_assoc]; exact fun k hk ↦ (eqUpTo_mul_right (oneSubInv (2 * d)) (fun j hj ↦ by
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
      simp_rw [polyOfList, PowerSeries.coeff_mk]; rw [listCoeff_zipShift (· + ·) hlen hj] :
      eqUpTo N ((1 + PowerSeries.X ^ d) * polyOfList xs)
        (polyOfList (zipShift (· + ·) d xs))) k hk).trans
      (ih (2 * d) h2d _ (by simp [zipShift, hlen]) (by rw [pow_succ'] at hfuel; linarith) k hk)
private def activeNum29 : List ℕ := [29, 47, 105, 123, 181, 199, 257]
private def activeDen29 : List ℕ := [9, 67, 85, 143, 161, 219, 237]
private def evalYStar29 : List ℤ := activeDen29.foldr (mulInvStep 261 9)
  (activeNum29.foldr (zipShift (· - ·)) ((1 : ℤ) :: List.replicate 261 0))
private lemma yStarCoeff_29_261_eq_eval : yStarCoeff 29 261 = listCoeff evalYStar29 261 := by
  have hfold step (fac : ℕ → PowerSeries ℤ) (hs : ∀ d xs, 1 ≤ d → xs.length = 262 →
      (step d xs).length = 262 ∧ eqUpTo 261 (fac d * polyOfList xs) (polyOfList (step d xs)))
      (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) xs (hx : xs.length = 262) :
      (ds.foldr step xs).length = 262 ∧ eqUpTo 261 ((ds.foldr (fun d acc ↦ fac d * acc) 1) *
        polyOfList xs) (polyOfList (ds.foldr step xs)) :=
    ds.rec (fun _ ↦ ⟨hx, by simp [eqUpTo]⟩) (fun d ds ih hds ↦ by
      obtain ⟨hl, he⟩ := ih fun x h ↦ hds x (by simp [h])
      obtain ⟨hl', he'⟩ := hs d _ (hds d (by simp)) hl
      exact ⟨hl', fun k hk ↦ by rw [List.foldr_cons, List.foldr_cons, mul_assoc]; exact
        (eqUpTo_mul_right _ he k hk).trans (he' k hk)⟩) hds
  have hprod a b {S : Finset ℕ} {ds : List ℕ} (f : ℕ → PowerSeries ℤ) (hS : S ⊆ Finset.range 261)
      (hmem : ∀ m < 261, pairModWeight a b 76 (m + 1) = if m ∈ S then 1 else 0)
      (hd : (∏ m ∈ S, f (m + 1)) = ds.foldr (fun d acc ↦ f d * acc) 1) :
      (∏ m ∈ Finset.range 261, f (m + 1) ^ pairModWeight a b 76 (m + 1)) =
        ds.foldr (fun d acc ↦ f d * acc) 1 :=
    ((Finset.prod_subset hS fun m hm hn ↦ by
      simp [hmem m (Finset.mem_range.mp hm), hn]).symm.trans (Finset.prod_congr rfl fun m hm ↦ by
      simp [hmem m (Finset.mem_range.mp (hS hm)), hm])).trans hd
  have hnum := hprod 29 (76 - 29) (S := {28, 46, 104, 122, 180, 198, 256}) (ds := activeNum29)
    (fun d ↦ 1 - PowerSeries.X ^ d) (by decide) (fun m _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, pairModWeight, singleModWeight]
      split_ifs <;> omega) (by simp [activeNum29, Finset.prod_insert])
  have hden := hprod (38 - 29) (38 + 29) (S := {8, 66, 84, 142, 160, 218, 236})
    (ds := activeDen29) oneSubInv (by decide) (fun m _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, pairModWeight, singleModWeight]
      split_ifs <;> omega) (by simp [activeDen29, Finset.prod_insert])
  have h0 : eqUpTo 261 1 (polyOfList ((1 : ℤ) :: List.replicate 261 0)) := fun
    | 0, _ => by simp only [PowerSeries.coeff_one, ↓reduceIte, polyOfList, PowerSeries.coeff_mk,
        listCoeff, List.getElem?_cons_zero, Option.getD_some]
    | k + 1, hk => by rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h
        k.succ_ne_zero, polyOfList, PowerSeries.coeff_mk, listCoeff, List.getElem?_cons_succ,
        List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]; rfl
  obtain ⟨hl1, heq1⟩ := hfold (zipShift (· - ·)) (fun d ↦ 1 - PowerSeries.X ^ d)
    (fun d xs _ hx ↦ ⟨by simp [zipShift, hx], fun k hk ↦ by
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']; simp_rw [polyOfList,
        PowerSeries.coeff_mk]; rw [listCoeff_zipShift (· - ·) hx hk]⟩) activeNum29 (by decide)
    ((1 : ℤ) :: List.replicate 261 0) (by rw [List.length_cons, List.length_replicate])
  obtain ⟨_, heq2⟩ := hfold (mulInvStep 261 9) oneSubInv (fun d xs hd hx ↦ ⟨by
    rw [mulInvStep_length, hx], eqUpTo_mulInvStep 261 9 d (by omega) xs hx (by nlinarith)⟩)
    activeDen29 (by decide) _ hl1
  have hy := (eqUpTo_mul_left (eqUpTo_invWeightedSeries_invPrefix (pairModWeight 29 (76 - 29) 76)
      261) (wps (pairModWeight (38 - 29) (38 + 29) 76)) 261 le_rfl).trans
    (eqUpTo_mul_right _ (fun _ ↦ coeff_wps_eq_prodPrefix _) 261 le_rfl)
  rw [invPrefix, prodPrefix, hnum, hden, mul_comm (activeNum29.foldr _ _)] at hy
  have heq := hy.trans ((eqUpTo_mul_right _ (fun j hj ↦ by
    simpa only [mul_one] using (eqUpTo_mul_right _ h0 j hj).trans (heq1 j hj)) 261
    le_rfl).trans (heq2 261 le_rfl))
  rwa [← yStarSeries_eq_invWeighted, ← yStarCoeff_def, polyOfList, PowerSeries.coeff_mk] at heq

/-- Explicit counterexample at `n = 6` (`38 * 6 + 33 = 261`): $\zeta'_{261} = 1$. -/
theorem zetaPrimeCoeff_261 : zetaPrimeCoeff (38 * 6 + 33) = 1 := by
  rw [zetaPrimeCoeff_apply, yStarCoeff_29_261_eq_eval]; decide
/-- Non-vanishing of $\zeta'_{38 \cdot 6 + 33}$, refuting vanishing along $38n + 33$. -/
theorem zetaPrimeCoeff_38_mul_add_33_ne_zero : zetaPrimeCoeff (38 * 6 + 33) ≠ 0 := by
  rw [zetaPrimeCoeff_261]; norm_num
/-- Disproof of the literal vanishing progression $\forall n, \zeta'_{38n + 33} = 0$ via the
explicit witness `n = 6`. -/
theorem zetaPrimeCoeff_literal_false : ¬ ∀ n : ℕ, zetaPrimeCoeff (38 * n + 33) = 0 :=
  fun h ↦ zetaPrimeCoeff_38_mul_add_33_ne_zero (h 6)
/-- Non-vacuity witness at `q = 1 / 2` instantiating the power-series expansions of $Y_1^*$ and
$1 / Y_5^*$, vanishing progressions, and $\zeta'_{261} = 1$. -/
theorem vanishingCoefficients_nonvacuous_witness :
    (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧
      HasSum (fun k : ℕ ↦ (alphaCoeff k : ℂ) * (1 / 2 : ℂ) ^ k) (order76YStar 1 (1 / 2)) ∧
      HasSum (fun k : ℕ ↦ (zetaPrimeCoeff k : ℂ) * (1 / 2 : ℂ) ^ k)
        (order76YStar 5 (1 / 2))⁻¹ ∧
      alphaCoeff (38 * 0 + 35) = 0 ∧ zetaPrimeCoeff (38 * 0 + 31) = 0 ∧
      zetaPrimeCoeff (38 * 6 + 33) = 1 :=
  ⟨by norm_num, by norm_num, hasSum_alphaCoeff (by norm_num), hasSum_zetaPrimeCoeff (by norm_num),
    alphaCoeff_vanishing 0, zetaPrimeCoeff_vanishing_repaired 0, zetaPrimeCoeff_261⟩

end Papers.arxiv_2607_13600

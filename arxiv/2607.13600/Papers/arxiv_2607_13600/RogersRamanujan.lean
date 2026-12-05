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

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Papers.arxiv_2607_13600.Entry12
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Rogers--Ramanujan Continued Fraction

This module formalizes Equation `\eqref{a1.1}` of Dipika Sarkar, S. N. Fathima, and M. P.
Thejitha, *Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`,
Section 1): the Rogers--Ramanujan continued fraction $R(q)$, its $q$-product and theta-function
representations, and convergence of the continued fraction expansion for `‖q‖ < 1`.

## Main declarations

* `Papers.arxiv_2607_13600.rogersRamanujanR`: $R(q) = q^{1/5} \frac{(q, q^4; q^5)_\infty}{(q^2,
  q^3; q^5)_\infty}$.
* `Papers.arxiv_2607_13600.rogersRamanujanCF`: continued fraction $q^{1/5} / (1 + q / (1 +
  q^2 / (1 + \cdots)))$.
* `Papers.arxiv_2607_13600.rogersRamanujanR_eq_theta`: $R(q) = q^{1/5} f(-q, -q^4) /
  f(-q^2, -q^3)$.
* `Papers.arxiv_2607_13600.rogersRamanujanCF_tendsto`: convergence of `rogersRamanujanCF q`
  to `rogersRamanujanR q` for `‖q‖ < 1`.
* `Papers.arxiv_2607_13600.rogersRamanujan_nonvacuous_witness`: non-vacuity witness at
  `q = 1 / 2`.

## Source correspondence

* Section 1: `rogersRamanujanR`, `rogersRamanujanCF`,
  `rogersRamanujanR_eq_theta`, `rogersRamanujanCF_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

private lemma qPochhammer_mul_split (a q : ℂ) (d N : ℕ) :
    qPochhammer a q (d * N) =
      ∏ r ∈ Finset.range d, qPochhammer (a * q ^ r) (q ^ d) N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, qPochhammer_add, ih]
    have hstep : ∏ r ∈ Finset.range d, qPochhammer (a * q ^ r) (q ^ d) (m + 1) =
        (∏ r ∈ Finset.range d, qPochhammer (a * q ^ r) (q ^ d) m) *
          ∏ r ∈ Finset.range d, (1 - (a * q ^ (d * m)) * q ^ r) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [qPochhammer_succ, ← pow_mul]
      ring
    rw [hstep, qPochhammer_def]

private lemma qPochhammerInf_five_split {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q =
      qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
        qPochhammerInf (q ^ 5) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hlhs : Tendsto (fun N : ℕ ↦ qPochhammer q q (5 * N)) atTop
      (nhds (qPochhammerInf q q)) :=
    (tendsto_qPochhammer hq q).comp
      (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩)
  have hprod : Tendsto (fun N : ℕ ↦
      qPochhammer q (q ^ 5) N * qPochhammer (q ^ 2) (q ^ 5) N *
        qPochhammer (q ^ 3) (q ^ 5) N * qPochhammer (q ^ 4) (q ^ 5) N *
        qPochhammer (q ^ 5) (q ^ 5) N) atTop
      (nhds (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
        qPochhammerInf (q ^ 5) (q ^ 5))) :=
    ((((tendsto_qPochhammer hq5 q).mul (tendsto_qPochhammer hq5 (q ^ 2))).mul
      (tendsto_qPochhammer hq5 (q ^ 3))).mul (tendsto_qPochhammer hq5 (q ^ 4))).mul
      (tendsto_qPochhammer hq5 (q ^ 5))
  have hrhs : Tendsto (fun N : ℕ ↦ qPochhammer q q (5 * N)) atTop
      (nhds (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
        qPochhammerInf (q ^ 5) (q ^ 5))) := by
    refine hprod.congr fun N ↦ ?_
    rw [qPochhammer_mul_split q q 5 N, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [pow_zero, mul_one, pow_one, ← sq, show q * q ^ 2 = q ^ 3 by ring,
      show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring]
  exact tendsto_nhds_unique hlhs hrhs

private noncomputable def rogersRamanujanG (q z : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) * z ^ n / qPochhammer q q n

private lemma jtp_majorant_summable {q : ℂ} (hq : ‖q‖ < 1) (c r : ℝ) (_hc : 0 ≤ c) (hr : 0 < r) :
    Summable fun n : ℕ ↦ c * ‖q‖ ^ (n * (n - 1) / 2) * r ^ n := by
  have hs := (QCalculus.summable_norm_jacobi_triple_product (q := (‖q‖ : ℂ)) (by simpa using hq)
    (z := (r : ℂ)) (Complex.ofReal_ne_zero.mpr hr.ne')).comp_injective Nat.cast_injective
  refine (hs.mul_left c).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  have hdiv : (n : ℤ) * ((n : ℤ) - 1) / 2 = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    cases n with
    | zero => simp
    | succ m =>
      have hev : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = (((m + 1) * m : ℕ) : ℤ) := by
        push_cast; ring
      rw [hev, Nat.add_sub_cancel]; norm_cast
  rw [hdiv]
  simp only [zpow_natCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q), Real.norm_of_nonneg hr.le]
  ring

private lemma summable_norm_rogersRamanujanG {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖q ^ (n ^ 2) * z ^ n / qPochhammer q q n‖ := by
  have hq0 : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let M : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖ + 1
  have hM : ∀ n : ℕ, ‖(qPochhammer q q n)⁻¹‖ ≤ M := fun n ↦ by
    have hb := QCalculus.norm_inv_qPochhammer_le hq hq0 n
    dsimp [M]
    linarith
  have hM0 : 0 ≤ M := by positivity
  have hr0 : 0 < ‖z‖ + 1 := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (jtp_majorant_summable hq M (‖z‖ + 1) hM0 hr0)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow]
  have hexp : n * (n - 1) / 2 ≤ n ^ 2 := by
    have hle : n * (n - 1) ≤ 2 * n ^ 2 := by
      calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := by ring
        _ ≤ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ two_pos
    exact Nat.div_le_of_le_mul hle
  have hq_le : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ (n * (n - 1) / 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hz_le : ‖z‖ ^ n ≤ (‖z‖ + 1) ^ n := by
    gcongr; linarith
  calc ‖q‖ ^ (n ^ 2) * ‖z‖ ^ n * ‖(qPochhammer q q n)⁻¹‖
      = ‖(qPochhammer q q n)⁻¹‖ * ‖q‖ ^ (n ^ 2) * ‖z‖ ^ n := by ring
    _ ≤ M * ‖q‖ ^ (n * (n - 1) / 2) * (‖z‖ + 1) ^ n := by
        gcongr
        exact hM n

private lemma rogersRamanujanG_rec {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    rogersRamanujanG q z =
      rogersRamanujanG q (q * z) + q * z * rogersRamanujanG q (q ^ 2 * z) := by
  have h1 : Summable fun n : ℕ ↦ q ^ (n ^ 2) * z ^ n / qPochhammer q q n :=
    (summable_norm_rogersRamanujanG hq z).of_norm
  have h2 : Summable fun n : ℕ ↦ q ^ (n ^ 2) * (q * z) ^ n / qPochhammer q q n :=
    (summable_norm_rogersRamanujanG hq (q * z)).of_norm
  have hsub := h1.tsum_sub h2
  have hsucc : ∀ m : ℕ, q ^ ((m + 1) ^ 2) * z ^ (m + 1) / qPochhammer q q (m + 1) -
      q ^ ((m + 1) ^ 2) * (q * z) ^ (m + 1) / qPochhammer q q (m + 1) =
      q * z * (q ^ (m ^ 2) * (q ^ 2 * z) ^ m / qPochhammer q q m) := fun m ↦ by
    have hnz1 : 1 - q ^ (m + 1) ≠ 0 := by
      intro h
      have hpow : q ^ (m + 1) = 1 := by linear_combination -h
      have hlt : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      rw [hpow, norm_one] at hlt
      linarith
    rw [qPochhammer_succ, show q * q ^ m = q ^ (m + 1) by rw [← pow_succ']]
    have hnum : q ^ ((m + 1) ^ 2) * z ^ (m + 1) - q ^ ((m + 1) ^ 2) * (q * z) ^ (m + 1) =
        (q * z * (q ^ (m ^ 2) * (q ^ 2 * z) ^ m)) * (1 - q ^ (m + 1)) := by
      rw [mul_pow, mul_pow, pow_succ q m, show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring,
        pow_add, pow_add, pow_one, show (q ^ 2) ^ m = q ^ (2 * m) by rw [← pow_mul]]
      ring
    rw [← sub_div, hnum, mul_div_mul_right _ _ hnz1, mul_div_assoc']
  have hsplit := (h1.sub h2).tsum_eq_zero_add
  simp only [pow_zero, mul_one, qPochhammer_zero, sub_self, zero_add] at hsplit
  have heq : rogersRamanujanG q z - rogersRamanujanG q (q * z) =
      q * z * rogersRamanujanG q (q ^ 2 * z) := by
    calc rogersRamanujanG q z - rogersRamanujanG q (q * z)
        = ∑' n : ℕ, (q ^ (n ^ 2) * z ^ n / qPochhammer q q n -
            q ^ (n ^ 2) * (q * z) ^ n / qPochhammer q q n) := by
          dsimp only [rogersRamanujanG]; exact hsub.symm
      _ = ∑' m : ℕ, (q ^ ((m + 1) ^ 2) * z ^ (m + 1) / qPochhammer q q (m + 1) -
            q ^ ((m + 1) ^ 2) * (q * z) ^ (m + 1) / qPochhammer q q (m + 1)) := hsplit
      _ = ∑' m : ℕ, q * z * (q ^ (m ^ 2) * (q ^ 2 * z) ^ m / qPochhammer q q m) :=
            tsum_congr hsucc
      _ = q * z * rogersRamanujanG q (q ^ 2 * z) := by rw [tsum_mul_left, rogersRamanujanG]
  linear_combination heq

private lemma tsum_even_add_odd_of_summable {g : ℕ → ℂ} (hg : Summable g) :
    ∑' k : ℕ, g k = ∑' m : ℕ, (g (2 * m) + g (2 * m + 1)) := by
  have hev : Summable fun m : ℕ ↦ g (2 * m) :=
    hg.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable fun m : ℕ ↦ g (2 * m + 1) :=
    hg.comp_injective fun _ _ h ↦ by omega
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), g k) atTop (nhds (∑' k : ℕ, g k)) :=
    hg.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩)
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1))) atTop
      (nhds (∑' m : ℕ, (g (2 * m) + g (2 * m + 1)))) :=
    (hev.add hodd).hasSum.tendsto_sum_nat
  have hsum_eq : ∀ N : ℕ,
      ∑ k ∈ Finset.range (2 * N), g k = ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ (hsum_eq N).symm)

private lemma tsum_int_split_of_summable {f : ℤ → ℂ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + ∑' m : ℕ, (f (m + 1 : ℕ) + f (-(m + 1 : ℕ))) := by
  let e : ℕ ≃ ℤ :=
    { toFun := fun k ↦ match k with
        | 0 => 0
        | n + 1 => if Even n then ((n / 2 + 1 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)
      invFun := fun k ↦ match k with
        | .ofNat 0 => 0
        | .ofNat (m + 1) => 2 * m + 1
        | .negSucc m => 2 * m + 2
      left_inv := fun k ↦ by
        cases k with
        | zero => rfl
        | succ n =>
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hev : Even (m + m) := ⟨m, rfl⟩
            dsimp only
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), show (m + m) / 2 = m by omega]
            change 2 * m + 1 = m + m + 1
            omega
          · have hodd : ¬Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
            dsimp only
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)),
              show (2 * m + 1) / 2 = m by omega,
              show (-((m + 1 : ℕ) : ℤ)) = Int.negSucc m by rw [Int.negSucc_eq]; push_cast; ring]
      right_inv := fun k ↦ by
        cases k with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ m =>
            have hev : Even (2 * m) := ⟨m, by ring⟩
            simp only [hev, ↓reduceIte, show 2 * m / 2 = m by omega]
            rfl
        | negSucc m =>
          have hodd : ¬Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
          change (if Even (2 * m + 1) then (((2 * m + 1) / 2 + 1 : ℕ) : ℤ)
            else -(((2 * m + 1) / 2 + 1 : ℕ) : ℤ)) = Int.negSucc m
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)),
            show (2 * m + 1) / 2 = m by omega, Int.negSucc_eq]
          omega }
  have hopt : Summable (f ∘ e) := (e.summable_iff).mpr hf
  have htail : Summable fun n : ℕ ↦ f (e (n + 1)) := hopt.comp_injective Nat.succ_injective
  have he : ∑' c : ℕ, f (e c) = ∑' k : ℤ, f k := e.tsum_eq f
  have hopt_eq : (∑' k : ℕ, f (e k)) = f (e 0) + ∑' k : ℕ, f (e (k + 1)) :=
    hopt.tsum_eq_zero_add
  rw [← he, hopt_eq, tsum_even_add_odd_of_summable htail]
  have he0 : e 0 = 0 := rfl
  rw [he0]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have he1 : e (2 * m + 1) = ((m + 1 : ℕ) : ℤ) := by
    have hev : Even (2 * m) := ⟨m, by ring⟩
    change (if Even (2 * m) then ((2 * m / 2 + 1 : ℕ) : ℤ)
      else -((2 * m / 2 + 1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), show 2 * m / 2 = m by omega]
  have he2 : e (2 * m + 1 + 1) = -((m + 1 : ℕ) : ℤ) := by
    have hodd : ¬Even (2 * m + 1) := fun ⟨r, hr⟩ ↦ by omega
    change (if Even (2 * m + 1) then (((2 * m + 1) / 2 + 1 : ℕ) : ℤ)
      else -(((2 * m + 1) / 2 + 1 : ℕ) : ℤ)) = -((m + 1 : ℕ) : ℤ)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)), show (2 * m + 1) / 2 = m by omega]
  rw [he1, he2]

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ (k ^ 2) = (-1 : ℂ) ^ k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
    have h2 : t + t = 2 * t := by ring
    rw [h1, h2, Even.neg_one_pow ⟨2 * t ^ 2, by ring⟩, Even.neg_one_pow ⟨t, by ring⟩]
  · have h1 : (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 := by ring
    rw [h1, Odd.neg_one_pow ⟨2 * t ^ 2 + 2 * t, rfl⟩, Odd.neg_one_pow ⟨t, rfl⟩]

private lemma tri_slater_exp (r : ℕ) :
    4 * triPos (r : ℤ) + triNeg (r : ℤ) = r + r ^ 2 + r * (3 * r + 1) / 2 ∧
      4 * triPos (-((r + 1 : ℕ) : ℤ)) + triNeg (-((r + 1 : ℕ) : ℤ)) =
        r + r ^ 2 + r * (3 * r + 1) / 2 + (2 * r + 1) := by
  rw [triPos_natCast, triNeg_natCast, triPos_neg, triNeg_neg, triNeg_natCast, triPos_natCast,
    Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega]
  cases r with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
    have hu_rev : (m + 1) * m = 2 * u := by rw [mul_comm]; exact hu
    have hm1 : (m + 1) * (m + 2) = 2 * (u + m + 1) := by
      calc (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        _ = 2 * u + 2 * (m + 1) := by rw [hu]
        _ = 2 * (u + m + 1) := by ring
    have hm1' : (m + 2) * (m + 1) = 2 * (u + m + 1) := by rw [mul_comm]; exact hm1
    have hm2 : (m + 1) * (3 * (m + 1) + 1) = 2 * (3 * u + 2 * m + 2) := by
      calc (m + 1) * (3 * (m + 1) + 1) = 3 * (m * (m + 1)) + 4 * m + 4 := by ring
        _ = 3 * (2 * u) + 4 * m + 4 := by rw [hu]
        _ = 2 * (3 * u + 2 * m + 2) := by ring
    have hm3 : (m + 2) * (m + 3) = 2 * (u + 2 * m + 3) := by
      calc (m + 2) * (m + 3) = m * (m + 1) + 4 * m + 6 := by ring
        _ = 2 * u + 4 * m + 6 := by rw [hu]
        _ = 2 * (u + 2 * m + 3) := by ring
    have hu_sq : (m + 1) ^ 2 = 2 * u + m + 1 := by
      calc (m + 1) ^ 2 = m * (m + 1) + m + 1 := by ring
        _ = 2 * u + m + 1 := by rw [hu]
    rw [hu_rev, hm1, hm1', hm2, hm3, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, hu_sq]
    constructor <;> ring

private lemma rogersRamanujanG_one {q : ℂ} (hq : ‖q‖ < 1) :
    rogersRamanujanG q 1 = (qPochhammerInf₂ q (q ^ 4) (q ^ 5))⁻¹ := by
  have hpair := QCalculus.isBaileyPair_eulerPentagonal
    (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq m)
  have hα_bound : Summable fun r : ℕ ↦ ‖QCalculus.eulerPentagonalAlpha q r‖ * ‖(1 : ℂ)‖ ^ r *
      ‖q‖ ^ (r ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      (jtp_majorant_summable hq 2 1 (by norm_num) one_pos)
    cases r with
    | zero => simp [QCalculus.eulerPentagonalAlpha_zero]
    | succ m =>
      rw [QCalculus.eulerPentagonalAlpha_succ]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one]
      have htri : ‖1 + q ^ (m + 1)‖ ≤ 2 := by
        calc ‖1 + q ^ (m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (m + 1)‖ := norm_add_le _ _
          _ = 1 + ‖q‖ ^ (m + 1) := by rw [norm_one, norm_pow]
          _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := m + 1)]
          _ = 2 := by norm_num
      have hpow_le : ‖q‖ ^ ((m + 1) * (3 * (m + 1) - 1) / 2 + (m + 1) ^ 2) ≤
          ‖q‖ ^ ((m + 1) * (m + 1 - 1) / 2) := by
        apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
        have h1 : (m + 1) * (m + 1 - 1) / 2 ≤ (m + 1) ^ 2 := by
          have : (m + 1) * (m + 1 - 1) ≤ 2 * (m + 1) ^ 2 := by
            calc (m + 1) * (m + 1 - 1) ≤ (m + 1) * (m + 1) :=
                  Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
              _ ≤ 2 * (m + 1) ^ 2 := by ring_nf; omega
          exact Nat.div_le_of_le_mul this
        omega
      calc ‖q‖ ^ ((m + 1) * (3 * (m + 1) - 1) / 2) * ‖1 + q ^ (m + 1)‖ * ‖q‖ ^ ((m + 1) ^ 2)
          ≤ ‖q‖ ^ ((m + 1) * (3 * (m + 1) - 1) / 2) * 2 * ‖q‖ ^ ((m + 1) ^ 2) := by gcongr
        _ = ‖q‖ ^ ((m + 1) * (3 * (m + 1) - 1) / 2 + (m + 1) ^ 2) * 2 := by
            rw [pow_add ‖q‖]; ring
        _ ≤ 2 * ‖q‖ ^ ((m + 1) * (m + 1 - 1) / 2) := by linarith
  have hbailey := QCalculus.tsum_weak_bailey_lemma hpair hq
    (by rw [one_mul]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (by simpa only [norm_one, one_pow, mul_one] using hα_bound)
  have hlhs_eq : (∑' n : ℕ, (1 : ℂ) ^ n * q ^ (n ^ 2) * QCalculus.eulerPentagonalBeta q n) =
      rogersRamanujanG q 1 := by
    rw [rogersRamanujanG]
    refine tsum_congr fun n ↦ ?_
    simp [QCalculus.eulerPentagonalBeta_def, div_eq_mul_inv]
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq23 : ‖(-(q ^ 2)) * (-(q ^ 3))‖ < 1 := by
    rw [neg_mul_neg, show q ^ 2 * q ^ 3 = q ^ 5 by ring]; exact hq5
  have htheta := ramanujanTheta_eq_qPochhammerInf hq23
  have htheta_sum : ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) =
      ∑' r : ℕ, (1 : ℂ) ^ r * q ^ (r ^ 2) * QCalculus.eulerPentagonalAlpha q r := by
    rw [ramanujanTheta_def, tsum_int_split_of_summable (summable_ramanujanTheta hq23)]
    have hzero_term : (-(q ^ 2)) ^ triPos 0 * (-(q ^ 3)) ^ triNeg 0 = 1 := by simp
    have hr_summable :
        Summable fun r : ℕ ↦ (1 : ℂ) ^ r * q ^ (r ^ 2) * QCalculus.eulerPentagonalAlpha q r :=
      QCalculus.summable_weak_bailey_lemma_rhs (a := (1 : ℂ)) (q := q)
        (by simpa only [norm_one, one_pow, mul_one] using hα_bound)
    rw [hr_summable.tsum_eq_zero_add, QCalculus.eulerPentagonalAlpha_zero, hzero_term]
    simp only [one_pow, Nat.zero_pow two_pos, pow_zero, mul_one]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [QCalculus.eulerPentagonalAlpha_succ]
    have hp1 : triPos ((m + 1 : ℕ) : ℤ) = (m + 1) * (m + 2) / 2 := by rw [triPos_natCast]
    have hp2 : triNeg ((m + 1 : ℕ) : ℤ) = (m + 1) * m / 2 := by
      rw [triNeg_natCast, Nat.add_sub_cancel]
    have hp3 : triPos (-((m + 1 : ℕ) : ℤ)) = (m + 1) * m / 2 := by rw [triPos_neg, hp2]
    have hp4 : triNeg (-((m + 1 : ℕ) : ℤ)) = (m + 1) * (m + 2) / 2 := by rw [triNeg_neg, hp1]
    have hsign_pos : (-1 : ℂ) ^ (triPos ((m + 1 : ℕ) : ℤ) + triNeg ((m + 1 : ℕ) : ℤ)) =
        (-1 : ℂ) ^ (m + 1) := by
      rw [triPos_add_triNeg, Int.natAbs_natCast, neg_one_pow_sq]
    have hev_m : Even ((m + 1) * m) := by rw [mul_comm]; exact Nat.even_mul_succ_self m
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp hev_m
    obtain ⟨v, hv⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1))
    have hdiv1 : (m + 1) * m / 2 = u := by rw [hu, Nat.mul_div_cancel_left _ two_pos]
    have hdiv2 : (m + 1) * (m + 2) / 2 = v := by rw [hv, Nat.mul_div_cancel_left _ two_pos]
    have hdiv3 : (m + 1) * (3 * (m + 1) - 1) / 2 = 2 * u + v := by
      have h3 : (m + 1) * (3 * (m + 1) - 1) = 2 * (2 * u + v) := by
        rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
        zify
        have hu' : ((m : ℤ) + 1) * m = 2 * u := by exact_mod_cast hu
        have hv' : ((m : ℤ) + 1) * ((m : ℤ) + 2) = 2 * v := by exact_mod_cast hv
        linear_combination 2 * hu' + hv'
      rw [h3, Nat.mul_div_cancel_left _ two_pos]
    have hsq_m : (m + 1) ^ 2 = u + v := by
      have : (m + 1) * m + (m + 1) * (m + 2) = 2 * (m + 1) ^ 2 := by ring
      omega
    have hvu : v = u + (m + 1) := by
      have : 2 * v = 2 * u + 2 * (m + 1) := by
        zify
        have hu' : ((m : ℤ) + 1) * m = 2 * u := by exact_mod_cast hu
        have hv' : ((m : ℤ) + 1) * ((m : ℤ) + 2) = 2 * v := by exact_mod_cast hv
        linear_combination hu' - hv'
      omega
    have he1 : 2 * v + 3 * u = (m + 1) ^ 2 + (2 * u + v) := by omega
    have he2 : 2 * u + 3 * v = (m + 1) ^ 2 + (2 * u + v) + (m + 1) := by omega
    have hsign_uv : (-1 : ℂ) ^ (v + u) = (-1 : ℂ) ^ (m + 1) := by
      rw [← hdiv1, ← hdiv2, ← hp1, ← hp2, hsign_pos]
    rw [hp1, hp2, hp3, hp4, hdiv1, hdiv2, hdiv3]
    calc (-(q ^ 2)) ^ v * (-(q ^ 3)) ^ u + (-(q ^ 2)) ^ u * (-(q ^ 3)) ^ v
        = ((-1 : ℂ) ^ v * (-1 : ℂ) ^ u) * (q ^ (2 * v) * q ^ (3 * u)) +
            ((-1 : ℂ) ^ u * (-1 : ℂ) ^ v) * (q ^ (2 * u) * q ^ (3 * v)) := by
          rw [neg_eq_neg_one_mul (q ^ 2), neg_eq_neg_one_mul (q ^ 3), mul_pow, mul_pow,
            mul_pow, mul_pow, ← pow_mul q 2, ← pow_mul q 3]; ring
      _ = (-1 : ℂ) ^ (v + u) * q ^ (2 * v + 3 * u) +
            (-1 : ℂ) ^ (v + u) * q ^ (2 * u + 3 * v) := by
          rw [← pow_add (-1 : ℂ), ← pow_add (-1 : ℂ), add_comm u v, ← pow_add q, ← pow_add q]
      _ = (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2 + (2 * u + v)) +
            (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2 + (2 * u + v) + (m + 1)) := by
          rw [hsign_uv, he1, he2]
      _ = 1 * q ^ ((m + 1) ^ 2) *
            ((-1 : ℂ) ^ (m + 1) * q ^ (2 * u + v) * (1 + q ^ (m + 1))) := by
          rw [pow_add, pow_add]; ring
  simp only [one_mul] at hbailey
  rw [hlhs_eq, ← htheta_sum, htheta, qPochhammerInf₃_def, neg_neg, neg_neg,
    show (-(q ^ 2)) * (-(q ^ 3)) = q ^ 5 by ring] at hbailey
  rw [hbailey, qPochhammerInf_five_split hq, qPochhammerInf₂_def]
  have h1 : qPochhammerInf q (q ^ 5) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
  have h2 : qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have h3 : qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have h4 : qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have h5 : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
  field_simp [h1, h2, h3, h4, h5]

private lemma rogersRamanujanG_q {q : ℂ} (hq : ‖q‖ < 1) :
    rogersRamanujanG q q = (qPochhammerInf₂ (q ^ 2) (q ^ 3) (q ^ 5))⁻¹ := by
  have hpair := QCalculus.isBaileyPair_slaterPentagonal
    (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq m)
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1q : 1 - q ≠ 0 := by
    intro h
    have hq1 : q = 1 := by linear_combination -h
    rw [hq1, norm_one] at hq
    linarith
  have hα_bound : Summable fun r : ℕ ↦
      ‖QCalculus.slaterPentagonalAlpha q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      (jtp_majorant_summable hq (2 / ‖1 - q‖) 1 (by positivity) one_pos)
    rw [QCalculus.slaterPentagonalAlpha_def, norm_div, norm_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, mul_one]
    have htri : ‖1 - q ^ (2 * r + 1)‖ ≤ 2 := by
      calc ‖1 - q ^ (2 * r + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * r + 1)‖ := norm_sub_le _ _
        _ = 1 + ‖q‖ ^ (2 * r + 1) := by rw [norm_one, norm_pow]
        _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)]
        _ = 2 := by norm_num
    have hpow_le : ‖q‖ ^ (r * (3 * r + 1) / 2 + r + r ^ 2) ≤ ‖q‖ ^ (r * (r - 1) / 2) := by
      apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
      have h1 : r * (r - 1) / 2 ≤ r ^ 2 := by
        have : r * (r - 1) ≤ 2 * r ^ 2 := by
          calc r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
            _ = r ^ 2 := by ring
            _ ≤ 2 * r ^ 2 := Nat.le_mul_of_pos_left _ two_pos
        exact Nat.div_le_of_le_mul this
      omega
    have hmul : ‖q‖ ^ (r * (3 * r + 1) / 2) * ‖1 - q ^ (2 * r + 1)‖ / ‖1 - q‖ *
        ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) =
        ‖q‖ ^ (r * (3 * r + 1) / 2 + r + r ^ 2) * (‖1 - q ^ (2 * r + 1)‖ / ‖1 - q‖) := by
      rw [pow_add, pow_add]; ring
    rw [hmul]
    have hdiv_le : ‖1 - q ^ (2 * r + 1)‖ / ‖1 - q‖ ≤ 2 / ‖1 - q‖ :=
      div_le_div_of_nonneg_right htri (norm_nonneg _)
    calc ‖q‖ ^ (r * (3 * r + 1) / 2 + r + r ^ 2) * (‖1 - q ^ (2 * r + 1)‖ / ‖1 - q‖)
        ≤ ‖q‖ ^ (r * (r - 1) / 2) * (2 / ‖1 - q‖) :=
          mul_le_mul hpow_le hdiv_le (by positivity) (by positivity)
      _ = 2 / ‖1 - q‖ * ‖q‖ ^ (r * (r - 1) / 2) := by ring
  have hbailey := QCalculus.tsum_weak_bailey_lemma hpair hq
    (by
      rw [← sq]
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero))
    hα_bound
  have hlhs_eq : (∑' n : ℕ, q ^ n * q ^ (n ^ 2) * QCalculus.slaterPentagonalBeta q n) =
      rogersRamanujanG q q := by
    rw [rogersRamanujanG]
    refine tsum_congr fun n ↦ ?_
    simp [QCalculus.slaterPentagonalBeta_def, div_eq_mul_inv, mul_comm (q ^ (n ^ 2)) (q ^ n)]
  have hq14 : ‖(-q) * (-(q ^ 4))‖ < 1 := by
    rw [neg_mul_neg, show q * q ^ 4 = q ^ 5 by ring]; exact hq5
  have htheta := ramanujanTheta_eq_qPochhammerInf hq14
  have hfpos_sum : Summable fun r : ℕ ↦ (-(q ^ 4)) ^ triPos (r : ℤ) * (-q) ^ triNeg (r : ℤ) :=
    (summable_ramanujanTheta (by rw [mul_comm]; exact hq14)).comp_injective Nat.cast_injective
  have hfneg_sum : Summable fun r : ℕ ↦
      (-(q ^ 4)) ^ triPos (-((r + 1 : ℕ) : ℤ)) * (-q) ^ triNeg (-((r + 1 : ℕ) : ℤ)) :=
    (summable_ramanujanTheta (by rw [mul_comm]; exact hq14)).comp_injective fun _ _ h ↦
      Nat.succ.inj (Int.ofNat.inj (neg_injective h))
  have hsplit_term : ∀ r : ℕ,
      (1 - q) * (q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r) =
      (-(q ^ 4)) ^ triPos (r : ℤ) * (-q) ^ triNeg (r : ℤ) +
        (-(q ^ 4)) ^ triPos (-((r + 1 : ℕ) : ℤ)) * (-q) ^ triNeg (-((r + 1 : ℕ) : ℤ)) :=
    fun r ↦ by
      rw [QCalculus.slaterPentagonalAlpha_def]
      obtain ⟨hexp1, hexp2⟩ := tri_slater_exp r
      have hsign1 : (-1 : ℂ) ^ (triPos (r : ℤ) + triNeg (r : ℤ)) = (-1 : ℂ) ^ r := by
        rw [triPos_add_triNeg, Int.natAbs_natCast, neg_one_pow_sq]
      have hsign2 :
          (-1 : ℂ) ^ (triPos (-((r + 1 : ℕ) : ℤ)) + triNeg (-((r + 1 : ℕ) : ℤ))) =
            -((-1 : ℂ) ^ r) := by
        rw [triPos_add_triNeg, Int.natAbs_neg, Int.natAbs_natCast, neg_one_pow_sq, pow_succ]
        ring
      have hterm1 : (-(q ^ 4)) ^ triPos (r : ℤ) * (-q) ^ triNeg (r : ℤ) =
          (-1 : ℂ) ^ r * q ^ (r + r ^ 2 + r * (3 * r + 1) / 2) := by
        rw [neg_eq_neg_one_mul (q ^ 4), neg_eq_neg_one_mul q, mul_pow, mul_pow, ← pow_mul q 4]
        calc ((-1 : ℂ) ^ triPos (r : ℤ) * q ^ (4 * triPos (r : ℤ))) *
              ((-1 : ℂ) ^ triNeg (r : ℤ) * q ^ triNeg (r : ℤ))
            = ((-1 : ℂ) ^ triPos (r : ℤ) * (-1 : ℂ) ^ triNeg (r : ℤ)) *
                (q ^ (4 * triPos (r : ℤ)) * q ^ triNeg (r : ℤ)) := by ring
          _ = (-1 : ℂ) ^ (triPos (r : ℤ) + triNeg (r : ℤ)) *
                q ^ (4 * triPos (r : ℤ) + triNeg (r : ℤ)) := by rw [← pow_add, ← pow_add]
          _ = (-1 : ℂ) ^ r * q ^ (r + r ^ 2 + r * (3 * r + 1) / 2) := by rw [hsign1, hexp1]
      have hterm2 : (-(q ^ 4)) ^ triPos (-((r + 1 : ℕ) : ℤ)) *
            (-q) ^ triNeg (-((r + 1 : ℕ) : ℤ)) =
          -((-1 : ℂ) ^ r * q ^ (r + r ^ 2 + r * (3 * r + 1) / 2) * q ^ (2 * r + 1)) := by
        rw [neg_eq_neg_one_mul (q ^ 4), neg_eq_neg_one_mul q, mul_pow, mul_pow, ← pow_mul q 4]
        calc ((-1 : ℂ) ^ triPos (-((r + 1 : ℕ) : ℤ)) *
                q ^ (4 * triPos (-((r + 1 : ℕ) : ℤ)))) *
              ((-1 : ℂ) ^ triNeg (-((r + 1 : ℕ) : ℤ)) * q ^ triNeg (-((r + 1 : ℕ) : ℤ)))
            = ((-1 : ℂ) ^ triPos (-((r + 1 : ℕ) : ℤ)) *
                  (-1 : ℂ) ^ triNeg (-((r + 1 : ℕ) : ℤ))) *
                (q ^ (4 * triPos (-((r + 1 : ℕ) : ℤ))) *
                  q ^ triNeg (-((r + 1 : ℕ) : ℤ))) := by ring
          _ = (-1 : ℂ) ^ (triPos (-((r + 1 : ℕ) : ℤ)) + triNeg (-((r + 1 : ℕ) : ℤ))) *
                q ^ (4 * triPos (-((r + 1 : ℕ) : ℤ)) + triNeg (-((r + 1 : ℕ) : ℤ))) := by
              rw [← pow_add, ← pow_add]
          _ = -((-1 : ℂ) ^ r * q ^ (r + r ^ 2 + r * (3 * r + 1) / 2) * q ^ (2 * r + 1)) := by
              rw [hsign2, hexp2, pow_add]; ring
      rw [hterm1, hterm2]
      field_simp [h1q]
      ring
  have htheta_sum : ramanujanTheta (-q) (-(q ^ 4)) =
      (1 - q) * ∑' r : ℕ, q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r := by
    rw [ramanujanTheta_comm, ramanujanTheta_def,
      tsum_int_split_of_summable (summable_ramanujanTheta (by rw [mul_comm]; exact hq14))]
    have htsum_eq :
        ∑' r : ℕ, (1 - q) * (q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r) =
          (1 - q) * ∑' r : ℕ, q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r :=
      tsum_mul_left
    rw [← htsum_eq, tsum_congr hsplit_term, hfpos_sum.tsum_add hfneg_sum,
      hfpos_sum.tsum_eq_zero_add]
    have h0 : (-(q ^ 4)) ^ triPos ((0 : ℕ) : ℤ) * (-q) ^ triNeg ((0 : ℕ) : ℤ) = 1 := by simp
    have h0' : (-(q ^ 4)) ^ triPos (0 : ℤ) * (-q) ^ triNeg (0 : ℤ) = 1 := by simp
    rw [h0, h0', add_assoc]
    congr 1
    have htail := (hfpos_sum.comp_injective Nat.succ_injective).tsum_add hfneg_sum
    dsimp only [Function.comp_def] at htail
    simpa only [Nat.succ_eq_add_one] using htail
  have hshift : qPochhammerInf q q = (1 - q) * qPochhammerInf (q ^ 2) q := by
    have hs := qPochhammerInf_eq_mul_shift hq q
    simpa only [← sq] using hs
  rw [hlhs_eq] at hbailey
  have hprod_eq : (1 - q) * qPochhammerInf (q ^ 2) q * rogersRamanujanG q q =
      ramanujanTheta (-q) (-(q ^ 4)) := by
    rw [hbailey, htheta_sum]
    have hq2_nz : qPochhammerInf (q ^ 2) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
    field_simp [hq2_nz]
  rw [← hshift, htheta, qPochhammerInf₃_def, neg_neg, neg_neg,
    show (-q) * (-(q ^ 4)) = q ^ 5 by ring, qPochhammerInf_five_split hq] at hprod_eq
  have h1 : qPochhammerInf q (q ^ 5) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
  have h4 : qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have h5 : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
  have h145_nz : qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
      qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h4) h5
  rw [qPochhammerInf₂_def]
  apply eq_inv_of_mul_eq_one_left
  apply mul_left_cancel₀ h145_nz
  calc qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 5) *
        (rogersRamanujanG q q * (qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5)))
      = qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5) *
          qPochhammerInf (q ^ 4) (q ^ 5) * qPochhammerInf (q ^ 5) (q ^ 5) *
          rogersRamanujanG q q := by ring
    _ = qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
          qPochhammerInf (q ^ 5) (q ^ 5) := hprod_eq
    _ = qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
          qPochhammerInf (q ^ 5) (q ^ 5) * 1 := (mul_one _).symm

/-- The Rogers--Ramanujan continued fraction value
$R(q) = q^{1/5} \frac{(q, q^4; q^5)_\infty}{(q^2, q^3; q^5)_\infty}$. -/
noncomputable def rogersRamanujanR (q : ℂ) : ℂ :=
  q ^ (1 / 5 : ℂ) * (qPochhammerInf₂ q (q ^ 4) (q ^ 5) / qPochhammerInf₂ (q ^ 2) (q ^ 3) (q ^ 5))

/-- Unfolding lemma for `rogersRamanujanR`. -/
theorem rogersRamanujanR_def (q : ℂ) :
    rogersRamanujanR q =
      q ^ (1 / 5 : ℂ) *
        (qPochhammerInf₂ q (q ^ 4) (q ^ 5) / qPochhammerInf₂ (q ^ 2) (q ^ 3) (q ^ 5)) := by
  rfl

/-- Generalized continued fraction expansion of the Rogers--Ramanujan continued fraction:
`0 + q^(1/5) / (1 + q / (1 + q^2 / (1 + ...)))`. -/
noncomputable def rogersRamanujanCF (q : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.cons ⟨q ^ (1 / 5 : ℂ), 1⟩ ⟨fun k ↦ some ⟨q ^ (k + 1), 1⟩, fun h ↦ by cases h⟩⟩

private noncomputable def rrUnitCF (q : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.cons ⟨1, 1⟩ ⟨fun k ↦ some ⟨q ^ (k + 1), 1⟩, fun h ↦ by cases h⟩⟩

/-- Theta-function identity $R(q) = q^{1/5} f(-q, -q^4) / f(-q^2, -q^3)$ for `‖q‖ < 1`. -/
theorem rogersRamanujanR_eq_theta {q : ℂ} (hq : ‖q‖ < 1) :
    rogersRamanujanR q =
      q ^ (1 / 5 : ℂ) *
        (ramanujanTheta (-q) (-(q ^ 4)) / ramanujanTheta (-(q ^ 2)) (-(q ^ 3))) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq14 : ‖(-q) * (-(q ^ 4))‖ < 1 := by
    rw [neg_mul_neg, show q * q ^ 4 = q ^ 5 by ring]; exact hq5
  have hq23 : ‖(-(q ^ 2)) * (-(q ^ 3))‖ < 1 := by
    rw [neg_mul_neg, show q ^ 2 * q ^ 3 = q ^ 5 by ring]; exact hq5
  have h5 : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
  rw [rogersRamanujanR_def, ramanujanTheta_eq_qPochhammerInf hq14,
    ramanujanTheta_eq_qPochhammerInf hq23, qPochhammerInf₃_def, qPochhammerInf₃_def,
    qPochhammerInf₂_def, qPochhammerInf₂_def]
  simp only [neg_neg, show (-q) * (-(q ^ 4)) = q ^ 5 by ring,
    show (-(q ^ 2)) * (-(q ^ 3)) = q ^ 5 by ring]
  rw [mul_div_mul_right _ _ h5]

private lemma rrUnitCF_s_zero (q : ℂ) : (rrUnitCF q).s.get? 0 = some ⟨1, 1⟩ := by rfl
private lemma rrUnitCF_s_succ (q : ℂ) (k : ℕ) :
    (rrUnitCF q).s.get? (k + 1) = some ⟨q ^ (k + 1), 1⟩ := by rfl

private lemma rrUnitCF_nums_zero (q : ℂ) : (rrUnitCF q).nums 0 = 0 := by rfl
private lemma rrUnitCF_dens_zero (q : ℂ) : (rrUnitCF q).dens 0 = 1 := by rfl
private lemma rrUnitCF_nums_one (q : ℂ) : (rrUnitCF q).nums 1 = 1 := by
  rw [GenContFract.first_num_eq (rrUnitCF_s_zero q)]
  change 1 * 0 + 1 = 1
  ring
private lemma rrUnitCF_dens_one (q : ℂ) : (rrUnitCF q).dens 1 = 1 :=
  GenContFract.first_den_eq (rrUnitCF_s_zero q)

private lemma rrUnitCF_nums_succ_succ (q : ℂ) (n : ℕ) :
    (rrUnitCF q).nums (n + 2) = (rrUnitCF q).nums (n + 1) + q ^ (n + 1) * (rrUnitCF q).nums n := by
  simpa using GenContFract.nums_recurrence (rrUnitCF_s_succ q n) rfl rfl

private lemma rrUnitCF_dens_succ_succ (q : ℂ) (n : ℕ) :
    (rrUnitCF q).dens (n + 2) = (rrUnitCF q).dens (n + 1) + q ^ (n + 1) * (rrUnitCF q).dens n := by
  simpa using GenContFract.dens_recurrence (rrUnitCF_s_succ q n) rfl rfl

private lemma rogersRamanujanCF_nums_eq (q : ℂ) (n : ℕ) :
    (rogersRamanujanCF q).nums n = q ^ (1 / 5 : ℂ) * (rrUnitCF q).nums n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => change (0 : ℂ) = q ^ (1 / 5 : ℂ) * 0; rw [mul_zero]
    | 1 =>
      have hs0 : (rogersRamanujanCF q).s.get? 0 = some ⟨q ^ (1 / 5 : ℂ), 1⟩ := rfl
      rw [GenContFract.first_num_eq hs0, rrUnitCF_nums_one]
      change 1 * 0 + q ^ (1 / 5 : ℂ) = q ^ (1 / 5 : ℂ) * 1
      ring
    | m + 2 =>
      have hsm : (rogersRamanujanCF q).s.get? (m + 1) = some ⟨q ^ (m + 1), 1⟩ := rfl
      have hrec := GenContFract.nums_recurrence hsm rfl rfl
      rw [hrec, rrUnitCF_nums_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma rogersRamanujanCF_dens_eq (q : ℂ) (n : ℕ) :
    (rogersRamanujanCF q).dens n = (rrUnitCF q).dens n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      have hs0 : (rogersRamanujanCF q).s.get? 0 = some ⟨q ^ (1 / 5 : ℂ), 1⟩ := rfl
      rw [GenContFract.first_den_eq hs0, rrUnitCF_dens_one]
    | m + 2 =>
      have hsm : (rogersRamanujanCF q).s.get? (m + 1) = some ⟨q ^ (m + 1), 1⟩ := rfl
      have hrec := GenContFract.dens_recurrence hsm rfl rfl
      rw [hrec, rrUnitCF_dens_succ_succ, ih (m + 1) (by omega), ih m (by omega), one_mul]

private lemma rrUnitCF_dens_inv {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (rrUnitCF q).dens (n + 1) * rogersRamanujanG q (q ^ (n + 1)) +
      q ^ (n + 1) * (rrUnitCF q).dens n * rogersRamanujanG q (q ^ (n + 2)) =
      rogersRamanujanG q 1 := by
  induction n with
  | zero =>
    have hrec := rogersRamanujanG_rec hq 1
    simp only [mul_one] at hrec
    rw [rrUnitCF_dens_one, rrUnitCF_dens_zero, one_mul, pow_one, mul_one]
    change rogersRamanujanG q q + q * rogersRamanujanG q (q ^ 2) = rogersRamanujanG q 1
    exact hrec.symm
  | succ m ih =>
    have hrec := rogersRamanujanG_rec hq (q ^ (m + 1))
    have hq1 : q * q ^ (m + 1) = q ^ (m + 2) := by ring
    have hq2 : q ^ 2 * q ^ (m + 1) = q ^ (m + 3) := by ring
    rw [hq1, hq2] at hrec
    rw [rrUnitCF_dens_succ_succ, show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega]
    calc ((rrUnitCF q).dens (m + 1) + q ^ (m + 1) * (rrUnitCF q).dens m) *
            rogersRamanujanG q (q ^ (m + 2)) +
          q ^ (m + 2) * (rrUnitCF q).dens (m + 1) * rogersRamanujanG q (q ^ (m + 3))
        = (rrUnitCF q).dens (m + 1) *
              (rogersRamanujanG q (q ^ (m + 2)) + q ^ (m + 2) * rogersRamanujanG q (q ^ (m + 3))) +
            q ^ (m + 1) * (rrUnitCF q).dens m * rogersRamanujanG q (q ^ (m + 2)) := by ring
      _ = (rrUnitCF q).dens (m + 1) * rogersRamanujanG q (q ^ (m + 1)) +
            q ^ (m + 1) * (rrUnitCF q).dens m * rogersRamanujanG q (q ^ (m + 2)) := by rw [hrec]
      _ = rogersRamanujanG q 1 := ih

private lemma rrUnitCF_nums_inv {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (rrUnitCF q).nums (n + 1) * rogersRamanujanG q (q ^ (n + 1)) +
      q ^ (n + 1) * (rrUnitCF q).nums n * rogersRamanujanG q (q ^ (n + 2)) =
      rogersRamanujanG q q := by
  induction n with
  | zero =>
    rw [rrUnitCF_nums_one, rrUnitCF_nums_zero, one_mul, pow_one, mul_zero, zero_mul, add_zero]
  | succ m ih =>
    have hrec := rogersRamanujanG_rec hq (q ^ (m + 1))
    have hq1 : q * q ^ (m + 1) = q ^ (m + 2) := by ring
    have hq2 : q ^ 2 * q ^ (m + 1) = q ^ (m + 3) := by ring
    rw [hq1, hq2] at hrec
    rw [rrUnitCF_nums_succ_succ, show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega]
    calc ((rrUnitCF q).nums (m + 1) + q ^ (m + 1) * (rrUnitCF q).nums m) *
            rogersRamanujanG q (q ^ (m + 2)) +
          q ^ (m + 2) * (rrUnitCF q).nums (m + 1) * rogersRamanujanG q (q ^ (m + 3))
        = (rrUnitCF q).nums (m + 1) *
              (rogersRamanujanG q (q ^ (m + 2)) + q ^ (m + 2) * rogersRamanujanG q (q ^ (m + 3))) +
            q ^ (m + 1) * (rrUnitCF q).nums m * rogersRamanujanG q (q ^ (m + 2)) := by ring
      _ = (rrUnitCF q).nums (m + 1) * rogersRamanujanG q (q ^ (m + 1)) +
            q ^ (m + 1) * (rrUnitCF q).nums m * rogersRamanujanG q (q ^ (m + 2)) := by rw [hrec]
      _ = rogersRamanujanG q q := ih

private lemma rrUnitCF_norm_bound {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ n : ℕ, ‖(rrUnitCF q).nums n‖ ≤ Real.exp (1 / (1 - ‖q‖))) ∧
      ∀ n : ℕ, ‖(rrUnitCF q).dens n‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
  have hsum : ∀ (X : ℕ → ℂ), ‖X 0‖ ≤ 1 → ‖X 1‖ ≤ 1 →
      (∀ n : ℕ, X (n + 2) = X (n + 1) + q ^ (n + 1) * X n) →
      ∀ n : ℕ, ‖X n‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
    intro X h0 h1 hrec
    have hprod : ∀ n : ℕ, ‖X n‖ ≤ ∏ j ∈ Finset.range n, (1 + ‖q‖ ^ j) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        match n with
        | 0 => simpa using h0
        | 1 =>
          rw [Finset.prod_range_one, pow_zero]
          linarith
        | m + 2 =>
          rw [hrec m, Finset.prod_range_succ]
          have ih1 := ih (m + 1) (by omega)
          have ih0 := ih m (by omega)
          have hle0 : ∏ j ∈ Finset.range m, (1 + ‖q‖ ^ j) ≤
              ∏ j ∈ Finset.range (m + 1), (1 + ‖q‖ ^ j) := by
            rw [Finset.prod_range_succ]
            exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (le_add_of_nonneg_right (by positivity))
          calc ‖X (m + 1) + q ^ (m + 1) * X m‖
              ≤ ‖X (m + 1)‖ + ‖q ^ (m + 1) * X m‖ := norm_add_le _ _
            _ = ‖X (m + 1)‖ + ‖q‖ ^ (m + 1) * ‖X m‖ := by rw [norm_mul, norm_pow]
            _ ≤ (∏ j ∈ Finset.range (m + 1), (1 + ‖q‖ ^ j)) +
                  ‖q‖ ^ (m + 1) * (∏ j ∈ Finset.range (m + 1), (1 + ‖q‖ ^ j)) := by
                refine add_le_add ih1 (mul_le_mul_of_nonneg_left (ih0.trans hle0) (by positivity))
            _ = (∏ j ∈ Finset.range (m + 1), (1 + ‖q‖ ^ j)) * (1 + ‖q‖ ^ (m + 1)) := by ring
    intro n
    have hexp : ∏ j ∈ Finset.range n, (1 + ‖q‖ ^ j) ≤
        ∏ j ∈ Finset.range n, Real.exp (‖q‖ ^ j) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih ?_ (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp (‖q‖ ^ k)
    have hsum_geo : ∑ j ∈ Finset.range n, ‖q‖ ^ j ≤ 1 / (1 - ‖q‖) := by
      have h1q : (0 : ℝ) < 1 - ‖q‖ := sub_pos.mpr hq
      have hgeo : ∀ m : ℕ, (∑ j ∈ Finset.range m, ‖q‖ ^ j) * (1 - ‖q‖) = 1 - ‖q‖ ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      rw [le_div_iff₀ h1q, hgeo n]
      linarith [pow_nonneg (norm_nonneg q) n]
    calc ‖X n‖ ≤ ∏ j ∈ Finset.range n, (1 + ‖q‖ ^ j) := hprod n
      _ ≤ ∏ j ∈ Finset.range n, Real.exp (‖q‖ ^ j) := hexp
      _ = Real.exp (∑ j ∈ Finset.range n, ‖q‖ ^ j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / (1 - ‖q‖)) := Real.exp_le_exp.mpr hsum_geo
  exact ⟨hsum (rrUnitCF q).nums (by rw [rrUnitCF_nums_zero, norm_zero]; norm_num)
      (by rw [rrUnitCF_nums_one, norm_one]) (rrUnitCF_nums_succ_succ q),
    hsum (rrUnitCF q).dens (by rw [rrUnitCF_dens_zero, norm_one])
      (by rw [rrUnitCF_dens_one, norm_one]) (rrUnitCF_dens_succ_succ q)⟩

private lemma tendsto_rogersRamanujanG_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ rogersRamanujanG q (q ^ n)) atTop (nhds 1) := by
  let S : ℝ := ∑' k : ℕ, ‖q ^ ((k + 1) ^ 2) / qPochhammer q q (k + 1)‖
  have hS_sum : Summable fun k : ℕ ↦ ‖q ^ ((k + 1) ^ 2) / qPochhammer q q (k + 1)‖ := by
    have hs := (summable_norm_rogersRamanujanG hq 1).comp_injective Nat.succ_injective
    refine hs.congr fun k ↦ ?_
    simp
  have hbound : ∀ n : ℕ, ‖rogersRamanujanG q (q ^ n) - 1‖ ≤ ‖q‖ ^ n * S := fun n ↦ by
    have hs : Summable fun k : ℕ ↦ q ^ (k ^ 2) * (q ^ n) ^ k / qPochhammer q q k :=
      (summable_norm_rogersRamanujanG hq (q ^ n)).of_norm
    rw [rogersRamanujanG, hs.tsum_eq_zero_add]
    simp only [Nat.zero_pow two_pos, pow_zero, mul_one, qPochhammer_zero, div_one]
    rw [add_sub_cancel_left]
    have hnorm_sum : Summable fun k : ℕ ↦
        ‖q ^ ((k + 1) ^ 2) * (q ^ n) ^ (k + 1) / qPochhammer q q (k + 1)‖ :=
      (summable_norm_rogersRamanujanG hq (q ^ n)).comp_injective Nat.succ_injective
    calc ‖∑' k : ℕ, q ^ ((k + 1) ^ 2) * (q ^ n) ^ (k + 1) / qPochhammer q q (k + 1)‖
        ≤ ∑' k : ℕ, ‖q ^ ((k + 1) ^ 2) * (q ^ n) ^ (k + 1) / qPochhammer q q (k + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ‖q‖ ^ n * ‖q ^ ((k + 1) ^ 2) / qPochhammer q q (k + 1)‖ := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum (hS_sum.mul_left _)
          rw [mul_comm (q ^ ((k + 1) ^ 2)),
            show (q ^ n) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPochhammer q q (k + 1) =
              (q ^ n) ^ (k + 1) * (q ^ ((k + 1) ^ 2) / qPochhammer q q (k + 1)) by ring,
            norm_mul, norm_pow, norm_pow, ← pow_mul]
          refine mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le
              (Nat.le_mul_of_pos_right n (Nat.succ_pos k)))
            (norm_nonneg _)
      _ = ‖q‖ ^ n * S := tsum_mul_left
  have hlim : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * S) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const S
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- Convergence of the Rogers--Ramanujan continued fraction `rogersRamanujanCF q` to
`rogersRamanujanR q` for `‖q‖ < 1`. -/
theorem rogersRamanujanCF_tendsto {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (rogersRamanujanCF q).convs atTop (nhds (rogersRamanujanR q)) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hG0 := rogersRamanujanG_one hq
  have hG1 := rogersRamanujanG_q hq
  have hG_lim := tendsto_rogersRamanujanG_pow hq
  have hG1_lim : Tendsto (fun n : ℕ ↦ rogersRamanujanG q (q ^ (n + 1))) atTop (nhds 1) :=
    hG_lim.comp (tendsto_add_atTop_nat 1)
  have hG2_lim : Tendsto (fun n : ℕ ↦ rogersRamanujanG q (q ^ (n + 2))) atTop (nhds 1) :=
    hG_lim.comp (tendsto_add_atTop_nat 2)
  have hqpow : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa [Function.comp_def, norm_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
          (tendsto_add_atTop_nat 1))
  obtain ⟨hbn, hbd⟩ := rrUnitCF_norm_bound hq
  have hG_bd : ∀ᶠ n in atTop, ‖rogersRamanujanG q (q ^ (n + 2))‖ ≤ 2 := by
    refine (Metric.tendsto_nhds.mp hG2_lim 1 one_pos).mono fun n hn ↦ ?_
    rw [dist_eq_norm] at hn
    calc ‖rogersRamanujanG q (q ^ (n + 2))‖
        = ‖1 + (rogersRamanujanG q (q ^ (n + 2)) - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖rogersRamanujanG q (q ^ (n + 2)) - 1‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have htail_zero : ∀ (X : ℕ → ℂ), (∀ n : ℕ, ‖X n‖ ≤ Real.exp (1 / (1 - ‖q‖))) →
      Tendsto (fun n : ℕ ↦ q ^ (n + 1) * X n * rogersRamanujanG q (q ^ (n + 2)))
        atTop (nhds 0) := by
    intro X hX
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [norm_zero, zero_mul] using
        (hqpow.norm.mul_const (Real.exp (1 / (1 - ‖q‖)) * 2)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    refine hG_bd.mono fun n hn ↦ ?_
    rw [norm_mul, norm_mul]
    calc ‖q ^ (n + 1)‖ * ‖X n‖ * ‖rogersRamanujanG q (q ^ (n + 2))‖
        ≤ ‖q ^ (n + 1)‖ * Real.exp (1 / (1 - ‖q‖)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hX n) (norm_nonneg _)) hn (norm_nonneg _)
            (by positivity)
      _ = ‖q ^ (n + 1)‖ * (Real.exp (1 / (1 - ‖q‖)) * 2) := by ring
  have hdens_prod : Tendsto (fun n : ℕ ↦
      (rrUnitCF q).dens (n + 1) * rogersRamanujanG q (q ^ (n + 1)))
      atTop (nhds (rogersRamanujanG q 1)) := by
    have hsub : (fun n : ℕ ↦ (rrUnitCF q).dens (n + 1) * rogersRamanujanG q (q ^ (n + 1))) =
        fun n ↦ rogersRamanujanG q 1 -
          q ^ (n + 1) * (rrUnitCF q).dens n * rogersRamanujanG q (q ^ (n + 2)) := by
      funext n; linear_combination rrUnitCF_dens_inv hq n
    rw [hsub]
    simpa using tendsto_const_nhds.sub (htail_zero _ hbd)
  have hnums_prod : Tendsto (fun n : ℕ ↦
      (rrUnitCF q).nums (n + 1) * rogersRamanujanG q (q ^ (n + 1)))
      atTop (nhds (rogersRamanujanG q q)) := by
    have hsub : (fun n : ℕ ↦ (rrUnitCF q).nums (n + 1) * rogersRamanujanG q (q ^ (n + 1))) =
        fun n ↦ rogersRamanujanG q q -
          q ^ (n + 1) * (rrUnitCF q).nums n * rogersRamanujanG q (q ^ (n + 2)) := by
      funext n; linear_combination rrUnitCF_nums_inv hq n
    rw [hsub]
    simpa using tendsto_const_nhds.sub (htail_zero _ hbn)
  have hG1_ev : ∀ᶠ n in atTop, rogersRamanujanG q (q ^ (n + 1)) ≠ 0 :=
    hG1_lim.eventually ((continuousAt_id.tendsto).eventually_ne one_ne_zero)
  have hdens_lim : Tendsto (fun n : ℕ ↦ (rrUnitCF q).dens (n + 1)) atTop
      (nhds (rogersRamanujanG q 1)) := by
    have hdiv := hdens_prod.div hG1_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (hG1_ev.mono fun n hn ↦ ?_)
    exact mul_div_cancel_right₀ _ hn
  have hnums_lim : Tendsto (fun n : ℕ ↦ (rrUnitCF q).nums (n + 1)) atTop
      (nhds (rogersRamanujanG q q)) := by
    have hdiv := hnums_prod.div hG1_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (hG1_ev.mono fun n hn ↦ ?_)
    exact mul_div_cancel_right₀ _ hn
  have hG0_nz : rogersRamanujanG q 1 ≠ 0 := by
    rw [hG0, qPochhammerInf₂_def]
    refine inv_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq5
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))))
  have hratio : Tendsto (fun n : ℕ ↦ (rrUnitCF q).nums (n + 1) / (rrUnitCF q).dens (n + 1))
      atTop (nhds (rogersRamanujanG q q / rogersRamanujanG q 1)) :=
    hnums_lim.div hdens_lim hG0_nz
  have hscaled := hratio.const_mul (q ^ (1 / 5 : ℂ))
  have hrhs_eq : q ^ (1 / 5 : ℂ) * (rogersRamanujanG q q / rogersRamanujanG q 1) =
      rogersRamanujanR q := by
    rw [hG0, hG1, rogersRamanujanR_def]
    simp only [div_eq_mul_inv, inv_inv, mul_comm]
  rw [hrhs_eq] at hscaled
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hscaled.congr fun n ↦ ?_
  rw [add_comm n 1, GenContFract.conv_eq_num_div_den, rogersRamanujanCF_nums_eq,
    rogersRamanujanCF_dens_eq]
  ring

/-- Non-vacuity witness for `rogersRamanujanR_eq_theta` and `rogersRamanujanCF_tendsto` at
`q = 1 / 2`. -/
theorem rogersRamanujan_nonvacuous_witness :
    rogersRamanujanR (1 / 2) =
        (1 / 2 : ℂ) ^ (1 / 5 : ℂ) *
          (ramanujanTheta (-(1 / 2)) (-((1 / 2) ^ 4)) /
            ramanujanTheta (-((1 / 2) ^ 2)) (-((1 / 2) ^ 3))) ∧
      Tendsto (rogersRamanujanCF (1 / 2)).convs atTop (nhds (rogersRamanujanR (1 / 2))) :=
  ⟨rogersRamanujanR_eq_theta (by norm_num), rogersRamanujanCF_tendsto (by norm_num)⟩

end Papers.arxiv_2607_13600

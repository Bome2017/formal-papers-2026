module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Riemann's Zeta Law for Greatest Common Divisors

Formalization of Section 6.2 of Cadavid, Hoyos, Jorgenson,
Smajlović, and Vélez (`arXiv:2601.02518v1`): the exact Möbius inversion formula for the
probability that `s` independent uniform integers in `{1, ..., Q}` are globally coprime, the
Dirichlet series identity `∑' d, μ(d) / d^s = 1 / ζ(s)`, the quantitative
`O((δ_{s=2} log Q + 1) / Q)` error bound and limit, and the exact reciprocal zeta values at
`s = 2` and `s = 4`.

## Main declarations

- `Papers.arxiv_2601_02518.coprimeTupleProb`: uniform probability that an `s`-tuple in
  `{1, ..., Q}^s` has `gcd = 1`.
- `Papers.arxiv_2601_02518.coprimeTupleProb_eq_sum_moebius`: exact Möbius inversion identity
  `coprimeTupleProb s Q = Q^{-s} ∑_{d=1}^Q μ(d) ⌊Q/d⌋^s`.
- `Papers.arxiv_2601_02518.tsum_moebius_div_pow_eq_inv_riemannZeta_re`: Dirichlet series
  `∑' d, μ(d) / d^s = 1 / ζ(s)` for `s ≥ 2`.
- `Papers.arxiv_2601_02518.abs_coprimeTupleProb_sub_inv_riemannZeta_le`,
  `Papers.arxiv_2601_02518.coprimeTupleProb_sub_inv_zeta_isBigO`,
  `Papers.arxiv_2601_02518.tendsto_coprimeTupleProb`: quantitative `O((δ_{s=2} log Q + 1) / Q)`
  approximation and `Q → ∞` limit.
- `Papers.arxiv_2601_02518.inv_riemannZeta_two_re`,
  `Papers.arxiv_2601_02518.inv_riemannZeta_four_re`: exact values `1 / ζ(2) = 6 / π^2` and
  `1 / ζ(4) = 90 / π^4`.

## Source correspondence

Corresponds to Subsection 6.2 (Theorem , Remark
) of `main_Jan1_PH_final.tex`
(`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open ArithmeticFunction Filter
open scoped Topology Moebius

/-- The uniform probability that an `s`-tuple `(U_1, ..., U_s) ∈ {1, ..., Q}^s` satisfies
`gcd(U_1, ..., U_s) = 1`. -/
noncomputable def coprimeTupleProb (s Q : ℕ) : ℝ :=
  (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
    fun u ↦ (Finset.univ.gcd u) = 1).card : ℝ) / (Q : ℝ) ^ s

/-- Unfolding lemma for `coprimeTupleProb`. -/
lemma coprimeTupleProb_def (s Q : ℕ) :
    coprimeTupleProb s Q =
      (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
        fun u ↦ (Finset.univ.gcd u) = 1).card : ℝ) / (Q : ℝ) ^ s := by
  unfold coprimeTupleProb; rfl

private lemma card_Icc_dvd (Q d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 Q).filter (d ∣ ·)).card = Q / d := by
  have hbij : ((Finset.Icc 1 Q).filter (d ∣ ·)).card = (Finset.Icc 1 (Q / d)).card := by
    refine Finset.card_bij (fun a _ ↦ a / d) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haI, ⟨k, rfl⟩⟩
      simp only [Finset.mem_Icc] at haI ⊢
      refine ⟨?_, Nat.div_le_div_right haI.2⟩
      have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at haI
      simpa [Nat.mul_div_cancel_left _ hd] using hk
    · intro a₁ ha₁ a₂ ha₂ hEq
      have h1 : d * (a₁ / d) = a₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp ha₁).2
      have h2 : d * (a₂ / d) = a₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp ha₂).2
      rw [← h1, ← h2, hEq]
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨d * b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hb.1,
        (Nat.mul_le_mul_left d hb.2).trans (Nat.mul_div_le Q d)⟩, dvd_mul_right d b⟩,
        Nat.mul_div_cancel_left b hd⟩
  rw [hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (Q / d) 1

private lemma sum_moebius_divisors_eq_ite (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

private lemma card_tuples_dvd (s Q d : ℕ) (hd : 1 ≤ d) :
    (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
      fun u ↦ d ∣ Finset.univ.gcd u).card : ℤ) = ((Q / d : ℕ) : ℤ) ^ s := by
  have hset :
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
        fun u ↦ d ∣ Finset.univ.gcd u) =
        Fintype.piFinset fun _ : Fin s ↦ (Finset.Icc 1 Q).filter (d ∣ ·) := by
    ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.dvd_gcd_iff, Finset.mem_univ,
      forall_const]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hset, Fintype.card_piFinset]
  simp [card_Icc_dvd Q d hd]

private lemma card_coprime_tuples_int (s Q : ℕ) (hs : 1 ≤ s) :
    (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
      fun u ↦ Finset.univ.gcd u = 1).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 Q, (μ d : ℤ) * ((Q / d : ℕ) : ℤ) ^ s := by
  set Ω := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q
  have hgcd_pos : ∀ u ∈ Ω, 1 ≤ Finset.univ.gcd u := by
    intro u hu
    have hne : Finset.univ.gcd u ≠ 0 := by
      intro h0
      have hmem := (Fintype.mem_piFinset.mp hu) ⟨0, hs⟩
      have h1 := (Finset.gcd_eq_zero_iff.mp h0) ⟨0, hs⟩ (Finset.mem_univ _)
      simp only [Finset.mem_Icc] at hmem
      omega
    omega
  have hgcd_le : ∀ u ∈ Ω, Finset.univ.gcd u ≤ Q := by
    intro u hu
    have hmem := (Fintype.mem_piFinset.mp hu) ⟨0, hs⟩
    simp only [Finset.mem_Icc] at hmem
    exact (Nat.le_of_dvd hmem.1 (Finset.gcd_dvd (Finset.mem_univ _))).trans hmem.2
  calc
    ((Ω.filter fun u ↦ Finset.univ.gcd u = 1).card : ℤ)
      = ∑ u ∈ Ω, if Finset.univ.gcd u = 1 then (1 : ℤ) else 0 := by rw [Finset.sum_boole]
    _ = ∑ u ∈ Ω, ∑ d ∈ (Finset.univ.gcd u).divisors, (μ d : ℤ) :=
          Finset.sum_congr rfl fun u _ ↦ (sum_moebius_divisors_eq_ite _).symm
    _ = ∑ u ∈ Ω, ∑ d ∈ Finset.Icc 1 Q, if d ∣ Finset.univ.gcd u then (μ d : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          have hgpos := hgcd_pos u hu
          have hgle := hgcd_le u hu
          exact ⟨fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hgpos,
              (Nat.le_of_dvd hgpos hdvd).trans hgle⟩, hdvd⟩, fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ u ∈ Ω, if d ∣ Finset.univ.gcd u then (μ d : ℤ) else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 Q, (μ d : ℤ) * ((Q / d : ℕ) : ℤ) ^ s := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          exact congrArg ((μ d : ℤ) * ·) (card_tuples_dvd s Q d (Finset.mem_Icc.mp hd).1)

/-- Exact Möbius inversion formula for the coprime tuple probability: for `1 ≤ s`,
`coprimeTupleProb s Q = Q^{-s} ∑_{d=1}^Q μ(d) ⌊Q/d⌋^s`. -/
theorem coprimeTupleProb_eq_sum_moebius {s Q : ℕ} (hs : 1 ≤ s) :
    coprimeTupleProb s Q =
      (1 / (Q : ℝ) ^ s) *
        ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) * ((Q / d : ℕ) : ℝ) ^ s := by
  rw [coprimeTupleProb, one_div, inv_mul_eq_div]
  congr 1
  have hreal : (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
      fun u ↦ Finset.univ.gcd u = 1).card : ℝ) =
      (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 Q).filter
        fun u ↦ Finset.univ.gcd u = 1).card : ℤ) := by norm_cast
  rw [hreal, card_coprime_tuples_int s Q hs]
  push_cast
  rfl

private lemma riemannZeta_nat_im_eq_zero {s : ℕ} (hs : 2 ≤ s) :
    (riemannZeta (s : ℂ)).im = 0 := by
  have h1 : 1 < s := by omega
  rw [zeta_nat_eq_tsum_of_gt_one h1]
  have hreal : (∑' n : ℕ, 1 / (n : ℂ) ^ s) = ((∑' n : ℕ, (1 / (n : ℝ) ^ s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

private lemma abs_moebius_real_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have h1 : |(μ n : ℤ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  exact_mod_cast h1

private lemma summable_moebius_div_pow_real {s : ℕ} (hs : 2 ≤ s) :
    Summable fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ s := by
  have hdom : Summable fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ s := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (show 1 < s by omega)
  refine Summable.of_norm_bounded hdom fun d ↦ ?_
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ s := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hd_nonneg]
  exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) hd_nonneg

/-- For every integer `s ≥ 2`, the Dirichlet series of the Möbius function converges to the
reciprocal of the Riemann zeta function: `∑' d, μ(d) / d^s = 1 / ζ(s)`. -/
theorem tsum_moebius_div_pow_eq_inv_riemannZeta_re {s : ℕ} (hs : 2 ≤ s) :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s) = 1 / (riemannZeta (s : ℂ)).re := by
  have hs_re : 1 < (s : ℂ).re := by
    simpa using (show (1 : ℝ) < (s : ℝ) by exact_mod_cast (show 1 < s by omega))
  have hmul : LSeries (fun n ↦ (μ n : ℂ)) (s : ℂ) * riemannZeta (s : ℂ) = 1 := by
    rw [mul_comm, ← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs_re]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs_re
  have hL_eq :
      LSeries (fun n ↦ (μ n : ℂ)) (s : ℂ) =
        ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp [LSeries.term]
    · simp [LSeries.term, hd, Complex.cpow_natCast]
  have hz_eq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [riemannZeta_nat_im_eq_zero hs]
  have hreal_mul : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s) * (riemannZeta (s : ℂ)).re = 1 := by
    have hc : (((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s) * (riemannZeta (s : ℂ)).re : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_mul, ← hL_eq, ← hz_eq, hmul]
    exact_mod_cast hc
  have hz_ne : (riemannZeta (s : ℂ)).re ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hreal_mul
    norm_num at hreal_mul
  exact eq_div_of_mul_eq hz_ne hreal_mul

private lemma pow_sub_pow_le_mul_sub {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (s : ℕ) :
    x ^ s - y ^ s ≤ (s : ℝ) * x ^ (s - 1) * (x - y) := by
  induction s with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hx : 0 ≤ x := hy.trans hxy
      calc x ^ (m + 2) - y ^ (m + 2)
          = x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by ring
        _ ≤ x * ((m + 1 : ℕ) * x ^ m * (x - y)) + (x - y) * x ^ (m + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hx)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (sub_nonneg.mpr hxy))
        _ = ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * (x - y) := by push_cast; ring

private lemma abs_floor_div_pow_sub_inv_pow_le {s Q d : ℕ} (hQ : 1 ≤ Q) (hd : 1 ≤ d) :
    |(((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s| ≤
      (s : ℝ) / ((Q : ℝ) * (d : ℝ) ^ (s - 1)) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hy_nonneg : (0 : ℝ) ≤ ((Q / d : ℕ) : ℝ) / (Q : ℝ) := by positivity
  have hle : ((Q / d : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / (d : ℝ) := by
    rw [div_le_div_iff₀ hQpos hdpos, one_mul]; exact_mod_cast Nat.div_mul_le_self Q d
  have hdiff : 1 / (d : ℝ) - ((Q / d : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / (Q : ℝ) := by
    have hlt : (Q : ℝ) < ((Q / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast (show Q < (Q / d + 1) * d by
        have := Nat.div_add_mod Q d; have := Nat.mod_lt Q (show 0 < d by omega); nlinarith)
    have hsub : (Q : ℝ) / (d : ℝ) - ((Q / d : ℕ) : ℝ) ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      have : ((Q / d + 1 : ℕ) : ℝ) = ((Q / d : ℕ) : ℝ) + 1 := by push_cast; ring
      nlinarith
    calc 1 / (d : ℝ) - ((Q / d : ℕ) : ℝ) / (Q : ℝ)
        = ((Q : ℝ) / (d : ℝ) - ((Q / d : ℕ) : ℝ)) / (Q : ℝ) := by field_simp [hQpos.ne', hdpos.ne']
      _ ≤ 1 / (Q : ℝ) := div_le_div_of_nonneg_right hsub hQpos.le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy_nonneg hle s))]
  calc (1 / (d : ℝ)) ^ s - (((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s
      ≤ (s : ℝ) * (1 / (d : ℝ)) ^ (s - 1) * (1 / (d : ℝ) - ((Q / d : ℕ) : ℝ) / (Q : ℝ)) :=
        pow_sub_pow_le_mul_sub hy_nonneg hle s
    _ ≤ (s : ℝ) * (1 / (d : ℝ)) ^ (s - 1) * (1 / (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (s : ℝ) / ((Q : ℝ) * (d : ℝ) ^ (s - 1)) := by rw [one_div_pow]; ring

private lemma sum_Icc_inv_pow_le_two {k Q : ℕ} (hk : 2 ≤ k) :
    (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ^ k) ≤ 2 := by
  have hle2 : ∀ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ^ k ≤ 1 / (d : ℝ) ^ 2 := fun d hd ↦ by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 hk)
  refine (Finset.sum_le_sum hle2).trans ?_
  cases Q with
  | zero => simp
  | succ n =>
    suffices htel : ∀ N : ℕ, 1 ≤ N →
        (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [htel (n + 1) (by omega)]
    intro N hN
    induction N with
    | zero => omega
    | succ k ihk =>
      cases k with
      | zero => norm_num
      | succ r =>
        have hI : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
          have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
          have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
          have hr_eq : ((r + 2 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [div_sub_div _ _ hr1.ne' hr2.ne', one_mul, mul_one, hr_eq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (r + 1)
          nlinarith
        linarith [ihk (by omega)]

private lemma hasSum_telescope_inv (Q : ℕ) (hQ : 1 ≤ Q) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + Q : ℕ) : ℝ) - 1 / ((k + Q + 1 : ℕ) : ℝ))
      (1 / (Q : ℝ)) := by
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + Q : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simpa [Nat.cast_add] using
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (Q : ℝ))))
  have h0 : (1 : ℝ) / (Q : ℝ) = 1 / ((0 + Q : ℕ) : ℝ) - 0 := by simp
  rw [h0, hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        (∑ k ∈ Finset.range n,
          ((1 : ℝ) / ((k + Q : ℕ) : ℝ) - 1 / ((k + Q + 1 : ℕ) : ℝ))) =
          1 / ((0 + Q : ℕ) : ℝ) - 1 / ((n + Q : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm,
          show ((m + 1 + Q : ℕ) : ℝ) = ((m + Q + 1 : ℕ) : ℝ) by congr 1; omega]
        ring
    simp_rw [hpart]
    exact tendsto_const_nhds.sub htend
  · intro k
    have h1 : (0 : ℝ) < ((k + Q : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + Q by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by exact_mod_cast Nat.le_succ _))

private lemma tail_inv_pow_le {s Q : ℕ} (hs : 2 ≤ s) (hQ : 1 ≤ Q) :
    (∑' k : ℕ, (1 : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s) ≤ 1 / (Q : ℝ) := by
  have hsumm : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s := by
    have h0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (show 1 < s by omega)
    exact (summable_nat_add_iff (Q + 1)).mpr h0
  have htel := hasSum_telescope_inv Q hQ
  rw [← htel.tsum_eq]
  refine hsumm.tsum_le_tsum (fun k ↦ ?_) htel.summable
  have h1 : (0 : ℝ) < ((k + Q : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + Q by omega)
  have h2 : (0 : ℝ) < ((k + Q + 1 : ℕ) : ℝ) := by positivity
  have hsub : ((k + Q + 1 : ℕ) : ℝ) - ((k + Q : ℕ) : ℝ) = 1 := by push_cast; ring
  have hsq : (1 : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s ≤ 1 / ((k + Q + 1 : ℕ) : ℝ) ^ 2 := by
    have heq : k + (Q + 1) = k + Q + 1 := by omega
    rw [heq]
    have hge1 : (1 : ℝ) ≤ ((k + Q + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + Q + 1 by omega)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hge1 hs)
  refine hsq.trans ?_
  rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, hsub]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : ((k + Q : ℕ) : ℝ) ≤ ((k + Q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  nlinarith

/-- Explicit quantitative error bound for Riemann's zeta law for gcds: for `s ≥ 2` and `Q ≥ 1`,
`|coprimeTupleProb s Q - 1 / ζ(s)| ≤ (2 s + 1) · ((δ_{s=2} log Q + 1) / Q)`. -/
theorem abs_coprimeTupleProb_sub_inv_riemannZeta_le {s Q : ℕ} (hs : 2 ≤ s) (hQ : 1 ≤ Q) :
    |coprimeTupleProb s Q - 1 / (riemannZeta (s : ℂ)).re| ≤
      (2 * s + 1 : ℝ) * (((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ)) := by
  rw [coprimeTupleProb_eq_sum_moebius (by omega),
    ← tsum_moebius_div_pow_eq_inv_riemannZeta_re hs]
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsumm := summable_moebius_div_pow_real hs
  have hsplit := (hsumm.sum_add_tsum_nat_add (Q + 1)).symm
  have hrange :
      (∑ d ∈ Finset.range (Q + 1), (μ d : ℝ) / (d : ℝ) ^ s) =
        ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) / (d : ℝ) ^ s := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos Q)]
    have hIco : Finset.Ico 1 (Q + 1) = Finset.Icc 1 Q := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIco]
    simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_div, zero_add]
  have hprob_rew :
      (1 / (Q : ℝ) ^ s) * (∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) * ((Q / d : ℕ) : ℝ) ^ s) =
        ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) * (((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_pow]
    ring
  rw [hprob_rew, hsplit, hrange]
  have hdecomp :
      (∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) * (((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s) -
        ((∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) / (d : ℝ) ^ s) +
          ∑' k : ℕ, (μ (k + (Q + 1)) : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s) =
      (∑ d ∈ Finset.Icc 1 Q,
        (μ d : ℝ) * ((((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s)) -
        ∑' k : ℕ, (μ (k + (Q + 1)) : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s := by
    rw [← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [one_div_pow]
    ring
  rw [hdecomp]
  have hmain :
      |∑ d ∈ Finset.Icc 1 Q,
        (μ d : ℝ) * ((((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s)| ≤
        (s : ℝ) / (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ^ (s - 1) := by
    calc
      |∑ d ∈ Finset.Icc 1 Q,
          (μ d : ℝ) * ((((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s)|
        ≤ ∑ d ∈ Finset.Icc 1 Q,
            |(μ d : ℝ) * ((((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 Q, (s : ℝ) / ((Q : ℝ) * (d : ℝ) ^ (s - 1)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [abs_mul]
          calc
            |(μ d : ℝ)| * |(((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s|
              ≤ 1 * |(((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s| :=
                mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d) (abs_nonneg _)
            _ = |(((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s| := one_mul _
            _ ≤ (s : ℝ) / ((Q : ℝ) * (d : ℝ) ^ (s - 1)) :=
                abs_floor_div_pow_sub_inv_pow_le hQ (Finset.mem_Icc.mp hd).1
      _ = (s : ℝ) / (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ^ (s - 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by ring
  have htail :
      |∑' k : ℕ, (μ (k + (Q + 1)) : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s| ≤ 1 / (Q : ℝ) := by
    have hsumm_tail : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s := by
      have h0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s := by
        simpa [one_div] using Real.summable_nat_pow_inv.mpr (show 1 < s by omega)
      exact (summable_nat_add_iff (Q + 1)).mpr h0
    have hnorm := norm_tsum_le_tsum_norm ((summable_nat_add_iff (Q + 1)).mpr hsumm).norm
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans <| (Summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff (Q + 1)).mpr hsumm).norm hsumm_tail).trans (tail_inv_pow_le hs hQ)
    have hkn : (0 : ℝ) ≤ ((k + (Q + 1) : ℕ) : ℝ) ^ s := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hkn]
    exact div_le_div_of_nonneg_right (abs_moebius_real_le_one _) hkn
  have hsum_bound :
      (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ^ (s - 1)) ≤
        2 * ((if s = 2 then Real.log (Q : ℝ) else 0) + 1) := by
    by_cases hs2 : s = 2
    · subst hs2
      have hharm : (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ^ (2 - 1)) = (harmonic Q : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by simp
      rw [hharm, ite_eq_left rfl]
      have hlog_nonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      linarith [harmonic_le_one_add_log Q]
    · rw [ite_eq_right hs2, zero_add, mul_one]
      exact sum_Icc_inv_pow_le_two (by omega)
  have hlog_nonneg : 0 ≤ (if s = 2 then Real.log (Q : ℝ) else 0) := by
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast hQ)
    · exact le_rfl
  calc
    |(∑ d ∈ Finset.Icc 1 Q,
        (μ d : ℝ) * ((((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s)) -
        ∑' k : ℕ, (μ (k + (Q + 1)) : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s|
      ≤ |∑ d ∈ Finset.Icc 1 Q,
          (μ d : ℝ) * ((((Q / d : ℕ) : ℝ) / (Q : ℝ)) ^ s - (1 / (d : ℝ)) ^ s)| +
        |∑' k : ℕ, (μ (k + (Q + 1)) : ℝ) / ((k + (Q + 1) : ℕ) : ℝ) ^ s| := abs_sub _ _
    _ ≤ (s : ℝ) / (Q : ℝ) * (2 * ((if s = 2 then Real.log (Q : ℝ) else 0) + 1)) +
        1 / (Q : ℝ) :=
        add_le_add (hmain.trans (mul_le_mul_of_nonneg_left hsum_bound (by positivity))) htail
    _ ≤ (2 * s + 1 : ℝ) * (((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ)) := by
        have h1 : 1 / (Q : ℝ) ≤ ((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hQpos.le
        have h2 : (s : ℝ) / (Q : ℝ) * (2 * ((if s = 2 then Real.log (Q : ℝ) else 0) + 1)) =
            (2 * s : ℝ) * (((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ)) := by ring
        linarith

/-- Riemann's zeta law for greatest common divisors: for fixed `s ≥ 2`, the coprime probability
of `s` independent uniform integers in `{1, ..., Q}` equals `1 / ζ(s) + O((δ_{s=2} log Q + 1) / Q)`
as `Q → ∞`. -/
theorem coprimeTupleProb_sub_inv_zeta_isBigO {s : ℕ} (hs : 2 ≤ s) :
    (fun Q : ℕ ↦ coprimeTupleProb s Q - 1 / (riemannZeta (s : ℂ)).re) =O[atTop]
      fun Q : ℕ ↦ ((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (2 * s + 1 : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  have hnn : 0 ≤ ((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ) := by
    have hlog : 0 ≤ (if s = 2 then Real.log (Q : ℝ) else 0) := by
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast hQ)
      · exact le_rfl
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact abs_coprimeTupleProb_sub_inv_riemannZeta_le hs hQ

/-- Asymptotic limit of the coprime probability: for fixed `s ≥ 2`,
`coprimeTupleProb s Q → 1 / ζ(s)` as `Q → ∞`. -/
theorem tendsto_coprimeTupleProb {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (coprimeTupleProb s) atTop (𝓝 (1 / (riemannZeta (s : ℂ)).re)) := by
  have hzero :
      Tendsto (fun Q : ℕ ↦ ((if s = 2 then Real.log (Q : ℝ) else 0) + 1) / (Q : ℝ))
        atTop (𝓝 0) := by
    have hinv : Tendsto (fun Q : ℕ ↦ (1 : ℝ) / (Q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    by_cases hs2 : s = 2
    · simp only [ite_eq_left hs2]
      have hlog : Tendsto (fun Q : ℕ ↦ Real.log (Q : ℝ) / (Q : ℝ)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simp only [pow_one, one_mul, add_zero] at h
        exact h.comp tendsto_natCast_atTop_atTop
      have hsum := hlog.add hinv
      simp only [add_zero] at hsum
      refine hsum.congr fun Q ↦ ?_
      rw [add_div]
    · simp only [ite_eq_right hs2, zero_add]
      exact hinv
  have hdiff : Tendsto (fun Q : ℕ ↦ coprimeTupleProb s Q - 1 / (riemannZeta (s : ℂ)).re)
      atTop (𝓝 0) :=
    (coprimeTupleProb_sub_inv_zeta_isBigO hs).trans_tendsto hzero
  simpa using hdiff.add_const (1 / (riemannZeta (s : ℂ)).re)

/-- Exact closed form `1 / ζ(2) = 6 / π^2`. -/
theorem inv_riemannZeta_two_re : 1 / (riemannZeta 2).re = 6 / Real.pi ^ 2 := by
  rw [riemannZeta_two]
  have hre : ((Real.pi : ℂ) ^ 2 / 6).re = Real.pi ^ 2 / 6 := by norm_cast
  rw [hre, one_div_div]

/-- Exact closed form `1 / ζ(4) = 90 / π^4`. -/
theorem inv_riemannZeta_four_re : 1 / (riemannZeta 4).re = 90 / Real.pi ^ 4 := by
  rw [riemannZeta_four]
  have hre : ((Real.pi : ℂ) ^ 4 / 90).re = Real.pi ^ 4 / 90 := by norm_cast
  rw [hre, one_div_div]

end Papers.arxiv_2601_02518

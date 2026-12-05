module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import Papers.arxiv_2610_01475.CausalSequence

/-!
# Unconditional $\ell^2(\mathbb{Z})$ Energy Stability and Flux-Sign Counterexample

This module proves unconditional $\ell^2(\mathbb{Z})$ square-summability of the causal fully
discrete DNWR iterates at every iteration $k \in \mathbb{N}$ via discrete summation by parts and
discrete Poincar\'e inequalities, and constructs the symmetric unit-parameter witness separating
the physical $+\lambda_2$ interface flux condition from the literal $-\lambda_2$ display.

## Main declarations

* `Papers.arxiv_2610_01475.summable_sq_dnwrFDErrorSeq`,
  `Papers.arxiv_2610_01475.summable_sq_dnwrSub1Seq`,
  `Papers.arxiv_2610_01475.summable_sq_dnwrSub2Seq`
* `Papers.arxiv_2610_01475.dnwrFDErrorIterLiteralSign`,
  `Papers.arxiv_2610_01475.dnwrFDErrorIterLiteralSign_unit_fixed`,
  `Papers.arxiv_2610_01475.dnwrFDErrorIterLiteralSign_unit_one`,
  `Papers.arxiv_2610_01475.dnwrFDErrorIter_unit_one`

## Source correspondence

* `fullyDiscreteEstimates.tex`:
  * Square-summability of the causal iterates (lines 23--27, 91): `summable_sq_dnwrFDErrorSeq`,
    `summable_sq_dnwrSub1Seq`, `summable_sq_dnwrSub2Seq`.
* `modelProblem.tex`:
  * Literal sign-flipped interface flux display (line 81): `dnwrFDErrorIterLiteralSign`,
    `dnwrFDErrorIterLiteralSign_unit_one`, `dnwrFDErrorIter_unit_one`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01475

/-! ### 5. Unconditional $\ell^2(\mathbb{Z})$ Energy Stability -/

section EnergyStability

private lemma sq_sum_range_le_mul_sum_sq (g : ℕ → ℝ) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, g j) ^ 2 ≤ (m : ℝ) * ∑ j ∈ Finset.range m, (g j) ^ 2
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add_one]
      have ih := sq_sum_range_le_mul_sum_sq g m
      have hCS :
          2 * (∑ j ∈ Finset.range m, g j) * g m ≤
            (1 : ℝ) * ∑ j ∈ Finset.range m, (g j) ^ 2 + (m : ℝ) * (g m) ^ 2 := by
        have hSumSq : 0 ≤ ∑ j ∈ Finset.range m, (g j - g m) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hExp :
            ∑ j ∈ Finset.range m, (g j - g m) ^ 2 =
              ∑ j ∈ Finset.range m, (g j) ^ 2 -
                2 * (∑ j ∈ Finset.range m, g j) * g m +
                (m : ℝ) * (g m) ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith
      nlinarith

private lemma discrete_poincare_sq (n : ℕ) (w : Fin (n + 1) → ℝ) (hw0 : w 0 = 0)
    (i : Fin (n + 1)) :
    (w i) ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n,
      (w ⟨min (j + 1) n, by omega⟩ - w ⟨min j n, by omega⟩) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ w ⟨min k n, by omega⟩
  have hDiffSum : w i - w 0 = ∑ j ∈ Finset.range i.1, (f (j + 1) - f j) := by
    have hTel := Finset.sum_range_sub f i.1
    have hi0 : f 0 = w 0 := by simp [f]
    have hii : f i.1 = w i := by simp [f, min_eq_left (Nat.le_of_lt_succ i.2)]
    rw [hii, hi0] at hTel; exact hTel.symm
  rw [hw0, sub_zero] at hDiffSum
  rw [hDiffSum]
  have hCS := sq_sum_range_le_mul_sum_sq (fun j ↦ f (j + 1) - f j) i.1
  have hSub :
      ∑ j ∈ Finset.range i.1, (f (j + 1) - f j) ^ 2 ≤
        ∑ j ∈ Finset.range n, (f (j + 1) - f j) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
    intro _ _ _; exact sq_nonneg _
  have hiLe : (i.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hSumNonneg : 0 ≤ ∑ j ∈ Finset.range i.1, (f (j + 1) - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    (∑ j ∈ Finset.range i.1, (f (j + 1) - f j)) ^ 2
        ≤ (i.1 : ℝ) * ∑ j ∈ Finset.range i.1, (f (j + 1) - f j) ^ 2 := hCS
    _ ≤ (n : ℝ) * ∑ j ∈ Finset.range i.1, (f (j + 1) - f j) ^ 2 :=
        mul_le_mul_of_nonneg_right hiLe hSumNonneg
    _ ≤ (n : ℝ) * ∑ j ∈ Finset.range n, (f (j + 1) - f j) ^ 2 :=
        mul_le_mul_of_nonneg_left hSub (Nat.cast_nonneg n)

private lemma discrete_summation_by_parts {n : ℕ} (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (hw0 : w 0 = 0) :
    ∑ j ∈ Finset.range n, (w ⟨min (j + 1) n, by omega⟩ - w ⟨min j n, by omega⟩) ^ 2 =
      w ⟨n, by omega⟩ * (w ⟨n, by omega⟩ - w ⟨n - 1, by omega⟩) -
        ∑ j ∈ Finset.range (n - 1),
          w ⟨min (j + 1) n, by omega⟩ *
            (w ⟨min (j + 2) n, by omega⟩ - 2 * w ⟨min (j + 1) n, by omega⟩ +
              w ⟨min j n, by omega⟩) := by
  let f : ℕ → ℝ := fun k ↦ w ⟨min k n, by omega⟩
  have hf0 : f 0 = 0 := by simpa [f] using hw0
  have hSplit :
      ∑ j ∈ Finset.range n, (f (j + 1) - f j) ^ 2 =
        ∑ j ∈ Finset.range n, f (j + 1) * (f (j + 1) - f j) -
          ∑ j ∈ Finset.range n, f j * (f (j + 1) - f j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hn1 : n = (n - 1) + 1 := by omega
  have h1 :
      ∑ j ∈ Finset.range n, f (j + 1) * (f (j + 1) - f j) =
        ∑ j ∈ Finset.range (n - 1), f (j + 1) * (f (j + 1) - f j) +
          f n * (f n - f (n - 1)) := by
    conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
  have h2 :
      ∑ j ∈ Finset.range n, f j * (f (j + 1) - f j) =
        ∑ j ∈ Finset.range (n - 1), f (j + 1) * (f (j + 2) - f (j + 1)) := by
    conv_lhs => rw [hn1, Finset.sum_range_succ']
    simp [hf0]
  have hfn : f n = w ⟨n, by omega⟩ := by simp [f]
  have hfn1 : f (n - 1) = w ⟨n - 1, by omega⟩ := by simp [f]
  have hComb :
      ∑ j ∈ Finset.range (n - 1), f (j + 1) * (f (j + 1) - f j) -
          ∑ j ∈ Finset.range (n - 1), f (j + 1) * (f (j + 2) - f (j + 1)) =
        - ∑ j ∈ Finset.range (n - 1), f (j + 1) * (f (j + 2) - 2 * f (j + 1) + f j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ∑ j ∈ Finset.range n, (f (j + 1) - f j) ^ 2 =
    w ⟨n, by omega⟩ * (w ⟨n, by omega⟩ - w ⟨n - 1, by omega⟩) -
      ∑ j ∈ Finset.range (n - 1), f (j + 1) * (f (j + 2) - 2 * f (j + 1) + f j)
  rw [hSplit, h1, h2, hfn, hfn1]; linarith

private lemma time_diff_sum_nonneg (a : ℕ → ℝ) (ha0 : a 0 = 0) (M : ℕ) :
    0 ≤ ∑ m ∈ Finset.range M, a (m + 1) * (a (m + 1) - a m) := by
  have hStep :
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range M, ((a (m + 1)) ^ 2 - (a m) ^ 2) ≤
        ∑ m ∈ Finset.range M, a (m + 1) * (a (m + 1) - a m) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have hsq : 0 ≤ (a (m + 1) - a m) ^ 2 := sq_nonneg _; linarith
  have hTel : ∑ m ∈ Finset.range M, ((a (m + 1)) ^ 2 - (a m) ^ 2) = (a M) ^ 2 - (a 0) ^ 2 :=
    Finset.sum_range_sub (fun m ↦ (a m) ^ 2) M
  rw [hTel, ha0, zero_pow (by norm_num), sub_zero] at hStep
  have hHalf : 0 ≤ (1 / 2 : ℝ) * (a M) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  exact le_trans hHalf hStep

private lemma summable_int_of_nonneg_of_nonpos_zero {f : ℤ → ℝ}
    (hfNonneg : ∀ n, 0 ≤ f n) (hfZero : ∀ n ≤ 0, f n = 0)
    (hBound : ∃ C : ℝ, ∀ M : ℕ, ∑ m ∈ Finset.range M, f ((m : ℤ) + 1) ≤ C) :
    Summable f := by
  obtain ⟨C, hC⟩ := hBound
  have hNat1 : Summable (fun m : ℕ ↦ f ((m : ℤ) + 1)) :=
    summable_of_sum_range_le (fun m ↦ hfNonneg ((m : ℤ) + 1)) hC
  have hNat : Summable (fun n : ℕ ↦ f n) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add, Nat.cast_one] using hNat1
  have hNeg : Summable (fun n : ℕ ↦ f (-(n : ℤ))) := by
    have hEq : (fun n : ℕ ↦ f (-(n : ℤ))) = 0 := by ext n; exact hfZero (-(n : ℤ)) (by omega)
    rw [hEq]; exact summable_zero
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hNat, hNeg⟩

private lemma summable_sq_linear_comb {f g : ℤ → ℝ} (a b : ℝ)
    (hf : Summable fun n : ℤ ↦ (f n) ^ 2) (hg : Summable fun n : ℤ ↦ (g n) ^ 2) :
    Summable fun n : ℤ ↦ (a * f n + b * g n) ^ 2 := by
  have hDom : Summable fun n : ℤ ↦ 2 * a ^ 2 * (f n) ^ 2 + 2 * b ^ 2 * (g n) ^ 2 :=
    (hf.mul_left (2 * a ^ 2)).add (hg.mul_left (2 * b ^ 2))
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hDom
  have hsq : 0 ≤ (a * f n - b * g n) ^ 2 := sq_nonneg _; linarith

private lemma grad_sum_single_bdry_le {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → ℝ) :
    (w ⟨n, by omega⟩ - w ⟨n - 1, by omega⟩) ^ 2 ≤
      ∑ j ∈ Finset.range n, (w ⟨min (j + 1) n, by omega⟩ - w ⟨min j n, by omega⟩) ^ 2 := by
  let g : ℕ → ℝ := fun j ↦ (w ⟨min (j + 1) n, by omega⟩ - w ⟨min j n, by omega⟩) ^ 2
  have hMem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (Nat.sub_lt hn Nat.zero_lt_one)
  have hSingle := Finset.single_le_sum (f := g) (fun _ _ ↦ sq_nonneg _) hMem
  have hIdx1 : (⟨n, by omega⟩ : Fin (n + 1)) = ⟨min ((n - 1) + 1) n, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hIdx2 : (⟨n - 1, by omega⟩ : Fin (n + 1)) = ⟨min (n - 1) n, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simpa [g, hIdx1, hIdx2] using hSingle

private lemma summable_sq_sub1_of_summable_sq {α₁ lam₁ a Δt : ℝ} {n₁ : ℕ}
    (hα₁ : 0 < α₁) (hlam₁ : 0 < lam₁) (ha : 0 < a) (hΔt : 0 < Δt) (hn₁ : 0 < n₁)
    {h : ℤ → ℝ} (hhSum : Summable fun n : ℤ ↦ (h n) ^ 2)
    {u : ℤ → Fin (n₁ + 2) → ℝ}
    (hu0 : ∀ n ≤ 0, u n = 0) (huLeft : ∀ n, u n 0 = 0) (huInt : ∀ n, u n ⟨n₁, by omega⟩ = h n)
    (huStencil : ∀ (n : ℤ) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₁),
      α₁ * (u n ⟨i, by omega⟩ - u (n - 1) ⟨i, by omega⟩) / Δt -
        (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
          (u n ⟨i + 1, by omega⟩ - 2 * u n ⟨i, by omega⟩ + u n ⟨i - 1, by omega⟩) = 0) :
    ∀ i : Fin (n₁ + 2), Summable fun n : ℤ ↦ (u n i) ^ 2 := by
  have hΔx₁ : 0 < a / (n₁ : ℝ) := div_pos ha (Nat.cast_pos.mpr hn₁)
  have hDiffCoef : 0 < lam₁ / (a / (n₁ : ℝ)) ^ 2 := by positivity
  have hTimeCoef : 0 < α₁ / Δt := by positivity
  have hNatH : Summable fun m : ℕ ↦ (h ((m : ℤ) + 1)) ^ 2 :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hhSum).1
  have hStepEnergy : ∀ m : ℕ,
      (lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2)) *
          ∑ j ∈ Finset.range n₁,
            (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
              u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 +
        (α₁ / Δt) * ∑ j : Fin (n₁ - 1),
          u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
            (u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - u (m : ℤ) ⟨j.1 + 1, by omega⟩) ≤
      (lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2)) * (h ((m : ℤ) + 1)) ^ 2 := by
    intro m
    let w : Fin (n₁ + 1) → ℝ := fun i ↦ u ((m : ℤ) + 1) ⟨i.1, by omega⟩
    have hSBP := discrete_summation_by_parts hn₁ w (huLeft ((m : ℤ) + 1))
    have hPDE :
        (α₁ / Δt) * ∑ j : Fin (n₁ - 1),
            u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
              (u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - u (m : ℤ) ⟨j.1 + 1, by omega⟩) -
          (lam₁ / (a / (n₁ : ℝ)) ^ 2) * ∑ j ∈ Finset.range (n₁ - 1),
            w ⟨min (j + 1) n₁, by omega⟩ *
              (w ⟨min (j + 2) n₁, by omega⟩ - 2 * w ⟨min (j + 1) n₁, by omega⟩ +
                w ⟨min j n₁, by omega⟩) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjlt : j.1 < n₁ - 1 := j.2
      have hSt := huStencil ((m : ℤ) + 1) (j.1 + 1) ⟨by omega, by omega⟩
      rw [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring] at hSt
      have hMul := congr_arg (u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ * ·) hSt
      simp only [mul_zero] at hMul
      dsimp only [w]
      have h0 : (⟨min j.1 n₁, by omega⟩ : Fin (n₁ + 2)) = ⟨j.1 + 1 - 1, by omega⟩ :=
        Fin.ext (by simp [min_eq_left (by omega : j.1 ≤ n₁)])
      have h1 : (⟨min (j.1 + 1) n₁, by omega⟩ : Fin (n₁ + 2)) = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (by simp [min_eq_left (by omega : j.1 + 1 ≤ n₁)])
      have h2 : (⟨min (j.1 + 2) n₁, by omega⟩ : Fin (n₁ + 2)) = ⟨j.1 + 1 + 1, by omega⟩ :=
        Fin.ext (by simp [min_eq_left (by omega : j.1 + 2 ≤ n₁)])
      rw [h0, h1, h2]
      have hEqAlg :
          α₁ / Δt * (u (↑m + 1) ⟨j.1 + 1, by omega⟩ *
              (u (↑m + 1) ⟨j.1 + 1, by omega⟩ - u ↑m ⟨j.1 + 1, by omega⟩)) -
              lam₁ / (a / ↑n₁) ^ 2 * (u (↑m + 1) ⟨j.1 + 1, by omega⟩ *
                (u (↑m + 1) ⟨j.1 + 1 + 1, by omega⟩ - 2 * u (↑m + 1) ⟨j.1 + 1, by omega⟩ +
                  u (↑m + 1) ⟨j.1 + 1 - 1, by omega⟩)) =
            u (↑m + 1) ⟨j.1 + 1, by omega⟩ *
              (α₁ * (u (↑m + 1) ⟨j.1 + 1, by omega⟩ - u ↑m ⟨j.1 + 1, by omega⟩) / Δt -
                lam₁ / (a / ↑n₁) ^ 2 * (u (↑m + 1) ⟨j.1 + 1 + 1, by omega⟩ -
                  2 * u (↑m + 1) ⟨j.1 + 1, by omega⟩ + u (↑m + 1) ⟨j.1 + 1 - 1, by omega⟩)) := by
        ring
      rw [hEqAlg, hMul]
    have hBdry :
        w ⟨n₁, by omega⟩ * (w ⟨n₁, by omega⟩ - w ⟨n₁ - 1, by omega⟩) ≤
          (1 / 2 : ℝ) * (h ((m : ℤ) + 1)) ^ 2 +
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range n₁,
              (w ⟨min (j + 1) n₁, by omega⟩ - w ⟨min j n₁, by omega⟩) ^ 2 := by
      have hwn : w ⟨n₁, by omega⟩ = h ((m : ℤ) + 1) := huInt ((m : ℤ) + 1)
      have hTerm := mul_le_mul_of_nonneg_left (grad_sum_single_bdry_le hn₁ w)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hYoung :
          2 * (w ⟨n₁, by omega⟩ * (w ⟨n₁, by omega⟩ - w ⟨n₁ - 1, by omega⟩)) ≤
            (w ⟨n₁, by omega⟩) ^ 2 + (w ⟨n₁, by omega⟩ - w ⟨n₁ - 1, by omega⟩) ^ 2 := by
        have hsq : 0 ≤ (w ⟨n₁, by omega⟩ - (w ⟨n₁, by omega⟩ - w ⟨n₁ - 1, by omega⟩)) ^ 2 :=
          sq_nonneg _
        linarith
      rw [hwn] at hYoung hTerm ⊢
      linarith [hTerm, hYoung]
    have hMulBdry := mul_le_mul_of_nonneg_left hBdry hDiffCoef.le
    dsimp only [w] at hSBP hPDE hMulBdry
    have hSubEq := congr_arg (lam₁ / (a / (n₁ : ℝ)) ^ 2 * ·) hSBP
    have hDist :
        lam₁ / (a / (n₁ : ℝ)) ^ 2 *
          (u ((m : ℤ) + 1) ⟨n₁, by omega⟩ *
              (u ((m : ℤ) + 1) ⟨n₁, by omega⟩ - u ((m : ℤ) + 1) ⟨n₁ - 1, by omega⟩) -
            ∑ j ∈ Finset.range (n₁ - 1),
              u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ *
                (u ((m : ℤ) + 1) ⟨min (j + 2) n₁, by omega⟩ -
                  2 * u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ +
                  u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩)) =
        lam₁ / (a / (n₁ : ℝ)) ^ 2 *
            (u ((m : ℤ) + 1) ⟨n₁, by omega⟩ *
              (u ((m : ℤ) + 1) ⟨n₁, by omega⟩ - u ((m : ℤ) + 1) ⟨n₁ - 1, by omega⟩)) -
          lam₁ / (a / (n₁ : ℝ)) ^ 2 *
            ∑ j ∈ Finset.range (n₁ - 1),
              u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ *
                (u ((m : ℤ) + 1) ⟨min (j + 2) n₁, by omega⟩ -
                  2 * u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ +
                  u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) := by
      ring
    have hProd :
        lam₁ / (a / (n₁ : ℝ)) ^ 2 *
          (1 / 2 * h ((m : ℤ) + 1) ^ 2 +
            1 / 2 * ∑ j ∈ Finset.range n₁,
              (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
                u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2) =
        lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2) * h ((m : ℤ) + 1) ^ 2 +
          lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2) *
            ∑ j ∈ Finset.range n₁,
              (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
                u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 := by
      ring
    have hHalfEq :
        lam₁ / (a / (n₁ : ℝ)) ^ 2 *
            ∑ j ∈ Finset.range n₁,
              (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
                u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 -
          lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2) *
            ∑ j ∈ Finset.range n₁,
              (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
                u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 =
        lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2) *
          ∑ j ∈ Finset.range n₁,
            (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
              u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 := by ring
    linarith [hMulBdry, hSubEq, hDist, hProd, hPDE, hHalfEq]
  have hSumGrad : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range n₁,
        (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
          u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 ≤
      ∑ m ∈ Finset.range M, (h ((m : ℤ) + 1)) ^ 2 := by
    intro M
    have hSumM := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) ↦ hStepEnergy m
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hSumM
    have hTimeNonneg :
        0 ≤ ∑ m ∈ Finset.range M, ∑ j : Fin (n₁ - 1),
          u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
            (u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - u (m : ℤ) ⟨j.1 + 1, by omega⟩) := by
      rw [Finset.sum_comm]; refine Finset.sum_nonneg fun j _ ↦ ?_
      have ha0 : u (0 : ℤ) ⟨j.1 + 1, by omega⟩ = 0 := by simp [hu0 0 le_rfl]
      simpa using time_diff_sum_nonneg (fun m ↦ u (m : ℤ) ⟨j.1 + 1, by omega⟩) ha0 M
    have hTimeTerm : 0 ≤ (α₁ / Δt) * ∑ m ∈ Finset.range M, ∑ j : Fin (n₁ - 1),
        u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
          (u ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - u (m : ℤ) ⟨j.1 + 1, by omega⟩) :=
      mul_nonneg hTimeCoef.le hTimeNonneg
    have hHalfPos : 0 < lam₁ / (2 * (a / (n₁ : ℝ)) ^ 2) := by positivity
    exact le_of_mul_le_mul_left (by linarith) hHalfPos
  have hLeN1 : ∀ i : ℕ, (hi : i ≤ n₁) → Summable fun n : ℤ ↦ (u n ⟨i, by omega⟩) ^ 2 := by
    intro i hi
    refine summable_int_of_nonneg_of_nonpos_zero (fun _ ↦ sq_nonneg _)
      (fun n hn ↦ by simp [hu0 n hn]) ⟨(n₁ : ℝ) * ∑' m : ℕ, (h ((m : ℤ) + 1)) ^ 2, ?_⟩
    intro M
    have hP :
        ∑ m ∈ Finset.range M, (u ((m : ℤ) + 1) ⟨i, by omega⟩) ^ 2 ≤
          (n₁ : ℝ) * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range n₁,
            (u ((m : ℤ) + 1) ⟨min (j + 1) n₁, by omega⟩ -
              u ((m : ℤ) + 1) ⟨min j n₁, by omega⟩) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      exact discrete_poincare_sq n₁ (fun k ↦ u ((m : ℤ) + 1) ⟨k.1, by omega⟩)
        (huLeft ((m : ℤ) + 1)) ⟨i, by omega⟩
    have hBoundM := hNatH.sum_le_tsum (Finset.range M) (fun _ _ ↦ sq_nonneg _)
    calc
      ∑ m ∈ Finset.range M, (u ((m : ℤ) + 1) ⟨i, by omega⟩) ^ 2
          ≤ (n₁ : ℝ) * ∑ m ∈ Finset.range M, (h ((m : ℤ) + 1)) ^ 2 :=
            le_trans hP (mul_le_mul_of_nonneg_left (hSumGrad M) (Nat.cast_nonneg n₁))
      _ ≤ (n₁ : ℝ) * ∑' m : ℕ, (h ((m : ℤ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hBoundM (Nat.cast_nonneg n₁)
  intro i
  by_cases hi : i.1 ≤ n₁
  · exact hLeN1 i.1 hi
  · have hiEq : i.1 = n₁ + 1 := by omega
    rw [show i = ⟨n₁ + 1, by omega⟩ from Fin.ext hiEq]
    have hGhostEq : ∀ n : ℤ,
        u n ⟨n₁ + 1, by omega⟩ =
          ghostPointValue α₁ lam₁ (a / (n₁ : ℝ)) Δt (u (n - 1) ⟨n₁, by omega⟩)
            (u n ⟨n₁, by omega⟩) (u n ⟨n₁ - 1, by omega⟩) := fun n ↦
      (centeredImplicitEuler_eq_zero_iff_eq_ghostPointValue hlam₁.ne' hΔx₁.ne' hΔt.ne'
        (u (n - 1) ⟨n₁, by omega⟩) (u n ⟨n₁, by omega⟩) (u n ⟨n₁ - 1, by omega⟩)
        (u n ⟨n₁ + 1, by omega⟩)).mp (huStencil n n₁ ⟨hn₁, le_rfl⟩)
    let c := α₁ * (a / (n₁ : ℝ)) ^ 2 / (lam₁ * Δt)
    have hRewrite :
        (fun n : ℤ ↦ (u n ⟨n₁ + 1, by omega⟩) ^ 2) =
          fun n : ℤ ↦ ((c + 2) * h n + 1 * (-c * h (n - 1) - u n ⟨n₁ - 1, by omega⟩)) ^ 2 := by
      ext n
      rw [hGhostEq n, ghostPointValue_def, huInt n, huInt (n - 1)]
      dsimp only [c]
      ring
    rw [hRewrite]
    refine summable_sq_linear_comb (c + 2) 1 hhSum ?_
    have hSub :
        (fun n : ℤ ↦ (-c * h (n - 1) - u n ⟨n₁ - 1, by omega⟩) ^ 2) =
          fun n : ℤ ↦ (-c * h (n - 1) + (-1) * u n ⟨n₁ - 1, by omega⟩) ^ 2 := by
      ext n; ring
    rw [hSub]
    exact summable_sq_linear_comb (-c) (-1) ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hhSum)
      (hLeN1 (n₁ - 1) (by omega))

private lemma summable_sq_sub2_of_summable_sq {α₂ lam₂ b Δt : ℝ} {n₂ : ℕ}
    (hα₂ : 0 < α₂) (hlam₂ : 0 < lam₂) (hb : 0 < b) (hΔt : 0 < Δt) (hn₂ : 0 < n₂)
    {flux : ℤ → ℝ} (hFluxSum : Summable fun n : ℤ ↦ (flux n) ^ 2)
    {v : ℤ → Fin (n₂ + 2) → ℝ}
    (hv0 : ∀ n ≤ 0, v n = 0) (hvLeft : ∀ n, v n 0 = 0)
    (hvStencil : ∀ (n : ℤ) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₂),
      α₂ * (v n ⟨i, by omega⟩ - v (n - 1) ⟨i, by omega⟩) / Δt -
        (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
          (v n ⟨i + 1, by omega⟩ - 2 * v n ⟨i, by omega⟩ + v n ⟨i - 1, by omega⟩) = 0)
    (hvFlux : ∀ n : ℤ,
      lam₂ * (v n ⟨n₂ + 1, by omega⟩ - v n ⟨n₂ - 1, by omega⟩) / (2 * (b / (n₂ : ℝ))) +
        flux n = 0) :
    ∀ i : Fin (n₂ + 2), Summable fun n : ℤ ↦ (v n i) ^ 2 := by
  have hΔx₂ : 0 < b / (n₂ : ℝ) := div_pos hb (Nat.cast_pos.mpr hn₂)
  have hTimeCoef : 0 < α₂ / Δt := by positivity
  have hNatFlux : Summable fun m : ℕ ↦ (flux ((m : ℤ) + 1)) ^ 2 :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hFluxSum).1
  have hStepEnergy : ∀ m : ℕ,
      (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2)) *
          ∑ j ∈ Finset.range n₂,
            (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
              v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 +
        (α₂ / Δt) *
          (∑ j : Fin (n₂ - 1),
            v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
              (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - v (m : ℤ) ⟨j.1 + 1, by omega⟩) +
            (1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
              (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩)) ≤
      ((n₂ : ℝ) / (2 * lam₂)) * (flux ((m : ℤ) + 1)) ^ 2 := by
    intro m
    let w : Fin (n₂ + 1) → ℝ := fun i ↦ v ((m : ℤ) + 1) ⟨i.1, by omega⟩
    have hSBP := discrete_summation_by_parts hn₂ w (hvLeft ((m : ℤ) + 1))
    have hPDEInt :
        (α₂ / Δt) * ∑ j : Fin (n₂ - 1),
            v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
              (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - v (m : ℤ) ⟨j.1 + 1, by omega⟩) -
          (lam₂ / (b / (n₂ : ℝ)) ^ 2) * ∑ j ∈ Finset.range (n₂ - 1),
            w ⟨min (j + 1) n₂, by omega⟩ *
              (w ⟨min (j + 2) n₂, by omega⟩ - 2 * w ⟨min (j + 1) n₂, by omega⟩ +
                w ⟨min j n₂, by omega⟩) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjlt : j.1 < n₂ - 1 := j.2
      have hSt := hvStencil ((m : ℤ) + 1) (j.1 + 1) ⟨by omega, by omega⟩
      rw [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring] at hSt
      have hMul := congr_arg (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ * ·) hSt
      simp only [mul_zero] at hMul
      dsimp only [w]
      have h0 : (⟨min j.1 n₂, by omega⟩ : Fin (n₂ + 2)) = ⟨j.1 + 1 - 1, by omega⟩ :=
        Fin.ext (by simp [min_eq_left (by omega : j.1 ≤ n₂)])
      have h1 : (⟨min (j.1 + 1) n₂, by omega⟩ : Fin (n₂ + 2)) = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (by simp [min_eq_left (by omega : j.1 + 1 ≤ n₂)])
      have h2 : (⟨min (j.1 + 2) n₂, by omega⟩ : Fin (n₂ + 2)) = ⟨j.1 + 1 + 1, by omega⟩ :=
        Fin.ext (by simp [min_eq_left (by omega : j.1 + 2 ≤ n₂)])
      rw [h0, h1, h2]
      have hEqAlg :
          α₂ / Δt * (v (↑m + 1) ⟨j.1 + 1, by omega⟩ *
              (v (↑m + 1) ⟨j.1 + 1, by omega⟩ - v ↑m ⟨j.1 + 1, by omega⟩)) -
              lam₂ / (b / ↑n₂) ^ 2 * (v (↑m + 1) ⟨j.1 + 1, by omega⟩ *
                (v (↑m + 1) ⟨j.1 + 1 + 1, by omega⟩ - 2 * v (↑m + 1) ⟨j.1 + 1, by omega⟩ +
                  v (↑m + 1) ⟨j.1 + 1 - 1, by omega⟩)) =
            v (↑m + 1) ⟨j.1 + 1, by omega⟩ *
              (α₂ * (v (↑m + 1) ⟨j.1 + 1, by omega⟩ - v ↑m ⟨j.1 + 1, by omega⟩) / Δt -
                lam₂ / (b / ↑n₂) ^ 2 * (v (↑m + 1) ⟨j.1 + 1 + 1, by omega⟩ -
                  2 * v (↑m + 1) ⟨j.1 + 1, by omega⟩ + v (↑m + 1) ⟨j.1 + 1 - 1, by omega⟩)) := by
        ring
      rw [hEqAlg, hMul]
    have hEndSt := hvStencil ((m : ℤ) + 1) n₂ ⟨hn₂, le_rfl⟩
    rw [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring] at hEndSt
    have hEndFl := hvFlux ((m : ℤ) + 1)
    have hEndCombined :
        (α₂ / Δt) * ((1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
            (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩)) +
          (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
            (w ⟨n₂, by omega⟩ * (w ⟨n₂, by omega⟩ - w ⟨n₂ - 1, by omega⟩)) +
          (1 / (b / (n₂ : ℝ))) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ * flux ((m : ℤ) + 1) = 0 := by
      have hEndFl' :
          (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
              (v ((m : ℤ) + 1) ⟨n₂ + 1, by omega⟩ - v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩) / 2 +
            (1 / (b / (n₂ : ℝ))) * flux ((m : ℤ) + 1) = 0 := by
        have hEq := congr_arg (· / (b / (n₂ : ℝ))) hEndFl
        have hAlg :
            (lam₂ * (v ((m : ℤ) + 1) ⟨n₂ + 1, by omega⟩ -
                v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩) / (2 * (b / (n₂ : ℝ))) +
              flux ((m : ℤ) + 1)) / (b / (n₂ : ℝ)) =
            (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
                (v ((m : ℤ) + 1) ⟨n₂ + 1, by omega⟩ - v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩) / 2 +
              (1 / (b / (n₂ : ℝ))) * flux ((m : ℤ) + 1) := by
          ring
        rw [hAlg, zero_div] at hEq; exact hEq
      have hElim :
          (α₂ / Δt) * ((1 / 2 : ℝ) * (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ -
              v (m : ℤ) ⟨n₂, by omega⟩)) +
            (lam₂ / (b / (n₂ : ℝ)) ^ 2) * (w ⟨n₂, by omega⟩ - w ⟨n₂ - 1, by omega⟩) +
            (1 / (b / (n₂ : ℝ))) * flux ((m : ℤ) + 1) = 0 := by
        dsimp only [w]
        have hEndStHalf := congr_arg (· / 2) hEndSt
        have hEq1 :
            (α₂ * (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩) / Δt -
                lam₂ / (b / (n₂ : ℝ)) ^ 2 *
                  (v ((m : ℤ) + 1) ⟨n₂ + 1, by omega⟩ - 2 * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ +
                    v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩)) / 2 =
              (α₂ / Δt) * ((1 / 2 : ℝ) * (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ -
                  v (m : ℤ) ⟨n₂, by omega⟩)) +
                (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
                  (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩) -
                (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
                  (v ((m : ℤ) + 1) ⟨n₂ + 1, by omega⟩ -
                    v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩) / 2 := by
          ring
        linarith
      have hMul := congr_arg (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ * ·) hElim
      simp only [mul_zero] at hMul; dsimp only [w] at hMul ⊢; linarith
    have hPoin :
        (v ((m : ℤ) + 1) ⟨n₂, by omega⟩) ^ 2 ≤
          (n₂ : ℝ) * ∑ j ∈ Finset.range n₂,
            (w ⟨min (j + 1) n₂, by omega⟩ - w ⟨min j n₂, by omega⟩) ^ 2 :=
      discrete_poincare_sq n₂ w (hvLeft ((m : ℤ) + 1)) ⟨n₂, by omega⟩
    have hYoungRaw :
        - ((1 / (b / (n₂ : ℝ))) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ * flux ((m : ℤ) + 1)) ≤
          (lam₂ / (2 * (n₂ : ℝ) * (b / (n₂ : ℝ)) ^ 2)) *
              (v ((m : ℤ) + 1) ⟨n₂, by omega⟩) ^ 2 +
            ((n₂ : ℝ) / (2 * lam₂)) * (flux ((m : ℤ) + 1)) ^ 2 := by
      have hsq :
          0 ≤ (lam₂ * (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ / (b / (n₂ : ℝ))) +
            (n₂ : ℝ) * flux ((m : ℤ) + 1)) ^ 2 := sq_nonneg _
      have hDen : 0 < 2 * lam₂ * (n₂ : ℝ) := by positivity
      have hDiv := div_nonneg hsq hDen.le
      have hIdentity :
          (lam₂ * (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ / (b / (n₂ : ℝ))) +
              (n₂ : ℝ) * flux ((m : ℤ) + 1)) ^ 2 / (2 * lam₂ * (n₂ : ℝ)) =
            (lam₂ / (2 * (n₂ : ℝ) * (b / (n₂ : ℝ)) ^ 2)) * (v ((m : ℤ) + 1) ⟨n₂, by omega⟩) ^ 2 +
              ((n₂ : ℝ) / (2 * lam₂)) * (flux ((m : ℤ) + 1)) ^ 2 +
              (1 / (b / (n₂ : ℝ))) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ * flux ((m : ℤ) + 1) := by
        field_simp [hlam₂.ne', (Nat.cast_pos.mpr hn₂).ne', hΔx₂.ne']; ring
      linarith
    have hYoung :
        - ((1 / (b / (n₂ : ℝ))) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ * flux ((m : ℤ) + 1)) ≤
          (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2)) *
              ∑ j ∈ Finset.range n₂,
                (w ⟨min (j + 1) n₂, by omega⟩ - w ⟨min j n₂, by omega⟩) ^ 2 +
            ((n₂ : ℝ) / (2 * lam₂)) * (flux ((m : ℤ) + 1)) ^ 2 := by
      have hCoef : 0 ≤ lam₂ / (2 * (n₂ : ℝ) * (b / (n₂ : ℝ)) ^ 2) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hPoin hCoef
      have h2 :
          (lam₂ / (2 * (n₂ : ℝ) * (b / (n₂ : ℝ)) ^ 2)) *
              ((n₂ : ℝ) * ∑ j ∈ Finset.range n₂,
                (w ⟨min (j + 1) n₂, by omega⟩ - w ⟨min j n₂, by omega⟩) ^ 2) =
            (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2)) *
              ∑ j ∈ Finset.range n₂,
                (w ⟨min (j + 1) n₂, by omega⟩ - w ⟨min j n₂, by omega⟩) ^ 2 := by
        field_simp [(Nat.cast_pos.mpr hn₂).ne']
      linarith
    dsimp only [w] at hSBP hPDEInt hEndCombined hYoung
    have hMulSBP := congr_arg (lam₂ / (b / (n₂ : ℝ)) ^ 2 * ·) hSBP
    have hDist :
        lam₂ / (b / (n₂ : ℝ)) ^ 2 *
            (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
                (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩) -
              ∑ j ∈ Finset.range (n₂ - 1),
                v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ *
                  (v ((m : ℤ) + 1) ⟨min (j + 2) n₂, by omega⟩ -
                    2 * v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ +
                    v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩)) =
          lam₂ / (b / (n₂ : ℝ)) ^ 2 *
              (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
                (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v ((m : ℤ) + 1) ⟨n₂ - 1, by omega⟩)) -
            lam₂ / (b / (n₂ : ℝ)) ^ 2 *
              ∑ j ∈ Finset.range (n₂ - 1),
                v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ *
                  (v ((m : ℤ) + 1) ⟨min (j + 2) n₂, by omega⟩ -
                    2 * v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ +
                    v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) := by
      ring
    have hSBP1 := sub_eq_zero.mpr (hMulSBP.trans hDist)
    have hHalf2 :
        lam₂ / (b / (n₂ : ℝ)) ^ 2 *
            ∑ j ∈ Finset.range n₂,
              (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
                v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 -
          lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2) *
            ∑ j ∈ Finset.range n₂,
              (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
                v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 =
        lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2) *
          ∑ j ∈ Finset.range n₂,
            (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
              v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 := by ring
    have hTimeDist :
        α₂ / Δt *
            (∑ j : Fin (n₂ - 1),
                v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
                  (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - v (m : ℤ) ⟨j.1 + 1, by omega⟩) +
              (1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
                (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩)) =
          α₂ / Δt * ∑ j : Fin (n₂ - 1),
              v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
                (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - v (m : ℤ) ⟨j.1 + 1, by omega⟩) +
            α₂ / Δt * ((1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
              (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩)) := by ring
    linarith [hSBP1, hHalf2, hTimeDist, hPDEInt, hEndCombined, hYoung]
  have hSumGrad : ∀ M : ℕ,
      (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2)) *
          ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range n₂,
            (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
              v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 ≤
      ((n₂ : ℝ) / (2 * lam₂)) * ∑ m ∈ Finset.range M, (flux ((m : ℤ) + 1)) ^ 2 := by
    intro M
    have hSumM := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) ↦ hStepEnergy m
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hSumM
    have hTime1 :
        0 ≤ ∑ m ∈ Finset.range M, ∑ j : Fin (n₂ - 1),
          v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
            (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - v (m : ℤ) ⟨j.1 + 1, by omega⟩) := by
      rw [Finset.sum_comm]; refine Finset.sum_nonneg fun j _ ↦ ?_
      have ha0 : v (0 : ℤ) ⟨j.1 + 1, by omega⟩ = 0 := by simp [hv0 0 le_rfl]
      simpa using time_diff_sum_nonneg (fun m ↦ v (m : ℤ) ⟨j.1 + 1, by omega⟩) ha0 M
    have hTime2 :
        0 ≤ ∑ m ∈ Finset.range M, (1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
          (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩) := by
      have ha0 : v (0 : ℤ) ⟨n₂, by omega⟩ = 0 := by simp [hv0 0 le_rfl]
      have hEq :
          ∑ m ∈ Finset.range M, (1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
            (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩) =
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range M, v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
            (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hEq]
      exact mul_nonneg (by norm_num) (time_diff_sum_nonneg (fun m ↦ v (m : ℤ) ⟨n₂, by omega⟩) ha0 M)
    have hTimeSum :
        0 ≤ (α₂ / Δt) * ∑ m ∈ Finset.range M,
          (∑ j : Fin (n₂ - 1),
            v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ *
              (v ((m : ℤ) + 1) ⟨j.1 + 1, by omega⟩ - v (m : ℤ) ⟨j.1 + 1, by omega⟩) +
            (1 / 2 : ℝ) * v ((m : ℤ) + 1) ⟨n₂, by omega⟩ *
              (v ((m : ℤ) + 1) ⟨n₂, by omega⟩ - v (m : ℤ) ⟨n₂, by omega⟩)) := by
      rw [Finset.sum_add_distrib]
      exact mul_nonneg hTimeCoef.le (add_nonneg hTime1 hTime2)
    linarith
  have hLeN2 : ∀ i : ℕ, (hi : i ≤ n₂) → Summable fun n : ℤ ↦ (v n ⟨i, by omega⟩) ^ 2 := by
    intro i hi
    let C := ((n₂ : ℝ) ^ 2 * (b / (n₂ : ℝ)) ^ 2 / lam₂ ^ 2)
    refine summable_int_of_nonneg_of_nonpos_zero (fun _ ↦ sq_nonneg _)
      (fun n hn ↦ by simp [hv0 n hn]) ⟨C * ∑' m : ℕ, (flux ((m : ℤ) + 1)) ^ 2, ?_⟩
    intro M
    have hP :
        ∑ m ∈ Finset.range M, (v ((m : ℤ) + 1) ⟨i, by omega⟩) ^ 2 ≤
          (n₂ : ℝ) * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range n₂,
            (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
              v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      exact discrete_poincare_sq n₂ (fun k ↦ v ((m : ℤ) + 1) ⟨k.1, by omega⟩)
        (hvLeft ((m : ℤ) + 1)) ⟨i, by omega⟩
    have hHalfPos : 0 < lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2) := by positivity
    have hGradDiv :
        ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range n₂,
            (v ((m : ℤ) + 1) ⟨min (j + 1) n₂, by omega⟩ -
              v ((m : ℤ) + 1) ⟨min j n₂, by omega⟩) ^ 2 ≤
          (((n₂ : ℝ) / (2 * lam₂)) / (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2))) *
            ∑ m ∈ Finset.range M, (flux ((m : ℤ) + 1)) ^ 2 := by
      have hMul := hSumGrad M; rw [← le_div_iff₀' hHalfPos] at hMul
      simpa [div_mul_eq_mul_div] using hMul
    have hCoefEq :
        (n₂ : ℝ) * (((n₂ : ℝ) / (2 * lam₂)) / (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2))) = C := by
      dsimp only [C]; field_simp [hlam₂.ne']
    have hBoundM := hNatFlux.sum_le_tsum (Finset.range M) (fun _ _ ↦ sq_nonneg _)
    calc
      ∑ m ∈ Finset.range M, (v ((m : ℤ) + 1) ⟨i, by omega⟩) ^ 2
          ≤ (n₂ : ℝ) * ((((n₂ : ℝ) / (2 * lam₂)) / (lam₂ / (2 * (b / (n₂ : ℝ)) ^ 2))) *
              ∑ m ∈ Finset.range M, (flux ((m : ℤ) + 1)) ^ 2) :=
            le_trans hP (mul_le_mul_of_nonneg_left hGradDiv (Nat.cast_nonneg n₂))
      _ = C * ∑ m ∈ Finset.range M, (flux ((m : ℤ) + 1)) ^ 2 := by rw [← mul_assoc, hCoefEq]
      _ ≤ C * ∑' m : ℕ, (flux ((m : ℤ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hBoundM (by positivity)
  intro i
  by_cases hi : i.1 ≤ n₂
  · exact hLeN2 i.1 hi
  · have hiEq : i.1 = n₂ + 1 := by omega
    rw [show i = ⟨n₂ + 1, by omega⟩ from Fin.ext hiEq]
    have hRewrite :
        (fun n : ℤ ↦ (v n ⟨n₂ + 1, by omega⟩) ^ 2) =
          fun n : ℤ ↦
            (1 * v n ⟨n₂ - 1, by omega⟩ + (- (2 * (b / (n₂ : ℝ)) / lam₂)) * flux n) ^ 2 := by
      ext n
      have hSolve :
          v n ⟨n₂ + 1, by omega⟩ =
            v n ⟨n₂ - 1, by omega⟩ - (2 * (b / (n₂ : ℝ)) / lam₂) * flux n := by
        have hDiv := congr_arg (· / (lam₂ / (2 * (b / (n₂ : ℝ))))) (hvFlux n)
        field_simp [hlam₂.ne', hΔx₂.ne'] at hDiv ⊢; linarith
      rw [hSolve]; ring
    rw [hRewrite]
    exact summable_sq_linear_comb 1 (- (2 * (b / (n₂ : ℝ)) / lam₂))
      (hLeN2 (n₂ - 1) (by omega)) hFluxSum

private lemma summable_sq_sub1_aux {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hlam₁ : 0 < lam₁) (ha : 0 < a) (hΔt : 0 < Δt) (hn₁ : 0 < n₁)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ)
    (ih : Summable fun n : ℤ ↦ (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n) ^ 2) :
    ∀ i : Fin (n₁ + 2), Summable fun n : ℤ ↦
      (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ^ 2 :=
  summable_sq_sub1_of_summable_sq hα₁ hlam₁ ha hΔt hn₁ ih
    (fun _ hn ↦ dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn)
    (dnwrSub1Seq_zero_left α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k)
    (dnwrSub1Seq_interface hα₁ hlam₁ ha hΔt hn₁ α₂ lam₂ b θ n₂ N h₀ k)
    (dnwrSub1Seq_stencil α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k)

private lemma summable_sq_sub2_aux {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ)
    (ih : Summable fun n : ℤ ↦ (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n) ^ 2) :
    ∀ i : Fin (n₂ + 2), Summable fun n : ℤ ↦
      (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ^ 2 := by
  have hSub1 := summable_sq_sub1_aux hα₁ hlam₁ ha hΔt hn₁ θ N h₀ k ih
  let flux : ℤ → ℝ := fun n ↦
    lam₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
      dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩) /
      (2 * (a / (n₁ : ℝ)))
  have hFluxSum : Summable fun n : ℤ ↦ (flux n) ^ 2 := by
    have hEq :
        (fun n : ℤ ↦ (flux n) ^ 2) =
          fun n : ℤ ↦
            ((lam₁ / (2 * (a / (n₁ : ℝ)))) *
              dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ +
              (- (lam₁ / (2 * (a / (n₁ : ℝ))))) *
              dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩) ^ 2 := by
      ext n; dsimp only [flux]; ring
    rw [hEq]
    exact summable_sq_linear_comb (lam₁ / (2 * (a / (n₁ : ℝ))))
      (- (lam₁ / (2 * (a / (n₁ : ℝ))))) (hSub1 ⟨n₁ + 1, by omega⟩) (hSub1 ⟨n₁ - 1, by omega⟩)
  exact summable_sq_sub2_of_summable_sq hα₂ hlam₂ hb hΔt hn₂ hFluxSum
    (fun _ hn ↦ dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn)
    (dnwrSub2Seq_zero_left α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k)
    (dnwrSub2Seq_stencil α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k)
    (dnwrSub2Seq_flux hα₂ hlam₂ hb hΔt hn₂ α₁ lam₁ a θ n₁ N h₀ k)

/-- Unconditional $\ell^2(\mathbb{Z})$ square-summability of the causal interface error sequence
`Papers.arxiv_2610_01475.dnwrFDErrorSeq` at every DNWR iteration `k : ℕ`. -/
theorem summable_sq_dnwrFDErrorSeq
    {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    Summable fun n : ℤ ↦ (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n) ^ 2 := by
  induction k with
  | zero =>
      refine summable_of_ne_finset_zero (s := Finset.Icc 1 (N : ℤ)) ?_
      intro n hn
      have hn' : ¬ (1 ≤ n ∧ n ≤ (N : ℤ)) := by simpa [Finset.mem_Icc] using hn
      rw [dnwrFDErrorSeq_zero_eq, dite_eq_right (fun h ↦ False.elim (hn' h)),
        zero_pow (by norm_num)]
  | succ k ih =>
      have hSub2 := summable_sq_sub2_aux hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k ih
      have hNextEq :
          (fun n : ℤ ↦ (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ (k + 1) n) ^ 2) =
            fun n : ℤ ↦
              ((1 - θ) * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n +
                θ * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩) ^ 2 := by
        ext n; rw [dnwrFDErrorSeq_succ]
      rw [hNextEq]
      exact summable_sq_linear_comb (1 - θ) θ ih (hSub2 ⟨n₂, by omega⟩)

/-- Unconditional $\ell^2(\mathbb{Z})$ square-summability of the causal Domain 1 sequence
`Papers.arxiv_2610_01475.dnwrSub1Seq` at every DNWR iteration `k : ℕ` and every grid node `i`. -/
theorem summable_sq_dnwrSub1Seq
    {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₁ + 2)) :
    Summable fun n : ℤ ↦ (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ^ 2 :=
  summable_sq_sub1_aux hα₁ hlam₁ ha hΔt hn₁ θ N h₀ k
    (summable_sq_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k) i

/-- Unconditional $\ell^2(\mathbb{Z})$ square-summability of the causal Domain 2 sequence
`Papers.arxiv_2610_01475.dnwrSub2Seq` at every DNWR iteration `k : ℕ` and every grid node `i`. -/
theorem summable_sq_dnwrSub2Seq
    {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₂ + 2)) :
    Summable fun n : ℤ ↦ (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ^ 2 :=
  summable_sq_sub2_aux hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k
    (summable_sq_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k) i

end EnergyStability

/-! ### 6. Literal Sign-Flipped Iteration and Symmetric Unit Counterexample -/

section LiteralSignCounterexample

/-- Domain 2 time-marching map with the literal `-λ₂` interface flux sign. -/
noncomputable def sub2MarchLiteralSign (α₁ α₂ lam₁ lam₂ a b Δt : ℝ) (n₁ n₂ : ℕ)
    (h : ℕ → ℝ) : ℕ → Fin (n₂ + 2) → ℝ
  | 0 => 0
  | m + 1 =>
      let u₁ := sub1March α₁ lam₁ a Δt n₁ h (m + 1)
      let flux :=
        lam₁ * (u₁ ⟨n₁ + 1, by omega⟩ - u₁ ⟨n₁ - 1, by omega⟩) / (2 * (a / (n₁ : ℝ)))
      dnwrSubproblem2Step α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂
        (sub2MarchLiteralSign α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ h m) (-flux)

/-- Finite-horizon fully discrete DNWR error iterates using the literal `-λ₂` interface flux sign
written in the source model-problem display. -/
noncomputable def dnwrFDErrorIterLiteralSign (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => h₀
  | k + 1 =>
      let hk := dnwrFDErrorIterLiteralSign α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k
      let hExt : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ N then hk ⟨m - 1, by omega⟩ else 0
      WithLp.toLp 2 fun j : Fin N ↦
        (1 - θ) * hk j +
          θ * sub2MarchLiteralSign α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ hExt (j.1 + 1) ⟨n₂, by omega⟩

/-- At iteration `0`, `Papers.arxiv_2610_01475.dnwrFDErrorIterLiteralSign` returns `h₀`. -/
@[simp]
lemma dnwrFDErrorIterLiteralSign_zero (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) :
    dnwrFDErrorIterLiteralSign α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 = h₀ :=
  rfl

private lemma sub1March_unit_one (h : ℕ → ℝ) (hh1 : h 1 = 1) :
    sub1March 1 1 1 1 1 h 1 = fun i : Fin 3 ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 3 := by
  have h1Pos : (0 : ℝ) < 1 / (1 : ℕ) := by norm_num
  have hu : IsSubproblem1StepSol 1 1 (1 / (1 : ℕ)) 1 1 0 0 0 (h 1)
      (fun i : Fin 3 ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 3) := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [hh1]
    · intro i hi
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [Nat.reduceAdd, Nat.reduceSub, Pi.zero_apply, sub_zero,
        Nat.cast_one, div_one, one_mul, one_pow, div_self, ne_eq, one_ne_zero, not_false_eq_true]
      norm_num
  rw [sub1March_succ]
  exact (eq_dnwrSubproblem1Step_of_isSubproblem1StepSol
    (α₁ := 1) (lam₁ := 1) (Δx₁ := 1 / (1 : ℕ)) (Δt := 1) (n₁ := 1)
    one_pos one_pos h1Pos one_pos one_pos hu).symm

private lemma sub2March_unit_one (h : ℕ → ℝ) (hh1 : h 1 = 1) :
    sub2March 1 1 1 1 1 1 1 1 1 h 1 =
      fun i : Fin 3 ↦ if i.1 = 0 then 0 else if i.1 = 1 then -1 else -3 := by
  have h1Pos : (0 : ℝ) < 1 / (1 : ℕ) := by norm_num
  have h1 := sub1March_unit_one h hh1
  have hv : IsSubproblem2StepSol 1 1 (1 / (1 : ℕ)) 1 1 0 0 0
      (1 * (sub1March 1 1 1 1 1 h 1 ⟨1 + 1, by omega⟩ -
        sub1March 1 1 1 1 1 h 1 ⟨1 - 1, by omega⟩) / (2 * (1 / (1 : ℕ))))
      (fun i : Fin 3 ↦ if i.1 = 0 then 0 else if i.1 = 1 then -1 else -3) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [Nat.reduceAdd, Nat.reduceSub, Pi.zero_apply, sub_zero,
        Nat.cast_one, div_one, one_mul, one_pow, div_self, ne_eq, one_ne_zero, not_false_eq_true]
      norm_num
    · rw [h1]; norm_num
  rw [sub2March_succ]
  exact (eq_dnwrSubproblem2Step_of_isSubproblem2StepSol
    (α₂ := 1) (lam₂ := 1) (Δx₂ := 1 / (1 : ℕ)) (Δt := 1) (n₂ := 1)
    one_pos one_pos h1Pos one_pos one_pos hv).symm

private lemma sub2MarchLiteralSign_unit_one (h : ℕ → ℝ) (hh1 : h 1 = 1) :
    sub2MarchLiteralSign 1 1 1 1 1 1 1 1 1 h 1 =
      fun i : Fin 3 ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 3 := by
  have h1Pos : (0 : ℝ) < 1 / (1 : ℕ) := by norm_num
  have h1 := sub1March_unit_one h hh1
  have hv : IsSubproblem2StepSol 1 1 (1 / (1 : ℕ)) 1 1 0 0 0
      (- (1 * (sub1March 1 1 1 1 1 h 1 ⟨1 + 1, by omega⟩ -
        sub1March 1 1 1 1 1 h 1 ⟨1 - 1, by omega⟩) / (2 * (1 / (1 : ℕ)))))
      (fun i : Fin 3 ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 3) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [Nat.reduceAdd, Nat.reduceSub, Pi.zero_apply, sub_zero,
        Nat.cast_one, div_one, one_mul, one_pow, div_self, ne_eq, one_ne_zero, not_false_eq_true]
      norm_num
    · rw [h1]; norm_num
  simpa [sub2MarchLiteralSign] using (eq_dnwrSubproblem2Step_of_isSubproblem2StepSol
    (α₂ := 1) (lam₂ := 1) (Δx₂ := 1 / (1 : ℕ)) (Δt := 1) (n₂ := 1)
    one_pos one_pos h1Pos one_pos one_pos hv).symm

private lemma unitOneStepVec_norm :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
  simp [EuclideanSpace.norm_eq]

/-- On the symmetric unit-parameter benchmark (`α₁ = α₂ = lam₁ = lam₂ = a = b = Δt = 1`,
`n₁ = n₂ = 1`, `N = 1`, `θ = 1 / 2`), the literal `-λ₂` flux iteration leaves the unit vector
unchanged at every iteration `k`. -/
lemma dnwrFDErrorIterLiteralSign_unit_fixed (k : ℕ) :
    dnwrFDErrorIterLiteralSign 1 1 1 1 1 1 1 (1 / 2) 1 1 1
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) k =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      simp only [dnwrFDErrorIterLiteralSign, ih]
      let hExt : ℕ → ℝ := fun m ↦
        if hm : 1 ≤ m ∧ m ≤ 1 then (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ⟨m - 1, by omega⟩
        else 0
      have hh1 : hExt 1 = 1 := by simp [hExt]
      have hEval := congr_fun (sub2MarchLiteralSign_unit_one hExt hh1) ⟨1, by omega⟩
      have hVal : sub2MarchLiteralSign 1 1 1 1 1 1 1 1 1 hExt 1 1 = 1 := by
        simpa using hEval
      change (1 - (1 / 2 : ℝ)) * (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0 +
          (1 / 2 : ℝ) * sub2MarchLiteralSign 1 1 1 1 1 1 1 1 1 hExt 1 1 = 1
      rw [hVal]
      norm_num

/-- On the symmetric unit-parameter benchmark with `θ = 1 / 2`, the literal `-λ₂` flux iteration
stagnates at `‖h¹‖ = 1`. -/
theorem dnwrFDErrorIterLiteralSign_unit_one :
    ‖dnwrFDErrorIterLiteralSign 1 1 1 1 1 1 1 (1 / 2) 1 1 1
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 1‖ = 1 := by
  rw [dnwrFDErrorIterLiteralSign_unit_fixed 1, unitOneStepVec_norm]

/-- On the symmetric unit-parameter benchmark with `θ = 1 / 2`, the physical `+λ₂` flux iteration
reaches `‖h¹‖ = 0` in one step. -/
theorem dnwrFDErrorIter_unit_one :
    ‖dnwrFDErrorIter 1 1 1 1 1 1 1 (1 / 2) 1 1 1
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 1‖ = 0 := by
  have hZero :
      dnwrFDErrorIter 1 1 1 1 1 1 1 (1 / 2) 1 1 1
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 1 = 0 := by
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    rw [dnwrFDErrorIter_succ]
    let hExt : ℕ → ℝ := fun m ↦
      if hm : 1 ≤ m ∧ m ≤ 1 then (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ⟨m - 1, by omega⟩
      else 0
    have hh1 : hExt 1 = 1 := by simp [hExt]
    have hEval := congr_fun (sub2March_unit_one hExt hh1) ⟨1, by omega⟩
    have hVal : sub2March 1 1 1 1 1 1 1 1 1 hExt 1 1 = -1 := by
      simpa using hEval
    change (1 - (1 / 2 : ℝ)) * (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0 +
        (1 / 2 : ℝ) * sub2March 1 1 1 1 1 1 1 1 1 hExt 1 1 = 0
    rw [hVal]
    norm_num
  rw [hZero, norm_zero]

end LiteralSignCounterexample


end Papers.arxiv_2610_01475

end

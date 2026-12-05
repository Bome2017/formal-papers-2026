module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_30078.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Progression Partitions, Riemann Sums, and Piecewise-Floor Integrals

Shared partition, Riemann-sum, piecewise-floor integral, and periodic residue-average utilities
used across the $G_2/\Gamma_2$ and $G_3/\Gamma_3$ equidistribution and major-arc arguments of
Khalid Younis, *Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».avg_Icc_le_max_ap_block`: exact partition of $[1, X]$ into arithmetic
  progressions of common difference $q$ and lengths in $[L, 2L]$ without leftover.
* `Papers.«arxiv-2608.30078».ap_grid_mem_Icc`: index, congruence, and representative-distance
  bounds for the uniform-length AP grid $n = (kL + (m - 1))q' + j$.
* `Papers.«arxiv-2608.30078».avg_Icc_eq_ap_grid_add_err`: decomposition of the Cesàro average over
  $[1, X]$ into uniform-length arithmetic progressions of length $L$ and step $q'$, with leftover
  error at most $2 q' L / X$.
* `Papers.«arxiv-2608.30078».norm_riemann_avg_sub_integral_le`: Riemann sum-to-integral
  approximation on $[0, X]$ for bounded Lipschitz functions with mesh $H$.
* `Papers.«arxiv-2608.30078».integral_piecewise_floor_eq_avg`: splitting $\int_0^1 F(\lfloor Q u
  \rfloor, \{Q u\})\,du$ into the average of $\int_0^1 F(m, x)\,dx$ over $0 \le m < Q$.
* `Papers.«arxiv-2608.30078».avg_range_mul_eq_of_periodic`,
  `Papers.«arxiv-2608.30078».sum_Icc_eq_sum_range_of_periodic`, and
  `Papers.«arxiv-2608.30078».avg_Icc_mul_eq_of_periodic`: invariance of periodic residue averages
  under scaling the modulus by a positive integer and switching between `Finset.range` and
  `Finset.Icc 1`.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 4 and Section 7 (AP partition without leftover, lines 345 and 745):
    `avg_Icc_le_max_ap_block`.
  - Section 5 and Section 7 (uniform-length AP grid with leftover, lines 530, 573, 603, and 834):
    `ap_grid_mem_Icc`, `avg_Icc_eq_ap_grid_add_err`.
  - Section 5 (Riemann sum-to-integral approximation, lines 605–612):
    `norm_riemann_avg_sub_integral_le`.
  - Sections 5 and 7 (piecewise-floor integral evaluation, lines 597, 657, 846, and 877):
    `integral_piecewise_floor_eq_avg`.
  - Sections 5 and 7 (minimal-parameter periodic average invariance, lines 657, 834, and 911):
    `avg_range_mul_eq_of_periodic`, `sum_Icc_eq_sum_range_of_periodic`,
    `avg_Icc_mul_eq_of_periodic`.
-/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Exact Arithmetic Progression Partition without Leftover -/

private lemma sum_Icc_add {α : Type*} [AddCommMonoid α] (a b : ℕ) (g : ℕ → α) :
    ∑ t ∈ Finset.Icc 1 (a + b), g t =
      (∑ t ∈ Finset.Icc 1 a, g t) + ∑ m ∈ Finset.Icc 1 b, g (a + m) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega : 1 ≤ a + b + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1), ih, add_assoc, add_assoc a b 1]

private lemma sum_Icc_mul {α : Type*} [AddCommMonoid α] (b L : ℕ) (g : ℕ → α) :
    ∑ t ∈ Finset.Icc 1 (b * L), g t =
      ∑ k ∈ Finset.range b, ∑ m ∈ Finset.Icc 1 L, g (k * L + m) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, sum_Icc_add, ih, Finset.sum_range_succ]

private lemma sum_Icc_mod_partition {α : Type*} [AddCommMonoid α] {X q : ℕ}
    (hq : 1 ≤ q) (hqX : q ≤ X) (g : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 X, g n =
      ∑ j ∈ Finset.Icc 1 q,
        ∑ t ∈ Finset.Icc 1 ((X - j) / q + 1), g ((t - 1) * q + j) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ ↦ (p.2 - 1) * q + p.1) ?_ ?_ ?_ ?_).symm
  · rintro ⟨j, t⟩ hp
    dsimp only
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hj1, hjq⟩, ⟨ht1, htX⟩⟩
    have hmul : (t - 1) * q ≤ X - j := by
      calc (t - 1) * q ≤ ((X - j) / q) * q := Nat.mul_le_mul_right q (by omega)
        _ ≤ X - j := Nat.div_mul_le_self (X - j) q
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    have hq0 : 0 < q := by omega
    have hsub : (t₁ - 1) * q + (j₁ - 1) = (t₂ - 1) * q + (j₂ - 1) := by omega
    have hmod := congrArg (· % q) hsub
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have hj : j₁ = j₂ := by omega
    have htmul : (t₁ - 1) * q = (t₂ - 1) * q := by omega
    have ht12 : t₁ - 1 = t₂ - 1 := Nat.eq_of_mul_eq_mul_right hq0 htmul
    have ht : t₁ = t₂ := by omega
    subst hj; subst ht; rfl
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
    have hq0 : 0 < q := by omega
    have hdiv_mul : (n - 1) / q * q + (n - 1) % q = n - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n - 1) q
    refine ⟨⟨(n - 1) % q + 1, (n - 1) / q + 1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      have hmod_lt : (n - 1) % q < q := Nat.mod_lt _ hq0
      have hmod_le : (n - 1) % q ≤ n - 1 := Nat.mod_le _ _
      have hdiv_le : (n - 1) / q ≤ (X - ((n - 1) % q + 1)) / q :=
        (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      exact ⟨⟨Nat.succ_pos _, by omega⟩, ⟨Nat.succ_pos _, Nat.add_le_add_right hdiv_le 1⟩⟩
    · dsimp only
      rw [Nat.add_sub_cancel]
      omega
  · intro _ _; rfl

/-- Partitioning `[1, X]` into arithmetic progressions of common difference `q` and lengths in
`[L, 2 * L]` (with no leftover), an upper bound `M` on every block average transfers directly to
the full Cesàro average over `[1, X]`. -/
theorem avg_Icc_le_max_ap_block {X q L : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hX : q * L ≤ X) (f : ℤ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hblock : ∀ (n₀ : ℤ) (L' : ℕ), L ≤ L' → L' ≤ 2 * L →
      (∀ m ∈ Finset.Icc 1 L', (1 : ℤ) ≤ n₀ + (m : ℤ) * (q : ℤ) ∧
        n₀ + (m : ℤ) * (q : ℤ) ≤ (X : ℤ)) →
      ‖(L' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L', f (n₀ + (m : ℤ) * (q : ℤ))‖ ≤ M) :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, f (n : ℤ)‖ ≤ M := by
  have hqX : q ≤ X := by
    calc q = q * 1 := (mul_one q).symm
      _ ≤ q * L := Nat.mul_le_mul_left q hL
      _ ≤ X := hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hq0 : 0 < q := by omega
  have hL0 : 0 < L := by omega
  have hblock_sum : ∀ (j s L' : ℕ), j ∈ Finset.Icc 1 q → L ≤ L' → L' ≤ 2 * L →
      s + L' ≤ (X - j) / q + 1 →
      ‖∑ m ∈ Finset.Icc 1 L', f (((s + m - 1) * q + j : ℕ) : ℤ)‖ ≤ (L' : ℝ) * M := by
    intro j s L' hj hLL' hL'2 hsL'
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    let n₀ : ℤ := ((s * q + j : ℕ) : ℤ) - (q : ℤ)
    have heq : ∀ m ∈ Finset.Icc 1 L',
        n₀ + (m : ℤ) * (q : ℤ) = (((s + m - 1) * q + j : ℕ) : ℤ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hcast : ((s + m - 1 : ℕ) : ℤ) = (s : ℤ) + (m : ℤ) - 1 := by omega
      dsimp only [n₀]
      push_cast
      rw [hcast]
      ring
    have hmem : ∀ m ∈ Finset.Icc 1 L',
        (1 : ℤ) ≤ n₀ + (m : ℤ) * (q : ℤ) ∧ n₀ + (m : ℤ) * (q : ℤ) ≤ (X : ℤ) := by
      intro m hm
      rw [heq m hm]
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmL'⟩
      have hmul : (s + m - 1) * q ≤ X - j := by
        calc (s + m - 1) * q ≤ ((X - j) / q) * q := Nat.mul_le_mul_right q (by omega)
          _ ≤ X - j := Nat.div_mul_le_self (X - j) q
      exact ⟨by omega, by omega⟩
    have hbd := hblock n₀ L' hLL' hL'2 hmem
    have hcongr : ∑ m ∈ Finset.Icc 1 L', f (n₀ + (m : ℤ) * (q : ℤ)) =
        ∑ m ∈ Finset.Icc 1 L', f (((s + m - 1) * q + j : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun m hm ↦ congrArg f (heq m hm)
    rw [hcongr, norm_mul, norm_inv, Complex.norm_natCast] at hbd
    have hL'pos : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 0 < L')
    calc ‖∑ m ∈ Finset.Icc 1 L', f (((s + m - 1) * q + j : ℕ) : ℤ)‖
      _ = (L' : ℝ) * ((L' : ℝ)⁻¹ *
            ‖∑ m ∈ Finset.Icc 1 L', f (((s + m - 1) * q + j : ℕ) : ℤ)‖) := by
          field_simp [hL'pos.ne']
      _ ≤ (L' : ℝ) * M := mul_le_mul_of_nonneg_left hbd hL'pos.le
  have hres_bd : ∀ j ∈ Finset.Icc 1 q,
      ‖∑ t ∈ Finset.Icc 1 ((X - j) / q + 1), f (((t - 1) * q + j : ℕ) : ℤ)‖ ≤
        (((X - j) / q + 1 : ℕ) : ℝ) * M := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    set N : ℕ := (X - j) / q + 1
    have hLN : L ≤ N := by
      have hqL1 : (L - 1) * q ≤ X - j := by
        have : q * (L - 1) = q * L - q := Nat.mul_sub_one q L
        rw [mul_comm]; omega
      have hdiv : L - 1 ≤ (X - j) / q := (Nat.le_div_iff_mul_le hq0).mpr hqL1
      omega
    have hKpos : 1 ≤ N / L := (Nat.le_div_iff_mul_le hL0).mpr (by simpa using hLN)
    have hrem : N % L < L := Nat.mod_lt N hL0
    have hNsplit : N = (N / L - 1) * L + (L + N % L) := by
      have hdm : N / L * L + N % L = N := by
        rw [mul_comm]; exact Nat.div_add_mod N L
      have hmul : (N / L - 1) * L + L = N / L * L := by
        calc (N / L - 1) * L + L = (N / L - 1 + 1) * L := by rw [Nat.succ_mul]
          _ = N / L * L := by rw [Nat.sub_add_cancel hKpos]
      omega
    have hsum_eq : ∑ t ∈ Finset.Icc 1 N, f (((t - 1) * q + j : ℕ) : ℤ) =
        (∑ k ∈ Finset.range (N / L - 1),
            ∑ m ∈ Finset.Icc 1 L, f (((k * L + m - 1) * q + j : ℕ) : ℤ)) +
          ∑ m ∈ Finset.Icc 1 (L + N % L),
            f ((((N / L - 1) * L + m - 1) * q + j : ℕ) : ℤ) := by
      conv_lhs => rw [hNsplit]
      rw [sum_Icc_add, sum_Icc_mul]
    rw [hsum_eq]
    have hpart1 :
        ‖∑ k ∈ Finset.range (N / L - 1),
            ∑ m ∈ Finset.Icc 1 L, f (((k * L + m - 1) * q + j : ℕ) : ℤ)‖ ≤
          ((N / L - 1 : ℕ) : ℝ) * ((L : ℝ) * M) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range (N / L - 1),
              ‖∑ m ∈ Finset.Icc 1 L, f (((k * L + m - 1) * q + j : ℕ) : ℤ)‖
        _ ≤ ∑ _k ∈ Finset.range (N / L - 1), (L : ℝ) * M := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < N / L - 1 := Finset.mem_range.mp hk
            have hk_le : k * L + L ≤ N := by
              have h1 : (k + 1) * L ≤ (N / L - 1) * L := Nat.mul_le_mul_right L (by omega)
              rw [Nat.succ_mul] at h1
              omega
            exact hblock_sum j (k * L) L hj le_rfl (by omega) hk_le
        _ = ((N / L - 1 : ℕ) : ℝ) * ((L : ℝ) * M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpart2 :
        ‖∑ m ∈ Finset.Icc 1 (L + N % L),
            f ((((N / L - 1) * L + m - 1) * q + j : ℕ) : ℤ)‖ ≤
          ((L + N % L : ℕ) : ℝ) * M :=
      hblock_sum j ((N / L - 1) * L) (L + N % L) hj (by omega) (by omega) (by omega)
    calc ‖(∑ k ∈ Finset.range (N / L - 1),
              ∑ m ∈ Finset.Icc 1 L, f (((k * L + m - 1) * q + j : ℕ) : ℤ)) +
            ∑ m ∈ Finset.Icc 1 (L + N % L),
              f ((((N / L - 1) * L + m - 1) * q + j : ℕ) : ℤ)‖
      _ ≤ ((N / L - 1 : ℕ) : ℝ) * ((L : ℝ) * M) + ((L + N % L : ℕ) : ℝ) * M :=
          (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
      _ = (N : ℝ) * M := by
          have hcast : ((N / L - 1 : ℕ) : ℝ) * (L : ℝ) + ((L + N % L : ℕ) : ℝ) = (N : ℝ) := by
            exact_mod_cast hNsplit.symm
          rw [← mul_assoc, ← add_mul, hcast]
  have hcard : ∑ j ∈ Finset.Icc 1 q, (((X - j) / q + 1 : ℕ) : ℝ) = (X : ℝ) := by
    have h1 := sum_Icc_mod_partition hq hqX (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  have htotal : ‖∑ n ∈ Finset.Icc 1 X, f (n : ℤ)‖ ≤ (X : ℝ) * M := by
    rw [sum_Icc_mod_partition hq hqX (fun n ↦ f (n : ℤ))]
    calc ‖∑ j ∈ Finset.Icc 1 q,
            ∑ t ∈ Finset.Icc 1 ((X - j) / q + 1), f (((t - 1) * q + j : ℕ) : ℤ)‖
      _ ≤ ∑ j ∈ Finset.Icc 1 q,
            ‖∑ t ∈ Finset.Icc 1 ((X - j) / q + 1), f (((t - 1) * q + j : ℕ) : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 q, (((X - j) / q + 1 : ℕ) : ℝ) * M :=
          Finset.sum_le_sum hres_bd
      _ = (∑ j ∈ Finset.Icc 1 q, (((X - j) / q + 1 : ℕ) : ℝ)) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (X : ℝ) * M := mul_le_mul_of_nonneg_right hcard.le hM
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (X : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 X, f (n : ℤ)‖
    _ ≤ (X : ℝ)⁻¹ * ((X : ℝ) * M) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = M := by field_simp [hXpos.ne']

/-! ### Section 2: Uniform-Length Arithmetic Progression Grid with Leftover -/

/-- Index, range, congruence modulo `q'`, and representative-distance bounds for the uniform
arithmetic progression grid `((k * L + (m - 1)) * q' + j)` with representative
`n_{j, k} = k * L * q' + j`. -/
theorem ap_grid_mem_Icc {X q' L j k m : ℕ}
    (hj : j ∈ Finset.Icc 1 q') (hk : k ∈ Finset.range (X / (q' * L)))
    (hm : m ∈ Finset.Icc 1 L) :
    let n₀ : ℤ := ((k * L * q' + j : ℕ) : ℤ) - (q' : ℤ)
    n₀ + (m : ℤ) * (q' : ℤ) = (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) ∧
    ((1 : ℤ) ≤ n₀ + (m : ℤ) * (q' : ℤ) ∧ n₀ + (m : ℤ) * (q' : ℤ) ≤ (X : ℤ)) ∧
    (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD (q' : ℤ)] ∧
    |(((k * L + (m - 1)) * q' + j : ℕ) : ℝ) - ((k * L * q' + j : ℕ) : ℝ)| ≤
      ((L * q' : ℕ) : ℝ) ∧
    |((k * L * q' + j : ℕ) : ℝ) - ((k : ℝ) * ((q' * L : ℕ) : ℝ))| ≤ (q' : ℝ) := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq'⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmL⟩
  have hk_lt : k < X / (q' * L) := Finset.mem_range.mp hk
  have heq : (((k * L * q' + j : ℕ) : ℤ) - (q' : ℤ)) + (m : ℤ) * (q' : ℤ) =
      (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) := by
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    push_cast
    rw [hcast]
    ring
  have hleX : (k * L + (m - 1)) * q' + j ≤ X := by
    have h1 : (k * L + (m - 1)) * q' + j ≤ (k + 1) * (q' * L) := by
      have hm1L : k * L + (m - 1) + 1 ≤ (k + 1) * L := by
        rw [Nat.succ_mul]; omega
      calc (k * L + (m - 1)) * q' + j
        _ ≤ (k * L + (m - 1)) * q' + q' := by omega
        _ = (k * L + (m - 1) + 1) * q' := by rw [Nat.succ_mul]
        _ ≤ ((k + 1) * L) * q' := Nat.mul_le_mul_right q' hm1L
        _ = (k + 1) * (q' * L) := by ring
    calc (k * L + (m - 1)) * q' + j
      _ ≤ (k + 1) * (q' * L) := h1
      _ ≤ (X / (q' * L)) * (q' * L) := Nat.mul_le_mul_right (q' * L) (by omega)
      _ ≤ X := Nat.div_mul_le_self X (q' * L)
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact ⟨by omega, by exact_mod_cast hleX⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((k * L + (m - 1) : ℕ) : ℤ), ?_⟩
    push_cast; ring
  · have hdiff : (((k * L + (m - 1)) * q' + j : ℕ) : ℝ) - ((k * L * q' + j : ℕ) : ℝ) =
        ((m - 1 : ℕ) : ℝ) * (q' : ℝ) := by
      push_cast; ring
    rw [hdiff, abs_of_nonneg (by positivity), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m - 1 ≤ L)) (by positivity)
  · have hdiff : ((k * L * q' + j : ℕ) : ℝ) - (k : ℝ) * ((q' * L : ℕ) : ℝ) = (j : ℝ) := by
      push_cast; ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    exact_mod_cast hjq'

/-- Decomposition of the Cesàro average over `[1, X]` into uniform-length arithmetic progressions
of length `L` and step `q'`, incurring a leftover error of at most `2 * q' * L / X` for
1-bounded functions `f : ℤ → ℂ`. -/
theorem avg_Icc_eq_ap_grid_add_err {X q' L : ℕ} (hq' : 1 ≤ q') (hL : 1 ≤ L)
    (hX : q' * L ≤ X) (f : ℤ → ℂ) (hf : ∀ n : ℤ, ‖f n‖ ≤ 1) :
    let K : ℕ := X / (q' * L)
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, f (n : ℤ) -
      (q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q',
        (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
          (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
            f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ)‖ ≤
      2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) := by
  intro K
  have hqL_pos : 0 < q' * L := Nat.mul_pos (by omega) (by omega)
  have hK_pos : 1 ≤ K := (Nat.le_div_iff_mul_le hqL_pos).mpr (by simpa using hX)
  set N : ℕ := K * (q' * L)
  have hN_le : N ≤ X := Nat.div_mul_le_self X (q' * L)
  have hq'_le_N : q' ≤ N := by
    calc q' = 1 * (q' * 1) := by ring
      _ ≤ K * (q' * L) := Nat.mul_le_mul hK_pos (Nat.mul_le_mul_left q' hL)
  have hrem_le : X - N ≤ q' * L := by
    have hdm : K * (q' * L) + X % (q' * L) = X := by
      rw [mul_comm]; exact Nat.div_add_mod X (q' * L)
    have hmod_lt : X % (q' * L) < q' * L := Nat.mod_lt X hqL_pos
    omega
  have hgrid_sum :
      ∑ j ∈ Finset.Icc 1 q', ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc 1 L,
          f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) =
        ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) := by
    rw [sum_Icc_mod_partition hq' hq'_le_N (fun n ↦ f (n : ℤ))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq'⟩
    have hdiv_eq : (N - j) / q' + 1 = K * L := by
      have hKL1 : 1 ≤ K * L := Nat.mul_pos hK_pos (by omega)
      have hNj : N - j = (K * L - 1) * q' + (q' - j) := by
        have hN_eq : N = (K * L - 1) * q' + q' := by
          calc N = (K * L) * q' := by ring
            _ = (K * L - 1 + 1) * q' := by rw [Nat.sub_add_cancel hKL1]
            _ = (K * L - 1) * q' + q' := by rw [Nat.succ_mul]
        omega
      have hq'0 : 0 < q' := by omega
      rw [hNj, mul_comm (K * L - 1) q', Nat.mul_add_div hq'0,
        Nat.div_eq_of_lt (by omega : q' - j < q')]
      omega
    rw [hdiv_eq, sum_Icc_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsub : k * L + m - 1 = k * L + (m - 1) := by omega
    rw [hsub]
  have hgrid_avg :
      (q' : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q',
          (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
            (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
              f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) := by
    have hpull : ∀ j ∈ Finset.Icc 1 q',
        (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
            (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L,
              f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) =
          ((K : ℂ)⁻¹ * (L : ℂ)⁻¹) * ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Icc 1 L,
              f (((k * L + (m - 1)) * q' + j : ℕ) : ℤ) := by
      intro j _
      rw [← Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, hgrid_sum, ← mul_assoc]
    congr 1
    have hN_cast : (N : ℂ) = (K : ℂ) * ((q' : ℂ) * (L : ℂ)) := by
      dsimp only [N]; push_cast; ring
    rw [hN_cast]
    have hq'0 : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hq'0, hK0, hL0]
  rw [hgrid_avg]
  have hXsplit : ∑ n ∈ Finset.Icc 1 X, f (n : ℤ) =
      (∑ n ∈ Finset.Icc 1 N, f (n : ℤ)) +
        ∑ m ∈ Finset.Icc 1 (X - N), f ((N + m : ℕ) : ℤ) := by
    conv_lhs => rw [show X = N + (X - N) by omega]
    exact sum_Icc_add N (X - N) (fun n ↦ f (n : ℤ))
  rw [hXsplit]
  set SN : ℂ := ∑ n ∈ Finset.Icc 1 N, f (n : ℤ)
  set Srem : ℂ := ∑ m ∈ Finset.Icc 1 (X - N), f ((N + m : ℕ) : ℤ)
  have hSN : ‖SN‖ ≤ (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 N, ‖f (n : ℤ)‖
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf (n : ℤ)
      _ = (N : ℝ) := by simp
  have hSrem : ‖Srem‖ ≤ ((X - N : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 (X - N), ‖f ((N + m : ℕ) : ℤ)‖
      _ ≤ ∑ _m ∈ Finset.Icc 1 (X - N), (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hf _
      _ = ((X - N : ℕ) : ℝ) := by simp
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hrearr : (X : ℂ)⁻¹ * (SN + Srem) - (N : ℂ)⁻¹ * SN =
      ((X : ℂ)⁻¹ - (N : ℂ)⁻¹) * SN + (X : ℂ)⁻¹ * Srem := by ring
  rw [hrearr]
  have hinv_diff : ‖(X : ℂ)⁻¹ - (N : ℂ)⁻¹‖ = ((X - N : ℕ) : ℝ) / ((N : ℝ) * (X : ℝ)) := by
    have hcast : (X : ℂ)⁻¹ - (N : ℂ)⁻¹ = (((X : ℝ)⁻¹ - (N : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hle : (X : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ :=
      inv_anti₀ hNpos (by exact_mod_cast hN_le)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hsubR : ((X - N : ℕ) : ℝ) = (X : ℝ) - (N : ℝ) := Nat.cast_sub hN_le
    rw [hsubR]
    field_simp [hNpos.ne', hXpos.ne']
  have hterm1 : ‖((X : ℂ)⁻¹ - (N : ℂ)⁻¹) * SN‖ ≤ ((X - N : ℕ) : ℝ) / (X : ℝ) := by
    rw [norm_mul, hinv_diff]
    calc ((X - N : ℕ) : ℝ) / ((N : ℝ) * (X : ℝ)) * ‖SN‖
      _ ≤ ((X - N : ℕ) : ℝ) / ((N : ℝ) * (X : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hSN (by positivity)
      _ = ((X - N : ℕ) : ℝ) / (X : ℝ) := by field_simp [hNpos.ne', hXpos.ne']
  have hterm2 : ‖(X : ℂ)⁻¹ * Srem‖ ≤ ((X - N : ℕ) : ℝ) / (X : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hSrem hXpos.le
  calc ‖((X : ℂ)⁻¹ - (N : ℂ)⁻¹) * SN + (X : ℂ)⁻¹ * Srem‖
    _ ≤ ‖((X : ℂ)⁻¹ - (N : ℂ)⁻¹) * SN‖ + ‖(X : ℂ)⁻¹ * Srem‖ := norm_add_le _ _
    _ ≤ ((X - N : ℕ) : ℝ) / (X : ℝ) + ((X - N : ℕ) : ℝ) / (X : ℝ) := add_le_add hterm1 hterm2
    _ = 2 * ((X - N : ℕ) : ℝ) / (X : ℝ) := by ring
    _ ≤ 2 * ((q' * L : ℕ) : ℝ) / (X : ℝ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hrem_le) zero_le_two) hXpos.le

/-! ### Section 3: Riemann Sum-to-Integral Approximation -/

/-- Riemann sum-to-integral approximation on `[0, X]` for a `1`-bounded, `C_lip`-Lipschitz
function `f : ℝ → ℂ` sampled on the mesh `0, H, ..., (K - 1) H` with `K * H ≤ X ≤ (K + 1) * H`. -/
theorem norm_riemann_avg_sub_integral_le {K : ℕ} (hK : 1 ≤ K) {H X C_lip : ℝ}
    (hH : 0 < H) (hC : 0 ≤ C_lip) (hKX_le : (K : ℝ) * H ≤ X)
    (hX_le : X ≤ ((K : ℝ) + 1) * H) {f : ℝ → ℂ}
    (hf_bd : ∀ v ∈ Set.Icc (0 : ℝ) X, ‖f v‖ ≤ 1)
    (hf_lip : ∀ u ∈ Set.Icc (0 : ℝ) X, ∀ v ∈ Set.Icc (0 : ℝ) X,
      ‖f u - f v‖ ≤ C_lip * |u - v|) :
    ‖(K : ℂ)⁻¹ * ∑ k ∈ Finset.range K, f ((k : ℝ) * H) -
      (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..X, f v‖ ≤ 2 * H / X + C_lip * H := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (mul_pos hKpos hH) hKX_le
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) X) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (C_lip + 1), by positivity, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖f y - f x‖ ≤ C_lip * |y - x| := hf_lip y hy x hx
      _ = C_lip * dist y x := by rw [Real.dist_eq]
      _ ≤ C_lip * (ε / (C_lip + 1)) := mul_le_mul_of_nonneg_left hxy.le hC
      _ < (C_lip + 1) * (ε / (C_lip + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp [(by linarith : C_lip + 1 ≠ 0)]
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ X →
      IntervalIntegrable f volume a b := by
    intro a b ha hab hb
    refine (hf_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro v hv
    exact ⟨ha.trans hv.1, hv.2.trans hb⟩
  have hstep_int : ∀ k ∈ Finset.range K,
      IntervalIntegrable f volume ((k : ℝ) * H) (((k + 1 : ℕ) : ℝ) * H) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt
    refine hint_sub (by positivity) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hH.le
    · exact (mul_le_mul_of_nonneg_right hk1 hH.le).trans hKX_le
  have hsplit_K :
      ∑ k ∈ Finset.range K, ∫ v in ((k : ℝ) * H)..(((k + 1 : ℕ) : ℝ) * H), f v =
        ∫ v in (0 : ℝ)..((K : ℝ) * H), f v := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) * H) (n := K)
      (fun k hk ↦ hstep_int k (Finset.mem_range.mpr hk))
    simpa only [Nat.cast_zero, zero_mul] using h
  have hsplit_X :
      (∫ v in (0 : ℝ)..((K : ℝ) * H), f v) + (∫ v in ((K : ℝ) * H)..X, f v) =
        ∫ v in (0 : ℝ)..X, f v :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_sub le_rfl (by positivity) hKX_le)
      (hint_sub (by positivity) hKX_le le_rfl)
  have hcell_bd : ∀ k ∈ Finset.range K,
      ‖(H : ℂ) * f ((k : ℝ) * H) -
          ∫ v in ((k : ℝ) * H)..(((k + 1 : ℕ) : ℝ) * H), f v‖ ≤ C_lip * H ^ 2 := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt
    set a : ℝ := (k : ℝ) * H
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * H
    have hab : a ≤ b := mul_le_mul_of_nonneg_right (by push_cast; linarith) hH.le
    have hba : b - a = H := by dsimp only [a, b]; push_cast; ring
    have ha_mem : a ∈ Set.Icc (0 : ℝ) X :=
      ⟨by positivity, hab.trans ((mul_le_mul_of_nonneg_right hk1 hH.le).trans hKX_le)⟩
    have hconst : (H : ℂ) * f a = ∫ _v in a..b, f a := by
      rw [intervalIntegral.integral_const, hba, Complex.real_smul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hstep_int k hk)]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C_lip * H) (f := fun v ↦ f a - f v) (fun v hv ↦ ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), hba] at hbd_int
      linarith
    · rw [Set.uIoc_of_le hab] at hv
      have hv_mem : v ∈ Set.Icc (0 : ℝ) X :=
        ⟨(by positivity : (0 : ℝ) ≤ a).trans hv.1.le,
          hv.2.trans ((mul_le_mul_of_nonneg_right hk1 hH.le).trans hKX_le)⟩
      calc ‖f a - f v‖ ≤ C_lip * |a - v| := hf_lip a ha_mem v hv_mem
        _ = C_lip * (v - a) := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hv.1)]
        _ ≤ C_lip * H := mul_le_mul_of_nonneg_left (by linarith [hv.2]) hC
  set S : ℂ := ∑ k ∈ Finset.range K, f ((k : ℝ) * H)
  have hS_bd : ‖S‖ ≤ (K : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range K, ‖f ((k : ℝ) * H)‖
      _ ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ hf_bd _ ⟨by positivity, ?_⟩
          have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
          exact (mul_le_mul_of_nonneg_right hk_le hH.le).trans hKX_le
      _ = (K : ℝ) := by simp
  have hmain_bd :
      ‖(H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v‖ ≤ (K : ℝ) * (C_lip * H ^ 2) := by
    rw [← hsplit_K, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range K,
            ‖(H : ℂ) * f ((k : ℝ) * H) -
              ∫ v in ((k : ℝ) * H)..(((k + 1 : ℕ) : ℝ) * H), f v‖
      _ ≤ ∑ _k ∈ Finset.range K, C_lip * H ^ 2 := Finset.sum_le_sum hcell_bd
      _ = (K : ℝ) * (C_lip * H ^ 2) := by simp
  have htail_bd : ‖∫ v in ((K : ℝ) * H)..X, f v‖ ≤ H := by
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (K : ℝ) * H) (b := X)
      (C := 1) (f := f) (fun v hv ↦ ?_)
    · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hKX_le)] at hbd_int
      linarith
    · rw [Set.uIoc_of_le hKX_le] at hv
      exact hf_bd v ⟨(by positivity : (0 : ℝ) ≤ (K : ℝ) * H).trans hv.1.le, hv.2⟩
  have hdecomp : (K : ℂ)⁻¹ * S - (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..X, f v =
      ((K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ)) * S +
      (X : ℂ)⁻¹ * ((H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v) -
      (X : ℂ)⁻¹ * ∫ v in ((K : ℝ) * H)..X, f v := by
    rw [← hsplit_X]
    ring
  rw [hdecomp]
  have hcoeff : ‖(K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ)‖ = (X - (K : ℝ) * H) / ((K : ℝ) * X) := by
    have hcast : (K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ) = (((K : ℝ)⁻¹ - X⁻¹ * H : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ (K : ℝ)⁻¹ - X⁻¹ * H := by
      have hdiv : H / X ≤ (K : ℝ)⁻¹ := by
        rw [div_le_iff₀ hXpos, inv_mul_eq_div, le_div_iff₀ hKpos]
        linarith
      simpa [inv_mul_eq_div] using sub_nonneg.mpr hdiv
    rw [abs_of_nonneg hnonneg]
    field_simp [hKpos.ne', hXpos.ne']
  have ht1 : ‖((K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ)) * S‖ ≤ H / X := by
    rw [norm_mul, hcoeff]
    calc (X - (K : ℝ) * H) / ((K : ℝ) * X) * ‖S‖
      _ ≤ (X - (K : ℝ) * H) / ((K : ℝ) * X) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hS_bd (by positivity)
      _ = (X - (K : ℝ) * H) / X := by field_simp [hKpos.ne', hXpos.ne']
      _ ≤ H / X := div_le_div_of_nonneg_right (by linarith) hXpos.le
  have ht2 : ‖(X : ℂ)⁻¹ * ((H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v)‖ ≤ C_lip * H := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos]
    calc X⁻¹ * ‖(H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v‖
      _ ≤ X⁻¹ * ((K : ℝ) * (C_lip * H ^ 2)) := mul_le_mul_of_nonneg_left hmain_bd (by positivity)
      _ = ((K : ℝ) * H / X) * (C_lip * H) := by ring
      _ ≤ 1 * (C_lip * H) :=
          mul_le_mul_of_nonneg_right ((div_le_one hXpos).mpr hKX_le) (by positivity)
      _ = C_lip * H := one_mul _
  have ht3 : ‖(X : ℂ)⁻¹ * ∫ v in ((K : ℝ) * H)..X, f v‖ ≤ H / X := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right htail_bd hXpos.le
  calc ‖((K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ)) * S +
          (X : ℂ)⁻¹ * ((H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v) -
          (X : ℂ)⁻¹ * ∫ v in ((K : ℝ) * H)..X, f v‖
    _ ≤ ‖((K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ)) * S +
          (X : ℂ)⁻¹ * ((H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v)‖ +
        ‖(X : ℂ)⁻¹ * ∫ v in ((K : ℝ) * H)..X, f v‖ := norm_sub_le _ _
    _ ≤ (‖((K : ℂ)⁻¹ - (X : ℂ)⁻¹ * (H : ℂ)) * S‖ +
          ‖(X : ℂ)⁻¹ * ((H : ℂ) * S - ∫ v in (0 : ℝ)..((K : ℝ) * H), f v)‖) +
        ‖(X : ℂ)⁻¹ * ∫ v in ((K : ℝ) * H)..X, f v‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (H / X + C_lip * H) + H / X := add_le_add (add_le_add ht1 ht2) ht3
    _ = 2 * H / X + C_lip * H := by ring

/-! ### Section 4: Piecewise-Floor Integral Splitting on `[0, 1]` -/

/-- Splitting the unit-interval integral of a function of `⌊Q * u⌋` and `Int.fract (Q * u)` into
the average of the `Q` piece integrals over `[0, 1]`. -/
theorem integral_piecewise_floor_eq_avg {Q : ℕ} (hQ : 1 ≤ Q) (F : ℤ → ℝ → ℂ)
    (hcont : ∀ m ∈ Finset.range Q, ContinuousOn (F (m : ℤ)) (Set.Icc (0 : ℝ) 1)) :
    ∫ u in (0 : ℝ)..1, F ⌊(Q : ℝ) * u⌋ (Int.fract ((Q : ℝ) * u)) =
      (Q : ℂ)⁻¹ * ∑ m ∈ Finset.range Q, ∫ x in (0 : ℝ)..1, F (m : ℤ) x := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  let g : ℝ → ℂ := fun u ↦ F ⌊(Q : ℝ) * u⌋ (Int.fract ((Q : ℝ) * u))
  let a : ℕ → ℝ := fun m ↦ (m : ℝ) / (Q : ℝ)
  have hpiece : ∀ m ∈ Finset.range Q,
      IntervalIntegrable g volume (a m) (a (m + 1)) ∧
        ∫ u in (a m)..(a (m + 1)), g u =
          (Q : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1, F (m : ℤ) x := by
    intro m hm
    let h : ℝ → ℂ := fun u ↦ F (m : ℤ) ((Q : ℝ) * u - (m : ℝ))
    have hab : a m ≤ a (m + 1) := by
      dsimp only [a]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hQpos.le
    have hh_int : IntervalIntegrable h volume (a m) (a (m + 1)) := by
      have hh_cont : ContinuousOn h (Set.uIcc (a m) (a (m + 1))) := by
        rw [Set.uIcc_of_le hab]
        refine (hcont m hm).comp
          ((continuous_const.mul continuous_id).sub continuous_const).continuousOn ?_
        intro u hu
        dsimp only [a] at hu
        have h1 : (m : ℝ) ≤ (Q : ℝ) * u := by
          have := mul_le_mul_of_nonneg_left hu.1 hQpos.le
          rwa [mul_div_cancel₀ _ hQpos.ne'] at this
        have h2 : (Q : ℝ) * u ≤ ((m + 1 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hu.2 hQpos.le
          rwa [mul_div_cancel₀ _ hQpos.ne'] at this
        exact ⟨by linarith, by push_cast at h2; linarith⟩
      exact hh_cont.intervalIntegrable
    have hae_ne : ∀ᵐ u ∂volume, u ≠ a (m + 1) := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact MeasureTheory.measure_singleton (a (m + 1))
    have hae_eq : ∀ᵐ u ∂volume, u ∈ Set.uIoc (a m) (a (m + 1)) → g u = h u := by
      filter_upwards [hae_ne] with u hune hu
      rw [Set.uIoc_of_le hab] at hu
      have hlt : u < a (m + 1) := lt_of_le_of_ne hu.2 hune
      have h1 : (m : ℝ) ≤ (Q : ℝ) * u := by
        have := mul_le_mul_of_nonneg_left hu.1.le hQpos.le
        rwa [mul_div_cancel₀ _ hQpos.ne'] at this
      have h2 : (Q : ℝ) * u < (m : ℝ) + 1 := by
        have := mul_lt_mul_of_pos_left hlt hQpos
        rw [mul_div_cancel₀ _ hQpos.ne'] at this
        push_cast at this
        exact this
      have hfl : ⌊(Q : ℝ) * u⌋ = (m : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      dsimp only [g, h]
      rw [Int.fract, hfl]
      simp
    have hg_int : IntervalIntegrable g volume (a m) (a (m + 1)) := by
      refine hh_int.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_eq] with u hu hmem
      exact (hu hmem).symm
    have hg_eq : ∫ u in (a m)..(a (m + 1)), g u = ∫ u in (a m)..(a (m + 1)), h u :=
      intervalIntegral.integral_congr_ae hae_eq
    have hh_eval : ∫ u in (a m)..(a (m + 1)), h u =
        (Q : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1, F (m : ℤ) x := by
      dsimp only [h]
      rw [intervalIntegral.integral_comp_mul_sub (f := F (m : ℤ)) (a := a m) (b := a (m + 1))
        (c := (Q : ℝ)) (d := (m : ℝ)) hQpos.ne']
      have h0 : (Q : ℝ) * a m - (m : ℝ) = 0 := by
        dsimp only [a]; rw [mul_div_cancel₀ _ hQpos.ne', sub_self]
      have h1 : (Q : ℝ) * a (m + 1) - (m : ℝ) = 1 := by
        dsimp only [a]; rw [mul_div_cancel₀ _ hQpos.ne']; push_cast; ring
      rw [h0, h1, Complex.real_smul]
      simp
    exact ⟨hg_int, hg_eq.trans hh_eval⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := a) (n := Q) (fun m hm ↦ (hpiece m (Finset.mem_range.mpr hm)).1)
  have ha0 : a 0 = 0 := by dsimp only [a]; simp
  have haQ : a Q = 1 := by dsimp only [a]; exact div_self hQpos.ne'
  rw [ha0, haQ] at hsum
  rw [← hsum]
  calc ∑ m ∈ Finset.range Q, ∫ u in (a m)..(a (m + 1)), g u
    _ = ∑ m ∈ Finset.range Q, (Q : ℂ)⁻¹ * ∫ x in (0 : ℝ)..1, F (m : ℤ) x :=
        Finset.sum_congr rfl fun m hm ↦ (hpiece m hm).2
    _ = (Q : ℂ)⁻¹ * ∑ m ∈ Finset.range Q, ∫ x in (0 : ℝ)..1, F (m : ℤ) x :=
        (Finset.mul_sum _ _ _).symm

/-! ### Section 5: Periodic Residue Average Invariance -/

private lemma periodic_add_mul {q : ℕ} {f : ℕ → ℂ} (hf : ∀ n : ℕ, f (n + q) = f n)
    (k n : ℕ) : f (n + k * q) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, hf, ih]

private lemma sum_range_mul_eq_of_periodic {q : ℕ} (d : ℕ)
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, f (n + q) = f n) :
    ∑ j ∈ Finset.range (d * q), f j = (d : ℂ) * ∑ j ∈ Finset.range q, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ j ∈ Finset.range q, f (d * q + j) = ∑ j ∈ Finset.range q, f j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [add_comm, periodic_add_mul hf d j]
    rw [hshift]
    push_cast; ring

/-- Scaling the modulus of a `q`-periodic average over `Finset.range q` by any positive integer
`d ≥ 1` leaves the average unchanged. -/
theorem avg_range_mul_eq_of_periodic {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, f (n + q) = f n) :
    ((d * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (d * q), f j =
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f j := by
  rw [sum_range_mul_eq_of_periodic d hf]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hd0, hq0]

/-- For a `q`-periodic function `f : ℕ → ℂ` with `1 ≤ q`, the sum over `Finset.Icc 1 q` agrees
with the sum over `Finset.range q`. -/
theorem sum_Icc_eq_sum_range_of_periodic {q : ℕ} (hq : 1 ≤ q)
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, f (n + q) = f n) :
    ∑ j ∈ Finset.Icc 1 q, f j = ∑ j ∈ Finset.range q, f j := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ']
  have h0 : f (m + 1) = f 0 := by simpa using hf 0
  rw [h0]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    rcases Finset.mem_Icc.mp hj₁ with ⟨_, _⟩
    rcases Finset.mem_Icc.mp hj₂ with ⟨_, _⟩
    omega
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    congr 1; omega

/-- Scaling the modulus of a `q`-periodic average over `Finset.Icc 1 q` by any positive integer
`d ≥ 1` leaves the average unchanged. -/
theorem avg_Icc_mul_eq_of_periodic {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, f (n + q) = f n) :
    ((d * q : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (d * q), f j =
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 q, f j := by
  have hfdq : ∀ n : ℕ, f (n + d * q) = f n := fun n ↦ periodic_add_mul hf d n
  rw [sum_Icc_eq_sum_range_of_periodic (Nat.mul_pos hd hq) hfdq,
    sum_Icc_eq_sum_range_of_periodic hq hf]
  exact avg_range_mul_eq_of_periodic hq hd hf

end Papers.arxiv_2608_30078

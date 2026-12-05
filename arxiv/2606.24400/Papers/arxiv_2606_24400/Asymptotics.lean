module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Møller Nielsen, "Improved asymptotic
   upper bound on the $n$-queens completion threshold", arXiv:2606.24400 (v1),
   https://arxiv.org/abs/2606.24400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24400.RiemannApprox
public import Papers.arxiv_2606_24400.Weighting

/-!
# Asymptotic Line-Weight Sum Bounds for Section 3.3

Formalization of the per-line-type asymptotic Riemann-sum upper bounds and total line-weight
estimate (`eq:w_sum_final`) in Hugo Møller Nielsen, *Improved asymptotic upper bound on the
$n$-queens completion threshold* (`arXiv:2606.24400v1`,
`qc_ub.tex`), under standard Lean axioms.

## Main declarations

- **Row and column sums**: `sum_rowWeight_le`, `sum_colWeight_le`.
- **Main-diagonal sum**: `sum_diagWeight_le`.
- **Antidiagonal sum**: `sum_antidiagHat_le`, `sum_nielsenAntidiag_hat_ge`,
  `sum_antidiagWeight_le`.
- **Combined total line-weight bound**: `lineWeightSum_nielsenWeight_le`.

## Source correspondence

- Section 3.3 row, column, diagonal, and antidiagonal Riemann-sum estimates (`qc_ub.tex:3786–3824`):
  `sum_rowWeight_le`, `sum_colWeight_le`, `sum_diagWeight_le`, `sum_antidiagHat_le`,
  `sum_nielsenAntidiag_hat_ge`, `sum_antidiagWeight_le`.
- `\label{eq:w_sum_final}` (`qc_ub.tex:3825–3832`): `lineWeightSum_nielsenWeight_le`.

## Formalization Notes

None for the asymptotic sum estimates in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_24400

open Combinatorics.Chessboard
open scoped Papers.arxiv_2606_24400

/-! ### 1. Interval Reindexing and Riemann Helpers -/

private lemma sum_Icc_one_int_eq_Ico {n : ℕ} (g : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), g i = ∑ k ∈ Finset.Ico 0 n, g ((k : ℤ) + 1) := by
  refine Finset.sum_bij (fun i _ ↦ Int.toNat (i - 1)) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; exact ⟨Nat.zero_le _, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨(k : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; omega

private lemma sum_Icc_natCast_eq_Ico {a b : ℕ} (g : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (a : ℤ) (b : ℤ), g i = ∑ k ∈ Finset.Ico a (b + 1), g k := by
  refine Finset.sum_bij (fun i _ ↦ Int.toNat i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; omega

private lemma sum_Icc_int_one_eq_Ico {b : ℕ} (g : ℤ → ℝ) :
    ∑ l ∈ Finset.Icc (1 : ℤ) (b : ℤ), g l = ∑ l ∈ Finset.Ico 1 (b + 1), g l := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := Nat.cast_one.symm
  rw [h1, sum_Icc_natCast_eq_Ico]

private lemma lt_of_lt_min_ceil {k n : ℕ} {u L : ℝ} (hL : 0 < L)
    (hk : k < min n (Nat.ceil (u * L))) : (k : ℝ) / L < u :=
  (div_lt_iff₀ hL).mpr (Nat.lt_ceil.mp (hk.trans_le (min_le_right _ _)))

private lemma le_of_min_ceil_le {k n : ℕ} {u L : ℝ} (hL : 0 < L)
    (hmin : min n (Nat.ceil (u * L)) ≤ k) (hkn : k < n) : u ≤ (k : ℝ) / L := by
  have hceil : Nat.ceil (u * L) ≤ k := by
    rcases min_cases n (Nat.ceil (u * L)) with ⟨_, _⟩ | ⟨h2, _⟩
    · omega
    · rw [← h2]; exact hmin
  exact (le_div_iff₀ hL).mpr (Nat.ceil_le.mp hceil)

private lemma lt_of_lt_min_floor_succ {k n : ℕ} {u L : ℝ} (hL : 0 < L) (hu : 0 ≤ u)
    (hk : k < min n (Nat.floor (u * L) + 1)) : (k : ℝ) / L ≤ u := by
  have hle : k ≤ Nat.floor (u * L) := Nat.le_of_lt_succ (hk.trans_le (min_le_right _ _))
  exact (div_le_iff₀ hL).mpr ((Nat.le_floor_iff (mul_nonneg hu hL.le)).mp hle)

private lemma le_of_min_floor_succ_le {k n : ℕ} {u L : ℝ} (hL : 0 < L)
    (hmin : min n (Nat.floor (u * L) + 1) ≤ k) (hkn : k < n) : u < (k : ℝ) / L := by
  have hle : Nat.floor (u * L) + 1 ≤ k := by
    rcases min_cases n (Nat.floor (u * L) + 1) with ⟨_, _⟩ | ⟨h2, _⟩
    · omega
    · rw [← h2]; exact hmin
  exact (lt_div_iff₀ hL).mpr (Nat.lt_of_floor_lt (Nat.lt_of_succ_le hle))

private lemma sum_Ico_one_sub_mul_le {a b : ℕ} {t α L : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (ht0 : 0 ≤ t) (hα : 0 < α) (ht : t / 2 ≤ 1 / α)
    (hmem : ∀ i ∈ Finset.Ico a b, (i : ℝ) / L ∈ Set.Icc (t / 2) (1 / α)) :
    ∑ i ∈ Finset.Ico a b, (1 - α * ((i : ℝ) / L)) ≤
      L * (1 / (2 * α) - t / 2 + α * t ^ 2 / 8) + 1 := by
  have hriem := sum_Ico_le_mul_integral_add_of_antitoneOn (f := fun x ↦ 1 - α * x)
    (a := a) (b := b) (c := 0) (L := L) (u := t / 2) (v := 1 / α) (M := 1)
    hab hL ht (fun i hi ↦ by simp only [sub_zero]; exact hmem i hi)
    (fun _ _ _ _ hxy ↦ by nlinarith)
    (fun _ hx ↦ by have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'; nlinarith [hx.2])
    (fun _ hx ↦ by nlinarith [hx.1])
  simp only [sub_zero] at hriem
  rwa [integral_diag_piece t α hα ht] at hriem

private lemma sum_Ico_split_three_le {f : ℕ → ℝ} {a b n : ℕ} {B : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (hz1 : ∀ i ∈ Finset.Ico 1 a, f i = 0) (hz2 : ∀ i ∈ Finset.Ico b n, f i = 0)
    (hmid : ∑ i ∈ Finset.Ico a b, f i ≤ B) :
    ∑ i ∈ Finset.Ico 1 n, f i ≤ B := by
  rw [← Finset.sum_Ico_consecutive f ha (hab.trans hb),
    ← Finset.sum_Ico_consecutive f hab hb,
    Finset.sum_eq_zero hz1, Finset.sum_eq_zero hz2]
  linarith

/-! ### 2. Row and Column Weight Sums -/

private lemma sum_Ico_row_neg_slope_le {a b : ℕ} {t α L u : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (ht : t ≤ 1) (hα : 0 ≤ α)
    (hmem : ∀ k ∈ Finset.Ico a b, (k : ℝ) / L ∈ Set.Icc u (u + (1 - t) / 4)) :
    ∑ k ∈ Finset.Ico a b, (-α * ((k : ℝ) / L) + α * (u + (1 - t) / 4)) ≤
      L * (α * (1 - t) ^ 2 / 32) + α * ((1 - t) / 4) := by
  set w : ℝ := (1 - t) / 4
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hriem := sum_Ico_le_mul_integral_add_of_antitoneOn
    (f := fun x ↦ -α * x + α * (u + w)) (a := a) (b := b) (c := 0) (L := L)
    (u := u) (v := u + w) (M := α * w) hab hL (by linarith)
    (fun k hk ↦ by simp only [sub_zero]; exact hmem k hk)
    (fun _ _ _ _ hxy ↦ by nlinarith) (fun _ hx ↦ by nlinarith [hx.2])
    (fun _ hx ↦ by nlinarith [hx.1])
  simp only [sub_zero] at hriem
  have hint : ∫ x in u..(u + w), (-α * x + α * (u + w)) = α * (1 - t) ^ 2 / 32 := by
    have heq : (fun x : ℝ ↦ -α * x + α * (u + w)) =
        fun x : ℝ ↦ -α * (x - u) + α * w := by ext x; ring
    rw [heq, intervalIntegral.integral_comp_sub_right (fun y ↦ -α * y + α * w) u,
      sub_self, add_sub_cancel_left]
    exact integral_row_piece t α ht
  rwa [hint] at hriem

private lemma sum_Ico_row_pos_slope_le {a b : ℕ} {t α L u : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (ht : t ≤ 1) (hα : 0 ≤ α)
    (hmem : ∀ k ∈ Finset.Ico a b, (k : ℝ) / L ∈ Set.Icc u (u + (1 - t) / 4)) :
    ∑ k ∈ Finset.Ico a b, (α * ((k : ℝ) / L) - α * u) ≤
      L * (α * (1 - t) ^ 2 / 32) + α * ((1 - t) / 4) := by
  set w : ℝ := (1 - t) / 4
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hriem := sum_Ico_le_mul_integral_add_of_monotoneOn
    (f := fun x ↦ α * x - α * u) (a := a) (b := b) (c := 0) (L := L)
    (u := u) (v := u + w) (M := α * w) hab hL (by linarith)
    (fun k hk ↦ by simp only [sub_zero]; exact hmem k hk)
    (fun _ _ _ _ hxy ↦ by nlinarith) (fun _ hx ↦ by nlinarith [hx.1])
    (fun _ hx ↦ by nlinarith [hx.2])
  simp only [sub_zero] at hriem
  have hint : ∫ x in u..(u + w), (α * x - α * u) = α * (1 - t) ^ 2 / 32 := by
    have heq : (fun x : ℝ ↦ α * x - α * u) =
        fun x : ℝ ↦ -α * (u + w - x) + α * w := by ext x; ring
    rw [heq, intervalIntegral.integral_comp_sub_left (fun y ↦ -α * y + α * w) (u + w),
      sub_self, add_sub_cancel_left]
    exact integral_row_piece t α ht
  rwa [hint] at hriem

private lemma sum_Ico_rowWeightFn_le {n m : ℕ} {α : ℝ}
    (hn_gt : 1 < n) (hm_le : m ≤ n) (hα : 0 ≤ α) :
    ∑ k ∈ Finset.Ico 0 n, rowWeightFn ((m : ℝ) / n) α ((k : ℝ) / ((n : ℝ) - 1)) ≤
      ((n : ℝ) - 1) * (α * (1 - (m : ℝ) / n) ^ 2 / 8) + α := by
  set t : ℝ := (m : ℝ) / n
  set L : ℝ := (n : ℝ) - 1
  set a : ℝ := (1 - t) / 4
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL : 0 < L := by have hn1 : (1 : ℝ) < n := (by exact_mod_cast hn_gt); linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le)
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  set k₁ : ℕ := min n (Nat.ceil (a * L))
  set k₂ : ℕ := min n (Nat.ceil (2 * a * L))
  set k₃ : ℕ := min n (Nat.ceil ((1 - 2 * a) * L))
  set k₄ : ℕ := min n (Nat.ceil ((1 - a) * L))
  have hk01 : 0 ≤ k₁ := Nat.zero_le _
  have hk12 : k₁ ≤ k₂ := min_le_min le_rfl (Nat.ceil_mono (by nlinarith))
  have hk23 : k₂ ≤ k₃ := min_le_min le_rfl (Nat.ceil_mono (by dsimp [a]; nlinarith))
  have hk34 : k₃ ≤ k₄ := min_le_min le_rfl (Nat.ceil_mono (by nlinarith))
  have hk4n : k₄ ≤ n := min_le_left _ _
  set g : ℕ → ℝ := fun k ↦ rowWeightFn t α ((k : ℝ) / L)
  have hsplit :
      ∑ k ∈ Finset.Ico 0 n, g k =
        (∑ k ∈ Finset.Ico 0 k₁, g k) + (∑ k ∈ Finset.Ico k₁ k₂, g k) +
          (∑ k ∈ Finset.Ico k₂ k₃, g k) + (∑ k ∈ Finset.Ico k₃ k₄, g k) +
          (∑ k ∈ Finset.Ico k₄ n, g k) := by
    rw [← Finset.sum_Ico_consecutive g hk01 (hk12.trans (hk23.trans (hk34.trans hk4n))),
      ← Finset.sum_Ico_consecutive g hk12 (hk23.trans (hk34.trans hk4n)),
      ← Finset.sum_Ico_consecutive g hk23 (hk34.trans hk4n),
      ← Finset.sum_Ico_consecutive g hk34 hk4n]; ring
  have hs1 : ∑ k ∈ Finset.Ico 0 k₁, g k ≤ L * (α * (1 - t) ^ 2 / 32) + α * a := by
    have heq : ∑ k ∈ Finset.Ico 0 k₁, g k =
        ∑ k ∈ Finset.Ico 0 k₁, (-α * ((k : ℝ) / L) + α * (0 + (1 - t) / 4)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt := lt_of_lt_min_ceil hL (Finset.mem_Ico.mp hk).2
      change rowWeightFn t α ((k : ℝ) / L) = _
      rw [rowWeightFn_apply, ite_eq_left hlt]; ring
    rw [heq]
    exact sum_Ico_row_neg_slope_le hk01 hL ht1 hα fun k hk ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hL.le,
        by rw [zero_add]; exact (lt_of_lt_min_ceil hL (Finset.mem_Ico.mp hk).2).le⟩
  have hs2 : ∑ k ∈ Finset.Ico k₁ k₂, g k ≤ L * (α * (1 - t) ^ 2 / 32) + α * a := by
    have heq : ∑ k ∈ Finset.Ico k₁ k₂, g k =
        ∑ k ∈ Finset.Ico k₁ k₂, (α * ((k : ℝ) / L) - α * a) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hge := le_of_min_ceil_le hL hk.1 (hk.2.trans_le (hk23.trans (hk34.trans hk4n)))
      have hlt := lt_of_lt_min_ceil hL hk.2
      change rowWeightFn t α ((k : ℝ) / L) = _
      rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr hge),
        ite_eq_left (by dsimp [a] at hlt; linarith)]; dsimp [a]; ring
    rw [heq]
    refine sum_Ico_row_pos_slope_le hk12 hL ht1 hα fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; have hlt := lt_of_lt_min_ceil hL hk.2
    exact ⟨le_of_min_ceil_le hL hk.1 (hk.2.trans_le (hk23.trans (hk34.trans hk4n))),
      by dsimp [a] at hlt ⊢; linarith⟩
  have hs3 : ∑ k ∈ Finset.Ico k₂ k₃, g k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hge := le_of_min_ceil_le hL hk.1 (hk.2.trans_le (hk34.trans hk4n))
    have hlt := lt_of_lt_min_ceil hL hk.2
    change rowWeightFn t α ((k : ℝ) / L) = 0
    rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
      ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
      ite_eq_left (by dsimp [a] at hlt; linarith)]
  have hs4 : ∑ k ∈ Finset.Ico k₃ k₄, g k ≤ L * (α * (1 - t) ^ 2 / 32) + α * a := by
    have heq : ∑ k ∈ Finset.Ico k₃ k₄, g k =
        ∑ k ∈ Finset.Ico k₃ k₄, (-α * ((k : ℝ) / L) + α * (1 - 2 * a + (1 - t) / 4)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hge := le_of_min_ceil_le hL hk.1 (hk.2.trans_le hk4n)
      have hlt := lt_of_lt_min_ceil hL hk.2
      change rowWeightFn t α ((k : ℝ) / L) = _
      rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
        ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
        ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
        ite_eq_left (by dsimp [a] at hlt; linarith)]; dsimp [a]; ring
    rw [heq]
    refine sum_Ico_row_neg_slope_le hk34 hL ht1 hα fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; have hlt := lt_of_lt_min_ceil hL hk.2
    exact ⟨le_of_min_ceil_le hL hk.1 (hk.2.trans_le hk4n), by dsimp [a] at hlt ⊢; linarith⟩
  have hs5 : ∑ k ∈ Finset.Ico k₄ n, g k ≤ L * (α * (1 - t) ^ 2 / 32) + α * a := by
    have heq : ∑ k ∈ Finset.Ico k₄ n, g k =
        ∑ k ∈ Finset.Ico k₄ n, (α * ((k : ℝ) / L) - α * (1 - a)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hge := le_of_min_ceil_le hL hk.1 hk.2
      change rowWeightFn t α ((k : ℝ) / L) = _
      rw [rowWeightFn_apply, ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
        ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
        ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith)),
        ite_eq_right (not_lt.mpr (by dsimp [a] at hge; linarith))]; dsimp [a]; ring
    rw [heq]
    refine sum_Ico_row_pos_slope_le hk4n hL ht1 hα fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk_le : (k : ℝ) ≤ L := by
      have : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt hk.2)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    exact ⟨le_of_min_ceil_le hL hk.1 hk.2, by dsimp [a]; linarith [(div_le_one hL).mpr hk_le]⟩
  have h4a : 4 * (α * a) ≤ α := by
    have : 4 * (α * a) = α * (1 - t) := by dsimp [a]; ring
    rw [this]; nlinarith
  linarith [hsplit, hs1, hs2, hs3, hs4, hs5]

private lemma sum_Icc_rowWeightFn_le {n m : ℕ} {α : ℝ} (hn_gt : 1 < n) (hm_le : m ≤ n)
    (hα : 0 ≤ α) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n,
      rowWeightFn ((m : ℝ) / n) α (((i : ℝ) - 1) / ((n : ℝ) - 1)) ≤
      ((n : ℝ) - 1) * (α * (1 - (m : ℝ) / n) ^ 2 / 8) + α := by
  rw [sum_Icc_one_int_eq_Ico]
  have heq :
      ∑ k ∈ Finset.Ico 0 n,
        rowWeightFn ((m : ℝ) / n) α (((((k : ℤ) + 1 : ℤ) : ℝ) - 1) / ((n : ℝ) - 1)) =
      ∑ k ∈ Finset.Ico 0 n, rowWeightFn ((m : ℝ) / n) α ((k : ℝ) / ((n : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; push_cast; ring
  rw [heq]
  exact sum_Ico_rowWeightFn_le hn_gt hm_le hα

/-- Upper bound on the sum of row weights of `nielsenWeight n m α`. -/
theorem sum_rowWeight_le {n m : ℕ} {α : ℝ} (hn_gt : 1 < n) (hm_le : m ≤ n) (hα : 0 ≤ α) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n,
      (if hi : i ∈ Set.Icc (1 : ℤ) n then nielsenWeight n m α (.row i hi) else 0) ≤
      ((n : ℝ) - 1) * (α * (1 - (m : ℝ) / n) ^ 2 / 8) + α := by
  have h1 :
      (∑ i ∈ Finset.Icc (1 : ℤ) n,
        if hi : i ∈ Set.Icc (1 : ℤ) n then nielsenWeight n m α (.row i hi) else 0) =
      ∑ i ∈ Finset.Icc (1 : ℤ) n,
        rowWeightFn ((m : ℝ) / n) α (((i : ℝ) - 1) / ((n : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Set.mem_Icc.mpr (Finset.mem_Icc.mp hi)), nielsenWeight_row]
  rw [h1]; exact sum_Icc_rowWeightFn_le hn_gt hm_le hα

/-- Upper bound on the sum of column weights of `nielsenWeight n m α`. -/
theorem sum_colWeight_le {n m : ℕ} {α : ℝ} (hn_gt : 1 < n) (hm_le : m ≤ n) (hα : 0 ≤ α) :
    ∑ j ∈ Finset.Icc (1 : ℤ) n,
      (if hj : j ∈ Set.Icc (1 : ℤ) n then nielsenWeight n m α (.col j hj) else 0) ≤
      ((n : ℝ) - 1) * (α * (1 - (m : ℝ) / n) ^ 2 / 8) + α := by
  have h1 :
      (∑ j ∈ Finset.Icc (1 : ℤ) n,
        if hj : j ∈ Set.Icc (1 : ℤ) n then nielsenWeight n m α (.col j hj) else 0) =
      ∑ j ∈ Finset.Icc (1 : ℤ) n,
        rowWeightFn ((m : ℝ) / n) α (((j : ℝ) - 1) / ((n : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dite_eq_left (Set.mem_Icc.mpr (Finset.mem_Icc.mp hj)), nielsenWeight_col]
  rw [h1]; exact sum_Icc_rowWeightFn_le hn_gt hm_le hα

/-! ### 3. Main-Diagonal Weight Sum -/

private lemma sum_Ico_diag_pos_le {n : ℕ} {t α L : ℝ} (hn_gt : 1 < n) (hL : 0 < L)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hLn : L ≤ n) (hα : 0 < α) (ht_lt : t < 1 / α) :
    ∑ i ∈ Finset.Ico 1 n, diagWeightFn t α ((i : ℝ) / L) ≤
      L * (1 / (2 * α) - t / 2 + α * t ^ 2 / 8) + 1 := by
  set a₁ : ℕ := max 1 (Nat.ceil ((t / 2) * L))
  set b₁ : ℕ := min n (Nat.ceil ((1 / α) * L))
  have ha₁ : 1 ≤ a₁ := le_max_left _ _
  have hb₁ : b₁ ≤ n := min_le_left _ _
  have hab : a₁ ≤ b₁ := max_le (le_min (by omega) (Nat.ceil_pos.mpr (by positivity)))
    (le_min (Nat.ceil_le.mpr (by nlinarith)) (Nat.ceil_mono (by nlinarith)))
  refine sum_Ico_split_three_le ha₁ hab hb₁ (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_
  · rw [Finset.mem_Ico] at hi
    have hlt_ceil : i < Nat.ceil ((t / 2) * L) := by
      rcases max_cases 1 (Nat.ceil ((t / 2) * L)) with ⟨h1, _⟩ | ⟨h2, _⟩
      · omega
      · exact h2 ▸ hi.2
    have hlt : (i : ℝ) / L < t / 2 := (div_lt_iff₀ hL).mpr (Nat.lt_ceil.mp hlt_ceil)
    have hpos : 0 < (i : ℝ) / L := div_pos (Nat.cast_pos.mpr (by omega)) hL
    rw [diagWeightFn_apply, ite_eq_right (not_le.mpr (hlt.trans (by linarith))),
      ite_eq_right (not_le.mpr hlt), ite_eq_left (by linarith)]
  · rw [Finset.mem_Ico] at hi
    rw [diagWeightFn_apply, ite_eq_left (le_of_min_ceil_le hL hi.1 hi.2)]
  · have hmid :
        ∑ i ∈ Finset.Ico a₁ b₁, diagWeightFn t α ((i : ℝ) / L) =
          ∑ i ∈ Finset.Ico a₁ b₁, (1 - α * ((i : ℝ) / L)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hge : t / 2 ≤ (i : ℝ) / L :=
        (le_div_iff₀ hL).mpr (Nat.ceil_le.mp ((le_max_right 1 _).trans hi.1))
      rw [diagWeightFn_apply, ite_eq_right (not_le.mpr (lt_of_lt_min_ceil hL hi.2)),
        ite_eq_left hge]
    rw [hmid]
    refine sum_Ico_one_sub_mul_le hab hL ht0.le hα (by linarith) fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact ⟨(le_div_iff₀ hL).mpr (Nat.ceil_le.mp ((le_max_right 1 _).trans hi.1)),
      (lt_of_lt_min_ceil hL hi.2).le⟩

private lemma sum_Ico_diag_neg_le {n : ℕ} {t α L : ℝ} (hn_gt : 1 < n) (hL : 0 < L)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hLn : L ≤ n) (hα : 0 < α) (ht_lt : t < 1 / α) :
    ∑ i ∈ Finset.Ico 1 n, diagWeightFn t α (-((i : ℝ) / L)) ≤
      L * (1 / (2 * α) - t / 2 + α * t ^ 2 / 8) + 1 := by
  set a₂ : ℕ := max 1 (Nat.floor ((t / 2) * L) + 1)
  set b₂ : ℕ := min n (Nat.floor ((1 / α) * L) + 1)
  have ha₂ : 1 ≤ a₂ := le_max_left _ _
  have hb₂ : b₂ ≤ n := min_le_left _ _
  have hab : a₂ ≤ b₂ := by
    have hf_lt_n : Nat.floor ((t / 2) * L) < n :=
      (Nat.floor_lt (by positivity)).mpr (by
        have hn1 : (1 : ℝ) < n := (by exact_mod_cast hn_gt); nlinarith)
    exact max_le (le_min (by omega) (Nat.le_add_left 1 _))
      (le_min hf_lt_n (Nat.add_le_add_right (Nat.floor_mono (by nlinarith)) 1))
  refine sum_Ico_split_three_le ha₂ hab hb₂ (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_
  · rw [Finset.mem_Ico] at hi
    have hlt_fl : i < Nat.floor ((t / 2) * L) + 1 := by
      rcases max_cases 1 (Nat.floor ((t / 2) * L) + 1) with ⟨h1, _⟩ | ⟨h2, _⟩
      · omega
      · exact h2 ▸ hi.2
    have hle : (i : ℝ) / L ≤ t / 2 :=
      (div_le_iff₀ hL).mpr ((Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ hlt_fl))
    have hpos : 0 < (i : ℝ) / L := div_pos (Nat.cast_pos.mpr (by omega)) hL
    have hinv : 0 < 1 / α := one_div_pos.mpr hα
    rw [diagWeightFn_apply, ite_eq_right (not_le.mpr (by linarith)),
      ite_eq_right (not_le.mpr (by linarith)), ite_eq_left (by linarith)]
  · rw [Finset.mem_Ico] at hi
    have hgt := le_of_min_floor_succ_le hL hi.1 hi.2
    have hinv : 0 < 1 / α := one_div_pos.mpr hα
    rw [diagWeightFn_apply, ite_eq_right (not_le.mpr (by linarith)),
      ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_le.mpr (by linarith)),
      ite_eq_right (not_le.mpr (by linarith))]
  · have hmid :
        ∑ i ∈ Finset.Ico a₂ b₂, diagWeightFn t α (-((i : ℝ) / L)) =
          ∑ i ∈ Finset.Ico a₂ b₂, (1 - α * ((i : ℝ) / L)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hgt : t / 2 < (i : ℝ) / L := (lt_div_iff₀ hL).mpr
        (Nat.lt_of_floor_lt (Nat.lt_of_succ_le ((le_max_right 1 _).trans hi.1)))
      have hle := lt_of_lt_min_floor_succ hL (one_div_nonneg.mpr hα.le) hi.2
      have hinv : 0 < 1 / α := one_div_pos.mpr hα
      rw [diagWeightFn_apply, ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_left (by linarith)]; ring
    rw [hmid]
    refine sum_Ico_one_sub_mul_le hab hL ht0.le hα (by linarith) fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact ⟨((lt_div_iff₀ hL).mpr
      (Nat.lt_of_floor_lt (Nat.lt_of_succ_le ((le_max_right 1 _).trans hi.1)))).le,
      lt_of_lt_min_floor_succ hL (one_div_nonneg.mpr hα.le) hi.2⟩

/-- Upper bound on the sum of main-diagonal weights of `nielsenWeight n m α`. -/
theorem sum_diagWeight_le {n m : ℕ} {α : ℝ} (hn_gt : 1 < n) (hm_pos : 1 ≤ m)
    (hm_le : m ≤ n) (hα : 0 < α) (ht_lt : (m : ℝ) / n < 1 / α) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
      (if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then
        nielsenWeight n m α (.diag k hk) else 0) ≤
      ((n : ℝ) - 1) * (1 / α - (m : ℝ) / n + α * ((m : ℝ) / n) ^ 2 / 4) + 2 := by
  set t : ℝ := (m : ℝ) / n
  set L : ℝ := (n : ℝ) - 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL : 0 < L := by have hn1 : (1 : ℝ) < n := (by exact_mod_cast hn_gt); linarith
  have ht0 : 0 < t := div_pos (by exact_mod_cast hm_pos) hn_pos
  have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le)
  have hLn : L ≤ n := by dsimp [L]; linarith
  have heq :
      (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
        if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then
          nielsenWeight n m α (.diag k hk) else 0) =
      (∑ i ∈ Finset.Ico 1 n, diagWeightFn t α ((i : ℝ) / L)) +
        ∑ i ∈ Finset.Ico 1 n, diagWeightFn t α (-((i : ℝ) / L)) := by
    have h1 :
        (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
          if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then
            nielsenWeight n m α (.diag k hk) else 0) =
        ∑ k ∈ Finset.Icc ((1 : ℕ) : ℤ) ((2 * n - 1 : ℕ) : ℤ),
          diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L) := by
      rw [Nat.cast_one, show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [dite_eq_left (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk)), nielsenWeight_diag]
    rw [h1, sum_Icc_natCast_eq_Ico, show (2 * n - 1) + 1 = 2 * n by omega]
    simp only [Int.cast_natCast]
    have hsp :
        ∑ k ∈ Finset.Ico 1 (2 * n), diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L) =
          (∑ k ∈ Finset.Ico 1 n, diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L)) +
          (∑ k ∈ Finset.Ico n (n + 1), diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L)) +
          (∑ k ∈ Finset.Ico (n + 1) (2 * n), diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L)) := by
      rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n) (by omega : n ≤ 2 * n),
        ← Finset.sum_Ico_consecutive _ (by omega : n ≤ n + 1) (by omega : n + 1 ≤ 2 * n)]; ring
    have hleft :
        ∑ k ∈ Finset.Ico 1 n, diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L) =
          ∑ i ∈ Finset.Ico 1 n, diagWeightFn t α ((i : ℝ) / L) := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro i hi; rw [Finset.mem_Ico] at hi
        exact ⟨n - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; congr 1; rw [Nat.cast_sub hk.2.le]
    have hmid : ∑ k ∈ Finset.Ico n (n + 1), diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L) = 0 := by
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, sub_self, zero_div, diagWeightFn_apply,
        ite_eq_right (not_le.mpr (by positivity)), ite_eq_right (not_le.mpr (by linarith)),
        ite_eq_left (by linarith)]
    have hright :
        ∑ k ∈ Finset.Ico (n + 1) (2 * n), diagWeightFn t α (((n : ℝ) - (k : ℝ)) / L) =
          ∑ i ∈ Finset.Ico 1 n, diagWeightFn t α (-((i : ℝ) / L)) := by
      refine Finset.sum_bij (fun k _ ↦ k - n) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro i hi; rw [Finset.mem_Ico] at hi
        exact ⟨n + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; rw [Nat.cast_sub (by omega : n ≤ k)]; ring
    rw [hsp, hleft, hmid, hright, add_zero]
  have hp := sum_Ico_diag_pos_le hn_gt hL ht0 ht1 hLn hα ht_lt
  have hn := sum_Ico_diag_neg_le hn_gt hL ht0 ht1 hLn hα ht_lt
  have hadd : L * (1 / (2 * α) - t / 2 + α * t ^ 2 / 8) + 1 +
      (L * (1 / (2 * α) - t / 2 + α * t ^ 2 / 8) + 1) =
      L * (1 / α - t + α * t ^ 2 / 4) + 2 := by
    field_simp [hα.ne']; ring
  linarith [heq, hp, hn, hadd]

/-! ### 4. Antidiagonal Hat and Excluded-Set Sums -/

/-- Upper bound on the full antidiagonal hat sum over `1 ≤ k ≤ 2n - 1`. -/
theorem sum_antidiagHat_le {n : ℕ} {α : ℝ} (hn_gt : 1 < n) (hα : 0 < α) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
      antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) ≤ ((n : ℝ) - 1) / α + 3 := by
  set L : ℝ := (n : ℝ) - 1
  have hL : 0 < L := by have hn1 : (1 : ℝ) < n := (by exact_mod_cast hn_gt); linarith
  have hLn : L = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hreidx :
      ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1), antidiagHatFn α (((k : ℝ) - 1) / L) =
        ∑ j ∈ Finset.Ico 0 (2 * n - 1), antidiagHatFn α ((j : ℝ) / L) := by
    refine Finset.sum_bij (fun k _ ↦ Int.toNat (k - 1)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨(j : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 2
      exact_mod_cast (by omega : k - 1 = (Int.toNat (k - 1) : ℤ))
  have hsplit :
      ∑ j ∈ Finset.Ico 0 (2 * n - 1), antidiagHatFn α ((j : ℝ) / L) =
        (∑ j ∈ Finset.Ico 0 (n - 1), antidiagHatFn α ((j : ℝ) / L)) +
        (∑ j ∈ Finset.Ico (n - 1) n, antidiagHatFn α ((j : ℝ) / L)) +
        (∑ j ∈ Finset.Ico n (2 * n - 1), antidiagHatFn α ((j : ℝ) / L)) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ n - 1) (by omega : n - 1 ≤ 2 * n - 1),
      ← Finset.sum_Ico_consecutive _ (by omega : n - 1 ≤ n) (by omega : n ≤ 2 * n - 1)]; ring
  have hleft : ∑ j ∈ Finset.Ico 0 (n - 1), antidiagHatFn α ((j : ℝ) / L) ≤ L / (2 * α) + 1 := by
    set j₀ : ℕ := Nat.ceil ((1 - 1 / α) * L)
    have hj₀ : j₀ ≤ n - 1 := Nat.ceil_le.mpr (by
      rw [← hLn]; have := one_div_pos.mpr hα; nlinarith)
    have hsp :
        ∑ j ∈ Finset.Ico 0 (n - 1), antidiagHatFn α ((j : ℝ) / L) =
          (∑ j ∈ Finset.Ico 0 j₀, antidiagHatFn α ((j : ℝ) / L)) +
          ∑ j ∈ Finset.Ico j₀ (n - 1), antidiagHatFn α ((j : ℝ) / L) :=
      (Finset.sum_Ico_consecutive _ (Nat.zero_le j₀) hj₀).symm
    have hz : ∑ j ∈ Finset.Ico 0 j₀, antidiagHatFn α ((j : ℝ) / L) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [antidiagHatFn_eq_piecewise hα,
        ite_eq_left ((div_lt_iff₀ hL).mpr (Nat.lt_ceil.mp (Finset.mem_Ico.mp hj).2))]
    have hpos_sum :
        ∑ j ∈ Finset.Ico j₀ (n - 1), antidiagHatFn α ((j : ℝ) / L) =
          ∑ j ∈ Finset.Ico j₀ (n - 1), (1 + α * ((j : ℝ) / L) - α) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hge : 1 - 1 / α ≤ (j : ℝ) / L := (le_div_iff₀ hL).mpr (Nat.ceil_le.mp hj.1)
      have hlt : (j : ℝ) / L < 1 :=
        (div_lt_one hL).mpr (hLn ▸ (Nat.cast_lt.mpr hj.2 : (j : ℝ) < ((n - 1 : ℕ) : ℝ)))
      rw [antidiagHatFn_eq_piecewise hα, ite_eq_right (not_lt.mpr hge), ite_eq_left hlt.le]
    have hriem := sum_Ico_le_mul_integral_add_of_monotoneOn (f := fun x ↦ 1 + α * x - α)
      (a := j₀) (b := n - 1) (c := 0) (L := L) (u := 1 - 1 / α) (v := 1) (M := 1)
      hj₀ hL (by have := one_div_pos.mpr hα; linarith)
      (fun j hj ↦ by
        simp only [sub_zero]; rw [Finset.mem_Ico] at hj
        exact ⟨(le_div_iff₀ hL).mpr (Nat.ceil_le.mp hj.1),
          ((div_lt_one hL).mpr (hLn ▸ (Nat.cast_lt.mpr hj.2 : (j : ℝ) < ((n - 1 : ℕ) : ℝ)))).le⟩)
      (fun _ _ _ _ hxy ↦ by nlinarith)
      (fun _ hx ↦ by have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'; nlinarith [hx.1])
      (fun _ hx ↦ by nlinarith [hx.2])
    simp only [sub_zero] at hriem
    have hl : L * ∫ x in (1 - 1 / α)..(1 : ℝ), (1 + α * x - α) = L / (2 * α) := by
      rw [integral_antidiag_hat_piece α hα]; ring
    linarith [hsp, hz, hpos_sum, hriem, hl]
  have hmid : ∑ j ∈ Finset.Ico (n - 1) n, antidiagHatFn α ((j : ℝ) / L) = 1 := by
    have hn_eq : Finset.Ico (n - 1) n = {n - 1} := by
      rw [show n = (n - 1) + 1 by omega]; exact Nat.Ico_succ_singleton (n - 1)
    rw [hn_eq, Finset.sum_singleton, ← hLn, div_self hL.ne', antidiagHatFn_apply]; simp
  have hright :
      ∑ j ∈ Finset.Ico n (2 * n - 1), antidiagHatFn α ((j : ℝ) / L) ≤ L / (2 * α) + 1 := by
    have hbij :
        ∑ j ∈ Finset.Ico n (2 * n - 1), antidiagHatFn α ((j : ℝ) / L) =
          ∑ r ∈ Finset.Ico 1 n, antidiagHatFn α (1 + (r : ℝ) / L) := by
      refine Finset.sum_bij (fun j _ ↦ j - (n - 1)) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨(n - 1) + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 1
        have hjn : (j : ℝ) = ((n - 1 : ℕ) : ℝ) + ((j - (n - 1) : ℕ) : ℝ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
        rw [hjn, ← hLn, add_div, div_self hL.ne']
    set r₁ : ℕ := min n (Nat.ceil ((1 / α) * L))
    have hr₁1 : 1 ≤ r₁ := le_min (by omega) (Nat.ceil_pos.mpr (by positivity))
    have hr₁n : r₁ ≤ n := min_le_left _ _
    rw [hbij]
    refine sum_Ico_split_three_le (le_refl 1) hr₁1 hr₁n (fun r hr ↦ ?_) (fun r hr ↦ ?_) ?_
    · rw [Finset.mem_Ico] at hr; omega
    · rw [Finset.mem_Ico] at hr
      have hge := le_of_min_ceil_le hL hr.1 hr.2
      have hpos : 0 ≤ (r : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hL.le
      have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
      rw [antidiagHatFn_apply, add_sub_cancel_left, abs_of_nonneg hpos]
      exact max_eq_left (by nlinarith)
    · have hpos_sum :
          ∑ r ∈ Finset.Ico 1 r₁, antidiagHatFn α (1 + (r : ℝ) / L) =
            ∑ r ∈ Finset.Ico 1 r₁, (1 - α * ((r : ℝ) / L)) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hlt := lt_of_lt_min_ceil hL hr.2
        have hpos : 0 ≤ (r : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hL.le
        have h1 : α * (1 / α) = 1 := mul_div_cancel₀ 1 hα.ne'
        rw [antidiagHatFn_apply, add_sub_cancel_left, abs_of_nonneg hpos,
          max_eq_right (by nlinarith)]
      rw [hpos_sum]
      have hbound := sum_Ico_one_sub_mul_le hr₁1 hL le_rfl hα
        (by simp only [zero_div, one_div, inv_nonneg]; positivity)
        fun r hr ↦ ⟨by simp only [zero_div]; exact div_nonneg (Nat.cast_nonneg _) hL.le,
          (lt_of_lt_min_ceil hL (Finset.mem_Ico.mp hr).2).le⟩
      have hl : L * (1 / (2 * α) - 0 / 2 + α * 0 ^ 2 / 8) + 1 = L / (2 * α) + 1 := by ring
      linarith
  have hsum : L / (2 * α) + L / (2 * α) = L / α := by field_simp [hα.ne']; ring
  linarith [hreidx, hsplit, hleft, hmid, hright, hsum]

private lemma sum_Ico_abs_linear_le {a c : ℕ} {b u₀ v₀ M : ℝ}
    (hac : a ≤ c) (ha : u₀ ≤ a) (hc : ∀ l ∈ Finset.Ico a c, (l : ℝ) ≤ v₀)
    (hsplit_lo : (a : ℝ) ≤ b / 3) (hsplit_hi : b / 3 ≤ v₀)
    (hbound : ∀ x ∈ Set.Icc u₀ v₀, |3 * x - b| ≤ M) :
    ∑ l ∈ Finset.Ico a c, |3 * (l : ℝ) - b| ≤ (∫ x in u₀..v₀, |3 * x - b|) + 2 * M := by
  set p : ℕ := min c (Nat.ceil (b / 3))
  have hap : a ≤ p := le_min hac (Nat.cast_le.mp (hsplit_lo.trans (Nat.le_ceil _)))
  have hpc : p ≤ c := min_le_left _ _
  have hsp :
      ∑ l ∈ Finset.Ico a c, |3 * (l : ℝ) - b| =
        (∑ l ∈ Finset.Ico a p, |3 * (l : ℝ) - b|) +
        ∑ l ∈ Finset.Ico p c, |3 * (l : ℝ) - b| :=
    (Finset.sum_Ico_consecutive _ hap hpc).symm
  have hlo :
      ∑ l ∈ Finset.Ico a p, |3 * (l : ℝ) - b| ≤
        (∫ x in u₀..(b / 3), |3 * x - b|) + M := by
    have hriem := sum_Ico_le_mul_integral_add_of_antitoneOn (f := fun x ↦ |3 * x - b|)
      (a := a) (b := p) (c := 0) (L := 1) (u := u₀) (v := b / 3) (M := M)
      hap zero_lt_one (ha.trans hsplit_lo)
      (fun l hl ↦ by
        simp only [sub_zero, div_one]; rw [Finset.mem_Ico] at hl
        exact ⟨ha.trans (Nat.cast_le.mpr hl.1),
          (Nat.lt_ceil.mp (hl.2.trans_le (min_le_right _ _))).le⟩)
      (fun x hx y hy hxy ↦ by
        dsimp only
        have hx2 : x ≤ b / 3 := hx.2
        have hy2 : y ≤ b / 3 := hy.2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith)
      (fun x _ ↦ abs_nonneg _)
      (fun x hx ↦ hbound x ⟨hx.1, hx.2.trans hsplit_hi⟩)
    simpa only [sub_zero, div_one, one_mul] using hriem
  have hhi :
      ∑ l ∈ Finset.Ico p c, |3 * (l : ℝ) - b| ≤
        (∫ x in (b / 3)..v₀, |3 * x - b|) + M := by
    have hriem := sum_Ico_le_mul_integral_add_of_monotoneOn (f := fun x ↦ |3 * x - b|)
      (a := p) (b := c) (c := 0) (L := 1) (u := b / 3) (v := v₀) (M := M)
      hpc zero_lt_one hsplit_hi
      (fun l hl ↦ by
        simp only [sub_zero, div_one]; have hmem := Finset.mem_Ico.mp hl
        have hge := le_of_min_ceil_le zero_lt_one
          (by simpa only [mul_one] using hmem.1) hmem.2
        rw [div_one] at hge
        exact ⟨hge, hc l (Finset.mem_Ico.mpr ⟨hap.trans hmem.1, hmem.2⟩)⟩)
      (fun x hx y hy hxy ↦ by
        dsimp only
        have hx1 : b / 3 ≤ x := hx.1
        have hy1 : b / 3 ≤ y := hy.1
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith)
      (fun x _ ↦ abs_nonneg _)
      (fun x hx ↦ hbound x ⟨(ha.trans hsplit_lo).trans hx.1, hx.2⟩)
    simpa only [sub_zero, div_one, one_mul] using hriem
  have hint_eq :
      (∫ x in u₀..(b / 3), |3 * x - b|) + (∫ x in (b / 3)..v₀, |3 * x - b|) =
        ∫ x in u₀..v₀, |3 * x - b| := by
    have hcont : Continuous (fun x : ℝ ↦ |3 * x - b|) :=
      ((continuous_const.mul continuous_id).sub continuous_const).abs
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable u₀ (b / 3)) (hcont.intervalIntegrable (b / 3) v₀)
  linarith [hsp, hlo, hhi, hint_eq]

private lemma branch_hat_ge {a d : ℕ} {α L b : ℝ} {c : ℤ} (hL : 0 < L)
    (hc : ∀ l : ℕ, ((3 * (l : ℤ) + c : ℤ) - 1 : ℝ) / L - 1 = (3 * (l : ℝ) - b) / L) :
    ((d - a : ℕ) : ℝ) - (α / L) * ∑ l ∈ Finset.Ico a d, |3 * (l : ℝ) - b| ≤
      ∑ l ∈ Finset.Ico a d, antidiagHatFn α (((3 * (l : ℤ) + c : ℤ) - 1 : ℝ) / L) := by
  have hb :
      ∑ l ∈ Finset.Ico a d, (1 - α * |3 * (l : ℝ) - b| / L) ≤
        ∑ l ∈ Finset.Ico a d, antidiagHatFn α (((3 * (l : ℤ) + c : ℤ) - 1 : ℝ) / L) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [antidiagHatFn_apply, hc l, abs_div, abs_of_pos hL, ← mul_div_assoc]
    exact le_max_right _ _
  have hsimp :
      ∑ l ∈ Finset.Ico a d, (1 - α * |3 * (l : ℝ) - b| / L) =
        ((d - a : ℕ) : ℝ) - (α / L) * ∑ l ∈ Finset.Ico a d, |3 * (l : ℝ) - b| := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one, ← neg_mul,
      show ∀ x : ℝ, -(α * x / L) = -(α / L) * x by intro x; ring, ← Finset.mul_sum]
  linarith

/-- Lower bound on the antidiagonal hat sum restricted to `nielsenAntidiagFinset n m`. -/
theorem sum_nielsenAntidiag_hat_ge {n m : ℕ} {α : ℝ}
    (hn_gt : 1 < n) (hm_ge : 2 ≤ m) (hm_le : m ≤ n) (hm_mod : m % 6 = 1) (hα : 0 ≤ α) :
    ((n : ℝ) - 1) * ((m : ℝ) / n - 5 * α * ((m : ℝ) / n) ^ 2 / 12) - 15 * α ≤
      ∑ k ∈ nielsenAntidiagFinset n m, antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) := by
  set L : ℝ := (n : ℝ) - 1
  have hm7 : 7 ≤ m := by omega
  have hL : 0 < L := by have hn1 : (1 : ℝ) < n := (by exact_mod_cast hn_gt); linarith
  have hL1 : 1 ≤ L := by have hn2 : (2 : ℝ) ≤ n := (by exact_mod_cast hn_gt); linarith
  have hm2_eq : ((m / 2 : ℕ) : ℝ) = ((m : ℝ) - 1) / 2 := by
    have h2 : 2 * (m / 2) = m - 1 := by omega
    have h2R : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [← this]; exact_mod_cast h2
    linarith
  have hbranch :
      (m : ℝ) - (α / L) *
          ((∑ l ∈ Finset.Ico 1 (m / 2 + 1), |3 * (l : ℝ) - ((m : ℝ) + 1)|) +
           ∑ l ∈ Finset.Ico (m / 2 + 1) (m + 1), |3 * (l : ℝ) - (2 * (m : ℝ) + 1)|) ≤
        ∑ k ∈ nielsenAntidiagFinset n m, antidiagHatFn α (((k : ℝ) - 1) / L) := by
    rw [sum_nielsenAntidiagFinset hm_mod,
      show ((m : ℤ) / 2) = ((m / 2 : ℕ) : ℤ) by omega, sum_Icc_int_one_eq_Ico,
      show (((m / 2 : ℕ) : ℤ) + 1) = ((m / 2 + 1 : ℕ) : ℤ) by omega, sum_Icc_natCast_eq_Ico]
    have hb1 := branch_hat_ge (a := 1) (d := m / 2 + 1) (α := α) (L := L)
      (b := (m : ℝ) + 1) (c := (n : ℤ) - m - 1) hL fun l ↦ by
        have hL_eq : L = (n : ℝ) - 1 := rfl
        field_simp [hL.ne']; push_cast; rw [hL_eq]; ring
    have hb2 := branch_hat_ge (a := m / 2 + 1) (d := m + 1) (α := α) (L := L)
      (b := 2 * (m : ℝ) + 1) (c := (n : ℤ) - 2 * m - 1) hL fun l ↦ by
        have hL_eq : L = (n : ℝ) - 1 := rfl
        field_simp [hL.ne']; push_cast; rw [hL_eq]; ring
    have hre1 :
        ∑ l ∈ Finset.Ico 1 (m / 2 + 1),
          antidiagHatFn α (((3 * (l : ℤ) + ((n : ℤ) - m - 1) : ℤ) - 1 : ℝ) / L) =
        ∑ l ∈ Finset.Ico 1 (m / 2 + 1),
          antidiagHatFn α (((3 * (l : ℤ) + (n : ℤ) - m - 1 : ℤ) - 1 : ℝ) / L) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 4; omega
    have hre2 :
        ∑ l ∈ Finset.Ico (m / 2 + 1) (m + 1),
          antidiagHatFn α (((3 * (l : ℤ) + ((n : ℤ) - 2 * m - 1) : ℤ) - 1 : ℝ) / L) =
        ∑ l ∈ Finset.Ico (m / 2 + 1) (m + 1),
          antidiagHatFn α (((3 * (l : ℤ) + (n : ℤ) - 2 * m - 1 : ℤ) - 1 : ℝ) / L) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 4; omega
    have hm_sum :
        ((m / 2 + 1 - 1 : ℕ) : ℝ) + ((m + 1 - (m / 2 + 1) : ℕ) : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_add]; congr 1; omega
    linarith [hb1, hb2, hre1, hre2, hm_sum]
  have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm7
  have hs1 := sum_Ico_abs_linear_le (a := 1) (c := m / 2 + 1) (b := (m : ℝ) + 1)
    (u₀ := 0) (v₀ := (m : ℝ) / 2) (M := (m : ℝ) + 1)
    (by omega) (by norm_num)
    (fun l hl ↦ by
      have : (l : ℝ) ≤ ((m / 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_Ico.mp hl).2)
      linarith)
    (by norm_num; linarith) (by linarith)
    (fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hs2 := sum_Ico_abs_linear_le (a := m / 2 + 1) (c := m + 1) (b := 2 * (m : ℝ) + 1)
    (u₀ := (m : ℝ) / 2) (v₀ := (m : ℝ)) (M := (m : ℝ) + 1)
    (by omega) (by rw [Nat.cast_add, Nat.cast_one, hm2_eq]; linarith)
    (fun l hl ↦ Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_Ico.mp hl).2))
    (by rw [Nat.cast_add, Nat.cast_one, hm2_eq]; linarith) (by linarith)
    (fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hsum_abs :
      (∑ l ∈ Finset.Ico 1 (m / 2 + 1), |3 * (l : ℝ) - ((m : ℝ) + 1)|) +
          (∑ l ∈ Finset.Ico (m / 2 + 1) (m + 1), |3 * (l : ℝ) - (2 * (m : ℝ) + 1)|) ≤
        5 * (m : ℝ) ^ 2 / 12 + 2 / 3 + 4 * ((m : ℝ) + 1) :=
    by linarith [hs1, hs2, integral_antidiag_A_shift_add (m : ℝ) (by exact_mod_cast hm_ge)]
  have hm_div : L * ((m : ℝ) / n) ≤ (m : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : L / n ≤ 1 := (div_le_one hn_pos).mpr (by dsimp [L]; linarith)
    calc L * ((m : ℝ) / n) = (L / n) * (m : ℝ) := by ring
      _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (m : ℝ) := one_mul _
  have hm2_div : (m : ℝ) ^ 2 / L ≤ ((m : ℝ) / n) ^ 2 * L + 3 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm_le
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn_gt
    rw [← sub_nonneg]
    have hdiff : ((m : ℝ) / n) ^ 2 * L + 3 - (m : ℝ) ^ 2 / L =
        (3 * L * (n : ℝ) ^ 2 - (m : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) / (L * (n : ℝ) ^ 2) := by
      have hL_eq : L = (n : ℝ) - 1 := rfl
      field_simp [hL.ne', hn_pos.ne']; rw [hL_eq]; ring
    rw [hdiff]
    refine div_nonneg ?_ (by positivity)
    have hm2_le : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hnum : (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1) ≤ 3 * L * (n : ℝ) ^ 2 := by
      have hL_eq : L = (n : ℝ) - 1 := rfl
      rw [hL_eq]; nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right hm2_le (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ) - 1)]
  have hconst_div : (2 / 3 : ℝ) / L ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
  have hlin_div : 4 * ((m : ℝ) + 1) / L ≤ 12 := by
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm_le
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn_gt
    rw [div_le_iff₀ hL]; dsimp [L]; linarith
  have hscale :
      (α / L) * (5 * (m : ℝ) ^ 2 / 12 + 2 / 3 + 4 * ((m : ℝ) + 1)) ≤
        5 * α * ((m : ℝ) / n) ^ 2 / 12 * L + 15 * α := by
    have heq :
        (α / L) * (5 * (m : ℝ) ^ 2 / 12 + 2 / 3 + 4 * ((m : ℝ) + 1)) =
          α * (5 / 12 * ((m : ℝ) ^ 2 / L) + (2 / 3 : ℝ) / L + 4 * ((m : ℝ) + 1) / L) := by
      ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 5 / 12 * ((m : ℝ) ^ 2 / L) + (2 / 3 : ℝ) / L + 4 * ((m : ℝ) + 1) / L ≤
        5 / 12 * (((m : ℝ) / n) ^ 2 * L + 3) + 1 + 12) hα
    linarith
  have hcomb := mul_le_mul_of_nonneg_left hsum_abs (div_nonneg hα hL.le)
  linarith

/-- Upper bound on the sum of antidiagonal weights of `nielsenWeight n m α`. -/
theorem sum_antidiagWeight_le {n m : ℕ} {α : ℝ}
    (hn_gt : 1 < n) (hm_ge : 2 ≤ m) (hm_le : m ≤ n) (hm_mod : m % 6 = 1) (hα : 0 < α) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
      (if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then
        nielsenWeight n m α (.antidiag k hk) else 0) ≤
      ((n : ℝ) - 1) * (5 * α * ((m : ℝ) / n) ^ 2 / 12 - (m : ℝ) / n + 1 / α) +
        (3 + 15 * α) := by
  have hsub : nielsenAntidiagFinset n m ⊆ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1) := fun k hk ↦
    Finset.mem_Icc.mpr (nielsenAntidiagSet_subset_Icc (by omega : 1 ≤ m) hm_le
      (mem_nielsenAntidiagFinset_iff.mp hk))
  have heq :
      (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
        if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then
          nielsenWeight n m α (.antidiag k hk) else 0) =
      (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
          antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1))) -
        ∑ k ∈ nielsenAntidiagFinset n m,
          antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) := by
    have h1 :
        (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
          if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then
            nielsenWeight n m α (.antidiag k hk) else 0) =
        ∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
          (antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) -
            if k ∈ nielsenAntidiagFinset n m then
              antidiagHatFn α (((k : ℝ) - 1) / ((n : ℝ) - 1)) else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [dite_eq_left (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk)), nielsenWeight_antidiag]
      by_cases hmem : k ∈ nielsenAntidiagFinset n m
      · have hmem' : k ∈ nielsenAntidiagSet n m := mem_nielsenAntidiagFinset_iff.mp hmem
        simp [hmem, hmem']
      · have hmem' : k ∉ nielsenAntidiagSet n m := fun h ↦
          hmem (mem_nielsenAntidiagFinset_iff.mpr h)
        simp [hmem, hmem']
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  have hhat := sum_antidiagHat_le hn_gt hα
  have hset := sum_nielsenAntidiag_hat_ge hn_gt hm_ge hm_le hm_mod hα.le
  have hdiv : ((n : ℝ) - 1) / α = ((n : ℝ) - 1) * (1 / α) := by ring
  linarith

/-! ### 5. Total `lineWeightSum` Upper Bound -/

/-- Upper bound on `lineWeightSum (nielsenWeight n m α)` via `nielsenWeightFn (m / n) α`. -/
theorem lineWeightSum_nielsenWeight_le {n m : ℕ} {α : ℝ}
    (hn_gt : 1 < n) (hm_ge : 2 ≤ m) (hm_le : m ≤ n) (hm_mod : m % 6 = 1)
    (hα : 1 < α) (ht_lt : (m : ℝ) / n < 1 / α) :
    lineWeightSum (nielsenWeight n m α) ≤
      nielsenWeightFn ((m : ℝ) / n) α * ((n : ℝ) - 1) + (5 + 17 * α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hrow := sum_rowWeight_le hn_gt hm_le hα0.le
  have hcol := sum_colWeight_le hn_gt hm_le hα0.le
  have hdiag := sum_diagWeight_le hn_gt (by omega : 1 ≤ m) hm_le hα0 ht_lt
  have hanti := sum_antidiagWeight_le hn_gt hm_ge hm_le hm_mod hα0
  rw [lineWeightSum_eq_finset_Icc, nielsenWeightFn_eq_expanded ((m : ℝ) / n) α hα0.ne']
  linarith

end Papers.arxiv_2606_24400

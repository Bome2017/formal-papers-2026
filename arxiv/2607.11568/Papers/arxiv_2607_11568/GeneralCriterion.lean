module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, Błażej Żmija, "Submultiplicative Polynomials in Combinatorics", arXiv:2607.11568,
   https://arxiv.org/abs/2607.11568. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11568.DarcaisPolynomials

/-!
# General Submultiplicativity Criterion for D'Arcais Polynomials

This module formalizes Section 3 and Theorem 1.1 of Krystian Gajdzica, Bernhard Heim,
Markus Neuhauser, and Błażej Żmija, *Submultiplicative Polynomials in Combinatorics*
(`arXiv:2607.11568`), establishing the quotient-ratio criterion for submultiplicativity of
generalized D'Arcais polynomials and its specialization to sequences bounded between consecutive
powers `n ^ ℓ` and `n ^ (ℓ + 1)`.

## Main declarations

* `Combinatorics.maxQuotientRatio`, `Combinatorics.maxQuotientRatio_def`,
  `Combinatorics.maxQuotientRatio_zero`, `Combinatorics.maxQuotientRatio_le_iff`,
  `Combinatorics.le_maxQuotientRatio`, `Combinatorics.maxQuotientRatio_one`,
  `Combinatorics.maxQuotientRatio_congr`: maximal quotient ratio `max_{1 ≤ k ≤ n} g(n + k) / g(k)`,
  guarded by `0` at `n = 0`.
* `Combinatorics.SatisfiesMaxQuotientBound`, `Combinatorics.satisfiesMaxQuotientBound_def`,
  `Combinatorics.satisfiesMaxQuotientBound_iff`,
  `Combinatorics.satisfiesMaxQuotientBound_one_of_eq`,
  `Combinatorics.pos_of_satisfiesMaxQuotientBound_one`: condition `(*_n)` comparing
  `maxQuotientRatio g n` with `P_n^g(x₀)`.
* `Combinatorics.darcaisPoly_submultiplicative_at`,
  `Combinatorics.darcaisPoly_submultiplicative_of_ge`: general submultiplicativity criterion at
  `x₀` and for all `x ≥ x₀` whenever `g 1 = 1`, `g > 0`, and `(*_m)` holds for all `m ≥ 1`.
* `Combinatorics.maxQuotientRatio_le_of_pow_bounds`: upper bound on `maxQuotientRatio g n` for
  sequences satisfying `m ^ ℓ ≤ g m ≤ m ^ (ℓ + 1)`.
* `Combinatorics.mainSubmultiplicativeCutoff`, `Combinatorics.mainSubmultiplicativeCutoff_def`,
  `Combinatorics.mainSubmultiplicativeCutoff_zero`,
  `Combinatorics.mainSubmultiplicativeCutoff_one`, `Combinatorics.mainSubmultiplicativeCutoff_two`,
  `Combinatorics.mainSubmultiplicativeCutoff_three`,
  `Combinatorics.mainSubmultiplicativeCutoff_of_four_le`,
  `Combinatorics.add_one_pow_le_eval_darcaisPoly`,
  `Combinatorics.darcaisPoly_submultiplicative_of_pow_bounds`,
  `Combinatorics.darcaisPoly_submultiplicative_of_pow_bounds_ge_four`: explicit cutoff `n_ℓ`,
  polynomial lower bounds above the cutoff, and the main submultiplicativity theorem for
  power-bounded sequences.

## Source correspondence

`GHNZ_09072026.tex`:

* Section 1, Eq. `\eqref{eq:star-n}` (lines 185–190): `Combinatorics.maxQuotientRatio`,
  `Combinatorics.SatisfiesMaxQuotientBound`.
* Section 1, Theorem 1.1 (`\label{thm:main}`, lines 193–204) and Section 3 (lines 512–569):
  `Combinatorics.mainSubmultiplicativeCutoff`, `Combinatorics.add_one_pow_le_eval_darcaisPoly`,
  `Combinatorics.darcaisPoly_submultiplicative_of_pow_bounds`,
  `Combinatorics.darcaisPoly_submultiplicative_of_pow_bounds_ge_four`.
* Section 3, Lemma 3.2 (`\label{Lemma: g(n) (1)}`, lines 360–393):
  `Combinatorics.darcaisPoly_submultiplicative_at`.
* Section 3, Theorem 3.1 (`\label{Theorem: General B-O (2)}`, lines 344–354) and
  Lemma 3.3 (`\label{Lemma: g(n) 2}`, lines 398–427):
  `Combinatorics.darcaisPoly_submultiplicative_of_ge`.
* Section 3, Lemma 3.4 (`\label{lm:max}`, lines 469–510):
  `Combinatorics.maxQuotientRatio_le_of_pow_bounds`.

-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace Papers.«arxiv_2607_11568»

/-! ### Maximal Quotient Ratio and Condition `(*_n)` -/

section MaxQuotientRatio

/-- Maximum quotient ratio `max_{1 ≤ k ≤ n} g (n + k) / g k` for `1 ≤ n`, guarded by `0` at
`n = 0`. -/
noncomputable def maxQuotientRatio (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun k ↦ g (n + k) / g k)
  else 0

/-- Definitional expansion of `maxQuotientRatio`. -/
theorem maxQuotientRatio_def (g : ℕ → ℝ) (n : ℕ) :
    maxQuotientRatio g n =
      if hn : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun k ↦ g (n + k) / g k)
      else 0 :=
  rfl

/-- Value of `maxQuotientRatio` at `n = 0`. -/
@[simp]
theorem maxQuotientRatio_zero (g : ℕ → ℝ) : maxQuotientRatio g 0 = 0 := by
  rw [maxQuotientRatio, dite_eq_right (by omega)]

/-- Characterization of upper bounds on `maxQuotientRatio g n` for `1 ≤ n`. -/
theorem maxQuotientRatio_le_iff {g : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {r : ℝ} :
    maxQuotientRatio g n ≤ r ↔ ∀ k ∈ Finset.Icc 1 n, g (n + k) / g k ≤ r := by
  rw [maxQuotientRatio, dite_eq_left hn, Finset.sup'_le_iff]

/-- Each quotient `g (n + k) / g k` with `1 ≤ k ≤ n` is bounded above by `maxQuotientRatio g n`. -/
theorem le_maxQuotientRatio {g : ℕ → ℝ} {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    g (n + k) / g k ≤ maxQuotientRatio g n := by
  have hn : 1 ≤ n := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
  rw [maxQuotientRatio, dite_eq_left hn]
  exact Finset.le_sup' (fun j ↦ g (n + j) / g j) hk

/-- At `n = 1` with `g 1 = 1`, `maxQuotientRatio g 1 = g 2`. -/
@[simp]
theorem maxQuotientRatio_one {g : ℕ → ℝ} (hg1 : g 1 = 1) : maxQuotientRatio g 1 = g 2 := by
  rw [maxQuotientRatio, dite_eq_left le_rfl]
  simp [Finset.Icc_self, hg1]

/-- `maxQuotientRatio g n` depends only on the values of `g` on `Finset.Icc 1 (2 * n)`. -/
theorem maxQuotientRatio_congr {g₁ g₂ : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 (2 * n), g₁ k = g₂ k) :
    maxQuotientRatio g₁ n = maxQuotientRatio g₂ n := by
  by_cases hn : 1 ≤ n
  · have hle : ∀ f₁ f₂ : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 (2 * n), f₁ k = f₂ k) →
        maxQuotientRatio f₁ n ≤ maxQuotientRatio f₂ n := fun f₁ f₂ hf ↦ by
      rw [maxQuotientRatio_le_iff hn]
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      rw [hf (n + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hf k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)]
      exact le_maxQuotientRatio hk
    exact le_antisymm (hle g₁ g₂ h) (hle g₂ g₁ fun k hk ↦ (h k hk).symm)
  · rw [maxQuotientRatio, maxQuotientRatio, dite_eq_right hn, dite_eq_right hn]

/-- Maximal quotient bound condition `maxQuotientRatio g n ≤ (darcaisPoly g n).eval x₀`. -/
def SatisfiesMaxQuotientBound (g : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) : Prop :=
  maxQuotientRatio g n ≤ (darcaisPoly g n).eval x₀

/-- Definitional expansion of `SatisfiesMaxQuotientBound`. -/
theorem satisfiesMaxQuotientBound_def (g : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    SatisfiesMaxQuotientBound g x₀ n = (maxQuotientRatio g n ≤ (darcaisPoly g n).eval x₀) :=
  rfl

/-- Logical unfolding of `SatisfiesMaxQuotientBound`. -/
@[simp, grind =]
theorem satisfiesMaxQuotientBound_iff (g : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    SatisfiesMaxQuotientBound g x₀ n ↔ maxQuotientRatio g n ≤ (darcaisPoly g n).eval x₀ :=
  Iff.rfl

/-- At `n = 1` and `x₀ = g 2`, `SatisfiesMaxQuotientBound g (g 2) 1` holds whenever `g 1 = 1`. -/
theorem satisfiesMaxQuotientBound_one_of_eq {g : ℕ → ℝ} (hg1 : g 1 = 1) :
    SatisfiesMaxQuotientBound g (g 2) 1 := by
  rw [satisfiesMaxQuotientBound_iff, maxQuotientRatio_one hg1, darcaisPoly_one, eval_mul, eval_C,
    eval_X, hg1, one_mul]

/-- If `g 1 = 1`, `0 < g 2`, and `SatisfiesMaxQuotientBound g x₀ 1` holds, then `0 < x₀`. -/
theorem pos_of_satisfiesMaxQuotientBound_one {g : ℕ → ℝ} {x₀ : ℝ} (hg1 : g 1 = 1)
    (hg2 : 0 < g 2) (h1 : SatisfiesMaxQuotientBound g x₀ 1) : 0 < x₀ := by
  rw [satisfiesMaxQuotientBound_iff, maxQuotientRatio_one hg1, darcaisPoly_one, eval_mul, eval_C,
    eval_X, hg1, one_mul] at h1
  exact lt_of_lt_of_le hg2 h1

end MaxQuotientRatio

/-! ### General Submultiplicativity Criterion -/

section GeneralCriterion

private lemma sum_Icc_add_left (f : ℕ → ℝ) (a b : ℕ) :
    ∑ j ∈ Finset.Icc 1 (a + b), f j =
      (∑ j ∈ Finset.Icc 1 a, f j) + ∑ j ∈ Finset.Icc 1 b, f (a + j) := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (a + b)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have hja := (Finset.mem_Icc.mp hj1).2
      have haj := (Finset.mem_Icc.mp hj2).1
      omega
  have hunion : Finset.Icc 1 (a + b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j - a) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_Icc.mp hj₁).1
    have h2 := (Finset.mem_Icc.mp hj₂).1
    omega
  · intro j hj
    obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj
    exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [show a + (j - a) = j by omega]

private lemma natCast_mul_eval_darcaisPoly (g : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (m : ℝ) * (darcaisPoly g m).eval x =
      x * ∑ j ∈ Finset.Icc 1 m, g j * (darcaisPoly g (m - j)).eval x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum]
  have hmul : ((r + 1 : ℕ) : ℝ) * algebraMap ℚ ℝ (((r + 1 : ℕ) : ℚ)⁻¹) = 1 := by
    rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
  have hsum : ∑ k ∈ Finset.Icc 1 (r + 1), (C (g k) * darcaisPoly g (r + 1 - k)).eval x =
      ∑ k ∈ Finset.Icc 1 (r + 1), g k * (darcaisPoly g (r + 1 - k)).eval x :=
    Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C]
  rw [hsum]
  calc ((r + 1 : ℕ) : ℝ) *
        (algebraMap ℚ ℝ ((r + 1 : ℚ)⁻¹) * x *
          ∑ k ∈ Finset.Icc 1 (r + 1), g k * (darcaisPoly g (r + 1 - k)).eval x)
      = (((r + 1 : ℕ) : ℝ) * algebraMap ℚ ℝ (((r + 1 : ℕ) : ℚ)⁻¹)) *
          (x * ∑ k ∈ Finset.Icc 1 (r + 1), g k * (darcaisPoly g (r + 1 - k)).eval x) := by
          push_cast; ring
    _ = x * ∑ k ∈ Finset.Icc 1 (r + 1), g k * (darcaisPoly g (r + 1 - k)).eval x := by
          rw [hmul, one_mul]

/-- Submultiplicativity of `P_n^g(x₀)` when `g 1 = 1`, `g > 0`, and
`SatisfiesMaxQuotientBound g x₀ m` holds for all `1 ≤ m`. -/
theorem darcaisPoly_submultiplicative_at {g : ℕ → ℝ} {x₀ : ℝ} (hg1 : g 1 = 1)
    (hgpos : ∀ k : ℕ, 1 ≤ k → 0 < g k)
    (hstar : ∀ m : ℕ, 1 ≤ m → SatisfiesMaxQuotientBound g x₀ m) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g n).eval x₀) := by
  have hx₀ : 0 < x₀ :=
    pos_of_satisfiesMaxQuotientBound_one hg1 (hgpos 2 (by norm_num)) (hstar 1 le_rfl)
  have hg_nonneg : ∀ n : ℕ, ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k := fun _ k hk ↦
    (hgpos k (Finset.mem_Icc.mp hk).1).le
  have hmain : ∀ n a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b →
      (darcaisPoly g (a + b)).eval x₀ ≤
        (darcaisPoly g a).eval x₀ * (darcaisPoly g b).eval x₀ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hab ha hb
      wlog hba : b ≤ a generalizing a b
      · have hab' : b + a = n := by omega
        simpa [add_comm, mul_comm] using this b a hab' hb ha (by omega)
      have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine le_of_mul_le_mul_left ?_ hab_pos
      rw [natCast_mul_eval_darcaisPoly g (by omega : 1 ≤ a + b) x₀, sum_Icc_add_left]
      have hfirst : ∑ j ∈ Finset.Icc 1 a, g j * (darcaisPoly g (a + b - j)).eval x₀ ≤
          (∑ j ∈ Finset.Icc 1 a, g j * (darcaisPoly g (a - j)).eval x₀) *
            (darcaisPoly g b).eval x₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
        have hgj : 0 ≤ g j := (hgpos j hj1).le
        rcases eq_or_lt_of_le hja with rfl | hjlt
        · simp [darcaisPoly_zero]
        · have hsub := ih (a - j + b) (by omega) (a - j) b rfl (by omega) hb
          rw [show a + b - j = a - j + b by omega]
          calc g j * (darcaisPoly g (a - j + b)).eval x₀
              ≤ g j * ((darcaisPoly g (a - j)).eval x₀ * (darcaisPoly g b).eval x₀) :=
                  mul_le_mul_of_nonneg_left hsub hgj
            _ = g j * (darcaisPoly g (a - j)).eval x₀ * (darcaisPoly g b).eval x₀ := by ring
      have hsecond : ∑ j ∈ Finset.Icc 1 b, g (a + j) * (darcaisPoly g (a + b - (a + j))).eval x₀ ≤
          (∑ j ∈ Finset.Icc 1 b, g j * (darcaisPoly g (b - j)).eval x₀) *
            (darcaisPoly g a).eval x₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj
        have hja : j ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨hj1, hjb.trans hba⟩
        have hquo : g (a + j) / g j ≤ (darcaisPoly g a).eval x₀ :=
          (le_maxQuotientRatio hja).trans ((satisfiesMaxQuotientBound_iff g x₀ a).mp (hstar a ha))
        have hg_le : g (a + j) ≤ g j * (darcaisPoly g a).eval x₀ := by
          have h := (div_le_iff₀ (hgpos j hj1)).mp hquo
          linarith
        have hp_nonneg : 0 ≤ (darcaisPoly g (b - j)).eval x₀ :=
          eval_darcaisPoly_nonneg (hg_nonneg (b - j)) hx₀.le
        rw [show a + b - (a + j) = b - j by omega]
        calc g (a + j) * (darcaisPoly g (b - j)).eval x₀
            ≤ (g j * (darcaisPoly g a).eval x₀) * (darcaisPoly g (b - j)).eval x₀ :=
                mul_le_mul_of_nonneg_right hg_le hp_nonneg
          _ = g j * (darcaisPoly g (b - j)).eval x₀ * (darcaisPoly g a).eval x₀ := by ring
      have ha_rec := natCast_mul_eval_darcaisPoly g ha x₀
      have hb_rec := natCast_mul_eval_darcaisPoly g hb x₀
      calc x₀ *
            ((∑ j ∈ Finset.Icc 1 a, g j * (darcaisPoly g (a + b - j)).eval x₀) +
              ∑ j ∈ Finset.Icc 1 b, g (a + j) * (darcaisPoly g (a + b - (a + j))).eval x₀)
          ≤ x₀ *
              (((∑ j ∈ Finset.Icc 1 a, g j * (darcaisPoly g (a - j)).eval x₀) *
                  (darcaisPoly g b).eval x₀) +
                ((∑ j ∈ Finset.Icc 1 b, g j * (darcaisPoly g (b - j)).eval x₀) *
                  (darcaisPoly g a).eval x₀)) :=
              mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hx₀.le
        _ = (x₀ * ∑ j ∈ Finset.Icc 1 a, g j * (darcaisPoly g (a - j)).eval x₀) *
                (darcaisPoly g b).eval x₀ +
              (x₀ * ∑ j ∈ Finset.Icc 1 b, g j * (darcaisPoly g (b - j)).eval x₀) *
                (darcaisPoly g a).eval x₀ := by ring
        _ = (a : ℝ) * (darcaisPoly g a).eval x₀ * (darcaisPoly g b).eval x₀ +
              (b : ℝ) * (darcaisPoly g b).eval x₀ * (darcaisPoly g a).eval x₀ := by
              rw [← ha_rec, ← hb_rec]
        _ = ((a + b : ℕ) : ℝ) * ((darcaisPoly g a).eval x₀ * (darcaisPoly g b).eval x₀) := by
              push_cast; ring
  rw [isSubmultiplicativeSeq_iff]
  exact fun a b ha hb ↦ hmain (a + b) a b rfl ha hb

/-- Submultiplicativity of `P_n^g(x)` for all `x₀ ≤ x` when `g 1 = 1`, `g > 0`, and
`SatisfiesMaxQuotientBound g x₀ m` holds for all `1 ≤ m`. -/
theorem darcaisPoly_submultiplicative_of_ge {g : ℕ → ℝ} {x₀ x : ℝ} (hg1 : g 1 = 1)
    (hgpos : ∀ k : ℕ, 1 ≤ k → 0 < g k)
    (hstar : ∀ m : ℕ, 1 ≤ m → SatisfiesMaxQuotientBound g x₀ m) (hx : x₀ ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g n).eval x) := by
  have hx₀ : 0 < x₀ :=
    pos_of_satisfiesMaxQuotientBound_one hg1 (hgpos 2 (by norm_num)) (hstar 1 le_rfl)
  have hg_nonneg : ∀ n : ℕ, ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k := fun _ k hk ↦
    (hgpos k (Finset.mem_Icc.mp hk).1).le
  have h_at := darcaisPoly_submultiplicative_at hg1 hgpos hstar
  have hmain : ∀ n a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b → ∀ y : ℝ, x₀ ≤ y →
      (darcaisPoly g (a + b)).eval y ≤
        (darcaisPoly g a).eval y * (darcaisPoly g b).eval y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hab ha hb
      wlog hba : b ≤ a generalizing a b
      · intro y hy
        have hab' : b + a = n := by omega
        simpa [add_comm, mul_comm] using this b a hab' hb ha (by omega) y hy
      intro y hy
      let f : ℝ → ℝ := fun t ↦
        (darcaisPoly g a).eval t * (darcaisPoly g b).eval t - (darcaisPoly g (a + b)).eval t
      have hderiv : ∀ t : ℝ, HasDerivAt f
          ((∑ j ∈ Finset.Icc 1 a, (j : ℝ)⁻¹ * g j * (darcaisPoly g (a - j)).eval t) *
              (darcaisPoly g b).eval t +
            (darcaisPoly g a).eval t *
              (∑ j ∈ Finset.Icc 1 b, (j : ℝ)⁻¹ * g j * (darcaisPoly g (b - j)).eval t) -
            ∑ j ∈ Finset.Icc 1 (a + b),
              (j : ℝ)⁻¹ * g j * (darcaisPoly g (a + b - j)).eval t) t := fun t ↦
        ((hasDerivAt_eval_darcaisPoly g a t).mul (hasDerivAt_eval_darcaisPoly g b t)).sub
          (hasDerivAt_eval_darcaisPoly g (a + b) t)
      have hdiff : Differentiable ℝ f := fun t ↦ (hderiv t).differentiableAt
      have hmono : MonotoneOn f (Set.Ici x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici x₀) hdiff.continuous.continuousOn
          hdiff.differentiableOn ?_
        intro t ht
        rw [interior_Ici] at ht
        have hxt : x₀ ≤ t := ht.le
        have htpos : 0 < t := lt_of_lt_of_le hx₀ hxt
        rw [(hderiv t).deriv, sum_Icc_add_left
          (fun j ↦ (j : ℝ)⁻¹ * g j * (darcaisPoly g (a + b - j)).eval t) a b]
        have hfirst : ∑ j ∈ Finset.Icc 1 a,
              (j : ℝ)⁻¹ * g j * (darcaisPoly g (a + b - j)).eval t ≤
            (∑ j ∈ Finset.Icc 1 a, (j : ℝ)⁻¹ * g j * (darcaisPoly g (a - j)).eval t) *
              (darcaisPoly g b).eval t := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
          have hfac : 0 ≤ (j : ℝ)⁻¹ * g j :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) (hgpos j hj1).le
          rcases eq_or_lt_of_le hja with rfl | hjlt
          · simp [darcaisPoly_zero]
          · have hsub := ih (a - j + b) (by omega) (a - j) b rfl (by omega) hb t hxt
            rw [show a + b - j = a - j + b by omega]
            calc (j : ℝ)⁻¹ * g j * (darcaisPoly g (a - j + b)).eval t
                ≤ (j : ℝ)⁻¹ * g j *
                    ((darcaisPoly g (a - j)).eval t * (darcaisPoly g b).eval t) :=
                    mul_le_mul_of_nonneg_left hsub hfac
              _ = (j : ℝ)⁻¹ * g j * (darcaisPoly g (a - j)).eval t *
                    (darcaisPoly g b).eval t := by ring
        have hsecond : ∑ j ∈ Finset.Icc 1 b,
              ((a + j : ℕ) : ℝ)⁻¹ * g (a + j) *
                (darcaisPoly g (a + b - (a + j))).eval t ≤
            (darcaisPoly g a).eval t *
              ∑ j ∈ Finset.Icc 1 b, (j : ℝ)⁻¹ * g j * (darcaisPoly g (b - j)).eval t := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj
          have hja : j ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨hj1, hjb.trans hba⟩
          have hmono_a : (darcaisPoly g a).eval x₀ ≤ (darcaisPoly g a).eval t :=
            eval_darcaisPoly_monoOn (hg_nonneg a) hx₀.le htpos.le hxt
          have hquo : g (a + j) / g j ≤ (darcaisPoly g a).eval t :=
            ((le_maxQuotientRatio hja).trans
              ((satisfiesMaxQuotientBound_iff g x₀ a).mp (hstar a ha))).trans hmono_a
          have hg_le : g (a + j) ≤ g j * (darcaisPoly g a).eval t := by
            have h := (div_le_iff₀ (hgpos j hj1)).mp hquo
            linarith
          have hinv_le : ((a + j : ℕ) : ℝ)⁻¹ ≤ (j : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hj1)]
            exact Nat.cast_le.mpr (by omega)
          have hcoeff : ((a + j : ℕ) : ℝ)⁻¹ * g (a + j) ≤
              (j : ℝ)⁻¹ * (g j * (darcaisPoly g a).eval t) :=
            mul_le_mul hinv_le hg_le (hgpos (a + j) (by omega)).le
              (inv_nonneg.mpr (Nat.cast_nonneg j))
          have hp_nonneg : 0 ≤ (darcaisPoly g (b - j)).eval t :=
            eval_darcaisPoly_nonneg (hg_nonneg (b - j)) htpos.le
          rw [show a + b - (a + j) = b - j by omega]
          calc ((a + j : ℕ) : ℝ)⁻¹ * g (a + j) * (darcaisPoly g (b - j)).eval t
              ≤ ((j : ℝ)⁻¹ * (g j * (darcaisPoly g a).eval t)) *
                  (darcaisPoly g (b - j)).eval t :=
                  mul_le_mul_of_nonneg_right hcoeff hp_nonneg
            _ = (darcaisPoly g a).eval t *
                  ((j : ℝ)⁻¹ * g j * (darcaisPoly g (b - j)).eval t) := by ring
        linarith
      have hfx₀ : 0 ≤ f x₀ := sub_nonneg.mpr (h_at a b ha hb)
      have hle : f x₀ ≤ f y := hmono le_rfl hy hy
      exact sub_nonneg.mp (hfx₀.trans hle)
  rw [isSubmultiplicativeSeq_iff]
  exact fun a b ha hb ↦ hmain (a + b) a b rfl ha hb x hx

end GeneralCriterion

/-! ### Maximal Quotient Ratio Estimate for Power-Bounded Sequences -/

section MaxQuotientPowBounds

/-- Upper bound on `maxQuotientRatio g n` for sequences satisfying `m ^ ℓ ≤ g m ≤ m ^ (ℓ + 1)`
for all `1 ≤ m`. -/
theorem maxQuotientRatio_le_of_pow_bounds {g : ℕ → ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    (hg : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ ℓ ≤ g m ∧ g m ≤ (m : ℝ) ^ (ℓ + 1)) :
    maxQuotientRatio g n ≤ if ℓ = 0 then 2 * (n : ℝ) else ((n : ℝ) + 1) ^ (ℓ + 1) := by
  rw [maxQuotientRatio_le_iff hn]
  intro k hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ ℓ := pow_pos hk_pos ℓ
  have hnum : g (n + k) ≤ ((n : ℝ) + k) ^ (ℓ + 1) := by
    simpa [Nat.cast_add] using (hg (n + k) (by omega)).2
  have hden : (k : ℝ) ^ ℓ ≤ g k := (hg k hk1).1
  have hdiv : g (n + k) / g k ≤ ((n : ℝ) + k) ^ (ℓ + 1) / (k : ℝ) ^ ℓ :=
    div_le_div₀ (by positivity) hnum hk_pow_pos hden
  refine hdiv.trans ?_
  cases ℓ with
  | zero =>
    rw [ite_eq_left rfl, pow_one, pow_zero, div_one]
    have hkr : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    linarith
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    have hsq_num : ((n : ℝ) + k) ^ 2 ≤ (k : ℝ) * ((n : ℝ) + 1) ^ 2 := by
      have hk1' : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      have hnk : (0 : ℝ) ≤ (n : ℝ) ^ 2 - k := by
        have hk_le_n2 : k ≤ n * n := hkn.trans (Nat.le_mul_self n)
        have : (k : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hk_le_n2)
        linarith
      have hid : (k : ℝ) * ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + k) ^ 2 =
          ((k : ℝ) - 1) * ((n : ℝ) ^ 2 - k) := by ring
      linarith [mul_nonneg hk1' hnk]
    have hsq : ((n : ℝ) + k) ^ 2 / k ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ hk_pos]
      linarith [hsq_num]
    have hlin : ((n : ℝ) + k) / k ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hk_pos]
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (((n : ℝ) + k) / k) ^ m ≤ ((n : ℝ) + 1) ^ m :=
      pow_le_pow_left₀ (by positivity) hlin m
    have hmul : (((n : ℝ) + k) ^ 2 / k) * (((n : ℝ) + k) / k) ^ m ≤
        ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ m :=
      mul_le_mul hsq hpow (by positivity) (by positivity)
    have hidL : ((n : ℝ) + k) ^ (m + 2) / (k : ℝ) ^ (m + 1) =
        (((n : ℝ) + k) ^ 2 / k) * (((n : ℝ) + k) / k) ^ m := by
      rw [div_pow, pow_add, pow_add, pow_one]
      field_simp [hk_pos.ne']
    have hidR : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ m = ((n : ℝ) + 1) ^ (m + 2) := by
      rw [← pow_add, add_comm 2 m]
    linarith [hidL, hidR, hmul]

end MaxQuotientPowBounds

/-! ### Main Theorem for Power-Bounded Sequences -/

section MainTheorem

/-- Cutoff `n_ℓ` in the submultiplicativity criterion for `n ^ ℓ ≤ g n ≤ n ^ (ℓ + 1)`:
`1 ↦ 8`, `2 ↦ 3`, `3 ↦ 2`, and `ℓ ↦ 1` for `4 ≤ ℓ` (or `ℓ = 0`). -/
def mainSubmultiplicativeCutoff (ℓ : ℕ) : ℕ :=
  match ℓ with
  | 1 => 8
  | 2 => 3
  | 3 => 2
  | _ => 1

/-- Definitional expansion of `mainSubmultiplicativeCutoff`. -/
theorem mainSubmultiplicativeCutoff_def (ℓ : ℕ) :
    mainSubmultiplicativeCutoff ℓ =
      match ℓ with
      | 1 => 8
      | 2 => 3
      | 3 => 2
      | _ => 1 :=
  rfl

/-- Cutoff value at `ℓ = 0`. -/
@[simp]
theorem mainSubmultiplicativeCutoff_zero : mainSubmultiplicativeCutoff 0 = 1 :=
  rfl

/-- Cutoff value at `ℓ = 1`. -/
@[simp]
theorem mainSubmultiplicativeCutoff_one : mainSubmultiplicativeCutoff 1 = 8 :=
  rfl

/-- Cutoff value at `ℓ = 2`. -/
@[simp]
theorem mainSubmultiplicativeCutoff_two : mainSubmultiplicativeCutoff 2 = 3 :=
  rfl

/-- Cutoff value at `ℓ = 3`. -/
@[simp]
theorem mainSubmultiplicativeCutoff_three : mainSubmultiplicativeCutoff 3 = 2 :=
  rfl

/-- Cutoff value for `4 ≤ ℓ`. -/
@[simp]
theorem mainSubmultiplicativeCutoff_of_four_le {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    mainSubmultiplicativeCutoff ℓ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rfl

private lemma eval_darcaisPoly_psiSeq_pow_two_le {g : ℕ → ℝ} {ℓ n : ℕ}
    (hg_lo : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ ℓ ≤ g m) :
    (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) ≤ (darcaisPoly g n).eval (g 2) := by
  have hcomp : (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) ≤
      (darcaisPoly g n).eval ((2 : ℝ) ^ ℓ) := by
    refine eval_darcaisPoly_le_of_le (fun k hk ↦ ?_) (by positivity)
    rw [psiSeq_apply]
    exact ⟨by positivity, hg_lo k (Finset.mem_Icc.mp hk).1⟩
  have hg2 : (2 : ℝ) ^ ℓ ≤ g 2 := by simpa using hg_lo 2 (by norm_num)
  have hg_nonneg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k := fun k hk ↦
    (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ℓ).trans (hg_lo k (Finset.mem_Icc.mp hk).1)
  exact hcomp.trans (eval_darcaisPoly_monoOn hg_nonneg (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ).trans hg2)) hg2)

private def twoPowCoeff : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => (twoPowCoeff (n + 1) + twoPowCoeff n) / (n + 2 : ℚ)

private lemma twoPowCoeff_mul_le_eval_darcaisPoly (ℓ n : ℕ) :
    (twoPowCoeff n : ℝ) * ((2 : ℝ) ^ ℓ) ^ n ≤
      (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [twoPowCoeff]
    · simp [twoPowCoeff]
    · have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum]
      have hterm_nonneg : ∀ k ∈ Finset.Icc 1 (m + 2),
          0 ≤ (C (psiSeq ℓ k : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 2 - k)).eval
            ((2 : ℝ) ^ ℓ) := fun k _ ↦ by
        rw [eval_mul, eval_C, psiSeq_apply]
        exact mul_nonneg (by positivity) (eval_darcaisPoly_nonneg
          (fun j _ ↦ by rw [psiSeq_apply]; positivity) (by positivity))
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (m + 2) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_two :
          (C (psiSeq ℓ 1 : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 1)).eval ((2 : ℝ) ^ ℓ) +
            (C (psiSeq ℓ 2 : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) m).eval ((2 : ℝ) ^ ℓ) ≤
          ∑ k ∈ Finset.Icc 1 (m + 2),
            (C (psiSeq ℓ k : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 2 - k)).eval
              ((2 : ℝ) ^ ℓ) := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hterm_nonneg k hk
        rw [Finset.sum_pair (by decide)] at hle
        simpa [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega] using hle
      have hsum_lo : ((twoPowCoeff (m + 1) : ℝ) + (twoPowCoeff m : ℝ)) * ((2 : ℝ) ^ ℓ) ^ (m + 1) ≤
          ∑ k ∈ Finset.Icc 1 (m + 2),
            (C (psiSeq ℓ k : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 2 - k)).eval
              ((2 : ℝ) ^ ℓ) := by
        have h1 : (twoPowCoeff (m + 1) : ℝ) * ((2 : ℝ) ^ ℓ) ^ (m + 1) ≤
            (C (psiSeq ℓ 1 : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 1)).eval ((2 : ℝ) ^ ℓ) := by
          simpa using hm1
        have h2 : (twoPowCoeff m : ℝ) * ((2 : ℝ) ^ ℓ) ^ (m + 1) ≤
            (C (psiSeq ℓ 2 : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) m).eval ((2 : ℝ) ^ ℓ) := by
          rw [eval_mul, eval_C, psiSeq_apply, pow_succ']
          push_cast
          linarith [mul_le_mul_of_nonneg_left hm0 (by positivity : 0 ≤ (2 : ℝ) ^ ℓ)]
        calc ((twoPowCoeff (m + 1) : ℝ) + (twoPowCoeff m : ℝ)) * ((2 : ℝ) ^ ℓ) ^ (m + 1)
            = (twoPowCoeff (m + 1) : ℝ) * ((2 : ℝ) ^ ℓ) ^ (m + 1) +
                (twoPowCoeff m : ℝ) * ((2 : ℝ) ^ ℓ) ^ (m + 1) := by ring
          _ ≤ _ := (add_le_add h1 h2).trans hsum_two
      have hfac_nonneg : 0 ≤ algebraMap ℚ ℝ (((m + 1 : ℕ) : ℚ) + 1)⁻¹ * (2 : ℝ) ^ ℓ := by
        rw [eq_ratCast]
        positivity
      have hcoeff_cast : (twoPowCoeff (m + 2) : ℝ) =
          ((twoPowCoeff (m + 1) : ℝ) + (twoPowCoeff m : ℝ)) / ((m : ℝ) + 2) := by
        rw [twoPowCoeff]
        push_cast
        rfl
      calc (twoPowCoeff (m + 2) : ℝ) * ((2 : ℝ) ^ ℓ) ^ (m + 2)
          = ((twoPowCoeff (m + 1) : ℝ) + (twoPowCoeff m : ℝ)) / ((m : ℝ) + 2) *
              ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ (m + 1)) := by rw [hcoeff_cast, pow_succ']
        _ = (algebraMap ℚ ℝ (((m + 1 : ℕ) : ℚ) + 1)⁻¹ * (2 : ℝ) ^ ℓ) *
              (((twoPowCoeff (m + 1) : ℝ) + (twoPowCoeff m : ℝ)) * ((2 : ℝ) ^ ℓ) ^ (m + 1)) := by
              rw [eq_ratCast]
              push_cast
              ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_lo hfac_nonneg

private lemma pow_base_add_le_coeff_mul_two_pow {n k : ℕ} {c : ℝ}
    (hc : (n + 1 : ℝ) ^ (k + 1) ≤ c * ((2 : ℝ) ^ k) ^ n)
    (hn2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n) {ℓ : ℕ} (hℓ : k ≤ ℓ) :
    ((n : ℝ) + 1) ^ (ℓ + 1) ≤ c * ((2 : ℝ) ^ ℓ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hpow : ((n : ℝ) + 1) ^ m ≤ ((2 : ℝ) ^ n) ^ m :=
    pow_le_pow_left₀ (by positivity) hn2 m
  have hc_nonneg : 0 ≤ c * ((2 : ℝ) ^ k) ^ n := le_trans (by positivity) hc
  calc ((n : ℝ) + 1) ^ (m + k + 1)
      = ((n : ℝ) + 1) ^ (k + 1) * ((n : ℝ) + 1) ^ m := by rw [pow_add]; ring
    _ ≤ (c * ((2 : ℝ) ^ k) ^ n) * ((2 : ℝ) ^ n) ^ m :=
        mul_le_mul hc hpow (by positivity) hc_nonneg
    _ = c * ((2 : ℝ) ^ (m + k)) ^ n := by
        rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]
        ring

private lemma add_one_pow_le_eval_psiSeq_four {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((4 : ℝ) + 1) ^ (ℓ + 1) ≤ (darcaisPoly (psiSeq ℓ : ℕ → ℝ) 4).eval ((2 : ℝ) ^ ℓ) := by
  have hp2 : (darcaisPoly (psiSeq ℓ : ℕ → ℝ) 2).eval ((2 : ℝ) ^ ℓ) = (4 : ℝ) ^ ℓ := by
    rw [darcaisPoly_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eq_ratCast, psiSeq_apply,
      Nat.cast_one, one_pow]
    push_cast
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ + (1 / 2 : ℝ) * 1 * ((2 : ℝ) ^ ℓ) ^ 2
        = ((2 : ℝ) ^ 2) ^ ℓ := by rw [← pow_mul, ← pow_mul, mul_comm ℓ 2]; ring
      _ = (4 : ℝ) ^ ℓ := by norm_num
  have hp3 : (darcaisPoly (psiSeq ℓ : ℕ → ℝ) 3).eval ((2 : ℝ) ^ ℓ) =
      (2 * (8 : ℝ) ^ ℓ + (6 : ℝ) ^ ℓ) / 3 := by
    rw [darcaisPoly_three]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eq_ratCast, psiSeq_apply,
      Nat.cast_one, one_pow]
    push_cast
    have h6 : (3 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (6 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
    have h8 : ((2 : ℝ) ^ ℓ) ^ 3 = (8 : ℝ) ^ ℓ := by
      rw [← pow_mul, mul_comm ℓ 3, pow_mul]; norm_num
    have h8' : (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ 2 = (8 : ℝ) ^ ℓ := by
      rw [← pow_succ', ← pow_mul, mul_comm ℓ 3, pow_mul]; norm_num
    linarith [h6, h8, h8']
  have hp4 : (darcaisPoly (psiSeq ℓ : ℕ → ℝ) 4).eval ((2 : ℝ) ^ ℓ) =
      (5 / 12 : ℝ) * (16 : ℝ) ^ ℓ + (1 / 3 : ℝ) * (12 : ℝ) ^ ℓ + (1 / 4 : ℝ) * (8 : ℝ) ^ ℓ := by
    rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum,
      show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
    rw [show (3 + 1 - 1 : ℕ) = 3 by rfl, show (3 + 1 - 2 : ℕ) = 2 by rfl,
      show (3 + 1 - 3 : ℕ) = 1 by rfl, show (3 + 1 - 4 : ℕ) = 0 by rfl,
      darcaisPoly_zero, darcaisPoly_one]
    simp only [eval_mul, eval_C, eval_one, eval_X, psiSeq_apply, Nat.cast_one, one_pow, hp2, hp3,
      eq_ratCast]
    push_cast
    have h6 : (2 : ℝ) ^ ℓ * (3 : ℝ) ^ ℓ = (6 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
    have h8a : (2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ = (8 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
    have h12 : (2 : ℝ) ^ ℓ * (6 : ℝ) ^ ℓ = (12 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
    have h16 : (2 : ℝ) ^ ℓ * (8 : ℝ) ^ ℓ = (16 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
    have hinv4 : ((3 : ℝ) + 1)⁻¹ = 1 / 4 := by norm_num
    rw [hinv4]
    calc (1 / 4 : ℝ) * (2 : ℝ) ^ ℓ *
          (1 * ((2 * (8 : ℝ) ^ ℓ + (6 : ℝ) ^ ℓ) / 3) +
            ((2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ + ((3 : ℝ) ^ ℓ * (1 * (2 : ℝ) ^ ℓ) + (4 : ℝ) ^ ℓ * 1)))
        = (1 / 6 : ℝ) * ((2 : ℝ) ^ ℓ * (8 : ℝ) ^ ℓ) + (1 / 12 : ℝ) * ((2 : ℝ) ^ ℓ * (6 : ℝ) ^ ℓ) +
            (1 / 4 : ℝ) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ)) +
            (1 / 4 : ℝ) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * (3 : ℝ) ^ ℓ)) +
            (1 / 4 : ℝ) * ((2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ) := by ring
      _ = (1 / 6 : ℝ) * (16 : ℝ) ^ ℓ + (1 / 12 : ℝ) * (12 : ℝ) ^ ℓ +
            (1 / 4 : ℝ) * (16 : ℝ) ^ ℓ + (1 / 4 : ℝ) * (12 : ℝ) ^ ℓ +
            (1 / 4 : ℝ) * (8 : ℝ) ^ ℓ := by rw [h8a, h16, h12, h6, h12]
      _ = (5 / 12 : ℝ) * (16 : ℝ) ^ ℓ + (1 / 3 : ℝ) * (12 : ℝ) ^ ℓ + (1 / 4 : ℝ) * (8 : ℝ) ^ ℓ := by
            ring
  rw [hp4]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have h5_16 : (5 : ℝ) ^ m ≤ (16 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h5_12 : (5 : ℝ) ^ m ≤ (12 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hpow : (5 : ℝ) ^ (m + 3) ≤ (5 / 12 : ℝ) * (16 : ℝ) ^ (m + 2) +
      (1 / 3 : ℝ) * (12 : ℝ) ^ (m + 2) := by
    rw [pow_add, pow_add, pow_add]
    norm_num
    have h0 : (0 : ℝ) ≤ (5 : ℝ) ^ m := by positivity
    linarith
  have h8nonneg : 0 ≤ (1 / 4 : ℝ) * (8 : ℝ) ^ (m + 2) := by positivity
  linarith [hpow, h8nonneg]

private lemma add_one_pow_le_eval_psiSeq_small {ℓ n : ℕ}
    (h : (n = 2 ∧ 4 ≤ ℓ) ∨ (n = 3 ∧ 3 ≤ ℓ) ∨ (4 ≤ n ∧ n ≤ 8 ∧ 2 ≤ ℓ)) :
    ((n : ℝ) + 1) ^ (ℓ + 1) ≤ (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) := by
  rcases h with ⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩ | ⟨hn4, hn8, hℓ⟩
  · exact (pow_base_add_le_coeff_mul_two_pow
      (by norm_num [twoPowCoeff]) (by norm_num) hℓ).trans
      (twoPowCoeff_mul_le_eval_darcaisPoly ℓ 2)
  · exact (pow_base_add_le_coeff_mul_two_pow
      (by norm_num [twoPowCoeff]) (by norm_num) hℓ).trans
      (twoPowCoeff_mul_le_eval_darcaisPoly ℓ 3)
  · interval_cases n
    · exact add_one_pow_le_eval_psiSeq_four hℓ
    · exact (pow_base_add_le_coeff_mul_two_pow
        (by norm_num [twoPowCoeff]) (by norm_num) hℓ).trans
        (twoPowCoeff_mul_le_eval_darcaisPoly ℓ 5)
    · exact (pow_base_add_le_coeff_mul_two_pow
        (by norm_num [twoPowCoeff]) (by norm_num) hℓ).trans
        (twoPowCoeff_mul_le_eval_darcaisPoly ℓ 6)
    · exact (pow_base_add_le_coeff_mul_two_pow
        (by norm_num [twoPowCoeff]) (by norm_num) hℓ).trans
        (twoPowCoeff_mul_le_eval_darcaisPoly ℓ 7)
    · exact (pow_base_add_le_coeff_mul_two_pow
        (by norm_num [twoPowCoeff]) (by norm_num) hℓ).trans
        (twoPowCoeff_mul_le_eval_darcaisPoly ℓ 8)

private lemma mul_sub_add_one_pow_ge {n k ℓ : ℕ} (hn : 9 ≤ n) (hℓ : 2 ≤ ℓ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n * 2 / 5 + 1) :
    (n : ℝ) ^ (ℓ + 1) ≤ (k : ℝ) ^ ℓ * (((n - k : ℕ) : ℝ) + 1) ^ (ℓ + 1) := by
  have hkn : k ≤ n := by omega
  rcases eq_or_lt_of_le hk1 with rfl | hk2_ge
  · rw [Nat.cast_one, one_pow, one_mul, Nat.cast_sub hkn]
    ring_nf
    exact le_rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
    · have h9 : (8 : ℝ) * n ≤ 9 * (((n - 2 : ℕ) : ℝ) + 1) := by
        have hnat : 8 * n ≤ 9 * (n - 2 + 1) := by omega
        exact_mod_cast hnat
      have hpow9 : (8 * (n : ℝ)) ^ (m + 3) ≤ (9 * (((n - 2 : ℕ) : ℝ) + 1)) ^ (m + 3) :=
        pow_le_pow_left₀ (by positivity) h9 (m + 3)
      have hcoeff : (9 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (m + 2) * (8 : ℝ) ^ (m + 3) := by
        have h16 : (9 : ℝ) ^ m ≤ (16 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have h9pos : (0 : ℝ) ≤ (9 : ℝ) ^ m := by positivity
        calc (9 : ℝ) ^ (m + 3) = 729 * (9 : ℝ) ^ m := by rw [pow_add]; ring
          _ ≤ 2048 * (16 : ℝ) ^ m := by linarith
          _ = (2 : ℝ) ^ (m + 2) * (8 : ℝ) ^ (m + 3) := by
              rw [pow_add, pow_add, show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]
              ring
      have hscaled : (9 : ℝ) ^ (m + 3) * (n : ℝ) ^ (m + 3) ≤
          (9 : ℝ) ^ (m + 3) * ((2 : ℝ) ^ (m + 2) * (((n - 2 : ℕ) : ℝ) + 1) ^ (m + 3)) := by
        calc (9 : ℝ) ^ (m + 3) * (n : ℝ) ^ (m + 3)
            ≤ ((2 : ℝ) ^ (m + 2) * (8 : ℝ) ^ (m + 3)) * (n : ℝ) ^ (m + 3) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (2 : ℝ) ^ (m + 2) * (8 * (n : ℝ)) ^ (m + 3) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ (m + 2) * (9 * (((n - 2 : ℕ) : ℝ) + 1)) ^ (m + 3) :=
                mul_le_mul_of_nonneg_left hpow9 (by positivity)
          _ = (9 : ℝ) ^ (m + 3) * ((2 : ℝ) ^ (m + 2) * (((n - 2 : ℕ) : ℝ) + 1) ^ (m + 3)) := by
                rw [mul_pow]; ring
      exact le_of_mul_le_mul_left hscaled (by positivity)
    · have h5 : (3 : ℝ) * n ≤ 5 * (((n - k : ℕ) : ℝ) + 1) := by
        have hnat : 3 * n ≤ 5 * (n - k + 1) := by omega
        exact_mod_cast hnat
      have hpow5 : (3 * (n : ℝ)) ^ (m + 3) ≤ (5 * (((n - k : ℕ) : ℝ) + 1)) ^ (m + 3) :=
        pow_le_pow_left₀ (by positivity) h5 (m + 3)
      have hcoeff : (5 : ℝ) ^ (m + 3) ≤ (3 : ℝ) ^ (m + 2) * (3 : ℝ) ^ (m + 3) := by
        have h9 : (5 : ℝ) ^ m ≤ (9 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have h5pos : (0 : ℝ) ≤ (5 : ℝ) ^ m := by positivity
        calc (5 : ℝ) ^ (m + 3) = 125 * (5 : ℝ) ^ m := by rw [pow_add]; ring
          _ ≤ 243 * (9 : ℝ) ^ m := by linarith
          _ = (3 : ℝ) ^ (m + 2) * (3 : ℝ) ^ (m + 3) := by
              rw [pow_add, pow_add, show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
              ring
      have hk3_pow : (3 : ℝ) ^ (m + 2) ≤ (k : ℝ) ^ (m + 2) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)) (m + 2)
      have hscaled : (5 : ℝ) ^ (m + 3) * (n : ℝ) ^ (m + 3) ≤
          (5 : ℝ) ^ (m + 3) * ((k : ℝ) ^ (m + 2) * (((n - k : ℕ) : ℝ) + 1) ^ (m + 3)) := by
        calc (5 : ℝ) ^ (m + 3) * (n : ℝ) ^ (m + 3)
            ≤ ((3 : ℝ) ^ (m + 2) * (3 : ℝ) ^ (m + 3)) * (n : ℝ) ^ (m + 3) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (3 : ℝ) ^ (m + 2) * (3 * (n : ℝ)) ^ (m + 3) := by rw [mul_pow]; ring
          _ ≤ (3 : ℝ) ^ (m + 2) * (5 * (((n - k : ℕ) : ℝ) + 1)) ^ (m + 3) :=
                mul_le_mul_of_nonneg_left hpow5 (by positivity)
          _ = (5 : ℝ) ^ (m + 3) * ((3 : ℝ) ^ (m + 2) * (((n - k : ℕ) : ℝ) + 1) ^ (m + 3)) := by
                rw [mul_pow]; ring
          _ ≤ (5 : ℝ) ^ (m + 3) * ((k : ℝ) ^ (m + 2) * (((n - k : ℕ) : ℝ) + 1) ^ (m + 3)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hk3_pow (by positivity)) (by positivity)
      exact le_of_mul_le_mul_left hscaled (by positivity)

private lemma add_one_pow_le_two_mul_pow_div_five {n ℓ : ℕ} (hn : 9 ≤ n) (hℓ : 2 ≤ ℓ) :
    ((n : ℝ) + 1) ^ (ℓ + 1) ≤ (2 * (n : ℝ)) ^ (ℓ + 1) / 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have h10 : 9 * ((n : ℝ) + 1) ≤ 5 * (2 * (n : ℝ)) := by
    have hnat : 9 * (n + 1) ≤ 5 * (2 * n) := by omega
    exact_mod_cast hnat
  have hpow : (9 * ((n : ℝ) + 1)) ^ (m + 3) ≤ (5 * (2 * (n : ℝ))) ^ (m + 3) :=
    pow_le_pow_left₀ (by positivity) h10 (m + 3)
  have hcoeff : 5 * (5 : ℝ) ^ (m + 3) ≤ (9 : ℝ) ^ (m + 3) := by
    have h9 : (5 : ℝ) ^ m ≤ (9 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h5pos : (0 : ℝ) ≤ (5 : ℝ) ^ m := by positivity
    calc 5 * (5 : ℝ) ^ (m + 3) = 625 * (5 : ℝ) ^ m := by rw [pow_add]; ring
      _ ≤ 729 * (9 : ℝ) ^ m := by linarith
      _ = (9 : ℝ) ^ (m + 3) := by rw [pow_add]; ring
  have hscaled : (5 : ℝ) ^ (m + 3) * ((n : ℝ) + 1) ^ (m + 3) ≤
      (5 : ℝ) ^ (m + 3) * ((2 * (n : ℝ)) ^ (m + 3) / 5) := by
    calc (5 : ℝ) ^ (m + 3) * ((n : ℝ) + 1) ^ (m + 3)
        ≤ ((9 : ℝ) ^ (m + 3) / 5) * ((n : ℝ) + 1) ^ (m + 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
      _ = (9 * ((n : ℝ) + 1)) ^ (m + 3) / 5 := by rw [mul_pow]; ring
      _ ≤ (5 * (2 * (n : ℝ))) ^ (m + 3) / 5 := by linarith
      _ = (5 : ℝ) ^ (m + 3) * ((2 * (n : ℝ)) ^ (m + 3) / 5) := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_left hscaled (by positivity)

private lemma add_one_pow_le_eval_psiSeq_of_four_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 4 ≤ n) :
    ((n : ℝ) + 1) ^ (ℓ + 1) ≤ (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn8 : n ≤ 8
    · exact add_one_pow_le_eval_psiSeq_small (Or.inr (Or.inr ⟨hn, hn8, hℓ⟩))
    · have hn9 : 9 ≤ n := by omega
      set K : ℕ := n * 2 / 5 + 1
      have hK_le : K ≤ n - 4 := by omega
      have hKn : K ≤ n := by omega
      have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hKn
      have hsum_nonneg : ∀ k ∈ Finset.Icc 1 n,
          0 ≤ (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) :=
        fun _ _ ↦ mul_nonneg (by positivity)
          (eval_darcaisPoly_nonneg (fun j _ ↦ by rw [psiSeq_apply]; positivity) (by positivity))
      have hrec : (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) =
          ((2 : ℝ) ^ ℓ / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 n,
              (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum, eq_ratCast]
        have hcongr : ∑ k ∈ Finset.Icc 1 (m + 1),
            (C (psiSeq ℓ k : ℝ) * darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 1 - k)).eval
              ((2 : ℝ) ^ ℓ) =
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (m + 1 - k)).eval
                ((2 : ℝ) ^ ℓ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, psiSeq_apply]
        rw [hcongr]
        push_cast
        ring
      have hterm_ge : ∀ k ∈ Finset.Icc 1 K,
          (n : ℝ) ^ (ℓ + 1) ≤
            (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) := by
        intro k hk
        obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
        have hih := ih (n - k) (by omega) (by omega)
        exact (mul_sub_add_one_pow_ge hn9 hℓ hk1 hkK).trans
          (mul_le_mul_of_nonneg_left hih (by positivity))
      have hK_real : 2 * (n : ℝ) / 5 ≤ (K : ℝ) := by
        have hnat : 2 * n ≤ 5 * K := by omega
        have : 2 * (n : ℝ) ≤ 5 * (K : ℝ) := by exact_mod_cast hnat
        linarith
      have hsum_ge : (2 * (n : ℝ) / 5) * (n : ℝ) ^ (ℓ + 1) ≤
          ∑ k ∈ Finset.Icc 1 n,
            (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) := by
        calc (2 * (n : ℝ) / 5) * (n : ℝ) ^ (ℓ + 1)
            ≤ (K : ℝ) * (n : ℝ) ^ (ℓ + 1) :=
                mul_le_mul_of_nonneg_right hK_real (by positivity)
          _ = ∑ _k ∈ Finset.Icc 1 K, (n : ℝ) ^ (ℓ + 1) := by
                rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Icc 1 K,
                (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) :=
                Finset.sum_le_sum hterm_ge
          _ ≤ ∑ k ∈ Finset.Icc 1 n,
                (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hsum_nonneg k hk
      have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc ((n : ℝ) + 1) ^ (ℓ + 1)
          ≤ (2 * (n : ℝ)) ^ (ℓ + 1) / 5 := add_one_pow_le_two_mul_pow_div_five hn9 hℓ
        _ = ((2 : ℝ) ^ ℓ / (n : ℝ)) * ((2 * (n : ℝ) / 5) * (n : ℝ) ^ (ℓ + 1)) := by
            rw [mul_pow, pow_succ']
            field_simp [hn_pos]
        _ ≤ ((2 : ℝ) ^ ℓ / (n : ℝ)) *
              ∑ k ∈ Finset.Icc 1 n,
                (k : ℝ) ^ ℓ * (darcaisPoly (psiSeq ℓ : ℕ → ℝ) (n - k)).eval ((2 : ℝ) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        _ = (darcaisPoly (psiSeq ℓ : ℕ → ℝ) n).eval ((2 : ℝ) ^ ℓ) := hrec.symm

private lemma add_one_pow_le_eval_psiSeq_one_tail {n : ℕ} (hn : 9 ≤ n) :
    ((n : ℝ) + 1) ^ 2 ≤ (darcaisPoly (psiSeq 1 : ℕ → ℝ) n).eval 2 := by
  rw [eval_darcaisPoly_psiSeq_one_eq_sum (by omega : 1 ≤ n) (2 : ℝ)]
  have hsub : Finset.Icc 1 5 ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
  have hnonneg : ∀ k ∈ Finset.Icc 1 n,
      0 ≤ algebraMap ℚ ℝ ((k ! : ℚ)⁻¹ * ((n - 1).choose (k - 1) : ℚ)) * (2 : ℝ) ^ k :=
    fun k _ ↦ by rw [eq_ratCast]; positivity
  have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hnonneg k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hchoose : ∀ j : ℕ, ((m + 8).choose j : ℝ) =
      ((m + 8).descFactorial j : ℝ) / (j ! : ℝ) := fun j ↦ by
    have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [eq_div_iff hj, ← Nat.cast_mul, mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc1 : ((m + 8).descFactorial 1 : ℝ) = (m : ℝ) + 8 := by
    rw [Nat.descFactorial_one]; push_cast; ring
  have hdesc2 : ((m + 8).descFactorial 2 : ℝ) = ((m : ℝ) + 8) * ((m : ℝ) + 7) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, show m + 8 - 1 = m + 7 by omega]
    push_cast; ring
  have hdesc3 : ((m + 8).descFactorial 3 : ℝ) =
      ((m : ℝ) + 8) * ((m : ℝ) + 7) * ((m : ℝ) + 6) := by
    rw [Nat.descFactorial_succ, show m + 8 - 2 = m + 6 by omega, Nat.descFactorial_succ,
      Nat.descFactorial_one, show m + 8 - 1 = m + 7 by omega]
    push_cast; ring
  have hdesc4 : ((m + 8).descFactorial 4 : ℝ) =
      ((m : ℝ) + 8) * ((m : ℝ) + 7) * ((m : ℝ) + 6) * ((m : ℝ) + 5) := by
    rw [Nat.descFactorial_succ, show m + 8 - 3 = m + 5 by omega, Nat.descFactorial_succ,
      show m + 8 - 2 = m + 6 by omega, Nat.descFactorial_succ, Nat.descFactorial_one,
      show m + 8 - 1 = m + 7 by omega]
    push_cast; ring
  have hsum_id : ∑ k ∈ Finset.Icc 1 5,
        algebraMap ℚ ℝ ((k ! : ℚ)⁻¹ * ((m + 9 - 1).choose (k - 1) : ℚ)) * (2 : ℝ) ^ k =
      ((m + 9 : ℝ) + 1) ^ 2 +
        ((m : ℝ) ^ 4 / 90 + 2 * (m : ℝ) ^ 3 / 5 + 431 * (m : ℝ) ^ 2 / 90 +
          301 * (m : ℝ) / 15 + 34 / 3) := by
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, show m + 9 - 1 = m + 8 by omega]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5), eq_ratCast]
    push_cast
    rw [hchoose 0, hchoose 1, hchoose 2, hchoose 3, hchoose 4]
    rw [Nat.descFactorial_zero, Nat.cast_one, hdesc1, hdesc2, hdesc3, hdesc4]
    norm_num [Nat.factorial]
    ring
  have hpoly : 0 ≤ (m : ℝ) ^ 4 / 90 + 2 * (m : ℝ) ^ 3 / 5 + 431 * (m : ℝ) ^ 2 / 90 +
      301 * (m : ℝ) / 15 + 34 / 3 := by positivity
  have hge : (((m + 9 : ℕ) : ℝ) + 1) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 5,
        algebraMap ℚ ℝ ((k ! : ℚ)⁻¹ * ((m + 9 - 1).choose (k - 1) : ℚ)) * (2 : ℝ) ^ k := by
    rw [hsum_id]
    push_cast
    linarith
  exact hge.trans hsum_sub

/-- Lower bound `(n + 1) ^ (ℓ + 1) ≤ P_n^g(g 2)` above `mainSubmultiplicativeCutoff ℓ` whenever
`1 ≤ ℓ` and `m ^ ℓ ≤ g m` for all `1 ≤ m`. -/
theorem add_one_pow_le_eval_darcaisPoly {g : ℕ → ℝ} {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : mainSubmultiplicativeCutoff ℓ < n)
    (hg_lo : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ ℓ ≤ g m) :
    ((n : ℝ) + 1) ^ (ℓ + 1) ≤ (darcaisPoly g n).eval (g 2) := by
  refine le_trans ?_ (eval_darcaisPoly_psiSeq_pow_two_le hg_lo)
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · simp only [mainSubmultiplicativeCutoff_one] at hn
    simpa using add_one_pow_le_eval_psiSeq_one_tail hn
  · rcases eq_or_lt_of_le (by omega : 2 ≤ ℓ) with rfl | hℓ3
    · simp only [mainSubmultiplicativeCutoff_two] at hn
      exact add_one_pow_le_eval_psiSeq_of_four_le le_rfl hn
    · rcases eq_or_lt_of_le (by omega : 3 ≤ ℓ) with rfl | hℓ4
      · simp only [mainSubmultiplicativeCutoff_three] at hn
        rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
        · exact add_one_pow_le_eval_psiSeq_small (Or.inr (Or.inl ⟨rfl, le_rfl⟩))
        · exact add_one_pow_le_eval_psiSeq_of_four_le (by norm_num) hn4
      · rw [mainSubmultiplicativeCutoff_of_four_le hℓ4] at hn
        rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · exact add_one_pow_le_eval_psiSeq_small (Or.inl ⟨rfl, hℓ4⟩)
        · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
          · exact add_one_pow_le_eval_psiSeq_small (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · exact add_one_pow_le_eval_psiSeq_of_four_le (by omega) hn4

/-- If `1 ≤ ℓ`, `g 1 = 1`, `n ^ ℓ ≤ g n ≤ n ^ (ℓ + 1)` for all `1 ≤ n`, and
`SatisfiesMaxQuotientBound g (g 2) n` holds for `1 ≤ n ≤ mainSubmultiplicativeCutoff ℓ`, then
`n ↦ P_n^g(x)` is submultiplicative for every `g 2 ≤ x`. -/
theorem darcaisPoly_submultiplicative_of_pow_bounds {g : ℕ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hg1 : g 1 = 1) (hg_bounds : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ℓ ≤ g n ∧ g n ≤ (n : ℝ) ^ (ℓ + 1))
    (h_init : ∀ n : ℕ, 1 ≤ n → n ≤ mainSubmultiplicativeCutoff ℓ →
      SatisfiesMaxQuotientBound g (g 2) n)
    {x : ℝ} (hx : g 2 ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g n).eval x) := by
  have hgpos : ∀ k : ℕ, 1 ≤ k → 0 < g k := fun k hk ↦
    lt_of_lt_of_le (by positivity) (hg_bounds k hk).1
  have hstar : ∀ n : ℕ, 1 ≤ n → SatisfiesMaxQuotientBound g (g 2) n := by
    intro n hn
    by_cases hle : n ≤ mainSubmultiplicativeCutoff ℓ
    · exact h_init n hn hle
    · have hlt : mainSubmultiplicativeCutoff ℓ < n := Nat.lt_of_not_le hle
      rw [satisfiesMaxQuotientBound_iff]
      have hmax := maxQuotientRatio_le_of_pow_bounds hn hg_bounds
      rw [ite_eq_right (by omega)] at hmax
      exact hmax.trans (add_one_pow_le_eval_darcaisPoly hℓ hlt fun m hm ↦ (hg_bounds m hm).1)
  exact darcaisPoly_submultiplicative_of_ge hg1 hgpos hstar hx

/-- For `4 ≤ ℓ`, `g 1 = 1` and `n ^ ℓ ≤ g n ≤ n ^ (ℓ + 1)` suffice without additional small-`n`
hypotheses to guarantee submultiplicativity of `n ↦ P_n^g(x)` for all `x ≥ g 2`. -/
theorem darcaisPoly_submultiplicative_of_pow_bounds_ge_four {g : ℕ → ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (hg1 : g 1 = 1) (hg_bounds : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ℓ ≤ g n ∧ g n ≤ (n : ℝ) ^ (ℓ + 1))
    {x : ℝ} (hx : g 2 ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g n).eval x) := by
  refine darcaisPoly_submultiplicative_of_pow_bounds (by omega) hg1 hg_bounds ?_ hx
  intro n hn hle
  rw [mainSubmultiplicativeCutoff_of_four_le hℓ] at hle
  obtain rfl : n = 1 := by omega
  exact satisfiesMaxQuotientBound_one_of_eq hg1

end MainTheorem

end Papers.«arxiv_2607_11568»

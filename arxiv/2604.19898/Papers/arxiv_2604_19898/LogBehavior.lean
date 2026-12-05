module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Papers.arxiv_2604_19898.QMetallic

/-!
# Logarithmic Behaviour of `q`-Golden Ratio and RNA Secondary Structure Sequences

This module formalizes Section 7 and Introduction item E
of Emmanuel Pedon, *Analytical properties of `q`-metallic numbers*, `arXiv:2604.19898v2`:

* Lemma 7.1 (L1590–1595): for an alternating sequence `y_l = (-1)^l x_l` with `x_l ≥ 0`,
  log-convexity and log-concavity coincide with those of `(x_l)`, while when `y_l ≠ 0` the
  consecutive-ratio monotonicity characterization is reversed relative to positive sequences.
* Introduction item E (`\label{prop-log}`, L376; Došlić–Svrtan–Veljan 2004, Theorem 2.6): direct
  unconditional proof (under standard Lean axioms) that the RNA secondary structure sequence
  `(a_l)` (`rnaCount`) is log-convex for all `l ≥ 1` (in particular for `l ≥ 6`), via a contractive
  rational sandwich on the 5-term `P`-recurrence `rnaCount_pRecurrence`.
* Proposition 7.2 (L1603–1605): log-convexity of the `q`-golden ratio coefficients
  `(κ_l(φ_1))_{l ≥ 6}`, together with the sharp threshold `l ≥ 3`, the boundary non-log-convexity
  witness at `l = 2`, and the resulting antitonicity of consecutive ratios `κ_{l+1}(φ_1) / κ_l(φ_1)`
  for `l ≥ 2`.

All results are proved under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - Lemma 7.1 (L1590–1595): `isLogConvexAt_alternating_iff`, `isLogConcaveAt_alternating_iff`,
    `isLogConvexAt_alternating_iff_ratio_le`, `isLogConcaveAt_alternating_iff_ratio_le`,
    `forall_isLogConvexAt_alternating_iff_antitoneOn`,
    `forall_isLogConcaveAt_alternating_iff_monotoneOn`.
  - Introduction item E (`\label{prop-log}`, L376): `rnaCount_isLogConvexAt`,
    `rnaCount_isLogConvexAt_ge_six`, `rnaCount_nat_isLogConvexAt`.
  - Proposition 7.2 (L1603–1605): `qMetallicCoeff_one_isLogConvexAt`,
    `qMetallicCoeff_one_isLogConvexAt_ge_three`, `not_qMetallicCoeff_one_isLogConvexAt_two`,
    `qMetallicCoeff_one_ratios_antitoneOn`.
-/

public section

namespace Papers.arxiv_2604_19898

/-! ### Lemma 7.1 (L1590–1595): Alternating Sequences -/

private theorem alternating_sq (x : ℕ → ℝ) (l : ℕ) :
    ((-1 : ℝ) ^ l * x l) ^ 2 = x l ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
  norm_num

private theorem alternating_pred_mul_succ (x : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ((-1 : ℝ) ^ (l - 1) * x (l - 1)) * ((-1 : ℝ) ^ (l + 1) * x (l + 1)) =
      x (l - 1) * x (l + 1) := by
  have hpow : (-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (l + 1) = 1 := by
    rw [← pow_add, show l - 1 + (l + 1) = 2 * l by omega, pow_mul]
    norm_num
  calc ((-1 : ℝ) ^ (l - 1) * x (l - 1)) * ((-1 : ℝ) ^ (l + 1) * x (l + 1))
      = ((-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (l + 1)) * (x (l - 1) * x (l + 1)) := by ring
    _ = x (l - 1) * x (l + 1) := by rw [hpow, one_mul]

/-- Lemma 7.1, Part 1 (log-convexity): for any sequence `x : ℕ → ℝ` and `y_l = (-1)^l x_l`,
`y` is log-convex at `l` if and only if `x` is log-convex at `l`. -/
theorem isLogConvexAt_alternating_iff (x : ℕ → ℝ) (l : ℕ) :
    IsLogConvexAt (fun k ↦ (-1 : ℝ) ^ k * x k) l ↔ IsLogConvexAt x l := by
  simp only [isLogConvexAt_iff]
  constructor <;> rintro ⟨hl, hineq⟩ <;> refine ⟨hl, ?_⟩
  · rw [alternating_sq, alternating_pred_mul_succ x hl] at hineq; exact hineq
  · rw [alternating_sq, alternating_pred_mul_succ x hl]; exact hineq

/-- Lemma 7.1, Part 1 (log-concavity): for any sequence `x : ℕ → ℝ` and `y_l = (-1)^l x_l`,
`y` is log-concave at `l` if and only if `x` is log-concave at `l`. -/
theorem isLogConcaveAt_alternating_iff (x : ℕ → ℝ) (l : ℕ) :
    IsLogConcaveAt (fun k ↦ (-1 : ℝ) ^ k * x k) l ↔ IsLogConcaveAt x l := by
  simp only [isLogConcaveAt_iff]
  constructor <;> rintro ⟨hl, hineq⟩ <;> refine ⟨hl, ?_⟩
  · rw [alternating_sq, alternating_pred_mul_succ x hl] at hineq; exact hineq
  · rw [alternating_sq, alternating_pred_mul_succ x hl]; exact hineq

private theorem alternating_ratio_eq (x : ℕ → ℝ) (k : ℕ) :
    ((-1 : ℝ) ^ (k + 1) * x (k + 1)) / ((-1 : ℝ) ^ k * x k) = -(x (k + 1) / x k) := by
  have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [pow_succ]
  calc (-1 : ℝ) ^ k * -1 * x (k + 1) / ((-1 : ℝ) ^ k * x k)
      = (-1 : ℝ) ^ k * (-x (k + 1)) / ((-1 : ℝ) ^ k * x k) := by ring
    _ = -x (k + 1) / x k := mul_div_mul_left _ _ hne
    _ = -(x (k + 1) / x k) := neg_div _ _

private theorem alternating_ratio_pred_eq (x : ℕ → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ((-1 : ℝ) ^ l * x l) / ((-1 : ℝ) ^ (l - 1) * x (l - 1)) = -(x l / x (l - 1)) := by
  have hr := alternating_ratio_eq x (l - 1)
  rwa [Nat.sub_add_cancel hl] at hr

private theorem pos_of_nonneg_of_alternating_ne_zero {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, (-1 : ℝ) ^ k * x k ≠ 0) (k : ℕ) : 0 < x k := by
  have hxk : x k ≠ 0 := fun h ↦ hy k (by rw [h, mul_zero])
  exact lt_of_le_of_ne (hx k) hxk.symm

/-- Lemma 7.1, Part 2 (log-convexity): for `x_k ≥ 0` and `y_k = (-1)^k x_k ≠ 0`, `y` is log-convex
at `l ≥ 1` if and only if `y_{l+1} / y_l ≤ y_l / y_{l-1}` (reversed ratio monotonicity). -/
theorem isLogConvexAt_alternating_iff_ratio_le {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, (-1 : ℝ) ^ k * x k ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    IsLogConvexAt (fun k ↦ (-1 : ℝ) ^ k * x k) l ↔
      ((-1 : ℝ) ^ (l + 1) * x (l + 1)) / ((-1 : ℝ) ^ l * x l) ≤
        ((-1 : ℝ) ^ l * x l) / ((-1 : ℝ) ^ (l - 1) * x (l - 1)) := by
  rw [isLogConvexAt_alternating_iff, ← div_le_div_iff_isLogConvexAt hl
    (pos_of_nonneg_of_alternating_ne_zero hx hy (l - 1))
    (pos_of_nonneg_of_alternating_ne_zero hx hy l), alternating_ratio_eq,
    alternating_ratio_pred_eq x hl, neg_le_neg_iff]

/-- Lemma 7.1, Part 2 (log-concavity): for `x_k ≥ 0` and `y_k = (-1)^k x_k ≠ 0`, `y` is
log-concave at `l ≥ 1` if and only if `y_l / y_{l-1} ≤ y_{l+1} / y_l`. -/
theorem isLogConcaveAt_alternating_iff_ratio_le {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, (-1 : ℝ) ^ k * x k ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    IsLogConcaveAt (fun k ↦ (-1 : ℝ) ^ k * x k) l ↔
      ((-1 : ℝ) ^ l * x l) / ((-1 : ℝ) ^ (l - 1) * x (l - 1)) ≤
        ((-1 : ℝ) ^ (l + 1) * x (l + 1)) / ((-1 : ℝ) ^ l * x l) := by
  rw [isLogConcaveAt_alternating_iff, ← div_le_div_iff_isLogConcaveAt hl
    (pos_of_nonneg_of_alternating_ne_zero hx hy (l - 1))
    (pos_of_nonneg_of_alternating_ne_zero hx hy l), alternating_ratio_eq,
    alternating_ratio_pred_eq x hl, neg_le_neg_iff]

/-- Tail characterization for Lemma 7.1, Part 2 (log-convexity): `(y_l)_{l ≥ l₀}` is log-convex
if and only if the consecutive ratio sequence `k ↦ y_{k+1} / y_k` is antitone on `[l₀ - 1, ∞)`. -/
theorem forall_isLogConvexAt_alternating_iff_antitoneOn {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, (-1 : ℝ) ^ k * x k ≠ 0) {l₀ : ℕ} (hl₀ : 1 ≤ l₀) :
    (∀ l, l₀ ≤ l → IsLogConvexAt (fun k ↦ (-1 : ℝ) ^ k * x k) l) ↔
      AntitoneOn (fun k ↦ ((-1 : ℝ) ^ (k + 1) * x (k + 1)) / ((-1 : ℝ) ^ k * x k))
        (Set.Ici (l₀ - 1)) := by
  set r : ℕ → ℝ := fun k ↦ ((-1 : ℝ) ^ (k + 1) * x (k + 1)) / ((-1 : ℝ) ^ k * x k)
  constructor
  · intro h a ha b hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hstep : r (a + d + 1) ≤ r (a + d) := by
        have hlc := h (a + d + 1) (by
          have : l₀ - 1 ≤ a := ha
          omega)
        have hiff := (isLogConvexAt_alternating_iff_ratio_le hx hy (by omega : 1 ≤ a + d + 1)).mp
          hlc
        simpa only [r, Nat.add_sub_cancel] using hiff
      exact hstep.trans (ih (by
        have : l₀ - 1 ≤ a := ha
        change l₀ - 1 ≤ a + d; omega) (Nat.le_add_right a d))
  · intro hant l hl
    rw [isLogConvexAt_alternating_iff_ratio_le hx hy (by omega)]
    have hle : r l ≤ r (l - 1) := hant (by change l₀ - 1 ≤ l - 1; omega)
      (by change l₀ - 1 ≤ l; omega) (Nat.sub_le l 1)
    simpa only [r, Nat.sub_add_cancel (by omega : 1 ≤ l)] using hle

/-- Tail characterization for Lemma 7.1, Part 2 (log-concavity): `(y_l)_{l ≥ l₀}` is log-concave
if and only if the consecutive ratio sequence `k ↦ y_{k+1} / y_k` is monotone on `[l₀ - 1, ∞)`. -/
theorem forall_isLogConcaveAt_alternating_iff_monotoneOn {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, (-1 : ℝ) ^ k * x k ≠ 0) {l₀ : ℕ} (hl₀ : 1 ≤ l₀) :
    (∀ l, l₀ ≤ l → IsLogConcaveAt (fun k ↦ (-1 : ℝ) ^ k * x k) l) ↔
      MonotoneOn (fun k ↦ ((-1 : ℝ) ^ (k + 1) * x (k + 1)) / ((-1 : ℝ) ^ k * x k))
        (Set.Ici (l₀ - 1)) := by
  set r : ℕ → ℝ := fun k ↦ ((-1 : ℝ) ^ (k + 1) * x (k + 1)) / ((-1 : ℝ) ^ k * x k)
  constructor
  · intro h a ha b hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hstep : r (a + d) ≤ r (a + d + 1) := by
        have hlc := h (a + d + 1) (by
          have : l₀ - 1 ≤ a := ha
          omega)
        have hiff := (isLogConcaveAt_alternating_iff_ratio_le hx hy (by omega : 1 ≤ a + d + 1)).mp
          hlc
        simpa only [r, Nat.add_sub_cancel] using hiff
      exact (ih (by
        have : l₀ - 1 ≤ a := ha
        change l₀ - 1 ≤ a + d; omega) (Nat.le_add_right a d)).trans hstep
  · intro hmon l hl
    rw [isLogConcaveAt_alternating_iff_ratio_le hx hy (by omega)]
    have hle : r (l - 1) ≤ r l := hmon (by change l₀ - 1 ≤ l - 1; omega)
      (by change l₀ - 1 ≤ l; omega) (Nat.sub_le l 1)
    simpa only [r, Nat.sub_add_cancel (by omega : 1 ≤ l)] using hle

/-! ### Introduction Item E: Log-Convexity of RNA Secondary Structures -/

private noncomputable def phiSq : ℝ := (3 + Real.sqrt 5) / 2

private noncomputable def rnaLower (n : ℕ) : ℝ :=
  phiSq * ((10 * (n : ℝ) ^ 2 - 15 * (n : ℝ) + 22) / (10 * (n : ℝ) ^ 2))

private noncomputable def rnaUpper (n : ℕ) : ℝ :=
  phiSq * ((10 * (n : ℝ) ^ 2 - 15 * (n : ℝ) + 33) / (10 * (n : ℝ) ^ 2))

private noncomputable def rnaRatio (n : ℕ) : ℝ :=
  (rnaCount n : ℝ) / (rnaCount (n - 1) : ℝ)

private noncomputable def rnaStep (n : ℕ) (x y z : ℝ) : ℝ :=
  ((2 * (n : ℝ) + 1) + ((n : ℝ) - 1) / x + (2 * (n : ℝ) - 5) / (x * y) -
    ((n : ℝ) - 4) / (x * y * z)) / ((n : ℝ) + 2)

private theorem sqrt_five_bounds : (2236 / 1000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  have h1 : ((2236 / 1000 : ℝ) ^ 2) < 5 := by norm_num
  have h2 : (5 : ℝ) < (2237 / 1000 : ℝ) ^ 2 := by norm_num
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by positivity) h1
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) h2

private theorem phiSq_pows :
    phiSq ^ 2 = (7 + 3 * Real.sqrt 5) / 2 ∧
      phiSq ^ 3 = 9 + 4 * Real.sqrt 5 ∧
      phiSq ^ 4 = (47 + 21 * Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : phiSq ^ 2 = (7 + 3 * Real.sqrt 5) / 2 := by
    rw [phiSq]; linear_combination h5 / 4
  have h3 : phiSq ^ 3 = 9 + 4 * Real.sqrt 5 := by
    rw [show phiSq ^ 3 = phiSq ^ 2 * phiSq by ring, h2, phiSq]
    linear_combination (3 / 4 : ℝ) * h5
  have h4 : phiSq ^ 4 = (47 + 21 * Real.sqrt 5) / 2 := by
    rw [show phiSq ^ 4 = phiSq ^ 3 * phiSq by ring, h3, phiSq]
    linear_combination 2 * h5
  exact ⟨h2, h3, h4⟩

private theorem two_le_rnaLower {n : ℕ} (hn : 15 ≤ n) : (2 : ℝ) ≤ rnaLower n := by
  have h5 := sqrt_five_bounds.1
  have hnR : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hphi : (5 / 2 : ℝ) ≤ phiSq := by rw [phiSq]; linarith
  have hfrac : (9 / 10 : ℝ) ≤ (10 * (n : ℝ) ^ 2 - 15 * (n : ℝ) + 22) / (10 * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [rnaLower]
  nlinarith

private theorem rnaUpper_lt_rnaLower_succ {n : ℕ} (hn : 18 ≤ n) :
    rnaUpper (n - 1) < rnaLower n := by
  have h5 := sqrt_five_bounds.1
  have hphi : (0 : ℝ) < phiSq := by rw [phiSq]; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : ((18 + m - 1 : ℕ) : ℝ) = (m : ℝ) + 17 := by
    have : 18 + m - 1 = m + 17 := by omega
    rw [this]; push_cast; ring
  have hadd : ((18 + m : ℕ) : ℝ) = (m : ℝ) + 18 := by push_cast; ring
  rw [rnaUpper, rnaLower, hsub, hadd]
  refine mul_lt_mul_of_pos_left ?_ hphi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith [sq_nonneg ((m : ℝ) + 1)]

private theorem rnaStep_mono {n : ℕ} (hn : 18 ≤ n) {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hx1 : 2 ≤ x₁) (hx : x₁ ≤ x₂) (hy1 : 2 ≤ y₁) (hy : y₁ ≤ y₂) (hz1 : 2 ≤ z₁) (hz : z₁ ≤ z₂) :
    rnaStep n x₂ y₂ z₁ ≤ rnaStep n x₁ y₁ z₂ := by
  have hnR : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1' : 0 < x₁ := by linarith
  have hx2' : 0 < x₂ := by linarith
  have hy1' : 0 < y₁ := by linarith
  have hy2' : 0 < y₂ := by linarith
  have hz1' : 0 < z₁ := by linarith
  have hz2' : 0 < z₂ := by linarith
  have hhorner : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      rnaStep n x y z =
        ((2 * (n : ℝ) + 1) + (((n : ℝ) - 1) +
          ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z) / y) / x) / ((n : ℝ) + 2) := by
    intro x y z hx0 hy0 hz0
    rw [rnaStep]
    field_simp [hx0, hy0, hz0, (show (n : ℝ) + 2 ≠ 0 by linarith)]
    ring
  rw [hhorner x₂ y₂ z₁ hx2'.ne' hy2'.ne' hz1'.ne',
    hhorner x₁ y₁ z₂ hx1'.ne' hy1'.ne' hz2'.ne']
  have h1 : ((n : ℝ) - 4) / z₂ ≤ ((n : ℝ) - 4) / z₁ :=
    div_le_div_of_nonneg_left (by linarith) hz1' hz
  have h2 : 0 ≤ (2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₁ := by
    have : ((n : ℝ) - 4) / z₁ ≤ ((n : ℝ) - 4) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hz1
    linarith
  have h3 : ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₁) / y₂ ≤
      ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₂) / y₁ :=
    (div_le_div_of_nonneg_left h2 hy1' hy).trans
      (div_le_div_of_nonneg_right (by linarith) hy1'.le)
  have h4 : 0 ≤ ((n : ℝ) - 1) + ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₁) / y₂ := by
    have : 0 ≤ ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₁) / y₂ := div_nonneg h2 hy2'.le
    linarith
  have h5 : (((n : ℝ) - 1) + ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₁) / y₂) / x₂ ≤
      (((n : ℝ) - 1) + ((2 * (n : ℝ) - 5) - ((n : ℝ) - 4) / z₂) / y₁) / x₁ :=
    (div_le_div_of_nonneg_left h4 hx1' hx).trans
      (div_le_div_of_nonneg_right (by linarith) hx1'.le)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private theorem rnaLower_le_rnaStep {n : ℕ} (hn : 18 ≤ n) :
    rnaLower n ≤ rnaStep n (rnaUpper (n - 1)) (rnaUpper (n - 2)) (rnaLower (n - 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set x := rnaUpper (18 + m - 1)
  set y := rnaUpper (18 + m - 2)
  set z := rnaLower (18 + m - 3)
  have hpos_x : 0 < x := by
    have := two_le_rnaLower (n := 18 + m - 1) (by omega)
    have hlu : rnaLower (18 + m - 1) ≤ rnaUpper (18 + m - 1) := by
      rw [rnaLower, rnaUpper]
      have hphi : 0 < phiSq := by rw [phiSq]; linarith [sqrt_five_bounds.1]
      refine mul_le_mul_of_nonneg_left ?_ hphi.le
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hpos_y : 0 < y := by
    have := two_le_rnaLower (n := 18 + m - 2) (by omega)
    have hlu : rnaLower (18 + m - 2) ≤ rnaUpper (18 + m - 2) := by
      rw [rnaLower, rnaUpper]
      have hphi : 0 < phiSq := by rw [phiSq]; linarith [sqrt_five_bounds.1]
      refine mul_le_mul_of_nonneg_left ?_ hphi.le
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hpos_z : 0 < z := lt_of_lt_of_le (by norm_num) (two_le_rnaLower (n := 18 + m - 3) (by omega))
  have hden : 0 < ((18 + m : ℕ) : ℝ) + 2 := by positivity
  rw [rnaStep, le_div_iff₀ hden]
  have hxyz : 0 < x * y * z := by positivity
  suffices hmul : 0 ≤ ((2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z +
      (((18 + m : ℕ) : ℝ) - 1) * y * z + (2 * ((18 + m : ℕ) : ℝ) - 5) * z -
      (((18 + m : ℕ) : ℝ) - 4) - (((18 + m : ℕ) : ℝ) + 2) * rnaLower (18 + m) * x * y * z) by
    have hEq : ((2 * ((18 + m : ℕ) : ℝ) + 1) + (((18 + m : ℕ) : ℝ) - 1) / x +
        (2 * ((18 + m : ℕ) : ℝ) - 5) / (x * y) -
        (((18 + m : ℕ) : ℝ) - 4) / (x * y * z)) * (x * y * z) =
        (2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z + (((18 + m : ℕ) : ℝ) - 1) * y * z +
        (2 * ((18 + m : ℕ) : ℝ) - 5) * z - (((18 + m : ℕ) : ℝ) - 4) := by
      field_simp [hpos_x.ne', hpos_y.ne', hpos_z.ne']
    nlinarith
  set mr : ℝ := (m : ℝ)
  have hm0 : 0 ≤ mr := Nat.cast_nonneg m
  have hn0 : ((18 + m : ℕ) : ℝ) = mr + 18 := by push_cast; ring
  have hn1 : ((18 + m - 1 : ℕ) : ℝ) = mr + 17 := by
    rw [show 18 + m - 1 = m + 17 by omega]; push_cast; ring
  have hn2 : ((18 + m - 2 : ℕ) : ℝ) = mr + 16 := by
    rw [show 18 + m - 2 = m + 16 by omega]; push_cast; ring
  have hn3 : ((18 + m - 3 : ℕ) : ℝ) = mr + 15 := by
    rw [show 18 + m - 3 = m + 15 by omega]; push_cast; ring
  set D : ℝ := 20000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (mr + 15) ^ 2
  have hD : 0 < D := by positivity
  suffices hpoly : 0 ≤ D * ((2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z +
      (((18 + m : ℕ) : ℝ) - 1) * y * z + (2 * ((18 + m : ℕ) : ℝ) - 5) * z -
      (((18 + m : ℕ) : ℝ) - 4) - (((18 + m : ℕ) : ℝ) + 2) * rnaLower (18 + m) * x * y * z) by
    exact nonneg_of_mul_nonneg_right hpoly hD
  have hident : D * ((2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z +
      (((18 + m : ℕ) : ℝ) - 1) * y * z + (2 * ((18 + m : ℕ) : ℝ) - 5) * z -
      (((18 + m : ℕ) : ℝ) - 4) - (((18 + m : ℕ) : ℝ) + 2) * rnaLower (18 + m) * x * y * z) =
      (7602754944080 - 3109564129200 * Real.sqrt 5) +
      (5887348271488 - 95737596816 * Real.sqrt 5) * mr +
      (1617180733460 + 233292033060 * Real.sqrt 5) * mr ^ 2 +
      (225673262755 + 52078818405 * Real.sqrt 5) * mr ^ 3 +
      (17934989600 + 5100512400 * Real.sqrt 5) * mr ^ 4 +
      (826557025 + 264952575 * Real.sqrt 5) * mr ^ 5 +
      (20662500 + 7156500 * Real.sqrt 5) * mr ^ 6 +
      (217500 + 79500 * Real.sqrt 5) * mr ^ 7 := by
    obtain ⟨hp2, hp3, hp4⟩ := phiSq_pows
    simp only [x, y, z, rnaUpper, rnaLower, hn0, hn1, hn2, hn3, D]
    have hfactor :
        20000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (mr + 15) ^ 2 *
          ((2 * (mr + 18) + 1) * (phiSq * ((10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 33) /
              (10 * (mr + 17) ^ 2))) *
            (phiSq * ((10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 33) / (10 * (mr + 16) ^ 2))) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) / (10 * (mr + 15) ^ 2))) +
          (mr + 18 - 1) *
            (phiSq * ((10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 33) / (10 * (mr + 16) ^ 2))) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) / (10 * (mr + 15) ^ 2))) +
          (2 * (mr + 18) - 5) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) / (10 * (mr + 15) ^ 2))) -
          (mr + 18 - 4) -
          (mr + 18 + 2) *
            (phiSq * ((10 * (mr + 18) ^ 2 - 15 * (mr + 18) + 22) / (10 * (mr + 18) ^ 2))) *
            (phiSq * ((10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 33) / (10 * (mr + 17) ^ 2))) *
            (phiSq * ((10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 33) / (10 * (mr + 16) ^ 2))) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) / (10 * (mr + 15) ^ 2)))) =
        20 * (mr + 18) ^ 2 * (2 * (mr + 18) + 1) * phiSq ^ 3 *
          (10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 33) *
          (10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 33) *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) +
        200 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 18 - 1) * phiSq ^ 2 *
          (10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 33) *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) +
        2000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (2 * (mr + 18) - 5) * phiSq *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) -
        20000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (mr + 15) ^ 2 * (mr + 18 - 4) -
        2 * (mr + 18 + 2) * phiSq ^ 4 *
          (10 * (mr + 18) ^ 2 - 15 * (mr + 18) + 22) *
          (10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 33) *
          (10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 33) *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 22) := by
      field_simp [show mr + 18 ≠ 0 by linarith, show mr + 17 ≠ 0 by linarith,
        show mr + 16 ≠ 0 by linarith, show mr + 15 ≠ 0 by linarith]
      ring
    rw [hfactor, hp2, hp3, hp4, phiSq]
    ring
  rw [hident]
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs1 : Real.sqrt 5 < 2237 / 1000 := sqrt_five_bounds.2
  have hc0 : 0 ≤ 7602754944080 - 3109564129200 * Real.sqrt 5 := by linarith
  have hc1 : 0 ≤ 5887348271488 - 95737596816 * Real.sqrt 5 := by linarith
  positivity

private theorem rnaStep_le_rnaUpper {n : ℕ} (hn : 18 ≤ n) :
    rnaStep n (rnaLower (n - 1)) (rnaLower (n - 2)) (rnaUpper (n - 3)) ≤ rnaUpper n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set x := rnaLower (18 + m - 1)
  set y := rnaLower (18 + m - 2)
  set z := rnaUpper (18 + m - 3)
  have hpos_x : 0 < x := lt_of_lt_of_le (by norm_num) (two_le_rnaLower (n := 18 + m - 1) (by omega))
  have hpos_y : 0 < y := lt_of_lt_of_le (by norm_num) (two_le_rnaLower (n := 18 + m - 2) (by omega))
  have hpos_z : 0 < z := by
    have := two_le_rnaLower (n := 18 + m - 3) (by omega)
    have hlu : rnaLower (18 + m - 3) ≤ rnaUpper (18 + m - 3) := by
      rw [rnaLower, rnaUpper]
      have hphi : 0 < phiSq := by rw [phiSq]; linarith [sqrt_five_bounds.1]
      refine mul_le_mul_of_nonneg_left ?_ hphi.le
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hden : 0 < ((18 + m : ℕ) : ℝ) + 2 := by positivity
  rw [rnaStep, div_le_iff₀ hden]
  have hxyz : 0 < x * y * z := by positivity
  suffices hmul : 0 ≤ (((18 + m : ℕ) : ℝ) + 2) * rnaUpper (18 + m) * x * y * z -
      ((2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z + (((18 + m : ℕ) : ℝ) - 1) * y * z +
        (2 * ((18 + m : ℕ) : ℝ) - 5) * z - (((18 + m : ℕ) : ℝ) - 4)) by
    have hEq : ((2 * ((18 + m : ℕ) : ℝ) + 1) + (((18 + m : ℕ) : ℝ) - 1) / x +
        (2 * ((18 + m : ℕ) : ℝ) - 5) / (x * y) -
        (((18 + m : ℕ) : ℝ) - 4) / (x * y * z)) * (x * y * z) =
        (2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z + (((18 + m : ℕ) : ℝ) - 1) * y * z +
        (2 * ((18 + m : ℕ) : ℝ) - 5) * z - (((18 + m : ℕ) : ℝ) - 4) := by
      field_simp [hpos_x.ne', hpos_y.ne', hpos_z.ne']
    nlinarith
  set mr : ℝ := (m : ℝ)
  have hm0 : 0 ≤ mr := Nat.cast_nonneg m
  have hn0 : ((18 + m : ℕ) : ℝ) = mr + 18 := by push_cast; ring
  have hn1 : ((18 + m - 1 : ℕ) : ℝ) = mr + 17 := by
    rw [show 18 + m - 1 = m + 17 by omega]; push_cast; ring
  have hn2 : ((18 + m - 2 : ℕ) : ℝ) = mr + 16 := by
    rw [show 18 + m - 2 = m + 16 by omega]; push_cast; ring
  have hn3 : ((18 + m - 3 : ℕ) : ℝ) = mr + 15 := by
    rw [show 18 + m - 3 = m + 15 by omega]; push_cast; ring
  set D : ℝ := 20000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (mr + 15) ^ 2
  have hD : 0 < D := by positivity
  suffices hpoly : 0 ≤ D * ((((18 + m : ℕ) : ℝ) + 2) * rnaUpper (18 + m) * x * y * z -
      ((2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z + (((18 + m : ℕ) : ℝ) - 1) * y * z +
        (2 * ((18 + m : ℕ) : ℝ) - 5) * z - (((18 + m : ℕ) : ℝ) - 4))) by
    exact nonneg_of_mul_nonneg_right hpoly hD
  have hident : D * ((((18 + m : ℕ) : ℝ) + 2) * rnaUpper (18 + m) * x * y * z -
      ((2 * ((18 + m : ℕ) : ℝ) + 1) * x * y * z + (((18 + m : ℕ) : ℝ) - 1) * y * z +
        (2 * ((18 + m : ℕ) : ℝ) - 5) * z - (((18 + m : ℕ) : ℝ) - 4))) =
      (67636304008560 + 39349317021840 * Real.sqrt 5) +
      (27904998030732 + 16280114113476 * Real.sqrt 5) * mr +
      (4883005828860 + 2863558291860 * Real.sqrt 5) * mr ^ 2 +
      (468370421205 + 276978510855 * Real.sqrt 5) * mr ^ 3 +
      (26481822400 + 15864140100 * Real.sqrt 5) * mr ^ 4 +
      (876908475 + 535775925 * Real.sqrt 5) * mr ^ 5 +
      (15582500 + 9816500 * Real.sqrt 5) * mr ^ 6 +
      (112500 + 74500 * Real.sqrt 5) * mr ^ 7 := by
    obtain ⟨hp2, hp3, hp4⟩ := phiSq_pows
    simp only [x, y, z, rnaUpper, rnaLower, hn0, hn1, hn2, hn3, D]
    have hfactor :
        20000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (mr + 15) ^ 2 *
          ((mr + 18 + 2) *
            (phiSq * ((10 * (mr + 18) ^ 2 - 15 * (mr + 18) + 33) / (10 * (mr + 18) ^ 2))) *
            (phiSq * ((10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 22) / (10 * (mr + 17) ^ 2))) *
            (phiSq * ((10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 22) / (10 * (mr + 16) ^ 2))) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) / (10 * (mr + 15) ^ 2))) -
          ((2 * (mr + 18) + 1) *
            (phiSq * ((10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 22) / (10 * (mr + 17) ^ 2))) *
            (phiSq * ((10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 22) / (10 * (mr + 16) ^ 2))) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) / (10 * (mr + 15) ^ 2))) +
          (mr + 18 - 1) *
            (phiSq * ((10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 22) / (10 * (mr + 16) ^ 2))) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) / (10 * (mr + 15) ^ 2))) +
          (2 * (mr + 18) - 5) *
            (phiSq * ((10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) / (10 * (mr + 15) ^ 2))) -
          (mr + 18 - 4))) =
        2 * (mr + 18 + 2) * phiSq ^ 4 *
          (10 * (mr + 18) ^ 2 - 15 * (mr + 18) + 33) *
          (10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 22) *
          (10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 22) *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) -
        20 * (mr + 18) ^ 2 * (2 * (mr + 18) + 1) * phiSq ^ 3 *
          (10 * (mr + 17) ^ 2 - 15 * (mr + 17) + 22) *
          (10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 22) *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) -
        200 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 18 - 1) * phiSq ^ 2 *
          (10 * (mr + 16) ^ 2 - 15 * (mr + 16) + 22) *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) -
        2000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (2 * (mr + 18) - 5) * phiSq *
          (10 * (mr + 15) ^ 2 - 15 * (mr + 15) + 33) +
        20000 * (mr + 18) ^ 2 * (mr + 17) ^ 2 * (mr + 16) ^ 2 * (mr + 15) ^ 2 * (mr + 18 - 4) := by
      field_simp [show mr + 18 ≠ 0 by linarith, show mr + 17 ≠ 0 by linarith,
        show mr + 16 ≠ 0 by linarith, show mr + 15 ≠ 0 by linarith]
      ring
    rw [hfactor, hp2, hp3, hp4, phiSq]
    ring
  rw [hident]
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  positivity

private theorem rnaRatio_eq_rnaStep {n : ℕ} (hn : 4 ≤ n) :
    rnaRatio n = rnaStep n (rnaRatio (n - 1)) (rnaRatio (n - 2)) (rnaRatio (n - 3)) := by
  have hrec := congrArg (Int.cast (R := ℝ)) (rnaCount_pRecurrence hn)
  push_cast at hrec
  have hp1 : (0 : ℝ) < (rnaCount (n - 1) : ℝ) := Nat.cast_pos.mpr (rnaCount_pos _)
  have hp2 : (0 : ℝ) < (rnaCount (n - 2) : ℝ) := Nat.cast_pos.mpr (rnaCount_pos _)
  have hp3 : (0 : ℝ) < (rnaCount (n - 3) : ℝ) := Nat.cast_pos.mpr (rnaCount_pos _)
  have hp4 : (0 : ℝ) < (rnaCount (n - 4) : ℝ) := Nat.cast_pos.mpr (rnaCount_pos _)
  have hs1 : n - 1 - 1 = n - 2 := by omega
  have hs2 : n - 2 - 1 = n - 3 := by omega
  have hs3 : n - 3 - 1 = n - 4 := by omega
  rw [rnaRatio, rnaStep, rnaRatio, rnaRatio, rnaRatio, hs1, hs2, hs3]
  field_simp [hp1.ne', hp2.ne', hp3.ne', hp4.ne', show (n : ℝ) + 2 ≠ 0 by positivity]
  linear_combination hrec

private def rnaInitList : List ℕ :=
  [1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423, 978, 2283, 5373, 12735, 30372, 72832, 175502,
    424748, 1032004]

private theorem rnaCount_eq_initList (k : ℕ) (hk : k < 20) :
    rnaCount k = rnaInitList.getD k 0 := by
  cases k with
  | zero => exact rnaCount_zero
  | succ m =>
    have hcoeff := qMetallicCoeff_one_eq_rnaCount (l := m + 2) (by omega)
    have hinit := congrArg (fun L : List ℤ ↦ L.getD (m + 2) 0) qMetallicSeries_one_initial_coeffs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : m + 2 < 21), Option.map_some, Option.getD_some] at hinit
    rw [hinit, show m + 2 - 1 = m + 1 by omega] at hcoeff
    have habs := congrArg Int.natAbs hcoeff
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast] at habs
    rw [← habs, ← List.getD_eq_getElem?_getD]
    have hlist : ∀ j < 19,
        (([1, 0, 1, -1, 2, -4, 8, -17, 37, -82, 185, -423, 978, -2283, 5373, -12735,
          30372, -72832, 175502, -424748, 1032004] : List ℤ).getD (j + 2) 0).natAbs =
        rnaInitList.getD (j + 1) 0 := by decide
    exact hlist m (by omega)

private theorem rnaRatio_sandwich_base {n : ℕ} (h1 : 15 ≤ n) (h2 : n ≤ 17) :
    rnaLower n ≤ rnaRatio n ∧ rnaRatio n ≤ rnaUpper n := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_five_bounds
  have h14 : rnaCount 14 = 12735 := by rw [rnaCount_eq_initList 14 (by omega)]; rfl
  have h15 : rnaCount 15 = 30372 := by rw [rnaCount_eq_initList 15 (by omega)]; rfl
  have h16 : rnaCount 16 = 72832 := by rw [rnaCount_eq_initList 16 (by omega)]; rfl
  have h17 : rnaCount 17 = 175502 := by rw [rnaCount_eq_initList 17 (by omega)]; rfl
  interval_cases n
  · rw [rnaLower, rnaUpper, rnaRatio, phiSq, show 15 - 1 = 14 by omega, h14, h15]
    constructor <;> (push_cast; linarith)
  · rw [rnaLower, rnaUpper, rnaRatio, phiSq, show 16 - 1 = 15 by omega, h15, h16]
    constructor <;> (push_cast; linarith)
  · rw [rnaLower, rnaUpper, rnaRatio, phiSq, show 17 - 1 = 16 by omega, h16, h17]
    constructor <;> (push_cast; linarith)

private theorem rnaRatio_sandwich {n : ℕ} (hn : 15 ≤ n) :
    rnaLower n ≤ rnaRatio n ∧ rnaRatio n ≤ rnaUpper n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h17 : n ≤ 17
    · exact rnaRatio_sandwich_base hn h17
    · have hn18 : 18 ≤ n := by omega
      obtain ⟨hL1, hU1⟩ := ih (n - 1) (by omega) (by omega)
      obtain ⟨hL2, hU2⟩ := ih (n - 2) (by omega) (by omega)
      obtain ⟨hL3, hU3⟩ := ih (n - 3) (by omega) (by omega)
      have h21 : 2 ≤ rnaLower (n - 1) := two_le_rnaLower (by omega)
      have h22 : 2 ≤ rnaLower (n - 2) := two_le_rnaLower (by omega)
      have h23 : 2 ≤ rnaLower (n - 3) := two_le_rnaLower (by omega)
      rw [rnaRatio_eq_rnaStep (by omega)]
      constructor
      · exact (rnaLower_le_rnaStep hn18).trans
          (rnaStep_mono hn18 (h21.trans hL1) hU1 (h22.trans hL2) hU2 h23 hL3)
      · exact (rnaStep_mono hn18 h21 hL1 h22 hL2 (h23.trans hL3) hU3).trans
          (rnaStep_le_rnaUpper hn18)

private theorem rnaCount_isLogConvexAt_small {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 17) :
    IsLogConvexAt rnaCount l := by
  rw [isLogConvexAt_iff]
  refine ⟨h1, ?_⟩
  rw [rnaCount_eq_initList l (by omega), rnaCount_eq_initList (l - 1) (by omega),
    rnaCount_eq_initList (l + 1) (by omega)]
  have hdec : ∀ k < 18, 1 ≤ k →
      (rnaInitList.getD k 0) ^ 2 ≤ rnaInitList.getD (k - 1) 0 * rnaInitList.getD (k + 1) 0 := by
    decide
  exact hdec l (by omega) h1

/-- Introduction item E (`\label{prop-log}`, L376; Došlić–Svrtan–Veljan 2004, Theorem 2.6):
the RNA secondary structure sequence `(a_l)` is log-convex for all `l ≥ 1`. -/
theorem rnaCount_isLogConvexAt {l : ℕ} (hl : 1 ≤ l) :
    IsLogConvexAt (fun k ↦ (rnaCount k : ℝ)) l := by
  by_cases h17 : l ≤ 17
  · exact (isLogConvexAt_natCast_iff rnaCount l).mpr (rnaCount_isLogConvexAt_small hl h17)
  · have hl18 : 18 ≤ l + 1 := by omega
    have hprev : 0 < (rnaCount (l - 1) : ℝ) := Nat.cast_pos.mpr (rnaCount_pos _)
    have hcur : 0 < (rnaCount l : ℝ) := Nat.cast_pos.mpr (rnaCount_pos _)
    rw [← div_le_div_iff_isLogConvexAt hl hprev hcur]
    have hU := (rnaRatio_sandwich (n := l) (by omega)).2
    have hL := (rnaRatio_sandwich (n := l + 1) (by omega)).1
    have hgap := rnaUpper_lt_rnaLower_succ (n := l + 1) hl18
    rw [Nat.add_sub_cancel] at hgap
    change rnaRatio l ≤ rnaRatio (l + 1)
    linarith

/-- Introduction item E, stated on the paper's range `l ≥ 6`. -/
theorem rnaCount_isLogConvexAt_ge_six {l : ℕ} (hl : 6 ≤ l) :
    IsLogConvexAt (fun k ↦ (rnaCount k : ℝ)) l :=
  rnaCount_isLogConvexAt (by omega)

/-- Natural-number version of log-convexity of `rnaCount` for all `l ≥ 1`. -/
theorem rnaCount_nat_isLogConvexAt {l : ℕ} (hl : 1 ≤ l) : IsLogConvexAt rnaCount l :=
  (isLogConvexAt_natCast_iff (R := ℝ) rnaCount l).mp (rnaCount_isLogConvexAt hl)

/-! ### Proposition 7.2 (L1603–1605): Log-Convexity of `κ_l(φ_1)` -/

/-- Sharper threshold for Proposition 7.2: the `q`-golden ratio coefficients `(κ_l(φ_1))` are
log-convex at every index `l ≥ 3`. -/
theorem qMetallicCoeff_one_isLogConvexAt_ge_three {l : ℕ} (hl : 3 ≤ l) :
    IsLogConvexAt (fun k ↦ (qMetallicCoeff 1 k : ℝ)) l := by
  have hshift : ∀ k : ℕ, 2 ≤ k →
      (qMetallicCoeff 1 k : ℝ) = (-1 : ℝ) ^ k * (rnaCount (k - 1) : ℝ) := by
    intro k hk
    have h := congrArg (Int.cast (R := ℝ)) (qMetallicCoeff_one_eq_rnaCount hk)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] using h
  have h_rna := rnaCount_isLogConvexAt (l := l - 1) (by omega)
  have halt : IsLogConvexAt (fun k ↦ (-1 : ℝ) ^ k * (rnaCount (k - 1) : ℝ)) l := by
    rw [isLogConvexAt_alternating_iff, isLogConvexAt_iff]
    refine ⟨by omega, ?_⟩
    have h2 := h_rna.2
    rw [show l - 1 - 1 = l - 2 by omega, show l - 1 + 1 = l by omega] at h2
    simpa only [Nat.add_sub_cancel, show l - 1 - 1 = l - 2 by omega] using h2
  rw [isLogConvexAt_iff] at halt ⊢
  refine ⟨halt.1, ?_⟩
  rw [hshift l (by omega), hshift (l - 1) (by omega), hshift (l + 1) (by omega)]
  exact halt.2

/-- Proposition 7.2 (L1603–1605): the sequence `(κ_l(φ_1))_{l ≥ 6}` of Taylor coefficients of the
`q`-golden ratio `[φ_1]_q` is log-convex. -/
theorem qMetallicCoeff_one_isLogConvexAt {l : ℕ} (hl : 6 ≤ l) :
    IsLogConvexAt (fun k ↦ (qMetallicCoeff 1 k : ℝ)) l :=
  qMetallicCoeff_one_isLogConvexAt_ge_three (by omega)

/-- Sharp boundary witness for Proposition 7.2: `(κ_l(φ_1))` fails log-convexity at `l = 2`
because `κ_2(φ_1)^2 = 1 > 0 = κ_1(φ_1) κ_3(φ_1)`. -/
theorem not_qMetallicCoeff_one_isLogConvexAt_two :
    ¬ IsLogConvexAt (fun k ↦ (qMetallicCoeff 1 k : ℝ)) 2 := by
  have h1 : qMetallicCoeff 1 1 = 0 := qMetallicCoeff_Ico (n := 1) le_rfl le_rfl (by omega)
  have h2 : qMetallicCoeff 1 2 = 1 := qMetallicCoeff_two_mul (n := 1) le_rfl
  have h3 : qMetallicCoeff 1 3 = -1 := by
    rw [qMetallicCoeff_one_eq_rnaCount (by omega), show 3 - 1 = 2 by omega, rnaCount_two]
    norm_num
  rw [isLogConvexAt_iff]
  rintro ⟨_, hineq⟩
  simp only [show 2 - 1 = 1 by omega, show 2 + 1 = 3 by omega, h1, h2, h3] at hineq
  norm_num at hineq

/-- Consequence of Lemma 7.1(2) and Proposition 7.2: the consecutive ratios
`κ_{k+1}(φ_1) / κ_k(φ_1)` are monotonically decreasing on `[2, ∞)`. -/
theorem qMetallicCoeff_one_ratios_antitoneOn :
    AntitoneOn (fun k ↦ (qMetallicCoeff 1 (k + 1) : ℝ) / (qMetallicCoeff 1 k : ℝ)) (Set.Ici 2) := by
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (rnaCount (k - 1) : ℝ)
  have hx : ∀ k, 0 ≤ x k := by
    intro k; dsimp only [x]; split_ifs
    · norm_num
    · positivity
  have hy : ∀ k, (-1 : ℝ) ^ k * x k ≠ 0 := by
    intro k
    refine mul_ne_zero (pow_ne_zero k (by norm_num)) ?_
    dsimp only [x]; split_ifs
    · norm_num
    · exact (Nat.cast_pos.mpr (rnaCount_pos _)).ne'
  have hagree : ∀ k, 2 ≤ k → (qMetallicCoeff 1 k : ℝ) = (-1 : ℝ) ^ k * x k := by
    intro k hk
    have h := congrArg (Int.cast (R := ℝ)) (qMetallicCoeff_one_eq_rnaCount hk)
    dsimp only [x]
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] using h
  have hconv : ∀ l, 3 ≤ l → IsLogConvexAt (fun k ↦ (-1 : ℝ) ^ k * x k) l := by
    intro l hl
    have hq := qMetallicCoeff_one_isLogConvexAt_ge_three hl
    rw [isLogConvexAt_iff] at hq ⊢
    refine ⟨hq.1, ?_⟩
    rw [← hagree l (by omega), ← hagree (l - 1) (by omega), ← hagree (l + 1) (by omega)]
    exact hq.2
  have hant := (forall_isLogConvexAt_alternating_iff_antitoneOn hx hy (l₀ := 3) (by omega)).mp hconv
  intro a ha b hb hab
  have ha2 : 2 ≤ a := ha
  have hb2 : 2 ≤ b := hb
  dsimp only
  rw [hagree (a + 1) (by omega), hagree a ha2, hagree (b + 1) (by omega), hagree b hb2]
  exact hant ha2 hb2 hab

end Papers.arxiv_2604_19898
